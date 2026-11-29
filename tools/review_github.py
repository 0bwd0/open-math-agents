"""Bounded GitHub reads, writes and enumeration for the community review bot."""

import base64
import datetime as dt
import email.utils
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request

API = "https://api.github.com/"
PREFIXES = ("Review:", "Review report:")
PAGE = """query($owner:String!, $name:String!, $after:String, $first:Int!, $direction:OrderDirection!) {
  repository(owner:$owner, name:$name) {
    nameWithOwner
    issues(first:$first, after:$after, orderBy:{field:CREATED_AT,direction:$direction}) {
      pageInfo { hasNextPage endCursor }
      nodes { id number title state createdAt }
    }
  }
  rateLimit { cost remaining resetAt }
}"""
COMMIT = """mutation($input:CreateCommitOnBranchInput!) {
  createCommitOnBranch(input:$input) { commit { oid } }
}"""


class Unknown(RuntimeError):
    """A read, response or disposition that cannot be established."""


class Paused(Unknown):
    """Stop this slice without discarding its durable work."""


class NotSent(Paused):
    """The local budget stopped a request before it was sent."""


class InvalidCursor(Unknown):
    """GitHub explicitly rejected the saved pagination cursor."""


class GitHubError(Unknown):
    def __init__(self, method, path, status, response):
        self.status = status
        self.response = response
        super().__init__(f"{method} {path.split('?')[0]}: HTTP {status}")


class SameHost(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if urllib.parse.urlsplit(newurl).netloc != urllib.parse.urlsplit(req.full_url).netloc:
            raise Unknown("cross-host redirect")
        if req.get_method() != "GET":
            raise Unknown("redirect on a mutation")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def timestamp(value):
    return dt.datetime.fromisoformat(value.replace("Z", "+00:00"))


class GitHub:
    def __init__(self, repo, seconds, apply=False):
        self.repo = repo
        self.root = f"repos/{repo}/"
        self.api_token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        self.deadline = time.monotonic() + seconds
        self.apply = apply
        self.headroom = {}
        self.calls = dict(core=0, graphql=0, search=0, writes=0)
        self.blocked_until = 0
        self.last_write = 0
        self.search_times = []
        self.opener = urllib.request.build_opener(SameHost())

    def wait_for_census_backoff(self):
        delay = self.blocked_until - time.time()
        if delay <= 0:
            return
        if time.monotonic() + delay >= self.deadline:
            raise NotSent("GitHub rate reset is past the census deadline")
        time.sleep(delay)

    def _budget(self, resource, write, preserve_commit):
        if not self.apply:
            self.wait_for_census_backoff()
        if time.monotonic() >= self.deadline:
            raise NotSent("slice deadline")
        if not self.apply:
            return
        if write and os.environ.get("DRY_RUN") == "1":
            raise NotSent("DRY_RUN=1")
        if self.blocked_until > time.time():
            raise NotSent("GitHub rate backoff")
        limits = {"core": (100, 300), "graphql": (20, 60), "search": (12, 5)}
        limit, reserve = limits[resource]
        latest = self.headroom.get(resource)
        if latest is None or latest[0] <= reserve:
            raise NotSent(f"insufficient known {resource} headroom")
        spend = self.calls[resource]
        if resource == "search":
            self.search_times = [t for t in self.search_times if t > time.monotonic() - 60]
            spend = len(self.search_times)
        if spend >= limit - preserve_commit:
            raise NotSent(f"{resource} slice allowance exhausted")
        if write and self.calls["writes"] >= 24:
            raise NotSent("write slice allowance exhausted")

    def _headers(self, headers):
        resource = headers.get("X-RateLimit-Resource")
        try:
            self.headroom[resource] = (int(headers["X-RateLimit-Remaining"]),
                                       int(headers["X-RateLimit-Reset"]))
        except (TypeError, ValueError):
            if resource:
                self.headroom.pop(resource, None)

    def _request(self, path, *, method="GET", payload=None, resource="core", write=False,
                 bootstrap=False, raw=False, preserve_commit=0, throttle_retried=False):
        if not bootstrap:
            self._budget(resource, write, preserve_commit)
        if write:
            time.sleep(max(0, self.last_write + 1 - time.monotonic()))
            self._budget(resource, write, preserve_commit)
            self.last_write = time.monotonic()
            self.calls["writes"] += 1
        if resource == "search":
            self.search_times.append(time.monotonic())
        self.calls[resource] += 1
        headers = {"Accept": "application/vnd.github.raw+json" if raw else "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "oma-community-review"}
        if self.api_token:
            headers["Authorization"] = "Bearer " + self.api_token
        body = None
        if payload is not None:
            headers["Content-Type"] = "application/json"
            body = json.dumps(payload).encode()
        req = urllib.request.Request(API + path, data=body, method=method, headers=headers)
        try:
            seconds = min(12, self.deadline - time.monotonic())
            if seconds <= 0:
                raise NotSent("slice deadline")
            with self.opener.open(req, timeout=seconds) as response:
                self._headers(response.headers)
                if self.apply and not bootstrap and response.headers.get("X-RateLimit-Resource") != resource:
                    self.headroom.pop(resource, None)
                data = response.read()
                link = response.headers.get("Link", "")
        except urllib.error.HTTPError as exc:
            self._headers(exc.headers)
            message = exc.read(4096).decode(errors="replace")
            if exc.code == 429 or (exc.code == 403 and ("rate limit" in message.lower()
                                                       or exc.headers.get("Retry-After"))):
                retry = exc.headers.get("Retry-After")
                remaining, reset = self.headroom.get(resource, (None, 0))
                current = time.time()
                retry_at = current + max(1, int(retry)) if retry and retry.isdigit() else None
                if retry and retry_at is None:
                    try:
                        retry_at = email.utils.parsedate_to_datetime(retry).timestamp()
                    except (TypeError, ValueError, OverflowError):
                        pass
                self.blocked_until = (max(current + 1, retry_at) if retry_at is not None
                                      else max(current + 60, reset) if remaining == 0
                                      else current + 60)
                if not self.apply and not write and not throttle_retried:
                    self.wait_for_census_backoff()
                    return self._request(path, method=method, payload=payload, resource=resource, write=False,
                                         bootstrap=bootstrap, raw=raw, preserve_commit=preserve_commit,
                                         throttle_retried=True)
                raise Paused(f"GitHub throttled {resource}") from exc
            raise GitHubError(method, path, exc.code, message) from exc
        except (OSError, urllib.error.URLError) as exc:
            raise Unknown(f"{method} {path.split('?')[0]}: transport failed") from exc
        try:
            return (data if raw else json.loads(data) if data else None), link
        except ValueError as exc:
            raise Unknown(f"{method} {path.split('?')[0]}: invalid JSON") from exc

    def rate_limits(self):
        result, _ = self._request("rate_limit", bootstrap=True)
        try:
            self.headroom.update({resource: (int(row["remaining"]), int(row["reset"]))
                                  for resource, row in result["resources"].items()})
        except (KeyError, TypeError, ValueError) as exc:
            raise NotSent("unreadable rate budgets") from exc

    def rest(self, endpoint, **kwargs):
        resource = "search" if endpoint.startswith("search/") else "core"
        write = kwargs.get("method", "GET") != "GET"
        for attempt in range(2):
            try:
                return self._request(endpoint, resource=resource, write=write, **kwargs)[0]
            except GitHubError as exc:
                if write or exc.status < 500 or attempt:
                    raise

    def ordered(self, endpoint):
        """List a REST collection completely, rejecting wrong, repeated or unordered pages."""
        base = self.root + endpoint
        path = base + "?per_page=100"
        rows = []
        last_id = 0
        seen = set()
        while path:
            if path in seen:
                raise Unknown("nonadvancing REST page")
            seen.add(path)
            for attempt in range(2):
                try:
                    page, link = self._request(path)
                    break
                except GitHubError as exc:
                    if exc.status < 500 or attempt:
                        raise
            if not isinstance(page, list):
                raise Unknown("malformed REST page")
            for row in page:
                identifier = row.get("id") if isinstance(row, dict) else None
                if type(identifier) is not int or identifier <= last_id:
                    raise Unknown("unordered or duplicate REST IDs")
                last_id = identifier
            rows.extend(page)
            match = re.search(r'<([^>]+)>;\s*rel="next"', link)
            if match is None:
                break
            url = match[1]
            next_url = urllib.parse.urlsplit(url)
            params = urllib.parse.parse_qs(next_url.query)
            page_no = params.get("page", [])
            expected_suffix = "/" + endpoint
            canonical = re.fullmatch(r"/repositories/[1-9][0-9]*" + re.escape(expected_suffix), next_url.path)
            if (not page or next_url.scheme != "https" or next_url.netloc != "api.github.com"
                    or (next_url.path != "/" + base and not canonical)
                    or len(page_no) != 1 or not page_no[0].isdigit()
                    or int(page_no[0]) != len(seen) + 1
                    or params.get("per_page", ["100"]) != ["100"]):
                raise Unknown("unexpected REST continuation")
            path = base + "?per_page=100&page=" + page_no[0]
        return rows

    def graph(self, query, variables, *, write=False, preserve_commit=0):
        for attempt in range(2):
            try:
                result, _ = self._request("graphql", method="POST",
                                          payload={"query": query, "variables": variables},
                                          resource="graphql", write=write,
                                          preserve_commit=preserve_commit)
                break
            except GitHubError as exc:
                if write or exc.status < 500 or attempt:
                    raise
        if not isinstance(result, dict):
            raise Unknown("malformed GraphQL response")
        if result.get("errors"):
            errors = result["errors"]
            if isinstance(errors, list) and any(isinstance(err, dict) and (
                err.get("type") == "INVALID_CURSOR" or "invalid cursor" in err.get("message", "").lower()
            ) for err in errors):
                raise InvalidCursor("GitHub rejected the discovery cursor")
            raise Unknown("GraphQL request returned errors")
        data = result.get("data")
        if not isinstance(data, dict):
            raise Unknown("no GraphQL data")
        if "rateLimit" in data:
            rate = data["rateLimit"]
            if not isinstance(rate, dict) or type(rate.get("cost")) is not int or rate["cost"] < 1:
                raise Unknown("missing GraphQL query cost")
            self.calls["graphql"] += rate["cost"] - 1
        return data

    def page(self, cursor=None, newest=False):
        owner, name = self.repo.split("/")
        data = self.graph(PAGE, dict(owner=owner, name=name, after=cursor,
                                    first=1 if newest else 100, direction="DESC" if newest else "ASC"),
                          preserve_commit=int(self.apply))
        try:
            repo = data["repository"]
            if repo["nameWithOwner"].lower() != self.repo.lower():
                raise ValueError("unexpected repository")
            connection = repo["issues"]
            nodes = connection["nodes"]
            has_next = connection["pageInfo"]["hasNextPage"]
            end = connection["pageInfo"]["endCursor"]
            if (not isinstance(nodes, list) or len(nodes) > (1 if newest else 100)
                    or type(has_next) is not bool or (has_next and (not end or end == cursor or not nodes))):
                raise ValueError("invalid pagination")
            for row in nodes:
                if (type(row["number"]) is not int or row["number"] < 1 or not row["id"]
                        or not isinstance(row["title"], str) or row["state"] not in ("OPEN", "CLOSED")):
                    raise ValueError("invalid issue identity")
                timestamp(row["createdAt"])
        except (KeyError, ValueError, AttributeError, TypeError) as exc:
            raise Unknown("invalid issue connection page") from exc
        return nodes, end if has_next else None

    def issue(self, number, node):
        issue = self.rest(self.root + f"issues/{number}")
        url = issue.get("repository_url", "").lower() if isinstance(issue, dict) else ""
        if url and url != (API + self.root.rstrip("/")).lower():
            return None
        if (not isinstance(issue, dict) or issue.get("number") != number or issue.get("node_id") != node
                or not url or issue.get("pull_request") or issue.get("state") not in ("open", "closed")
                or not isinstance(issue.get("title"), str) or not isinstance(issue.get("labels"), list)):
            raise Unknown("could not verify current issue")
        return issue

    def commit(self, parent, path, text, message):
        result = self.graph(COMMIT, {"input": {
            "branch": {"repositoryNameWithOwner": self.repo, "branchName": "main"},
            "expectedHeadOid": parent,
            "message": {"headline": message},
            "fileChanges": {"additions": [{"path": path, "contents": base64.b64encode(text).decode()}]},
        }}, write=True)
        try:
            return result["createCommitOnBranch"]["commit"]["oid"]
        except (KeyError, TypeError) as exc:
            raise Unknown("guarded commit acknowledgement missing") from exc


def report(title):
    return title.startswith(PREFIXES)


def page_candidates(nodes, ceiling, previous=None):
    """Consume the fixed creation interval, including every issue tied at the ceiling."""
    result = []
    boundary = False
    numbers, identities = set(), set()
    for row in nodes:
        current = timestamp(row["createdAt"])
        if (previous is not None and current < timestamp(previous)
                or row["number"] in numbers or row["id"] in identities):
            raise Unknown("unordered or repeated issue connection row")
        numbers.add(row["number"])
        identities.add(row["id"])
        if current > timestamp(ceiling):
            boundary = True
        elif row["state"] == "OPEN" and report(row["title"]):
            result.append({"number": row["number"], "node": row["id"], "created": row["createdAt"]})
        previous = row["createdAt"]
    return result, boundary, previous
