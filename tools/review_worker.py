"""One bounded, single-owner pass of the community review bot."""

import fcntl
import json
import os
import time
import uuid
from collections import Counter
from pathlib import Path

from review_github import GitHub, GitHubError, InvalidCursor, NotSent, Paused, Unknown, page_candidates, report
from review_state import ActivationPaused, CHECKOUT_HEADER, Checkpoint, FenceLost, InputCache, LocalGit, OID, RemoteGit
from review_vote import LABEL, MARK, comments_and_issue, digest, evaluate, utcnow, vote_snapshot

MAIN_REF = "refs/heads/main"
BACKLOG = ".github/workflows/backlog.yml@refs/heads/main"


class Deferred(Unknown):
    """A report yielded its turn without losing its retry or journal."""


def now_epoch():
    return int(time.time())


def log(event, **fields):
    print("reviews: " + json.dumps({"event": event, **fields}), flush=True)


def candidate_key(candidate):
    return str(candidate["number"])


def deferred(state, candidate):
    key = candidate_key(candidate)
    tries = state["retry"].get(key, {}).get("tries", 0) + 1
    state["retry"][key] = {"candidate": candidate, "tries": tries,
                           "due": now_epoch() + min(7200, 60 * 2 ** min(tries, 7))}


def next_candidate(state):
    due = min((r for r in state["retry"].values() if r["due"] <= now_epoch()),
              key=lambda r: (r["due"], r["candidate"]["created"], r["candidate"]["number"]), default=None)
    first = state["visited"] < len(state["candidates"])
    if due and (not first or state["turn"] >= 3):
        state["turn"] = 0
        return due["candidate"]
    if first:
        state["turn"] = min(3, state["turn"] + 1)
        i = state["visited"]
        state["visited"] += 1
        return state["candidates"][i]
    return None


def lifecycle(github, number):
    events = github.ordered(f"issues/{number}/events")
    ids = [event["id"] for event in events if event.get("event") in ("closed", "reopened")]
    return ids[-1] if ids else None


def bot_tallies(comments):
    return [c for c in comments if (c.get("user") or {}).get("login") == "github-actions[bot]"
            and MARK in (c.get("body") or "")]


def rejected(exc):
    # 5xx, timeouts, throttling and GraphQL partial/error responses do not
    # establish whether the request reached its side-effect boundary.
    return isinstance(exc, GitHubError) and exc.status in (400, 401, 404, 410, 422)


class Worker:
    def __init__(self, github, git, cache, checkpoint, inputs):
        self.github, self.git, self.cache, self.checkpoint = github, git, cache, checkpoint
        self.data, self.inputs = checkpoint.data, inputs
        self.metrics = Counter()

    def pin(self):
        # Read advertised main before final decisions and every recovery. The
        # guarded mutation is the fence against subsequent branch movement.
        try:
            head = self.github.rest(self.github.root + "git/ref/heads/main")["object"]["sha"]
            if not OID.fullmatch(head):
                raise Unknown("cannot resolve exact main head")
            if head != self.inputs.head:
                self.git.fetch(head)
                self.inputs = self.cache.at(head, require_marker=True)
        except ActivationPaused:
            raise
        except (Unknown, KeyError, TypeError) as exc:
            raise ActivationPaused("could not verify apply at current main") from exc
        return self.inputs

    def discover(self):
        s = self.data
        if s["complete"]:
            return
        if s["ceiling"] is None:
            latest, _ = self.github.page(newest=True)
            if not latest:
                s["complete"] = True
                return
            s["ceiling"] = latest[0]["createdAt"]
        try:
            rows, cursor = self.github.page(s["cursor"])
            found, boundary, previous = page_candidates(rows, s["ceiling"], s["previous"])
        except InvalidCursor:
            # Restart only an explicitly rejected cursor. A partial page or
            # transport error leaves the last stable cursor in place.
            if s["cursor"]:
                s["resets"] += 1
                s["cursor"], s["previous"] = None, None
            raise
        seen = {row["number"]: row["node"] for row in s["candidates"]}
        known_nodes = set(seen.values())
        new_candidates = []
        for row in found:
            n, node = row["number"], row["node"]
            if n in seen and seen[n] == node:
                continue
            if n in seen or node in known_nodes:
                raise Unknown("discovery returned inconsistent issue identity")
            new_candidates.append(row)
            seen[n] = node
            known_nodes.add(node)
        s["candidates"].extend(new_candidates)
        s["cursor"], s["previous"] = cursor, previous
        s["complete"] = boundary or cursor is None
        s["pages"] += 1
        self.metrics["pages"] += 1
        self.checkpoint.save()

    def fresh(self, candidate, previous_snapshot=None, event=None, check_event=False):
        issue, comments = comments_and_issue(self.github, candidate)
        if issue is None or issue["state"] != "open" or not report(issue["title"]):
            return issue, comments
        if previous_snapshot is not None:
            latest = self.github.issue(candidate["number"], candidate["node"])
            if (latest is None or latest.get("comments") != len(comments)
                    or vote_snapshot(latest, comments) != previous_snapshot
                    or vote_snapshot(issue, comments) != previous_snapshot):
                raise Deferred("report or comments changed during preflight")
            issue = latest
        if check_event and lifecycle(self.github, candidate["number"]) != event:
            raise Deferred("report lifecycle changed during preflight")
        return issue, comments

    def record_debt(self, verdict, commit):
        verdict["commit"] = commit
        # Resolutions pin current main, so replacing debt with this head
        # includes previous effective writes on main as well.
        self.data["deploy"]["pending"] = commit
        self.checkpoint.save()

    def find_record(self, number, journal):
        verdict = journal["verdict"]
        at = self.pin()
        matches = at.source(number, self.github.repo)
        if matches:
            if (len(matches) != 1 or matches[0][:3] != (verdict["path"], verdict["bucket"], verdict["pid"])
                    or digest(matches[0][3]) != verdict["entry"]):
                raise Deferred("prior verdict attribution requires maintainer review")
            if verdict["commit"] is None:
                self.record_debt(verdict, at.head)
            return matches[0]
        if verdict["commit"] is not None:
            raise Deferred("recorded verdict no longer effective; maintainer review")
        successor = self.git.first_successor(verdict["parent"], at.head)
        if successor is None:
            return None  # Only the same guarded proposal may make another attempt at this parent.
        versions = self.git.tree(successor, verdict["path"])
        if verdict["path"] not in versions:
            raise Deferred("prior verdict destination missing in history")
        contents = self.cache.parse(verdict["path"], versions[verdict["path"]])
        prior = contents.get(verdict["bucket"], {}).get(verdict["pid"])
        if prior is not None and digest(prior) == verdict["entry"]:
            raise Deferred("previous verdict was reverted; maintainer review")
        del journal["verdict"]
        self.checkpoint.save()
        return None

    def reconcile_tally(self, candidate, journal, comments):
        if "tally" not in journal:
            return
        intent = journal["tally"]
        tallies = bot_tallies(comments)
        if intent["id"] is None:
            resolved = len(tallies) == 1 and digest(tallies[0]["body"]) == intent["body"]
        else:
            resolved = any(c["id"] == intent["id"] and digest(c["body"]) == intent["body"] for c in tallies)
        if not resolved:
            raise Deferred("unresolved tally delivery; inspect the marked comment before repair")
        del journal["tally"]
        self.checkpoint.save()

    def send_tally(self, candidate, journal, comments, body):
        self.reconcile_tally(candidate, journal, comments)
        tallies = bot_tallies(comments)
        if len(tallies) > 1:
            raise Deferred("multiple existing bot tallies; maintainer review")
        latest = tallies[0] if tallies else None
        if not body or (latest is not None and latest["body"] == body):
            return
        number = candidate["number"]
        journal["tally"] = {"id": latest["id"] if latest else None, "body": digest(body)}
        self.checkpoint.save()
        try:
            if latest:
                self.github.rest(self.github.root + f"issues/comments/{latest['id']}",
                                 method="PATCH", payload={"body": body})
            else:
                self.github.rest(self.github.root + f"issues/{number}/comments", method="POST", payload={"body": body})
        except Unknown as exc:
            if rejected(exc) or isinstance(exc, NotSent):
                del journal["tally"]
                self.checkpoint.save()
            raise
        del journal["tally"]
        self.checkpoint.save()

    def send_verdict(self, candidate, journal):
        at = self.pin()
        issue, comments = self.fresh(candidate)
        if issue is None or issue["state"] != "open" or not report(issue["title"]):
            raise Deferred("report changed before verdict")
        decision = evaluate(self.github, issue, at, comments, utcnow())
        if decision.status != "ready":
            raise Deferred("report is no longer ready")
        number = candidate["number"]
        snapshot = vote_snapshot(issue, comments)
        event = lifecycle(self.github, number)
        intent = {"parent": at.head, "path": decision.path, "bucket": decision.bucket, "pid": decision.pid,
                  "entry": digest(decision.entry), "report": decision.fingerprint, "event": event, "commit": None}
        prior = "verdict" in journal
        if prior and intent != journal["verdict"]:
            raise Deferred("possible prior verdict in flight with different inputs")
        journal["verdict"] = intent
        self.checkpoint.save()
        try:
            final, _ = self.fresh(candidate, snapshot, event, check_event=True)
            if final is None or final["state"] != "open" or not report(final["title"]):
                raise Deferred("report changed before guarded send")
        except Unknown:
            if not prior:
                del journal["verdict"]
                self.checkpoint.save()
            raise
        text = (json.dumps(decision.data, ensure_ascii=False, indent=1) + "\n").encode()
        try:
            commit = self.github.commit(at.head, decision.path, text, decision.message)
        except Unknown as exc:
            if not prior and (rejected(exc) or isinstance(exc, NotSent)):
                del journal["verdict"]
                self.checkpoint.save()
            raise
        if not isinstance(commit, str) or not OID.fullmatch(commit):
            raise Deferred("invalid guarded commit acknowledgement")
        self.record_debt(intent, commit)
        self.metrics["committed"] += 1
        log("verdict", issue=number, commit=commit, bucket=decision.bucket)

    def finish_record(self, candidate, journal, record):
        issue, comments = self.fresh(candidate)
        if issue is None or not report(issue["title"]):
            raise Deferred("recorded issue identity or title changed; maintainer review")
        if issue["state"] == "closed":
            # If a tally is still uncertain, retain it for inspection even
            # when a human has already handled closure.
            if "tally" in journal:
                comments = self.github.ordered(f"issues/{candidate['number']}/comments")
                if issue.get("comments") != len(comments):
                    raise Deferred("closed issue comments changed during recovery")
                self.reconcile_tally(candidate, journal, comments)
            if "close" not in journal:
                raise Deferred("report was closed before automated finalization; maintainer review")
            return
        if "close" in journal:
            raise Deferred("possible prior close or manual reopen; maintainer review")
        verdict = journal["verdict"]
        number = candidate["number"]
        decision = evaluate(self.github, issue, self.inputs, comments, utcnow(), recorded=record)
        if (decision.status != "ready" or decision.fingerprint != verdict["report"]
                or lifecycle(self.github, number) != verdict["event"]):
            raise Deferred("recorded report changed or reopened; maintainer review")
        snapshot = vote_snapshot(issue, comments)
        self.send_tally(candidate, journal, comments, decision.tally)
        final, final_comments = self.fresh(candidate, snapshot, verdict["event"], check_event=True)
        if final is None or final["state"] != "open" or not report(final["title"]):
            raise Deferred("report changed before closure")
        journal["close"] = True
        self.checkpoint.save()
        try:
            final, _ = self.fresh(candidate, vote_snapshot(final, final_comments), verdict["event"], check_event=True)
            if final is None or final["state"] != "open" or not report(final["title"]):
                raise Deferred("report changed before close send")
        except Unknown:
            del journal["close"]
            self.checkpoint.save()
            raise
        try:
            self.github.rest(self.github.root + f"issues/{number}", method="PATCH",
                             payload={"state": "closed", "state_reason": "completed"})
        except Unknown as exc:
            if rejected(exc) or isinstance(exc, NotSent):
                del journal["close"]
                self.checkpoint.save()
            raise

    def visit(self, candidate):
        number = candidate["number"]
        key = candidate_key(candidate)
        journal = self.data["journal"].setdefault(key, {"candidate": candidate})
        if journal["candidate"] != candidate:
            raise Deferred("issue identity differs from prior journal")
        if "verdict" in journal:
            record = self.find_record(number, journal)
            if record:
                self.finish_record(candidate, journal, record)
                return "recorded"
        issue, comments = self.fresh(candidate)
        if issue is None or issue["state"] != "open" or not report(issue["title"]):
            if "verdict" in journal or "tally" in journal:
                raise Deferred("report changed with prior effects unresolved")
            return "skipped"
        decision = evaluate(self.github, issue, self.inputs, comments, utcnow())
        self.metrics["held"] += decision.hold
        self.metrics["objected"] += bool(decision.objections)
        self.metrics["awaiting_confirmation"] += bool(decision.status == "waiting" and not decision.objections
                                                       and not decision.hold and "confirmations" in " ".join(decision.blockers))
        if decision.status == "recorded":
            raise Deferred("open report already has an attributed verdict; maintainer review")
        if LABEL not in {l["name"] for l in issue["labels"]}:
            try:
                self.github.rest(self.github.root + f"issues/{number}/labels",
                                 method="POST", payload={"labels": [LABEL]})
            except GitHubError as exc:
                log("optional_label_failed", issue=number, reason=str(exc))
        if decision.status == "ready":
            self.metrics["ready"] += 1
            record = None
            for attempt in range(2):
                try:
                    self.send_verdict(candidate, journal)
                except (Paused, Deferred):
                    raise
                except Unknown:
                    if "verdict" not in journal:
                        raise
                record = self.find_record(number, journal)
                if record:
                    break
            if not record:
                raise Deferred("guarded verdict deferred after bounded retries")
            self.finish_record(candidate, journal, record)
            return "recorded"
        if "verdict" in journal:
            raise Deferred("previous verdict send must be reconciled before another effect")
        self.send_tally(candidate, journal, comments, decision.tally)
        return decision.status

    def dispatch(self):
        debt = self.data["deploy"]
        if "pending" not in debt or debt.get("attempted_at", 0) > now_epoch() - 1800:
            return
        self.pin()
        debt["attempted_at"] = now_epoch()
        self.checkpoint.save()
        self.github.rest(self.github.root + "actions/workflows/deploy-cloudflare.yml/dispatches",
                         method="POST", payload={"ref": "main"})
        debt["sent"] = debt.pop("pending")
        debt["requested_at"] = now_epoch()
        self.checkpoint.save()
        log("deploy_requested", commit=debt["sent"])

    def slice(self):
        s = self.data
        if s["sweep"] == 0 or (s["complete"] and s["visited"] == len(s["candidates"])):
            if s["sweep"]:
                visible = {candidate_key(c) for c in s["candidates"]} | set(s["retry"]) | set(s["journal"])
                s["visits"] = {n: v for n, v in s["visits"].items() if n in visible}
            s.update(sweep=s["sweep"] + 1, ceiling=None, cursor=None, previous=None, complete=False,
                     candidates=[], visited=0, pages=0, resets=0)
        discovery_failed = False
        phase_failed = False
        while time.monotonic() < self.github.deadline:
            if self.github.blocked_until > time.time():
                break
            before = s["pages"]
            # Reserve a separate opportunity for each side on every loop.
            if not s["complete"] and not discovery_failed:
                try:
                    self.discover()
                except FenceLost:
                    raise
                except Unknown as exc:
                    discovery_failed = True
                    log("discovery_deferred", reason=str(exc))
            if not phase_failed and "pending" in s["deploy"]:
                try:
                    self.dispatch()
                except (FenceLost, ActivationPaused):
                    raise
                except Unknown as exc:
                    phase_failed = True
                    log("deploy_deferred", reason=str(exc))
            if (self.github.calls["core"] >= 96 or self.github.calls["writes"] >= 24
                    or self.github.headroom.get("core", (0, 0))[0] <= 300):
                break
            candidate = next_candidate(s)
            if candidate is None:
                if s["complete"] or discovery_failed or s["pages"] == before:
                    break
                continue
            key = candidate_key(candidate)
            # A journal save can advance the first-visit cursor before the
            # effect finishes. Include a retry in that very same snapshot.
            previous_retry = s["retry"].get(key, {})
            if previous_retry.get("due", 0) > now_epoch():
                self.metrics["in_backoff"] += 1
                continue
            s["retry"][key] = {"candidate": candidate, "tries": previous_retry.get("tries", 0),
                               "due": now_epoch() + 120}
            try:
                status = self.visit(candidate)
                s["retry"].pop(key, None)
                s["journal"].pop(key, None)
                previous = s["visits"].get(key, [now_epoch(), 0])
                s["visits"][key] = [previous[0], now_epoch()]
                self.metrics[status] += 1
            except (FenceLost, ActivationPaused):
                raise
            except (Unknown, KeyError, TypeError, ValueError) as exc:
                deferred(s, candidate)
                journal = s["journal"].get(key, {})
                if set(journal) == {"candidate"}:
                    s["journal"].pop(key)
                self.metrics["deferred"] += 1
                log("report_deferred", issue=candidate["number"], reason=str(exc))
                if isinstance(exc, Paused):
                    break
        if not phase_failed and "pending" in s["deploy"]:
            try:
                self.dispatch()
            except (FenceLost, ActivationPaused):
                raise
            except Unknown as exc:
                log("deploy_deferred", reason=str(exc))
        self.metrics["pending_intents"] = len(s["journal"])


def candidate_telemetry(state, candidate):
    visit = state["visits"].get(candidate_key(candidate))
    return dict(candidate, first_observed=visit[0] if visit else None,
                last_evaluation=visit[1] if visit else None)


def trusted_context():
    if os.environ.get("DRY_RUN") == "1":
        raise Paused("DRY_RUN=1")
    repo = os.environ.get("REPO", "")
    run, attempt = os.environ.get("GITHUB_RUN_ID", ""), os.environ.get("GITHUB_RUN_ATTEMPT", "")
    if (os.environ.get("GITHUB_ACTIONS") != "true" or os.environ.get("GITHUB_REPOSITORY") != repo
            or os.environ.get("GITHUB_WORKFLOW_REF") != f"{repo}/{BACKLOG}"
            or os.environ.get("GITHUB_JOB") != "merge" or not run.isdigit() or not attempt.isdigit()):
        raise Paused("trusted backlog context required")
    try:
        fd = int(os.environ["OMA_REVIEW_LOCK_FD"])
        if not os.path.samestat(os.fstat(fd), os.stat(os.environ["OMA_REVIEW_LOCK_PATH"])):
            raise ValueError
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except (KeyError, OSError, ValueError) as exc:
        raise Paused("review runner lock not held") from exc
    return repo, {"run": run, "attempt": attempt, "nonce": uuid.uuid4().hex}


def acquire(checkpoint, github, owner):
    prior = checkpoint.data["owner"]
    if prior is not None and (prior["run"], prior["attempt"]) != (owner["run"], owner["attempt"]):
        path = github.root + f"actions/runs/{prior['run']}/attempts/{prior['attempt']}"
        actual = github.rest(path)
        if (str(actual.get("id")) != prior["run"] or str(actual.get("run_attempt")) != prior["attempt"]
                or actual.get("status") != "completed" or actual.get("path") != ".github/workflows/backlog.yml"):
            raise Paused("previous exact backlog run attempt is not verified complete")
    checkpoint.data["owner"] = owner
    checkpoint.save()


def run():
    try:
        repo, owner = trusted_context()
        snapshot = Path(os.environ["OMA_REVIEW_SNAPSHOT"])
        elapsed = max(0, now_epoch() - int(os.environ["OMA_REVIEW_STARTED"]))
        seconds = 240 - elapsed
        if seconds <= 0:
            raise Paused("snapshot consumed the time budget")
        github = GitHub(repo, seconds, apply=True)
        checkout = LocalGit(os.environ["OMA_REVIEW_CHECKOUT"], seconds)
        expected_origin = f"https://github.com/{repo}"
        if checkout.call("config", "--local", "--get", "remote.origin.url").rstrip("/") not in (
            expected_origin, expected_origin + ".git"
        ):
            raise Paused("unexpected checkout origin")
        header = checkout.call("config", "--local", "--get", CHECKOUT_HEADER)
        if not header.lower().startswith("authorization: basic "):
            raise Paused("checkout authorization header missing")
        git_dir = snapshot / "review.git"
        git = RemoteGit(git_dir, expected_origin + ".git", seconds, header)
        seed = json.loads((snapshot / "pins.json").read_text())
        github.rate_limits()
        main = github.rest(github.root + "git/ref/heads/main")["object"]["sha"]
        if not OID.fullmatch(main):
            raise Paused("malformed main head")
        git.fetch(main)
        cache = InputCache(git, (snapshot, seed))
        inputs = cache.at(main, require_marker=True)
        checkpoint = Checkpoint(git)
        if checkpoint.data["backoff"] > now_epoch():
            raise Paused("durable GitHub rate backoff in effect")
        acquire(checkpoint, github, owner)
        worker = Worker(github, git, cache, checkpoint, inputs)
        try:
            worker.slice()
        finally:
            s = checkpoint.data
            s["backoff"] = int(github.blocked_until)
            s["owner"] = None
            if not checkpoint.fenced:
                checkpoint.save()
            pending = s["candidates"][s["visited"]:]
            log("slice", revision=worker.inputs.head, owner=owner["run"] + "/" + owner["attempt"],
                checkpoint=checkpoint.head, sweep=s["sweep"], cursor=s["cursor"], pages=s["pages"],
                discovery_complete=s["complete"], first_visits=s["visited"], candidates=len(s["candidates"]),
                oldest_unvisited=pending[0] if pending else None,
                oldest_candidate=candidate_telemetry(s, s["candidates"][0]) if s["candidates"] else None,
                retries=len(s["retry"]),
                oldest_retry_due=min((r["due"] for r in s["retry"].values()), default=None),
                deploy=s["deploy"], counts=worker.metrics, calls=github.calls,
                headroom={k: github.headroom.get(k) for k in ("core", "graphql", "search")},
                elapsed=now_epoch() - int(os.environ["OMA_REVIEW_STARTED"]))
        return 0
    except (Unknown, OSError, ValueError, KeyError, TypeError) as exc:
        log("slice_stopped", reason=str(exc))
        return 1
