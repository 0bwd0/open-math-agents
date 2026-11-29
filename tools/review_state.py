"""Pinned policy inputs and the community review worker's Git checkpoint."""

import gzip
import json
import math
import os
import re
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from review_github import Paused, Unknown
from review_vote import CR_PATH, SE_PATH, issue_number

STATE_REF = "refs/heads/community-review-state"
MARKER = ".github/community-review-bot"
MAINTAINER = "content/open_review.json"
OVERRIDES = "data/status_overrides.json"
CATALOGUE = ("data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz",
             "content/proposals")
CHECKOUT_HEADER = "http.https://github.com/.extraheader"
OID = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")


class FenceLost(Paused):
    """The acknowledged remote checkpoint lease could not be preserved."""


class ActivationPaused(Paused):
    """The pinned production revision does not enable apply."""


class GitError(Unknown):
    def __init__(self, command, status):
        self.status = status
        super().__init__(f"git {command} failed ({status})")


class LocalGit:
    def __init__(self, root, time_budget):
        self.root = Path(root)
        self.deadline = time.monotonic() + time_budget
        self.config_args = []
        self.env = {}

    def call(self, *args, raw=False, finalize=False, stdin=None):
        time_left = 12 if finalize else min(12, self.deadline - time.monotonic())
        if time_left <= 0:
            raise Paused("Git operation deadline")
        try:
            result = subprocess.run(
                ["git", "-C", str(self.root), *self.config_args, *args], input=stdin,
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                env={**os.environ, "GIT_TERMINAL_PROMPT": "0", **self.env}, timeout=time_left,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise Unknown(f"git {args[0]} transport interrupted") from exc
        if result.returncode:
            raise GitError(args[0], result.returncode)
        return result.stdout if raw else result.stdout.decode().strip()

    def tree(self, head, *paths):
        output = self.call("ls-tree", "-z", head, "--", *paths, raw=True)
        return parse_tree(output)

    def blob(self, oid):
        return self.call("cat-file", "blob", oid, raw=True)


def parse_tree(data):
    paths = {}
    for row in data.rstrip(b"\0").split(b"\0") if data else []:
        meta, path = row.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        paths[path.decode()] = oid
    return paths


class RemoteGit(LocalGit):
    def __init__(self, root, origin, time_budget, header=None):
        super().__init__(root, time_budget)
        self.root.mkdir(parents=True, exist_ok=True)
        if header:
            self.config_args = ["--config-env=" + CHECKOUT_HEADER + "=OMA_REVIEW_GIT_HEADER"]
            self.env["OMA_REVIEW_GIT_HEADER"] = header
        self.call("init", "-q", "--bare")
        self.call("config", "remote.origin.url", origin)
        self.call("config", "remote.origin.promisor", "true")
        self.call("config", "remote.origin.partialclonefilter", "blob:none")

    def resolve(self, ref, finalize=False):
        try:
            row = self.call("ls-remote", "--exit-code", "--refs", "origin", ref, finalize=finalize)
        except GitError as exc:
            if exc.status == 2:
                return None
            raise
        fields = row.split("\t")
        if len(fields) != 2 or not OID.fullmatch(fields[0]) or fields[1] != ref:
            raise Unknown("malformed remote ref")
        return fields[0]

    def fetch(self, rev, depth=1, filtered=True):
        filt = ["--filter=blob:none"] if filtered else []
        self.call("fetch", "-q", "--no-tags", "--no-write-fetch-head", f"--depth={depth}", *filt, "origin", rev)

    def direct_child(self, parent, text):
        blob = self.call("hash-object", "-w", "--stdin", stdin=text, finalize=True)
        tree = self.call("mktree", stdin=f"100644 blob {blob}\tcheckpoint.json\n".encode(), finalize=True)
        parents = ["-p", parent] if parent else []
        commit = self.call("-c", "user.name=Community review bot", "-c",
                           "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                           "commit-tree", tree, *parents, "-m", "Save community review checkpoint", finalize=True)
        actual = self.call("cat-file", "commit", commit, finalize=True)
        found = [line[7:] for line in actual.split("\n\n", 1)[0].splitlines() if line.startswith("parent ")]
        if found != ([parent] if parent else []):
            raise Unknown("checkpoint is not a direct child")
        return commit

    def publish(self, old, new):
        try:
            self.call("push", "--porcelain", f"--force-with-lease={STATE_REF}:{old or ''}",
                      "origin", f"{new}:{STATE_REF}", finalize=True)
        except Unknown:
            if self.resolve(STATE_REF, finalize=True) != new:
                raise Paused("checkpoint lease failed or acknowledgement unknown")

    def first_successor(self, expected, current):
        """Read only the bounded, pinned first-parent path."""
        if current == expected:
            return None
        self.fetch(current, depth=128)
        commits = self.call("rev-list", "--first-parent", "--max-count=128", current).splitlines()
        if expected not in commits:
            raise Unknown("expected head not found in bounded first-parent history")
        return commits[commits.index(expected) - 1]


def empty_state():
    return {"version": 1, "owner": None, "sweep": 0, "ceiling": None, "cursor": None,
            "previous": None, "complete": False, "pages": 0, "resets": 0, "candidates": [],
            "visited": 0, "turn": 0, "retry": {}, "journal": {}, "visits": {}, "deploy": {},
            "backoff": 0}


def validate_state(data):
    try:
        required = empty_state()
        if type(data) is not dict or set(data) != set(required) or data["version"] != 1:
            raise ValueError
        for key, sample in required.items():
            if sample is not None and type(data[key]) is not type(sample):
                raise ValueError
        for key in ("ceiling", "cursor", "previous"):
            if data[key] is not None and not isinstance(data[key], str):
                raise ValueError
        owner = data["owner"]
        if owner is not None and (set(owner) != {"run", "attempt", "nonce"}
                                  or not all(isinstance(v, str) and v for v in owner.values())
                                  or not owner["run"].isdigit() or not owner["attempt"].isdigit()):
            raise ValueError
        candidates = data["candidates"]
        if not (0 <= data["visited"] <= len(candidates) and 0 <= data["turn"] <= 3):
            raise ValueError
        nums, nodes = set(), set()
        for row in candidates:
            verify_candidate(row)
            if row["number"] in nums or row["node"] in nodes:
                raise ValueError
            nums.add(row["number"])
            nodes.add(row["node"])
        for number, row in data["retry"].items():
            verify_candidate(row["candidate"])
            if str(row["candidate"]["number"]) != number or type(row["due"]) is not int or type(row["tries"]) is not int:
                raise ValueError
        for number, journal in data["journal"].items():
            verify_candidate(journal["candidate"])
            if str(journal["candidate"]["number"]) != number:
                raise ValueError
            if "verdict" in journal:
                verdict = journal["verdict"]
                if (not OID.fullmatch(verdict["parent"]) or verdict["path"] not in (CR_PATH, SE_PATH)
                        or not DIGEST.fullmatch(verdict["entry"]) or not DIGEST.fullmatch(verdict["report"])
                        or not isinstance(verdict["pid"], str) or verdict["bucket"] not in ("checked", "flagged", "known", "entries")
                        or (verdict["event"] is not None and type(verdict["event"]) is not int)
                        or (verdict["commit"] is not None and not OID.fullmatch(verdict["commit"]))):
                    raise ValueError
            if "tally" in journal:
                tally = journal["tally"]
                if not DIGEST.fullmatch(tally["body"]) or (tally["id"] is not None and type(tally["id"]) is not int):
                    raise ValueError
            if "close" in journal and ("verdict" not in journal or journal["close"] is not True):
                raise ValueError
        if any(k not in ("pending", "sent", "requested_at", "attempted_at") for k in data["deploy"]):
            raise ValueError
        for k in ("pending", "sent"):
            if k in data["deploy"] and not OID.fullmatch(data["deploy"][k]):
                raise ValueError
        for k in ("requested_at", "attempted_at"):
            if k in data["deploy"] and type(data["deploy"][k]) is not int:
                raise ValueError
    except (KeyError, TypeError, ValueError, AttributeError) as exc:
        raise Paused("malformed or unsupported review checkpoint") from exc


def verify_candidate(row):
    if (type(row["number"]) is not int or row["number"] < 1
            or not isinstance(row["node"], str) or not row["node"] or not isinstance(row["created"], str)):
        raise ValueError


class Checkpoint:
    def __init__(self, git):
        self.git = git
        self.fenced = False
        self.head = git.resolve(STATE_REF)
        if self.head is None:
            raise Paused("checkpoint branch absent; operator recovery required")
        git.fetch(self.head, filtered=False)
        try:
            self.data = json.loads(git.call("show", f"{self.head}:checkpoint.json", raw=True))
        except (Unknown, ValueError) as exc:
            raise Paused("checkpoint unreadable; operator recovery required") from exc
        validate_state(self.data)

    def save(self):
        if self.fenced:
            raise FenceLost("checkpoint lease lost")
        try:
            validate_state(self.data)
            snapshot = json.dumps(self.data, ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
            new = self.git.direct_child(self.head, snapshot)
            self.git.publish(self.head, new)
        except Unknown as exc:
            self.fenced = True
            raise FenceLost("checkpoint could not advance; no further effects permitted") from exc
        self.head = new


@dataclass
class Inputs:
    git: LocalGit
    head: str
    ids: set
    reviewed: dict
    community: dict
    settled: dict
    step_disproofs: bool = False
    kinds: dict = None
    fame: dict = None

    def has_proof(self, pid):
        return bool(self.git.tree(self.head, f"proofs/{pid}.lean"))

    def proof_authors(self, github, pid):
        from urllib.parse import urlencode
        query = urlencode({"sha": self.head, "path": f"proofs/{pid}.lean", "per_page": 100})
        # Preserve the existing latest-100-commit proof-author rule.
        rows = github.rest(github.root + "commits?" + query)
        if not isinstance(rows, list) or not rows:
            raise Unknown("could not read proof authors")
        return {(row.get("author") or {}).get("login", "").lower() for row in rows} - {""}

    def source(self, number, repo):
        matches = []
        for path, data, buckets in ((CR_PATH, self.community, ("flagged", "known", "checked")),
                                    (SE_PATH, self.settled, ("entries",))):
            for bucket in buckets:
                for pid, entry in data.get(bucket, {}).items():
                    if issue_number(entry.get("issue"), repo) == number:
                        matches.append((path, bucket, pid, entry))
        return matches


class InputCache:
    def __init__(self, git, seed=None):
        self.git = git
        self.seed = seed
        self.catalogues = {}
        self.parsed = {}

    def read(self, path, oid):
        if self.seed and self.seed[1].get(path) == oid:
            try:
                return (self.seed[0] / path).read_bytes()
            except OSError:
                pass
        return self.git.blob(oid)

    def parse(self, path, oid):
        if oid not in self.parsed:
            raw = self.read(path, oid)
            self.parsed[oid] = json.loads(gzip.decompress(raw) if path.endswith(".gz") else raw)
        return self.parsed[oid]

    def at(self, head, signoff=False, require_marker=False):
        paths = self.git.tree(head, *CATALOGUE, MAINTAINER, CR_PATH, SE_PATH, MARKER, OVERRIDES,
                              "tools/step-disproofs-enabled")
        marker = paths.get(MARKER)
        if require_marker and (not marker or self.read(MARKER, marker) not in (b"enabled", b"enabled\n")):
            raise ActivationPaused("community review paused at " + head)
        try:
            key = tuple(paths.get(p) for p in CATALOGUE)
            if key not in self.catalogues:
                self.catalogues[key] = self.catalogue(head, paths)
            kinds, fame, upstream_settled = self.catalogues[key]
            reviewed = self.parse(MAINTAINER, paths[MAINTAINER])
            community = self.parse(CR_PATH, paths[CR_PATH])
            settled = self.parse(SE_PATH, paths[SE_PATH])
            reviewed = check_buckets(reviewed, ("confirmed", "flagged"), ("known",))
            community = check_buckets(community, ("flagged", "known"), ("checked",))
            settled = check_buckets(settled, ("entries",))
            inputs = Inputs(self.git, head, set(kinds), reviewed, community, settled,
                            "tools/step-disproofs-enabled" in paths, kinds, fame)
            if signoff:
                overrides = self.parse(OVERRIDES, paths[OVERRIDES])["entries"]
                inputs.kinds = {pid: ("known" if pid in upstream_settled and not inputs.has_proof(pid) else kind)
                                for pid, kind in kinds.items()}
                for row in overrides:
                    if row["status"] == "solved":
                        inputs.kinds.pop(row["id"], None)
            return inputs
        except (KeyError, AttributeError, OSError, TypeError, ValueError) as exc:
            raise Unknown("pinned review or catalogue data invalid or missing") from exc

    def catalogue(self, head, paths):
        kinds, fame, upstream_settled = {}, {}, set()
        for path in CATALOGUE[:2]:
            for row in self.parse(path, paths[path])["problems"]:
                pid, kind = row["id"], row["kind"]
                kinds[pid], fame[pid] = kind, catalogue_fame(row)
                if (path == CATALOGUE[0] and kind == "open"
                        and re.match(r"^(proved|disproved|solved)\b", row.get("erdosState") or "")
                        and not re.search(r"\.variants?\.", pid)):
                    upstream_settled.add(pid)
        for row in self.parse(CATALOGUE[2], paths[CATALOGUE[2]])["rows"]:
            kinds[row[0]], fame[row[0]] = "unformalized", row[7]
        for row in self.parse(CATALOGUE[3], paths[CATALOGUE[3]])["rows"]:
            pid = f"mo-{row[0]}"
            kinds.setdefault(pid, "unformalized")
            fame.setdefault(pid, 33 + min(35, row[4] // 4))
        proposals = self.git.tree(head, CATALOGUE[4] + "/")
        for path, oid in proposals.items():
            if path.endswith(".json"):
                row = self.parse(path, oid)
                kinds[row.get("id", Path(path).stem)] = "unformalized"
                fame[row.get("id", Path(path).stem)] = 40
        return kinds, fame, upstream_settled


def check_buckets(data, required, optional=()):
    if not isinstance(data, dict):
        raise ValueError("invalid review data")
    for bucket in required + optional:
        records = data[bucket] if bucket in required else data.get(bucket, {})
        if not isinstance(records, dict) or any(not isinstance(row, dict) for row in records.values()):
            raise ValueError("invalid review bucket")
    return data


def catalogue_fame(row):
    bases = {"Millennium Prize": 100, "Hilbert's Problems": 95, "Wikipedia": 85,
             "Green's 100 Open Problems": 78, "Kourovka Notebook": 60, "MathOverflow": 58,
             "Erdős Problems": 62, "OEIS": 42, "Wikipedia list (not formalized)": 80,
             "Open Problem Garden": 45, "Erdős Problems (not formalized)": 58}
    result = bases.get(row.get("source"), 50)
    prize = re.search(r"[$£](\d+)", (row.get("prize") or "").replace(",", ""))
    if prize:
        result += min(18, 4 * math.log10(1 + int(prize[1])))
    result += 8 * (row.get("stars") or 0)
    result += min(10, 3 * math.log10(1 + (row.get("cites") or 0)))
    result += min(6, (row.get("forumPosts") or 0) / 5)
    if re.search(r"\.variants?\.|\.parts?\.", row.get("decl") or ""):
        result -= 8
    if row["kind"] == "warmup":
        result -= 20
    return max(1, min(100, math.floor(result + 0.5)))
