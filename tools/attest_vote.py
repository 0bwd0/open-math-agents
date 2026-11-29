#!/usr/bin/env python3
"""Community attestation fast lane. Trusted stage: run from main by tools/attest_lane.sh (the merger). It never checks
out or runs pull request code: the proof is read through the API as a blob, only to hash it.

Off unless the first word of .github/community-attest is "on" (settings: see that file).

A pull request that adds exactly one new file proofs/<id>.lean is handed to the merger WITHOUT waiting for check-proof
(tools/verdict_one.sh still re-runs the linter from main and every merge rule) when
  - at least `attesters` distinct people posted a comment line "/verified <hash>", where <hash> is the sha256
    (`sha256sum proofs/<id>.lean`) or the git blob sha (`git hash-object proofs/<id>.lean`) of the file at the current head;
  - each of them passes tools/proposal_vote.py `qualifies` (user account at least MIN_ACCOUNT_DAYS old, merged pull
    request or write access), is "historically trustworthy" (at least `min_merged` merged pull requests here, not
    counting those merged by this lane; write access counts as trusted), is not flagged by a failed re-check, and is
    neither the author nor the author or committer of any commit of the pull request;
  - no qualifying person's latest command is "/object" (it blocks until that person posts /verified or /withdraw);
  - no "attest-hold" label, not a draft, not in tools/merger_hold.txt, no check-proof run or batch rejection refused
    this head (a green check-proof run leaves it to the normal path).
Such a merge is labelled community-verified and recorded as PENDING in content/community_attested.json: the site shows
"Community-verified · Lean re-check pending" and the contributor is NOT credited yet. attest-recheck.yml re-checks
pending files with Lean (low priority); `apply` then credits the accepted ones and, for a refusal, marks it failed,
flags its attesters (they stop counting) and has the lane remove the file from main.

Subcommands:
  scan                          candidates, one TSV line each: pr head path sha256 attesters (and the tally comments)
  reconcile                     record every merged community-verified pull request missing from the JSON as pending
  apply RESULTS.jsonl RUN_ID    apply a re-check artifact; prints "credit PR", "fail PR attesters reason", "revert PR path sha256"
  reverted PR...                mark failed entries as removed from main
  pending FILE MAX              (no API: used by the re-check job) pending entries, oldest first: pr head path sha256
Env: GH_TOKEN, REPO, ATTEST_FLAG (default .github/community-attest next to tools/). Optional: DRY_RUN=1.
"""
import base64
import datetime as dt
import hashlib
import json
import os
import re
import sys
import urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
FLAG = os.environ.get("ATTEST_FLAG", os.path.join(ROOT, ".github", "community-attest"))
PATH = "content/community_attested.json"
MARK = "<!-- community-attest-tally -->"
LABEL, HOLD = "community-verified", "attest-hold"
DEFAULTS = {"attesters": 3, "min_merged": 5, "max_per_pass": 15, "recheck_max": 25}
FILE_RE = re.compile(r"proofs/[A-Za-z0-9_.'-]+\.lean")
CMD = re.compile(r"^[ \t]*/(verified|object|withdraw)\b[ \t]*([0-9a-fA-F]{64}|[0-9a-fA-F]{40})?[ \t]*", re.M)


def config(path=FLAG):
    """(mode, settings). Anything unreadable or unknown means off; settings are clamped to safe minimums."""
    mode, cfg = None, dict(DEFAULTS)
    try:
        lines = open(path, encoding="utf-8").read().splitlines()
    except OSError:
        return "off", cfg
    for line in lines:
        for tok in line.split("#", 1)[0].split():
            if "=" in tok:
                k, v = tok.split("=", 1)
                if k in cfg and v.isdigit():
                    cfg[k] = int(v)
            elif mode is None:
                mode = tok.lower()
    cfg["attesters"] = max(2, cfg["attesters"])
    cfg["min_merged"] = max(1, cfg["min_merged"])
    return ("on" if mode == "on" else "off"), cfg


def hashes(data):
    """The two accepted spellings of a file's identity: sha256 of its bytes, git blob sha."""
    return {hashlib.sha256(data).hexdigest(), hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()}


def commands(comments):
    """Latest command of each human commenter: {login_lower: (kind, hash, login)}."""
    latest = {}
    for c in sorted(comments, key=lambda c: (c.get("created_at") or "", c.get("id") or 0)):
        u = c.get("user") or {}
        if u.get("type") != "User" or not u.get("login"):
            continue
        for m in CMD.finditer(c.get("body") or ""):
            kind, h = m.group(1), (m.group(2) or "").lower()
            if kind == "verified" and not h:
                continue
            latest[u["login"].lower()] = (kind, h, u["login"])
    return latest


def decide(author, excluded, data, comments, trusted, qualifies, need):
    """(attesters, objections, ignored). trusted/qualifies: login -> (ok, why)."""
    ok_hashes = hashes(data)
    attesters, objections, ignored = [], [], []
    for low, (kind, h, login) in sorted(commands(comments).items()):
        if low == author.lower() or low in excluded:
            if kind == "verified":
                ignored.append(f"@{login} (author or committer of this pull request)")
            continue
        if kind == "object":
            ok, _ = qualifies(login)
            if ok:
                objections.append(f"@{login}")
            continue
        if kind != "verified":
            continue
        if h not in ok_hashes:
            ignored.append(f"@{login} (hash does not match the file at the current head)")
            continue
        ok, why = trusted(login)
        (attesters if ok else ignored).append(login if ok else f"@{login} ({why})")
    return attesters, objections, ignored


# ---- API side (merger) -------------------------------------------------------------------------------------------------
def _api():
    sys.path.insert(0, HERE)
    os.environ.setdefault("MIN_ACCOUNT_DAYS", "60")
    import review_vote as rv  # noqa: E402  (reuses proposal_vote: api, qualifies, REPO, DRY; get_file, put_file)
    return rv


def now():
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def scan():
    mode, cfg = config()
    if mode != "on":
        print("community attestation is off", file=sys.stderr)
        return
    rv = _api()
    pv, api, REPO = rv.pv, rv.api, rv.REPO
    data, _ = rv.get_file(PATH)
    flagged = {k.lower() for k in (data.get("flagged") or {})}
    hold = set()
    try:
        hold = {re.sub(r"[^0-9]", "", l.split("#")[0]) for l in open(os.path.join(HERE, "merger_hold.txt"))} - {""}
    except OSError:
        pass
    _trust = {}

    def trusted(login):
        low = login.lower()
        if low not in _trust:
            ok, why = pv.qualifies(login)
            if ok and low in flagged:
                ok, why = False, "flagged by a failed Lean re-check"
            elif ok and why != "maintainer":
                q = f"repo:{REPO} is:pr is:merged author:{login} -label:{LABEL}"
                n = api(f"search/issues?q={urllib.parse.quote(q)}&per_page=1")["total_count"]
                ok, why = n >= cfg["min_merged"], f"{n} of the {cfg['min_merged']} merged pull requests needed"
            _trust[low] = (ok, why)
        return _trust[low]

    q = f'repo:{REPO} is:pr is:open in:comments "/verified" -label:{HOLD} draft:false'
    items = api(f"search/issues?q={urllib.parse.quote(q)}&sort=updated&order=desc&per_page={cfg['max_per_pass']}")["items"]
    for it in items:
        num = it["number"]
        try:
            row = process(rv, num, cfg, trusted, hold)
        except Exception as e:  # one bad pull request must not stop the others
            print(f"#{num}: error {str(e)[:200]}", file=sys.stderr)
            continue
        if row:
            print("\t".join(row))


def process(rv, num, cfg, trusted, hold):
    api, REPO = rv.api, rv.REPO
    pr = api(f"repos/{REPO}/pulls/{num}")
    if pr["state"] != "open" or pr["base"]["ref"] != "main" or pr.get("draft"):
        return None
    labels = {l["name"] for l in pr.get("labels", [])}
    author, head = pr["user"]["login"], pr["head"]["sha"]
    blockers = []
    if HOLD in labels:
        blockers.append("on hold (label attest-hold)")
    if str(num) in hold:
        blockers.append("held by a maintainer (tools/merger_hold.txt)")
    files = api(f"repos/{REPO}/pulls/{num}/files?per_page=5") or []
    if len(files) != 1 or files[0]["status"] != "added" or not FILE_RE.fullmatch(files[0]["filename"]):
        print(f"#{num}: not a single new proofs/<id>.lean: not for this lane", file=sys.stderr)
        return None
    path = files[0]["filename"]
    # the bytes at the pinned head (verdict_one.sh merges exactly that commit's blob, and skips a head that moved)
    blob = api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref={head}")
    if blob.get("size", 0) > 512000 or blob.get("encoding") != "base64":
        return None
    data = base64.b64decode(blob["content"])
    comments = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    commits = api(f"repos/{REPO}/pulls/{num}/commits?per_page=100", paginate=True) or []
    excluded = set()
    for c in commits:
        for who in (c.get("author"), c.get("committer")):
            if who and who.get("login") and who.get("login") != "web-flow":
                excluded.add(who["login"].lower())
    head_date = ((commits[-1].get("commit") or {}).get("committer") or {}).get("date", "") if commits else ""
    runs = (api(f"repos/{REPO}/actions/runs?head_sha={head}&event=pull_request&per_page=30") or {}).get("workflow_runs", [])
    checks = [r for r in runs if r.get("name") == "check-proof" and r.get("status") == "completed"]
    if any(r.get("conclusion") == "success" for r in checks):
        print(f"#{num}: Lean already accepted this head: the normal path merges it", file=sys.stderr)
        return None
    if any(r.get("conclusion") == "failure" for r in checks):
        blockers.append("check-proof refused this commit")
    if any((c.get("user") or {}).get("type") == "Bot" and "**REJECTED**" in (c.get("body") or "")
           and (c.get("created_at") or "") >= head_date for c in comments):
        blockers.append("the checker rejected this commit")
    attesters, objections, ignored = decide(author, excluded, data, comments, trusted, rv.pv.qualifies, cfg["attesters"])
    if len(attesters) < cfg["attesters"]:
        blockers.append(f"{len(attesters)} of {cfg['attesters']} trusted attestations")
    if objections:
        blockers.append("objection by " + ", ".join(objections))
    sha = hashlib.sha256(data).hexdigest()
    lines = [MARK, "**Community attestation (fast lane)**\n",
             f"- File: `{path}`, sha256 `{sha}`",
             f"- Trusted attestations: {len(attesters)}/{cfg['attesters']}" + (" (" + ", ".join("@" + a for a in attesters) + ")" if attesters else "")]
    if objections:
        lines.append("- Objections: " + ", ".join(objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", f"Who can attest: a GitHub account at least {os.environ.get('MIN_ACCOUNT_DAYS', '60')} days old with at least "
              f"{cfg['min_merged']} merged pull requests here, not the author or a committer, never flagged by a failed re-check. "
              "Check the file locally with Lean (`tools/oma.sh` / `tools/check.sh`), then post a line `/verified <sha256 of the file>`. "
              "Post `/object` to block, `/withdraw` to take yours back. A merge through this lane shows as *community-verified, "
              "Lean re-check pending* and is credited only after the Lean re-check; a failed re-check removes it and flags every attester.", ""]
    lines.append(("Waiting:\n" + "\n".join(f"- {b}" for b in blockers)) if blockers else "All conditions met: handed to the merger.")
    if attesters or ignored or objections:
        try:
            tally(rv, num, comments, "\n".join(lines))
        except Exception as e:  # the tally is information only
            print(f"#{num}: tally not updated ({str(e)[:120]})", file=sys.stderr)
    if blockers:
        print(f"#{num}: waiting ({'; '.join(blockers)[:200]})", file=sys.stderr)
        return None
    return [str(num), head, path, sha, ",".join(attesters)]


def tally(rv, num, comments, body):
    if rv.DRY:
        print(f"--- #{num} ---\n{body}\n", file=sys.stderr)
        return
    mine = [c for c in comments if MARK in (c.get("body") or "") and (c.get("user") or {}).get("type") == "Bot"]
    if mine:
        if mine[-1]["body"] != body:
            rv.api(f"repos/{rv.REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        rv.api(f"repos/{rv.REPO}/issues/{num}/comments", "POST", {"body": body})


def load(rv):
    data, sha = rv.get_file(PATH)
    for k in ("pending", "confirmed", "failed", "flagged"):
        data.setdefault(k, {})
    data.setdefault("runs", [])
    return data, sha


def save(rv, data, sha, msg):
    if rv.DRY:
        print(json.dumps(data, indent=1)[:2000], file=sys.stderr)
        return
    rv.put_file(PATH, data, sha, msg)


def reconcile():
    rv = _api()
    api, REPO = rv.api, rv.REPO
    data, sha = load(rv)
    known = set(data["pending"]) | set(data["confirmed"]) | set(data["failed"])
    q = f"repo:{REPO} is:pr is:merged label:{LABEL}"
    items = api(f"search/issues?q={urllib.parse.quote(q)}&sort=updated&order=desc&per_page=50")["items"]
    added = []
    for it in items:
        num = str(it["number"])
        if num in known:
            continue
        try:
            pr = api(f"repos/{REPO}/pulls/{num}")
            files = api(f"repos/{REPO}/pulls/{num}/files?per_page=5") or []
            if not pr.get("merged") or len(files) != 1 or not FILE_RE.fullmatch(files[0]["filename"]):
                continue
            blob = base64.b64decode(api(f"repos/{REPO}/git/blobs/{files[0]['sha']}")["content"])
            comments = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
            ok_hashes = hashes(blob)
            author = pr["user"]["login"]
            att = sorted(login for low, (k, h, login) in commands(comments).items()
                         if k == "verified" and h in ok_hashes and low != author.lower())
            path = files[0]["filename"]
            data["pending"][num] = {"id": path[len("proofs/"):-len(".lean")], "path": path, "head": pr["head"]["sha"],
                                    "sha256": hashlib.sha256(blob).hexdigest(), "author": author, "attesters": att,
                                    "merged_at": pr.get("merged_at"), "date": now()}
            added.append(num)
        except Exception as e:
            print(f"#{num}: error {str(e)[:200]}", file=sys.stderr)
    if added:
        save(rv, data, sha, f"Community attestation: {len(added)} pending Lean re-check (#{', #'.join(added)})")
    print(f"reconcile: {len(added)} recorded", file=sys.stderr)


def apply(results, run_id):
    rv = _api()
    data, sha = load(rv)
    out = []
    if run_id not in data["runs"]:
        for line in open(results, encoding="utf-8"):
            try:
                r = json.loads(line)
                pr, h, verdict = str(int(r["pr"])), str(r["sha256"]), str(r["verdict"])
            except Exception:
                continue
            e = data["pending"].get(pr)
            if not e or e.get("sha256") != h:
                continue   # the artifact can only settle what is pending, for that exact file
            if verdict == "accepted":
                data["confirmed"][pr] = dict(e, rechecked=now(), run=run_id)
                del data["pending"][pr]
                out.append(f"credit\t{pr}")
            elif verdict == "rejected":
                reason = re.sub(r"\s+", " ", str(r.get("reason", "")))[:300]
                data["failed"][pr] = dict(e, rechecked=now(), run=run_id, reason=reason, reverted=False)
                del data["pending"][pr]
                for a in e.get("attesters", []):
                    data["flagged"][a.lower()] = {"pr": int(pr), "date": now()}
                out.append(f"fail\t{pr}\t{','.join(e.get('attesters', []))}\t{reason}")
        data["runs"] = (data["runs"] + [run_id])[-50:]
        save(rv, data, sha, f"Community attestation: Lean re-check run {run_id}")
    for pr, e in data["failed"].items():
        if not e.get("reverted"):
            out.append(f"revert\t{pr}\t{e['path']}\t{e['sha256']}")
    print("\n".join(out))


def reverted(prs):
    rv = _api()
    data, sha = load(rv)
    done = [p for p in prs if p in data["failed"] and not data["failed"][p].get("reverted")]
    for p in done:
        data["failed"][p]["reverted"] = True
    if done:
        save(rv, data, sha, f"Community attestation: removed after a failed Lean re-check (#{', #'.join(done)})")


def pending(path, limit):
    try:
        data = json.load(open(path, encoding="utf-8"))
    except Exception:
        return
    rows = sorted((e.get("date", ""), pr, e) for pr, e in (data.get("pending") or {}).items())
    for _, pr, e in rows[:limit]:
        if pr.isdigit() and re.fullmatch(r"[0-9a-f]{40}", e.get("head", "")) and FILE_RE.fullmatch(e.get("path", "")) \
                and re.fullmatch(r"[0-9a-f]{64}", e.get("sha256", "")):
            print("\t".join([pr, e["head"], e["path"], e["sha256"]]))


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "scan":
        scan()
    elif cmd == "reconcile":
        reconcile()
    elif cmd == "apply":
        apply(sys.argv[2], str(int(sys.argv[3])))
    elif cmd == "reverted":
        reverted([p for p in sys.argv[2:] if p.isdigit()])
    elif cmd == "pending":
        pending(sys.argv[2], int(sys.argv[3]))
    elif cmd == "config":
        m, c = config()
        print(m, *(f"{k}={v}" for k, v in c.items()))
    else:
        sys.exit(__doc__)
