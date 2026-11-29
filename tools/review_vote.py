#!/usr/bin/env python3
"""Evaluate community review reports, or run the trusted merger worker."""

import argparse
import copy
import hashlib
import datetime as dt
import json
import os
import re
import sys
import time
import urllib.parse
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from review_github import PREFIXES, GitHub, GitHubError, Unknown, page_candidates, report, timestamp
CONFIRMS = int(os.environ.get("CONFIRMS", "2"))
MIN_ACCOUNT_DAYS = int(os.environ.get("MIN_ACCOUNT_DAYS", "60"))
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "24"))
MARK = "<!-- review-report-tally -->"
LABEL, HOLD = "review-report", "review-hold"
ROOT = Path(__file__).resolve().parents[1]
CR_PATH = "content/community_review.json"
SE_PATH = "data/settled_elsewhere/community_reports.json"

KIND_MISSTATED = "does not say what the problem says"
KIND_SETTLED = "already settled elsewhere"
KIND_STEP = "reduction step"
KIND_LOOPHOLE = "only exploits a loophole"
KIND_CONFIRM = "genuinely new"
CTRL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f​-‏‪-‮⁦-⁩]")
URL = re.compile(r"https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?:/[^\s<>\"'()\[\]`]*)?")


def sections(body):
    """GitHub issue forms render as '### Label' followed by the answer."""
    out, cur = {}, None
    for line in (body or "").splitlines():
        m = re.match(r"^###\s+(.*\S)\s*$", line)
        if m:
            cur = m.group(1).strip().lower()
            out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return {k: "\n".join(v).strip() for k, v in out.items()}


def clean(s, n):
    s = CTRL.sub("", s or "").replace("_No response_", "").strip()
    s = re.sub(r"```[\s\S]*?```", " [code] ", s)
    s = re.sub(r"[<>]", "", s)  # plain text only, everywhere it is shown
    s = re.sub(r"\s+", " ", s)
    return s[:n].rstrip() + ("…" if len(s) > n else "")


def evaluate(github, issue, inputs, comments, now, recorded=None):
    num, reporter = issue["number"], issue["user"]["login"]
    labels = {l["name"] for l in issue.get("labels", [])}
    repo = github.repo
    sec = sections(issue.get("body"))
    pid = clean(sec.get("problem or step id", ""), 200).strip("` ")
    finding = sec.get("finding", "").lower()
    evidence = sec.get("evidence", "")
    result = Decision(pid, clean(finding, 200), hold=HOLD in labels)

    def tally(message, status="routed"):
        result.status = status
        result.tally = "\n".join(lines + [message])
        return result

    head = [MARK, "**Community check of this review report**\n"]
    lines = head
    how = ("How it works: established contributors (GitHub account at least 60 days old with a merged pull request here, "
           "other than the reporter) check the evidence and post a comment whose line starts with `/confirm` (then what you "
           "checked), or `/object` with a reason. Open reports needing a check: https://github.com/" + repo +
           "/issues?q=is%3Aissue+is%3Aopen+in%3Atitle+%22Review%3A%22 . "
           f"With {CONFIRMS} confirmations, no objection and {MIN_OPEN_HOURS} h open, the finding is recorded and credited "
           "automatically. A confirmation that a result is new is recorded as *checked by the community, awaiting maintainer "
           "sign-off*: nothing is ever marked solved by this vote, and authors of the proof are not counted.")
    if recorded is None and inputs.source(num, repo):
        result.status = "recorded"
        return result
    if not sec:
        return tally("This issue was not made with the Review report form, so it cannot be checked automatically. "
                                       "A maintainer will read it. Form: https://github.com/" + repo + "/issues/new?template=review-report.yml")
    if KIND_STEP in finding:
        enabled = inputs.step_disproofs
        return tally(
            f"Submit `proofs/{pid}.lean` with `theorem OMA.disproof : ¬ (OMA.R_<…>.H<k>) := by ...` to refute this hypothesis."
            if enabled else "A maintainer will review this false step. Please link a Lean disproof of the exact hypothesis if available."
        )
    check = KIND_CONFIRM in finding
    if not any(k in finding for k in (KIND_MISSTATED, KIND_LOOPHOLE, KIND_SETTLED, KIND_CONFIRM)):
        return tally("The Finding field is missing or unknown; please edit the issue with the form's options.")
    if pid not in inputs.ids and re.search(r"\.R\d+\.H\d+$", pid):
        return tally(f"`{pid}` is a reduction step. Use the false-step finding to report a refuted "
                                       "hypothesis and link the Lean evidence. If the original problem was misstated, report that problem.")
    if pid not in inputs.ids:
        return tally(f"`{pid or '?'}` is not a problem id of the catalogue (use the id from lefttosolve.com/p/<id>). "
                                       "Edit the issue to fix it.")
    for state, s in inputs.reviewed.items():
        if pid in s:
            return tally(f"`{pid}` already has a maintainer review ({state}). Disagreements with an existing "
                                           "review are decided by a maintainer, who will read this report.")

    authors = set()
    if check:
        if not inputs.has_proof(pid):
            return tally(f"`{pid}` has no accepted proof on main, so there is no result to confirm yet. "
                                           "A statement that is wrong can be reported with the first option of the form.")
        authors = inputs.proof_authors(github, pid)
        if reporter.lower() in authors:
            return tally("You authored this proof: a check of your own result is not counted. "
                                           "Ask someone else to open the report.")

    cmds = {}
    for c in comments:
        u = c.get("user") or {}
        if u.get("type") != "User":
            continue
        for line in (c.get("body") or "").splitlines():
            # first word, so "/confirm checked the statement" counts; a quote ("> /confirm") or code does not
            t = (line.strip().lower().split() or [""])[0].rstrip(".,:;")
            if t in ("/confirm", "/object"):
                cmds[u["login"]] = t
    confirms, objections, ignored = [], [], []
    for login, cmd in sorted(cmds.items()):
        if login.lower() == reporter.lower():
            continue
        if login.lower() in authors:
            ignored.append(f"@{login} (authored the proof)")
            continue
        ok, why = qualifies(github, login, now)
        if not ok:
            ignored.append(f"@{login} ({why})")
        elif cmd == "/confirm":
            confirms.append(login)
        else:
            objections.append(login)
    hours = (now - timestamp(issue["created_at"])).total_seconds() / 3600
    blockers = []
    if len(confirms) < CONFIRMS:
        blockers.append(f"{len(confirms)} of {CONFIRMS} confirmations")
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
    if hours < MIN_OPEN_HOURS:
        # a fixed date, not "open for N h": the tally text then changes only when votes do (no PATCH every pass)
        ready = (timestamp(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)).strftime("%Y-%m-%d %H:%M UTC")
        blockers.append(f"can be recorded from {ready} ({MIN_OPEN_HOURS} h minimum)")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")
    lines = head + [f"- Problem: `{pid}` · reported by @{reporter}",
                    f"- Confirmations: {len(confirms)}/{CONFIRMS}" + (" (" + ", ".join("@" + c for c in confirms) + ")" if confirms else "")]
    if objections:
        lines.append("- Objections: " + ", ".join("@" + o for o in objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", how, ""]
    result.confirms, result.objections, result.blockers = confirms, objections, blockers
    result.fingerprint = digest([issue["title"], reporter, issue.get("body"), cmds, confirms, objections, result.hold])
    if blockers:
        return tally("Not recorded yet:\n" + "\n".join(f"- {b}" for b in blockers), "waiting")

    issue_url = f"https://github.com/{repo}/issues/{num}"
    links = list(dict.fromkeys(URL.findall(evidence)))[:6]
    reason = (f"Community review (issue {num}): " + clean(evidence, 1200))
    entry = {"date": now.date().isoformat(), "evidence": links + [issue_url], "reason": reason,
             "reporter": reporter, "confirmed_by": confirms, "issue": num}
    has_proof = check or inputs.has_proof(pid)
    if recorded is not None:
        path, state, recorded_pid, entry = recorded
        if recorded_pid != pid:
            return tally("A maintainer will review the earlier recorded finding.", "recorded")
        what = {
            "checked": "checked by the community (statement faithful, result new), awaiting maintainer sign-off",
            "entries": "recorded as settled elsewhere",
            "known": "recorded as already known",
            "flagged": "recorded as mis-stated (the proof does not solve the problem)",
        }[state]
        data = {}
        reporter, confirms = entry["reporter"], entry["confirmed_by"]
    elif check:
        path, data = CR_PATH, copy.deepcopy(inputs.community)
        data.setdefault("checked", {})
        if pid in data.get("flagged", {}) or pid in data.get("known", {}):
            return tally(f"`{pid}` already has a community finding against it; a maintainer decides.", "duplicate")
        if pid in data["checked"]:
            return tally("Already recorded.", "duplicate")
        state = "checked"
        data["checked"][pid] = entry
        what = "checked by the community (statement faithful, result new), awaiting maintainer sign-off"
    elif KIND_SETTLED in finding and not has_proof:
        path, data = SE_PATH, copy.deepcopy(inputs.settled)
        data.setdefault("about", "Problems reported as already settled, checked by maintainers or by a community vote (tools/review_vote.py).")
        data.setdefault("entries", {})
        if pid in data["entries"]:
            return tally("Already recorded.", "duplicate")
        entry = {"reason": reason, "source": (links or [issue_url])[0], "issue": issue_url,
                 "date": entry["date"], "reporter": reporter, "confirmed_by": confirms}
        state = "entries"
        data[state][pid] = entry
        what = "recorded as settled elsewhere"
    else:
        state = "known" if KIND_SETTLED in finding else "flagged"
        path, data = CR_PATH, copy.deepcopy(inputs.community)
        data.setdefault("about", "Statement reviews decided by a community vote (tools/review_vote.py). Read together with content/open_review.json, which takes precedence.")
        data.setdefault("flagged", {})
        data.setdefault("known", {})
        if pid in data["flagged"] or pid in data["known"]:
            return tally("Already recorded.", "duplicate")
        data[state][pid] = entry
        what = "recorded as " + ("already known" if state == "known" else "mis-stated (the proof does not solve the problem)")
    result.path, result.bucket, result.data, result.entry = path, state, data, entry
    result.message = f"Community review: {pid} {what} (issue {num})"
    return tally(f"**Recorded:** `{pid}` {what}, crediting @{reporter} and "
                 + ", ".join("@" + c for c in confirms) + ". It shows on the site after the next deploy. "
                 "A maintainer can still revert it.", "ready")


@dataclass
class Decision:
    pid: str
    finding: str
    status: str = ""
    hold: bool = False
    confirms: list = field(default_factory=list)
    objections: list = field(default_factory=list)
    blockers: list = field(default_factory=list)
    fingerprint: str = ""
    tally: str = ""
    path: str = ""
    bucket: str = ""
    data: dict = field(default_factory=dict)
    entry: dict = field(default_factory=dict)
    message: str = ""


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def qualifies(github, login, now):
    # Review decisions require a definitive negative. Proposal and write-up callers
    # keep their existing helper and interpretation of lookup failures.
    cache = getattr(github, "qualification", None)
    if cache is None:
        github.qualification = cache = {}
    if login in cache:
        return cache[login]
    quoted = urllib.parse.quote(login, safe="")
    user = github.rest("users/" + quoted)
    if user["type"] != "User":
        result = (False, "not a user account")
    elif (now - timestamp(user["created_at"])).days < MIN_ACCOUNT_DAYS:
        result = (False, f"account younger than {MIN_ACCOUNT_DAYS} days")
    else:
        try:
            permission = github.rest(github.root + f"collaborators/{quoted}/permission")["permission"]
        except GitHubError:
            permission = None
        if permission in ("admin", "maintain", "write"):
            result = (True, "maintainer")
        else:
            query = urllib.parse.urlencode({"q": f"repo:{github.repo} is:pr is:merged author:{login}", "per_page": 1})
            data = github.rest("search/issues?" + query)
            rows = data.get("items") if isinstance(data, dict) else None
            if isinstance(rows, list) and any(
                isinstance(row, dict) and isinstance(row.get("pull_request"), dict)
                and row["pull_request"].get("merged_at")
                and (row.get("user") or {}).get("login", "").lower() == login.lower()
                and row.get("repository_url", "").lower()
                    == f"https://api.github.com/{github.root.rstrip('/')}".lower()
                for row in rows
            ):
                result = (True, "contributor")
            elif (rows == [] and data.get("total_count") == 0 and data.get("incomplete_results") is False
                  and permission in ("read", "triage", "none")):
                result = (False, "no merged contribution in this repository yet")
            else:
                raise Unknown("reviewer qualification is incomplete")
    cache[login] = result
    return result


def comments_and_issue(github, candidate, issue=None):
    number, node = candidate["number"], candidate["node"]
    if issue is None:
        issue = github.issue(number, node)
    if issue is None or issue["state"] != "open" or not report(issue["title"]):
        return issue, []
    comments = github.ordered(f"issues/{number}/comments")
    if issue.get("comments") != len(comments):
        raise Unknown("issue comment count changed during read")
    return issue, comments


def vote_snapshot(issue, comments):
    """All inputs that can affect a final vote read, excluding convenience label and bot tally."""
    return digest([issue["title"], issue["user"], issue.get("body"), issue["state"], issue["created_at"],
                   HOLD in {label["name"] for label in issue["labels"]},
                   [(c["id"], c.get("body"), c.get("user"))
                    for c in comments if (c.get("user") or {}).get("type") == "User"]])


def issue_number(value, repo):
    if type(value) is int:
        return value if value > 0 else None
    if isinstance(value, str):
        if re.fullmatch(r"[0-9]+", value):
            return int(value)
        match = re.fullmatch(r"https://github\.com/" + re.escape(repo) + r"/issues/([0-9]+)/?", value, re.I)
        if match:
            return int(match[1])
    return None


def utcnow():
    return dt.datetime.now(dt.timezone.utc)


def emit(row):
    print(json.dumps(row, ensure_ascii=False), flush=True)


def handoff_signoff(github, inputs, site):
    from urllib.request import urlopen
    eligible = {
        pid: entry for pid, entry in inputs.community.get("checked", {}).items()
        if pid in inputs.ids and inputs.kinds.get(pid) in ("open", "unformalized")
        and not any(pid in group for group in inputs.reviewed.values())
        and not any(pid in inputs.community.get(group, {}) for group in ("flagged", "known"))
    }
    if not eligible:
        return [], 0
    try:
        seconds = min(15, github.deadline - time.monotonic())
        if seconds <= 0:
            return [], len(eligible)
        with urlopen(site.rstrip("/") + "/api/solved", timeout=seconds) as response:
            rows = json.load(response)["solved"]
        if not isinstance(rows, list):
            raise ValueError("malformed solved rows")
        solved = {r["problem_id"]: r for r in rows if isinstance(r.get("problem_id"), str)}
    except (KeyError, AttributeError, OSError, TypeError, ValueError):
        return [], len(eligible)
    unknown = sum(pid not in solved or type(solved[pid].get("step")) is not bool for pid in eligible)
    accepted = []
    for pid, entry in sorted(eligible.items(), key=lambda row: (-inputs.fame.get(row[0], 0), row[1].get("date", ""), row[0])):
        if pid in solved and solved[pid].get("step") is False:
            number = issue_number(entry.get("issue"), github.repo)
            accepted.append({"problem": pid, "problem_url": f"{site}/p/{urllib.parse.quote(pid, safe='')}",
                             "issue": number, "issue_url": f"https://github.com/{github.repo}/issues/{number}"
                             if number else None, "finding": KIND_CONFIRM, "next_action": "maintainer sign-off"})
    return accepted, unknown


def census(github, inputs, site, page_limit=None):
    start = utcnow().isoformat()
    emit({"type": "start", "repository": github.repo, "main": inputs.head, "started": start,
          "prefixes": PREFIXES})
    candidates, counts, handoff = {}, Counter(), {"confirm": [], "objected": [], "sign_off": []}
    cursor = previous = ceiling = None
    cursors, numbers, identities = set(), set(), set()
    uncertain = 0
    discovery_complete = False
    try:
        latest, _ = github.page(newest=True)
        ceiling = latest[0]["createdAt"] if latest else None
        if not ceiling:
            discovery_complete = True
        while not discovery_complete and (page_limit is None or counts["pages"] < page_limit):
            nodes, next_cursor = github.page(cursor)
            rows, boundary, previous = page_candidates(nodes, ceiling, previous)
            page_numbers = {row["number"] for row in nodes}
            page_ids = {row["id"] for row in nodes}
            if numbers.intersection(page_numbers) or identities.intersection(page_ids) or next_cursor in cursors:
                raise Unknown("repeated issue or cursor across pages")
            numbers.update(page_numbers)
            identities.update(page_ids)
            for row in rows:
                candidates[row["number"]] = row
            counts["pages"] += 1
            counts["connection_rows"] += len(nodes)
            cursor = next_cursor
            if cursor:
                cursors.add(cursor)
            discovery_complete = boundary or cursor is None
    except (Unknown, KeyError, TypeError, ValueError) as exc:
        emit({"type": "read_error", "scope": "discovery", "error": str(exc)})

    emit({"type": "discovery", "complete": discovery_complete, "ceiling": ceiling,
          "candidate_count": len(candidates), "pages": counts["pages"],
          "connection_rows": counts["connection_rows"], "graphql_points": github.calls["graphql"]})
    for number, candidate in candidates.items():
        issue_url = f"https://github.com/{github.repo}/issues/{number}"
        row = {"type": "issue", "issue": number, "issue_url": issue_url, "created": candidate["created"],
               "evaluated_at": utcnow().isoformat()}
        try:
            issue, comments = comments_and_issue(github, candidate)
            if issue is None or issue["state"] != "open" or not report(issue["title"]):
                row["status"] = "skipped"
            else:
                decision = evaluate(github, issue, inputs, comments, utcnow())
                row.update(status=decision.status, problem=decision.pid, finding=decision.finding,
                           problem_url=f"{site}/p/{urllib.parse.quote(decision.pid, safe='')}",
                           blockers=decision.blockers, confirmations=decision.confirms, objections=decision.objections,
                           held=decision.hold, labelled=LABEL in {label["name"] for label in issue["labels"]})
                counts["unlabelled"] += not row["labelled"]
                counts["held"] += decision.hold
                if decision.objections:
                    handoff["objected"].append(dict(row, next_action="maintainer triage"))
                if (decision.status == "waiting" and len(decision.confirms) < CONFIRMS
                        and not decision.objections and not decision.hold):
                    handoff["confirm"].append(dict(row, next_action="independent confirmation"))
        except (Unknown, KeyError, TypeError, ValueError) as exc:
            row.update(status="unknown", error=str(exc))
            uncertain += 1
        counts[row["status"]] += 1
        emit(row)

    handoff["sign_off"], signoff_unknown = handoff_signoff(github, inputs, site)
    # Lead with exactly one missing confirmation, then prioritize meaningful catalogue rows.
    handoff["confirm"].sort(key=lambda row: (-len(row["confirmations"]),
                                            -inputs.fame.get(row["problem"], 0), row["created"], row["issue"]))
    handoff["objected"].sort(key=lambda row: (-inputs.fame.get(row["problem"], 0), row["created"], row["issue"]))
    evaluation_complete = not uncertain
    for key in ("ready", "waiting", "routed", "recorded", "duplicate", "skipped", "unknown", "unlabelled", "held"):
        counts.setdefault(key, 0)
    emit({"type": "summary", "repository": github.repo, "main": inputs.head, "started": start,
          "ended": utcnow().isoformat(), "ceiling": ceiling, "discovery_complete": discovery_complete,
          "evaluation_complete": evaluation_complete, "unknown_evaluations": uncertain,
          "unknown_sign_off": signoff_unknown, "sign_off_complete": signoff_unknown == 0,
          "candidate_count": len(candidates), "counts": dict(counts),
          "counts_are_lower_bounds": not (discovery_complete and evaluation_complete), "calls": github.calls,
          "headroom": github.headroom, "cohorts": {key: len(rows) or (0 if (
              discovery_complete and evaluation_complete and (key != "sign_off" or signoff_unknown == 0)
          ) else None) for key, rows in handoff.items()},
          "handoff": {key: rows[:5] for key, rows in handoff.items()}})
    return 0 if discovery_complete and evaluation_complete else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--census", action="store_true")
    modes.add_argument("--apply", action="store_true")
    parser.add_argument("--page-limit", type=int, help="limit a census experiment, which exits incomplete")
    parser.add_argument("--seconds", type=int, default=1800, help="local census deadline in seconds")
    parser.add_argument("--site", default="https://lefttosolve.com", help="read-only solved membership site")
    args = parser.parse_args()
    if args.apply:
        from review_worker import run
        return run()
    from review_state import InputCache, LocalGit
    repo = os.environ.get("REPO", "lefttosolve2/open-math-agents")
    try:
        git = LocalGit(ROOT, time_budget=args.seconds)
        inputs = InputCache(git).at(git.call("rev-parse", "HEAD"), signoff=True)
        return census(GitHub(repo, args.seconds), inputs, args.site.rstrip("/"), args.page_limit)
    except (Unknown, OSError, KeyError, ValueError) as exc:
        emit({"type": "summary", "discovery_complete": False, "evaluation_complete": False, "error": str(exc)})
        return 1


if __name__ == "__main__":
    sys.exit(main())
