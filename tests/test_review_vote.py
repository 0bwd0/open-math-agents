#!/usr/bin/env python3
"""Exercise capped discovery, current policy, leases and uncertain effect replay."""

import contextlib
import copy
import datetime as dt
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from review_github import GitHub, GitHubError, NotSent, Paused, Unknown, page_candidates
from review_state import ActivationPaused, Checkpoint, FenceLost, Inputs, RemoteGit, STATE_REF, empty_state
import review_vote as vote
from review_worker import Deferred, Worker, acquire, next_candidate

REPO = "owner/repo"
NOW = dt.datetime(2026, 11, 29, tzinfo=dt.timezone.utc)
OLD = "2026-11-01T00:00:00Z"
CEILING = "2026-11-28T00:00:00Z"
PARENT = "a" * 40
COMMIT = "b" * 40


def candidate(number=1):
    return {"number": number, "node": f"node{number}", "created": OLD}


def node(number, created=OLD, title="Review: example", state="OPEN"):
    return {"number": number, "id": f"node{number}", "createdAt": created, "title": title, "state": state}


def report(number=1, kind=vote.KIND_MISSTATED, labels=(), state="open", comments=0):
    return {"number": number, "node_id": f"node{number}", "title": "Review: fixture", "state": state,
            "user": {"login": "reporter", "type": "User"}, "comments": comments,
            "body": f"### Problem or step ID\nfixture\n### Finding\n{kind}\n### Evidence\nhttps://example.org/a",
            "labels": [{"name": name} for name in labels], "created_at": OLD}


def command(comment_id, login, body, actor="User"):
    return {"id": comment_id, "user": {"login": login, "type": actor}, "body": body}


def inputs(head=PARENT):
    git = Mock()
    git.tree.return_value = {}
    return Inputs(git, head, {"fixture"}, {"confirmed": {}, "flagged": {}, "known": {}},
                  {"flagged": {}, "known": {}, "checked": {}}, {"entries": {}},
                  kinds={"fixture": "open"}, fame={"fixture": 30})


class FixtureAPI:
    repo = REPO
    root = f"repos/{REPO}/"

    def __init__(self):
        self.comments = [command(1, "reviewer1", "/confirm checked"), command(2, "reviewer2", "/confirm checked")]
        self.events = []
        self.issue_row = report(comments=len(self.comments))
        self.trace = []
        self.on_mutation = lambda endpoint, payload: None
        self.deadline = time.monotonic() + 100
        self.calls = {"core": 0, "graphql": 0, "search": 0, "writes": 0}
        self.headroom = {"core": (500, 0)}
        self.blocked_until = 0

    def issue(self, number, node_id):
        return dict(self.issue_row, comments=len(self.comments))

    def ordered(self, endpoint):
        if endpoint.endswith("/events"):
            return copy.deepcopy(self.events)
        return copy.deepcopy(self.comments)

    def rest(self, endpoint, method="GET", payload=None):
        if method != "GET":
            self.trace.append((method, endpoint, payload))
            return self.on_mutation(endpoint, payload)
        if endpoint.startswith("users/"):
            return {"type": "User", "created_at": "2023-01-01T00:00:00Z"}
        if "/collaborators/" in endpoint:
            return {"permission": "write"}
        raise AssertionError(endpoint)


class MemoryCheckpoint:
    fenced = False
    def __init__(self):
        self.data = empty_state()
        self.saved = []

    def save(self):
        self.saved.append(copy.deepcopy(self.data))


class CensusTests(unittest.TestCase):
    def test_uncapped_fixed_ceiling_with_same_second_ties_and_no_labels(self):
        g = FixtureAPI()
        old_rows = [node(n) for n in range(1, 1202)]
        old_rows[3] = node(4, title="Re: Review:")
        old_rows[4] = node(5, title="Review report: alternate")
        old_rows[5] = node(6, state="CLOSED")
        old_rows += [node(1202, CEILING), node(1203, CEILING), node(1204, "2026-11-29T00:00:01Z")]
        def page(cursor=None, newest=False):
            if newest:
                return [node(1203, CEILING)], None
            offset = int(cursor or 0)
            end = min(offset + 100, len(old_rows))
            return old_rows[offset:end], str(end) if end < len(old_rows) else None
        g.page = page
        g.issue = lambda n, ident: report(n, comments=0)
        g.ordered = lambda _: []
        stream = io.StringIO()
        with contextlib.redirect_stdout(stream):
            status = vote.census(g, inputs(), "https://example.org")
        rows = [json.loads(line) for line in stream.getvalue().splitlines()]
        numbers = [r["issue"] for r in rows if r["type"] == "issue"]
        self.assertEqual(status, 0)
        self.assertEqual(numbers, [n for n in range(1, 1204) if n not in (4, 6)])
        self.assertEqual(numbers[0], 1)  # the old, unlabelled sentinel
        self.assertTrue(rows[-1]["discovery_complete"])
        self.assertEqual(rows[-1]["counts"]["unlabelled"], len(numbers))
        self.assertEqual(g.trace, [])

    def test_partial_graphql_does_not_supply_a_candidate_page(self):
        g = GitHub(REPO, 60)
        g._request = Mock(return_value=({"errors": [{"message": "some node not available"}],
                                        "data": {"repository": {}}}, ""))
        with self.assertRaisesRegex(Unknown, "returned errors"):
            g.page("saved")
        with self.assertRaisesRegex(Unknown, "unordered"):
            page_candidates([node(2, CEILING), node(1, OLD)], CEILING)

    def test_http_200_missing_solved_row_makes_sign_off_unknown(self):
        g = FixtureAPI()
        at = inputs()
        at.community["checked"]["fixture"] = {"issue": 5, "date": "2026-11-20"}
        response = contextlib.nullcontext(io.BytesIO(b'{"solved":[]}'))
        with patch("urllib.request.urlopen", return_value=response):
            self.assertEqual(vote.handoff_signoff(g, at, "https://example.org"), ([], 1))
        response = contextlib.nullcontext(io.BytesIO(b'{"solved":[{"step":false,"problem_id":"fixture"}]}'))
        with patch("urllib.request.urlopen", return_value=response):
            rows, unknown = vote.handoff_signoff(g, at, "https://example.org")
        self.assertEqual([r["issue"] for r in rows], [5])
        self.assertEqual(unknown, 0)
        at.community["flagged"]["fixture"] = {"issue": 6}
        with patch("urllib.request.urlopen") as forbidden:
            self.assertEqual(vote.handoff_signoff(g, at, "https://example.org"), ([], 0))
        forbidden.assert_not_called()


class PolicyTests(unittest.TestCase):
    def setUp(self):
        self.g, self.at = FixtureAPI(), inputs()

    def test_retains_latest_commands_reporter_exclusion_holds_and_age(self):
        cs = self.g.comments + [command(3, "reporter", "/confirm"),
                                command(4, "reviewer1", "/object a real objection")]
        decision = vote.evaluate(self.g, report(), self.at, cs, NOW)
        self.assertEqual(decision.status, "waiting")
        self.assertEqual(decision.confirms, ["reviewer2"])
        self.assertEqual(decision.objections, ["reviewer1"])
        cs += [command(5, "reviewer1", "> /object quoted\n/confirm addressed")]
        decision = vote.evaluate(self.g, report(labels=(vote.HOLD,)), self.at, cs, NOW)
        self.assertEqual(decision.status, "waiting")
        self.assertTrue(decision.hold)
        self.assertEqual(decision.objections, [])
        issue = dict(report(), created_at=NOW.isoformat())
        self.assertIn("minimum", vote.evaluate(self.g, issue, self.at, cs, NOW).blockers[0])
        decision = vote.evaluate(self.g, report(), self.at, cs, NOW)
        self.assertEqual(decision.entry["confirmed_by"], ["reviewer1", "reviewer2"])
        self.assertEqual(decision.bucket, "flagged")
        self.assertIn(vote.MARK, decision.tally)

    def test_maintainer_false_step_author_and_settled_routing(self):
        self.at.reviewed["confirmed"]["fixture"] = {}
        self.assertIn("maintainer review (confirmed)", vote.evaluate(self.g, report(), self.at, self.g.comments, NOW).tally)
        self.at.reviewed["confirmed"].clear()
        issue = report(kind=vote.KIND_STEP)
        self.assertIn("maintainer will review", vote.evaluate(self.g, issue, self.at, [], NOW).tally)
        self.at.step_disproofs = True
        self.assertIn("theorem OMA.disproof", vote.evaluate(self.g, issue, self.at, [], NOW).tally)
        decision = vote.evaluate(self.g, report(kind=vote.KIND_SETTLED), self.at, self.g.comments, NOW)
        self.assertEqual(decision.entry["issue"], f"https://github.com/{REPO}/issues/1")
        self.assertEqual(decision.path, vote.SE_PATH)
        self.at.settled["entries"]["other-problem"] = decision.entry
        self.at.git.tree.return_value = {"proofs/fixture.lean": COMMIT}
        self.assertEqual(vote.evaluate(self.g, report(), self.at, self.g.comments, NOW).status, "recorded")
        self.at.settled["entries"].clear()
        self.at.proof_authors = Mock(return_value={"reporter"})
        self.assertIn("authored this proof", vote.evaluate(self.g, report(kind=vote.KIND_CONFIRM), self.at, [], NOW).tally)
        self.at.proof_authors.return_value = {"reviewer1"}
        check = vote.evaluate(self.g, report(kind=vote.KIND_CONFIRM), self.at, self.g.comments, NOW)
        self.assertEqual(check.confirms, ["reviewer2"])

    def test_incomplete_search_cannot_rule_out_objector(self):
        original = self.g.rest
        search = {"incomplete_results": True, "total_count": 0, "items": []}
        def rest(endpoint):
            if "collaborators/objector/permission" in endpoint:
                return {"permission": "read"}
            if endpoint.startswith("search/issues?"):
                return search
            return original(endpoint)
        self.g.rest = rest
        comments = self.g.comments + [command(3, "objector", "/object reason")]
        with self.assertRaises(Unknown):
            vote.evaluate(self.g, report(), self.at, comments, NOW)
        search["incomplete_results"] = False
        self.assertEqual(vote.evaluate(self.g, report(), self.at, comments, NOW).status, "ready")
        self.g.qualification.pop("objector")
        search.update(incomplete_results=True, total_count=1, items=[
            {"pull_request": {"merged_at": OLD}, "user": {"login": "objector"},
             "repository_url": f"https://api.github.com/repos/{REPO}"}])
        decision = vote.evaluate(self.g, report(), self.at, comments, NOW)
        self.assertEqual(decision.objections, ["objector"])


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.g, self.at, self.cp = FixtureAPI(), inputs(), MemoryCheckpoint()
        self.worker = Worker(self.g, Mock(), Mock(), self.cp, self.at)
        self.worker.pin = lambda: self.worker.inputs
        self.c = candidate()
        self.journal = {"candidate": self.c}
        self.cp.data["journal"]["1"] = self.journal

    def test_discovery_partial_page_leaves_cursor_and_work_intact(self):
        s = self.cp.data
        s.update(ceiling=CEILING, cursor="known", candidates=[self.c], previous=OLD, pages=1)
        self.g.page = Mock(side_effect=Unknown("partial read"))
        with self.assertRaises(Unknown):
            self.worker.discover()
        self.assertEqual(s["cursor"], "known")
        self.assertEqual(s["candidates"], [self.c])
        self.g.page = Mock(return_value=([node(2)], "new"))
        self.worker.discover()
        self.assertEqual(self.cp.saved[-1]["cursor"], "new")
        self.assertEqual(self.cp.saved[-1]["candidates"], [self.c, candidate(2)])

    def test_processing_continues_after_partial_page(self):
        self.cp.data.update(sweep=1, ceiling=CEILING, cursor="last", candidates=[self.c], previous=OLD, pages=1)
        self.g.page = Mock(side_effect=Unknown("partial read"))
        self.worker.visit = Mock(return_value="waiting")
        self.worker.slice()
        self.worker.visit.assert_called_once_with(self.c)
        self.assertEqual(self.cp.data["cursor"], "last")
        self.assertEqual(self.cp.data["visited"], 1)
        self.assertFalse(self.cp.data["complete"])

    def test_interrupted_first_visit_keeps_the_journal_on_the_retry_queue(self):
        self.cp.data.update(sweep=1, complete=True, candidates=[self.c])
        def visit(row):
            self.journal["tally"] = {"id": None, "body": vote.digest(vote.MARK)}
            self.cp.save()
            raise KeyboardInterrupt
        self.worker.visit = visit
        with self.assertRaises(KeyboardInterrupt):
            self.worker.slice()
        saved = self.cp.saved[-1]
        self.assertEqual(saved["visited"], 1)
        self.assertEqual(saved["retry"]["1"]["candidate"], self.c)
        self.assertIn("tally", saved["journal"]["1"])

    def test_three_first_visits_then_due_retry_across_serialize(self):
        state = empty_state()
        state["candidates"] = [candidate(i) for i in range(1, 6)]
        state["retry"]["8"] = {"candidate": candidate(8), "due": 0, "tries": 1}
        got = []
        for _ in range(5):
            got.append(next_candidate(state)["number"])
            state = json.loads(json.dumps(state))
        self.assertEqual(got, [1, 2, 3, 8, 4])

    def test_uncertain_first_tally_waits_for_visibility_without_repeat_post(self):
        body = vote.MARK + "\nwaiting"
        self.g.on_mutation = Mock(side_effect=GitHubError("POST", "comments", 502, "unknown"))
        with self.assertRaises(Unknown):
            self.worker.send_tally(self.c, self.journal, self.g.comments, body)
        self.assertEqual(self.cp.saved[-1]["journal"]["1"]["tally"]["body"], vote.digest(body))
        with self.assertRaises(Deferred):
            self.worker.send_tally(self.c, self.journal, self.g.comments, body)
        self.assertEqual(len(self.g.trace), 1)
        self.g.comments.append(command(3, "github-actions[bot]", body, "Bot"))
        self.worker.send_tally(self.c, self.journal, self.g.comments, body)
        self.assertNotIn("tally", self.journal)
        self.assertEqual(len(self.g.trace), 1)

    def test_prior_waiting_patch_blocks_final_patch_until_resolved(self):
        original, waiting, final = [vote.MARK + "\n" + tag for tag in ("original", "waiting", "recorded")]
        self.g.comments.append(command(3, "github-actions[bot]", original, "Bot"))
        self.g.on_mutation = Mock(side_effect=Unknown("lost waiting PATCH"))
        with self.assertRaises(Unknown):
            self.worker.send_tally(self.c, self.journal, self.g.comments, waiting)
        with self.assertRaises(Deferred):
            self.worker.send_tally(self.c, self.journal, self.g.comments, final)
        self.assertEqual(len(self.g.trace), 1)
        self.g.on_mutation = Mock()
        self.g.comments[-1]["body"] = waiting
        self.worker.send_tally(self.c, self.journal, self.g.comments, final)
        self.assertEqual([m for m, _, _ in self.g.trace], ["PATCH", "PATCH"])
        self.assertEqual(self.g.trace[-1][-1]["body"], final)

    def make_record(self):
        decision = vote.evaluate(self.g, self.g.issue_row, self.at, self.g.comments, NOW)
        record = decision.path, decision.bucket, decision.pid, decision.entry
        self.journal["verdict"] = {"parent": PARENT, "path": decision.path, "bucket": decision.bucket,
                                   "pid": decision.pid, "entry": vote.digest(decision.entry),
                                   "report": decision.fingerprint, "event": None, "commit": COMMIT}
        return decision, record

    def test_close_reopen_after_verdict_protects_report_before_first_close_intent(self):
        _, record = self.make_record()
        self.g.events = [{"id": 9, "event": "closed"}, {"id": 10, "event": "reopened"}]
        with self.assertRaisesRegex(Deferred, "changed or reopened"):
            self.worker.finish_record(self.c, self.journal, record)
        self.assertEqual(self.g.trace, [])
        self.assertNotIn("close", self.journal)

    def test_ambiguous_close_and_subsequent_human_reopen_never_repeat_close(self):
        _, record = self.make_record()
        decision = vote.evaluate(self.g, self.g.issue_row, self.at, self.g.comments, NOW, recorded=record)
        self.g.comments.append(command(3, "github-actions[bot]", decision.tally, "Bot"))
        self.g.on_mutation = Mock(side_effect=GitHubError("PATCH", "issues", 502, "may have been accepted"))
        with self.assertRaises(Unknown):
            self.worker.finish_record(self.c, self.journal, record)
        self.assertIn("close", self.cp.saved[-1]["journal"]["1"])
        self.g.events = [{"id": 9, "event": "closed"}, {"id": 10, "event": "reopened"}]
        with self.assertRaisesRegex(Deferred, "possible prior close"):
            self.worker.finish_record(self.c, self.journal, record)
        self.assertEqual([m for m, _, _ in self.g.trace], ["PATCH"])

    def test_stale_guard_repin_to_paused_head_preserves_intent_and_sends_once(self):
        self.g.issue_row["labels"] = [{"name": vote.LABEL}]
        self.g.commit = Mock(side_effect=Unknown("stale expected head"))
        self.worker.pin = Mock(side_effect=[self.at, ActivationPaused("new head paused")])
        with self.assertRaises(ActivationPaused):
            self.worker.visit(self.c)
        self.g.commit.assert_called_once()
        self.assertIsNone(self.cp.saved[-1]["journal"]["1"]["verdict"]["commit"])
        self.assertEqual(self.g.trace, [])

    def test_new_hold_after_verdict_leaves_record_and_deploy_debt(self):
        _, record = self.make_record()
        self.worker.record_debt(self.journal["verdict"], COMMIT)
        self.g.issue_row["labels"] = [{"name": vote.HOLD}]
        with self.assertRaises(Deferred):
            self.worker.finish_record(self.c, self.journal, record)
        self.worker.dispatch()
        self.assertEqual(self.cp.data["deploy"]["sent"], COMMIT)
        self.assertEqual(len(self.g.trace), 1)
        self.assertIn("dispatches", self.g.trace[0][1])

    def test_head_pause_during_dispatch_stops_other_report_effects(self):
        self.cp.data.update(sweep=1, complete=True, candidates=[self.c])
        self.cp.data["deploy"]["pending"] = COMMIT
        self.worker.pin = Mock(side_effect=ActivationPaused("paused revision"))
        with self.assertRaises(ActivationPaused):
            self.worker.slice()
        self.assertEqual(self.g.trace, [])
        self.assertEqual(self.cp.data["deploy"]["pending"], COMMIT)

    def test_rate_budget_unknown_stops_new_sends_locally(self):
        with patch.dict(os.environ, {"DRY_RUN": "0"}):
            g = GitHub(REPO, 10, apply=True)
            g.opener = Mock()
            with self.assertRaises(NotSent):
                g.rest(g.root + "issues/1")
            g.headroom["core"] = (300, 0)
            with self.assertRaises(NotSent):
                g.rest(g.root + "issues/1", method="PATCH", payload={})
            g.opener.open.assert_not_called()

    def test_closed_tally_keeps_unresolved_journal_and_no_new_effect(self):
        _, record = self.make_record()
        self.g.issue_row["state"] = "closed"
        self.journal["tally"] = {"id": None, "body": vote.digest(vote.MARK + " expected")}
        with self.assertRaises(Deferred):
            self.worker.finish_record(self.c, self.journal, record)
        self.assertEqual(self.g.trace, [])

    def test_no_write_after_checkpoint_fence_failure(self):
        self.cp.save = Mock(side_effect=FenceLost("lost lease"))
        with self.assertRaises(FenceLost):
            self.worker.send_tally(self.c, self.journal, self.g.comments, vote.MARK + " waiting")
        self.assertEqual(self.g.trace, [])


class CheckpointTests(unittest.TestCase):
    def test_bounded_history_returns_immediate_first_parent_successor_from_cold_clone(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)
            bare = path / "origin.git"
            subprocess.run(["git", "init", "-q", "--bare", str(bare)], check=True)
            producer = RemoteGit(path / "producer", bare.as_uri(), 80)
            ancestor = producer.direct_child(None, b"empty")
            accepted = producer.direct_child(ancestor, b"verdict")
            reverted = producer.direct_child(accepted, b"empty")
            other = producer.direct_child(ancestor, b"other branch")
            tree = producer.call("rev-parse", reverted + "^{tree}")
            merge = producer.call("-c", "user.name=Test", "-c", "user.email=test@example.org",
                                  "commit-tree", tree, "-p", reverted, "-p", other, "-m", "Merge second parent")
            producer.call("push", "origin", f"{merge}:refs/heads/main")
            cold = RemoteGit(path / "cold", bare.as_uri(), 80)
            cold.fetch(merge)
            self.assertEqual(cold.call("rev-list", "--first-parent", merge), merge)
            self.assertEqual(cold.first_successor(ancestor, merge), accepted)
            with self.assertRaisesRegex(Unknown, "not found"):
                cold.first_successor(other, merge)

    def test_two_cold_git_directories_exclusion_and_missing_journal(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root)
            remote = path / "origin.git"
            subprocess.run(["git", "init", "-q", "--bare", str(remote)], check=True)
            one = RemoteGit(path / "one", remote.as_uri(), 80)
            two = RemoteGit(path / "two", remote.as_uri(), 80)
            with self.assertRaisesRegex(Paused, "absent"):
                Checkpoint(one)
            initial = one.direct_child(None, json.dumps(empty_state()).encode())
            one.publish(None, initial)
            first = Checkpoint(one)
            stale = Checkpoint(two)
            g = FixtureAPI()
            first_owner = {"run": "91", "attempt": "2", "nonce": "first"}
            second_owner = {"run": "92", "attempt": "1", "nonce": "next"}
            acquire(first, g, first_owner)
            with self.assertRaises(FenceLost):
                acquire(stale, g, second_owner)
            second = Checkpoint(two)
            g.rest = Mock(return_value={"id": 91, "run_attempt": 2, "status": "in_progress",
                                        "path": ".github/workflows/backlog.yml"})
            with self.assertRaises(Paused):
                acquire(second, g, second_owner)
            self.assertIn("/91/attempts/2", g.rest.call_args.args[0])
            g.rest.return_value["status"] = "completed"
            acquire(second, g, second_owner)
            self.assertEqual(Checkpoint(one).data["owner"], second_owner)
            broken = empty_state()
            broken.pop("journal")
            bad = two.direct_child(second.head, json.dumps(broken).encode())
            two.publish(second.head, bad)
            self.assertEqual(two.resolve(STATE_REF), bad)
            with self.assertRaisesRegex(Paused, "malformed"):
                Checkpoint(one)


if __name__ == "__main__":
    unittest.main()
