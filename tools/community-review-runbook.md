# Community review bot operations

Run the read-only census from a trusted main checkout. It emits one JSON line for each
candidate and a terminal summary. A complete issue census exits zero with both
coverage flags true. Sign-off membership has its own completeness field because the
site can return a successful but incomplete solved list.

```sh
GH_TOKEN="$(gh auth token)" REPO=lefttosolve2/open-math-agents \
  python3 -I tools/review_vote.py --census > review-census.jsonl
```

The backlog workflow is the sole apply caller. A missing marker or any content other
than a single line of `enabled` pauses it. The proposals workflow still handles
proposals. Review state lives on `refs/heads/community-review-state` as
`checkpoint.json`. Each update is a direct child published with an exact lease.

## First cutover

1. Merge the change with `.github/community-review-bot` set to `paused`.
2. List every running or queued attempt of `backlog.yml` and `proposals.yml`, before
   and after the merge. Check the checkout log, and wait for the exact attempt to
   complete if it may still be running the old bot. Read
   `repos/{owner}/{repo}/actions/runs/{run}/attempts/{attempt}` for its terminal status.
   A trigger SHA is not the checkout SHA.
3. Verify the base workflow token can write the checkpoint ref and submit a guarded
   commit with the applicable main rules. Protect the state branch against deletion
   and rewinds while allowing fast-forward writes from the workflow credential.
4. With maintainer authorization, initialize the state ref if it has never existed.
   In an isolated temporary Git directory, create a root commit containing the
   `empty_state()` JSON from `tools/review_state.py` as `checkpoint.json`. Push with
   `--force-with-lease=refs/heads/community-review-state:` and an explicit destination
   ref. Read the ref and file back. If the branch ever existed, follow recovery instead.
5. Change the marker to `enabled` after the previous checks pass. Watch for increasing
   first visits, time and rate headroom, and completed discovery and evaluation. Check
   any first verdict against the issue tally and close, then inspect the deploy job's
   actual checkout and the public site.

The slice logs include the effective main revision, checkpoint commit, candidate
progress, pending effects and last deploy request. Follow up if two budget-eligible
slices do not advance, or a sweep takes more than 24 hours. Compare the recorded
verdict commit with the actual deploy checkout if two scheduling opportunities pass
without coverage.

## Pause and recover

Set the marker to `paused` and wait for the merger to log that its process group is
quiescent. For an urgent stop, cancel the exact backlog attempt and verify completion.
Inspect the remote checkpoint before any manual repair. Previously sent requests may
still finish after the worker exits.

If the checkpoint is inaccessible, malformed, deleted or rewound, leave apply paused.
Restore the newest verified snapshot and preserve its journal and deployment debt.
Read both verdict files, the marked bot commentary and the complete issue lifecycle
before resolving an uncertain operation. An absent comment does not prove a previous
POST failed. An open issue after a possible close needs human review. An observed
revert stays in human review.

If the ref exists, publish a direct child with an exact lease. If it is confirmed
absent, use the expected-absence lease for the verified repair snapshot. Verify the ref
and inspect the remaining intents before restoring the activation marker. If a prior
request cannot be reconciled, retain the journal and use the read-only census.
