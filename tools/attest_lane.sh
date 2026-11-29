#!/usr/bin/env bash
# Community attestation fast lane: one pass, run by the merger (tools/merger_loop.sh) every 15 minutes. Trusted: never
# checks out or runs pull request code. Does nothing unless the first word of .github/community-attest is "on".
#  1. Lean re-check results (artifact of attest-recheck.yml, runs on main only): credit the accepted ones (through the
#     merger's credit retry inbox), and for a refusal comment, flag the attesters and remove the file from main.
#  2. Candidates (tools/attest_vote.py scan): each goes through tools/verdict_one.sh exactly like an accepted check
#     (trusted lint from main, one-file rule from the merge ref, head pinned, duplicate rule, git_merge.sh), with
#     OMA_ATTEST=1: merged but NOT credited (credited only after the re-check).
#  3. Every merged community-verified pull request is recorded as pending in content/community_attested.json.
# Needs: GH_TOKEN REPO CREDIT_RETRY_FILE MERGER_V2 MERGER_V3 (set by the merger); base/ (main) in the current directory.
set -uo pipefail
[[ ${REPO:-} =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || exit 1
ROOT="$PWD"; B="$ROOT/attest"
read -r MODE _ < <(python3 -I base/tools/attest_vote.py config 2>/dev/null || echo off)
[ "$MODE" = on ] || exit 0
read -r REM < <(gh api rate_limit --jq .resources.core.remaining 2>/dev/null || echo 0)
[ "${REM:-0}" -gt 1500 ] 2>/dev/null || { echo "API budget low (${REM:-?} left): skipped this pass"; exit 0; }
BASE_TOKEN="${GH_TOKEN_BASE:-$GH_TOKEN}"
APP=$(cat "${OMA_TOKEN_FILE:-/nonexistent}" 2>/dev/null || true)
rm -rf "$B"; mkdir -p "$B/w/artifact"
( flock -w 300 7; cp -a "$ROOT/base" "$B/base" && cp -a "$ROOT/base" "$B/w/base" ) 7> "$ROOT/base.lock" || exit 1
cd "$B" || exit 1
vote() { GH_TOKEN="$BASE_TOKEN" python3 -I "$B/base/tools/attest_vote.py" "$@"; }
comment() { gh api "repos/$REPO/issues/$1/comments" -f body="$2" >/dev/null 2>&1 || echo "#$1: comment failed"; }
add_label() { gh api -X POST "repos/$REPO/issues/$1/labels" -f "labels[]=$2" >/dev/null 2>&1; }
del_label() { gh api -X DELETE "repos/$REPO/issues/$1/labels/$2" >/dev/null 2>&1 || true; }

# Remove a file from main after a failed re-check, only while main still holds exactly the attested bytes. Same main
# lock as tools/git_merge.sh (one push to main at a time on this runner); never forces.
revert_file() {  # PR path sha256
  local PR=$1 F=$2 H=$3 G="git -C $B/base" TRY MAIN TREE C OUT
  printf '%s' "$F" | grep -Eq "^proofs/[A-Za-z0-9_.'-]+\.lean$" && [[ $H =~ ^[0-9a-f]{64}$ ]] || return 1
  exec 8> /tmp/oma-git-merge-main.lock
  for TRY in 1 2 3 4 5 6; do
    flock -w 900 8 || return 1
    $G fetch -q --no-tags --depth 1 origin main || { flock -u 8; sleep 5; continue; }
    MAIN=$($G rev-parse FETCH_HEAD)
    if ! $G cat-file -e "$MAIN:$F" 2>/dev/null || [ "$($G show "$MAIN:$F" | sha256sum | cut -d' ' -f1)" != "$H" ]; then
      flock -u 8; echo "#$PR: $F on main is no longer the attested file: nothing to remove"; return 0
    fi
    TREE=$(GIT_INDEX_FILE="$B/rv_index" sh -c 'rm -f "$GIT_INDEX_FILE"; git -C "$1" read-tree "$2" && git -C "$1" update-index --force-remove "$3" && git -C "$1" write-tree' _ "$B/base" "$MAIN" "$F") || { flock -u 8; return 1; }
    [ "$($G diff-tree -r --name-status "$MAIN" "$TREE")" = "$(printf 'D\t%s' "$F")" ] || { flock -u 8; return 1; }
    C=$($G -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
        commit-tree "$TREE" -p "$MAIN" -m "Remove $F: community attestation failed the Lean re-check (#$PR)") || { flock -u 8; return 1; }
    if OUT=$($G push -q origin "$C:refs/heads/main" 2>&1); then flock -u 8; echo "#$PR: removed $F from main ($C)"; return 0; fi
    flock -u 8
    printf '%s' "$OUT" | grep -qiE "fetch first|non-fast-forward|failed to update ref|cannot lock|incorrect old value" || { echo "#$PR: push refused: ${OUT:0:200}"; return 1; }
    sleep 2
  done
  return 1
}

# 1. Re-check results (oldest run first; a run already applied is skipped inside apply).
declare -A REVERT=()
gh api "repos/$REPO/actions/workflows/attest-recheck.yml/runs?branch=main&status=success&per_page=5" \
  --jq ".workflow_runs[] | select(.event != \"pull_request\" and .head_branch == \"main\" and .head_repository.full_name == \"$REPO\") | .id" \
  2>/dev/null | tac > runs.txt || : > runs.txt
while read -r RID; do
  [[ $RID =~ ^[0-9]+$ ]] || continue
  rm -rf rc; gh run download "$RID" --repo "$REPO" -n attest-recheck -D rc >/dev/null 2>&1 || continue
  [ -f rc/results.jsonl ] || continue
  vote apply rc/results.jsonl "$RID" > actions.txt || { echo "re-check run $RID: not applied"; continue; }
  while IFS=$'\t' read -r KIND PR A3 A4; do
    [[ $PR =~ ^[0-9]+$ ]] || continue
    case "$KIND" in
      credit)
        echo "$PR" >> "${CREDIT_RETRY_FILE:-/dev/null}"
        add_label "$PR" lean-rechecked || true
        comment "$PR" "**Lean re-check passed.** This community-verified proof is now confirmed by the Lean checker and credited." ;;
      fail)
        add_label "$PR" attest-failed || true
        comment "$PR" "**Lean re-check FAILED** ($A4). This proof had been merged on community attestation; it is removed from main and not credited. Its attesters ($(printf '%s' "$A3" | sed 's/[^,]*/@&/g; s/,/, /g')) are flagged and no longer count for the fast lane." ;;
      revert) REVERT[$PR]="$A3	$A4" ;;
    esac
  done < actions.txt
done < runs.txt
DONE=()
for PR in "${!REVERT[@]}"; do
  IFS=$'\t' read -r F H <<< "${REVERT[$PR]}"
  revert_file "$PR" "$F" "$H" && DONE+=("$PR")
done
[ "${#DONE[@]}" -gt 0 ] && vote reverted "${DONE[@]}"

# 2. Candidates: through verdict_one.sh, one at a time, in one reused work directory (like a merger slot).
GH_TOKEN="${APP:-$BASE_TOKEN}" python3 -I "$B/base/tools/attest_vote.py" scan > cands.tsv 2> scan.log
tail -n 40 scan.log
N=0
while IFS=$'\t' read -r PR HEAD FPATH SHA ATT; do
  [[ $PR =~ ^[0-9]+$ && $HEAD =~ ^[0-9a-f]{40}$ && $SHA =~ ^[0-9a-f]{64}$ ]] || continue
  printf '%s' "$FPATH" | grep -Eq "^proofs/[A-Za-z0-9_.'-]+\.lean$" || continue
  W="$B/w"; rm -rf "$W/artifact"; mkdir -p "$W/artifact"
  rm -f "$W"/{attested,remerge,stale,rerun,order_hold}.flag "$W/reason.txt"
  printf '%s\n' "$PR" > "$W/artifact/pr.txt"
  jq -n --arg n "$(awk -F, '{print NF}' <<< "$ATT")" '{verdict: "accepted", reason: ("community-verified by " + $n + " trusted attesters, Lean re-check pending")}' > "$W/artifact/verdict.json"
  add_label "$PR" community-verified || { echo "#$PR: could not label: skipped"; continue; }
  # GITHUB_WORKSPACE unset: none of the merger's slot experiments (order tickets, step reads, rollouts) apply here.
  ( cd "$W" && env -u GITHUB_WORKSPACE OMA_ATTEST=1 REMERGE=1 RUN_URL="https://github.com/$REPO/pull/$PR" RUN_ID=0 RUN_ATTEMPT=3 \
      HEAD_SHA="$HEAD" bash base/tools/verdict_one.sh ) > "$W/v.log" 2>&1
  if [ -e "$W/attested.flag" ]; then
    N=$((N + 1)); echo "#$PR: merged on community attestation ($ATT)"
    comment "$PR" "**Merged on community attestation** by $(printf '%s' "$ATT" | sed 's/[^,]*/@&/g; s/,/, /g') (sha256 \`$SHA\`), after the linter from main passed. Status: *community-verified, Lean re-check pending*. It is credited once the Lean re-check passes; if the re-check fails, the proof is removed from main and every attester is flagged."
  else
    del_label "$PR" community-verified
    echo "#$PR: not merged: $(tail -c 300 "$W/v.log" | tr '\n' ' ')"
  fi
done < cands.tsv

# 3. Record (also catches a merge whose record failed in an earlier pass).
vote reconcile 2>&1 | tail -n 5
echo "pass done: $N merged on attestation"
