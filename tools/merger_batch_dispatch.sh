# The batch checker answers every pull request whose check-proof run never happened (startup_failure, or a
# first-time contributor's run stuck at action_required). Its */30 schedule is dropped by GitHub under load: on
# 30 Nov no batch-check run started from 02:53 to 07:45 UTC, so new PRs waited hours without a verdict. The merger
# asks for one itself after 30 minutes idle. On 2 Dec GitHub marked a dispatch as started at enqueue time
# and still listed zero jobs 68 minutes later. Recover such a run only after checking for jobs and a live
# predecessor. A failed dispatch can still enqueue work, so space recovery requests by the same interval.
# Needs: GH_BIN GH_TOKEN_BASE REPO ROOT. Prints one line per dispatch attempt.
BATCH_DISPATCH_GAP=${BATCH_DISPATCH_GAP:-1800}
batch_check_get() {
  local remaining=$(($1 - SECONDS))
  shift
  (( remaining > 0 )) || return 1
  GH_TOKEN="$GH_TOKEN_BASE" timeout "$remaining" "$GH_BIN" api "repos/$REPO/$1" "${@:2}" 2>/dev/null
}
batch_check_state() {  # busy, queued <run IDs to inspect>, or the epoch of the latest start
  local runs
  runs=$(batch_check_get "$2" 'actions/workflows/batch-check.yml/runs?per_page=20') || return 1
  jq -er --argjson cutoff "$(($1 - BATCH_DISPATCH_GAP))" '
    .workflow_runs | arrays | [.[] | select(.status != "completed")] as $unfinished
    | if ($unfinished | length) == 0 then
        (map((.run_started_at // .created_at) | fromdateiso8601) | max // 0)
      elif any(.[]; (.status != "completed" and .status != "queued" and .status != "pending") or
          ((.updated_at // .run_started_at // .created_at) | fromdateiso8601) > $cutoff) then "busy"
      else "queued " + ($unfinished | map(.id | tostring) | join(" ")) end' <<< "$runs"
}
request_batch_check() {  # $1: now (epoch seconds)
  local now=$1 read_deadline=$((SECONDS + 60)) st reason id idle
  local stamp="$ROOT/batch-check-recovery-at" last=0 previous= route endpoint field reply rc detail
  local -a queued
  st=$(batch_check_state "$now" "$read_deadline") || return 0
  [[ $st != busy ]] || return 0
  if [[ -s $stamp ]]; then
    # Older versions recorded only the time. Keep that cooldown across upgrades.
    { IFS= read -r last || :; IFS= read -r previous || :; } < "$stamp" || return 0
    if [[ $last =~ ^[1-9][0-9]{0,9}$ ]] && (( last <= now + BATCH_DISPATCH_GAP )); then
      (( now - last >= BATCH_DISPATCH_GAP )) || return 0
    else
      last=0; previous=
    fi
  fi
  if [[ $st == "queued "* ]]; then
    read -r -a queued <<< "${st#queued }"
    for id in "${queued[@]}"; do
      [[ $id =~ ^[1-9][0-9]*$ ]] || return 0
      idle=$(batch_check_get "$read_deadline" "actions/runs/$id/jobs?filter=latest&per_page=1" \
        --jq '.total_count == 0 and .jobs == []') || return 0
      [[ $idle == true ]] || return 0
    done
    reason="queued without jobs for at least $(( BATCH_DISPATCH_GAP / 60 )) min"
    route=repository_dispatch
  else
    [[ $st =~ ^[0-9]+$ ]] && (( now - st >= BATCH_DISPATCH_GAP )) || return 0
    reason="last run started $(( (now - st) / 60 )) min ago"
    route=workflow_dispatch
    if (( st > last )); then previous=; fi   # intervening run, start a new recovery cycle
  fi
  # An older rerun can be active outside the 20 most recently created runs.
  idle=$(batch_check_get "$read_deadline" 'actions/workflows/batch-check.yml/runs?status=in_progress&per_page=1' \
    --jq '.total_count == 0 and .workflow_runs == []') || return 0
  [[ $idle == true ]] || return 0

  # A rejected request can still enqueue a run. Wait a full interval before trying the other API,
  # including when GitHub accepted the last request but never assigned any jobs.
  case "$previous" in
    workflow_dispatch) route=repository_dispatch ;;
    repository_dispatch) route=workflow_dispatch ;;
  esac
  if [[ $route == repository_dispatch ]]; then
    endpoint="repos/$REPO/dispatches"; field=event_type=batch-check-recovery
  else
    endpoint="repos/$REPO/actions/workflows/batch-check.yml/dispatches"; field=ref=main
  fi
  printf '%s\n' "$now" "$route" > "$stamp.tmp" && mv "$stamp.tmp" "$stamp" || return 0
  if reply=$(GH_TOKEN="$GH_TOKEN_BASE" timeout 60 "$GH_BIN" api -X POST "$endpoint" -f "$field" --include 2>/dev/null); then
    echo "$(date -u +%H:%M:%S) merger: batch-check requested ($reason) via $route"
  else
    rc=$?
    # Log only these two response headers, never raw error bodies or credentials.
    detail=$(awk '{
      sub(/\r$/, "")
      if ($1 ~ /^HTTP\/[0-9.]+$/ && $2 ~ /^[0-9][0-9][0-9]$/) print "HTTP " $2
      else if (tolower($1) == "x-github-request-id:" && $2 ~ /^[[:xdigit:]:-]+$/) print "request " $2
      else if (!NF) exit
    }' <<< "$reply" | paste -sd " " -)
    echo "$(date -u +%H:%M:%S) merger: batch-check request refused via $route (exit $rc${detail:+, $detail})"
  fi
}
