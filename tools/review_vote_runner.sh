#!/usr/bin/env bash
# Invoked under one merger-owned process group and already inside the watchdog.
set -euo pipefail
root=$1
base="$root/base"
export OMA_REVIEW_STARTED
OMA_REVIEW_STARTED=$(date +%s)
export OMA_REVIEW_LOCK_FD=9 OMA_REVIEW_LOCK_PATH="$root/community-review.lock"
exec 9>>"$OMA_REVIEW_LOCK_PATH"
flock -n 9 || exit 0
snapshot=$(mktemp -d "$root/community-review.XXXXXXXX")
trap 'rm -rf -- "$snapshot"' EXIT
(
  flock -s -w 5 7 || { echo "reviews: snapshot lock busy"; exit 75; }
  head=$(git -C "$base" rev-parse HEAD)
  # Read the tracked bytes without command substitution stripping line endings.
  git -C "$base" show "$head:.github/community-review-bot" > "$snapshot/activation" || exit 75
  cmp -s "$snapshot/activation" <(printf 'enabled\n') ||
    cmp -s "$snapshot/activation" <(printf enabled) || exit 75
  paths=(.github/community-review-bot
         tools/review_vote.py tools/review_github.py tools/review_state.py tools/review_worker.py
         data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz data/status_overrides.json
         content/open_review.json content/community_review.json data/settled_elsewhere/community_reports.json
         content/proposals)
  git -C "$base" archive "$head" -- "${paths[@]}" | tar -x -C "$snapshot"
  git -C "$base" ls-tree -rz "$head" -- "${paths[@]}" |
    python3 -I -c '
import json, sys
rows = sys.stdin.buffer.read().rstrip(b"\0").split(b"\0")
print(json.dumps({name.decode(): meta.split()[2].decode()
                  for meta, name in (row.split(b"\t", 1) for row in rows)}))
' > "$snapshot/pins.json"
) 7>>"$root/base.lock" || exit $?
export GH_TOKEN="$GH_TOKEN_BASE" OMA_REVIEW_SNAPSHOT="$snapshot" OMA_REVIEW_CHECKOUT="$base"
python3 -I "$snapshot/tools/review_vote.py" --apply
