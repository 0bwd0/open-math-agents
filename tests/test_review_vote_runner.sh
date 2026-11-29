#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
base=$work/base
mkdir -p "$base/.github" "$base/tools" "$base/data/settled_elsewhere" "$base/content/proposals"
cp "$repo/tools/review_vote_runner.sh" "$base/tools/"
for path in tools/review_github.py tools/review_state.py tools/review_worker.py \
    data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz data/status_overrides.json \
    content/open_review.json content/community_review.json data/settled_elsewhere/community_reports.json \
    content/proposals/README.md; do
  printf 'fixture\n' > "$base/$path"
done
cat > "$base/tools/review_vote.py" <<'PY'
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

assert sys.argv[1:] == ["--apply"]
assert Path(os.environ["OMA_REVIEW_SNAPSHOT"], "pins.json").is_file()
child = subprocess.Popen([sys.executable, "-c", "import signal,time;signal.signal(signal.SIGTERM,signal.SIG_IGN); time.sleep(90)"])
Path(os.environ["TEST_READY"]).write_text(str(child.pid))
time.sleep(90)
PY
printf 'paused\n' > "$base/.github/community-review-bot"
git -C "$base" init -q
git -C "$base" add .
git -C "$base" -c user.name=test -c user.email=test@example.org commit -qm fixture

ROOT=$work
BASE_REV=$(git -C "$base" rev-parse HEAD)
NOW=$(date +%s)
END=$((NOW + 1000))
export GITHUB_RUN_ID=42 GH_TOKEN_BASE=fake TEST_READY="$work/ready"
# Read the owning functions without starting the proof merger.
source <(sed -n '/^REVIEW_PID=/,/^trap .*stop_review/{ /^trap /!p; }' "$repo/tools/merger_loop.sh")
review_tick
[[ -z $REVIEW_PID && ! -e $TEST_READY ]]
printf 'enabled\n\n' > "$base/.github/community-review-bot"
review_tick
[[ -z $REVIEW_PID && ! -e $TEST_READY ]]

printf 'enabled\n' > "$base/.github/community-review-bot"
git -C "$base" add .github
git -C "$base" -c user.name=test -c user.email=test@example.org commit -qm enable
BASE_REV=$(git -C "$base" rev-parse HEAD)
# The merger admits the supervisor promptly even while the base lock is held.
exec 7>>"$ROOT/base.lock"
flock -x 7
start=$SECONDS
review_tick 7>&-
[[ -n $REVIEW_PID && $((SECONDS - start)) -lt 4 && ! -e $TEST_READY ]]
flock -u 7
exec 7>&-
for i in $(seq 1 100); do [[ ! -s $TEST_READY ]] || break; sleep .1; done
[[ -s $TEST_READY ]]
pid=$(cat "$TEST_READY")
[[ -n $pid ]]
( exec 8>>"$ROOT/community-review.lock"; ! flock -n 8 )

# A main refresh that observes pause stops even a TERM-resistant descendant before quiescence.
printf 'paused\n' > "$base/.github/community-review-bot"
review_tick
[[ -z $REVIEW_PID ]]
if ps -o stat= -p "$pid" 2>/dev/null | grep -qv '^[[:space:]]*Z'; then
  echo "review child survived the pause" >&2
  exit 1
fi
( exec 8>>"$ROOT/community-review.lock"; flock -n 8 )
[[ $REVIEW_PAUSED == "$BASE_REV" ]]
echo "review runner gates, asynchronous lock and process-group pause passed"
