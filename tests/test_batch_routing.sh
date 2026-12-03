#!/usr/bin/env bash
# A worker may see a retained merge ref or a one-file batch. Only the individual lane uses this filter.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export BC="$T/work" WS="$T/main" BATCH_CENSUS="$T/census" BATCH_ROUTE_REPOSITORY=owner/repo
export SHARD=0 SHARDS=1 LANES=1 FIXTURES="$T/issues" PATH="$T/bin:$PATH"
mkdir -p "$WS" "$BATCH_CENSUS" "$FIXTURES" "$T/bin"
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
[[ $1 == api && $2 == repos/owner/repo/issues/* ]] || exit 9
pr=${2##*/}
echo "$pr" >> "$FIXTURES/calls"
cat "$FIXTURES/$pr.json"
EOF
chmod +x "$T/bin/gh"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
h() { printf '%040d' "$1"; }
issue() {
  jq -n --argjson n "$1" --arg s "$2" --arg t "$3" \
    '{number:$n, state:$s, title:$t, pull_request:{url:"https://api.github.com/repos/owner/repo/pulls/1"}}' > "$FIXTURES/$1.json"
}
# 1 is a single-file batch on the same path as individual PR 2. The older batch must not hold 2.
issue 1 open '   [BaTcH] one proof'
issue 2 open 'Proof using [batch] notation'
issue 3 open '[batch] three proofs'
issue 4 closed 'A closed proof with a retained ref'
for p in 1 2 3 4; do
  echo "$p $(h "$p") m$p" >> "$BC/open.txt"
  printf 'm%d\t%s\t%d\t%d\t%s\t1\n' "$p" "$(h "$p")" "$p" "$(( p == 3 ? 3 : 1 ))" 'proofs/shared.lean' >> "$BC/meta.tsv"
done
# Exit when no eligible picks remain, as a worker with partial individual history would.
touch "$BATCH_CENSUS/rejection-gaps.tsv"
unset GH_TOKEN GITHUB_REPOSITORY
refresh_worker_main() { LAST_MAIN=$(date +%s); }
read_open_refs() { :; }
describe() { :; }
load_worker_routes() { :; }
prepare() {
  echo "$2" >> "$T/prepared"
  mkdir -p "$1"
  echo '{"verdict":"accepted","reason":"test"}' > "$1/verdict.json"
}
export BATCH_DEADLINE=$(( $(date +%s) + 60 ))
worker > "$T/log"
[[ $(cat "$T/prepared") == 2 ]]
[[ $(cut -f1 "$BC/done.tsv") == 2 && $(jq -r .pr "$BC/verdicts.jsonl") == 2 ]]
[[ $(sort -n "$FIXTURES/calls" | paste -sd, -) == 1,2,3,4 ]]
[[ ! -s "$BC/rej.tsv" ]]

# Rerouting uses a temporary hold. Retitling or reopening must work at the same head.
declare -a LANE_ITEM=()
[[ -z $(pick 2) ]]
awk 'BEGIN{OFS="\t"} {$4=0; print}' "$BC/individual-holds.tsv" > "$T/expired"
mv "$T/expired" "$BC/individual-holds.tsv"
issue 1 open 'Proof after retitle'
issue 4 open 'Reopened proof'
[[ $(pick 2) == "1 $(h 1) m1" ]]
individual_candidate 1 "$(h 1)"
individual_candidate 4 "$(h 4)"

# Bad responses hold this filing's place without writing a verdict. A later metadata read can recover.
route_retry_at=0
rm "$FIXTURES/1.json"
if individual_candidate 1 "$(h 1)"; then exit 1; fi
[[ $route_retry_at -gt $(date +%s) ]]
[[ $(pick 2) == "3 $(h 3) m3" ]]  # independent multifile group can still be selected
before=$(wc -l < "$FIXTURES/calls")
if individual_candidate 3 "$(h 3)"; then exit 1; fi
[[ $(wc -l < "$FIXTURES/calls") == "$before" ]]
for body in '{"number":1,"title":"PR","state":"open"}' '{"number":2,"title":"PR","state":"open","pull_request":{}}' 'null'; do
  route_retry_at=0
  echo "$body" > "$FIXTURES/1.json"
  if individual_candidate 1 "$(h 1)"; then exit 1; fi
done
[[ $(cut -f1 "$BC/done.tsv") == 2 && $(jq -r .pr "$BC/verdicts.jsonl") == 2 ]]
# The dedicated lane passes a synthetic one-file commit even when the original PR is titled [batch].
issue 1 open '[batch] combined proofs'
[[ $(commit_check "$T/file-check" 1 fake | jq -r .verdict) == accepted ]]
echo 'individual routing: batches, closed refs, filing order, metadata failures, retitles and dedicated per-file checks passed'
