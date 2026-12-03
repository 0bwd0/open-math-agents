#!/usr/bin/env bash
# The list of every open batch (tools/batch_lib.sh list_open_batches) against a mock of GitHub's search, which gives at
# most 1,000 results per query (10 pages of 100; an 11th page is an error, HTTP 422): past that, the listing goes on in
# windows (created:>= the last result's opening time), keeps each pull request once (the results opened in a window's
# last second come again in the next), and is complete, oldest first. Anything that leaves it partial fails (exit 1):
# a page that cannot be read, results the search says are incomplete, a window that does not go further (over 1,000
# results in one second, or created:>= not applied), more pages than BATCH_LIST_PAGES. Callers then hold everything
# (tools/site_batch.sh, tests/test_site_batch.sh 3e2): an unlisted batch would let a copy of its file land first.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap '[[ -n ${KEEP:-} ]] || rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r BATCH_LIST_RETRY_SECONDS=0 MOCK_DATA="$T/data.json" MOCK_CALLS="$T/calls" MOCK_DIR="$T"
mkdir -p "$T/bin"
# the mock: the results matching q (created:>= applied unless MOCK_IGNORE_SINCE), sorted by opening time, 100 a page;
# MOCK_INCOMPLETE: "incomplete_results" in every window after the first; MOCK_FAIL: a window's page ("<since>|<page>",
# since empty for the first window) that fails, MOCK_FAIL_ONCE: only once
cat > "$T/bin/gh" <<'EOF'
#!/usr/bin/env bash
[[ " $* " == *" search/issues "* ]] || { echo "unexpected gh $*" >&2; exit 1; }
q=""; page=1; filter=${!#}
for a; do case $a in q=*) q=${a#q=} ;; page=*) page=${a#page=} ;; esac; done
since=""; [[ $q =~ created:\>=([^ ]+) ]] && since=${BASH_REMATCH[1]}
echo "$since|$page" >> "$MOCK_CALLS"
(( page <= 10 )) || { echo "gh: Cannot access beyond the first 1000 results (HTTP 422)" >&2; exit 1; }
if [[ -n ${MOCK_FAIL:-} && "$since|$page" == "$MOCK_FAIL" ]]; then
  if [[ -z ${MOCK_FAIL_ONCE:-} || ! -e $MOCK_DIR/failed ]]; then touch "$MOCK_DIR/failed"; echo "gh: HTTP 502" >&2; exit 1; fi
fi
[[ -n ${MOCK_IGNORE_SINCE:-} ]] && since=""
inc=false; [[ -n ${MOCK_INCOMPLETE:-} && -n $since ]] && inc=true
jq --arg s "$since" --argjson p "$page" --argjson inc "$inc" \
  '[.[] | select($s == "" or .created_at >= $s)] | sort_by(.created_at, .number)
   | {total_count: length, incomplete_results: $inc, items: .[($p - 1) * 100 : $p * 100]}' "$MOCK_DATA" | jq -r "$filter"
EOF
chmod +x "$T/bin/gh"; export PATH="$T/bin:$PATH"
source "$here/tools/batch_lib.sh"

data() {  # $1 results, $2 results per second of opening time: every 7th is a pull request whose title is not a batch
  jq -n --argjson n "$1" --argjson per "$2" '[range(0; $n) | {number: (100000 + . * 3),
    title: (if . % 7 == 3 then "Fix the [batch] docs" else "[batch] \(.) files" end), user: {login: "u\(. % 5)"},
    created_at: (1796000000 + (. / $per | floor) | todate)}]' > "$MOCK_DATA"
}
expected() { jq -r 'sort_by(.created_at, .number)[] | select(.title | test("^\\s*\\[batch\\]"; "i")) | "\(.number) \(.user.login) \(.created_at)"' "$MOCK_DATA"; }
list() { rm -f "$MOCK_CALLS" "$T/failed"; : > "$MOCK_CALLS"; list_open_batches "$T/out" 2> "$T/err"; }

# 1. 2,345 results (7 a second, so 6 of window 1's last results come again in window 2): every batch once, oldest first,
# in "<number> <author> <opened>" lines; the non-batch titles left out; no page past the 10th asked for.
data 2345 7
list || fail "listing: $(cat "$T/err")"
diff <(expected) "$T/out" > "$T/diff" || fail "listing differs from every open batch: $(head -5 "$T/diff")"
(( $(wc -l < "$T/out") == $(expected | wc -l) && $(expected | wc -l) > 2000 )) || fail "count: $(wc -l < "$T/out")"
[[ -z $(cut -d' ' -f1 "$T/out" | sort | uniq -d) ]] || fail "a pull request listed twice"
! grep -q '|1[1-9]$' "$MOCK_CALLS" || fail "a page past the 10th asked for"
# windows: 10 pages from the start, 10 from the opening time of result 999 (results 994..1993), 4 from that of 1993
[[ $(wc -l < "$MOCK_CALLS") == 24 && $(cut -d'|' -f1 "$MOCK_CALLS" | sort -u | wc -l) == 3 ]] || fail "calls: $(wc -l < "$MOCK_CALLS") $(cut -d'|' -f1 "$MOCK_CALLS" | sort -u | tr '\n' ' ')"
grep -qx "$(jq -r '.[999].created_at' "$MOCK_DATA")|1" "$MOCK_CALLS" || fail "window 2 does not start at result 999's opening time"

# 2. Fewer than 1,000, and exactly 1,000 (a full 10th page; the next window brings only the last second again): complete.
data 250 3; list && diff -q <(expected) "$T/out" > /dev/null || fail "250 results: $(cat "$T/err")"
[[ $(wc -l < "$MOCK_CALLS") == 3 ]] || fail "250 results: $(wc -l < "$MOCK_CALLS") calls"
data 1000 4; list && diff -q <(expected) "$T/out" > /dev/null || fail "1,000 results: $(cat "$T/err")"
[[ $(wc -l < "$MOCK_CALLS") == 11 ]] || fail "1,000 results: $(wc -l < "$MOCK_CALLS") calls"
data 0 1; list && [[ ! -s $T/out ]] || fail "no open batch: $(cat "$T/err")"

# 3. A page that fails once is tried again (BATCH_LIST_TRIES): complete; one that keeps failing: the listing fails.
data 2345 7; w2=$(jq -r '.[999].created_at' "$MOCK_DATA")
MOCK_FAIL="$w2|3" MOCK_FAIL_ONCE=1 list && diff -q <(expected) "$T/out" > /dev/null || fail "a page failing once: $(cat "$T/err")"
rc=0; MOCK_FAIL="$w2|3" list || rc=$?
(( rc == 1 )) || fail "a page that keeps failing: exit $rc"
[[ $(grep -cx "$w2|3" "$MOCK_CALLS") == 3 ]] || fail "a page that keeps failing: tried $(grep -cx "$w2|3" "$MOCK_CALLS") times, not 3"
grep -q 'could not be read' "$T/err" || fail "a page that keeps failing: not logged"

# 4. Results the search says are incomplete (in window 2): fails.
rc=0; MOCK_INCOMPLETE=1 list || rc=$?
(( rc == 1 )) || fail "incomplete results: exit $rc"

# 5. Truncated: created:>= not applied (every window the same 1,000 oldest), or over 1,000 results opened in one
# second (the window cannot go further): fails, never the 1,000 oldest passing for all.
rc=0; MOCK_IGNORE_SINCE=1 list || rc=$?
(( rc == 1 )) && grep -q 'does not go past' "$T/err" || fail "a window that does not go further: exit $rc: $(cat "$T/err")"
(( $(wc -l < "$MOCK_CALLS") <= 20 )) || fail "a window that does not go further: $(wc -l < "$MOCK_CALLS") calls"
data 1150 1150; rc=0; list || rc=$?
(( rc == 1 )) || fail "over 1,000 results in one second: exit $rc"

# 6. More pages than BATCH_LIST_PAGES: fails.
data 2345 7; rc=0; BATCH_LIST_PAGES=20 list || rc=$?
(( rc == 1 )) && grep -q 'over 20 pages' "$T/err" || fail "page bound: exit $rc: $(cat "$T/err")"
(( $(wc -l < "$MOCK_CALLS") == 20 )) || fail "page bound: $(wc -l < "$MOCK_CALLS") calls"

if (( FAILS )); then echo "$FAILS failure(s)" >&2; exit 1; fi
echo "open batch listing: all checks passed"
