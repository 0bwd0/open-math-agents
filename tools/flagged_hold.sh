# Sourced by tools/verdict_one.sh, tools/merger_loop.sh and tools/backlog_pass.sh (trusted code; never PR content).
# flagged_hold <id> <main checkout>...: succeeds, printing "held: statement <id> is flagged", when <id> is a key of the
# "flagged" map of content/open_review.json (or content/community_review.json) on main and main has no proofs/<id>.lean
# yet. Such a proof gets no verdict, comment, close or merge from the merger (like tools/merger_hold.txt) until the flag
# is resolved (the id leaves "flagged") or a person merges a proof by hand. Statements, reductions and replacements of a
# proof already on main are never held. Everything is read from the commit HEAD of the first checkout given that is a
# readable git repository (main as the merger last pulled it, not the worktree, which can hold the checked file), or
# from its files when it has no git; a pull request's own copy of these files is never read. No API call.
# Workers on the same Actions runner can reuse the flagged keys of an immutable
# review blob. JSON-encoded keys keep a newline inside a key on a single line.
flagged_in_review_blob() {
  local dir=$1 blob=$2 id=$3 cache index tmp status
  if [[ -n ${RUNNER_TEMP:-} ]]; then
    cache="$RUNNER_TEMP/oma-flagged-keys"; index="$cache/$blob"
    if [[ ! -f $index ]] && mkdir -p "$cache" 2>/dev/null && tmp=$(mktemp "$index.tmp.XXXXXXXX" 2>/dev/null); then
      if (set -o pipefail; git -C "$dir" cat-file blob "$blob" | jq -c '(.flagged // {}) | objects | keys_unsorted[]') > "$tmp" 2>/dev/null; then
        mv -f "$tmp" "$index" 2>/dev/null || true
      fi
      rm -f "$tmp" 2>/dev/null || true
    fi
    if [[ -f $index && -r $index ]]; then
      LC_ALL=C grep -Fxq -- "\"$id\"" "$index" 2>/dev/null && return 0
      status=$?; [[ $status == 1 ]] && return 1
    fi
  fi
  (set -o pipefail; git -C "$dir" cat-file blob "$blob" |
    jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)') >/dev/null 2>&1
}

flagged_hold() {
  local id=$1 dir src revision blob
  shift
  [[ $id =~ ^[A-Za-z0-9_.\'-]+$ ]] || return 1
  for dir in "$@"; do
    [[ -n $dir && -d $dir ]] || continue
    if revision=$(git -C "$dir" rev-parse -q --verify 'HEAD^{commit}' 2>/dev/null); then
      # an unreadable review file (a gc or reset running in that checkout) means: ask the next checkout
      git -C "$dir" cat-file -e "$revision:content/open_review.json" 2>/dev/null || continue
      git -C "$dir" cat-file -e "$revision:proofs/$id.lean" 2>/dev/null && return 1   # proved on main: nothing to hold
      for src in content/open_review.json content/community_review.json; do
        blob=$(git -C "$dir" rev-parse --verify "$revision:$src" 2>/dev/null) || continue
        if flagged_in_review_blob "$dir" "$blob" "$id"; then
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
    if [[ -e $dir/content/open_review.json ]]; then
      [[ -e $dir/proofs/$id.lean ]] && return 1
      for src in content/open_review.json content/community_review.json; do
        [[ -r $dir/$src ]] || continue
        if jq -e --arg id "$id" '(.flagged // {}) | type == "object" and has($id)' "$dir/$src" >/dev/null 2>&1; then
          echo "held: statement $id is flagged ($src on main)"; return 0
        fi
      done
      return 1
    fi
  done
  return 1
}
