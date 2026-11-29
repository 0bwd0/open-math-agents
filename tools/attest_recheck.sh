#!/usr/bin/env bash
# Low-priority Lean re-check of the proofs merged on community attestation (run by attest-recheck.yml: read-only
# token, no secrets). Each file is compiled by tools/check.sh inside bubblewrap, as in the batch checker
# (tools/batch_check.sh sandbox()): no network, empty environment, toolchain and Mathlib read-only, a throw-away copy
# of formal-conjectures, one output directory per file. The result lines are written by this harness, never by a check:
# {"pr", "sha256", "verdict", "reason"} in $OUT/results.jsonl; the merger (tools/attest_lane.sh) believes a line only
# for a pending entry with that exact sha256. A fault (or a file that cannot be read) writes nothing: it stays pending.
# Env: WS (checkout of main), OMA_FC, ELAN_HOME, OUT, TODO (pr head path sha256 per line), [BC] [BUDGET seconds].
set -uo pipefail
WS=${WS:?}; OUT=${OUT:?}; TODO=${TODO:?}; BC=${BC:-/mnt/oma/attest}
mkdir -p "$OUT" "$BC"; : > "$OUT/results.jsonl"
DEADLINE=$(( $(date -u +%s) + ${BUDGET:-4800} ))
while IFS=$'\t' read -r PR HEAD F SHA; do
  [ "$(date -u +%s)" -lt "$DEADLINE" ] || { echo "time budget spent: the rest waits for the next run"; break; }
  [[ $PR =~ ^[0-9]+$ && $HEAD =~ ^[0-9a-f]{40}$ && $SHA =~ ^[0-9a-f]{64}$ ]] || continue
  printf '%s' "$F" | grep -Eq "^proofs/[A-Za-z0-9_.'-]+\.lean$" || continue
  W="$BC/w"; rm -rf "$W"; mkdir -p "$W/root" "$W/out" "$W/up/.lake/packages"
  # The attested bytes: the pull request's head commit (reachable after the merge), checked against the recorded sha256.
  { git -C "$WS" fetch -q --no-tags --depth 1 origin "$HEAD" 2>/dev/null || git -C "$WS" fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head"; } &&
    git -C "$WS" show "$HEAD:$F" > "$W/file.lean" 2>/dev/null || { echo "#$PR: head not readable: skipped"; continue; }
  [ "$(sha256sum < "$W/file.lean" | cut -d' ' -f1)" = "$SHA" ] || { echo "#$PR: content differs from the attested sha256: skipped"; continue; }
  cp -al "$WS/tools" "$WS/data" "$WS/reductions" "$WS/statements" "$W/root/" 2>/dev/null ||
    { rm -rf "$W/root"/*; cp -a "$WS/tools" "$WS/data" "$WS/reductions" "$WS/statements" "$W/root/"; } || continue
  mkdir -p "$W/root/proofs"; cp "$W/file.lean" "$W/root/$F"
  (cd "$OMA_FC" && tar --exclude=./.lake -cf - .) | tar -xf - -C "$W/up"
  cp -a "$OMA_FC/.lake/build" "$W/up/.lake/build"
  timeout -k 30 3400 bwrap --unshare-all --die-with-parent --new-session --clearenv \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --ro-bind /etc /etc --proc /proc --dev /dev --tmpfs /tmp \
    --ro-bind "$ELAN_HOME" "$ELAN_HOME" \
    --bind "$W/up" "$OMA_FC" --ro-bind "$OMA_FC/.lake/packages" "$OMA_FC/.lake/packages" \
    --ro-bind "$W/root" /work/root --bind "$W/out" /work/out --chdir /work/root \
    --setenv PATH "$ELAN_HOME/bin:/usr/bin:/bin" --setenv HOME /tmp --setenv LANG C.UTF-8 \
    --setenv ELAN_HOME "$ELAN_HOME" --setenv OMA_FC "$OMA_FC" \
    bash tools/check.sh "$F" /work/out/verdict.json > "$W/sandbox.log" 2>&1
  LINE=$(PR="$PR" SHA="$SHA" python3 -I - "$W/out/verdict.json" <<'PY'
import json, os, sys
try:
    d = json.load(open(sys.argv[1]))
    v = d.get("verdict") if isinstance(d, dict) else None
except Exception:
    v = None
if v in ("accepted", "rejected"):
    print(json.dumps({"pr": int(os.environ["PR"]), "sha256": os.environ["SHA"], "verdict": v,
                      "reason": str(d.get("reason", ""))[:300]}))
PY
)
  if [ -n "$LINE" ]; then printf '%s\n' "$LINE" >> "$OUT/results.jsonl"; echo "#$PR $F: $LINE"
  else echo "#$PR $F: fault (stays pending): $(tail -c 300 "$W/sandbox.log" | tr '\n' ' ')"; fi
done < "$TODO"
rm -rf "$BC/w"
echo "$(wc -l < "$OUT/results.jsonl") results"
