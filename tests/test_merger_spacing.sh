#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../tools/merger_spacing.sh"
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
export GITHUB_WORKSPACE=$fixture OMA_WRITER_SPACING=1 OMA_WRITER_CLOCK="$fixture/clock"

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
writer_transport true
if writer_transport touch "$fixture/push"; then exit 1; fi
[[ ! -e $fixture/push ]]

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
if writer_transport false; then exit 1; fi
read -r quiet_until < "$OMA_WRITER_CLOCK"
(( quiet_until >= $(date +%s) + 98 ))

echo "$(( $(date +%s) - 92 ))" > "$OMA_WRITER_CLOCK"
touch "$fixture/writer-block-main"
if writer_transport touch "$fixture/push"; then exit 1; fi
[[ ! -e $fixture/push ]]
rm "$fixture/writer-block-main"
echo "$(( $(date +%s) + 15 ))" > "$fixture/writer-next-push"
if writer_transport touch "$fixture/push"; then exit 1; fi
OMA_WRITER_RECONCILING=1 writer_transport touch "$fixture/push"
[[ -e $fixture/push ]]
