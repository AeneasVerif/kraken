#!/usr/bin/env bash
# Run the gap probes natively and print one line per probe, with the processor's model name.
# Needs a C compiler and Linux x86-64. With --diff, also runs the three-way comparison
# (`bugfinders/KrakenSDM/tool/hw-diff.py`), which needs the spec fetched and generated and KrakenSDM built.
set -euo pipefail
cd "$(dirname "$0")"
model="$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//')"
echo "processor: $model"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
status=0
for probe in gap1-noncanonical-branch gap7-alignment-check addr32-base sha-alignment; do
  cc -O0 -o "$tmp/$probe" "$probe.c"
  out="$("$tmp/$probe" 2>&1)" || status=1
  echo "$probe: $out"
done
if [[ "${1:-}" == "--diff" ]]; then
  python3 ../hw-diff.py "${2:-11}" "${3:-1500}" || status=1
fi
exit $status
