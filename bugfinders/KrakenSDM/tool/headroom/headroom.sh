#!/bin/bash
# Headroom audit: elaborate every hand-written KrakenSDM Lean file with reduced resource limits, to
# find the proofs closest to the defaults (200000 heartbeats, recursion depth 512) before they fail.
#
# Usage (from the repository root, after `lake build KrakenSDM`):
#   bugfinders/KrakenSDM/tool/headroom/headroom.sh <outdir> [heartbeats=100000] [recdepth=256] [jobs=6]
#   python3 bugfinders/KrakenSDM/tool/headroom/report.py <outdir> .
# The target is no failure at the defaults' half (the default arguments).
out=$1; hb=${2:-100000}; rd=${3:-256}; jobs=${4:-6}
if [ -z "$out" ]; then echo "usage: $0 <outdir> [heartbeats] [recdepth] [jobs]"; exit 2; fi
mkdir -p "$out"
rm -f "$out/times.txt"
git ls-files 'bugfinders/KrakenSDM/*.lean' 'bugfinders/KrakenSDM/**/*.lean' | grep -v Generated > "$out/files.txt"
one() {
  f=$1; out=$2; hb=$3; rd=$4
  log="$out/$(echo "$f" | tr '/' '_').log"
  s=$(date +%s)
  LEAN_NUM_THREADS=2 timeout 1800 lake env lean -DmaxHeartbeats="$hb" -DmaxRecDepth="$rd" "$f" > "$log" 2>&1
  echo "$f $(( $(date +%s) - s ))" >> "$out/times.txt"
}
export -f one
xargs -P "$jobs" -I{} bash -c "one {} '$out' '$hb' '$rd'" < "$out/files.txt"
echo "done: python3 bugfinders/KrakenSDM/tool/headroom/report.py $out ."
