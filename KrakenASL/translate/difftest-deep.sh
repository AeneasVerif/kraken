#!/bin/bash
# The differential test at depth: difftest.py over many seeds, with and without --step, a few
# runs in parallel, with function-level coverage (coverage.py). Writes into OUT (default
# /tmp/kraken-difftest-deep): one log, outcome summary (.json) and coverage file per run,
# summary.txt (one line per run), and coverage.md (the merged coverage report). Exits nonzero if
# any run disagrees or fails.
#
# Usage: KrakenASL/translate/difftest-deep.sh [-s SEEDS] [-n PER_CLASS] [-p PARALLEL] [-j JOBS]
#                                             [-o OUT] [-C]
#   -s  number of seeds (default 10: seeds 1..10), each run without and with --step
#   -n  tests per instruction class and run (default 50)
#   -p  difftest.py runs at a time (default 4)
#   -j  aslref processes per run (default 8)
#   -C  no coverage (faster: aslref runs the slice uninstrumented)
# Run `prepare.py` and `lake build kraken_asl_run` first.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
SEEDS=10 PER=50 PAR=4 JOBS=8 OUT=/tmp/kraken-difftest-deep COV=1
while getopts s:n:p:j:o:C opt; do
  case $opt in
    s) SEEDS=$OPTARG ;; n) PER=$OPTARG ;; p) PAR=$OPTARG ;; j) JOBS=$OPTARG ;;
    o) OUT=$OPTARG ;; C) COV= ;; *) sed -n '2,15p' "$0"; exit 2 ;;
  esac
done
BIN="$ROOT/.lake/build/bin/kraken_asl_run"
[ -x "$BIN" ] || { echo "no $BIN: run lake build kraken_asl_run" >&2; exit 2; }
mkdir -p "$OUT"
rm -f "$OUT"/run-*.{log,json,cov.json} "$OUT/summary.txt" "$OUT/coverage.md"

run() {  # run SEED MODE: one difftest.py run, MODE plain or step
  local seed=$1 mode=$2 name="run-$1-$2" args=()
  [ "$mode" = step ] && args+=(--step)
  [ -n "$COV" ] && args+=(--coverage "$OUT/$name.cov.json")
  if python3 "$HERE/difftest.py" --seed "$seed" --per-class "$PER" --jobs "$JOBS" \
       --lean-bin "$BIN" --json "$OUT/$name.json" "${args[@]}" >"$OUT/$name.log" 2>&1; then
    echo "$name ok: $(tail -1 "$OUT/$name.log")"
  else
    echo "$name FAILED: $(tail -1 "$OUT/$name.log")"
  fi
}
export -f run
export HERE OUT PER JOBS BIN COV

for s in $(seq 1 "$SEEDS"); do printf '%s plain\n%s step\n' "$s" "$s"; done |
  xargs -P "$PAR" -L 1 bash -c 'run "$0" "$1"' | sort -V | tee "$OUT/summary.txt"

python3 - "$OUT" <<'EOF' | tee -a "$OUT/summary.txt"
import json, sys
from pathlib import Path
runs = [json.loads(p.read_text()) for p in sorted(Path(sys.argv[1]).glob("run-*[!v].json"))]
tot = {k: sum(r.get(k, 0) for r in runs)
       for k in ("tests", "agree", "disagree", "recurselimit")}
kinds = {}
for r in runs:
    for k, v in r["outcomes"].items():
        kinds[k] = kinds.get(k, 0) + v
print(f"total: {len(runs)} runs, {tot['tests']} tests, outcomes {kinds}, "
      f"agree {tot['agree']}, disagree {tot['disagree']}, "
      f"recursion limit (finding 9) {tot['recurselimit']}")
EOF
if [ -n "$COV" ]; then
  python3 "$HERE/coverage.py" "$OUT"/run-*.cov.json --md "$OUT/coverage.md" | tail -1 |
    tee -a "$OUT/summary.txt"
fi
! grep -q -e FAILED -e 'disagree [1-9]' "$OUT/summary.txt"
