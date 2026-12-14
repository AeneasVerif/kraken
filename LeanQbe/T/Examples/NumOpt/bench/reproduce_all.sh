#!/usr/bin/env bash
# One-command reproducible test & benchmark runner for Verified NumOpt.
# Usage: bash LeanQbe/T/Examples/NumOpt/bench/reproduce_all.sh [--quick | --full] [--skip-lean]
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
NUMOPT_DIR="$(cd "$BENCH_DIR/.." && pwd)"
REPO_ROOT="$(cd "$NUMOPT_DIR/../../../.." && pwd)"

MODE="quick"
SKIP_LEAN=0
for arg in "$@"; do
  case "$arg" in
    --quick) MODE="quick" ;;
    --full) MODE="full" ;;
    --skip-lean) SKIP_LEAN=1 ;;
    -h|--help)
      echo "Usage: $0 [--quick | --full] [--skip-lean]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

CXX="${CXX:-g++}"
INC_FLAGS=(
  "-I$REPO_ROOT/LeanQbe/T/Frontend/C0"
  "-I$NUMOPT_DIR/Interval"
  "-I$NUMOPT_DIR/Src/c0"
  "-I$NUMOPT_DIR/Src/Stage1Untrusted/c0"
)
OPT_FLAGS=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror)

BIN_DIR="$BENCH_DIR/bin"
RES_DIR="$BENCH_DIR/results"
PLOTS_DIR="$BENCH_DIR/plots"
CACHE_DIR="$BENCH_DIR/.cache"
mkdir -p "$BIN_DIR" "$RES_DIR" "$PLOTS_DIR" "$CACHE_DIR"

echo "=== [1/7] Running NumOpt C++17 ASan+UBSan+-Werror test suite ==="
if [ "$MODE" = "quick" ]; then
  bash "$NUMOPT_DIR/test/run_tests.sh" --quick
else
  bash "$NUMOPT_DIR/test/run_tests.sh"
fi

echo "=== [2/7] Building & running bench_bwen (Convex BWEN/Elitist/Group-SGL) ==="
"$CXX" "${OPT_FLAGS[@]}" "${INC_FLAGS[@]}" "$BENCH_DIR/bench_bwen.cpp" -o "$BIN_DIR/bench_bwen" -lm
"$BIN_DIR/bench_bwen" | tee "$RES_DIR/bench_bwen.txt"

echo "=== [3/7] Preparing deterministic spectral datasets (mode=$MODE) ==="
if [ "$MODE" = "quick" ]; then
  python3 -B "$BENCH_DIR/fetch_spectral_datasets.py" --quick --synthetic --cache-dir "$CACHE_DIR"
  TASKS_TSV="$CACHE_DIR/tasks_quick.tsv"
  NOISY_TSV="$CACHE_DIR/noisy_tasks_quick.tsv"
else
  python3 -B "$BENCH_DIR/fetch_spectral_datasets.py" --full --cache-dir "$CACHE_DIR"
  TASKS_TSV="$CACHE_DIR/tasks_288.tsv"
  NOISY_TSV="$CACHE_DIR/noisy_tasks_270.tsv"
fi

echo "=== [4/7] Building & running bench_l0_card_288 ==="
"$CXX" "${OPT_FLAGS[@]}" "${INC_FLAGS[@]}" \
  "$BENCH_DIR/bench_l0_card_288.cpp" -o "$BIN_DIR/bench_l0_card_288" -lm
"$BIN_DIR/bench_l0_card_288" "$TASKS_TSV" "$RES_DIR/l0_card_288.csv"

echo "=== [5/7] Building & running bench_noisy_topm ==="
"$CXX" "${OPT_FLAGS[@]}" -Wno-unused-function "${INC_FLAGS[@]}" \
  "$BENCH_DIR/bench_noisy_topm.cpp" -o "$BIN_DIR/bench_noisy_topm" -lm
"$BIN_DIR/bench_noisy_topm" \
  --tasks "$NOISY_TSV" \
  --out-roc "$RES_DIR/topm_roc_pareto.csv" \
  --out-tol "$RES_DIR/tol_sensitivity.csv" \
  --out-path "$RES_DIR/card_path_elbow.csv"

echo "=== [6/7] Running tier1 LeanQbe W^X JIT benchmarks (numopt_bench & l0_card_bench) ==="
if [ "$SKIP_LEAN" -eq 0 ]; then
  "$CXX" "${OPT_FLAGS[@]}" "${INC_FLAGS[@]}" \
    "$REPO_ROOT/tier1/Bench/NumOpt/bwen_ref.cpp" -o "$BIN_DIR/bwen_ref" -lm
  NUMOPT_BENCH_BIN="$REPO_ROOT/tier1/.lake/build/bin/numopt_bench"
  L0CARD_BENCH_BIN="$REPO_ROOT/tier1/.lake/build/bin/l0_card_bench"
  if [ ! -x "$NUMOPT_BENCH_BIN" ] || [ ! -x "$L0CARD_BENCH_BIN" ]; then
    echo "Building tier1 numopt_bench & l0_card_bench..."
    (cd "$REPO_ROOT/tier1" && lake build --wfail numopt_bench l0_card_bench)
  fi
  if [ "$MODE" = "quick" ]; then
    "$NUMOPT_BENCH_BIN" --ref "$BIN_DIR/bwen_ref" --mode twostage --no-interp --reps-check 2 \
      --tmp-dir "$CACHE_DIR/numopt_bench_tmp" | tee "$RES_DIR/numopt_bench.txt"
    FIRST_BWN1="$(head -n 1 "$TASKS_TSV" | cut -f11)"
    "$L0CARD_BENCH_BIN" --bwn1 "$FIRST_BWN1" --mode ext3 --K 3 --M 5 --reps 1 --verify \
      | tee "$RES_DIR/l0_card_bench.txt"
  else
    "$NUMOPT_BENCH_BIN" --ref "$BIN_DIR/bwen_ref" --mode twostage --no-interp \
      --tmp-dir "$CACHE_DIR/numopt_bench_tmp" | tee "$RES_DIR/numopt_bench.txt"
    FIRST_BWN1="$(head -n 1 "$TASKS_TSV" | cut -f11)"
    "$L0CARD_BENCH_BIN" --bwn1 "$FIRST_BWN1" --mode ext3 --K 3 --M 10 --reps 3 --verify \
      | tee "$RES_DIR/l0_card_bench.txt"
  fi
else
  echo "Skipping tier1 Lean benchmarks (--skip-lean)."
fi

echo "=== [7/7] Generating SVG charts into bench/plots/ ==="
python3 -B "$BENCH_DIR/generate_charts.py" --results-dir "$RES_DIR" --plots-dir "$PLOTS_DIR"
ls -la "$RES_DIR" "$PLOTS_DIR"

echo "=== NumOpt bench/reproduce_all.sh ($MODE): ALL PASSED ==="
