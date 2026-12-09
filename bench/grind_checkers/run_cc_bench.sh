#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Reproducible 4-way single-core pinned benchmark for `GrindCheckers.CC`:
#   1. `grind` in-kernel proof replay (`Environment.addDeclCore`)
#   2. `FastInterp` (`fi_bench --suite cc`, compiled native Lean binary) + `denoteK`
#   3. `LeanQbeNative` W^X JIT (`Common.ExecJit`) + `denoteK` (`runExec` + `pack64InterpHook`)
#   4. `clang -O3` C99 reference ceiling on extracted verified C0 `cc_solve_bytes`
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
TIER1_DIR="$ROOT/tier1"
# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"

PIN_CORE="${CC_BENCH_CORE:-0}"
BENCH_MEM="${CC_BENCH_MEM:-14G}"
BENCH_TIMEOUT="${BENCH_TIMEOUT:-900}"
LAKE_ENV=(env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2)

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-cc-bench.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "== 1. Ensuring CC.Proc, LeanQbeNative, LeanQbeAttest, Common & fi_bench are built ==" >&2
(cd "$ROOT" && ./scripts/build_bounded.sh -j 2 -m 8G -t 900 --wfail \
  LeanQbe.T.Examples.GrindCheckers.CC.Proc >&2)
(cd "$ROOT/native" && run_bounded --mem "$BENCH_MEM" --timeout "$BENCH_TIMEOUT" "${LAKE_ENV[@]}" lake build LeanQbeNative >&2)
(cd "$ROOT/attest" && run_bounded --mem "$BENCH_MEM" --timeout "$BENCH_TIMEOUT" "${LAKE_ENV[@]}" lake build --wfail LeanQbeAttest >&2)
(cd "$TIER1_DIR" && run_bounded --mem "$BENCH_MEM" --timeout "$BENCH_TIMEOUT" "${LAKE_ENV[@]}" lake build --wfail Common fi_bench >&2)

echo "== 2. Extracting verified C0 & building clang -O3 C99 baseline (cc_bench_c) ==" >&2
python3 -B "$BENCH_DIR/extract_cutsat_c0.py" --suite cc --root "$ROOT" --out "$TMP_DIR/cc_c0.c"
CC_CMD=()
leanqbe_resolve_cc_cmd CC_CMD "$ROOT"
"${CC_CMD[@]}" -std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
  -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$BENCH_DIR" \
  "$TMP_DIR/cc_c0.c" "$BENCH_DIR/cc_bench.c" -o "$TMP_DIR/cc_bench_c"

echo "== 3. Running 4-way benchmark pinned to CPU core $PIN_CORE ==" >&2
(
  cd "$TIER1_DIR"
  CC_FI_BENCH_BIN="$TIER1_DIR/.lake/build/bin/fi_bench" \
  CC_BENCH_C_BIN="$TMP_DIR/cc_bench_c" \
  CC_BENCH_TMP="$TMP_DIR" \
  run_bounded --mem "$BENCH_MEM" --timeout "$BENCH_TIMEOUT" "${LAKE_ENV[@]}" \
    taskset -c "$PIN_CORE" lake lean "$TIER1_DIR/Bench/GrindCheckers/CcBench.lean"
)
