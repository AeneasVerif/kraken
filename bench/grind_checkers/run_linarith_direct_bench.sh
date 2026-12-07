#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# End-to-end Meta + Kernel single-core pinned benchmark for `LFK1-Direct` (`GrindWasmHost` +
# self-certifying acyclic Wasm-SFI Dual-Simplex wrapping verified `G1a` `lfk_check_bytes`),
# backed directly by `bench_exec --direct` and `BenchKernel` (zero inline Lean heredocs!).
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"

PIN_CORE="${LINARITH_BENCH_CORE:-0}"
BENCH_MEM="${LINARITH_BENCH_MEM:-14G}"
BENCH_TIMEOUT="${LINARITH_BENCH_TIMEOUT:-900}"
GRIND_CASE_TIMEOUT="${GRIND_CASE_TIMEOUT:-45}"

run_bounded() {
  local -a cgroup_cmd=()
  build_cgroup_cmd cgroup_cmd "$BENCH_MEM" "" leanqbe-builds.slice -- \
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2 \
    "$@"
  timeout "$BENCH_TIMEOUT" "${cgroup_cmd[@]}"
}

PIN=()
if command -v taskset >/dev/null 2>&1; then
  PIN=(taskset -c "$PIN_CORE")
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-lfk-direct-bench.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "== 1. Building bench_exec & BenchKernel in bench/grind_checkers ==" >&2
(cd "$BENCH_DIR" && run_bounded lake build --wfail bench_exec BenchKernel >&2)

EXEC_OUT="$TMP_DIR/exec.tsv"
KERN_OUT="$TMP_DIR/kern.tsv"
: >"$KERN_OUT"

echo "== 2. Running compiled native bench_exec --direct (pinned core $PIN_CORE) ==" >&2
(cd "$BENCH_DIR" && run_bounded "${PIN[@]}" ./.lake/build/bin/bench_exec --direct) \
  | tee "$EXEC_OUT" >&2

echo "== 3. Running pure C++ kernel BenchKernel (grind + denoteK, ${GRIND_CASE_TIMEOUT}s cap/case) ==" >&2
run_kcase() {
  local denk_expr="$1"
  local grind_expr="$2"
  local label="$3"
  echo "  -> $label" >&2
  (cd "$BENCH_DIR" && timeout "$GRIND_CASE_TIMEOUT" env -u LAKE_CACHE_DIR LEAN_NUM_THREADS=2 \
    lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1) <<EOF
import BenchKernel
#eval $denk_expr
EOF
  (cd "$BENCH_DIR" && timeout "$GRIND_CASE_TIMEOUT" env -u LAKE_CACHE_DIR LEAN_NUM_THREADS=2 \
    lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1) <<EOF || \
    echo -e "GRIND\t${label}\tTIMEOUT\tTIMEOUT" >>"$KERN_OUT"
import BenchKernel
#eval $grind_expr
EOF
}

for n in 20 35 50; do
  run_kcase "runDirectCycleDenk $n" "runDirectCycleGrind $n" "Linarith_${n}"
done
for k in 10 40 85; do
  run_kcase "runDirectChainDenk $k" "runDirectChainGrind $k" "lin_bigchain3_${k}"
done

echo ""
echo "=== 4. End-to-End Meta + Kernel Comparison Table (best-of-5, pinned CPU $PIN_CORE) ==="
python3 - "$EXEC_OUT" "$KERN_OUT" <<'PY'
import sys

exec_rows, order = {}, []
setup_line = sat_line = ""
for line in open(sys.argv[1]):
    parts = line.strip().split("\t")
    if not parts:
        continue
    if parts[0] == "SETUP":
        setup_line = "  ".join(parts[1:])
    elif parts[0] == "SAT_CHECK":
        sat_line = " ".join(parts[1:])
    elif parts[0] == "ROW":
        _, lbl, g_enc, g_fi, g_jit, d_enc, d_fi, d_jit = parts
        exec_rows[lbl] = tuple(map(float, (g_enc, g_fi, g_jit, d_enc, d_fi, d_jit)))
        order.append(lbl)

den_g1a, den_dir, grind_rows = {}, {}, {}
for line in open(sys.argv[2]):
    parts = line.strip().split("\t")
    if len(parts) >= 3 and parts[0] == "DENK_G1A":
        den_g1a[parts[1]] = float(parts[2])
    elif len(parts) >= 3 and parts[0] == "DENK_DIR":
        den_dir[parts[1]] = float(parts[2])
    elif len(parts) >= 4 and parts[0] == "GRIND" and parts[1] not in grind_rows:
        grind_rows[parts[1]] = (parts[2], parts[3])

def parse_opt(s):
    return s if s in ("FAIL", "TIMEOUT", None) else float(s)

def fmt_ms(x):
    if isinstance(x, str) or x is None:
        return x or "FAIL"
    return f"{x*1000:.2f}us" if x < 0.01 else f"{x:.2f}"

def fmt_sp(a, b):
    return f"inf ({a})" if (isinstance(a, str) or a is None) else f"{a/b:.1f}x"

print(f"One-time setup: {setup_line}\nSAT soundness check: {sat_line}\n")
print(
    "| Benchmark | grind Meta (ms) | grind Kern (ms) | grind Total (ms) "
    "| G1a Check FI (ms) | G1a Check JIT (ms) | G1a+Meta Total (ms) "
    "| Direct FI Run (ms) | Direct JIT Run (ms) | Direct Kern (ms) "
    "| Direct FI E2E (ms) | Direct JIT E2E (ms) | FI E2E vs grind | JIT E2E vs grind |"
)
print("|---|" + "---:|" * 13)
for lbl in order:
    g_enc, g_fi, g_jit, d_enc, d_fi, d_jit = exec_rows[lbl]
    dk_g1a, dk_dir = den_g1a.get(lbl, 0.0), den_dir.get(lbl, 0.0)
    gt_raw, gk_raw = grind_rows.get(lbl, ("FAIL", "FAIL"))
    gt, gk = parse_opt(gt_raw), parse_opt(gk_raw)
    gtot = (gt + gk) if (isinstance(gt, float) and isinstance(gk, float)) else gt_raw
    g1a_fi_chk, g1a_jit_chk = g_enc + g_fi + dk_g1a, g_enc + g_jit + dk_g1a
    g1a_meta_tot = (gt + g1a_jit_chk) if isinstance(gt, float) else gt_raw
    dir_fi_e2e, dir_jit_e2e = d_enc + d_fi + dk_dir, d_enc + d_jit + dk_dir
    print(
        f"| `{lbl}` | {fmt_ms(gt)} | {fmt_ms(gk)} | {fmt_ms(gtot)} "
        f"| {fmt_ms(g1a_fi_chk)} | {fmt_ms(g1a_jit_chk)} | {fmt_ms(g1a_meta_tot)} "
        f"| {fmt_ms(d_fi)} | {fmt_ms(d_jit)} | {fmt_ms(dk_dir)} "
        f"| **{fmt_ms(dir_fi_e2e)}** | **{fmt_ms(dir_jit_e2e)}** "
        f"| **{fmt_sp(gtot, dir_fi_e2e)}** | **{fmt_sp(gtot, dir_jit_e2e)}** |"
    )
PY
