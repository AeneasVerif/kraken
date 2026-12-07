#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

echo "=== 1. Compiling clang -O3 reference ==="
clang -O3 -Wall -Wextra -o lfk_order_ref lfk_order_ref.c

echo "=== 2. Building bench_exec & BenchKernel (bounded LEAN_NUM_THREADS=2) ==="
LEAN_NUM_THREADS=2 lake build --wfail bench_exec BenchKernel

PIN=()
if command -v taskset >/dev/null 2>&1; then
  PIN=(taskset -c 0)
fi

EXEC_OUT="/tmp/grind_bench_exec.tsv"
KERN_OUT="/tmp/grind_bench_kern.tsv"
: > "$KERN_OUT"

echo "=== 3. Running compiled native BenchExec (FastInterp + LeanQbeNative JIT + clang -O3) ==="
"${PIN[@]}" ./.lake/build/bin/bench_exec ./lfk_order_ref | tee "$EXEC_OUT"

echo "=== 4. Running pure C++ kernel BenchKernel (grind + addDeclCore denoteK, 45s cap/case) ==="
run_kcase() {
  local denk_expr="$1"
  local grind_expr="$2"
  local label="$3"
  echo "  -> $label"
  timeout 45 lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1 <<EOF
import BenchKernel
#eval $denk_expr
EOF
  timeout 45 lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1 <<EOF || echo -e "GRIND\t${label}\tTIMEOUT\tTIMEOUT" >> "$KERN_OUT"
import BenchKernel
#eval $grind_expr
EOF
}

for n in 6 12 20 30 35 50; do
  run_kcase "runLfkCycleDenk $n" "runLfkCycleGrind $n" "lin_cycle_${n}"
done
for k in 10 40 85; do
  run_kcase "runLfkChainDenk $k" "runLfkChainGrind $k" "lin_bigchain3_${k}"
done
for n in 20 50 100; do
  run_kcase "runOrdCycleDenk $n" "runOrdCycleGrind $n" "ord_cycle_${n}"
done

echo ""
echo "=== 5. Combined 4-Way Empirical Benchmark Table (best-of-5, pinned CPU 0) ==="
python3 - "$EXEC_OUT" "$KERN_OUT" <<'PY'
import sys

exec_rows = {}
order = []
setup_line = ""
for line in open(sys.argv[1]):
    parts = line.strip().split("\t")
    if parts[0] == "SETUP":
        setup_line = "  ".join(parts[1:])
    elif parts[0] == "ROW":
        _, lbl, enc, fi, jit, c_ms = parts
        exec_rows[lbl] = (float(enc), float(fi), float(jit), float(c_ms))
        order.append(lbl)

den_rows = {}
grind_rows = {}
for line in open(sys.argv[2]):
    parts = line.strip().split("\t")
    if not parts:
        continue
    if parts[0] == "DENK" and len(parts) >= 3:
        den_rows[parts[1]] = float(parts[2])
    elif parts[0] == "GRIND" and len(parts) >= 4:
        lbl, gt, gk = parts[1], parts[2], parts[3]
        if lbl not in grind_rows:
            grind_rows[lbl] = (gt, gk)

def parse_opt(s):
    if s in ("FAIL", "TIMEOUT", None):
        return s
    return float(s)

def fmt_ms(x):
    if isinstance(x, str):
        return x
    if x is None:
        return "FAIL"
    if x < 0.01:
        return f"{x*1000:.2f}µs"
    return f"{x:.2f}"

def fmt_sp(a, b):
    if isinstance(a, str) or a is None:
        return f"∞ ({a})"
    return f"{a/b:.1f}×"

print(f"One-time setup: {setup_line}\n")
hdr = "| Benchmark | grind tac (ms) | grind kern (ms) | grind tot (ms) | encode (ms) | FI run (ms) | JIT run (ms) | clang -O3 | kern denoteK (ms) | FI tot (ms) | JIT tot (ms) | FI vs gKern | JIT vs gKern | FI vs gTot | JIT vs gTot |"
sep = "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
print(hdr)
print(sep)
for lbl in order:
    enc, fi, jit, c_ms = exec_rows[lbl]
    den = den_rows.get(lbl, 0.0)
    gt_raw, gk_raw = grind_rows.get(lbl, ("FAIL", "FAIL"))
    gt = parse_opt(gt_raw)
    gk = parse_opt(gk_raw)
    gtot = (gt + gk) if (isinstance(gt, float) and isinstance(gk, float)) else gt_raw
    fitot = enc + fi + den
    jittot = enc + jit + den
    print(f"| {lbl} | {fmt_ms(gt)} | {fmt_ms(gk)} | {fmt_ms(gtot)} | {fmt_ms(enc)} | {fmt_ms(fi)} | {fmt_ms(jit)} | {fmt_ms(c_ms)} | {fmt_ms(den)} | {fmt_ms(fitot)} | {fmt_ms(jittot)} | {fmt_sp(gk, fitot)} | {fmt_sp(gk, jittot)} | {fmt_sp(gtot, fitot)} | {fmt_sp(gtot, jittot)} |")
PY
