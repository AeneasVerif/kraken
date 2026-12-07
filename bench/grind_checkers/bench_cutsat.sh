#!/usr/bin/env bash
set -euo pipefail
BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
OUT="${1:-/tmp/cutsat_bench}"
mkdir -p "$OUT"
PIN=()
if command -v taskset >/dev/null 2>&1; then
  PIN=(taskset -c 0)
fi

echo "== 1. Building ProofsModule, LeanQbeNative, Common, fi_bench & run_native_jit =="
(cd "$ROOT" && ./scripts/build_bounded.sh -j 4 -m 12G -t 300 --wfail \
  LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule \
  LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen)
(cd "$ROOT/native" && lake build LeanQbeNative)
(cd "$BENCH_DIR" && lake build --wfail Common fi_bench run_native_jit)

echo "== 2. Running grind + kernel denoteK + x64 codegen (pinned) =="
printf 'import BenchCutsat\n#run_cutsat_bench "%s"\n' "$OUT" > "$OUT/RunBench.lean"
(cd "$BENCH_DIR" && \
  lake env lean -o "$OUT/BenchCutsat.olean" "$BENCH_DIR/BenchCutsat.lean" && \
  LEAN_PATH="$(lake env printenv LEAN_PATH):$OUT" \
  "${PIN[@]}" lake env lean "$OUT/RunBench.lean")

echo "== 3. Running compiled FastInterp binary fi_bench --suite cutsat (pinned) =="
"${PIN[@]}" "$BENCH_DIR/.lake/build/bin/fi_bench" --suite cutsat "$OUT" > "$OUT/fi_native.tsv"

echo "== 4. Running compiled LeanQbeNative x86-64 JIT run_native_jit (pinned) =="
"${PIN[@]}" "$BENCH_DIR/.lake/build/bin/run_native_jit" "$OUT" > "$OUT/jit.tsv"

echo "== 5. Extracting C0 & running clang -O3 baseline (pinned) =="
python3 -B "$BENCH_DIR/extract_cutsat_c0.py" --suite cutsat --root "$ROOT" --out "$OUT/cutsat_c0.c"
clang -O3 -std=c99 -Wall -Wextra -Werror \
  -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$BENCH_DIR" \
  "$OUT/cutsat_c0.c" "$BENCH_DIR/cutsat_clang_driver.c" -o "$OUT/cutsat_clang"
"${PIN[@]}" "$OUT/cutsat_clang" "$OUT" > "$OUT/clang.tsv"

echo "== 6. Unified 4-Way Pinned Benchmark Table =="
python3 - "$OUT/lean_fi.tsv" "$OUT/fi_native.tsv" "$OUT/jit.tsv" "$OUT/clang.tsv" <<'PY'
import sys
def read_tsv(p):
    rows = {}
    with open(p) as f:
        hdr = f.readline().strip().split("\t")
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) == len(hdr):
                rows[parts[0]] = dict(zip(hdr, parts))
    return rows

lean, fi_nat, jit, clang = map(read_tsv, sys.argv[1:5])
print(f"{'CASE':<16} {'M':>1} {'PROB':>5} {'CERT':>5} | {'GRIND_ELAB':>10} {'GRIND_KERN':>10} {'NODES':>6} | {'FI_RUN':>8} {'DEN_K':>7} {'FI_TOT':>8} | {'JIT_RUN':>8} {'JIT_TOT':>8} | {'CLANG':>8} | {'FI_SPD':>7} {'JIT_SPD':>7}")
print("-" * 147)
for name, r in lean.items():
    j, c, fi, dk = float(jit[name]["JIT_MS"]), float(clang[name]["CLANG_MS"]), float(fi_nat[name]["FI_MS"]), float(r["DENOTE_K_MS"])
    ft, jt = fi + dk, j + dk
    if r["GRIND_KERN_MS"] != "NA":
        ge, gk, gn = float(r["GRIND_ELAB_MS"]), float(r["GRIND_KERN_MS"]), r["GRIND_NODES"]
        fi_spd, jit_spd = f"{gk / ft:.1f}x", f"{gk / jt:.1f}x"
        ge_s, gk_s = f"{ge:.3f}ms", f"{gk:.3f}ms"
    else:
        ge_s = gk_s = gn = fi_spd = jit_spd = "NA"
    print(f"{name:<16} {r['MODE']:>1} {r['PROB_B']:>5} {r['CERT_B']:>5} | {ge_s:>10} {gk_s:>10} {gn:>6} | {fi:>6.3f}ms {dk:>5.3f}ms {ft:>6.3f}ms | {j:>6.3f}ms {jt:>6.3f}ms | {c:>6.3f}ms | {fi_spd:>7} {jit_spd:>7}")
PY
