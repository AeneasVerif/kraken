#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT="${1:-/tmp/cutsat_bench}"
mkdir -p "$OUT"
PIN=""
if command -v taskset >/dev/null 2>&1; then
  PIN="taskset -c 0"
fi

echo "== 1. Building ProofsModule & LeanQbeNative =="
(cd "$ROOT" && ./scripts/build_bounded.sh -j 6 -m 12G -t 300 --wfail \
  LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule \
  LeanQbe.T.Examples.GrindCheckers.Cutsat.CertGen \
  LeanQbe.T.Amd64.Targ \
  LeanQbe.T.Amd64.AsmV2.CodeImageBridge \
  LeanQbe.T.MainHints)
(cd "$ROOT/native" && lake build LeanQbeNative native_test)

echo "== 2. Running grind + kernel denoteK + x64 codegen (pinned) =="
printf 'import BenchCutsat\n#run_cutsat_bench "%s"\n' "$OUT" > "$OUT/RunBench.lean"
(cd "$ROOT" && \
  LEAN_PATH="$(lake env printenv LEAN_PATH):$OUT" \
  lean --load-dynlib="$ROOT/.lake/build/lib/libLeanQbe_LeanQbeByteArrayLE.so" \
    -o "$OUT/BenchCutsat.olean" bench/grind_checkers/BenchCutsat.lean && \
  $PIN env LEAN_PATH="$(lake env printenv LEAN_PATH):$OUT" \
  lean --load-dynlib="$ROOT/.lake/build/lib/libLeanQbe_LeanQbeByteArrayLE.so" \
    "$OUT/RunBench.lean")

echo "== 3. Building & running compiled FastInterp binary (pinned) =="
FI_PKG="$OUT/fi_pkg"
mkdir -p "$FI_PKG"
cp "$ROOT/lean-toolchain" "$FI_PKG/lean-toolchain"
cp "$ROOT/bench/grind_checkers/RunFastInterp.lean" "$FI_PKG/RunFastInterp.lean"
cat > "$FI_PKG/lakefile.toml" <<EOF
name = "cutsat_fi_bench"
version = "0.1.0"
defaultTargets = ["run_cutsat_fi"]

[[require]]
name = "LeanQbe"
path = "$ROOT"

[[lean_exe]]
name = "run_cutsat_fi"
root = "RunFastInterp"
EOF
(cd "$FI_PKG" && lake build run_cutsat_fi && $PIN ./.lake/build/bin/run_cutsat_fi "$OUT" > "$OUT/fi_native.tsv")

echo "== 4. Running LeanQbeNative x86-64 JIT (pinned) =="
(cd "$ROOT/native" && $PIN lake env lean \
  --load-dynlib="$ROOT/native/.lake/build/lib/libleanqbe__native_LeanQbeNative.so" \
  --run "$ROOT/bench/grind_checkers/RunNativeJit.lean" "$OUT" > "$OUT/jit.tsv")

echo "== 5. Extracting C0 & running clang -O3 baseline (pinned) =="
python3 "$ROOT/bench/grind_checkers/extract_cutsat_c0.py" "$OUT/cutsat_c0.c"
clang -O3 -std=c99 -I"$ROOT/LeanQbe/T/Frontend/C0" \
  -Wno-int-to-pointer-cast -Wno-pointer-to-int-cast \
  "$OUT/cutsat_c0.c" "$ROOT/bench/grind_checkers/cutsat_clang_driver.c" -o "$OUT/cutsat_clang"
$PIN "$OUT/cutsat_clang" "$OUT" > "$OUT/clang.tsv"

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

lean = read_tsv(sys.argv[1])
fi_nat = read_tsv(sys.argv[2])
jit = read_tsv(sys.argv[3])
clang = read_tsv(sys.argv[4])

print(f"{'CASE':<16} {'M':>1} {'PROB':>5} {'CERT':>5} | {'GRIND_ELAB':>10} {'GRIND_KERN':>10} {'NODES':>6} | {'FI_RUN':>8} {'DEN_K':>7} {'FI_TOT':>8} | {'JIT_RUN':>8} {'JIT_TOT':>8} | {'CLANG':>8} | {'FI_SPD':>7} {'JIT_SPD':>7}")
print("-" * 147)
for name, r in lean.items():
    j = float(jit[name]["JIT_MS"])
    c = float(clang[name]["CLANG_MS"])
    fi = float(fi_nat[name]["FI_MS"])
    dk = float(r["DENOTE_K_MS"])
    ft = fi + dk
    jt = j + dk
    if r["GRIND_KERN_MS"] != "NA":
        ge = float(r["GRIND_ELAB_MS"])
        gk = float(r["GRIND_KERN_MS"])
        gn = r["GRIND_NODES"]
        fi_spd = f"{gk / ft:.1f}x"
        jit_spd = f"{gk / jt:.1f}x"
        ge_s, gk_s = f"{ge:.3f}ms", f"{gk:.3f}ms"
    else:
        ge_s, gk_s, gn, fi_spd, jit_spd = "NA", "NA", "NA", "NA", "NA"
    print(f"{name:<16} {r['MODE']:>1} {r['PROB_B']:>5} {r['CERT_B']:>5} | {ge_s:>10} {gk_s:>10} {gn:>6} | {fi:>6.3f}ms {dk:>5.3f}ms {ft:>6.3f}ms | {j:>6.3f}ms {jt:>6.3f}ms | {c:>6.3f}ms | {fi_spd:>7} {jit_spd:>7}")
PY
