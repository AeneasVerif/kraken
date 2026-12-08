#!/usr/bin/env bash
# 4-way pinned empirical benchmark for `GrindCheckers.Field` (`field_rat_eq_bytes`):
#   1. Lean 4 `grind` (`FieldNormNum` / `FieldSolver`) — full tactic ms & pure C++ kernel ms
#   2. Verified pure-Lean `FastInterp` (`Pack64` + `SlotAlloc` + `Fuse`) — exec ms & +kernel ms
#   3. Verified `LeanQbeNative` W^X x86-64 JIT (`Code.load` + `Code.run`) — exec ms & +kernel ms
#   4. Extracted C99 `field_rat_eq_bytes` (`clang -O3`) — native C baseline ms
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG_DIR="$(cd "$BENCH_DIR/.." && pwd)"
ROOT="$(cd "$BENCH_DIR/../../.." && pwd)"
# shellcheck source=../../../scripts/common.sh
source "$ROOT/scripts/common.sh"

REPS="${FIELD_BENCH_REPS:-5}"
CPU_SPEC="${FIELD_BENCH_CPU:-auto}"
CLANG_BIN="${CLANG:-clang}"
if ! command -v "$CLANG_BIN" >/dev/null 2>&1; then
  ELAN_LEAN="$(elan which lean 2>/dev/null || true)"
  if [ -n "$ELAN_LEAN" ] && [ -x "$(dirname "$ELAN_LEAN")/clang" ]; then
    CLANG_BIN="$(dirname "$ELAN_LEAN")/clang"
    export PATH="$(dirname "$CLANG_BIN"):$PATH"
  elif command -v gcc >/dev/null 2>&1; then
    CLANG_BIN="gcc"
  fi
fi

BENCH_TIMEOUT="${BENCH_TIMEOUT:-1200}"

bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true

if [ ! -f "$ROOT/.lake/build/lib/lean/LeanQbe/T/Examples/GrindCheckers/Field/Proc.olean" ]; then
  echo "== Building GrindCheckers.Field.Proc ==" >&2
  bash "$ROOT/scripts/build_bounded.sh" -j 4 -m 10G -t 900 --wfail \
    LeanQbe.T.Examples.GrindCheckers.Field.Proc
fi

if [ ! -f "$ROOT/native/.lake/build/lib/lean/LeanQbeNative.olean" ]; then
  echo "== Building zero-dep native/ (LeanQbeNative) ==" >&2
  (cd "$ROOT/native" && run_bounded --mem 6G --timeout "$BENCH_TIMEOUT" env -u LAKE_CACHE_DIR lake build)
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/grind_field_bench.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT
mkdir -p "$TMP_DIR/payloads"

echo "== 1. Extracting 27-fn C0 solver & compiling clang -O3 driver ==" >&2
python3 -B "$BENCH_DIR/extract_field_c0.py" --root "$ROOT" --out "$TMP_DIR/field_c0.c"
"$CLANG_BIN" -std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
  -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$PKG_DIR" \
  "$TMP_DIR/field_c0.c" "$BENCH_DIR/c_field_bench.c" -o "$TMP_DIR/c_field_bench"

echo "== 2. Building compiled Lean 4 benchmark binary (field_bench + Common) ==" >&2
(cd "$PKG_DIR" && run_bounded --mem 12G --timeout "$BENCH_TIMEOUT" env -u LAKE_CACHE_DIR lake build --wfail Common field_bench)

pick_idle_cpu() {
  python3 -B - <<'PY'
import os, pathlib, time
allowed = sorted(os.sched_getaffinity(0))
def read_stat():
    out = {}
    for ln in pathlib.Path("/proc/stat").read_text().splitlines():
        if ln.startswith("cpu") and ln[3:4].isdigit():
            ps = ln.split()
            cid = int(ps[0][3:])
            vals = [int(x) for x in ps[1:9]]
            idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
            out[cid] = (idle, sum(vals))
    return out
s0 = read_stat()
time.sleep(0.10)
s1 = read_stat()
idle_frac = {
    c: ((s1[c][0] - s0[c][0]) / (s1[c][1] - s0[c][1]) if (s1[c][1] - s0[c][1]) > 0 else 1.0)
    for c in allowed if c in s0 and c in s1
}
print(max(allowed, key=lambda c: idle_frac.get(c, 0.5)))
PY
}

PIN_CMD=()
if command -v taskset >/dev/null 2>&1; then
  CPU_ID=$([ "$CPU_SPEC" = "auto" ] && pick_idle_cpu || echo "$CPU_SPEC")
  PIN_CMD=(taskset -c "$CPU_ID")
  echo "== 3. Running pinned 4-way benchmark on CPU core $CPU_ID (best-of-$REPS) ==" >&2
fi

EXEC_OUT="$TMP_DIR/exec_rows.tsv"
KER_OUT="$TMP_DIR/ker_rows.tsv"
C_OUT="$TMP_DIR/c_rows.tsv"

echo "  -> [3a] FastInterp (Pack64) + LeanQbeNative W^X x86-64 JIT" >&2
run_bounded --mem 12G --timeout "$BENCH_TIMEOUT" env -u LAKE_CACHE_DIR "${PIN_CMD[@]}" "$PKG_DIR/.lake/build/bin/field_bench" \
  "$TMP_DIR/payloads" "$REPS" | tee "$EXEC_OUT" >&2

echo "  -> [3b] Lean 4 grind (FieldNormNum / FieldSolver) + C++ Kernel (addDeclCore)" >&2
(cd "$PKG_DIR" && FIELD_BENCH_REPS="$REPS" \
  run_bounded --mem 12G --timeout "$BENCH_TIMEOUT" env -u LAKE_CACHE_DIR "${PIN_CMD[@]}" lake lean "$BENCH_DIR/GrindKernelBench.lean") \
  | tee "$KER_OUT" >&2

C_SPECS=()
while IFS=$'\t' read -r tag lbl _rest; do
  if [ "$tag" = "EXEC_ROW" ]; then
    C_SPECS+=("${lbl}:$TMP_DIR/payloads/${lbl}.frat")
  fi
done <"$EXEC_OUT"

echo "  -> [3c] Extracted C99 field_rat_eq_bytes (clang -O3)" >&2
run_bounded --mem 4G --timeout "$BENCH_TIMEOUT" env -u LAKE_CACHE_DIR "${PIN_CMD[@]}" "$TMP_DIR/c_field_bench" \
  --reps "$REPS" --iters 500 "${C_SPECS[@]}" | tee "$C_OUT" >&2

python3 -B - "$EXEC_OUT" "$KER_OUT" "$C_OUT" <<'PY'
import math, pathlib, sys

exec_lines = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
ker_lines = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
c_lines = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8").splitlines()

startup, exec_rows = "", []
for ln in exec_lines:
    ps = ln.split("\t")
    if ps[0] == "STARTUP":
        startup = " | ".join(ps[1:])
    elif ps[0] == "EXEC_ROW":
        exec_rows.append(ps[1:])

ker_map = {}
for ln in ker_lines:
    ps = ln.split("\t")
    if ps[0] == "KER_ROW":
        ker_map[ps[1]] = (
            float(ps[4]), float(ps[5]), int(ps[6]), int(ps[7]), int(ps[8]), float(ps[9])
        )

c_map = {}
for ln in c_lines:
    ps = ln.split("\t")
    if ps[0] == "C_ROW":
        lbl, rc, ms = ps[1], int(ps[3]), float(ps[4])
        if rc != 1:
            raise SystemExit(f"ERROR: clang -O3 returned rc={rc} on {lbl}")
        c_map[lbl] = ms

print("\n# 4-Way Empirical Benchmark: GrindCheckers.Field (`field_rat_eq_bytes`, <= std3)")
if startup:
    print(f"One-time setup: {startup}\n")
print(
    "| Case | Mode | Bytes | `grind` tac (ms) | `grind` kernel (ms) | "
    "`FastInterp` exec (ms) | `JIT` exec (ms) | `clang -O3` (ms) | "
    "C0 `denoteK` kernel (ms) | `FastInterp`+ker (ms) | `JIT`+ker (ms) | "
    "`grind`-ker / `FI`+ker | `grind`-ker / `JIT`+ker | "
    "`grind`-ker / `FI`-exec | `grind`-ker / `JIT`-exec |"
)
print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")

tot_gtac = tot_gker = tot_fi = tot_jit = tot_c = tot_c0k = 0.0
ratios_fi_tot, ratios_jit_tot, ratios_fi_exec, ratios_jit_exec = [], [], [], []
for row in exec_rows:
    lbl, mode, nbytes, fi, jit = row[0], row[1], int(row[2]), float(row[3]), float(row[4])
    gtac, gker, aux, dag, eag, c0k = ker_map[lbl]
    co3 = c_map[lbl]
    fi_tot, jit_tot = fi + c0k, jit + c0k
    r_fi_tot, r_jit_tot = gker / max(fi_tot, 1e-12), gker / max(jit_tot, 1e-12)
    r_fi_ex, r_jit_ex = gker / max(fi, 1e-12), gker / max(jit, 1e-12)
    tot_gtac += gtac; tot_gker += gker; tot_fi += fi; tot_jit += jit; tot_c += co3; tot_c0k += c0k
    ratios_fi_tot.append(r_fi_tot); ratios_jit_tot.append(r_jit_tot)
    ratios_fi_exec.append(r_fi_ex); ratios_jit_exec.append(r_jit_ex)
    print(
        f"| `{lbl}` | {mode} | {nbytes} | {gtac:.3f} | {gker:.3f} | "
        f"{fi:.4f} | {jit:.4f} | {co3:.5f} | {c0k:.3f} | "
        f"{fi_tot:.3f} | {jit_tot:.3f} | "
        f"**{r_fi_tot:.2f}x** | **{r_jit_tot:.2f}x** | {r_fi_ex:.1f}x | {r_jit_ex:.1f}x |"
    )

def geomean(xs):
    return math.exp(sum(math.log(max(x, 1e-12)) for x in xs) / len(xs))

tot_fi_tot, tot_jit_tot = tot_fi + tot_c0k, tot_jit + tot_c0k
print(
    f"| **TOTAL (16 cases)** | — | — | **{tot_gtac:.2f}** | **{tot_gker:.2f}** | "
    f"**{tot_fi:.3f}** | **{tot_jit:.3f}** | **{tot_c:.4f}** | **{tot_c0k:.2f}** | "
    f"**{tot_fi_tot:.2f}** | **{tot_jit_tot:.2f}** | "
    f"**{tot_gker / tot_fi_tot:.2f}x** | **{tot_gker / tot_jit_tot:.2f}x** | "
    f"**{tot_gker / tot_fi:.1f}x** | **{tot_gker / tot_jit:.1f}x** |"
)
print(
    f"| **GEOMEAN speedup** | — | — | — | — | — | — | — | — | — | — | "
    f"**{geomean(ratios_fi_tot):.2f}x** | **{geomean(ratios_jit_tot):.2f}x** | "
    f"**{geomean(ratios_fi_exec):.1f}x** | **{geomean(ratios_jit_exec):.1f}x** |"
)
PY
