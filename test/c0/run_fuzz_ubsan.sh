#!/usr/bin/env bash
# C0 <-> C99 Strict-UBSan, libFuzzer / trace-pc Differential Fuzzing, llvm-cov / gcov
# Coverage Gate, and Kissat V2 (454-fn) + Intel XED v2026.08.23 Verification Suite.
#
# Environment knobs:
#   C0_FUZZ_RUNS=4000       Differential fuzz runs on fuzz_c0_diff (default: 4000)
#   KISSAT_FUZZ_RUNS=600    Strict-UBSan fuzz runs on 454-fn Kissat V2 (default: 600)
#   C0_COV_MIN_PCT=80       Minimum line coverage % across C0 reference units (default: 80)
#   SKIP_BUILD=1            Skip lake build when targets are already built
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0-fuzz.XXXXXX")}"
cleanup() {
  if [ -z "$OUT_USER" ]; then
    rm -rf "$OUT"
  fi
}
trap cleanup EXIT
mkdir -p "$OUT/corpus_c0" "$OUT/corpus_kissat" "$OUT/cov" "$OUT/bin"
echo "outputs in $OUT"

C0_FUZZ_RUNS="${C0_FUZZ_RUNS:-4000}"
KISSAT_FUZZ_RUNS="${KISSAT_FUZZ_RUNS:-600}"
C0_COV_MIN_PCT="${C0_COV_MIN_PCT:-80}"

# Toolchain capability discovery: prefer native Clang libFuzzer + llvm-cov when present;
# seamlessly fall back to GCC -fsanitize-coverage=trace-pc + standalone driver + gcov.
RAW_CLANG="$(command -v clang || true)"
if [ -z "$RAW_CLANG" ]; then
  TOOLCHAIN_CLANG="$HOME/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-11-08/bin/clang"
  if [ -x "$TOOLCHAIN_CLANG" ]; then
    RAW_CLANG="$TOOLCHAIN_CLANG"
  fi
fi
GCC_INC_DIR="$(gcc -print-file-name=include 2>/dev/null || true)"
if [ -n "$RAW_CLANG" ]; then
  if ! echo '#include <stddef.h>' | "$RAW_CLANG" -x c - -fsyntax-only >/dev/null 2>&1 \
      && [ -n "$GCC_INC_DIR" ] && [ -d "$GCC_INC_DIR" ]; then
    cat > "$OUT/bin/clang" <<EOF
#!/usr/bin/env bash
exec "$RAW_CLANG" -isystem "$GCC_INC_DIR" "\$@"
EOF
    chmod +x "$OUT/bin/clang"
    export PATH="$OUT/bin:$PATH"
  fi
fi

HAS_LIBFUZZER=0
if command -v clang >/dev/null 2>&1; then
  if printf '#include <stddef.h>\n#include <stdint.h>\nint LLVMFuzzerTestOneInput(const uint8_t *d,size_t n){(void)d;(void)n;return 0;}\n' \
      | clang -x c - -fsanitize=fuzzer,undefined,address,signed-integer-overflow,shift \
        -fno-sanitize-recover=all -o "$OUT/probe_libfuzzer" >/dev/null 2>&1; then
    HAS_LIBFUZZER=1
    rm -f "$OUT/probe_libfuzzer"
  fi
fi

HAS_LLVM_COV=0
if command -v clang >/dev/null 2>&1 && command -v llvm-profdata >/dev/null 2>&1 \
    && command -v llvm-cov >/dev/null 2>&1; then
  if echo 'int main(void){return 0;}' | clang -x c - -fprofile-instr-generate -fcoverage-mapping \
      -o "$OUT/probe_llvm_cov" >/dev/null 2>&1; then
    HAS_LLVM_COV=1
    rm -f "$OUT/probe_llvm_cov"
  fi
fi

STRICT_SAN="-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all"

echo "== 1. Build Lean targets & emit PrintC C99 + Kissat corpus artifacts =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 lake build --wfail LeanQbe.T.PrintC LeanQbe.T.Frontend.C0 \
    LeanQbeTest.T.C0Test LeanQbeTest.T.PrintCTest LeanQbeTest.T.KissatC0Test \
    LeanQbeTest.T.XedSpecD0Test LeanQbeTest.T.XedDbD1Test
fi
timeout 120 lake env lean --run LeanQbeTest/T/C0Test.lean "$OUT"
timeout 120 lake env lean --run LeanQbeTest/T/PrintCTest.lean "$OUT"
timeout 120 lake env lean --run LeanQbeTest/T/KissatC0Test.lean "$OUT"

# Emit PrintC C99 + .h for Kissat (25-fn verified solver) as well
cat > "$OUT/emit_kissat_printc.lean" <<'EOF'
import LeanQbe.T.Examples.Kissat.Solver
import LeanQbe.T.PrintC
open LeanQbe.T LeanQbe.T.Examples.Kissat
def main (args : List String) : IO UInt32 := do
  let out := args.headD "/tmp"
  match PrintC.ppTModule kissatModule, PrintC.ppTHeader kissatModule with
  | .ok csrc, .ok hsrc =>
    IO.FS.writeFile s!"{out}/kissat_printc.c" csrc
    IO.FS.writeFile s!"{out}/kissat_printc.h" hsrc
    pure 0
  | .error e, _ => throw (IO.userError e)
  | _, .error e => throw (IO.userError e)
EOF
timeout 120 lake env lean --run "$OUT/emit_kissat_printc.lean" "$OUT"

# Populate deterministic seed corpora (XED 16 instruction vectors + C0/LRAT + Kissat CNFs)
python3 -B - "$OUT" <<'PY'
import pathlib, re, sys
out = pathlib.Path(sys.argv[1])
c0_dir = out / "corpus_c0"
ks_dir = out / "corpus_kissat"

xed_seeds = [
    bytes([0x90]),
    bytes([0xC3]),
    bytes([0x48, 0x89, 0xD8]),
    bytes([0x48, 0x01, 0xF8]),
    bytes([0x48, 0x83, 0xC0, 0x01]),
    bytes([0x48, 0xB8, 1, 2, 3, 4, 5, 6, 7, 8]),
    bytes([0x48, 0x0F, 0xAF, 0xC3]),
    bytes([0x0F, 0xB6, 0xC1]),
    bytes([0x48, 0x8D, 0x44, 0x8C, 0x10]),
    bytes([0x48, 0x8B, 0x05, 0x78, 0x56, 0x34, 0x12]),
    bytes([0xEB, 0x04]),
    bytes([0xE8, 0x10, 0x00, 0x00, 0x00]),
    bytes([0x0F, 0x84, 0x20, 0x00, 0x00, 0x00]),
    bytes([0xC4, 0xE2, 0xE9, 0xF7, 0xC3]),
    bytes([0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x07]),
    bytes([0xC5, 0xF8, 0x77]),
    b"\x14p cnf 1 2\n1 0\n-1 0\n" + bytes([ord('a'), 6, 2, 0, 2, 0, ord('d'), 2, 0, ord('a'), 8, 0, 6, 4, 0]),
    bytes(range(48)),
]
for idx, b in enumerate(xed_seeds):
    (c0_dir / f"seed_{idx:02d}.bin").write_bytes(b)

hdr = (out / "kissat_cases.h").read_text()
pat = r'\{"([^"]+)",\s*"((?:[^"\\]|\\.)*)",\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL\}'
for idx, m in enumerate(re.finditer(pat, hdr)):
    nm, cnf_esc = m.group(1), m.group(2)
    cnf = bytes(cnf_esc, "utf-8").decode("unicode_escape").encode("latin1")
    if idx < 24:
        (ks_dir / f"seed_{idx:02d}_{nm}.cnf").write_bytes(cnf)
PY

echo "== 2. Differential Fuzzing: C0 PrintC vs Strict Native C99 (runs=$C0_FUZZ_RUNS, libFuzzer=$HAS_LIBFUZZER) =="
C0_NAT_SRCS=(
  "$ROOT/test/c0/test_layout.c"
  "$ROOT/test/c0/lean_rc.c"
  "$ROOT/test/c0/v4_sum_pos64.c"
  "$ROOT/test/c0/extra_cf.c"
  "$ROOT/test/c0/xed_ild_probe.c"
)
C0_PC_SRCS=(
  "$OUT/c0_layout_printc.c"
  "$OUT/c0_leanrc_printc.c"
  "$OUT/c0_v4_printc.c"
  "$OUT/c0_extra_printc.c"
  "$OUT/c0_xedild_printc.c"
  "$OUT/gen_lrat.c"
)
COMMON_INC=(-I"$ROOT/LeanQbe/T/Runtime" -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$OUT")

if [ "$HAS_LIBFUZZER" -eq 1 ]; then
  timeout 120 clang -std=c99 -O1 -g -Wall -Wextra -Werror \
    -fsanitize=fuzzer,undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all \
    "${COMMON_INC[@]}" "$ROOT/test/c0/fuzz/fuzz_c0_diff.c" \
    "${C0_NAT_SRCS[@]}" "${C0_PC_SRCS[@]}" -lm -o "$OUT/fuzz_c0_diff"
else
  timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic $STRICT_SAN \
    -c "$ROOT/test/c0/fuzz/tqbe_fuzz_driver.c" -o "$OUT/tqbe_fuzz_driver.o"
  FZ_OBJS=()
  for src in "$ROOT/test/c0/fuzz/fuzz_c0_diff.c" "${C0_NAT_SRCS[@]}" "${C0_PC_SRCS[@]}"; do
    bn="$(basename "$src")"
    timeout 60 gcc -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize-coverage=trace-pc $STRICT_SAN \
      "${COMMON_INC[@]}" -c "$src" -o "$OUT/fz_${bn}.o"
    FZ_OBJS+=("$OUT/fz_${bn}.o")
  done
  timeout 60 gcc $STRICT_SAN "$OUT/tqbe_fuzz_driver.o" "${FZ_OBJS[@]}" -lm -o "$OUT/fuzz_c0_diff"
fi
ASAN_OPTIONS="detect_leaks=0" timeout 120 "$OUT/fuzz_c0_diff" \
  "-runs=$C0_FUZZ_RUNS" -max_len=128 -seed=20261206 "$OUT/corpus_c0"

echo "== 3. Coverage Gate (min=${C0_COV_MIN_PCT}%, llvm-cov=$HAS_LLVM_COV) =="
if [ "$HAS_LLVM_COV" -eq 1 ]; then
  timeout 120 clang -std=c99 -O1 -g -fprofile-instr-generate -fcoverage-mapping \
    "${COMMON_INC[@]}" "$ROOT/test/c0/fuzz/tqbe_fuzz_driver.c" "$ROOT/test/c0/fuzz/fuzz_c0_diff.c" \
    "${C0_NAT_SRCS[@]}" "${C0_PC_SRCS[@]}" -lm -o "$OUT/cov/cov_c0_diff"
  LLVM_PROFILE_FILE="$OUT/cov/c0.profraw" timeout 60 "$OUT/cov/cov_c0_diff" \
    -runs=500 -max_len=128 -seed=42 "$OUT/corpus_c0" >/dev/null
  llvm-profdata merge -sparse "$OUT/cov/c0.profraw" -o "$OUT/cov/c0.profdata"
  llvm-cov report "$OUT/cov/cov_c0_diff" -instr-profile="$OUT/cov/c0.profdata" \
    "${C0_NAT_SRCS[@]}" | tee "$OUT/cov/report.txt"
  python3 -B - "$OUT/cov/report.txt" "$C0_COV_MIN_PCT" <<'PY'
import sys
lines = [l for l in open(sys.argv[1]).read().splitlines() if l.startswith("TOTAL")]
assert lines, "missing TOTAL line in llvm-cov report"
# TOTAL Regions Missed Cover Functions Missed Exec Lines Missed Cover
parts = lines[-1].split()
pcts = [float(p[:-1]) for p in parts if p.endswith("%")]
line_pct = pcts[-1]
min_pct = float(sys.argv[2])
print(f"llvm-cov C0 reference line coverage: {line_pct:.1f}% (gate >= {min_pct:.1f}%)")
if line_pct < min_pct:
    raise SystemExit(f"FAIL: coverage {line_pct:.1f}% < {min_pct:.1f}%")
PY
else
  COV_OBJS=()
  timeout 60 gcc -std=c99 -O1 -g "${COMMON_INC[@]}" \
    -c "$ROOT/test/c0/fuzz/tqbe_fuzz_driver.c" -o "$OUT/cov/drv.o"
  timeout 60 gcc -std=c99 -O1 -g "${COMMON_INC[@]}" \
    -c "$ROOT/test/c0/fuzz/fuzz_c0_diff.c" -o "$OUT/cov/fuzz_c0_diff.o"
  for src in "${C0_PC_SRCS[@]}"; do
    bn="$(basename "$src")"
    timeout 60 gcc -std=c99 -O1 -g "${COMMON_INC[@]}" -c "$src" -o "$OUT/cov/${bn}.o"
    COV_OBJS+=("$OUT/cov/${bn}.o")
  done
  NAT_COV_OBJS=()
  for src in "${C0_NAT_SRCS[@]}"; do
    bn="$(basename "$src")"
    timeout 60 gcc -std=c99 -O0 -g --coverage "${COMMON_INC[@]}" -c "$src" -o "$OUT/cov/${bn}.o"
    NAT_COV_OBJS+=("$OUT/cov/${bn}.o")
  done
  timeout 60 gcc --coverage "$OUT/cov/drv.o" "$OUT/cov/fuzz_c0_diff.o" \
    "${COV_OBJS[@]}" "${NAT_COV_OBJS[@]}" -lm -o "$OUT/cov/cov_c0_diff"
  timeout 60 "$OUT/cov/cov_c0_diff" -runs=500 -max_len=128 -seed=42 "$OUT/corpus_c0" >/dev/null
  (
    cd "$OUT/cov"
    gcov -b *.gcno > "$OUT/cov/gcov_summary.txt"
  )
  python3 -B - "$OUT/cov" "$C0_COV_MIN_PCT" <<'PY'
import pathlib, re, sys
cov_dir = pathlib.Path(sys.argv[1])
min_pct = float(sys.argv[2])
targets = {"test_layout.c", "lean_rc.c", "v4_sum_pos64.c", "extra_cf.c", "xed_ild_probe.c"}
tot_exec, tot_lines = 0, 0
for gfile in sorted(cov_dir.glob("*.c.gcov")):
    src_m = None
    exec_l, all_l = 0, 0
    for ln in gfile.read_text(errors="replace").splitlines():
        if ":Source:" in ln:
            src_m = pathlib.Path(ln.split(":Source:", 1)[1].strip()).name
        parts = ln.split(":", 2)
        if len(parts) < 2:
            continue
        cnt = parts[0].strip()
        if cnt == "-":
            continue
        all_l += 1
        if not cnt.startswith("#") and not cnt.startswith("="):
            exec_l += 1
    if src_m in targets and all_l > 0:
        pct = 100.0 * exec_l / all_l
        print(f"  [gcov] {src_m:20s}: {exec_l:3d}/{all_l:3d} lines ({pct:5.1f}%)")
        tot_exec += exec_l
        tot_lines += all_l
assert tot_lines > 0, "no gcov target files recorded"
overall = 100.0 * tot_exec / tot_lines
print(f"gcov C0 reference total line coverage: {tot_exec}/{tot_lines} ({overall:.1f}%, gate >= {min_pct:.1f}%)")
if overall < min_pct:
    raise SystemExit(f"FAIL: C0 line coverage {overall:.1f}% < {min_pct:.1f}%")
PY
fi

echo "== 4. Kissat V2 (454-fn) Strict-UBSan Corpus + Fuzz + PrintC C99 Check =="
# 4a. Build 454-fn Kissat V2 WITHOUT -fwrapv/-fno-strict-aliasing via build_c0_direct.sh --strict-ub
bash "$ROOT/bench/kissat/build_c0_direct.sh" --strict-ub --out-dir "$OUT/kissat_direct" \
  -o "$OUT/kissat_v2_strict"

# Replay all 51 KissatC0Test cases through 454-fn Kissat V2 under strict UBSan/ASan
python3 -B - "$OUT/kissat_v2_strict" "$OUT/kissat_cases.h" "$OUT" <<'PY'
import pathlib, re, subprocess, sys
kbin, hdr_path, out = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
src = open(hdr_path).read()
pat = r'\{"([^"]+)",\s*"((?:[^"\\]|\\.)*)",\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL\}'
env = {"ASAN_OPTIONS": "detect_leaks=0", "UBSAN_OPTIONS": "print_stacktrace=1"}
cnt = 0
for m in re.finditer(pat, src):
    nm, cnf_esc, work_b, fuel, exp_v2 = (
        m.group(1), m.group(2), int(m.group(3)), int(m.group(4)), int(m.group(5))
    )
    cnf = bytes(cnf_esc, "utf-8").decode("unicode_escape").encode("latin1")
    p = out / f"case_{nm}.cnf"
    p.write_bytes(cnf)
    # Give Kissat V2 sufficient workspace on positive SAT/UNSAT cases (FullHdr = 1152B + M6)
    wb = max(work_b, 262144) if exp_v2 in (10, 20) else work_b
    fl = max(fuel, 50000) if exp_v2 in (10, 20) else fuel
    r = subprocess.run(
        ["timeout", "30", kbin, "--poison-work", str(wb), str(fl), str(p)],
        capture_output=True, text=True, env=env,
    )
    if r.returncode != 0:
        raise SystemExit(f"FAIL Kissat V2 strict-UBSan on {nm} (rc={r.returncode}): {r.stderr[:400]}")
    got = int(r.stdout.strip().split("\t")[1])
    if exp_v2 in (10, 20) and got != exp_v2:
        raise SystemExit(f"FAIL Kissat V2 verdict on {nm}: got {got}, exp {exp_v2}")
    cnt += 1
assert cnt == 51, f"expected 51 cases, ran {cnt}"
print(f"Kissat V2 (454-fn) strict-UBSan passed all {cnt}/51 corpus cases (0 sanitizer hits).")
PY

# 4b. Coverage-guided fuzzing on 454-fn Kissat V2 under strict UBSan/ASan
python3 -B "$ROOT/bench/kissat/extract_c0_direct.py" --target fidelity --out "$OUT/kissat_fid.c"
if [ "$HAS_LIBFUZZER" -eq 1 ]; then
  timeout 180 clang -std=c99 -O1 -g -Wall -Wextra -Werror -Wno-unused-variable \
    -fsanitize=fuzzer,undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all \
    -I"$ROOT/LeanQbe/T/Frontend/C0" -I"$ROOT/test/kissat" \
    "$ROOT/test/c0/fuzz/fuzz_kissat_v2.c" "$OUT/kissat_fid.c" -o "$OUT/fuzz_kissat_v2"
else
  timeout 120 gcc -std=c99 -O1 -g -Wall -Wextra -Werror -Wno-unused-variable \
    -fsanitize-coverage=trace-pc $STRICT_SAN \
    -I"$ROOT/LeanQbe/T/Frontend/C0" "$OUT/kissat_fid.c" -c -o "$OUT/fz_kissat_fid.o"
  timeout 60 gcc -std=c99 -O1 -g -Wall -Wextra -Werror \
    -fsanitize-coverage=trace-pc $STRICT_SAN \
    -I"$ROOT/test/kissat" "$ROOT/test/c0/fuzz/fuzz_kissat_v2.c" -c -o "$OUT/fz_kissat_drv.o"
  timeout 60 gcc $STRICT_SAN "$OUT/tqbe_fuzz_driver.o" \
    "$OUT/fz_kissat_drv.o" "$OUT/fz_kissat_fid.o" -o "$OUT/fuzz_kissat_v2"
fi
ASAN_OPTIONS="detect_leaks=0" timeout 180 "$OUT/fuzz_kissat_v2" \
  "-runs=$KISSAT_FUZZ_RUNS" -max_len=192 -seed=20261206 "$OUT/corpus_kissat"

# 4c. Compile & verify PrintC-emitted Kissat C99 + .h under strict UBSan/ASan (-Wpedantic)
cat > "$OUT/test_kissat_printc.c" <<'EOF'
#include "kissat_printc.h"
#include "kissat_verify.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  static const char sat_cnf[] = "p cnf 3 3\n1 2 0\n-1 3 0\n2 -3 0\n";
  static const char unsat_cnf[] = "p cnf 1 2\n1 0\n-1 0\n";
  uint64_t *work = (uint64_t *)calloc(2048U, sizeof(uint64_t));
  if (!work) abort();
  uint64_t r_sat = kissat_solve_bytes(
      (uint64_t)(uintptr_t)sat_cnf, sizeof(sat_cnf) - 1U,
      (uint64_t)(uintptr_t)work, 16384ULL, 1000ULL);
  if (r_sat != 10ULL) return 1;
  if (!kissat_verify_dimacs_model(sat_cnf, sizeof(sat_cnf) - 1U,
                                  (const int8_t *)(uintptr_t)work[8], work[0])) {
    return 2;
  }
  memset(work, 0, 2048U * sizeof(uint64_t));
  uint64_t r_unsat = kissat_solve_bytes(
      (uint64_t)(uintptr_t)unsat_cnf, sizeof(unsat_cnf) - 1U,
      (uint64_t)(uintptr_t)work, 16384ULL, 1000ULL);
  free(work);
  if (r_unsat != 20ULL) return 3;
  printf("PrintC Kissat C99 strict-UBSan SAT+UNSAT check passed.\n");
  return 0;
}
EOF
timeout 60 gcc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic $STRICT_SAN \
  -I"$ROOT/LeanQbe/T/Runtime" -I"$ROOT/test/kissat" -I"$OUT" \
  "$OUT/test_kissat_printc.c" "$OUT/kissat_printc.c" -lm -o "$OUT/test_kissat_printc"
ASAN_OPTIONS="detect_leaks=0" timeout 60 "$OUT/test_kissat_printc"

echo "== 5. Intel XED v2026.08.23 D0/D1 Verification Suite =="
timeout 120 lake env lean --run LeanQbeTest/T/XedSpecD0Test.lean
timeout 180 lake env lean --run LeanQbeTest/T/XedDbD1Test.lean

echo "== test/c0/run_fuzz_ubsan.sh: ALL PASSED =="
