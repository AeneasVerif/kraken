#!/usr/bin/env bash
# Differential + performance suite for the impure LCNF -> LeanQbe.T pipeline (LeanQbe.T.LeanLCNF).
#
#  1. Builds the LCNF modules and LeanQbeTest.T.LeanLCNFTest (kernel `Func.Wf` theorems, #guards).
#  2. Builds native emitters (`lean -c` + `leanc` against the project's object files) in one
#     union `lake build +M:o` pass for `lcnf_test`, `lcnf_p5_test`, `lcnf_emit_x64`, `lcnf_emit_arm64`.
#  3. Writes the PrintCpp translation unit, x86-64 / Arm64 assembly, and stage-by-stage traces
#     (.mono / .impure / LeanQbe.T / x86-64 / Arm64) into $OUT/trace in parallel.
#  4. Runs the demo & P5 coverage programs on four backends + lcnf_int_op fuzz in parallel and
#     compares their output bit for bit:
#       a. native Lean 4 (`lean -c` + `leanc -O2`) on the *same* source (extracted from Demo.lean),
#       b. PrintCpp + clang++ -std=c++20 -O2 -fsanitize=address,undefined (reduced sizes),
#       c. native x86-64 (LeanQbe.T.compile x64Target + gcc -O2),
#       d. native Arm64 (LeanQbe.T.compile armTarget + aarch64-linux-gnu-gcc -O2 + qemu-aarch64),
#     with the runtime's `live == persistent` zero-leak check after every call and the FBIP
#     in-place reuse assertion.
#  5. Benchmarks LeanQbe.T x86-64 against `leanc -O2` standalone (uncontended wall clock + telemetry).
#  6. Runs the compiled-C0-runtime (`rtC0CoreMod`) differential lane (`test/lcnf/run_c0rt.sh`,
#     enabled by default via `WITH_C0RT=1`; set `WITH_C0RT=0` to skip).
# Every command runs under `timeout`.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=test/common/clang_probe.sh
source "$ROOT/test/common/clang_probe.sh"
T="$ROOT/test/lcnf"
KIR="${KRAKEN_IR:-$ROOT/.lake/build/ir}"
export ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-$(tr -d ' \t\r\n' < "$ROOT/lean-toolchain")}"

OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-lcnf.XXXXXX")}"
cleanup() { if [ -z "${KEEP_OUT:-}" ]; then rm -rf "$OUT"; fi; }
trap cleanup EXIT
mkdir -p "$OUT/bin" "$OUT/obj" "$OUT/trace" "$OUT/logs"
echo "outputs in $OUT"

leanqbe_probe_clang "$OUT"
leanqbe_probe_arm64

echo "== 1. build LeanLCNF + tests (Func.Wf theorems, #guards) =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  EXTRA_C0RT_MODS=()
  if [ "${WITH_C0RT:-1}" = "1" ]; then
    EXTRA_C0RT_MODS=(LeanQbe.T.LeanLCNF.LcnfC0Full LeanQbe.T.LeanLCNF.LcnfC0Demo)
  fi
  timeout 600 lake build --wfail LeanQbe.T.LeanLCNF.Demo LeanQbe.T.LeanLCNF.Coverage \
    LeanQbeTest.T.LeanLCNFTest LeanQbeTest.T.LcnfP5Test LeanQbeTest.T.LcnfAudit \
    LeanQbe.T.Driver LeanQbe.T.Amd64.Isa LeanQbe.T.Amd64.PrintATTAlign \
    LeanQbe.T.Arm64.Isa LeanQbe.T.Arm64.PrintAlign "${EXTRA_C0RT_MODS[@]}" 2>&1 | tail -n 3
else
  echo "SKIP_BUILD=1: skipping lake build LeanLCNF + tests"
fi

echo "== 2. native emitters (.setup.json closure link + native x64/Arm64 codegen) =="
python3 -B "$ROOT/test/common/emit.py" --both-arches --suite lcnf \
  --write-x64 "$OUT/emit_lcnf_x64.lean" --write-arm64 "$OUT/emit_lcnf_arm64.lean"
LINK_SKIP_FLAG=()
[ "${SKIP_BUILD:-0}" = "1" ] && LINK_SKIP_FLAG=(--skip-build)
timeout 900 python3 -B "$ROOT/test/common/link_native.py" \
  --root "$ROOT" --bin-dir "$OUT/bin" --obj-dir "$OUT/obj" --kir "$KIR" -j 4 \
  "${LINK_SKIP_FLAG[@]}" \
  lcnf_test=LeanQbeTest.T.LeanLCNFTest \
  lcnf_p5_test=LeanQbeTest.T.LcnfP5Test \
  "lcnf_emit_x64=$OUT/emit_lcnf_x64.lean" \
  "lcnf_emit_arm64=$OUT/emit_lcnf_arm64.lean"

echo "== 3. PrintCpp TU, native x86-64 / Arm64 assembly, stage-by-stage traces (parallel) =="
timeout 120 "$OUT/bin/lcnf_test" "$OUT" &
pid_e1=$!
timeout 120 "$OUT/bin/lcnf_p5_test" "$OUT" &
pid_e2=$!
timeout 120 "$OUT/bin/lcnf_emit_x64" "$OUT/lcnf_x64.s" "$OUT/lcnf_p5_x64.s" &
pid_e3=$!
timeout 120 "$OUT/bin/lcnf_emit_arm64" "$OUT/lcnf_arm64.s" "$OUT/lcnf_p5_arm64.s" &
pid_e4=$!
wait "$pid_e1"; wait "$pid_e2"; wait "$pid_e3"; wait "$pid_e4"

# One function of an assembly file: from its label to the next function label.
asm_fn() {
  awk -v s="$1:" '$0 == s {p = 1} p && /^[A-Za-z_][A-Za-z0-9_]*:$/ && $0 != s {exit} p' "$2"
}
for f in RBNode_ins RBNode_mapValues mmerge dpll run sortBench__lam_5__boxed; do
  asm_fn "l_LeanQbe_T_LeanLCNF_Demo_$f" "$OUT/lcnf_x64.s" > "$OUT/trace/$f.x64.s"
  asm_fn "l_LeanQbe_T_LeanLCNF_Demo_$f" "$OUT/lcnf_arm64.s" > "$OUT/trace/$f.arm64.s"
done
tr="$OUT/trace/RBNode_ins"
echo "trace files: $(ls "$OUT/trace" | wc -l) in $OUT/trace" \
  "(e.g. $tr.{mono,impure,T.ssa,x64.s,arm64.s})"
echo "RBNode.ins: $(wc -l < "$tr.mono") mono -> $(wc -l < "$tr.impure") impure LCNF ->" \
  "$(wc -l < "$tr.T.ssa") LeanQbe.T -> $(wc -l < "$tr.x64.s") x86-64 /" \
  "$(wc -l < "$tr.arm64.s") Arm64 lines"

CFLAGS_RT="-O2 -Wall -Wextra -Werror -I$T"

echo "== 4. parallel differential verification (4a-4f: oracles, x64, Arm64, PrintCpp ASan, P5, int-fuzz) =="
leanqbe_jobs_init

job_ref_lean() {
  leanqbe_build_lcnf_ref "LeanQbe.T.LeanLCNF.Demo" "LCNF DEMO" \
    LeanQbe/T/LeanLCNF/Demo.lean "$T/ref_lean.lean" ref_lean "$OUT"
  timeout 60 "$OUT/ref_lean" > "$OUT/ref.out"
  timeout 60 "$OUT/ref_lean" quick > "$OUT/ref_quick.out"
}

job_x64() {
  timeout 120 gcc $CFLAGS_RT -no-pie "$T/lcnf_main.c" "$T/lcnf_rt.c" "$OUT/lcnf_x64.s" \
    -lm -o "$OUT/lcnf_x64"
  leanqbe_run_err "$OUT/x64.err" timeout 60 "$OUT/lcnf_x64" > "$OUT/x64.out"
}

job_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_RT "$T/lcnf_main.c" "$T/lcnf_rt.c" \
    "$OUT/lcnf_arm64.s" -lm -o "$OUT/lcnf_arm64"
  leanqbe_run_err "$OUT/arm64.err" timeout 120 $QEMU_ARM64 \
    "$OUT/lcnf_arm64" > "$OUT/arm64.out"
}

job_printcpp_asan() {
  timeout 300 "$ASAN_CXX" -std=c++20 $ASAN_FLAGS -Wall -Wextra -Werror \
    -fno-sanitize-recover=all -DLCNF_TQBE -I"$ROOT/LeanQbe/T/Runtime" -I"$OUT" -I"$T" \
    -x c++ "$T/lcnf_main.c" -lm -o "$OUT/lcnf_cpp"
  ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" \
    leanqbe_run_err "$OUT/cpp.err" timeout 120 "$OUT/lcnf_cpp" quick > "$OUT/cpp.out"
}

job_ref_p5() {
  leanqbe_build_lcnf_ref "LeanQbe.T.LeanLCNF.Coverage" "LCNF COVERAGE" \
    LeanQbe/T/LeanLCNF/Coverage.lean "$T/ref_p5.lean" ref_p5 "$OUT"
  timeout 60 "$OUT/ref_p5" > "$OUT/ref_p5.out"
  timeout 60 "$OUT/ref_p5" quick > "$OUT/ref_p5_quick.out"
}

job_p5_x64() {
  timeout 120 gcc $CFLAGS_RT -no-pie "$T/lcnf_p5_main.c" "$T/lcnf_rt.c" "$OUT/lcnf_p5_x64.s" \
    -lm -o "$OUT/lcnf_p5_x64"
  leanqbe_run_err "$OUT/p5_x64.err" timeout 60 "$OUT/lcnf_p5_x64" > "$OUT/p5_x64.out"
}

job_p5_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_RT "$T/lcnf_p5_main.c" "$T/lcnf_rt.c" \
    "$OUT/lcnf_p5_arm64.s" -lm -o "$OUT/lcnf_p5_arm64"
  leanqbe_run_err "$OUT/p5_arm64.err" timeout 120 $QEMU_ARM64 \
    "$OUT/lcnf_p5_arm64" > "$OUT/p5_arm64.out"
}

job_p5_printcpp_asan() {
  timeout 300 "$ASAN_CXX" -std=c++20 $ASAN_FLAGS -Wall -Wextra -Werror \
    -fno-sanitize-recover=all -DLCNF_TQBE -I"$ROOT/LeanQbe/T/Runtime" -I"$OUT" -I"$T" \
    -x c++ "$T/lcnf_p5_main.c" -lm -o "$OUT/lcnf_p5_cpp"
  ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" \
    leanqbe_run_err "$OUT/p5_cpp.err" timeout 120 "$OUT/lcnf_p5_cpp" quick > "$OUT/p5_cpp.out"
}

job_int_x64() {
  timeout 120 gcc -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
    -fno-sanitize-recover=all -I"$T" "$T/lcnf_int_test.c" "$T/lcnf_rt.c" -lm -o "$OUT/int_test_x64"
  ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" \
    leanqbe_run_err "$OUT/int_x64.err" timeout 300 "$OUT/int_test_x64"
}

job_int_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_RT "$T/lcnf_int_test.c" "$T/lcnf_rt.c" -lm \
    -o "$OUT/int_test_arm64"
  leanqbe_run_err "$OUT/int_arm64.err" timeout 300 $QEMU_ARM64 \
    "$OUT/int_test_arm64"
}

leanqbe_launch_job ref_lean job_ref_lean
leanqbe_launch_job x64 job_x64
leanqbe_launch_job ref_p5 job_ref_p5
leanqbe_launch_job p5_x64 job_p5_x64
leanqbe_launch_job int_x64 job_int_x64
if [ -n "$ASAN_CXX" ]; then
  leanqbe_launch_job printcpp_asan job_printcpp_asan
  leanqbe_launch_job p5_printcpp_asan job_p5_printcpp_asan
fi
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  leanqbe_launch_job arm64 job_arm64
  leanqbe_launch_job p5_arm64 job_p5_arm64
  leanqbe_launch_job int_arm64 job_int_arm64
fi
leanqbe_wait_jobs "parallel step4 job"

echo "== 4b-4d. Demo differential checks (x64, Arm64, PrintCpp ASan/UBSan vs Lean 4 oracle) =="
leanqbe_check_lcnf_run x64 "$OUT/x64.out" "$OUT/x64.err" "$OUT/ref.out"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  leanqbe_check_lcnf_run arm64 "$OUT/arm64.out" "$OUT/arm64.err" "$OUT/ref.out"
fi
if [ -n "$ASAN_CXX" ]; then
  leanqbe_check_lcnf_run printcpp-asan "$OUT/cpp.out" "$OUT/cpp.err" "$OUT/ref_quick.out"
  if grep -E 'ERROR: AddressSanitizer|runtime error' "$OUT/cpp.err"; then exit 1; fi
else
  echo "NOTE: neither clang++ nor g++ found; skipped PrintCpp ASan/UBSan demo check."
fi

echo "== 4e. P5 Coverage differential checks across all 4 backends =="
leanqbe_check_lcnf_run p5-x64 "$OUT/p5_x64.out" "$OUT/p5_x64.err" "$OUT/ref_p5.out"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  leanqbe_check_lcnf_run p5-arm64 "$OUT/p5_arm64.out" "$OUT/p5_arm64.err" "$OUT/ref_p5.out"
fi
if [ -n "$ASAN_CXX" ]; then
  leanqbe_check_lcnf_run p5-printcpp-asan "$OUT/p5_cpp.out" "$OUT/p5_cpp.err" "$OUT/ref_p5_quick.out"
  if grep -E 'ERROR: AddressSanitizer|runtime error' "$OUT/p5_cpp.err"; then exit 1; fi
fi

echo "== 4f. lcnf_int_op fuzz vs __int128 (x86-64 ASan+UBSan, Arm64 qemu) =="
grep '^INTFUZZ' "$OUT/int_x64.err"
grep -q '^LEAKCHECK ok' "$OUT/int_x64.err"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  grep -q '^LEAKCHECK ok' "$OUT/int_arm64.err"
  echo "int-fuzz: x64 + arm64 LEAKCHECK ok"
else
  echo "NOTE: aarch64-linux-gnu-gcc / qemu-aarch64 not found; emitted Arm64 asm and skipped Arm64 execution."
  echo "int-fuzz: x64 LEAKCHECK ok"
fi

echo "== 5. benchmark: LeanQbe.T x86-64 vs leanc -O2 (standalone uncontended wall clock ms) =="
timeout 120 "$OUT/ref_lean" bench > "$OUT/bench_ref.out"
leanqbe_run_err "$OUT/bench_x64.err" timeout 120 "$OUT/lcnf_x64" bench > "$OUT/bench_x64.out"
if ! grep -q '^LEAKCHECK ok' "$OUT/bench_x64.err"; then
  tail -n 60 "$OUT/bench_x64.err" >&2 || true
  exit 1
fi
printf '%-12s %12s %14s %8s  %s\n' workload "leanc -O2" "LeanQbe.T x64" ratio \
  "allocs/reused (LeanQbe.T runtime)"
join <(sort "$OUT/bench_ref.out" | awk '{print $2, $3, $4}') \
     <(sort "$OUT/bench_x64.out" | awk '{print $2, $3, $4}') | while read -r n tr rr tx rx; do
  [ "$rr" = "$rx" ] || { echo "FAIL bench result mismatch on $n: $rr vs $rx"; exit 1; }
  st=$(grep "^STAT $n " "$OUT/bench_x64.err" |
    sed 's/.*allocs=\([0-9]*\).*reused=\([0-9]*\).*/\1\/\2/')
  printf '%-12s %12.1f %14.1f %7.2fx  %s\n' "$n" "$tr" "$tx" "$(echo "$tx / $tr" | bc -l)" "$st"
done

if [ "${WITH_C0RT:-1}" = "1" ]; then
  echo "== 6. compiled C0 runtime differential lane (WITH_C0RT=1) =="
  env -u OUT SKIP_BUILD=1 \
    LCNF_C0RT_REF_OUT="$OUT/ref.out" \
    LCNF_C0RT_REF_P5_OUT="$OUT/ref_p5.out" \
    LCNF_C0RT_DEMO_X64_S="$OUT/lcnf_x64.s" \
    LCNF_C0RT_DEMO_ARM64_S="$OUT/lcnf_arm64.s" \
    bash "$T/run_c0rt.sh"
fi

echo "== test/lcnf/run.sh: ALL CHECKS PASSED =="
