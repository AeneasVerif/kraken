#!/usr/bin/env bash
# Compiled-C0-Runtime Differential Lane for LeanQbe.T.LeanLCNF (`rtC0CoreMod`).
#
# Unlike the Tier-0 C runtime lane (`test/lcnf/lcnf_rt.c`), this lane:
#   1. Compiles the verified 80-function pure-C0 runtime (`rtC0CoreMod` from
#      `LeanQbe.T.LeanLCNF.LcnfC0Full`) to native x86-64 and AArch64 `.s` / `.o` via
#      `LeanQbe.T.compile` (zero `lcnf_rt.c` runtime functions in the binary; only the
#      5-function host slab/panic shim `test/lcnf/lcnf_c0rt_shim.c` is linked).
#   2. Compiles float-free LCNF test programs (`Demo.lcnfProgram`, float-free
#      `Coverage`, `LcnfC0Demo.demoNatStrProgMod`) to x86-64 and AArch64 assembly.
#   3. Links all float-free programs + `lcnf_int_test.c` directly against `rt_c0_x64.o`
#      and `rt_c0_arm64.o` and runs them natively on x86-64 and under `qemu-aarch64`.
#   4. Checks bit-for-bit stdout, exit-code (0 and `lcnf_panic` exit 4), FBIP reuse,
#      100,000-iter `__int128` fuzz, and `live == persistent` leak parity against the
#      Lean 4 / `lcnf_rt.c` reference outputs.
# Every command runs under `timeout`.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=test/common/clang_probe.sh
source "$ROOT/test/common/clang_probe.sh"
T="$ROOT/test/lcnf"
KIR="${KRAKEN_IR:-$ROOT/.lake/build/ir}"
export ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-$(tr -d ' \t\r\n' < "$ROOT/lean-toolchain")}"

leanqbe_probe_arm64
if ! command -v "$NM_AARCH64" >/dev/null 2>&1; then
  HAS_ARM64_CC=0
  HAS_ARM64_RUN=0
fi

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-c0rt.XXXXXX")}"
cleanup() { if [ -z "$OUT_USER" ] && [ -z "${KEEP_OUT:-}" ]; then rm -rf "$OUT"; fi; }
trap cleanup EXIT
mkdir -p "$OUT/bin" "$OUT/obj" "$OUT/logs"
echo "c0rt outputs in $OUT"

echo "== c0rt 1. build LcnfC0Full + LcnfC0Demo + LeanLCNF emitters =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 lake build --wfail \
    LeanQbe.T.LeanLCNF.LcnfC0Full LeanQbe.T.LeanLCNF.LcnfC0Demo \
    LeanQbe.T.LeanLCNF.Demo LeanQbe.T.LeanLCNF.Coverage \
    LeanQbe.T.Driver LeanQbe.T.Amd64.Isa LeanQbe.T.Amd64.PrintATTAlign \
    LeanQbe.T.Arm64.Isa LeanQbe.T.Arm64.PrintAlign 2>&1 | tail -n 3
else
  echo "SKIP_BUILD=1: skipping lake build"
fi

echo "== c0rt 2. build native x64/Arm64 emitters & emit rtC0CoreMod + float-free LCNF =="
python3 -B "$ROOT/test/common/emit.py" --both-arches --suite lcnf_c0rt \
  --write-x64 "$OUT/emit_c0rt_x64.lean" --write-arm64 "$OUT/emit_c0rt_arm64.lean"
LINK_SKIP_FLAG=()
[ "${SKIP_BUILD:-0}" = "1" ] && LINK_SKIP_FLAG=(--skip-build)
timeout 900 python3 -B "$ROOT/test/common/link_native.py" \
  --root "$ROOT" --bin-dir "$OUT/bin" --obj-dir "$OUT/obj" --kir "$KIR" -j 4 \
  "${LINK_SKIP_FLAG[@]}" \
  "c0rt_emit_x64=$OUT/emit_c0rt_x64.lean" \
  "c0rt_emit_arm64=$OUT/emit_c0rt_arm64.lean"

DEMO_X64_S="${LCNF_C0RT_DEMO_X64_S:-}"
DEMO_ARM64_S="${LCNF_C0RT_DEMO_ARM64_S:-}"
ARG_DEMO_X64="-"
ARG_DEMO_ARM64="-"
if [ -z "$DEMO_X64_S" ] || [ ! -f "$DEMO_X64_S" ]; then
  DEMO_X64_S="$OUT/lcnf_x64.s"
  ARG_DEMO_X64="$DEMO_X64_S"
fi
if [ -z "$DEMO_ARM64_S" ] || [ ! -f "$DEMO_ARM64_S" ]; then
  DEMO_ARM64_S="$OUT/lcnf_arm64.s"
  ARG_DEMO_ARM64="$DEMO_ARM64_S"
fi

timeout 120 "$OUT/bin/c0rt_emit_x64" \
  "$OUT/rt_c0_x64.s" "$OUT/lcnf_p5_nf_x64.s" "$OUT/lcnf_c0demo_x64.s" "$ARG_DEMO_X64" &
pid_e1=$!
timeout 120 "$OUT/bin/c0rt_emit_arm64" \
  "$OUT/rt_c0_arm64.s" "$OUT/lcnf_p5_nf_arm64.s" "$OUT/lcnf_c0demo_arm64.s" "$ARG_DEMO_ARM64" &
pid_e2=$!
wait "$pid_e1"; wait "$pid_e2"

echo "== c0rt 3. assemble rtC0CoreMod (.o) & verify ZERO lcnf_rt.c runtime functions in shim =="
CFLAGS_C0RT="-O2 -Wall -Wextra -Werror -DLCNF_C0RT -I$T"
timeout 60 gcc -c "$OUT/rt_c0_x64.s" -o "$OUT/rt_c0_x64.o" &
pid_a1=$!
timeout 60 gcc $CFLAGS_C0RT -c "$T/lcnf_c0rt_shim.c" -o "$OUT/c0rt_shim_x64.o" &
pid_a3=$!
pid_a2=""
pid_a4=""
if [ "$HAS_ARM64_CC" -eq 1 ]; then
  timeout 60 "$CC_AARCH64" -c "$OUT/rt_c0_arm64.s" -o "$OUT/rt_c0_arm64.o" &
  pid_a2=$!
  timeout 60 "$CC_AARCH64" $CFLAGS_C0RT -c "$T/lcnf_c0rt_shim.c" -o "$OUT/c0rt_shim_arm64.o" &
  pid_a4=$!
fi
wait "$pid_a1"; wait "$pid_a3"
if [ -n "$pid_a2" ]; then wait "$pid_a2"; fi
if [ -n "$pid_a4" ]; then wait "$pid_a4"; fi

shim_syms="$(nm -g --defined-only "$OUT/c0rt_shim_x64.o" | awk '{print $NF}' | sort | tr '\n' ' ')"
expected_shim_syms="lcnf_panic lcnf_rt_free lcnf_rt_init lcnf_rt_print_stats lcnf_state "
if [ "$shim_syms" != "$expected_shim_syms" ]; then
  echo "FAIL: unexpected symbols in c0rt_shim_x64.o: $shim_syms" >&2
  exit 1
fi
rt_x64_cnt="$(nm -g --defined-only "$OUT/rt_c0_x64.o" | wc -l)"
if [ "$rt_x64_cnt" -ne 80 ]; then
  echo "FAIL: expected 80 exported rtC0CoreMod fns (got x64=$rt_x64_cnt)" >&2
  exit 1
fi
rt_x64_undef="$(nm -u "$OUT/rt_c0_x64.o" | awk '{print $NF}' | tr '\n' ' ')"
if [ "$rt_x64_undef" != "lcnf_panic " ]; then
  echo "FAIL: unexpected rtC0CoreMod undefs (x64='$rt_x64_undef')" >&2
  exit 1
fi
if [ "$HAS_ARM64_CC" -eq 1 ]; then
  rt_arm64_cnt="$("$NM_AARCH64" -g --defined-only "$OUT/rt_c0_arm64.o" | wc -l)"
  if [ "$rt_arm64_cnt" -ne 80 ]; then
    echo "FAIL: expected 80 exported rtC0CoreMod fns (got arm64=$rt_arm64_cnt)" >&2
    exit 1
  fi
  rt_arm64_undef="$("$NM_AARCH64" -u "$OUT/rt_c0_arm64.o" | awk '{print $NF}' | tr '\n' ' ')"
  if [ "$rt_arm64_undef" != "lcnf_panic " ]; then
    echo "FAIL: unexpected rtC0CoreMod undefs (arm64='$rt_arm64_undef')" >&2
    exit 1
  fi
  echo "symbol check OK: shim=5 host symbols (0 lcnf_rt.c runtime fns); rt_c0_x64.o=80 fns; rt_c0_arm64.o=80 fns"
else
  echo "symbol check OK: shim=5 host symbols (0 lcnf_rt.c runtime fns); rt_c0_x64.o=80 fns (aarch64-linux-gnu-gcc not found)"
fi

echo "== c0rt 4. parallel native x64 + Arm64 QEMU differential runs =="
leanqbe_jobs_init

REF_OUT="${LCNF_C0RT_REF_OUT:-}"
if [ -n "$REF_OUT" ] && [ -f "$REF_OUT" ]; then
  cp "$REF_OUT" "$OUT/ref.out"
else
  job_ref_lean() {
    leanqbe_build_lcnf_ref "LeanQbe.T.LeanLCNF.Demo" "LCNF DEMO" \
      LeanQbe/T/LeanLCNF/Demo.lean "$T/ref_lean.lean" ref_lean "$OUT"
    timeout 60 "$OUT/ref_lean" > "$OUT/ref.out"
  }
  leanqbe_launch_job ref_lean job_ref_lean
fi

REF_P5_OUT="${LCNF_C0RT_REF_P5_OUT:-}"
if [ -n "$REF_P5_OUT" ] && [ -f "$REF_P5_OUT" ]; then
  grep -v '^FLT ' "$REF_P5_OUT" > "$OUT/ref_p5_nf.out"
else
  job_ref_p5() {
    leanqbe_build_lcnf_ref "LeanQbe.T.LeanLCNF.Coverage" "LCNF COVERAGE" \
      LeanQbe/T/LeanLCNF/Coverage.lean "$T/ref_p5.lean" ref_p5 "$OUT"
    timeout 60 "$OUT/ref_p5" | grep -v '^FLT ' > "$OUT/ref_p5_nf.out"
  }
  leanqbe_launch_job ref_p5 job_ref_p5
fi

job_c0demo_ref() {
  timeout 120 gcc -O2 -Wall -Wextra -Werror -no-pie -I"$T" \
    "$T/lcnf_c0rt_demo_main.c" "$T/lcnf_rt.c" "$OUT/lcnf_c0demo_x64.s" -lm -o "$OUT/c0demo_ref"
  leanqbe_run_err "$OUT/c0demo_ref.err" timeout 60 "$OUT/c0demo_ref" > "$OUT/c0demo_ref.out"
  set +e
  timeout 30 "$OUT/c0demo_ref" --panic > /dev/null 2> "$OUT/c0demo_ref_panic.err"
  local prc=$?
  set -e
  echo "$prc" > "$OUT/c0demo_ref_panic.rc"
  [ "$prc" -eq 4 ] || { echo "FAIL c0demo_ref --panic rc=$prc (expected 4)" >&2; exit 1; }
}

job_c0rt_demo_x64() {
  timeout 120 gcc $CFLAGS_C0RT -no-pie -Wl,-z,noexecstack \
    "$T/lcnf_main.c" "$DEMO_X64_S" "$OUT/rt_c0_x64.o" "$OUT/c0rt_shim_x64.o" \
    -o "$OUT/c0rt_demo_x64"
  leanqbe_run_err "$OUT/c0rt_demo_x64.err" timeout 60 "$OUT/c0rt_demo_x64" > "$OUT/c0rt_demo_x64.out"
}

job_c0rt_demo_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_C0RT -Wl,-z,noexecstack \
    "$T/lcnf_main.c" "$DEMO_ARM64_S" "$OUT/rt_c0_arm64.o" "$OUT/c0rt_shim_arm64.o" \
    -o "$OUT/c0rt_demo_arm64"
  leanqbe_run_err "$OUT/c0rt_demo_arm64.err" timeout 120 $QEMU_ARM64 \
    "$OUT/c0rt_demo_arm64" > "$OUT/c0rt_demo_arm64.out"
}

job_c0rt_p5_x64() {
  timeout 120 gcc $CFLAGS_C0RT -DLCNF_NO_FLOAT -no-pie -Wl,-z,noexecstack \
    "$T/lcnf_p5_main.c" "$OUT/lcnf_p5_nf_x64.s" "$OUT/rt_c0_x64.o" "$OUT/c0rt_shim_x64.o" \
    -o "$OUT/c0rt_p5_x64"
  leanqbe_run_err "$OUT/c0rt_p5_x64.err" timeout 60 "$OUT/c0rt_p5_x64" > "$OUT/c0rt_p5_x64.out"
}

job_c0rt_p5_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_C0RT -DLCNF_NO_FLOAT -Wl,-z,noexecstack \
    "$T/lcnf_p5_main.c" "$OUT/lcnf_p5_nf_arm64.s" "$OUT/rt_c0_arm64.o" "$OUT/c0rt_shim_arm64.o" \
    -o "$OUT/c0rt_p5_arm64"
  leanqbe_run_err "$OUT/c0rt_p5_arm64.err" timeout 120 $QEMU_ARM64 \
    "$OUT/c0rt_p5_arm64" > "$OUT/c0rt_p5_arm64.out"
}

job_c0rt_natstr_x64() {
  timeout 120 gcc $CFLAGS_C0RT -no-pie -Wl,-z,noexecstack \
    "$T/lcnf_c0rt_demo_main.c" "$OUT/lcnf_c0demo_x64.s" "$OUT/rt_c0_x64.o" "$OUT/c0rt_shim_x64.o" \
    -o "$OUT/c0rt_natstr_x64"
  leanqbe_run_err "$OUT/c0rt_natstr_x64.err" timeout 60 "$OUT/c0rt_natstr_x64" > "$OUT/c0rt_natstr_x64.out"
  set +e
  timeout 30 "$OUT/c0rt_natstr_x64" --panic > /dev/null 2> "$OUT/c0rt_natstr_x64_panic.err"
  local prc=$?
  set -e
  echo "$prc" > "$OUT/c0rt_natstr_x64_panic.rc"
}

job_c0rt_natstr_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_C0RT -Wl,-z,noexecstack \
    "$T/lcnf_c0rt_demo_main.c" "$OUT/lcnf_c0demo_arm64.s" "$OUT/rt_c0_arm64.o" "$OUT/c0rt_shim_arm64.o" \
    -o "$OUT/c0rt_natstr_arm64"
  leanqbe_run_err "$OUT/c0rt_natstr_arm64.err" timeout 120 $QEMU_ARM64 \
    "$OUT/c0rt_natstr_arm64" > "$OUT/c0rt_natstr_arm64.out"
  set +e
  timeout 30 $QEMU_ARM64 "$OUT/c0rt_natstr_arm64" --panic \
    > /dev/null 2> "$OUT/c0rt_natstr_arm64_panic.err"
  local prc=$?
  set -e
  echo "$prc" > "$OUT/c0rt_natstr_arm64_panic.rc"
}

job_c0rt_int_x64() {
  timeout 120 gcc -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
    -fno-sanitize-recover=all -DLCNF_C0RT -no-pie -Wl,-z,noexecstack -I"$T" \
    "$T/lcnf_int_test.c" "$OUT/rt_c0_x64.o" "$OUT/c0rt_shim_x64.o" -o "$OUT/c0rt_int_x64"
  ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" \
    leanqbe_run_err "$OUT/c0rt_int_x64.err" timeout 300 "$OUT/c0rt_int_x64"
}

job_c0rt_int_arm64() {
  leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" $CFLAGS_C0RT -Wl,-z,noexecstack \
    "$T/lcnf_int_test.c" "$OUT/rt_c0_arm64.o" "$OUT/c0rt_shim_arm64.o" \
    -o "$OUT/c0rt_int_arm64"
  leanqbe_run_err "$OUT/c0rt_int_arm64.err" timeout 300 $QEMU_ARM64 \
    "$OUT/c0rt_int_arm64"
}

leanqbe_launch_job c0demo_ref job_c0demo_ref
leanqbe_launch_job c0rt_demo_x64 job_c0rt_demo_x64
leanqbe_launch_job c0rt_p5_x64 job_c0rt_p5_x64
leanqbe_launch_job c0rt_natstr_x64 job_c0rt_natstr_x64
leanqbe_launch_job c0rt_int_x64 job_c0rt_int_x64
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  leanqbe_launch_job c0rt_demo_arm64 job_c0rt_demo_arm64
  leanqbe_launch_job c0rt_p5_arm64 job_c0rt_p5_arm64
  leanqbe_launch_job c0rt_natstr_arm64 job_c0rt_natstr_arm64
  leanqbe_launch_job c0rt_int_arm64 job_c0rt_int_arm64
fi
leanqbe_wait_jobs "parallel c0rt job"

echo "== c0rt 5. differential parity checks (x64 native + AArch64 QEMU) =="
leanqbe_check_lcnf_run c0rt-demo-x64 "$OUT/c0rt_demo_x64.out" "$OUT/c0rt_demo_x64.err" "$OUT/ref.out"
leanqbe_check_lcnf_run c0rt-p5-x64 "$OUT/c0rt_p5_x64.out" "$OUT/c0rt_p5_x64.err" "$OUT/ref_p5_nf.out"
leanqbe_check_lcnf_run c0rt-natstr-x64 "$OUT/c0rt_natstr_x64.out" "$OUT/c0rt_natstr_x64.err" "$OUT/c0demo_ref.out"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  leanqbe_check_lcnf_run c0rt-demo-arm64 "$OUT/c0rt_demo_arm64.out" "$OUT/c0rt_demo_arm64.err" "$OUT/ref.out"
  leanqbe_check_lcnf_run c0rt-p5-arm64 "$OUT/c0rt_p5_arm64.out" "$OUT/c0rt_p5_arm64.err" "$OUT/ref_p5_nf.out"
  leanqbe_check_lcnf_run c0rt-natstr-arm64 "$OUT/c0rt_natstr_arm64.out" "$OUT/c0rt_natstr_arm64.err" "$OUT/c0demo_ref.out"
fi

ref_prc="$(cat "$OUT/c0demo_ref_panic.rc")"
x64_prc="$(cat "$OUT/c0rt_natstr_x64_panic.rc")"
if [ "$x64_prc" != "$ref_prc" ]; then
  echo "FAIL panic exit-code mismatch: ref=$ref_prc x64=$x64_prc" >&2
  exit 1
fi
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  arm_prc="$(cat "$OUT/c0rt_natstr_arm64_panic.rc")"
  if [ "$arm_prc" != "$ref_prc" ]; then
    echo "FAIL panic exit-code mismatch: ref=$ref_prc arm64=$arm_prc" >&2
    exit 1
  fi
  echo "c0rt-panic: exit-code=$ref_prc parity OK (ref=x64=arm64)"
else
  echo "c0rt-panic: exit-code=$ref_prc parity OK (ref=x64; Arm64 skipped)"
fi

grep '^INTFUZZ' "$OUT/c0rt_int_x64.err"
grep -q '^LEAKCHECK ok' "$OUT/c0rt_int_x64.err"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  grep -q '^LEAKCHECK ok' "$OUT/c0rt_int_arm64.err"
  echo "c0rt-int-fuzz: x64 (ASan+UBSan) + arm64 QEMU LEAKCHECK ok"
else
  echo "c0rt-int-fuzz: x64 (ASan+UBSan) LEAKCHECK ok (Arm64 QEMU skipped)"
fi

echo "== test/lcnf/run_c0rt.sh: ALL CHECKS PASSED =="
