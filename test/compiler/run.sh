#!/usr/bin/env bash
# Compiler differential, metamorphic, DWARF CFI ELF & ledger test runner (`test/compiler/`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-compiler-test.XXXXXX")}"
echo "outputs in $OUT"

BG_PIDS=()
cleanup_bg() {
  local p
  for p in "${BG_PIDS[@]:-}"; do
    if [ -n "$p" ] && kill -0 "$p" 2>/dev/null; then
      kill "$p" 2>/dev/null || true
    fi
  done
}
trap cleanup_bg EXIT

echo "== 1. Build IRFuzz & KissatV2OptGuard Lean targets =="
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  env -u C_INCLUDE_PATH -u LAKE_CACHE_DIR bash scripts/build_bounded.sh -j 2 -m 18G -t 1200 \
    LeanQbeTest.T.IRFuzzGen \
    LeanQbeTest.T.IRFuzzDiffTest \
    LeanQbeTest.T.IRFuzzCli \
    LeanQbeTest.T.IRFuzzX64Test \
    LeanQbeTest.T.IRFuzzArm64Test \
    LeanQbeTest.T.KissatV2OptGuardX64Test \
    LeanQbeTest.T.KissatV2OptGuardArm64Test
else
  echo "SKIP_BUILD=1: skipping lake build"
fi

echo "== 2+3+5. Launch IRFuzzCli, IRFuzzX64Test, and IRFuzzArm64Test in parallel =="
timeout 180 lake env lean --run LeanQbeTest/T/IRFuzzCli.lean 1024 >"$OUT/irfuzz_cli.log" 2>&1 &
pid_cli=$!
timeout 180 lake env lean --run LeanQbeTest/T/IRFuzzX64Test.lean "$OUT" >"$OUT/irfuzz_x64.log" 2>&1 &
pid_x64=$!
timeout 180 lake env lean --run LeanQbeTest/T/IRFuzzArm64Test.lean 256 "$OUT" >"$OUT/irfuzz_arm64.log" 2>&1 &
pid_arm64=$!
BG_PIDS=("$pid_cli" "$pid_x64" "$pid_arm64")

rc_x64=0
wait "$pid_x64" || rc_x64=$?
echo "== 3. Export C++20 (-O0/-O2) & x86-64 DebugAsm artifacts =="
[ -s "$OUT/irfuzz_x64.log" ] && cat "$OUT/irfuzz_x64.log"
if [ "$rc_x64" -ne 0 ]; then
  echo "FAIL: IRFuzzX64Test exited with rc=$rc_x64" >&2
  exit "$rc_x64"
fi

RT_INC="$ROOT/LeanQbe/T/Runtime"
CXX_FLAGS="-std=c++20 -O2 -Wall -Wextra -Werror -I$RT_INC"

for cxx in g++ clang++; do
  if ! command -v "$cxx" >/dev/null 2>&1; then
    echo "SKIP [$cxx]: compiler not found on host"
    continue
  fi
  EXTRA_FLAGS=()
  if [ "$cxx" = "clang++" ]; then
    while IFS= read -r _cxxf; do
      [ -n "$_cxxf" ] && EXTRA_FLAGS+=("$_cxxf")
    done < <(leanqbe_clangxx_extra_flags "$cxx")
    EXTRA_FLAGS+=(-fsanitize=undefined,address)
  fi
  echo "== 3a. [$cxx] compile & run C++20 -O0 vs -O2 core diff (128 multi-block fns) =="
  timeout 120 "$cxx" $CXX_FLAGS "${EXTRA_FLAGS[@]}" "$OUT/fuzz_core_diff.cpp" -o "$OUT/fuzz_core_diff_$cxx"
  timeout 60 "$OUT/fuzz_core_diff_$cxx"

  echo "== 3b. [$cxx] compile & run C++20 -O0 vs -O2 float/pair/bitcnt NaN-equiv diff (64 fns) =="
  timeout 120 "$cxx" $CXX_FLAGS "${EXTRA_FLAGS[@]}" "$OUT/fuzz_float_diff.cpp" -o "$OUT/fuzz_float_diff_$cxx"
  timeout 60 "$OUT/fuzz_float_diff_$cxx"
done

echo "== 4. Assemble x86-64 DebugAsm ELF .o, verify CFI/DWARF, and run native -O0 vs -O2 =="
timeout 60 gcc -c "$OUT/fuzz_x64_debug.s" -o "$OUT/fuzz_x64_debug.o"
readelf -S "$OUT/fuzz_x64_debug.o" | grep -q '\.eh_frame' \
  || { echo "FAIL: missing .eh_frame in fuzz_x64_debug.o"; exit 1; }
readelf -wf "$OUT/fuzz_x64_debug.o" | grep -q 'CIE' \
  || { echo "FAIL: readelf -wf missing CIE/FDE in fuzz_x64_debug.o"; exit 1; }

if command -v llvm-dwarfdump >/dev/null 2>&1; then
  echo "== 4a. Verify ELF DWARF/eh_frame with llvm-dwarfdump --verify =="
  timeout 60 llvm-dwarfdump --verify "$OUT/fuzz_x64_debug.o"
else
  echo "SKIP: llvm-dwarfdump not found on host; verified .eh_frame via readelf -wf"
fi

timeout 60 gcc -O2 "$OUT/fuzz_x64_main.c" "$OUT/fuzz_x64_debug.o" -o "$OUT/fuzz_x64_native"
timeout 60 "$OUT/fuzz_x64_native"

echo "== 5. AArch64 fuzzer compilation, DebugAsm CFI & optional QEMU differential =="
rc_arm64=0
wait "$pid_arm64" || rc_arm64=$?
[ -s "$OUT/irfuzz_arm64.log" ] && cat "$OUT/irfuzz_arm64.log"
if [ "$rc_arm64" -ne 0 ]; then
  echo "FAIL: IRFuzzArm64Test exited with rc=$rc_arm64" >&2
  exit "$rc_arm64"
fi
if command -v aarch64-linux-gnu-gcc >/dev/null 2>&1 && command -v qemu-aarch64 >/dev/null 2>&1; then
  timeout 60 aarch64-linux-gnu-gcc -c "$OUT/fuzz_arm64_debug.s" -o "$OUT/fuzz_arm64_debug.o"
  if command -v llvm-dwarfdump >/dev/null 2>&1; then
    timeout 60 llvm-dwarfdump --verify "$OUT/fuzz_arm64_debug.o"
  fi
  timeout 60 aarch64-linux-gnu-gcc -O2 "$OUT/fuzz_arm64_main.c" "$OUT/fuzz_arm64_debug.o" -o "$OUT/fuzz_arm64_native"
  timeout 60 qemu-aarch64 -L /usr/aarch64-linux-gnu "$OUT/fuzz_arm64_native"
else
  echo "SKIP: aarch64-linux-gnu-gcc / qemu-aarch64 not found on host; Arm64 DebugAsm assembly generated & checked"
fi

echo "== 2. 1,024-seed TFlat -O0/-O2 + metamorphic + float differential result =="
rc_cli=0
wait "$pid_cli" || rc_cli=$?
[ -s "$OUT/irfuzz_cli.log" ] && cat "$OUT/irfuzz_cli.log"
if [ "$rc_cli" -ne 0 ]; then
  echo "FAIL: IRFuzzCli exited with rc=$rc_cli" >&2
  exit "$rc_cli"
fi

echo "== 6. Measure-First ledger evaluator unit tests =="
python3 -B -m unittest scripts/test_eval_opt_delta.py -v

echo "== test/compiler/run.sh: ALL PASSED =="
