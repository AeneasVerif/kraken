#!/usr/bin/env bash
# One-command ASan + UBSan + -Wall -Wextra -Werror runner for all 21 NumOpt C0++/C++17 test suites.
# Usage: bash LeanQbe/T/Examples/NumOpt/test/run_tests.sh [--quick]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
NUMOPT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$NUMOPT_DIR/../../../.." && pwd)"

QUICK=0
for arg in "$@"; do
  case "$arg" in
    --quick) QUICK=1 ;;
    -h|--help)
      echo "Usage: $0 [--quick]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

CXX="${CXX:-g++}"
INC_FLAGS=(
  "-I$REPO_ROOT/LeanQbe/T/Frontend/C0"
  "-I$NUMOPT_DIR/Interval"
  "-I$NUMOPT_DIR/Src/c0"
  "-I$NUMOPT_DIR/Src/Stage1Untrusted/c0"
  "-I$NUMOPT_DIR/bench"
)
CXXFLAGS=(
  -std=c++17
  -O2
  -g
  -Wall
  -Wextra
  -Werror
  -fsanitize=address,undefined
  -fno-omit-frame-pointer
)

TMP_BIN="$(mktemp -d "${TMPDIR:-/tmp}/numopt_tests.XXXXXX")"
trap 'rm -rf "$TMP_BIN"' EXIT

TESTS=(
  test_bwen
  test_bwen_csc
  test_bwen_csc_checker
  test_bwen_dual_shard
  test_bwen_dual_shard_avx512
  test_bwen_f32_warmstart
  test_bwen_rashomon_uq_checker
  test_bwen_shard
  test_bwen_spectral_cond
  test_bwen_varpro_shift_apply
  test_mixed_prec
  test_l0_bnb
  test_l0_card_checker
  test_l0_card_checker_avx512
  test_l0_card_fast
  test_l0_card_par
  test_l0_card_verified
  test_l0_kkt_obbt
  test_l0_depth_psd
  test_pwq_l0_checker
  test_spectral_uq_varpro
  test_spectral_upgrades
)

HAS_AVX512F=0
if [ -r /proc/cpuinfo ] && grep -qw avx512f /proc/cpuinfo; then
  HAS_AVX512F=1
fi

echo "== NumOpt C++17 ASan+UBSan+-Werror Test Suite (${#TESTS[@]} targets, avx512f=${HAS_AVX512F}) =="
PASS=0
for t in "${TESTS[@]}"; do
  src="$SCRIPT_DIR/${t}.cpp"
  bin="$TMP_BIN/$t"
  extra_cxx=()
  extra_libs=(-lm)
  run_args=()
  case "$t" in
    *_avx512|test_l0_kkt_obbt|test_l0_depth_psd)
      if [ "$HAS_AVX512F" -eq 1 ]; then
        extra_cxx+=(-mavx512f -mavx512dq -mavx512vl -mfma)
      fi
      ;;
  esac
  case "$t" in
    test_bwen_shard|test_bwen_dual_shard|test_bwen_dual_shard_avx512|test_l0_card_par)
      extra_libs+=(-lpthread)
      ;;
    test_mixed_prec)
      [ "$QUICK" -eq 1 ] && run_args+=(--quick)
      ;;
    test_l0_bnb)
      run_args+=(--tests-only)
      ;;
  esac

  echo "--- [${t}] compile & run ---"
  "$CXX" "${CXXFLAGS[@]}" "${extra_cxx[@]}" "${INC_FLAGS[@]}" "$src" -o "$bin" "${extra_libs[@]}"
  "$bin" "${run_args[@]}"
  PASS=$((PASS + 1))
done

echo "== NumOpt test/run_tests.sh: ${PASS}/${#TESTS[@]} PASSED =="
