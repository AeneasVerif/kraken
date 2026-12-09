#!/usr/bin/env bash
# Every check of the repository in one command. Run from anywhere: scripts/all.sh
#
#   scripts/check.sh         build with warnings as errors, sorry and native-tactic scan, import
#                            closures, axiom audit
#   test/run.sh              x64 litmus tests: leanqbe and stock QBE
#   test/arm64/run.sh        AArch64 litmus tests under qemu: leanqbe-arm64 and stock QBE
#   test/cpp/run.sh          C++20 PrintCpp differential and trap-default tests
#   test/c/run.sh            C99 & .h PrintC UBSan/ASan, Rule-A6 trap-default, C++20 ABI tests
#   tools/lrat/test_lrat_check.sh  lrat_check: unit, command-line and differential tests
#   bench/run.sh             benchmark table; every row must print the C baseline's result hashes
#   test/c0/run.sh           C0 frontend layout, C99/C++20 differential & 111 probe tests
#   test/c0/run_fuzz_ubsan.sh  C0<->C99 strict-UBSan, libFuzzer/cov gate, Kissat V2 & XED checks
#   test/t_lrat/run.sh       typed-IR LRAT bytes checker C++20 differential & ASan/UBSan tests
#   test/t_bignum/run.sh     typed-IR bignum x64 + AArch64 native differential tests
#   test/t_chacha/run.sh     typed-IR ChaCha20 x64 + AArch64 RFC 8439 & differential tests
#   test/t_qbe/run.sh        typed-IR PrintQbe stock QBE (x64 + arm64) round-trip tests
#   test/kissat/run.sh            Kissat C0 SAT solver differential & native tests
#   test/kissat/test_cli_solver.sh  Kissat CLI binary certification & DIMACS model tests
#   test/lcnf/run.sh              LeanLCNF impure LCNF -> LeanQbe.T C++/x64/arm64 differential & bench tests
#   test/bootstrap0/run_stage_c_native.sh  Bootstrap0 Stage C native emission & differential tests
#   test/cec/run_smoke.sh         CEC v2 hybrid C++20 ASan+UBSan differential smoke tests
#   test/wasm_spec/run_wast_diff.py  Wasm spec M0 `.wast` V8 differential & OOF tests
#   test/binary_layout/run.sh     Binary-layout ELF/Mach-O offset certification tests
#   test/binary_layout/run_arisca_full.sh  Live ARiSCA WasmFull .so layout & ABI verification
#   test/asm_elf64/verify_x64_m0.py   Verified x64 ELF64 M0 assembler differential tests
#   test/asm_elf64/verify_arm64_m0.py Verified AArch64 ELF64 M0 assembler differential tests
#   test/kraken_isa/run.sh        Kraken x64/AArch64 ISA tier-1 & tier-2 validation suite
#   native/check.sh               native/ + attest/ TCB, W^X & JIT verification suite
#   scripts/tier1_check.sh        tier1/ workspace, PostKit, static Host & attest_obs audit
#   bv_decide_qbe/scripts/check.sh  bv_decide_qbe tactic & native .so checks
#   tools/cec/test_cec_tools.sh   CEC single-miter CLI & tool checks
#   tools/cec/test_cec_pair_tools.sh  CEC pair-miter CLI & tool checks
#   tools/cec/test_cec_hybrid_tools.sh  CEC hybrid CLI & tool checks
#   examples/native_cec/check.sh  native_cec example build & verification
#   scripts/run_py_tests.sh       Fast zero-Lake dark Python unit test suites
#
# Runs scripts/check.sh first, then runs the remaining suites (sequentially when ALL_JOBS=1, or up
# to ALL_JOBS in parallel when ALL_JOBS > 1, each with isolated OUT and shared read-only QBE).
# Prints one line per suite (`PASS` or `FAIL`) and exits 0 iff all checks and suites passed.
#
# There is no timeout here: the individual suites run their commands under `timeout`. For one bound
# on the whole run, put all.sh under an outer `timeout`, as with the scripts themselves.
#
# Environment knobs:
#   ALL_JOBS=1|4|...   Parallel jobs for post-check test suites (default: 1).
#   SKIP_CHECK=1       Skip running scripts/check.sh first (e.g. if caller just ran it).
#   SKIP_BUILD=1       Forwarded to test scripts (set automatically when check.sh succeeds).
#   QBE, QBE_SRC, CC_AARCH64, BUILD_TIMEOUT, ...
set -u
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 2
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
[ -z "${NOQBE:-}" ] ||
  { echo "all.sh: NOQBE is set, which skips the stock-QBE half of the litmus tests; unset it" >&2; exit 2; }
unset OUT

ALL_JOBS="${ALL_JOBS:-1}"
SKIP_CHECK="${SKIP_CHECK:-0}"
USER_SKIP_BUILD="${SKIP_BUILD+set}"

TEST_SCRIPTS=(
  test/run.sh
  test/arm64/run.sh
  test/cpp/run.sh
  test/c/run.sh
  tools/lrat/test_lrat_check.sh
  bench/run.sh
  test/c0/run.sh
  test/c0/run_fuzz_ubsan.sh
  test/t_lrat/run.sh
  test/t_bignum/run.sh
  test/t_chacha/run.sh
  test/t_qbe/run.sh
  test/kissat/run.sh
  test/kissat/test_cli_solver.sh
  test/lcnf/run.sh
  test/bootstrap0/run_stage_c_native.sh
  test/cec/run_smoke.sh
  "python3 -B test/wasm_spec/run_wast_diff.py"
  test/binary_layout/run.sh
  test/binary_layout/run_arisca_full.sh
  "python3 -B test/asm_elf64/verify_x64_m0.py"
  "python3 -B test/asm_elf64/verify_arm64_m0.py"
  test/kraken_isa/run.sh
  native/check.sh
  scripts/tier1_check.sh
  bv_decide_qbe/scripts/check.sh
  tools/cec/test_cec_tools.sh
  tools/cec/test_cec_pair_tools.sh
  tools/cec/test_cec_hybrid_tools.sh
  examples/native_cec/check.sh
  scripts/run_py_tests.sh
)

run_suite_cmd() {
  local spec="$1"
  local -a argv=()
  read -ra argv <<<"$spec"
  if [[ "${argv[0]}" != /* && "${argv[0]}" != ./* ]] && [ -x "$ROOT/${argv[0]}" ]; then
    argv[0]="./${argv[0]}"
  fi
  unset OUT
  "${argv[@]}"
}

verdicts=()
failed=0

if [ "$SKIP_CHECK" != "1" ]; then
  echo "== all.sh: scripts/check.sh"
  if CHECK_SCOPE="${CHECK_SCOPE:-full}" ./scripts/check.sh; then
    verdicts+=("PASS  scripts/check.sh")
    if [ -z "$USER_SKIP_BUILD" ] && [ "${CHECK_SCOPE:-full}" = "full" ]; then
      export SKIP_BUILD=1
    fi
  else
    rc=$?
    verdicts+=("FAIL  scripts/check.sh (exit code $rc)")
    failed=1
  fi
fi

# Warm stock QBE once into shared read-only cache before parallel suites
if [ -z "${QBE:-}" ]; then
  qbe_rc=0
  QBE="$("$ROOT/scripts/ensure_qbe.sh")" || qbe_rc=$?
  if [ "$qbe_rc" -eq 0 ] && [ -n "$QBE" ]; then
    export QBE
  elif [ "$qbe_rc" -ne 2 ]; then
    echo "all.sh: failed to build stock QBE (rc=$qbe_rc)" >&2
    failed=1
  fi
fi

if [ "$ALL_JOBS" -le 1 ]; then
  for s in "${TEST_SCRIPTS[@]}"; do
    echo "== all.sh: $s"
    if (run_suite_cmd "$s"); then
      verdicts+=("PASS  $s")
    else
      rc=$?
      verdicts+=("FAIL  $s (exit code $rc)")
      failed=1
    fi
  done
else
  LOG_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-all.XXXXXX")"
  trap 'rm -rf "$LOG_DIR"' EXIT
  echo "== all.sh: ${#TEST_SCRIPTS[@]} suites (ALL_JOBS=$ALL_JOBS, SKIP_BUILD=${SKIP_BUILD:-0})"
  for i in "${!TEST_SCRIPTS[@]}"; do
    s="${TEST_SCRIPTS[$i]}"
    leanqbe_throttle_jobs "$ALL_JOBS"
    (
      rc=0
      run_suite_cmd "$s" >"$LOG_DIR/$i.log" 2>&1 || rc=$?
      echo "$rc" >"$LOG_DIR/$i.rc"
    ) &
  done
  wait
  for i in "${!TEST_SCRIPTS[@]}"; do
    s="${TEST_SCRIPTS[$i]}"
    rc="$(cat "$LOG_DIR/$i.rc" 2>/dev/null || echo 1)"
    if [ "$rc" -eq 0 ]; then
      echo "PASS  $s"
      verdicts+=("PASS  $s")
    else
      echo "FAIL  $s (exit code $rc)"
      cat "$LOG_DIR/$i.log" >&2 || true
      verdicts+=("FAIL  $s (exit code $rc)")
      failed=1
    fi
  done
fi

echo "== all.sh: verdicts"
printf '%s\n' "${verdicts[@]}"
exit $failed
