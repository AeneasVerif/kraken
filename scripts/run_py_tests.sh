#!/usr/bin/env bash
# Fast zero-Lake Python unittest runner for LeanQbe dark and tooling test suites.
#
# Suites (without optional matplotlib):
#   perf            scripts/perf (test_*.py)                   -- dark PR-CLEAN-5 suite
#   cec             tools/cec (test_*.py)                      -- dark PR-CLEAN-5 suite
#   sundance        scripts/sundance (test_*.py)               -- Sundance fuzzer/oracle/ddmin tests
#   kissat          bench/kissat (test_extract_c0_direct.py;   -- C0/plot checks
#                   plus test_plot_dual_arch_survival.py when matplotlib is installed)
#   bench_sundance  bench/sundance (test_*.py)                 -- Sundance curation/bench/plot tests
#   firewall        scripts/firewall (test_*.py)               -- module-system firewall tests
#   bv_decide       bv_decide_qbe/scripts (test_*.py)          -- bv_decide tactic harness tests
#   tools_roundtrip tools/roundtrip_audit (test_*.py)          -- ASM split/blame/scoreboard unit tests
#   tools_cpc       tools/cpc (test_*.py)                      -- CPC corpus/mutant/scale tests
#   tools_run       tools/leanqbe_run (test_*.py)              -- leanqbe_run CLI & QBE frontend tests
#                                                                 (Lake E2E opt-in via RUN_LEANQBE_RUN_E2E=1)
#
# Opt-in suites (via `--suite <name>`):
#   scripts_core    scripts/test_*.py (parallel per-file)      -- core gate/infra unit tests (via check.sh)
#   tools_vibebv    tools/vibebv (test_*.py)                   -- VibeBV differential SMT-LIB2 QF_BV tests
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
JOBS="${PY_TEST_JOBS:-4}"
DARK_ONLY=0
REQUIRE_MPL=0
VERBOSE=0
WERROR=0
LIST_ONLY=0
SELECTED_SUITES=()

ALL_SUITES=(perf tools_cpc cec sundance kissat bench_sundance firewall bv_decide tools_roundtrip tools_run)
DARK_SUITES=(perf cec)

usage() {
  cat <<'EOF'
Usage: scripts/run_py_tests.sh [options]

Options:
  --dark-only            Run only the PR-CLEAN-5 dark suites (perf, cec)
  --suite <name>         Run a specific suite (repeatable: perf, cec,
                         sundance, kissat, bench_sundance, firewall, bv_decide,
                         tools_roundtrip, scripts_core, tools_cpc, tools_run,
                         tools_vibebv)
  -j, --jobs <N>         Max parallel suites (default: PY_TEST_JOBS or 4)
  --sequential           Run suites sequentially (same as -j 1)
  --werror               Run python3 with -W error
  --require-matplotlib   Fail if matplotlib is missing for kissat plot tests
  --list                 List available suites and exit
  -v, --verbose          Verbose unittest output
  -h, --help             Show this help and exit
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --dark-only)
      DARK_ONLY=1
      shift
      ;;
    --suite)
      [ "$#" -ge 2 ] || { echo "run_py_tests.sh: --suite requires a value" >&2; exit 2; }
      SELECTED_SUITES+=("$2")
      shift 2
      ;;
    -j|--jobs)
      [ "$#" -ge 2 ] || { echo "run_py_tests.sh: $1 requires a value" >&2; exit 2; }
      JOBS="$2"
      shift 2
      ;;
    --sequential)
      JOBS=1
      shift
      ;;
    --werror)
      WERROR=1
      shift
      ;;
    --require-matplotlib)
      REQUIRE_MPL=1
      shift
      ;;
    --list)
      LIST_ONLY=1
      shift
      ;;
    -v|--verbose)
      VERBOSE=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "run_py_tests.sh: unknown option '$1'" >&2
      usage >&2
      exit 2
      ;;
  esac
done

case "$JOBS" in
  ''|*[!0-9]*|0)
    echo "run_py_tests.sh: --jobs must be a positive integer (got '$JOBS')" >&2
    exit 2
    ;;
esac

if [ "$LIST_ONLY" -eq 1 ]; then
  printf '%s\n' "${ALL_SUITES[@]}"
  exit 0
fi

SUITES=()
if [ "${#SELECTED_SUITES[@]}" -gt 0 ]; then
  SUITES=("${SELECTED_SUITES[@]}")
elif [ "$DARK_ONLY" -eq 1 ]; then
  SUITES=("${DARK_SUITES[@]}")
else
  SUITES=("${ALL_SUITES[@]}")
fi

for s in "${SUITES[@]}"; do
  case "$s" in
    perf|cec|sundance|kissat|bench_sundance|firewall|bv_decide|tools_roundtrip|scripts_core|tools_cpc|tools_run|tools_vibebv) ;;
    *)
      echo "run_py_tests.sh: unknown suite '$s' (valid: ${ALL_SUITES[*]} scripts_core tools_cpc tools_run tools_vibebv)" >&2
      exit 2
      ;;
  esac
done

collect_scripts_core_modules() {
  # Schedule known slowest core test files first to minimize parallel tail latency,
  # then remaining top-level `scripts/test_*.py` files in descending byte-size order.
  local -a priority=(test_check_pack64_vm test_l2_train_tools test_infra_speedup test_preflight_guards test_lean_lexer test_audit_axioms_lean438 test_audit_axioms_r6)
  local -a rest=()
  local f mod p skip
  for p in "${priority[@]}"; do
    [ -f "$ROOT/scripts/${p}.py" ] && printf '%s\n' "$p"
  done
  for f in "$ROOT"/scripts/test_*.py; do
    [ -f "$f" ] || continue
    mod="${f##*/}"
    mod="${mod%.py}"
    skip=0
    for p in "${priority[@]}"; do
      if [ "$mod" = "$p" ]; then
        skip=1
        break
      fi
    done
    [ "$skip" -eq 0 ] && rest+=("$f")
  done
  if [ "${#rest[@]}" -gt 0 ]; then
    for f in "${rest[@]}"; do
      mod="${f##*/}"
      mod="${mod%.py}"
      printf '%012d %s\n' "$(wc -c <"$f" | tr -d ' ')" "$mod"
    done | LC_ALL=C sort -r | while read -r _ mod; do
      printf '%s\n' "$mod"
    done
  fi
}

TASK_LABELS=()
TASK_SPECS=()
for s in "${SUITES[@]}"; do
  if [ "$s" = "scripts_core" ]; then
    core_found=0
    while IFS= read -r mod; do
      [ -n "$mod" ] || continue
      TASK_LABELS+=("$mod")
      TASK_SPECS+=("pyfile:$mod")
      core_found=1
    done < <(collect_scripts_core_modules)
    if [ "$core_found" -eq 0 ]; then
      echo "run_py_tests.sh: no scripts/test_*.py files found for scripts_core" >&2
      exit 2
    fi
  else
    TASK_LABELS+=("$s")
    TASK_SPECS+=("suite:$s")
  fi
done

HAS_MPL=0
if python3 -B -c "import matplotlib" >/dev/null 2>&1; then
  HAS_MPL=1
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe_py_tests.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

PY_FLAGS=(-B)
if [ "$WERROR" -eq 1 ]; then
  PY_FLAGS+=(-W error)
fi

UNITTEST_ARGS=()
if [ "$VERBOSE" -eq 1 ]; then
  UNITTEST_ARGS+=(-v)
fi

run_unittest_dir() {
  local sec="${PY_TEST_TIMEOUT:-$1}"
  local dir="$2"
  local pat="$3"
  timeout "$sec" env PYTHONDONTWRITEBYTECODE=1 \
    python3 "${PY_FLAGS[@]}" -m unittest discover \
    "${UNITTEST_ARGS[@]}" -s "$dir" -p "$pat"
}

run_unittest_file() {
  local sec="${PY_TEST_TIMEOUT:-$1}"
  local mod="$2"
  timeout "$sec" env PYTHONDONTWRITEBYTECODE=1 \
    python3 "${PY_FLAGS[@]}" -c '
import sys, unittest
sys.path.insert(0, sys.argv[1])
mod = sys.argv[2]
sys.argv = [mod, *sys.argv[3:]]
unittest.main(module=mod)
' "$ROOT/scripts" "$mod" "${UNITTEST_ARGS[@]}"
}

run_one_task() {
  local idx="$1"
  local spec="$2"
  local log="$TMP/${idx}.log"
  local rc_file="$TMP/${idx}.rc"
  local note_file="$TMP/${idx}.note"
  local kind="${spec%%:*}"
  local arg="${spec#*:}"
  local rc=0
  local note=""

  {
    if [ "$kind" = "pyfile" ]; then
      run_unittest_file 300 "$arg"
    else
      case "$arg" in
        perf)
          run_unittest_dir 300 "$ROOT/scripts/perf" 'test_*.py'
          ;;
        cec)
          run_unittest_dir 180 "$ROOT/tools/cec" 'test_*.py'
          ;;
        sundance)
          run_unittest_dir 180 "$ROOT/scripts/sundance" 'test_*.py'
          ;;
        kissat)
          if [ "$HAS_MPL" -eq 1 ]; then
            run_unittest_dir 180 "$ROOT/bench/kissat" 'test_*.py'
          elif [ "$REQUIRE_MPL" -eq 1 ]; then
            echo "ERROR: matplotlib is required for bench/kissat/test_plot_dual_arch_survival.py"
            rc=1
          else
            echo "[note] skipping test_plot_dual_arch_survival.py (matplotlib not installed)"
            note="skipped plot tests (no matplotlib)"
            run_unittest_dir 180 "$ROOT/bench/kissat" 'test_[!p]*.py'
          fi
          ;;
        bench_sundance)
          run_unittest_dir 180 "$ROOT/bench/sundance" 'test_*.py'
          ;;
        firewall)
          run_unittest_dir 60 "$ROOT/scripts/firewall" 'test_*.py'
          ;;
        bv_decide)
          run_unittest_dir 60 "$ROOT/bv_decide_qbe/scripts" 'test_*.py'
          ;;
        tools_roundtrip)
          run_unittest_dir 60 "$ROOT/tools/roundtrip_audit" 'test_*.py'
          ;;
        tools_cpc)
          run_unittest_dir 180 "$ROOT/tools/cpc" 'test_*.py'
          ;;
        tools_run)
          RUN_LEANQBE_RUN_E2E="${RUN_LEANQBE_RUN_E2E:-0}" \
            run_unittest_dir 300 "$ROOT/tools/leanqbe_run" 'test_*.py'
          ;;
        tools_vibebv)
          run_unittest_dir 900 "$ROOT/tools/vibebv" 'test_*.py'
          ;;
      esac
    fi
  } >"$log" 2>&1 || rc=$?

  printf '%s\n' "$rc" >"$rc_file"
  printf '%s\n' "$note" >"$note_file"
}

extract_test_count() {
  local log="$1"
  local count
  count="$(sed -n 's/^Ran \([0-9][0-9]*\) tests\? in .*/\1/p' "$log" | tail -n 1)"
  printf '%s' "${count:-0}"
}

echo "== run_py_tests.sh: ${#TASK_SPECS[@]} suites (jobs=$JOBS, matplotlib=$HAS_MPL)"

PIDS=()
RUNNING=0
for idx in "${!TASK_SPECS[@]}"; do
  run_one_task "$idx" "${TASK_SPECS[$idx]}" &
  PIDS+=("$!")
  RUNNING=$((RUNNING + 1))
  if [ "$RUNNING" -ge "$JOBS" ]; then
    wait -n 2>/dev/null || true
    RUNNING=$((RUNNING - 1))
  fi
done

for pid in "${PIDS[@]}"; do
  wait "$pid" || true
done

LABEL_WIDTH=10
for label in "${TASK_LABELS[@]}"; do
  if [ "${#label}" -gt "$LABEL_WIDTH" ]; then
    LABEL_WIDTH="${#label}"
  fi
done

TOTAL_TESTS=0
FAIL_COUNT=0
PASS_LINES=()
PASS_LOGS=()
FAIL_LINES=()
FAIL_LOGS=()
for idx in "${!TASK_SPECS[@]}"; do
  label="${TASK_LABELS[$idx]}"
  log="$TMP/${idx}.log"
  rc="$(cat "$TMP/${idx}.rc" 2>/dev/null || echo 1)"
  note="$(cat "$TMP/${idx}.note" 2>/dev/null || true)"
  tests_n="$(extract_test_count "$log")"
  TOTAL_TESTS=$((TOTAL_TESTS + tests_n))
  suffix=""
  [ -n "$note" ] && suffix=" [$note]"

  if [ "$rc" -eq 0 ]; then
    PASS_LINES+=("$(printf "  [PASS] %-${LABEL_WIDTH}s (%s tests)%s" "$label" "$tests_n" "$suffix")")
    PASS_LOGS+=("$log")
  else
    FAIL_LINES+=("$(printf "  [FAIL] %-${LABEL_WIDTH}s (rc=%s, %s tests)%s" "$label" "$rc" "$tests_n" "$suffix")")
    FAIL_LOGS+=("$log")
    FAIL_COUNT=$((FAIL_COUNT + 1))
  fi
done

for i in "${!PASS_LINES[@]}"; do
  printf '%s\n' "${PASS_LINES[$i]}"
  if [ "$VERBOSE" -eq 1 ]; then
    sed 's/^/    | /' "${PASS_LOGS[$i]}"
  fi
done

for i in "${!FAIL_LINES[@]}"; do
  printf '%s\n' "${FAIL_LINES[$i]}"
  sed 's/^/    | /' "${FAIL_LOGS[$i]}"
done

echo "== run_py_tests.sh: total=$TOTAL_TESTS tests across ${#TASK_SPECS[@]} suites, failed=$FAIL_COUNT"
[ "$FAIL_COUNT" -eq 0 ]
