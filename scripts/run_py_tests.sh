#!/usr/bin/env bash
# Fast zero-Lake Python unittest runner for LeanQbe dark and tooling test suites.
#
# Suites (99 tests without optional matplotlib):
#   perf       scripts/perf (test_*.py)                   -- dark PR-CLEAN-5 suite
#   cec        tools/cec (test_*.py)                      -- dark PR-CLEAN-5 suite
#   bv_decide  bv_decide_qbe/scripts (test_*.py)          -- bv_decide tactic harness tests
#   firewall   scripts/firewall (test_*.py)               -- module-system firewall tests
#   kissat     bench/kissat (test_extract_c0_direct.py;   -- C0/plot checks
#              plus test_plot_dual_arch_survival.py when matplotlib is installed)
#   fi_v6      scripts/tests (test_*.py)                  -- FastInterp V6 & C shim tests
#
# Note: scripts/test_*.py is intentionally omitted here; scripts/check.sh runs it directly.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
JOBS="${PY_TEST_JOBS:-4}"
DARK_ONLY=0
REQUIRE_MPL=0
VERBOSE=0
WERROR=0
LIST_ONLY=0
SELECTED_SUITES=()

ALL_SUITES=(perf cec bv_decide firewall kissat fi_v6)
DARK_SUITES=(perf cec)

usage() {
  cat <<'EOF'
Usage: scripts/run_py_tests.sh [options]

Options:
  --dark-only            Run only the PR-CLEAN-5 dark suites (perf, cec)
  --suite <name>         Run a specific suite (repeatable: perf, cec, bv_decide,
                         firewall, kissat, fi_v6)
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
    perf|cec|bv_decide|firewall|kissat|fi_v6) ;;
    *)
      echo "run_py_tests.sh: unknown suite '$s' (valid: ${ALL_SUITES[*]})" >&2
      exit 2
      ;;
  esac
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
  local sec="$1"
  local dir="$2"
  local pat="$3"
  timeout "$sec" env PYTHONDONTWRITEBYTECODE=1 \
    python3 "${PY_FLAGS[@]}" -m unittest discover \
    "${UNITTEST_ARGS[@]}" -s "$dir" -p "$pat"
}

run_one_suite() {
  local suite="$1"
  local log="$TMP/${suite}.log"
  local rc_file="$TMP/${suite}.rc"
  local note_file="$TMP/${suite}.note"
  local rc=0
  local note=""

  {
    case "$suite" in
      perf)
        run_unittest_dir 180 "$ROOT/scripts/perf" 'test_*.py'
        ;;
      cec)
        run_unittest_dir 180 "$ROOT/tools/cec" 'test_*.py'
        ;;
      bv_decide)
        run_unittest_dir 60 "$ROOT/bv_decide_qbe/scripts" 'test_*.py'
        ;;
      firewall)
        run_unittest_dir 60 "$ROOT/scripts/firewall" 'test_*.py'
        ;;
      fi_v6)
        run_unittest_dir 180 "$ROOT/scripts/tests" 'test_*.py'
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
          run_unittest_dir 180 "$ROOT/bench/kissat" 'test_extract_c0_direct.py'
        fi
        ;;
    esac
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

echo "== run_py_tests.sh: ${#SUITES[@]} suites (jobs=$JOBS, matplotlib=$HAS_MPL)"

PIDS=()
RUNNING=0
for suite in "${SUITES[@]}"; do
  run_one_suite "$suite" &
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

TOTAL_TESTS=0
FAIL_COUNT=0
for suite in "${SUITES[@]}"; do
  log="$TMP/${suite}.log"
  rc="$(cat "$TMP/${suite}.rc" 2>/dev/null || echo 1)"
  note="$(cat "$TMP/${suite}.note" 2>/dev/null || true)"
  tests_n="$(extract_test_count "$log")"
  TOTAL_TESTS=$((TOTAL_TESTS + tests_n))
  suffix=""
  [ -n "$note" ] && suffix=" [$note]"

  if [ "$rc" -eq 0 ]; then
    printf "  [PASS] %-10s (%s tests)%s\n" "$suite" "$tests_n" "$suffix"
    if [ "$VERBOSE" -eq 1 ]; then
      sed 's/^/    | /' "$log"
    fi
  else
    printf "  [FAIL] %-10s (rc=%s, %s tests)%s\n" "$suite" "$rc" "$tests_n" "$suffix"
    sed 's/^/    | /' "$log"
    FAIL_COUNT=$((FAIL_COUNT + 1))
  fi
done

echo "== run_py_tests.sh: total=$TOTAL_TESTS tests across ${#SUITES[@]} suites, failed=$FAIL_COUNT"
[ "$FAIL_COUNT" -eq 0 ]
