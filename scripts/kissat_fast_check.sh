#!/usr/bin/env bash
# Fast non-kernel dual-arch Kissat preflight gate (~0.2s warm, ~43s cold after edit).
# Usage: scripts/kissat_fast_check.sh [--arch x64|arm64|both] [--smoke] [--no-canary]
#                                      [--canary-leaf <Leaf>] [--jobs <N>] [--timeout <sec>]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

ARCH="both"
SMOKE=0
NO_CANARY=0
CANARY_LEAF="Arena"
JOBS=4
TIMEOUT_SEC=300
TMP_DIR=""

cleanup() {
  if [ -n "$TMP_DIR" ] && [ -d "$TMP_DIR" ]; then
    rm -rf "$TMP_DIR"
  fi
}
trap cleanup EXIT INT TERM

usage() {
  cat <<'EOF'
Usage: scripts/kissat_fast_check.sh [options]
  --arch <x64|arm64|both>   Target architecture(s) to check (default: both)
  --smoke                   Emit x64 .s to /tmp, link kissat_cli, run SAT/UNSAT smoke checks
  --no-canary               Skip the 1-leaf dual-arch Build kernel-visibility canary
  --canary-leaf <Leaf>      Kissat Build leaf for visibility canary (default: Arena; e.g. Limits,
                            Float64; note Float64 is >300s uncached whereas Arena is ~10s cold)
  --jobs <N>                LEAN_NUM_THREADS worker count (default: 4)
  --timeout <sec>           Per-step timeout in seconds (default: 300)
  -h, --help                Show this help
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --arch)
      [ $# -ge 2 ] || { echo "ERROR: --arch requires a value" >&2; exit 2; }
      ARCH="$2"
      shift 2
      ;;
    --smoke)
      SMOKE=1
      shift
      ;;
    --no-canary)
      NO_CANARY=1
      shift
      ;;
    --canary-leaf)
      [ $# -ge 2 ] || { echo "ERROR: --canary-leaf requires a value" >&2; exit 2; }
      CANARY_LEAF="$2"
      shift 2
      ;;
    --jobs)
      [ $# -ge 2 ] || { echo "ERROR: --jobs requires a value" >&2; exit 2; }
      JOBS="$2"
      shift 2
      ;;
    --timeout)
      [ $# -ge 2 ] || { echo "ERROR: --timeout requires a value" >&2; exit 2; }
      TIMEOUT_SEC="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

case "$ARCH" in
  x64|arm64|both) ;;
  *)
    echo "ERROR: invalid --arch '$ARCH' (expected x64, arm64, or both)" >&2
    exit 2
    ;;
esac

if ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "ERROR: invalid --jobs '$JOBS' (expected positive integer)" >&2
  exit 2
fi
if ! [[ "$TIMEOUT_SEC" =~ ^[1-9][0-9]*$ ]]; then
  echo "ERROR: invalid --timeout '$TIMEOUT_SEC' (expected positive integer)" >&2
  exit 2
fi
if [ "$SMOKE" -eq 1 ] && [ "$ARCH" = "arm64" ]; then
  echo "ERROR: --smoke emits x86-64 assembly and requires --arch x64 or both" >&2
  exit 2
fi

now_ns() {
  date +%s%N
}

fmt_elapsed() {
  local start_ns="$1"
  local end_ns="$2"
  awk -v s="$start_ns" -v e="$end_ns" 'BEGIN { printf "%.2fs", (e - s) / 1e9 }'
}

run_bounded() {
  if command -v systemd-run >/dev/null 2>&1; then
    timeout "$TIMEOUT_SEC" systemd-run --user --scope \
      --slice=leanqbe-builds.slice -p MemoryMax=20G -p OOMPolicy=kill \
      env "LEAN_NUM_THREADS=$JOBS" "$@"
  else
    timeout "$TIMEOUT_SEC" env "LEAN_NUM_THREADS=$JOBS" "$@"
  fi
}

TOTAL_T0="$(now_ns)"

FAST_TARGETS=()
if [ "$ARCH" = "x64" ] || [ "$ARCH" = "both" ]; then
  FAST_TARGETS+=(LeanQbeTest.T.KissatFastCheckX64)
fi
if [ "$ARCH" = "arm64" ] || [ "$ARCH" = "both" ]; then
  FAST_TARGETS+=(LeanQbeTest.T.KissatFastCheckArm64)
fi
if [ "$SMOKE" -eq 1 ]; then
  FAST_TARGETS+=(LeanQbe.T.Amd64.PrintATTAlign)
fi

echo "== kissat_fast_check: 1. fast non-kernel build (${ARCH}, jobs=${JOBS}) =="
STEP1_T0="$(now_ns)"
run_bounded lake build --wfail "${FAST_TARGETS[@]}"
STEP1_T1="$(now_ns)"
echo "step 1 elapsed: $(fmt_elapsed "$STEP1_T0" "$STEP1_T1")"

if [ "$SMOKE" -eq 1 ]; then
  echo "== kissat_fast_check: 2. x64 asm emit + clang link + SAT/UNSAT smoke =="
  STEP2_T0="$(now_ns)"
  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/kissat-fast-check.XXXXXX")"
  run_bounded lake env lean --run scripts/KissatEmitSmokeX64.lean \
    --jobs "$JOBS" "$TMP_DIR/kissat.s"
  timeout 60 clang -std=c99 -O2 -Wall -Wextra -Werror -no-pie \
    -Ibench/kissat -Itest \
    bench/kissat/kissat_cli.c "$TMP_DIR/kissat.s" -o "$TMP_DIR/kissat_cli"

  cat > "$TMP_DIR/sat.cnf" <<'EOF'
p cnf 2 2
1 2 0
-1 2 0
EOF
  cat > "$TMP_DIR/unsat.cnf" <<'EOF'
p cnf 1 2
1 0
-1 0
EOF

  sat_rc=0
  timeout 15 "$TMP_DIR/kissat_cli" "$TMP_DIR/sat.cnf" >/dev/null || sat_rc=$?
  if [ "$sat_rc" -ne 10 ]; then
    echo "ERROR: smoke SAT check returned rc=$sat_rc (expected 10)" >&2
    exit 1
  fi

  unsat_rc=0
  timeout 15 "$TMP_DIR/kissat_cli" "$TMP_DIR/unsat.cnf" >/dev/null || unsat_rc=$?
  if [ "$unsat_rc" -ne 20 ]; then
    echo "ERROR: smoke UNSAT check returned rc=$unsat_rc (expected 20)" >&2
    exit 1
  fi
  STEP2_T1="$(now_ns)"
  echo "smoke check: SAT rc=10, UNSAT rc=20 OK ($(fmt_elapsed "$STEP2_T0" "$STEP2_T1"))"
fi

if [ "$NO_CANARY" -eq 0 ]; then
  CANARY_TARGETS=()
  if [ "$ARCH" = "x64" ] || [ "$ARCH" = "both" ]; then
    CANARY_TARGETS+=("LeanQbe.T.Examples.Kissat.Build.Amd64.${CANARY_LEAF}")
  fi
  if [ "$ARCH" = "arm64" ] || [ "$ARCH" = "both" ]; then
    CANARY_TARGETS+=("LeanQbe.T.Examples.Kissat.Build.Arm64.${CANARY_LEAF}")
  fi
  echo "== kissat_fast_check: 3. kernel visibility canary (${CANARY_TARGETS[*]}) =="
  STEP3_T0="$(now_ns)"
  run_bounded lake build --wfail "${CANARY_TARGETS[@]}"
  STEP3_T1="$(now_ns)"
  echo "step 3 elapsed: $(fmt_elapsed "$STEP3_T0" "$STEP3_T1")"
fi

TOTAL_T1="$(now_ns)"
TOTAL_ELAPSED="$(fmt_elapsed "$TOTAL_T0" "$TOTAL_T1")"
CANARY_STATE="$((1 - NO_CANARY)):${CANARY_LEAF}"
echo "== kissat_fast_check: ALL PASSED" \
  "(arch=${ARCH}, smoke=${SMOKE}, canary=${CANARY_STATE}, total=${TOTAL_ELAPSED}) =="
