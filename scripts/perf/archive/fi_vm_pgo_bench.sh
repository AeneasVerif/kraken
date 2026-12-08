#!/usr/bin/env bash
set -euo pipefail

# Generic Pack64VM Clang dispatch-flag & multi-suite PGO sweep wrapper.
# Wraps scripts/perf/fi_clang_flag_sweep.py with convenient CLI defaults.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../.." && pwd)"
PY_SWEEP="${SCRIPT_DIR}/fi_clang_flag_sweep.py"

MODE="full"
BUILD_DIR=""
OUT_DIR="/tmp/fi6_sweep"
JSON_OUT=""
CC_BIN=""
TRIAGE_REPS=""
TRIAGE_ROUNDS=""
FULL_REPS=""
FULL_ROUNDS=""
CPU_PIN=""
JOBS=""
SKIP_C=0

usage() {
  cat <<'EOF'
Usage: scripts/perf/fi_vm_pgo_bench.sh [options]

Options:
  --mode <compile-only|triage|full>  Run compile check, Stage-1 triage, or full 8-suite+18-CNF eval (default: full)
  --build-dir <dir>                  Prebuilt .lake/build containing fastinterp_bench.rsp & Pack64VM.c
  --out-dir <dir>                    Scratch output directory outside repo (default: /tmp/fi6_sweep)
  --json-out <path>                  Output JSON path (default: <out-dir>/results.json)
  --cc <clang>                       Clang wrapper / compiler for C0 drivers & linking
  --reps <R>                         Shortcut sets full-reps (and triage-reps if unset)
  --rounds <N>                       Shortcut sets full-rounds (and triage-rounds if unset)
  --triage-reps <R>                  FastInterp --reps per Stage-1 invocation (default: 3)
  --triage-rounds <N>                Interleaved Stage-1 rounds (default: 3)
  --full-reps <R>                    FastInterp & native C --reps per Stage-2 invocation (default: 5)
  --full-rounds <N>                  Interleaved Stage-2 rounds (default: 3)
  --cpu <id>                         Force pin to a fixed logical CPU instead of idle-core auto-pick
  --jobs <N>                         Parallel variant compile workers (default: 2)
  --skip-c                           Skip native C (-O3) baseline build & parity comparison
  -h, --help                         Show this help text
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mode)          MODE="$2"; shift 2 ;;
    --build-dir)     BUILD_DIR="$2"; shift 2 ;;
    --out-dir)       OUT_DIR="$2"; shift 2 ;;
    --json-out)      JSON_OUT="$2"; shift 2 ;;
    --cc)            CC_BIN="$2"; shift 2 ;;
    --reps)          FULL_REPS="$2"; TRIAGE_REPS="${TRIAGE_REPS:-$2}"; shift 2 ;;
    --rounds)        FULL_ROUNDS="$2"; TRIAGE_ROUNDS="${TRIAGE_ROUNDS:-$2}"; shift 2 ;;
    --triage-reps)   TRIAGE_REPS="$2"; shift 2 ;;
    --triage-rounds) TRIAGE_ROUNDS="$2"; shift 2 ;;
    --full-reps)     FULL_REPS="$2"; shift 2 ;;
    --full-rounds)   FULL_ROUNDS="$2"; shift 2 ;;
    --cpu)           CPU_PIN="$2"; shift 2 ;;
    --jobs)          JOBS="$2"; shift 2 ;;
    --skip-c)        SKIP_C=1; shift ;;
    -h|--help)       usage; exit 0 ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [[ -z "${JSON_OUT}" ]]; then
  JSON_OUT="${OUT_DIR}/results.json"
fi

ARGS=(
  --root "${REPO_ROOT}"
  --out-dir "${OUT_DIR}"
  --json-out "${JSON_OUT}"
  --mode "${MODE}"
)
[[ -n "${BUILD_DIR}" ]]     && ARGS+=(--build-dir "${BUILD_DIR}")
[[ -n "${CC_BIN}" ]]        && ARGS+=(--cc "${CC_BIN}")
[[ -n "${TRIAGE_REPS}" ]]   && ARGS+=(--triage-reps "${TRIAGE_REPS}")
[[ -n "${TRIAGE_ROUNDS}" ]] && ARGS+=(--triage-rounds "${TRIAGE_ROUNDS}")
[[ -n "${FULL_REPS}" ]]     && ARGS+=(--full-reps "${FULL_REPS}")
[[ -n "${FULL_ROUNDS}" ]]   && ARGS+=(--full-rounds "${FULL_ROUNDS}")
[[ -n "${CPU_PIN}" ]]       && ARGS+=(--cpu "${CPU_PIN}")
[[ -n "${JOBS}" ]]          && ARGS+=(--jobs "${JOBS}")
[[ "${SKIP_C}" -eq 1 ]]     && ARGS+=(--skip-c)

exec python3 -B "${PY_SWEEP}" "${ARGS[@]}"
