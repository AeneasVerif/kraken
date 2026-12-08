#!/usr/bin/env bash
# Leak-proof bare-metal dual-arch DevRez benchmark harness for Sundance (SUN-ROAD-9).
# Sources `scripts/perf/bench_util.sh` for static ELF64 verification (`0` `PT_INTERP`)
# and 4-layer DevRez lease / SmartNIC (`DIORITE_ACC` / `0xd0c`) guards.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
# shellcheck source=scripts/perf/bench_util.sh
source "$ROOT/scripts/perf/bench_util.sh"
DEVREZ_RES_BIN="${SUNDANCE_DEVREZ_RES_BIN:-$DEVREZ_RES_BIN}"
DEVREZ_NE_BIN="${SUNDANCE_DEVREZ_NE_BIN:-$DEVREZ_NE_BIN}"

usage() {
  cat <<EOF
usage:
  $0 --verify-bins-only <x86_64|aarch64> <bins_dir>
  $0 [--tier dev|micro|smoke|heldout] [--arch x86_64|aarch64|both | --dual-arch]
     [--bundle-dir <dir>] [--out-dir <dir>] [--jobs <N>] [--reps <R>]
     [--timeout <sec>] [--mem-mb <MB>] [--work-mb <MB>]
     [--pool <pool>] [--duration <dur<=1h>] [--local-only]
  $0 <x86_64|aarch64> <bundle_dir> <out_dir>
EOF
}

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  usage
  exit 0
fi

if [[ "${1:-}" == "--verify-bins-only" ]]; then
  shift
  ARCH="${1:?usage: $0 --verify-bins-only <x86_64|aarch64> <bins_dir>}"
  BINS_DIR="${2:?missing bins_dir}"
  case "$ARCH" in
    x86_64|aarch64) ;;
    *) echo "ERROR: unsupported ARCH='$ARCH' (expected x86_64 or aarch64)" >&2; exit 2 ;;
  esac
  bench_verify_static_elf_dir "$ARCH" "$BINS_DIR"
  exit 0
fi

TIER="${TIER:-dev}"
ARCH_SPEC=""
BUNDLE_DIR=""
OUT_DIR=""
JOBS="${JOBS:-}"
REPS="${REPS:-1}"
TIMEOUT_S="${TIMEOUT_S:-}"
MEM_MB="${MEM_MB:-4096}"
WORK_MB="${WORK_MB:-64}"
POOL="${POOL:-kernel-development}"
DURATION="${DURATION:-1h}"
LOCAL_ONLY=0
DUAL_CHECK=0

if [[ $# -ge 3 && "${1:-}" != -* ]]; then
  ARCH_SPEC="$1"
  BUNDLE_DIR="$2"
  OUT_DIR="$3"
  shift 3
fi

while [[ $# -gt 0 ]]; do
  case "$1" in
    --tier) TIER="${2:?missing --tier value}"; shift 2 ;;
    --arch) ARCH_SPEC="${2:?missing --arch value}"; shift 2 ;;
    --dual-arch) ARCH_SPEC="both"; shift ;;
    --bundle-dir) BUNDLE_DIR="${2:?missing --bundle-dir value}"; shift 2 ;;
    --out-dir) OUT_DIR="${2:?missing --out-dir value}"; shift 2 ;;
    --jobs|-j) JOBS="${2:?missing --jobs value}"; shift 2 ;;
    --reps) REPS="${2:?missing --reps value}"; shift 2 ;;
    --timeout) TIMEOUT_S="${2:?missing --timeout value}"; shift 2 ;;
    --mem-mb) MEM_MB="${2:?missing --mem-mb value}"; shift 2 ;;
    --work-mb) WORK_MB="${2:?missing --work-mb value}"; shift 2 ;;
    --pool) POOL="${2:?missing --pool value}"; shift 2 ;;
    --duration) DURATION="${2:?missing --duration value}"; shift 2 ;;
    --local-only) LOCAL_ONLY=1; shift ;;
    --dual-check) DUAL_CHECK=1; shift ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

[[ -n "$ARCH_SPEC" ]] || ARCH_SPEC="x86_64"
case "$TIER" in
  dev|micro|smoke) [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="5" ;;
  heldout) [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="30" ;;
  *) echo "ERROR: unsupported --tier '$TIER' (expected dev|micro|smoke|heldout)" >&2; exit 2 ;;
esac

python3 -B - "$ROOT/scripts/perf" "$DURATION" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
from bench_util import MAX_DURATION_SECONDS, parse_duration_seconds
secs = parse_duration_seconds(sys.argv[2])
if secs <= 0 or secs > MAX_DURATION_SECONDS:
    raise SystemExit(f"ERROR: refusing DevRez --duration '{sys.argv[2]}' ({secs}s > {MAX_DURATION_SECONDS}s 1h cap)")
PY

case "$ARCH_SPEC" in
  x86_64|x64|amd64) ARCHES=("x86_64") ;;
  aarch64|arm64) ARCHES=("aarch64") ;;
  both|all) ARCHES=("x86_64" "aarch64") ;;
  *) echo "ERROR: unsupported --arch '$ARCH_SPEC' (expected x86_64|aarch64|both)" >&2; exit 2 ;;
esac

STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
GIT_SHA="$(git -C "$ROOT" rev-parse --short=9 HEAD 2>/dev/null || echo unknown)"
if [[ -z "$OUT_DIR" ]]; then
  OUT_DIR="/tmp/sundance_devrez_${TIER}_${STAMP}"
fi
mkdir -p "$OUT_DIR"

resolve_arch_bundle() {
  local arch="$1"
  local short="x64"
  [[ "$arch" == "aarch64" ]] && short="arm64"
  if [[ -n "$BUNDLE_DIR" ]]; then
    if [[ -d "$BUNDLE_DIR/bin" && "${#ARCHES[@]}" -eq 1 ]]; then
      printf '%s\n' "$BUNDLE_DIR"
      return 0
    elif [[ -d "$BUNDLE_DIR/$arch/bin" ]]; then
      printf '%s\n' "$BUNDLE_DIR/$arch"
      return 0
    elif [[ -d "$BUNDLE_DIR/$short/bin" ]]; then
      printf '%s\n' "$BUNDLE_DIR/$short"
      return 0
    fi
  fi
  local default_dir="/tmp/sundance_stage_${short}"
  if [[ ! -x "$default_dir/bin/remote_sundance_runner" || ! -f "$default_dir/instances.tsv" ]]; then
    echo "== Staging static ELF64 Sundance bundle for $arch ($TIER) -> $default_dir ==" >&2
    python3 -B "$ROOT/scripts/perf/stage_sundance_static.py" \
      --arch "$arch" --tier "$TIER" --out-dir "$default_dir" >&2
  fi
  printf '%s\n' "$default_dir"
}

run_one_arch() {
  local arch="$1"
  local arch_bundle arch_out arch_jobs run_id
  arch_bundle="$(resolve_arch_bundle "$arch")"
  arch_out="$OUT_DIR/$arch"
  mkdir -p "$arch_out"
  run_id="${STAMP}_${GIT_SHA}_${arch}"

  if [[ -n "$JOBS" ]]; then
    arch_jobs="$JOBS"
  elif [[ "$TIER" == "heldout" ]]; then
    if [[ "$arch" == "aarch64" ]]; then arch_jobs=48; else arch_jobs=64; fi
  else
    arch_jobs=1
  fi

  # Layer 1a: Verify every staged binary in bundle/bin is static ELF64 with 0 PT_INTERP.
  bench_verify_static_elf_dir "$arch" "$arch_bundle/bin"
  [[ -x "$arch_bundle/bin/remote_sundance_runner" ]] || {
    echo "ERROR: missing static $arch_bundle/bin/remote_sundance_runner" >&2
    exit 4
  }
  [[ -f "$arch_bundle/instances.tsv" && -f "$arch_bundle/lanes.tsv" ]] || {
    echo "ERROR: missing instances.tsv or lanes.tsv in $arch_bundle" >&2
    exit 4
  }

  local extra_flags=()
  [[ "$DUAL_CHECK" -eq 1 ]] && extra_flags+=(--dual-check)

  if [[ "$LOCAL_ONLY" -eq 1 ]]; then
    if [[ "$arch" != "$(uname -m)" ]]; then
      echo "ERROR: --local-only cannot execute $arch binaries on $(uname -m) host" >&2
      exit 2
    fi
    "$arch_bundle/bin/remote_sundance_runner" \
      --bundle-dir "$arch_bundle" \
      --instances "$arch_bundle/instances.tsv" \
      --lanes "$arch_bundle/lanes.tsv" \
      --out "$arch_out/results.jsonl" \
      --run-id "$run_id" --git-sha "$GIT_SHA" --arch "$arch" --suite-tier "$TIER" \
      --jobs "$arch_jobs" --reps "$REPS" --timeout "$TIMEOUT_S" \
      --mem-mb "$MEM_MB" --work-mb "$WORK_MB" --check-cert "${extra_flags[@]}" \
      2>&1 | tee "$arch_out/bench_stdout.log"
    echo "LOCAL_OK: $arch_out/results.jsonl ($(wc -l < "$arch_out/results.jsonl") rows)"
    return 0
  fi

  # Run DevRez lifecycle in an isolated subshell so `trap cleanup EXIT` releases the lease
  # immediately after this architecture finishes (never holding two leases across --dual-arch).
  (
    set -euo pipefail
    devrez_ensure_prodssh

    PRE_JSON="$(timeout 20 "$DEVREZ_RES_BIN" --agent list --json)"
    echo "PRE_AUDIT: $PRE_JSON"
    if [[ -z "${EXISTING_LEASE_ID:-}" ]]; then
      python3 -B "$BENCH_UTIL_PY" assert-zero-leases --stage PRE_AUDIT <<<"$PRE_JSON"
    fi

    LEASE_ID=""
    COMPUTE_FQDN=""
    REMOTE_DIR="/export/hda3/tmp/leanqbe_sundance_${arch}_${STAMP}_$$"

    cleanup() {
      local rc=$?
      trap - EXIT INT TERM HUP QUIT
      local audit_out post_json
      audit_out="$(devrez_release_and_post_audit "$LEASE_ID" "$COMPUTE_FQDN" "$REMOTE_DIR")"
      printf '%s\n' "$audit_out"
      post_json="$(sed -n 's/^POST_AUDIT: //p' <<<"$audit_out" | tail -n 1)"
      if [[ -z "${EXISTING_LEASE_ID:-}" && -n "$post_json" ]]; then
        python3 -B "$BENCH_UTIL_PY" assert-zero-leases --stage POST_AUDIT <<<"$post_json" || rc=7
      fi
      exit "$rc"
    }
    trap cleanup EXIT INT TERM HUP QUIT

    # Layer 2 & 3: Bounded <= 1h lease + SmartNIC (`DIORITE_ACC` / `0xd0c`) guard.
    if [[ -n "${EXISTING_LEASE_ID:-}" && -n "${EXISTING_BASE_HOST:-}" ]]; then
      LEASE_ID="$EXISTING_LEASE_ID"
      BASE_HOST="$EXISTING_BASE_HOST"
      echo "REUSING_EXISTING: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"
    else
      IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
        devrez_acquire_lease "$arch" "LeanQbe Sundance ${TIER} ${arch} bare-metal benchmark" "$POOL" "$DURATION"
      )
    fi
    if [[ -z "$LEASE_ID" || -z "$BASE_HOST" ]]; then
      echo "ERROR: failed to parse LEASE_ID or BASE_HOST" >&2
      exit 5
    fi
    echo "ACQUIRED: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"

    COMPUTE_FQDN="$(devrez_resolve_and_verify_host "$BASE_HOST" "$arch" "$arch_out")"
    echo "RESOLVED COMPUTE_FQDN=$COMPUTE_FQDN"
    head -n 25 "$arch_out/host_meta.txt" || true

    ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
      "mkdir -p '${REMOTE_DIR}' && \
       (container.py run --memlimit=unlimited -r 1000 --overwrite bench -- ls >/dev/null 2>&1 || true)"

    tar -C "$arch_bundle" -cf - . | gzip -1 | \
      ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}'"
    ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "chmod +x '${REMOTE_DIR}/bin'/*"

    local dual_arg=""
    [[ "$DUAL_CHECK" -eq 1 ]] && dual_arg="--dual-check"

    ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
      set -euo pipefail
      RUNNER_CMD=(
        '${REMOTE_DIR}/bin/remote_sundance_runner'
        --bundle-dir '${REMOTE_DIR}'
        --instances '${REMOTE_DIR}/instances.tsv'
        --lanes '${REMOTE_DIR}/lanes.tsv'
        --out '${REMOTE_DIR}/results.jsonl'
        --run-id '${run_id}'
        --git-sha '${GIT_SHA}'
        --arch '${arch}'
        --suite-tier '${TIER}'
        --jobs '${arch_jobs}'
        --reps '${REPS}'
        --timeout '${TIMEOUT_S}'
        --mem-mb '${MEM_MB}'
        --work-mb '${WORK_MB}'
        --check-cert ${dual_arg}
      )
      if command -v gcontain >/dev/null 2>&1 && gcontain run /bench -- /bin/true >/dev/null 2>&1; then
        gcontain run /bench -- \"\${RUNNER_CMD[@]}\"
      else
        \"\${RUNNER_CMD[@]}\"
      fi
    " 2>&1 | tee "$arch_out/bench_stdout.log"

    scp "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/results.jsonl" "$arch_out/results.jsonl"
    echo "RETRIEVED: $arch_out/results.jsonl ($(wc -l < "$arch_out/results.jsonl") rows, $(wc -c < "$arch_out/results.jsonl") bytes)"
  )
}

for a in "${ARCHES[@]}"; do
  run_one_arch "$a"
done
