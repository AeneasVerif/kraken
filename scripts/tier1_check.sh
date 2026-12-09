#!/usr/bin/env bash
# Unified Tier-1 Lake workspace build + tiered `audit_axioms --allow-attest-obs` gate.
# Usage: scripts/tier1_check.sh [--suite <core|bv_decide|bao1x|sundance|examples|bench|all>] [--all]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"

SUITES=()
while [ $# -gt 0 ]; do
  case "$1" in
    --suite)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "tier1_check.sh: --suite requires a value" >&2; exit 2; }
      SUITES+=("$2")
      shift 2
      ;;
    --suite=*)
      SUITES+=("${1#--suite=}")
      shift
      ;;
    --all)
      SUITES+=("all")
      shift
      ;;
    -h|--help)
      sed -n '2,3p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "tier1_check.sh: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [ "${#SUITES[@]}" -eq 0 ]; then
  SUITES=("tier1")
fi

RUN_CORE=0
RUN_BV_DECIDE=0
EXTRA_MANIFESTS=()
for s in "${SUITES[@]}"; do
  case "$s" in
    core|tier1)
      RUN_CORE=1
      for opt_m in bao1x sundance examples; do
        if [ "$s" = "tier1" ] && [ -f "$ROOT/scripts/headlines.d/tier1/${opt_m}.txt" ]; then
          EXTRA_MANIFESTS+=("$ROOT/scripts/headlines.d/tier1/${opt_m}.txt")
        fi
      done
      ;;
    bv_decide|bv_decide_qbe)
      RUN_BV_DECIDE=1
      ;;
    bao1x|sundance|examples|bench)
      RUN_CORE=1
      if [ -f "$ROOT/scripts/headlines.d/tier1/${s}.txt" ]; then
        EXTRA_MANIFESTS+=("$ROOT/scripts/headlines.d/tier1/${s}.txt")
      fi
      ;;
    all)
      RUN_CORE=1
      RUN_BV_DECIDE=1
      for opt_m in bao1x sundance examples; do
        if [ -f "$ROOT/scripts/headlines.d/tier1/${opt_m}.txt" ]; then
          EXTRA_MANIFESTS+=("$ROOT/scripts/headlines.d/tier1/${opt_m}.txt")
        fi
      done
      ;;
    *)
      echo "tier1_check.sh: unknown suite '$s' (expected core|bv_decide|bao1x|sundance|examples|bench|all)" >&2
      exit 2
      ;;
  esac
done

ensure_audit_axioms() {
  local bin=""
  if bin="$(python3 -B "$ROOT/scripts/_common.py" find-audit-axioms "$ROOT" 2>/dev/null)" && [ -n "$bin" ]; then
    printf '%s\n' "$bin"
    return 0
  fi
  local jobs="${LAKE_JOBS:-${LEAN_NUM_THREADS:-4}}"
  [ "$jobs" = "auto" ] && jobs="$(leanqbe_adaptive_jobs 8)"
  (cd "$ROOT" && run_bounded --mem 24G --timeout 900 -- \
    env "LEAN_NUM_THREADS=$jobs" lake build --wfail audit_axioms) >&2
  local local_bin="$ROOT/.lake/build/bin/audit_axioms"
  local audit_key
  audit_key="$(cat "$ROOT/lean-toolchain" "$ROOT/scripts/AuditAxioms.lean" | sha256sum | cut -c1-16)"
  printf '%s\n' "$audit_key" >"$ROOT/.lake/build/bin/audit_axioms.key" 2>/dev/null || true
  local cache_dir="${AUDIT_AXIOMS_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe}"
  if mkdir -p "$cache_dir" 2>/dev/null; then
    cp -f "$local_bin" "$cache_dir/audit_axioms-${audit_key}.tmp.$$" 2>/dev/null \
      && chmod +x "$cache_dir/audit_axioms-${audit_key}.tmp.$$" 2>/dev/null \
      && mv -f "$cache_dir/audit_axioms-${audit_key}.tmp.$$" "$cache_dir/audit_axioms-${audit_key}" 2>/dev/null \
      || rm -f "$cache_dir/audit_axioms-${audit_key}.tmp.$$" 2>/dev/null || true
  fi
  printf '%s\n' "$local_bin"
}

echo "== [tier1] 1. static forbidden-token scan & firewall [J1] =="
timeout 60 python3 -B "$ROOT/scripts/lean_imports.py" scan-forbidden --dir tier1 "$ROOT"
timeout 60 python3 -B "$ROOT/scripts/check_firewall.py" --root "$ROOT" \
  --require-isa --data-proof --purity-ref --modsys

if [ "$RUN_CORE" -eq 1 ]; then
  HOST_ARCH="x64"
  case "$(uname -m)" in
    aarch64|arm64) HOST_ARCH="arm64" ;;
  esac
  TIER1_TARGETS=(
    Tier1PostKit
    Tier1Host
    Tier1HostNone
    Tier1QbeCompiler
    Tier1QbeCompilerNone
    Tier1Test
  )
  if [ "$HOST_ARCH" = "arm64" ]; then
    TIER1_TARGETS+=(Tier1HostArm64 Tier1QbeCompilerArm64 Tier1TestArm64)
    HOST_MANIFEST="$ROOT/scripts/headlines.d/tier1/tier1_host_arm64.txt"
  else
    TIER1_TARGETS+=(Tier1HostX64 Tier1QbeCompilerX64 Tier1TestX64)
    HOST_MANIFEST="$ROOT/scripts/headlines.d/tier1/tier1_host_x64.txt"
  fi
  JOBS="${LAKE_JOBS:-${LEAN_NUM_THREADS:-auto}}"
  [ "$JOBS" = "auto" ] && JOBS="$(leanqbe_adaptive_jobs 16)"
  echo "== [tier1] 2. lake build --wfail (${TIER1_TARGETS[*]}) =="
  (cd "$ROOT/tier1" && run_bounded --mem 32G --timeout 1800 -- \
    env "LEAN_NUM_THREADS=$JOBS" lake build --wfail "${TIER1_TARGETS[@]}")

  AUDIT_BIN="$(ensure_audit_axioms)"
  echo "== [tier1] 3. audit_axioms --allow-attest-obs =="
  (cd "$ROOT/tier1" && timeout 300 lake env "$AUDIT_BIN" --allow-attest-obs \
    "$ROOT/scripts/headlines.d/tier1/tier1_core.txt")
  (cd "$ROOT/tier1" && timeout 300 lake env "$AUDIT_BIN" --allow-attest-obs \
    "$HOST_MANIFEST")
  for m in "${EXTRA_MANIFESTS[@]+"${EXTRA_MANIFESTS[@]}"}"; do
    (cd "$ROOT/tier1" && timeout 300 lake env "$AUDIT_BIN" --allow-attest-obs "$m")
  done
fi

if [ "$RUN_BV_DECIDE" -eq 1 ]; then
  echo "== [tier1] bv_decide_qbe suite =="
  bash "$ROOT/bv_decide_qbe/scripts/check.sh"
fi

echo "== scripts/tier1_check.sh: ALL PASSED =="
