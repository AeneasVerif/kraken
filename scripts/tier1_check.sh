#!/usr/bin/env bash
# Unified Tier-1 Lake workspace build + tiered `audit_axioms --allow-attest-obs` gate.
# Usage: scripts/tier1_check.sh [--suite <core|bv_decide|bao1x|sundance|examples|bench|all>] [--with-oracle] [--with-live-netlist] [--all]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"

SUITES=()
WITH_ORACLE=0
WITH_LIVE_NETLIST=0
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
    --with-oracle)
      WITH_ORACLE=1
      shift
      ;;
    --with-live-netlist)
      WITH_LIVE_NETLIST=1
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
RUN_BAO1X=0
RUN_SUNDANCE=0
RUN_EXAMPLES=0
RUN_BENCH=0
RUN_BV_DECIDE=0
EXTRA_MANIFESTS=()
add_manifest() {
  local mf="$1"
  if [ ! -f "$mf" ]; then
    echo "tier1_check.sh: missing headline manifest: $mf" >&2
    exit 1
  fi
  local existing
  for existing in "${EXTRA_MANIFESTS[@]+"${EXTRA_MANIFESTS[@]}"}"; do
    [ "$existing" = "$mf" ] && return 0
  done
  EXTRA_MANIFESTS+=("$mf")
}

for s in "${SUITES[@]}"; do
  case "$s" in
    core)
      RUN_CORE=1
      ;;
    tier1)
      RUN_CORE=1
      RUN_BAO1X=1
      RUN_SUNDANCE=1
      RUN_EXAMPLES=1
      RUN_BENCH=1
      for opt_m in sundance examples; do
        add_manifest "$ROOT/scripts/headlines.d/tier1/${opt_m}.txt"
      done
      ;;
    sundance)
      RUN_CORE=1
      RUN_SUNDANCE=1
      add_manifest "$ROOT/scripts/headlines.d/tier1/sundance.txt"
      ;;
    examples)
      RUN_CORE=1
      RUN_EXAMPLES=1
      add_manifest "$ROOT/scripts/headlines.d/tier1/examples.txt"
      ;;
    bench)
      RUN_CORE=1
      RUN_BENCH=1
      ;;
    bao1x)
      RUN_CORE=1
      RUN_BAO1X=1
      ;;
    bv_decide|bv_decide_qbe)
      RUN_BV_DECIDE=1
      ;;
    all)
      RUN_CORE=1
      RUN_BAO1X=1
      RUN_SUNDANCE=1
      RUN_EXAMPLES=1
      RUN_BENCH=1
      RUN_BV_DECIDE=1
      for opt_m in sundance examples; do
        add_manifest "$ROOT/scripts/headlines.d/tier1/${opt_m}.txt"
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
  audit_key="$(python3 -B "$ROOT/scripts/_common.py" audit-axioms-key "$ROOT")"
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
  --require-isa --data-proof --purity-ref --purity-spec --modsys

JOBS="${LAKE_JOBS:-${LEAN_NUM_THREADS:-auto}}"
[ "$JOBS" = "auto" ] && JOBS="$(leanqbe_adaptive_jobs 16)"

if [ "$RUN_SUNDANCE" -eq 1 ]; then
  echo "== [tier1] 1b. build C99 sundance-solve worker (tier1/SundanceTactic/native/build.sh, jobs=${JOBS}) =="
  timeout 600 env JOBS="$JOBS" bash "$ROOT/tier1/SundanceTactic/native/build.sh" -j "$JOBS"
fi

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
    NativeExamplesCore
    NativeLrat
  )
  if [ "$HOST_ARCH" = "arm64" ]; then
    TIER1_TARGETS+=(
      Tier1HostArm64
      Tier1QbeCompilerArm64
      Tier1TestArm64
      NativeExamplesArm64
    )
    HOST_MANIFEST="$ROOT/scripts/headlines.d/tier1/tier1_host_arm64.txt"
    if [ "$WITH_ORACLE" -eq 1 ]; then
      TIER1_TARGETS+=(Tier1HostOracleArm64 NativeCecArm64)
      add_manifest "$ROOT/scripts/headlines.d/tier1/tier1_oracle_arm64.txt"
    fi
  else
    TIER1_TARGETS+=(
      Tier1HostX64
      Tier1QbeCompilerX64
      Tier1TestX64
      NativeExamplesX64
    )
    HOST_MANIFEST="$ROOT/scripts/headlines.d/tier1/tier1_host_x64.txt"
    if [ "$WITH_ORACLE" -eq 1 ]; then
      TIER1_TARGETS+=(Tier1HostOracleX64 NativeCecX64)
      add_manifest "$ROOT/scripts/headlines.d/tier1/tier1_oracle_x64.txt"
    fi
  fi
  if [ "$RUN_BAO1X" -eq 1 ]; then
    TIER1_TARGETS+=(
      Bao1xNetlistCore
      Bao1xBioNetlist
      bio_netlist_locate_test
      bio_elab_test
    )
    if [ "$HOST_ARCH" = "x64" ]; then
      TIER1_TARGETS+=(
        Bao1xNetlist
        Bao1xBioModuleCec
        bio_module_cec_test
        bio_mul_arisca_test
      )
      add_manifest "$ROOT/scripts/headlines.d/tier1/bao1x.txt"
      if [ "$WITH_ORACLE" -eq 1 ]; then
        TIER1_TARGETS+=(Bao1xSyntheticCec)
        add_manifest "$ROOT/scripts/headlines.d/tier1/bao1x_oracle_x64.txt"
      fi
      BAO1X_NETLIST_DIR="${BAOCHIP_NETLIST_DIR:-/tmp/bao1x_netlist}"
      if [ "$WITH_LIVE_NETLIST" -eq 1 ]; then
        if [ ! -f "${BAO1X_NETLIST_DIR}/vex-labeled-redacted-clean.v" ]; then
          echo "tier1_check.sh: --with-live-netlist requires ${BAO1X_NETLIST_DIR}/vex-labeled-redacted-clean.v" >&2
          exit 2
        fi
        TIER1_TARGETS+=(Bao1xLiveWholeChip)
      elif [ "$WITH_ORACLE" -eq 1 ] || [ -n "${BAOCHIP_NETLIST_DIR:-}" ]; then
        if [ -f "${BAO1X_NETLIST_DIR}/vex-labeled-redacted-clean.v" ]; then
          TIER1_TARGETS+=(Bao1xLiveWholeChip)
        fi
      fi
      if [ "$WITH_ORACLE" -eq 1 ] || [ "$WITH_LIVE_NETLIST" -eq 1 ] || [ -n "${BAOCHIP_BIO_NETLIST_DIR:-}" ]; then
        BAO1X_BIO_NETLIST_DIR="${BAOCHIP_BIO_NETLIST_DIR:-/tmp/bao1x_bio_netlist}"
        if [ -f "${BAO1X_BIO_NETLIST_DIR}/bio-labeled-redacted.v" ]; then
          TIER1_TARGETS+=(Bao1xBioLiveWholeBlock)
        fi
      fi
    fi
  fi
  if [ "$RUN_SUNDANCE" -eq 1 ]; then
    TIER1_TARGETS+=(
      SundanceTactic
      SundanceTacticTest
      Tier1HostCheckCoreExtX64
      Tier1HostCheckCoreExtArm64
      SundanceTacticNativeTest
    )
    if [ "$HOST_ARCH" = "x64" ]; then
      add_manifest "$ROOT/scripts/headlines.d/tier1/sundance_native_x64.txt"
    fi
  fi
  if [ "$RUN_EXAMPLES" -eq 1 ]; then
    TIER1_TARGETS+=(PolyDenote PolyNorm lz4_pack64_bench)
  fi
  if [ "$RUN_BENCH" -eq 1 ]; then
    TIER1_TARGETS+=(BenchKernel)
    if [ "$HOST_ARCH" = "x64" ]; then
      TIER1_TARGETS+=(Common bench_exec fi_bench field_bench)
    fi
  fi

  BUILD_MEM="32G"
  BUILD_TIMEOUT="1800"
  for _t in "${TIER1_TARGETS[@]}"; do
    if [ "$_t" = "Bao1xLiveWholeChip" ] || [ "$_t" = "Bao1xBioLiveWholeBlock" ]; then
      BUILD_MEM="36G"
      BUILD_TIMEOUT="3600"
      break
    fi
  done
  echo "== [tier1] 2. lake build --wfail (${TIER1_TARGETS[*]}) =="
  (cd "$ROOT/tier1" && run_bounded --mem "$BUILD_MEM" --timeout "$BUILD_TIMEOUT" -- \
    env "LEAN_NUM_THREADS=$JOBS" lake build --wfail "${TIER1_TARGETS[@]}")

  AUDIT_BIN="$(ensure_audit_axioms)"
  AUDIT_TIMEOUT="${AUDIT_TIMEOUT:-1200}"
  echo "== [tier1] 3. audit_axioms --allow-attest-obs (timeout=${AUDIT_TIMEOUT}s) =="
  (cd "$ROOT/tier1" && timeout "$AUDIT_TIMEOUT" lake env "$AUDIT_BIN" --allow-attest-obs \
    "$ROOT/scripts/headlines.d/tier1/tier1_core.txt")
  (cd "$ROOT/tier1" && timeout "$AUDIT_TIMEOUT" lake env "$AUDIT_BIN" --allow-attest-obs \
    "$HOST_MANIFEST")
  for m in "${EXTRA_MANIFESTS[@]+"${EXTRA_MANIFESTS[@]}"}"; do
    (cd "$ROOT/tier1" && timeout "$AUDIT_TIMEOUT" lake env "$AUDIT_BIN" --allow-attest-obs "$m")
  done
  if [ "$RUN_BAO1X" -eq 1 ]; then
    echo "== [tier1] 3b. Bao1x BIO netlist-free unit & verified CEC tests =="
    (cd "$ROOT/tier1" && timeout 120 .lake/build/bin/bio_netlist_locate_test)
    (cd "$ROOT/tier1" && timeout 120 .lake/build/bin/bio_elab_test)
    if [ "$HOST_ARCH" = "x64" ]; then
      (cd "$ROOT/tier1" && timeout 120 .lake/build/bin/bio_module_cec_test)
      (cd "$ROOT/tier1" && timeout 120 .lake/build/bin/bio_mul_arisca_test)
    fi
  fi
fi

if [ "$RUN_SUNDANCE" -eq 1 ]; then
  echo "== [tier1] 4. sundance-solve native/interp parity smoke (tier1/SundanceTactic/native/test.sh) =="
  timeout 600 env JOBS="$JOBS" LEAN_NUM_THREADS="$JOBS" SUNDANCE_PARITY_INTERP="${SUNDANCE_PARITY_INTERP:-0}" \
    bash "$ROOT/tier1/SundanceTactic/native/test.sh"
fi

if [ "$RUN_BV_DECIDE" -eq 1 ]; then
  echo "== [tier1] bv_decide_qbe suite =="
  bash "$ROOT/bv_decide_qbe/scripts/check.sh"
fi

echo "== scripts/tier1_check.sh: ALL PASSED =="
