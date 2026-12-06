#!/usr/bin/env bash
# Unified entry point for Kraken ISA validation:
#   run.sh tier1 x64 | tier1 arm64 | tier2 | all
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

MODE="${1:-all}"
ARCH="${2:-}"

OUT="$(mktemp -d "${TMPDIR:-/tmp}/kisa.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT

run_tier1_x64() {
  echo "=== [kisa] Tier 1: x86-64 (Kraken vs native silicon) ==="
  timeout 900 python3 -B test/kraken_isa/x64/tier1.py --seed 1 --out "$OUT/x64" --vectors 16 --flags 4
  timeout 600 python3 -B test/kraken_isa/x64/branch_files.py --out "$OUT/x64_br"
}

run_tier1_arm64() {
  echo "=== [kisa] Tier 1: AArch64 (Kraken vs qemu-aarch64) ==="
  if [ ! -f test/kraken_isa/arm64/tier1.py ] || [ ! -f test/kraken_isa/arm64/branch_files.py ]; then
    echo "ERROR: test/kraken_isa/arm64/{tier1,branch_files}.py not present yet (W2)." >&2
    return 1
  fi
  timeout 900 python3 -B test/kraken_isa/arm64/tier1.py --seed 1 --out "$OUT/arm64" --vectors 16 --flags 4
  timeout 600 python3 -B test/kraken_isa/arm64/branch_files.py --out "$OUT/arm64_br"
}

run_tier2() {
  echo "=== [kisa] Tier 2: Dual assembler + disassembler + Lean round-trip ==="
  if [ ! -f test/kraken_isa/tier2/asm_xcheck.py ]; then
    echo "ERROR: test/kraken_isa/tier2/asm_xcheck.py not present yet (W3)." >&2
    return 1
  fi
  timeout 600 python3 -B test/kraken_isa/tier2/asm_xcheck.py --out "$OUT/tier2"
  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    local -a kisa_cmd=()
    build_cgroup_cmd kisa_cmd 20G "" leanqbe-builds.slice -- \
      env LEAN_NUM_THREADS=4 \
      lake build --wfail LeanQbeTest.T.KrakenIsaRoundTripX64Test LeanQbeTest.T.KrakenIsaRoundTripArm64Test
    timeout 1800 "${kisa_cmd[@]}"
  else
    echo "SKIP_BUILD=1: skipping lake build KrakenIsaRoundTrip{X64,Arm64}Test"
  fi
}

case "$MODE" in
  tier1)
    case "$ARCH" in
      x64)   run_tier1_x64 ;;
      arm64) run_tier1_arm64 ;;
      *)     echo "Usage: $0 tier1 {x64|arm64}" >&2; exit 2 ;;
    esac
    ;;
  tier2)
    run_tier2
    ;;
  all)
    run_tier1_x64
    run_tier1_arm64
    run_tier2
    ;;
  *)
    echo "Usage: $0 {tier1 <x64|arm64>|tier2|all}" >&2
    exit 2
    ;;
esac
