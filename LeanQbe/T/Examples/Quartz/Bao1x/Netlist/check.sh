#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

CACHE_DIR="${LAKE_CACHE_DIR:-$HOME/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-11-08/lake/cache}"
THREADS="${LEAN_NUM_THREADS:-4}"

run_lake() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
      -p MemoryMax=24G -p MemorySwapMax=4G \
      env LEAN_NUM_THREADS="$THREADS" LAKE_CACHE_DIR="$CACHE_DIR" lake "$@"
  else
    env LEAN_NUM_THREADS="$THREADS" LAKE_CACHE_DIR="$CACHE_DIR" lake "$@"
  fi
}

echo "== bao1x_netlist: 1. Self-contained CI build (TCB + Sha256 + WrapperAudit + QuartzWordCerts + Core + Arisca + Synthetic + Layer4 + Align + WholeAttest) =="
run_lake build StdCells51 StdCellsSeq CellLibAudit JitCecCore AriscaMulBridge Sha256Attest WrapperAudit QuartzWordCerts SyntheticCec WholeChipAlign WholeAttest Layer4Bridge Layer4ComposeTest

NETLIST_DIR="${BAOCHIP_NETLIST_DIR:-/tmp/bao1x_netlist}"
if [ -f "${NETLIST_DIR}/vex-redacted-clean.v" ]; then
  echo "== bao1x_netlist: 2. Live-silicon whole-chip Baochip-1x theorem (LiveWholeChip) =="
  BAOCHIP_NETLIST_DIR="$NETLIST_DIR" run_lake build LiveWholeChip
else
  echo "== bao1x_netlist: 2. Skipping LiveWholeChip (set BAOCHIP_NETLIST_DIR to vex-redacted-clean.v dir) =="
fi
