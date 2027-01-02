#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
LEAN4EXPORT="${LEAN4EXPORT:-/tmp/lean4export/.lake/build/bin/lean4export}"

if [ ! -x "${LEAN4EXPORT}" ]; then
  echo "error: lean4export binary not found at ${LEAN4EXPORT}" >&2
  echo "Build https://github.com/leanprover/lean4export with the repo's lean-toolchain" >&2
  echo "and set LEAN4EXPORT=/path/to/lean4export." >&2
  exit 1
fi

cd "${REPO_ROOT}"
LEAN_PATH="$(lake env printenv LEAN_PATH)" "${LEAN4EXPORT}" \
  --format=ndjson PlvRISCV.RocqExport -- \
  PlvRISCV.InstructionSet \
  PlvRISCV.PrivMode \
  PlvRISCV.AccessType \
  PlvRISCV.SourceType \
  PlvRISCV.RocqExport.PlvAluOp \
  PlvRISCV.RocqExport.PlvBranchOp \
  PlvRISCV.RocqExport.PlvLoadOp \
  PlvRISCV.RocqExport.maxW \
  PlvRISCV.RocqExport.halfW \
  PlvRISCV.RocqExport.bitsW \
  PlvRISCV.RocqExport.modW \
  PlvRISCV.RocqExport.isNegW \
  PlvRISCV.RocqExport.absW \
  PlvRISCV.RocqExport.negW \
  PlvRISCV.RocqExport.addW \
  PlvRISCV.RocqExport.subW \
  PlvRISCV.RocqExport.sltWBool \
  PlvRISCV.RocqExport.sltuWBool \
  PlvRISCV.RocqExport.sltW \
  PlvRISCV.RocqExport.sltuW \
  PlvRISCV.RocqExport.bitwiseAux \
  PlvRISCV.RocqExport.andW \
  PlvRISCV.RocqExport.orW \
  PlvRISCV.RocqExport.xorW \
  PlvRISCV.RocqExport.sllW \
  PlvRISCV.RocqExport.srlW \
  PlvRISCV.RocqExport.sraW \
  PlvRISCV.RocqExport.mulW \
  PlvRISCV.RocqExport.mulhuW \
  PlvRISCV.RocqExport.mulhW \
  PlvRISCV.RocqExport.mulhsuW \
  PlvRISCV.RocqExport.divW \
  PlvRISCV.RocqExport.divuW \
  PlvRISCV.RocqExport.remW \
  PlvRISCV.RocqExport.remuW \
  PlvRISCV.RocqExport.s32Nat \
  PlvRISCV.RocqExport.u32Nat \
  PlvRISCV.RocqExport.jalrTargetW \
  PlvRISCV.RocqExport.evalPlvAluNat \
  PlvRISCV.RocqExport.evalPlvBranchNat \
  PlvRISCV.RocqExport.evalPlvLoadExtNat \
  > "${SCRIPT_DIR}/plv_riscv.ndjson"

echo "Exported $(wc -l < "${SCRIPT_DIR}/plv_riscv.ndjson") lines to ${SCRIPT_DIR}/plv_riscv.ndjson"
