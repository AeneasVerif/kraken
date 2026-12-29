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
  --format=ndjson JasminRISCV.RocqExport -- \
  JasminRISCV.Register \
  JasminRISCV.Signedness \
  JasminRISCV.WSize \
  JasminRISCV.ConditionKind \
  JasminRISCV.RiscvCAimmCond \
  JasminRISCV.RiscvOp \
  JasminRISCV.RocqExport.mod32 \
  JasminRISCV.RocqExport.isNeg32 \
  JasminRISCV.RocqExport.abs32 \
  JasminRISCV.RocqExport.add32 \
  JasminRISCV.RocqExport.sub32 \
  JasminRISCV.RocqExport.neg32 \
  JasminRISCV.RocqExport.not32 \
  JasminRISCV.RocqExport.slt32Bool \
  JasminRISCV.RocqExport.sltu32Bool \
  JasminRISCV.RocqExport.slt32 \
  JasminRISCV.RocqExport.sltu32 \
  JasminRISCV.RocqExport.and32 \
  JasminRISCV.RocqExport.or32 \
  JasminRISCV.RocqExport.xor32 \
  JasminRISCV.RocqExport.sll32 \
  JasminRISCV.RocqExport.srl32 \
  JasminRISCV.RocqExport.sra32 \
  JasminRISCV.RocqExport.mul32 \
  JasminRISCV.RocqExport.mulhu32 \
  JasminRISCV.RocqExport.mulh32 \
  JasminRISCV.RocqExport.mulhsu32 \
  JasminRISCV.RocqExport.div32 \
  JasminRISCV.RocqExport.divu32 \
  JasminRISCV.RocqExport.rem32 \
  JasminRISCV.RocqExport.remu32 \
  JasminRISCV.RocqExport.extendTo32 \
  JasminRISCV.RocqExport.evalCondKindNat \
  JasminRISCV.RocqExport.checkCAimmNat \
  JasminRISCV.RocqExport.isValidOpNat \
  JasminRISCV.RocqExport.evalRiscvOpNat \
  > "${SCRIPT_DIR}/jasmin_riscv.ndjson"

echo "Exported $(wc -l < "${SCRIPT_DIR}/jasmin_riscv.ndjson") lines to ${SCRIPT_DIR}/jasmin_riscv.ndjson"
