#!/usr/bin/env bash
# Backend parity + timings for `SundanceTactic.solve` (see Parity.lean).
# Usage: tier1/SundanceTactic/native/test.sh   (SUNDANCE_PARITY_INTERP=0 skips the ~60 s interp leg)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(cd "$HERE/../.." && pwd)"
ROOT="$(cd "$PKG/.." && pwd)"
# shellcheck source=../../../scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"
"$HERE/build.sh"
cd "$PKG"
lake build SundanceTactic.Solve LeanQbe.T.Examples.Sundance.Src.Cnf \
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
lake env lean "$HERE/Parity.lean"
