#!/usr/bin/env bash
# Backend parity + timings for `SundanceTactic.solve` (see Parity.lean).
# Usage: sundance_tactic/native/test.sh   (SUNDANCE_PARITY_INTERP=0 skips the ~60 s interp leg)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(cd "$HERE/.." && pwd)"
"$HERE/build.sh"
cd "$PKG"
lake build SundanceTactic.Solve
lake env lean "$HERE/Parity.lean"
