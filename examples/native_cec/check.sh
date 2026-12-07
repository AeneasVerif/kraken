#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== native_cec: 1. Native host build (NativeCecDemo + NativeCecCircuitDemo + NativeCecFdDemo) =="
rm -rf ../_common/.lake/build/lib/lean/CecHost* ../_common/.lake/build/lib/lean/CecFdHost* \
       .lake/build/lib/lean/NativeCecDemo* .lake/build/lib/lean/FastBvMiter* \
       .lake/build/lib/lean/NativeCecCircuitDemo* .lake/build/lib/lean/NativeCecFdDemo* \
       ../_common/.lake/build/ir/CecHost* ../_common/.lake/build/ir/CecFdHost* \
       .lake/build/ir/NativeCecDemo* .lake/build/ir/FastBvMiter* \
       .lake/build/ir/NativeCecCircuitDemo* .lake/build/ir/NativeCecFdDemo*
env -u LAKE_CACHE_DIR LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" \
  timeout 300 lake build -R --wfail NativeCecDemo NativeCecCircuitDemo NativeCecFdDemo

echo "== native_cec: 2. Machine-free .interp fallback (LEANQBE_NATIVE_HOST=none) =="
rm -rf ../_common/.lake/build/lib/lean/CecHost* ../_common/.lake/build/lib/lean/CecFdHost* \
       .lake/build/lib/lean/NativeCecInterpDemo* \
       ../_common/.lake/build/ir/CecHost* ../_common/.lake/build/ir/CecFdHost* \
       .lake/build/ir/NativeCecInterpDemo*
env -u LAKE_CACHE_DIR LEANQBE_NATIVE_HOST=none LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" \
  timeout 300 lake build -R --wfail CecHost CecFdHost NativeCecInterpDemo
