#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== native_cec: 1. Native host build (NativeCecDemo) =="
rm -rf .lake/build/lib/lean/CecHost* .lake/build/lib/lean/NativeCecDemo* \
       .lake/build/ir/CecHost* .lake/build/ir/NativeCecDemo*
env -u LAKE_CACHE_DIR LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" \
  timeout 300 lake build -R --wfail NativeCecDemo

echo "== native_cec: 2. Machine-free .interp fallback (LEANQBE_NATIVE_HOST=none) =="
rm -rf .lake/build/lib/lean/CecHost* .lake/build/lib/lean/NativeCecInterpDemo* \
       .lake/build/ir/CecHost* .lake/build/ir/NativeCecInterpDemo*
env -u LAKE_CACHE_DIR LEANQBE_NATIVE_HOST=none LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" \
  timeout 300 lake build -R --wfail CecHost NativeCecInterpDemo
