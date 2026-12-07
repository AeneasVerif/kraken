#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Reproducible 4-way single-core pinned benchmark for `GrindCheckers.AC`:
#   1. `grind` in-kernel proof replay (`Environment.addDeclCore`)
#   2. `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`, compiled native Lean binary) + `denoteK`
#   3. `LeanQbeNative` W^X JIT (`acReal : Realization byteSem acUnit`) + `denoteK`
#   4. `clang -O3` C99 reference ceiling on identical `AC01` wire buffers
#
# Bounded to <= 2 threads and 8 GiB RAM inside `leanqbe-builds.slice`, pinned to 1 CPU core.
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"

PIN_CORE="${AC_BENCH_CORE:-119}"

run_bounded() {
  local -a cgroup_cmd=()
  build_cgroup_cmd cgroup_cmd 8G "" leanqbe-builds.slice -- \
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2 \
    "$@"
  timeout "${BENCH_TIMEOUT:-900}" "${cgroup_cmd[@]}"
}

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-ac-bench.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "== 1. Ensuring LeanQbeTest.T.GrindCheckersACX64 & LeanQbeAttest are built ==" >&2
(cd "$ROOT" && ./scripts/build_bounded.sh -j 2 -m 8G -t 900 LeanQbeTest.T.GrindCheckersACX64 >&2)
(cd "$ROOT/attest" && run_bounded lake build --wfail LeanQbeAttest >&2)

echo "== 2. Building clang -O3 C99 reference ceiling (ac_bench_c) ==" >&2
clang -std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
  "$BENCH_DIR/ac_bench.c" -o "$TMP_DIR/ac_bench_c"

echo "== 3. Building compiled native Lean FastInterp runner (ac_fi_bench) ==" >&2
FI_PKG="$TMP_DIR/fi_pkg"
mkdir -p "$FI_PKG"
cp "$ROOT/lean-toolchain" "$FI_PKG/lean-toolchain"
cp "$BENCH_DIR/AcFiBench.lean" "$FI_PKG/AcFiBench.lean"
cat >"$FI_PKG/lakefile.toml" <<EOF
name = "ac_fi_bench_pkg"
version = "0.1.0"
defaultTargets = ["ac_fi_bench"]
requiresModuleSystem = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "LeanQbe"
path = "$ROOT"

[[lean_exe]]
name = "ac_fi_bench"
root = "AcFiBench"
EOF
(cd "$FI_PKG" && run_bounded lake build --wfail ac_fi_bench >&2)

echo "== 4. Running 4-way benchmark pinned to CPU core $PIN_CORE ==" >&2
(
  cd "$ROOT/attest"
  AC_FI_BENCH_BIN="$FI_PKG/.lake/build/bin/ac_fi_bench" \
  AC_BENCH_C_BIN="$TMP_DIR/ac_bench_c" \
  AC_BENCH_TMP="$TMP_DIR" \
  run_bounded taskset -c "$PIN_CORE" lake lean "$BENCH_DIR/AcBench.lean"
)
