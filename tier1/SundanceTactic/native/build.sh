#!/usr/bin/env bash
# Build `native/build/sundance-solve`: the untrusted Sundance solver (`sundanceSolverMod`) as a
# native executable, via the `PrintC` C99 printer (`Emit.lean`) and the host C compiler.
#
# Usage: tier1/SundanceTactic/native/build.sh [-j N] [--force]
#   CC (default: cc), CFLAGS (default: -O3), JOBS (default: nproc) may be overridden.
# Requires: the `LeanQbe.T.PrintC` and `LeanQbe.T.Examples.Sundance.Src.Driver` oleans
# (built by `lake build` of those modules in the repository root).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(cd "$HERE/../.." && pwd)"
ROOT="$(cd "$PKG/.." && pwd)"
# shellcheck source=../../../scripts/common.sh
source "$ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$ROOT"
OUT="$HERE/build"
GEN="$OUT/gen"
OBJ="$OUT/obj"
JOBS="${JOBS:-$(nproc)}"
FORCE=0
while [ $# -gt 0 ]; do
  case "$1" in
    -j) JOBS="$2"; shift 2 ;;
    --force) FORCE=1; shift ;;
    *) echo "usage: $0 [-j N] [--force]" >&2; exit 2 ;;
  esac
done
CC="${CC:-cc}"
CFLAGS="${CFLAGS:--O3}"
mkdir -p "$GEN" "$OBJ"

# 1. Emit C99 (skipped when the generated sources are newer than the solver oleans).
DRV_OLEAN="$PKG/.lake/build/lib/lean/LeanQbe/T/Examples/Sundance/Src/Driver.olean"
PRT_OLEAN="$PKG/.lake/build/lib/lean/LeanQbe/T/PrintC.olean"
if [ ! -f "$DRV_OLEAN" ] || [ ! -f "$PRT_OLEAN" ]; then
  (cd "$PKG" && LEAN_NUM_THREADS="$JOBS" lake build LeanQbe.T.PrintC LeanQbe.T.Examples.Sundance.Src.Driver)
fi
STAMP="$GEN/.stamp"
if [ "$FORCE" = 1 ] || [ ! -f "$STAMP" ] || [ "$DRV_OLEAN" -nt "$STAMP" ] || \
   [ "$HERE/Emit.lean" -nt "$STAMP" ]; then
  echo "== emitting C99 into $GEN"
  rm -f "$GEN"/*.c "$GEN"/*.h
  (cd "$PKG" && SUNDANCE_NATIVE_GEN="$GEN" LEAN_NUM_THREADS="$JOBS" lake env lean "$HERE/Emit.lean")
  touch "$STAMP"
fi

# 2. Compile shards + CLI in parallel, then link.
FLAGS=(-std=c99 $CFLAGS -fwrapv -fno-strict-aliasing -w -I"$ROOT/LeanQbe/T/Runtime" -I"$GEN")
echo "== compiling with $CC ${FLAGS[*]} (-j $JOBS)"
srcs=("$GEN"/sundance_solver_*.c "$HERE/sundance_solve_main.c")
# An object is stale if its source or the generated header is newer.
printf '%s\n' "${srcs[@]}" | xargs -P "$JOBS" -I{} sh -c '
  src="$1"; hdr="$2"; bld="$3"; obj="$4/$(basename "${src%.c}").o"; shift 4
  if [ ! -f "$obj" ] || [ "$src" -nt "$obj" ] || [ "$hdr" -nt "$obj" ] || [ "$bld" -nt "$obj" ]; then
    "$@" -c "$src" -o "$obj" || exit 255
  fi
' _ {} "$GEN/sundance_solver_decls.h" "$HERE/build.sh" "$OBJ" "$CC" "${FLAGS[@]}"
"$CC" -o "$OUT/sundance-solve.tmp" "$OBJ"/*.o -lm
mv "$OUT/sundance-solve.tmp" "$OUT/sundance-solve"
echo "== built $OUT/sundance-solve"
