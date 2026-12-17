#!/usr/bin/env bash
# Build the verified ELF64 LeanKernel swapped toolchain (`bin/lean`, `bin/leanchecker`, real
# `bin/lake` copy) AND the compiled PHOAS JIT bridge (`libleanqbe_phoas_jit.so`) into a single
# target directory, with sanity checks and a ready-to-source `env.sh`.
#
# Usage:
#   scripts/build_verified_toolchain.sh --out-dir <dir> [--mode <full-swap|full-shadow>]
#                                       [--sysroot <dir>] [--jobs <N>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

OUT_DIR=""
MODE="full-swap"
SYSROOT="${LEAN_SYSROOT:-}"
JOBS="${LEAN_NUM_THREADS:-4}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --out-dir=*) OUT_DIR="${1#--out-dir=}"; shift ;;
    --mode) MODE="$2"; shift 2 ;;
    --mode=*) MODE="${1#--mode=}"; shift ;;
    --sysroot) SYSROOT="$2"; shift 2 ;;
    --sysroot=*) SYSROOT="${1#--sysroot=}"; shift ;;
    --jobs|-j) JOBS="$2"; shift 2 ;;
    --jobs=*) JOBS="${1#--jobs=}"; shift ;;
    -h|--help)
      sed -n '2,8p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *) echo "build_verified_toolchain.sh: unknown argument: $1" >&2; exit 2 ;;
  esac
done

if [ -z "$OUT_DIR" ]; then
  echo "build_verified_toolchain.sh: --out-dir <dir> is required" >&2
  exit 2
fi

case "$MODE" in
  full-swap|full-shadow) ;;
  *) echo "build_verified_toolchain.sh: invalid --mode '$MODE' (full-swap|full-shadow)" >&2; exit 2 ;;
esac

mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"
TC_DIR="$OUT_DIR/toolchain"
JIT_DIR="$OUT_DIR/phoas_jit"
CACHE_DIR="$OUT_DIR/lake_cache"
mkdir -p "$TC_DIR" "$JIT_DIR" "$CACHE_DIR"

if [ -z "$SYSROOT" ]; then
  SYSROOT="$(cd "$REPO_ROOT" && lean --print-prefix)"
fi
SYSROOT="$(cd "$SYSROOT" && pwd)"

export LEAN_NUM_THREADS="$JOBS"

echo "== [1/3] build verified ELF64 LeanKernel toolchain ($MODE) -> $TC_DIR =="
bash "$REPO_ROOT/test/lean_kernel/build_full_kernel_toolchain.sh" \
  --mode "$MODE" --sysroot "$SYSROOT" --out-dir "$TC_DIR"

# Replace symlinked `bin/lake` with a real binary copy so `lake` resolves its own directory
# (`readlink /proc/self/exe`) to `$TC_DIR/bin/lean` rather than dereferencing back to stock `.elan`.
if [ -L "$TC_DIR/bin/lake" ]; then
  rm -f "$TC_DIR/bin/lake"
  cp -L "$SYSROOT/bin/lake" "$TC_DIR/bin/lake"
  chmod +x "$TC_DIR/bin/lake"
fi

echo "== [2/3] build compiled PHOAS JIT bridge -> $JIT_DIR =="
bash "$REPO_ROOT/test/lean_kernel/build_phoas_jit_bridge.sh" \
  --sysroot "$SYSROOT" --out-dir "$JIT_DIR"

echo "== [3/3] sanity-check verified toolchain & PHOAS JIT bridge =="
test -x "$TC_DIR/bin/lean"
test -x "$TC_DIR/bin/lake"
test ! -L "$TC_DIR/bin/lake"
test -f "$JIT_DIR/libleanqbe_phoas_jit.so"
LEAN_VER="$("$TC_DIR/bin/lean" --version)"
LAKE_PFX="$(PATH="$TC_DIR/bin:$PATH" LEAN="$TC_DIR/bin/lean" LEAN_SYSROOT="$TC_DIR" \
  lake env lean --print-prefix)"
if [ "$LAKE_PFX" != "$TC_DIR" ]; then
  echo "FAIL: lake resolved prefix '$LAKE_PFX' != '$TC_DIR'" >&2
  exit 1
fi

cat >"$OUT_DIR/env.sh" <<EOF
# Source this file to run LeanQbe in zero-axiom verified-kernel mode (isolated Lake cache).
export PATH="$TC_DIR/bin:\$PATH"
export LEAN="$TC_DIR/bin/lean"
export LEAN_SYSROOT="$TC_DIR"
export LK_PHOAS_JIT_SO="$JIT_DIR/libleanqbe_phoas_jit.so"
export LEANQBE_KERNEL_MODE="verified"
export LAKE_CACHE_DIR="$CACHE_DIR"
EOF

echo "== build_verified_toolchain.sh: OK =="
echo "  lean:    $TC_DIR/bin/lean ($LEAN_VER)"
echo "  jit_so:  $JIT_DIR/libleanqbe_phoas_jit.so"
echo "  env.sh:  $OUT_DIR/env.sh"
