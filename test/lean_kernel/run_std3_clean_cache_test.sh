#!/usr/bin/env bash
# Phase 2/3 `std3Clean` / `EnvPinned` / `.olean` `Std3CleanExt` / `T3-10` Test & Benchmark Runner.
# Emits verified ELF64 objects (`lk_rt_core_env.o`, `lk_tc_engine.o`, `lk_add_decl_ind.o`),
# links `lk_std3_clean_cache_test.cpp` directly against them + live Lean 4.38.0 `libleanshared.so`,
# and runs all `T3-10` adversarial regressions + latency benchmarks.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
SYSROOT="${LEAN_SYSROOT:-}"

if [ -z "$SYSROOT" ]; then
  if command -v lean >/dev/null 2>&1; then
    SYSROOT="$(cd "$REPO_ROOT" && lean --print-prefix)"
  elif command -v elan >/dev/null 2>&1; then
    LEAN_BIN="$(cd "$REPO_ROOT" && elan which lean || true)"
    if [ -n "$LEAN_BIN" ]; then
      SYSROOT="$(cd "$(dirname "$LEAN_BIN")/.." && pwd)"
    fi
  fi
fi
if [ -z "$SYSROOT" ] || [ ! -f "$SYSROOT/lib/lean/libleanshared.so" ]; then
  echo "ERROR: could not resolve Lean 4.38.0 sysroot (got '$SYSROOT')" >&2
  exit 1
fi
TC="$(cd "$SYSROOT" && pwd)"

CXX_BIN="${CXX:-}"
if [ -z "$CXX_BIN" ]; then
  for cand in c++ g++ clang++; do
    if command -v "$cand" >/dev/null 2>&1; then CXX_BIN="$(command -v "$cand")"; break; fi
  done
fi

OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/lk_std3_clean_test.XXXXXX")"
trap 'rm -rf "$OUT_DIR"' EXIT
OBJS_DIR="$OUT_DIR/fk_objs"
mkdir -p "$OBJS_DIR"

HOST_ARCH="$(uname -m)"
case "$HOST_ARCH" in
  x86_64|amd64)
    FK_EMIT_IMPORT="LeanQbeTest.T.Lk3cFullKernelX64Emit"
    FK_EMIT_FN="LeanQbeTest.T.Lk3cFullKernelX64Emit.emitX64FullKernelObjs"
    ;;
  aarch64|arm64)
    FK_EMIT_IMPORT="LeanQbeTest.T.Lk3cFullKernelArm64Emit"
    FK_EMIT_FN="LeanQbeTest.T.Lk3cFullKernelArm64Emit.emitArm64FullKernelObjs"
    ;;
  *)
    echo "ERROR: unsupported host arch '$HOST_ARCH'" >&2
    exit 1
    ;;
esac

echo "[std3_clean_test] Emitting verified ELF64 objects via $FK_EMIT_IMPORT..."
(
  cd "$REPO_ROOT"
  {
    printf 'import %s\n' "$FK_EMIT_IMPORT"
    printf '#eval show IO Unit from do\n'
    printf '  let some dir ← IO.getEnv "LK_FK_EMIT_DIR"\n'
    printf '    | throw (IO.userError "missing LK_FK_EMIT_DIR")\n'
    printf '  let _ ← %s dir\n' "$FK_EMIT_FN"
  } | LK_FK_EMIT_DIR="$OBJS_DIR" lake env lean --stdin >/dev/null
)

BIN="$OUT_DIR/lk_std3_clean_cache_test"
echo "[std3_clean_test] Compiling & linking lk_std3_clean_cache_test..."
"$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror -fno-strict-aliasing \
  -I"$TC/include" -I"$OBJS_DIR" -I"$SCRIPT_DIR" \
  "$SCRIPT_DIR/lk_std3_clean_cache_test.cpp" \
  "$OBJS_DIR/lk_add_decl_ind.o" \
  "$OBJS_DIR/lk_tc_engine.o" \
  "$OBJS_DIR/lk_rt_core_env.o" \
  -L"$TC/lib/lean" -Wl,-rpath,"$TC/lib/lean" \
  -lleanshared -lInit_shared -lpthread -ldl -lm \
  -o "$BIN"

"$BIN"
