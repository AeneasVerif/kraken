#!/usr/bin/env bash
# Build `libleanqbe_phoas_jit.so` (compiled Lean PHOAS->x86-64 JIT compiler+assembler bridge)
# and `liblk_phoas_jit_bridge.so` / `lk_phoas_jit_bridge.o` (C++17 C-ABI wrapper).
#
# Usage:
#   test/lean_kernel/build_phoas_jit_bridge.sh [--out-dir <dir>] [--sysroot <dir>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

OUT_DIR="$REPO_ROOT/.lake/build/phoas_jit"
SYSROOT="${LEAN_SYSROOT:-}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --sysroot) SYSROOT="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: build_phoas_jit_bridge.sh [--out-dir <dir>] [--sysroot <dir>]"
      exit 0
      ;;
    *) echo "ERROR: unknown argument: $1" >&2; exit 2 ;;
  esac
done

mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"

if [ -z "$SYSROOT" ]; then
  SYSROOT="$(cd "$REPO_ROOT" && lake env lean --print-prefix)"
fi
TC="$(cd "$SYSROOT" && pwd)"

CXX_BIN="${CXX:-}"
if [ -z "$CXX_BIN" ]; then
  for cand in c++ g++ clang++; do
    if command -v "$cand" >/dev/null 2>&1; then
      CXX_BIN="$(command -v "$cand")"; break
    fi
  done
fi

LLD_BIN=""
if [ -x "$TC/bin/ld.lld" ]; then
  LLD_BIN="$TC/bin/ld.lld"
elif command -v ld.lld >/dev/null 2>&1; then
  LLD_BIN="$(command -v ld.lld)"
fi
LINK_LD_FLAGS=()
if [ -n "$LLD_BIN" ]; then
  if "$CXX_BIN" -fuse-ld="$LLD_BIN" -Wl,--version >/dev/null 2>&1; then
    LINK_LD_FLAGS+=("-fuse-ld=${LLD_BIN}")
  elif "$CXX_BIN" -B"$(dirname "$LLD_BIN")" -fuse-ld=lld -Wl,--version >/dev/null 2>&1; then
    LINK_LD_FLAGS+=("-B$(dirname "$LLD_BIN")" "-fuse-ld=lld")
  fi
fi

# 1. Compute the exact local (LeanQbe/Kraken) runtime + bridge-meta transitive closure.
MOD_LIST_FILE="$OUT_DIR/bridge_mods.txt"
python3 -B - "$REPO_ROOT" "$MOD_LIST_FILE" <<'PY'
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
out_path = Path(sys.argv[2])
sys.path.insert(0, str(root / "scripts"))
from lean_imports import parse_imports

seeds_meta = [
    "LeanQbe.T.Amd64.Native.QbePhoasJitBridge",
    "LeanQbe.T.Native.QbePhoasJitBridgeElab",
    "LeanQbe.T.Native.Std3Guard",
    "LeanQbe.T.Native.Std3GuardElab",
]
rt_seen: set[str] = set()
meta_seen: set[str] = set()
q_meta = list(seeds_meta)
q_rt: list[str] = []

while q_meta or q_rt:
    if q_meta:
        m = q_meta.pop()
        if m in meta_seen:
            continue
        p = root / (m.replace(".", "/") + ".lean")
        if not p.is_file():
            continue
        meta_seen.add(m)
        for imp in parse_imports(p)[1]:
            if m == "LeanQbe.T.Native.QbePhoasJitBridgeElab" and (
                imp.module == "LeanQbe.T.Native.Qbe3Wp"
            ):
                # Compile-time-only pin-baking import (never called at runtime in .so).
                continue
            if imp.is_meta:
                q_meta.append(imp.module)
            else:
                q_rt.append(imp.module)
    if q_rt:
        m = q_rt.pop()
        if m in rt_seen:
            continue
        p = root / (m.replace(".", "/") + ".lean")
        if not p.is_file():
            continue
        rt_seen.add(m)
        for imp in parse_imports(p)[1]:
            if not imp.is_meta:
                q_rt.append(imp.module)

all_mods = sorted(rt_seen | meta_seen)
out_path.write_text("\n".join(all_mods) + "\n", encoding="utf-8")
print(
    f"[build_phoas_jit_bridge] closure: {len(all_mods)} local modules "
    f"(rt={len(rt_seen)}, meta={len(meta_seen)})"
)
PY

# 2. Build all `:c.o.export` PIC object files via bounded Lake build (uses LAKE_CACHE_DIR!).
mapfile -t BRIDGE_MODS < "$MOD_LIST_FILE"
TARGETS=()
for m in "${BRIDGE_MODS[@]}"; do
  TARGETS+=("${m}:c.o.export")
done

(
  cd "$REPO_ROOT"
  bash scripts/build_bounded.sh -j 2 -m 24G -t 600 "${TARGETS[@]}" --wfail
)

# 3. Link `libleanqbe_phoas_jit.so` (`-Bsymbolic`, `--allow-shlib-undefined` so `Init`/`Std`/`Lean`
#    bind dynamically to host `libleanshared.so` with zero duplication or symbol collisions).
OBJ_FILES=()
for m in "${BRIDGE_MODS[@]}"; do
  rel="${m//./\/}"
  obj="$REPO_ROOT/.lake/build/ir/${rel}.c.o.export"
  if [ ! -f "$obj" ]; then
    echo "ERROR: missing PIC object $obj" >&2
    exit 1
  fi
  OBJ_FILES+=("$obj")
done

# Provide unreachable init stubs for compile-time-only `Qbe3Wp` pin-baking import so
# `libleanqbe_phoas_jit.so` stays minimal (zero proof/FrameCalc modules linked).
PIN_STUB_C="$OUT_DIR/lk_qbe3wp_pin_stub.c"
cat > "$PIN_STUB_C" <<'EOF'
#include <lean/lean.h>
LEAN_EXPORT lean_object* runtime_initialize_LeanQbe_LeanQbe_T_Native_Qbe3Wp(uint8_t b) {
  (void)b; return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_object* initialize_LeanQbe_LeanQbe_T_Native_Qbe3Wp(uint8_t b) {
  (void)b; return lean_io_result_mk_ok(lean_box(0));
}
EOF
"$CXX_BIN" -x c -O2 -fPIC -I"$TC/include" -c "$PIN_STUB_C" -o "$OUT_DIR/lk_qbe3wp_pin_stub.o"

JIT_SO="$OUT_DIR/libleanqbe_phoas_jit.so"
t0_ns="$(date +%s%N)"
"$CXX_BIN" -shared -O2 "${LINK_LD_FLAGS[@]}" \
  -Wl,-Bsymbolic -Wl,--allow-shlib-undefined \
  -Wl,-soname,libleanqbe_phoas_jit.so \
  "${OBJ_FILES[@]}" "$OUT_DIR/lk_qbe3wp_pin_stub.o" \
  -o "$JIT_SO"
t1_ns="$(date +%s%N)"
link_ms="$(( (t1_ns - t0_ns) / 1000000 ))"

# Verify zero unresolved LeanQbe/Kraken symbols inside `libleanqbe_phoas_jit.so`.
UNDEF_LOCAL="$(nm -u "$JIT_SO" | grep -E 'LeanQbe|Kraken' || true)"
if [ -n "$UNDEF_LOCAL" ]; then
  echo "ERROR: unresolved local LeanQbe/Kraken symbols in $JIT_SO:" >&2
  echo "$UNDEF_LOCAL" | head -n 30 >&2
  exit 1
fi

# 4. Compile `lk_phoas_jit_bridge.cpp` -> `.o` + `liblk_phoas_jit_bridge.so`.
"$CXX_BIN" -std=c++17 -O2 -fPIC -Wall -Wextra -Werror -fno-strict-aliasing \
  -I"$TC/include" -I"$SCRIPT_DIR" \
  -c "$SCRIPT_DIR/lk_phoas_jit_bridge.cpp" -o "$OUT_DIR/lk_phoas_jit_bridge.o"

BRIDGE_SO="$OUT_DIR/liblk_phoas_jit_bridge.so"
"$CXX_BIN" -shared -O2 "${LINK_LD_FLAGS[@]}" \
  -Wl,-soname,liblk_phoas_jit_bridge.so \
  -Wl,--allow-shlib-undefined \
  "$OUT_DIR/lk_phoas_jit_bridge.o" \
  -ldl -lpthread \
  -o "$BRIDGE_SO"

jit_kb="$(( $(stat -c%s "$JIT_SO") / 1024 ))"
printf '[build_phoas_jit_bridge] OK link_ms=%s jit_so=%s (%s KiB) bridge_so=%s\n' \
  "$link_ms" "$JIT_SO" "$jit_kb" "$BRIDGE_SO"
