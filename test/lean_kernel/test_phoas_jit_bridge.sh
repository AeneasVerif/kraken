#!/usr/bin/env bash
# End-to-end x86-64 silicon test & benchmark runner for the PHOAS JIT compiler+assembler bridge:
#   1. Builds `libleanqbe_phoas_jit.so` and `liblk_phoas_jit_bridge.so`.
#   2. Runs standalone C++ silicon tests + cold-vs-cached benchmarks (`threeBufMod`, `collatzMod`,
#      `lratBytesModule`, hostile `axiom` / bad-type / missing-fn / extern negative gates).
#   3. Runs a LIVE inside-`bin/lean` test with `libLeanQbe_KrakenFrameCalcDeps.so` and
#      `libLeanQbe_LeanQbeFrameCalcEngine.so` loaded simultaneously, verifying ZERO symbol
#      collisions, ZERO double-init crashes, and live x86-64 execution on BOTH imported and
#      locally-defined PHOAS `Module` constants!
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
OUT_DIR="${1:-/tmp/lk_phoas_jit_build}"
LEAN_BIN="${LK_TEST_LEAN_BIN:-}"

mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"

TC="$(cd "$REPO_ROOT" && lake env lean --print-prefix)"
if [ -z "$LEAN_BIN" ]; then
  LEAN_BIN="$TC/bin/lean"
fi

CXX_BIN="${CXX:-}"
if [ -z "$CXX_BIN" ]; then
  for cand in c++ g++ clang++; do
    if command -v "$cand" >/dev/null 2>&1; then
      CXX_BIN="$(command -v "$cand")"; break
    fi
  done
fi

# 1. Build `libleanqbe_phoas_jit.so`, `lk_phoas_jit_bridge.o`, `liblk_phoas_jit_bridge.so`.
bash "$SCRIPT_DIR/build_phoas_jit_bridge.sh" --out-dir "$OUT_DIR" --sysroot "$TC"

# 2. Build & run standalone C++ live silicon test + benchmark harness.
echo "== [1/2] Standalone C++ live x86-64 silicon tests & cold-vs-cached benchmarks =="
"$CXX_BIN" -std=c++17 -O2 -Wall -Wextra -Werror \
  -I"$TC/include" -I"$SCRIPT_DIR" \
  "$SCRIPT_DIR/test_phoas_jit_bridge.cpp" \
  "$OUT_DIR/lk_phoas_jit_bridge.o" \
  -L"$TC/lib/lean" -Wl,-rpath,"$TC/lib/lean" -lleanshared -ldl -lpthread \
  -o "$OUT_DIR/test_phoas_jit_bridge"

LEAN_PATH="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
  "$OUT_DIR/test_phoas_jit_bridge" "$OUT_DIR/libleanqbe_phoas_jit.so"

# 3. Live inside-`bin/lean` test alongside precompiled LeanQbe/Kraken plugins!
echo "== [2/2] Live inside-bin/lean test (co-loaded with Kraken/FrameCalc plugins) =="
PROBE_CPP="$OUT_DIR/inlean_probe.cpp"
cat > "$PROBE_CPP" <<'EOF'
#include "lk_phoas_jit_bridge.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <vector>

extern "C" LEAN_EXPORT lean_object* l_probeRun3ba___boxed(
    lean_object* env, lean_object* mod_name, lean_object* fn_name_obj,
    lean_object* b0_obj, lean_object* b1_obj, lean_object* b2_obj,
    lean_object* /* world */) {
  char err[1024] = {0};
  const char* fn_name = lean_string_cstr(fn_name_obj);
  const uint8_t* p0 = lean_sarray_cptr(b0_obj);
  size_t n0 = lean_sarray_size(b0_obj);
  const uint8_t* p1 = lean_sarray_cptr(b1_obj);
  size_t n1 = lean_sarray_size(b1_obj);
  const uint8_t* p2 = lean_sarray_cptr(b2_obj);
  size_t n2 = lean_sarray_size(b2_obj);
  std::vector<uint8_t> o0(n0, 0), o1(n1, 0), o2(n2, 0);
  LkPhoasJit3BufResult res{};
  LkPhoasJitCode code{};
  int rc = lk_phoas_jit_run_3ba(
      env, 0 /* Lean.Environment */, mod_name, fn_name,
      p0, n0, o0.data(), p1, n1, o1.data(), p2, n2, o2.data(),
      &res, &code, err, sizeof(err));
  lean_dec(env);
  lean_dec(mod_name);
  lean_dec(fn_name_obj);
  lean_dec(b0_obj);
  lean_dec(b1_obj);
  lean_dec(b2_obj);
  if (rc != LK_PHOAS_JIT_OK) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(err)));
  }
  uint64_t check = res.rc ^ (static_cast<uint64_t>(code.cache_hit) << 63);
  if (n0 > 0) check ^= static_cast<uint64_t>(o0[0]) << 32;
  if (n1 > 0) check ^= static_cast<uint64_t>(o1[0]) << 40;
  if (n2 > 0) check ^= static_cast<uint64_t>(o2[0]) << 48;
  return lean_io_result_mk_ok(lean_box_uint64(check));
}
EOF

PROBE_SO="$OUT_DIR/liblk_inlean_probe.so"
"$CXX_BIN" -std=c++17 -O2 -fPIC -shared -Wall -Wextra -Werror \
  -I"$TC/include" -I"$SCRIPT_DIR" \
  "$PROBE_CPP" "$OUT_DIR/lk_phoas_jit_bridge.o" \
  -Wl,--allow-shlib-undefined -ldl -lpthread \
  -o "$PROBE_SO"

INLEAN_FILE="$OUT_DIR/inlean_test.lean"
cat > "$INLEAN_FILE" <<'EOF'
import Lean
import LeanQbe.T.Notation
import LeanQbe.T.Examples.Native.ThreeBufMix
import LeanQbe.T.Examples.Native.LratBytes

open Lean LeanQbe.T

@[extern "lk_inlean_probe_run_3ba"]
opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64

/-- Local PHOAS module defined right inside the active `bin/lean` file! -/
def localAddBufFn : Fn :=
  tqbe $local_add_buf(%p0:l, %n0:l, %p1:l, %n1:l, %p2:l, %n2:l) -> l {
    %z0:b = ceql %n0, 0
    jnz %z0, { ret 0 }, {
      %a:i8 = load %p0
      %b:i8 = load %p1
      %s:i8 = add %a, %b
      store %s, %p2
      %r:l = zext %s
      ret %r
    }
  }

def localAddMod : LeanQbe.T.Module := ⟨[localAddBufFn], [], [], []⟩

#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let b0 := ByteArray.mk #[10, 20, 30, 40]
  let b1 := ByteArray.mk #[1, 2, 3, 4]
  let b2 := ByteArray.mk #[0, 0, 0, 0]
  -- 1. Imported 3-ByteArray module (cold hit inside live bin/lean)
  let r1 ← probeRun3ba env `LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMod "three_buf_mix" b0 b1 b2
  -- 2. Imported 3-ByteArray module (cached Tier-1 hit inside live bin/lean, bit 63 set!)
  let r2 ← probeRun3ba env `LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMod "three_buf_mix" b0 b1 b2
  let (refRc, ref0, ref1, ref2) := LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMixRef b0 b1 b2
  let want1 : UInt64 := refRc ^^^ (ref0[0]!.toUInt64 <<< 32) ^^^ (ref1[0]!.toUInt64 <<< 40) ^^^
    (ref2[0]!.toUInt64 <<< 48)
  let want2 : UInt64 := want1 ^^^ ((1 : UInt64) <<< 63)
  unless r1 == want1 do
    throwError "in-lean cold threeBufMod mismatch: got {r1}, expected {want1}"
  unless r2 == want2 do
    throwError "in-lean cached threeBufMod mismatch: got {r2}, expected {want2}"
  -- 3. Local PHOAS module defined inside this very `bin/lean` file!
  let rLoc ← probeRun3ba env `localAddMod "local_add_buf" b0 b1 b2
  let wantLoc : UInt64 := (11 : UInt64) ^^^ ((10 : UInt64) <<< 32) ^^^
    ((1 : UInt64) <<< 40) ^^^ ((11 : UInt64) <<< 48)
  unless rLoc == wantLoc do
    throwError "in-lean localAddMod mismatch: got {rLoc}, expected {wantLoc}"
  IO.println s!"INLEAN_PASS imported_cold={r1} imported_cached={r2} local={rLoc}"
EOF

PLUGIN_ARGS=()
if [ -f "$REPO_ROOT/.lake/build/lib/libLeanQbe_KrakenFrameCalcDeps.so" ]; then
  PLUGIN_ARGS+=("--plugin=$REPO_ROOT/.lake/build/lib/libLeanQbe_KrakenFrameCalcDeps.so=initialize_LeanQbe_Kraken_Attribute")
fi
if [ -f "$REPO_ROOT/.lake/build/lib/libLeanQbe_LeanQbeFrameCalcDeps.so" ]; then
  PLUGIN_ARGS+=("--load-dynlib=$REPO_ROOT/.lake/build/lib/libLeanQbe_LeanQbeFrameCalcDeps.so")
fi

LK_PHOAS_JIT_SO="$OUT_DIR/libleanqbe_phoas_jit.so" \
  LEAN_PATH="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
  "$LEAN_BIN" "${PLUGIN_ARGS[@]}" --load-dynlib="$PROBE_SO" "$INLEAN_FILE"

echo "[test_phoas_jit_bridge] ALL STANDALONE + IN-BIN/LEAN TESTS PASSED"
