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
  size_t fn_sz = lean_string_size(fn_name_obj);
  if (fn_sz <= 1u || memchr(fn_name, '\0', fn_sz - 1u) != nullptr) {
    lean_dec(env);
    lean_dec(mod_name);
    lean_dec(fn_name_obj);
    lean_dec(b0_obj);
    lean_dec(b1_obj);
    lean_dec(b2_obj);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("probeRun3ba: empty or NUL-containing fn_name")));
  }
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

@[extern "l_probeRun3ba___boxed"]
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
  let m3 := `LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMod
  let r1 ← probeRun3ba env m3 "three_buf_mix" b0 b1 b2
  -- 2. Imported 3-ByteArray module (cached Tier-1 hit inside live bin/lean, bit 63 set!)
  let r2 ← probeRun3ba env m3 "three_buf_mix" b0 b1 b2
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
KFC_SO="$REPO_ROOT/.lake/build/lib/libLeanQbe_KrakenFrameCalcDeps.so"
LFC_SO="$REPO_ROOT/.lake/build/lib/libLeanQbe_LeanQbeFrameCalcDeps.so"
if [ -f "$KFC_SO" ]; then
  PLUGIN_ARGS+=("--plugin=${KFC_SO}=initialize_LeanQbe_Kraken_Attribute")
fi
if [ -f "$LFC_SO" ]; then
  PLUGIN_ARGS+=("--load-dynlib=${LFC_SO}")
fi

LK_PHOAS_JIT_SO="$OUT_DIR/libleanqbe_phoas_jit.so" \
  LEAN_PATH="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean" \
  "$LEAN_BIN" "${PLUGIN_ARGS[@]}" --load-dynlib="$PROBE_SO" "$INLEAN_FILE"

if [ "${LK_TEST_SWAPPED:-0}" = "1" ]; then
  echo "== [3/3] Live Swapped-bin/lean Real Qbe3Wp Mode-V E2E & P0-1/2/3/5 Exploits =="
  LP_BASE="$REPO_ROOT/.lake/build/lib/lean:$TC/lib/lean"
  JIT_SO="$OUT_DIR/libleanqbe_phoas_jit.so"

  # 3a. Positive REAL Qbe3Wp Mode-V (cold + cached, 64 MiB zeroByteArray, zero sorry/axioms)
  POS_FILE="$OUT_DIR/qbe3wp_real_e2e.lean"
  cat > "$POS_FILE" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.Native.ThreeBufMix

open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.ThreeBufMix

#eval show Meta.MetaM Unit from do
  let checkThm (nm : Name) (lhs rhs : Expr) : Meta.MetaM Unit := do
    addDecl (.thmDecl {
      name := nm, levelParams := [],
      type := ← Meta.mkEq lhs rhs,
      value := ← Meta.mkEqRefl rhs
    })
  let lratMod := mkConst ``lratBytesModule
  let lratB0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let lratB1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let lratB2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let hwp := mkConst ``lratQbe3WpSingleton64M
  let call := mkApp6 (mkConst ``evalQbe3Wp) lratMod (mkStrLit "lrat_check_bytes")
    lratB0 lratB1 lratB2 hwp
  let fst := Expr.proj ``Prod 0 call
  let oneU64 := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  checkThm `real_qbe3wp_cold fst oneU64
  checkThm `real_qbe3wp_cached fst oneU64
  IO.println "REAL_QBE3WP_POSITIVE_PASS"
EOF
  POS_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$POS_FILE" 2>&1)"
  echo "$POS_OUT"
  echo "$POS_OUT" | grep -q "REAL_QBE3WP_POSITIVE_PASS"
  echo "$POS_OUT" | grep -q "wp_jit_hits=2"
  echo "$POS_OUT" | grep -q "wp_jit_cache_hits=1"
  echo "$POS_OUT" | grep -q "wp_jit_rejects=0"
  echo "$POS_OUT" | grep -q "fk_live_leaks=0"
  echo "$POS_OUT" | grep -q "fk_up_tc_calls=0"

  # 3a_mod. Positive REAL Qbe3Wp Mode-V inside a `module` file (P1-1: exercises `.opaque` stubs
  #         like `mixHash`/`String.Internal.append` & unexposed `.defn` stubs via `.olean.private`!)
  POS_MOD_FILE="$OUT_DIR/qbe3wp_real_e2e_module.lean"
  cat > "$POS_MOD_FILE" <<'EOF'
module
public meta import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.Native.ThreeBufMix

open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.ThreeBufMix

#eval show Meta.MetaM Unit from do
  let checkThm (nm : Name) (lhs rhs : Expr) : Meta.MetaM Unit := do
    addDecl (.thmDecl {
      name := nm, levelParams := [],
      type := ← Meta.mkEq lhs rhs,
      value := ← Meta.mkEqRefl rhs
    })
  let lratMod := mkConst ``lratBytesModule
  let lratB0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let lratB1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let lratB2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let hwp := mkConst ``lratQbe3WpSingleton64M
  let call := mkApp6 (mkConst ``evalQbe3Wp) lratMod (mkStrLit "lrat_check_bytes")
    lratB0 lratB1 lratB2 hwp
  let fst := Expr.proj ``Prod 0 call
  let oneU64 := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  checkThm `real_qbe3wp_mod_cold fst oneU64
  checkThm `real_qbe3wp_mod_cached fst oneU64
  IO.println "REAL_QBE3WP_MODULE_POSITIVE_PASS"
EOF
  POS_MOD_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$POS_MOD_FILE" 2>&1)"
  echo "$POS_MOD_OUT"
  echo "$POS_MOD_OUT" | grep -q "REAL_QBE3WP_MODULE_POSITIVE_PASS"
  echo "$POS_MOD_OUT" | grep -q "wp_jit_hits=2"
  echo "$POS_MOD_OUT" | grep -q "wp_jit_cache_hits=1"
  echo "$POS_MOD_OUT" | grep -q "wp_jit_rejects=0"
  echo "$POS_MOD_OUT" | grep -q "fk_live_leaks=0"
  echo "$POS_MOD_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3a_mod module-mode positive real Qbe3Wp Mode-V in swapped bin/lean]"

  # 3b. Negative P0-1a: `sorry` hwp exploit MUST have wp_jit_hits=0 and fail!
  SORRY_FILE="$OUT_DIR/exploit_p01_sorry.lean"
  cat > "$SORRY_FILE" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.Native.ThreeBufMix
open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes
#eval show Meta.MetaM Unit from do
  let m := mkConst ``lratBytesModule
  let b0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let b1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let b2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let expTy := mkApp5 (mkConst ``Qbe3WpSingleton) m (mkStrLit "lrat_check_bytes") b0 b1 b2
  let hSorry := mkApp2 (mkConst ``sorryAx [Level.zero]) expTy (mkConst ``Bool.false)
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "lrat_check_bytes") b0 b1 b2 hSorry
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_sorry, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "P0-1 sorry exploit succeeded!"
  IO.println "P0_1_SORRY_EXPLOIT_BLOCKED"
EOF
  S_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$SORRY_FILE" 2>&1)"
  echo "$S_OUT" | grep -q "P0_1_SORRY_EXPLOIT_BLOCKED"
  echo "$S_OUT" | grep -q "wp_jit_hits=0"
  echo "$S_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3b P0-1a sorry hwp blocked in swapped bin/lean]"

  # 3b2. Negative P0-1b: custom axiom `hwp` exploit MUST have wp_jit_hits=0 and fail!
  AX_FILE="$OUT_DIR/exploit_p01_axiom.lean"
  cat > "$AX_FILE" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.Native.ThreeBufMix
open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes
axiom bogusQbe3Wp :
  Qbe3WpSingleton lratBytesModule "lrat_check_bytes"
    (SizedBytes.mk 19 5936190566935643506623957880416748114196766832).toByteArray
    (decodeByteArray 281492190135905) (zeroByteArray 67108864)
#eval show Meta.MetaM Unit from do
  let m := mkConst ``lratBytesModule
  let b0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let b1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let b2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "lrat_check_bytes")
    b0 b1 b2 (mkConst ``bogusQbe3Wp)
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_axiom, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "P0-1b custom axiom exploit succeeded!"
  IO.println "P0_1B_CUSTOM_AXIOM_BLOCKED"
EOF
  AX_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$AX_FILE" 2>&1)"
  echo "$AX_OUT" | grep -q "P0_1B_CUSTOM_AXIOM_BLOCKED"
  echo "$AX_OUT" | grep -q "wp_jit_hits=0"
  echo "$AX_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3b2 P0-1b custom axiom hwp blocked in swapped bin/lean]"

  # 3c. Negative P0-2a: shadowed `Qbe3WpSingleton := True` MUST have wp_jit_hits=0!
  SHAD_FILE="$OUT_DIR/exploit_p02_shadow.lean"
  cat > "$SHAD_FILE" <<'EOF'
import Lean
import LeanQbe.T.Module
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.LratBytes
namespace LeanQbe.T.Native
open LeanQbe.T
def zeroByteArray (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def Qbe3WpSingleton (_m : Module) (_f : Sym) (_b0 _b1 _b2 : ByteArray) : Prop := True
def evalQbe3Wp (_m : Module) (_f : Sym) (b0 b1 b2 : ByteArray)
    (_h : Qbe3WpSingleton _m _f b0 b1 b2) : UInt64 × ByteArray × ByteArray × ByteArray :=
  (0, b0, b1, b2)
end LeanQbe.T.Native
open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes
#eval show Meta.MetaM Unit from do
  let m := mkConst ``lratBytesModule
  let b0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let b1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let b2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "lrat_check_bytes")
    b0 b1 b2 (mkConst ``True.intro)
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_shadow, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "P0-2 shadowed Qbe3WpSingleton exploit succeeded!"
  IO.println "P0_2_SHADOW_QBE3WP_BLOCKED"
EOF
  SH_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$SHAD_FILE" 2>&1)"
  echo "$SH_OUT" | grep -q "P0_2_SHADOW_QBE3WP_BLOCKED"
  echo "$SH_OUT" | grep -q "wp_jit_hits=0"
  echo "$SH_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3c P0-2a shadowed Qbe3WpSingleton blocked in swapped bin/lean]"

  # 3d. Negative P0-2b: shadowed `LeanQbe.T.Module` MUST be rejected!
  SHMOD_FILE="$OUT_DIR/exploit_p02_shadow_mod.lean"
  cat > "$SHMOD_FILE" <<'EOF'
import Lean
namespace LeanQbe.T
inductive Module where | fake
end LeanQbe.T
open Lean
@[extern "l_probeRun3ba___boxed"]
opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64
def fakeMod : LeanQbe.T.Module := .fake
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let mut rej := false
  try
    let _ ← probeRun3ba env `fakeMod "x" ByteArray.empty ByteArray.empty ByteArray.empty
  catch _ => rej := true
  unless rej do throwError "P0-2 shadowed Module exploit succeeded!"
  IO.println "P0_2_SHADOW_MODULE_BLOCKED"
EOF
  SM_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" --load-dynlib="$PROBE_SO" -DElab.async=false "$SHMOD_FILE" 2>&1)"
  echo "$SM_OUT" | grep -q "P0_2_SHADOW_MODULE_BLOCKED"
  echo "$SM_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3d P0-2b shadowed LeanQbe.T.Module blocked in swapped bin/lean]"

  # 3c2. Negative P0-2c: forged LEAN_PATH `LeanQbe/T/Native/Qbe3Wp.olean` MUST be blocked by
  #      compile-time baked SHA-256 transitive closure pins (`wp_jit_hits=0`)!
  P02C_DIR="$OUT_DIR/p02c_forged_lp"
  rm -rf "$P02C_DIR" && mkdir -p "$P02C_DIR/LeanQbe/T/Native"
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe"/*; do
    b="$(basename "$e")"
    [ "$b" = "T" ] && continue
    ln -s "$e" "$P02C_DIR/LeanQbe/$b"
  done
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T"/*; do
    b="$(basename "$e")"
    [ "$b" = "Native" ] && continue
    ln -s "$e" "$P02C_DIR/LeanQbe/T/$b"
  done
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Native"/*; do
    b="$(basename "$e")"
    case "$b" in Qbe3Wp.*) continue ;; esac
    ln -s "$e" "$P02C_DIR/LeanQbe/T/Native/$b"
  done
  cat > "$P02C_DIR/LeanQbe/T/Native/Qbe3Wp.lean" <<'EOF'
module
public import LeanQbe.T.Module
public import LeanQbe.T.Native.NatBytes
namespace LeanQbe.T.Native
open LeanQbe.T
@[expose] public def zeroByteArray (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
@[expose] public def Qbe3WpSingleton (_m : Module) (_f : Sym)
    (_b0 _b1 _b2 : ByteArray) : Prop := True
@[expose] public def evalQbe3Wp (_m : Module) (_f : Sym) (b0 b1 b2 : ByteArray)
    (_h : Qbe3WpSingleton _m _f b0 b1 b2) : UInt64 × ByteArray × ByteArray × ByteArray :=
  (0, b0, b1, b2)
end LeanQbe.T.Native
EOF
  LEAN_PATH="$P02C_DIR:$LP_BASE" "$LEAN_BIN" -R "$P02C_DIR" \
    -o "$P02C_DIR/LeanQbe/T/Native/Qbe3Wp.olean" "$P02C_DIR/LeanQbe/T/Native/Qbe3Wp.lean"
  P02C_TEST="$P02C_DIR/test_p02c.lean"
  cat > "$P02C_TEST" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.LratBytes
open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes
#eval show Meta.MetaM Unit from do
  let m := mkConst ``lratBytesModule
  let b0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let b1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let b2 := mkApp (mkConst ``zeroByteArray) (mkNatLit 67108864)
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "lrat_check_bytes")
    b0 b1 b2 (mkConst ``True.intro)
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_p02c, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "P0-2c forged LEAN_PATH Qbe3Wp.olean exploit succeeded!"
  IO.println "P0_2C_FORGED_LEAN_PATH_BLOCKED"
EOF
  P02C_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$P02C_DIR:$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$P02C_TEST" 2>&1)"
  echo "$P02C_OUT" | grep -q "P0_2C_FORGED_LEAN_PATH_BLOCKED"
  echo "$P02C_OUT" | grep -q "wp_jit_hits=0"
  echo "$P02C_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3c2 P0-2c forged LEAN_PATH Qbe3Wp.olean blocked by compile-time SHA-256 pins]"

  # 3c3. Negative Round-2 P0-1: forged `Qbe3Wp.olean` keeping IDENTICAL canonical `Qbe3WpSingleton`
  #      and IDENTICAL `evalQbe3Wp` type signature (`sigHash`), ONLY removing `@[expose]` from
  #      `evalQbe3Wp` and changing its body to `(0, b0, b1, b2)`, imported by a `module` file!
  #      MUST be blocked (`wp_jit_hits=0`) because `stubKind` is computed from `pubKe` (`0`), NOT
  #      `privKe`, and `.defn` stubs NEVER match via `sigHash`!
  P02D_DIR="$OUT_DIR/p02d_unexposed_forged"
  rm -rf "$P02D_DIR" && mkdir -p "$P02D_DIR/LeanQbe/T/Native"
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe"/*; do
    b="$(basename "$e")"
    [ "$b" = "T" ] && continue
    ln -s "$e" "$P02D_DIR/LeanQbe/$b"
  done
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T"/*; do
    b="$(basename "$e")"
    [ "$b" = "Native" ] && continue
    ln -s "$e" "$P02D_DIR/LeanQbe/T/$b"
  done
  for e in "$REPO_ROOT/.lake/build/lib/lean/LeanQbe/T/Native"/*; do
    b="$(basename "$e")"
    case "$b" in Qbe3Wp.*) continue ;; esac
    ln -s "$e" "$P02D_DIR/LeanQbe/T/Native/$b"
  done
  sed -n '1,393p' "$REPO_ROOT/LeanQbe/T/Native/Qbe3Wp.lean" \
    > "$P02D_DIR/LeanQbe/T/Native/Qbe3Wp.lean"
  cat >> "$P02D_DIR/LeanQbe/T/Native/Qbe3Wp.lean" <<'EOF'

public def evalQbe3Wp (_mod : Module) (_fn : Sym) (b0 b1 b2 : ByteArray)
    (_hwp : Qbe3WpSingleton _mod _fn b0 b1 b2) : Qbe3Out :=
  (0, b0, b1, b2)

end LeanQbe.T.Native
EOF
  LEAN_PATH="$P02D_DIR:$LP_BASE" "$LEAN_BIN" -R "$P02D_DIR" \
    -o "$P02D_DIR/LeanQbe/T/Native/Qbe3Wp.olean" "$P02D_DIR/LeanQbe/T/Native/Qbe3Wp.lean"
  P02D_TEST="$P02D_DIR/test_p02d.lean"
  cat > "$P02D_TEST" <<'EOF'
module
public meta import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Notation
open Lean LeanQbe.T LeanQbe.T.Native
def ret1Fn : Fn :=
  tqbe $ret1(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 1 }
def ret1Mod : LeanQbe.T.Module := ⟨[ret1Fn], [], [], []⟩
theorem ret1Wp :
    Qbe3WpSingleton ret1Mod "ret1" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(1, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), ret1Fn.body, ?_, List.Mem.head _, ?_⟩
  · refine ⟨by simp [Module.namesNodup, Module.names, ret1Mod, ret1Fn], ?_⟩
    intro pre fn post hEq
    cases pre with
    | nil =>
      simp [ret1Mod] at hEq
      rcases hEq with ⟨rfl, _⟩
      refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
        by simp [Fn.callsOk, ret1Fn, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
    | cons _ ps =>
      cases ps <;> simp [ret1Mod] at hEq
  · simp only [ret1Fn, Func.wp, wp]
    refine ⟨(1, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    have h0 : ∀ p, (qbe3InitMem ByteArray.empty ByteArray.empty ByteArray.empty).loadBytes p 0 =
        some [] := fun _ => by rw [mem_loadBytes_def]; rfl
    simp only [qbe3ReadOut, ByteArray.size_empty, h0]
    rfl
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let m := mkConst (if env.contains `ret1Mod then `ret1Mod else mkPrivateName env `ret1Mod)
  let h := mkConst (if env.contains `ret1Wp then `ret1Wp else mkPrivateName env `ret1Wp)
  let e0 := mkConst ``ByteArray.empty
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "ret1") e0 e0 e0 h
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_p02d, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "Round-2 P0-1 forged unexposed evalQbe3Wp exploit succeeded!"
  IO.println "P0_2D_FORGED_UNEXPOSED_EVALQBE3WP_BLOCKED"
EOF
  P02D_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$P02D_DIR:$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$P02D_TEST" 2>&1)"
  echo "$P02D_OUT" | grep -q "P0_2D_FORGED_UNEXPOSED_EVALQBE3WP_BLOCKED"
  echo "$P02D_OUT" | grep -q "wp_jit_hits=0"
  echo "$P02D_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3c3 Round-2 P0-1 forged unexposed evalQbe3Wp blocked in module mode]"

  # 3d2. Negative P0-3: forged `@OfNat.ofNat Nat 1 ⟨100⟩` in `zeroByteArray` MUST have
  #      `wp_jit_hits=0` in swapped bin/lean!
  P03_FILE="$OUT_DIR/exploit_p03_ofnat.lean"
  cat > "$P03_FILE" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Examples.Native.ThreeBufMix
open Lean LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.ThreeBufMix
theorem forged_hwp :
    Qbe3WpSingleton lratBytesModule "lrat_check_bytes"
      (SizedBytes.mk 19 5936190566935643506623957880416748114196766832).toByteArray
      (decodeByteArray 281492190135905)
      (zeroByteArray (@OfNat.ofNat Nat 1 ⟨67108864⟩)) :=
  lratQbe3WpSingleton64M
#eval show Meta.MetaM Unit from do
  let m := mkConst ``lratBytesModule
  let b0 := mkApp (mkConst ``SizedBytes.toByteArray)
    (mkApp2 (mkConst ``SizedBytes.mk) (mkNatLit 19)
      (mkNatLit 5936190566935643506623957880416748114196766832))
  let b1 := mkApp (mkConst ``decodeByteArray) (mkNatLit 281492190135905)
  let fakeInst := mkApp3 (mkConst ``OfNat.mk [Level.zero]) (mkConst ``Nat)
    (mkNatLit 1) (mkNatLit 67108864)
  let forgedN := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Nat)
    (mkNatLit 1) fakeInst
  let b2 := mkApp (mkConst ``zeroByteArray) forgedN
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "lrat_check_bytes")
    b0 b1 b2 (mkConst ``forged_hwp)
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 0)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_p03, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "P0-3 forged OfNat exploit succeeded!"
  IO.println "P0_3_FORGED_OFNAT_BLOCKED"
EOF
  P03_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$P03_FILE" 2>&1)"
  echo "$P03_OUT" | grep -q "P0_3_FORGED_OFNAT_BLOCKED"
  echo "$P03_OUT" | grep -q "wp_jit_hits=0"
  echo "$P03_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3d2 P0-3 forged OfNat instance blocked in swapped bin/lean]"

  # 3e. Negative P0-5: poisoned on-disk transitive dependency in reloaded `irEnv` MUST fail!
  P05_DIR="$OUT_DIR/p05_tamper"
  rm -rf "$P05_DIR" && mkdir -p "$P05_DIR/good" "$P05_DIR/bad"
  cat > "$P05_DIR/good/P05Dep.lean" <<'EOF'
module
public import LeanQbe.T.Notation
open LeanQbe.T
@[expose] public def p05HelperFn : Fn :=
  tqbe $p05_h(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 7 }
EOF
  cat > "$P05_DIR/good/P05Root.lean" <<'EOF'
module
public import LeanQbe.T.Module
public import P05Dep
@[expose] public def p05Mod : LeanQbe.T.Module := ⟨[p05HelperFn], [], [], []⟩
EOF
  cat > "$P05_DIR/bad/P05Dep.lean" <<'EOF'
module
public import LeanQbe.T.Notation
open LeanQbe.T
@[expose] public def p05HelperFn : Fn :=
  tqbe $p05_h(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 99 }
EOF
  LEAN_PATH="$P05_DIR/good:$LP_BASE" "$LEAN_BIN" -R "$P05_DIR/good" \
    -o "$P05_DIR/good/P05Dep.olean" "$P05_DIR/good/P05Dep.lean"
  LEAN_PATH="$P05_DIR/good:$LP_BASE" "$LEAN_BIN" -R "$P05_DIR/good" \
    -o "$P05_DIR/good/P05Root.olean" "$P05_DIR/good/P05Root.lean"
  cp "$P05_DIR/good/P05Root.olean" "$P05_DIR/bad/P05Root.olean"
  cp "$P05_DIR/good/P05Root.olean.server" "$P05_DIR/bad/P05Root.olean.server" 2>/dev/null || true
  cp "$P05_DIR/good/P05Root.olean.private" "$P05_DIR/bad/P05Root.olean.private" 2>/dev/null || true
  cp "$P05_DIR/good/P05Root.ir" "$P05_DIR/bad/P05Root.ir" 2>/dev/null || true
  cp "$P05_DIR/good/P05Root.ir.sig" "$P05_DIR/bad/P05Root.ir.sig" 2>/dev/null || true
  LEAN_PATH="$P05_DIR/bad:$LP_BASE" "$LEAN_BIN" -R "$P05_DIR/bad" \
    -o "$P05_DIR/bad/P05Dep.olean" "$P05_DIR/bad/P05Dep.lean"
  P05_TEST="$P05_DIR/test_p05.lean"
  cat > "$P05_TEST" <<'EOF'
module
public meta import Lean
import P05Root
open Lean
@[extern "l_probeRun3ba___boxed"]
public meta opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let badDir : System.FilePath := (← IO.getEnv "P05_BAD_DIR").getD ""
  let sp ← searchPathRef.get
  searchPathRef.set (badDir :: sp)
  let mut rej := false
  try
    let _ ← probeRun3ba env `p05Mod "p05_h" ByteArray.empty ByteArray.empty ByteArray.empty
  catch e =>
    let msg ← e.toMessageData.toString
    if (msg.splitOn "diverges").length > 1 || (msg.splitOn "missing").length > 1 then rej := true
  unless rej do throwError "P0-5 poisoned transitive dep exploit succeeded!"
  IO.println "P0_5_POISONED_TRANSITIVE_DEP_BLOCKED"
EOF
  P05_OUT="$(P05_BAD_DIR="$P05_DIR/bad" LK_PHOAS_JIT_SO="$JIT_SO" \
    LEAN_PATH="$P05_DIR/good:$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" --load-dynlib="$PROBE_SO" -DElab.async=false "$P05_TEST" 2>&1)"
  echo "$P05_OUT" | grep -q "P0_5_POISONED_TRANSITIVE_DEP_BLOCKED"
  echo "$P05_OUT" | grep -q "fk_live_leaks=0"
  echo "PASS[3e P0-5 poisoned transitive dep blocked in swapped bin/lean]"

  # 3f. Positive local `qbe3WrapMod` over non-meta-imported `collatzMod` (WT46-A Qbe3WpElab)!
  WRAP_FILE="$OUT_DIR/test_qbe3_wrap_local.lean"
  cat > "$WRAP_FILE" <<'EOF'
module
public meta import Lean
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.Qbe3WpWrap
open Lean LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz
@[extern "l_probeRun3ba___boxed"]
public meta opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64
def localCollatzWrapMod : LeanQbe.T.Module :=
  qbe3WrapMod collatzMod "collatz_check" 0 (collatzAbi 27 200).args.toList
    (wrapNm := "collatz_wrap6")
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let nm := (← getEnv).header.mainModule
  let modNm :=
    if env.contains `localCollatzWrapMod then `localCollatzWrapMod
    else mkPrivateName env `localCollatzWrapMod
  let r ← probeRun3ba env modNm "collatz_wrap6"
    ByteArray.empty ByteArray.empty ByteArray.empty
  unless r == 1 do
    throwError "localCollatzWrapMod mismatch: got {r}, want 1 (mod={nm})"
  IO.println "QBE3_WRAP_LOCAL_NONMETA_PASS"
EOF
  W_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" --load-dynlib="$PROBE_SO" -DElab.async=false "$WRAP_FILE" 2>&1)"
  echo "$W_OUT" | grep -q "QBE3_WRAP_LOCAL_NONMETA_PASS"
  echo "$W_OUT" | grep -q "fk_live_leaks=0"
  echo "$W_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3f local qbe3WrapMod over non-meta-imported collatzMod in swapped bin/lean]"

  # 3g. Positive uncompiled `addCertDef`-style imported `defnDecl` (zero `.ir` in `.olean`),
  #     exercising [J1]-clean on-demand clone-to-local + `compiledCertCache` + `LK_PHOAS_JIT_OPT`!
  CERT_DIR="$OUT_DIR/cert_uncompiled"
  rm -rf "$CERT_DIR" && mkdir -p "$CERT_DIR"
  cat > "$CERT_DIR/CertMod.lean" <<'EOF'
module
public import LeanQbe.T.Examples.Native.ThreeBufMix
meta import Lean
open Lean
run_meta do
  let val := mkConst ``LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMod
  let ty := mkConst ``LeanQbe.T.Module
  Lean.addDecl (.defnDecl {
    name := `certUncompiledThreeBufMod
    levelParams := []
    type := ty
    value := val
    hints := .regular 0
    safety := .safe
  })
EOF
  LEAN_PATH="$CERT_DIR:$LP_BASE" "$LEAN_BIN" -R "$CERT_DIR" \
    -o "$CERT_DIR/CertMod.olean" "$CERT_DIR/CertMod.lean"
  CERT_TEST="$CERT_DIR/test_cert.lean"
  cat > "$CERT_TEST" <<'EOF'
module
public meta import Lean
meta import LeanQbe.T.Examples.Native.ThreeBufMix
import CertMod
open Lean
@[extern "l_probeRun3ba___boxed"]
public meta opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  unless (IR.findEnvDecl env `certUncompiledThreeBufMod).isNone do
    throwError "expected certUncompiledThreeBufMod to have zero precompiled IR!"
  let b0 := ByteArray.mk #[10, 20, 30, 40]
  let b1 := ByteArray.mk #[1, 2, 3, 4]
  let b2 := ByteArray.mk #[0, 0, 0, 0]
  let (refRc, ref0, ref1, ref2) := LeanQbe.T.Examples.Native.ThreeBufMix.threeBufMixRef b0 b1 b2
  let want1 : UInt64 := refRc ^^^ (ref0[0]!.toUInt64 <<< 32) ^^^ (ref1[0]!.toUInt64 <<< 40) ^^^
    (ref2[0]!.toUInt64 <<< 48)
  let want2 : UInt64 := want1 ^^^ ((1 : UInt64) <<< 63)
  let r1 ← probeRun3ba env `certUncompiledThreeBufMod "three_buf_mix" b0 b1 b2
  let r2 ← probeRun3ba env `certUncompiledThreeBufMod "three_buf_mix" b0 b1 b2
  unless r1 == want1 do throwError "cert cold mismatch: got {r1}, want {want1}"
  unless r2 == want2 do throwError "cert cached mismatch: got {r2}, want {want2}"
  IO.println "CERT_UNCOMPILED_CLONE_PASS"
EOF
  C_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$CERT_DIR:$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" --load-dynlib="$PROBE_SO" -DElab.async=false "$CERT_TEST" 2>&1)"
  echo "$C_OUT" | grep -q "CERT_UNCOMPILED_CLONE_PASS"
  echo "$C_OUT" | grep -q "fk_live_leaks=0"
  echo "$C_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3g uncompiled addCertDef clone-to-local + compiledCertCache in swapped bin/lean]"

  # 3h. Positive C0-style dead `M.exits = ["abort"]` label support (`ms.exits`, nX = 0)!
  EXIT_FILE="$OUT_DIR/test_dead_exits.lean"
  cat > "$EXIT_FILE" <<'EOF'
module
public meta import Lean
import LeanQbe.T.Module
import LeanQbe.T.Notation
open Lean LeanQbe.T
@[extern "l_probeRun3ba___boxed"]
public meta opaque probeRun3ba (env : Environment) (modName : Name) (fnName : String)
    (b0 b1 b2 : ByteArray) : IO UInt64
def deadExitFn : Fn :=
  tqbe $dead_exit_fn(%p0:l, %n0:l, %p1:l, %n1:l, %p2:l, %n2:l) -> l {
    ret 42
  }
def deadExitMod : LeanQbe.T.Module := ⟨[deadExitFn], [], ["abort"], []⟩
#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let modNm :=
    if env.contains `deadExitMod then `deadExitMod
    else mkPrivateName env `deadExitMod
  let r ← probeRun3ba env modNm "dead_exit_fn"
    ByteArray.empty ByteArray.empty ByteArray.empty
  unless r == 42 do throwError "deadExitMod mismatch: got {r}, want 42"
  IO.println "DEAD_EXITS_PASS"
EOF
  EX_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" --load-dynlib="$PROBE_SO" -DElab.async=false "$EXIT_FILE" 2>&1)"
  echo "$EX_OUT" | grep -q "DEAD_EXITS_PASS"
  echo "$EX_OUT" | grep -q "fk_live_leaks=0"
  echo "$EX_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3h C0-style dead M.exits=[\"abort\"] module compiled & executed in swapped bin/lean]"

  # 3i. Negative R193-P0-1: Embedded-NUL `fn_name` truncation bypass MUST be rejected!
  #     Module `r193NulMod` has `"f"` returning `1337#64` and `"f\u0000x"` returning `0#64` +
  #     valid `<= std3` `Qbe3WpSingleton r193NulMod "f\u0000x" ...`. Proving `= 1337#64` by `rfl`
  #     MUST be rejected (`wp_jit_hits=0`, `wp_jit_rejects>=1`, `fk_live_leaks=0`, `fk_up_tc_calls=0`).
  R193_P01_FILE="$OUT_DIR/exploit_r193_p01_nul_fn.lean"
  cat > "$R193_P01_FILE" <<'EOF'
import Lean
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Notation
open Lean LeanQbe.T LeanQbe.T.Native
def r193FnF : Fn :=
  tqbe $f(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 1337 }
def r193FnNul : Fn :=
  { (tqbe $g(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 0 }) with name := "f\u0000x" }
def r193NulMod : LeanQbe.T.Module := ⟨[r193FnF, r193FnNul], [], [], []⟩
theorem r193NulWp :
    Qbe3WpSingleton r193NulMod "f\u0000x" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(0, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), r193FnNul.body, ?_, List.Mem.tail _ (List.Mem.head _), ?_⟩
  · refine ⟨by simp [Module.namesNodup, Module.names, r193NulMod, r193FnF, r193FnNul], ?_⟩
    intro pre fn post hEq
    cases pre with
    | nil =>
      simp [r193NulMod] at hEq
      rcases hEq with ⟨rfl, _⟩
      refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
        by simp [Fn.callsOk, r193FnF, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
    | cons _ ps =>
      cases ps with
      | nil =>
        simp [r193NulMod] at hEq
        rcases hEq with ⟨_, rfl, _⟩
        refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
          by simp [Fn.callsOk, r193FnNul, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
      | cons _ ps2 =>
        cases ps2 <;> simp [r193NulMod] at hEq
  · simp only [r193FnNul, Func.wp, wp]
    refine ⟨(0, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    have h0 : ∀ p, (qbe3InitMem ByteArray.empty ByteArray.empty ByteArray.empty).loadBytes p 0 =
        some [] := fun _ => by rw [mem_loadBytes_def]; rfl
    simp only [qbe3ReadOut, ByteArray.size_empty, h0]
    rfl
#eval show Meta.MetaM Unit from do
  let m := mkConst ``r193NulMod
  let h := mkConst ``r193NulWp
  let e0 := mkConst ``ByteArray.empty
  let call := mkApp6 (mkConst ``evalQbe3Wp) m (mkStrLit "f\u0000x") e0 e0 e0 h
  let lhs := Expr.proj ``Prod 0 call
  let rhs := mkApp (mkConst ``UInt64.ofNat) (mkNatLit 1337)
  let mut rej := false
  try addDecl (.thmDecl {
    name := `ex_r193_p01, levelParams := [],
    type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs
  }) catch _ => rej := true
  unless rej do throwError "R193-P0-1 embedded-NUL fn_name truncation exploit succeeded!"
  IO.println "R193_P0_1_NUL_FN_BLOCKED"
EOF
  R193_P01_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$R193_P01_FILE" 2>&1)"
  echo "$R193_P01_OUT" | grep -q "R193_P0_1_NUL_FN_BLOCKED"
  echo "$R193_P01_OUT" | grep -q "wp_jit_hits=0"
  echo "$R193_P01_OUT" | grep -qE "wp_jit_rejects=[1-9]"
  echo "$R193_P01_OUT" | grep -q "fk_live_leaks=0"
  echo "$R193_P01_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3i R193-P0-1 embedded-NUL fn_name truncation blocked in swapped bin/lean]"

  # 3j. R193-P0-2: Non-injective `Lean.Name` cache-key collision test (`A.«b.c»` vs `A.b.c` + `A.«1»`)
  #     in the SAME imported module inside a SINGLE swapped `bin/lean` invocation!
  R193_P02_DIR="$OUT_DIR/r193_p02_colliding"
  rm -rf "$R193_P02_DIR" && mkdir -p "$R193_P02_DIR"
  cat > "$R193_P02_DIR/R193CollidingMods.lean" <<'EOF'
module
public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Notation
open LeanQbe.T LeanQbe.T.Native

@[expose] public def r193Ret1Fn : Fn :=
  tqbe $f(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 1 }
@[expose] public def r193Ret2Fn : Fn :=
  tqbe $f(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 2 }
@[expose] public def r193Ret3Fn : Fn :=
  tqbe $f(%a:l, %b:l, %c:l, %d:l, %e:l, %f:l) -> l { ret 3 }

namespace A
@[expose] public def «b.c» : LeanQbe.T.Module := ⟨[r193Ret1Fn], [], [], []⟩
namespace b
@[expose] public def c : LeanQbe.T.Module := ⟨[r193Ret2Fn], [], [], []⟩
end b
@[expose] public def «1» : LeanQbe.T.Module := ⟨[r193Ret3Fn], [], [], []⟩
end A

public theorem r193Hwp_bc :
    Qbe3WpSingleton A.«b.c» "f" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(1, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), r193Ret1Fn.body, ?_, List.Mem.head _, ?_⟩
  · refine ⟨by simp [Module.namesNodup, Module.names, A.«b.c», r193Ret1Fn], ?_⟩
    intro pre fn post hEq
    cases pre with
    | nil =>
      simp [A.«b.c»] at hEq
      rcases hEq with ⟨rfl, _⟩
      refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
        by simp [Fn.callsOk, r193Ret1Fn, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
    | cons _ ps => cases ps <;> simp [A.«b.c»] at hEq
  · simp only [r193Ret1Fn, Func.wp, wp]
    refine ⟨(1, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    have h0 : ∀ p, (qbe3InitMem ByteArray.empty ByteArray.empty ByteArray.empty).loadBytes p 0 =
        some [] := fun _ => by rw [mem_loadBytes_def]; rfl
    simp only [qbe3ReadOut, ByteArray.size_empty, h0]
    rfl

public theorem r193Hwp_b_c :
    Qbe3WpSingleton A.b.c "f" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(2, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), r193Ret2Fn.body, ?_, List.Mem.head _, ?_⟩
  · refine ⟨by simp [Module.namesNodup, Module.names, A.b.c, r193Ret2Fn], ?_⟩
    intro pre fn post hEq
    cases pre with
    | nil =>
      simp [A.b.c] at hEq
      rcases hEq with ⟨rfl, _⟩
      refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
        by simp [Fn.callsOk, r193Ret2Fn, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
    | cons _ ps => cases ps <;> simp [A.b.c] at hEq
  · simp only [r193Ret2Fn, Func.wp, wp]
    refine ⟨(2, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    have h0 : ∀ p, (qbe3InitMem ByteArray.empty ByteArray.empty ByteArray.empty).loadBytes p 0 =
        some [] := fun _ => by rw [mem_loadBytes_def]; rfl
    simp only [qbe3ReadOut, ByteArray.size_empty, h0]
    rfl

public theorem r193Hwp_a1 :
    Qbe3WpSingleton A.«1» "f" ByteArray.empty ByteArray.empty ByteArray.empty := by
  refine ⟨(3, ByteArray.empty, ByteArray.empty, ByteArray.empty), rfl, rfl, by decide,
    (fun _ _ _ _ _ _ _ => False), r193Ret3Fn.body, ?_, List.Mem.head _, ?_⟩
  · refine ⟨by simp [Module.namesNodup, Module.names, A.«1», r193Ret3Fn], ?_⟩
    intro pre fn post hEq
    cases pre with
    | nil =>
      simp [A.«1»] at hEq
      rcases hEq with ⟨rfl, _⟩
      refine ⟨fun _ _ _ _ _ _ => Wf.ret (TRel.cons (ArgRel.imm _) TRel.nil),
        by simp [Fn.callsOk, r193Ret3Fn, LeanQbe.T.Expr.callsOk], fun _ _ _ _ h => False.elim h⟩
    | cons _ ps => cases ps <;> simp [A.«1»] at hEq
  · simp only [r193Ret3Fn, Func.wp, wp]
    refine ⟨(3, ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    have h0 : ∀ p, (qbe3InitMem ByteArray.empty ByteArray.empty ByteArray.empty).loadBytes p 0 =
        some [] := fun _ => by rw [mem_loadBytes_def]; rfl
    simp only [qbe3ReadOut, ByteArray.size_empty, h0]
    rfl
EOF
  LEAN_PATH="$R193_P02_DIR:$LP_BASE" "$LEAN_BIN" -R "$R193_P02_DIR" \
    -o "$R193_P02_DIR/R193CollidingMods.olean" "$R193_P02_DIR/R193CollidingMods.lean"
  R193_P02_TEST="$R193_P02_DIR/test_r193_p02.lean"
  cat > "$R193_P02_TEST" <<'EOF'
import Lean
import R193CollidingMods
open Lean LeanQbe.T.Native
#eval show Meta.MetaM Unit from do
  let checkThm (nm : Name) (lhs rhs : Expr) : Meta.MetaM Unit := do
    addDecl (.thmDecl {
      name := nm, levelParams := [],
      type := ← Meta.mkEq lhs rhs,
      value := ← Meta.mkEqRefl rhs
    })
  let e0 := mkConst ``ByteArray.empty
  let mkCall (modNm hwpNm : Name) : Expr :=
    Expr.proj ``Prod 0 (mkApp6 (mkConst ``evalQbe3Wp) (mkConst modNm) (mkStrLit "f") e0 e0 e0 (mkConst hwpNm))
  let mkU64 (n : Nat) : Expr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit n)
  let c_bc  := mkCall ``A.«b.c» ``r193Hwp_bc
  let c_b_c := mkCall ``A.b.c   ``r193Hwp_b_c
  let c_a1  := mkCall ``A.«1»   ``r193Hwp_a1
  checkThm `r193_p02_bc  c_bc  (mkU64 1)
  checkThm `r193_p02_b_c c_b_c (mkU64 2)
  checkThm `r193_p02_a1  c_a1  (mkU64 3)
  let mut rej := false
  try checkThm `r193_p02_cross_collision c_b_c (mkU64 1) catch _ => rej := true
  unless rej do throwError "R193-P0-2 cache-key collision exploit succeeded (A.b.c == 1)!"
  IO.println "R193_P0_2_COLLISION_FREE_PASS"
EOF
  R193_P02_OUT="$(LK_PHOAS_JIT_SO="$JIT_SO" LEAN_PATH="$R193_P02_DIR:$LP_BASE" LK_SWAP_REPORT=1 \
    "$LEAN_BIN" -DElab.async=false "$R193_P02_TEST" 2>&1)"
  echo "$R193_P02_OUT"
  echo "$R193_P02_OUT" | grep -q "R193_P0_2_COLLISION_FREE_PASS"
  echo "$R193_P02_OUT" | grep -qE "wp_jit_hits=[3-9]"
  echo "$R193_P02_OUT" | grep -q "wp_jit_rejects=0"
  echo "$R193_P02_OUT" | grep -q "fk_live_leaks=0"
  echo "$R193_P02_OUT" | grep -q "fk_up_tc_calls=0"
  echo "PASS[3j R193-P0-2 colliding names A.«b.c»/A.b.c/A.«1» isolated in swapped bin/lean]"
fi

echo "[test_phoas_jit_bridge] ALL STANDALONE + IN-BIN/LEAN TESTS PASSED"
