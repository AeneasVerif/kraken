/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RealizeRoCommon
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free Dual-Arch Native Realization Suite (`LkTypeCheckerAccelCommon`)

Architecture-neutral (`0` `Amd64`/`Arm64`/`Kraken.{X64,AArch64}` imports, `<= std3`, `0`
`@[extern]`) native test driver and stratified `wpRoInd` certificate for the upstreamable C++0
TypeChecker native-acceleration hook (`TypeChecker/AccelHook.lean`):

1. **Compile-time dual arch-isolation guard** (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. **Closed 22-function real 8-byte function-pointer (`fnAddr` + `callInd`) C++0 module
   `lkTcNativeMod`**:
   - Unchanged `Runtime`/`Env` primitives (`lk_is_scalar`, `lk_obj_tag`, `lk_ctor_get`,
     `lk_expr_data`, `lk_inc_n`, `lk_inc`, `lk_dec_ref_inline`, `lk_hash_u64`,
     `lk_expr_is_ground`, `lk_whnf_cache_lookup`) + 2-line `lk_dec` wrapper onto
     `lk_dec_ref_inline`,
   - Unchanged `TypeChecker/AccelHook` C++0 functions (`lk_cpp0_accel_hooks_init`,
     `lk_cpp0_whnf_cache_put_ground`, `lk_cpp0_try_reduce_accel`, `lk_cpp0_whnf_core_accel`),
   - Real 8-byte callback targets (`tc_test_accel_cb`, `tc_test_fallback_cb`),
   - Modular 7-scenario native driver (`tc_init_obj4`, `tc_init_arena`, `tc_run_s1_4`,
     `tc_run_s5_7`, `lk_tc_accel_native_drv`) exercising all 7 critical scenarios (null
     pass-through, contradictory-`lctx` non-ground reject, re-entrancy guard blocking, callback
     miss + `ScopedAccelGuard` restore, defensive non-ground return + `scoped_obj_ref` RAII
     `lk_dec` `2 → 1`, verified Mode-V callback hit + ground cache store, and cache hit parity)
     returning bit-packed `obs.rc = 0x12117F#64`!
3. **Stratified `wpRoInd` Proofs (`StratifiedFnsOk`) & Direct `RoHostBuildOk` Realization
   (`lkTcNative_realize_spec`)** shared by `LkTypeCheckerAccelX64Test`
   (`Amd64.Native.byteSemRoRel`) and `LkTypeCheckerAccelArm64Test` (`Arm64.Native.byteSemRoRel`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.LkTypeCheckerAccelCommon

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.AsmV2 LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "LkTypeCheckerAccelCommon"
  checkEnvNoX64OrVll "LkTypeCheckerAccelCommon"
end

/-! ## 2. C++0 Test Callbacks, `lk_dec` Bridge, & Modular 7-Scenario Native Driver -/

@[expose] public section

lk_cpp0! lkTcNativeDrvSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_tc_accel.hpp\"

extern \"C\" {
  void lk_cpp0_accel_hooks_init(
      lean::AccelHooks *hooks, lean::AccelReduceCb cb, void *cb_ctx, u32 wp_mode);
  u64 lk_cpp0_try_reduce_accel(
      LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e);
  u64 lk_cpp0_whnf_core_accel(
      LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e,
      lean::FallbackWhnfCb fallback_cb, void *fallback_ctx);
}

/* Thin wrapper delegating non-freeing `lk_dec` directly to verified `lk_dec_ref_inline`. */
extern \"C\" u32 lk_dec(LkRuntime *rt, u64 o) {
  lk_dec_ref_inline(o);
  return 0u;
}

extern \"C\" u64 tc_test_accel_cb(LkRuntime *rt, LkWhnfCtx *ctx, u64 e, void *cb_ctx) {
  u64 *cfg = static_cast<u64 *>(cb_ctx);
  if (e == cfg[0ULL]) {
    return cfg[1ULL];
  }
  if (e == cfg[2ULL]) {
    return cfg[3ULL];
  }
  return 0ULL;
}

extern \"C\" u64 tc_test_fallback_cb(LkRuntime *rt, LkWhnfCtx *ctx, u64 e, void *fb_ctx) {
  u64 *fp = static_cast<u64 *>(fb_ctx);
  return *fp;
}

extern \"C\" void tc_init_obj4(u64 p, u64 w0, u64 w1, u64 w2, u64 w3) {
  *reinterpret_cast<u64 *>(p)          = w0;
  *reinterpret_cast<u64 *>(p + 8ULL)   = w1;
  *reinterpret_cast<u64 *>(p + 16ULL)  = w2;
  *reinterpret_cast<u64 *>(p + 24ULL)  = w3;
}

extern \"C\" void tc_init_arena(u64 arena) {
  u64 a = arena + (arena & 1ULL);
  u64 pArg       = a + 16ULL;
  u64 pApp       = a + 48ULL;
  u64 pNgApp     = a + 88ULL;
  u64 pRes       = a + 128ULL;
  u64 pMissApp   = a + 168ULL;
  u64 pBadRetApp = a + 208ULL;
  u64 pBadRetObj = a + 248ULL;
  LkWhnfCtx *ctx         = reinterpret_cast<LkWhnfCtx *>(arena + 336ULL);
  LkWhnfCacheEntry *slot = reinterpret_cast<LkWhnfCacheEntry *>(arena + 432ULL);
  u64 *cb_cfg            = reinterpret_cast<u64 *>(arena + 456ULL);
  u64 *fb_cfg            = reinterpret_cast<u64 *>(arena + 488ULL);

  u64 hdrArg = (24ULL << 32ULL) | (1ULL << 48ULL) | (9ULL << 56ULL);
  u64 hdrApp = (32ULL << 32ULL) | (2ULL << 48ULL) | (5ULL << 56ULL);
  u64 hdrSh2 = 2ULL | (32ULL << 32ULL) | (2ULL << 48ULL) | (5ULL << 56ULL);

  *reinterpret_cast<u64 *>(pArg)         = hdrArg;
  *reinterpret_cast<u64 *>(pArg + 8ULL)  = 1ULL;
  *reinterpret_cast<u64 *>(pArg + 16ULL) = 0x1111ULL;

  tc_init_obj4(pApp,       hdrApp, 1ULL, pArg, 0x2222ULL);
  tc_init_obj4(pNgApp,     hdrApp, 1ULL, pArg, 0x0000010000003333ULL);
  tc_init_obj4(pRes,       hdrApp, 1ULL, pArg, 0x4444ULL);
  tc_init_obj4(pMissApp,   hdrApp, 1ULL, pArg, 0x5555ULL);
  tc_init_obj4(pBadRetApp, hdrApp, 1ULL, pArg, 0x6666ULL);
  tc_init_obj4(pBadRetObj, hdrSh2, 1ULL, pArg, 0x0000010000007777ULL);

  slot[0ULL].key = 0ULL;
  slot[0ULL].val = 0ULL;
  slot[0ULL].state = 0ULL;
  ctx->env = nullptr;
  ctx->whnf_cache.entries = slot;
  ctx->whnf_cache.cap = 1ULL;
  ctx->whnf_cache.len = 0ULL;
  ctx->last_err = 0u;
  ctx->use_cache = 1u;
  ctx->cached_env = nullptr;
  ctx->cached_ver = 0ULL;

  cb_cfg[0ULL] = pApp;
  cb_cfg[1ULL] = pRes;
  cb_cfg[2ULL] = pBadRetApp;
  cb_cfg[3ULL] = pBadRetObj;
  *fb_cfg = 0xFACEULL;
}

extern \"C\" u64 tc_run_s1_4(u64 arena) {
  u64 a = arena + (arena & 1ULL);
  u64 pApp     = a + 48ULL;
  u64 pNgApp   = a + 88ULL;
  u64 pMissApp = a + 168ULL;
  lean::AccelHooks *hooks = reinterpret_cast<lean::AccelHooks *>(arena + 288ULL);
  LkWhnfCtx *ctx          = reinterpret_cast<LkWhnfCtx *>(arena + 336ULL);
  u64 *cb_cfg             = reinterpret_cast<u64 *>(arena + 456ULL);
  u64 *fb_cfg             = reinterpret_cast<u64 *>(arena + 488ULL);

  /* Scenario 1: Null callback pass-through -> delegates cleanly to fallback. */
  lk_cpp0_accel_hooks_init(hooks, nullptr, cb_cfg, 1u);
  u64 r1 = lk_cpp0_whnf_core_accel(nullptr, ctx, hooks, pApp, &tc_test_fallback_cb, fb_cfg);
  u64 b0 = (r1 == 0xFACEULL) ? 1ULL : 0ULL;

  /* Install verified Mode-V callback via real 8-byte function pointer. */
  lk_cpp0_accel_hooks_init(hooks, &tc_test_accel_cb, cb_cfg, 1u);

  /* Scenario 2: Contradictory-lctx non-ground Expr rejected BEFORE callback. */
  u64 r2 = lk_cpp0_whnf_core_accel(nullptr, ctx, hooks, pNgApp, &tc_test_fallback_cb, fb_cfg);
  u64 b1 = (r2 == 0xFACEULL && hooks->in_accel_hook == 0u) ? 1ULL : 0ULL;

  /* Scenario 3: Active re-entrancy guard blocks nested invocation. */
  hooks->in_accel_hook = 1u;
  u64 r3 = lk_cpp0_try_reduce_accel(nullptr, ctx, hooks, pApp);
  u32 g3 = hooks->in_accel_hook;
  hooks->in_accel_hook = 0u;
  u64 b2 = (r3 == 0ULL && g3 == 1u) ? 1ULL : 0ULL;

  /* Scenario 4: Callback miss + ScopedAccelGuard RAII restore + fallback delegation. */
  u64 r4 = lk_cpp0_whnf_core_accel(nullptr, ctx, hooks, pMissApp, &tc_test_fallback_cb, fb_cfg);
  u64 b3 = (r4 == 0xFACEULL && hooks->in_accel_hook == 0u) ? 1ULL : 0ULL;

  return b0 | (b1 << 1ULL) | (b2 << 2ULL) | (b3 << 3ULL);
}

extern \"C\" u64 tc_run_s5_7(u64 arena) {
  u64 a = arena + (arena & 1ULL);
  u64 pApp       = a + 48ULL;
  u64 pRes       = a + 128ULL;
  u64 pBadRetApp = a + 208ULL;
  u64 pBadRetObj = a + 248ULL;
  lean::AccelHooks *hooks = reinterpret_cast<lean::AccelHooks *>(arena + 288ULL);
  LkWhnfCtx *ctx          = reinterpret_cast<LkWhnfCtx *>(arena + 336ULL);
  u64 *fb_cfg             = reinterpret_cast<u64 *>(arena + 488ULL);

  /* Scenario 5: Defensive non-ground callback return + scoped_obj_ref RAII lk_dec (2 -> 1). */
  u64 r5 = lk_cpp0_try_reduce_accel(nullptr, ctx, hooks, pBadRetApp);
  u64 bad_rc = (*reinterpret_cast<u64 *>(pBadRetObj)) & 0xFFFFFFFFULL;
  u64 b4 = (r5 == 0ULL && bad_rc == 1ULL && hooks->in_accel_hook == 0u) ? 1ULL : 0ULL;

  /* Scenario 6: Verified Mode-V callback hit + ScopedAccelGuard restore + ground cache store. */
  u64 r6 = lk_cpp0_whnf_core_accel(nullptr, ctx, hooks, pApp, &tc_test_fallback_cb, fb_cfg);
  u64 b5 = (r6 == pRes && hooks->in_accel_hook == 0u) ? 1ULL : 0ULL;

  /* Scenario 7: Ground WHNF cache hit parity (returns pRes, hits stays 1!). */
  u64 r7 = lk_cpp0_whnf_core_accel(nullptr, ctx, hooks, pApp, &tc_test_fallback_cb, fb_cfg);
  u64 b6 = (r7 == pRes && hooks->hits == 1ULL) ? 1ULL : 0ULL;

  return (b4 << 4ULL) | (b5 << 5ULL) | (b6 << 6ULL) |
         (hooks->hits << 8ULL) | (hooks->misses << 12ULL) |
         (hooks->rejected << 16ULL) | (ctx->whnf_cache.len << 20ULL);
}

extern \"C\" u64 lk_tc_accel_native_drv(u64 arena) {
  tc_init_arena(arena);
  u64 m1 = tc_run_s1_4(arena);
  u64 m2 = tc_run_s5_7(arena);
  return m1 | m2;
}
"

/-- Closed 22-function stratified module with REAL 8-byte function pointer `.fnAddr` + `.callInd`
(`0` externs, `0` exits, `0` `.rodata`, `0` `call_table`s). -/
def lkTcNativeFns : List Fn :=
  [ lk_is_scalar, lk_obj_tag, lk_ctor_get, lk_expr_data
  , lk_inc_n, lk_inc, lk_dec_ref_inline, lk_dec
  , lk_hash_u64, lk_expr_is_ground, lk_whnf_cache_lookup
  , lk_cpp0_accel_hooks_init, lk_cpp0_whnf_cache_put_ground
  , tc_test_accel_cb, tc_test_fallback_cb
  , lk_cpp0_try_reduce_accel, lk_cpp0_whnf_core_accel
  , tc_init_obj4, tc_init_arena, tc_run_s1_4, tc_run_s5_7
  , lk_tc_accel_native_drv ]

def lkTcNativeMod : LeanQbe.T.Module :=
  { fns := lkTcNativeFns, externs := [], exits := [], rodata := [] }

def expectedTcAccelRc : BitVec 64 := 0x12117F#64

def tcIndBudgetVal : Nat := 512

def lkTcNativeCtx : CompileCtx :=
  CompileCtx.roInd [] [] ["tc_test_accel_cb", "tc_test_fallback_cb"] tcIndBudgetVal

def lkTcNativeExports : List Sym :=
  ["tc_test_accel_cb", "tc_test_fallback_cb", "lk_tc_accel_native_drv"]

def lkTcNativeAbi : NativeAbi :=
  { args := #[.scratchPtr 0], scratch := #[512], outs := #[] }

def lkTcNativeDom : NativeDom :=
  fun ins => nativeArenaDom lkTcNativeAbi maxNativeArenaBytes ins && decide (ins.size = 0)

def lkTcNativePost : NativePost :=
  fun _ obs => obs.rc = expectedTcAccelRc ∧ obs.outs = #[]

/-- Target-generic single-chunk `DirectCertGen` builder (`maxBound = 4096`) for `lkTcNativeMod`. -/
def mkLkTcNativeCert (T : Target) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hdir : compileModuleGenDirectAux lkTcNativeCtx T.toIsa T.frame.raBytes [] [] 0
      lkTcNativeMod.fns hints = .ok (code, bounds))
    (hble : bounds.all (fun q => Nat.ble q.2 4096) = true) :
    DirectCertGen T lkTcNativeCtx lkTcNativeMod [] [] 0 4096 :=
  DirectCertGen.ofSingle hints code bounds hdir
    (fun p hp => Nat.le_of_ble_eq_true (List.all_eq_true.mp hble p hp))

#guard lkTcNativeMod.fns.length == 22
#guard (lkTcNativeMod.fns.map Fn.name).eraseDups.length == 22

end

/-! ## 3. Shared Arena Predicates, Helper Specs, & Modular WP Proofs -/

private def hdrArg : LeanObjHdr := { rc := 0#32, csSz := 24#16, other := 1#8, tag := 9#8 }
private def hdrApp : LeanObjHdr := { rc := 0#32, csSz := 32#16, other := 2#8, tag := 5#8 }
private def hdrSh2 : LeanObjHdr := { rc := 2#32, csSz := 32#16, other := 2#8, tag := 5#8 }
private def hdrSh1 : LeanObjHdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 5#8 }

private def tcObjsMem (arena : BitVec 64) : Mem 64 → Prop :=
  let a := arena + (arena &&& 1#64)
  let pArg       := a + 16#64
  let pApp       := a + 48#64
  let pNgApp     := a + 88#64
  let pRes       := a + 128#64
  let pMissApp   := a + 168#64
  let pBadRetApp := a + 208#64
  (LeanObjHdr.bytesRep.atPtr pArg hdrArg ⋆ cell64 (pArg + 8#64) 1#64 ⋆
    cell64 (pArg + 16#64) 0x1111#64) ⋆
  (LeanObjHdr.bytesRep.atPtr pApp hdrApp ⋆ cell64 (pApp + 8#64) 1#64 ⋆
    cell64 (pApp + 16#64) pArg ⋆ cell64 (pApp + 24#64) 0x2222#64) ⋆
  (LeanObjHdr.bytesRep.atPtr pNgApp hdrApp ⋆ cell64 (pNgApp + 8#64) 1#64 ⋆
    cell64 (pNgApp + 16#64) pArg ⋆ cell64 (pNgApp + 24#64) 0x0000010000003333#64) ⋆
  (LeanObjHdr.bytesRep.atPtr pRes hdrApp ⋆ cell64 (pRes + 8#64) 1#64 ⋆
    cell64 (pRes + 16#64) pArg ⋆ cell64 (pRes + 24#64) 0x4444#64) ⋆
  (LeanObjHdr.bytesRep.atPtr pMissApp hdrApp ⋆ cell64 (pMissApp + 8#64) 1#64 ⋆
    cell64 (pMissApp + 16#64) pArg ⋆ cell64 (pMissApp + 24#64) 0x5555#64) ⋆
  (LeanObjHdr.bytesRep.atPtr pBadRetApp hdrApp ⋆ cell64 (pBadRetApp + 8#64) 1#64 ⋆
    cell64 (pBadRetApp + 16#64) pArg ⋆ cell64 (pBadRetApp + 24#64) 0x6666#64)

private def tcBadObjMem (arena : BitVec 64) (hdrB : LeanObjHdr) : Mem 64 → Prop :=
  let a := arena + (arena &&& 1#64)
  let pArg       := a + 16#64
  let pBadRetObj := a + 248#64
  LeanObjHdr.bytesRep.atPtr pBadRetObj hdrB ⋆ cell64 (pBadRetObj + 8#64) 1#64 ⋆
    cell64 (pBadRetObj + 16#64) pArg ⋆ cell64 (pBadRetObj + 24#64) 0x0000010000007777#64

private def tcCfgsMem (arena : BitVec 64) : Mem 64 → Prop :=
  let a := arena + (arena &&& 1#64)
  let pApp       := a + 48#64
  let pRes       := a + 128#64
  let pBadRetApp := a + 208#64
  let pBadRetObj := a + 248#64
  let pCbCfg     := arena + 456#64
  let pFbCfg     := arena + 488#64
  (cell64 pCbCfg pApp ⋆ cell64 (pCbCfg + 8#64) pRes ⋆
    cell64 (pCbCfg + 16#64) pBadRetApp ⋆ cell64 (pCbCfg + 24#64) pBadRetObj) ⋆
  cell64 pFbCfg 0xFACE#64

private def tcTestAccelCbSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, _ctx, e, cbCtx, ()) m Q _ =>
    ∃ (a0 a1 a2 a3 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 cbCtx a0 ⋆ cell64 (cbCtx + 8#64) a1 ⋆
       cell64 (cbCtx + 16#64) a2 ⋆ cell64 (cbCtx + 24#64) a3 ⋆ R) m ∧
      Q (if e = a0 then a1 else if e = a2 then a3 else 0#64, ()) m

private def tcTestFallbackCbSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, _ctx, _e, fbCtx, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 fbCtx v ⋆ R) m ∧ Q (v, ()) m

private def tcObj4Mem (p w0 w1 w2 w3 : BitVec 64) : Mem 64 → Prop :=
  cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3

private def tcInitObj4Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (p, w0, w1, w2, w3, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region p 32 ⋆ R) m ∧
      ∀ m', (tcObj4Mem p w0 w1 w2 w3 ⋆ R) m' → Q () m'

private def tcRestMem (arena : BitVec 64) (slots : List LkWhnfEntryVal) (len : BitVec 64)
    (hdrB : LeanObjHdr) (FRem : Mem 64 → Prop) : Mem 64 → Prop :=
  lkWhnfCtxSyncCells (arena + 336#64) 0#64 0#64 0#64 ⋆
  cell (t := i32) (arena + 336#64 + 64#64) 0#32 ⋆
  lkWhnfCacheMem (arena + 336#64 + 8#64) (arena + 432#64) 1#64 len ⋆
  cell (t := i32) (arena + 336#64 + 68#64) 1#32 ⋆
  lkWhnfEntriesMem (arena + 432#64) slots ⋆
  tcBadObjMem arena hdrB ⋆ tcObjsMem arena ⋆ tcCfgsMem arena ⋆ FRem

private def tcInitArenaSpec : Spec [i64] [] :=
  fun (arena, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region arena 512 ⋆ R) m ∧
      ∀ (FRem : Mem 64 → Prop) (m' : Mem 64),
        (region (arena + 288#64) 48 ⋆ tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m' →
        Q () m'

private def tcCbCodeSpec (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    (∃ h : ro.codeAddr "tc_test_accel_cb" = some p ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
      tcTestAccelCbSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X) ∨
    (∃ h : ro.codeAddr "tc_test_fallback_cb" = some p ∧ as = [i64, i64, i64, i64] ∧ bs = [i64],
      tcTestFallbackCbSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X)

private def tcRunS14Spec (ro : RoState) : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ (pAccel pFb : BitVec 64) (FRem : Mem 64 → Prop),
      ro.codeAddr "tc_test_accel_cb" = some pAccel ∧
      ro.codeAddr "tc_test_fallback_cb" = some pFb ∧
      pAccel ≠ 0#64 ∧ pFb ≠ 0#64 ∧
      arena.toNat + 512 < 2 ^ 64 ∧
      (region (arena + 288#64) 48 ⋆ tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m ∧
      ∀ m',
        (lkAccelHooksMem (arena + 288#64) pAccel (arena + 456#64) 0#32 1#32 0#64 1#64 1#64 ⋆
         tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m' →
        Q (0xF#64, ()) m'

private def tcRunS57Spec (ro : RoState) : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ (pAccel pFb : BitVec 64) (FRem : Mem 64 → Prop),
      ro.codeAddr "tc_test_accel_cb" = some pAccel ∧
      ro.codeAddr "tc_test_fallback_cb" = some pFb ∧
      pAccel ≠ 0#64 ∧ pFb ≠ 0#64 ∧
      arena.toNat + 512 < 2 ^ 64 ∧
      (lkAccelHooksMem (arena + 288#64) pAccel (arena + 456#64) 0#32 1#32 0#64 1#64 1#64 ⋆
       tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m ∧
      ∀ m', Q (0x121170#64, ()) m'

private def lkTcDrvSpec (ro : RoState) : Spec [i64] [i64] :=
  fun (arena, ()) m Q _ =>
    ∃ (pAccel pFb : BitVec 64) (R : Mem 64 → Prop),
      ro.codeAddr "tc_test_accel_cb" = some pAccel ∧
      ro.codeAddr "tc_test_fallback_cb" = some pFb ∧
      pAccel ≠ 0#64 ∧ pFb ≠ 0#64 ∧
      arena.toNat + 512 < 2 ^ 64 ∧
      (region arena 512 ⋆ R) m ∧
      ∀ m', Q (expectedTcAccelRc, ()) m'

private def lkTcPureSpecs : List SpecEntry :=
  [ ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_dec_ref_inline", [i64], [], lkDecRefInlineSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecNonFreeSpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_expr_is_ground", [i64], [i32], lkExprIsGroundSpec, false⟩
  , ⟨"lk_whnf_cache_lookup", [i64, i64], [i64], lkWhnfCacheLookupSpec, false⟩
  , ⟨"lk_cpp0_accel_hooks_init", [i64, i64, i64, i32], [], lkCpp0AccelHooksInitSpec, false⟩
  , ⟨"lk_cpp0_whnf_cache_put_ground", [i64, i64, i64], [i64], lkCpp0WhnfCachePutGroundSpec, false⟩
  , ⟨"tc_test_accel_cb", [i64, i64, i64, i64], [i64], tcTestAccelCbSpec, false⟩
  , ⟨"tc_test_fallback_cb", [i64, i64, i64, i64], [i64], tcTestFallbackCbSpec, false⟩ ]

private def lkTcTailSpecs (ro : RoState) : List SpecEntry :=
  [ ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64],
      lkCpp0TryReduceAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec, false⟩
  , ⟨"lk_cpp0_whnf_core_accel", [i64, i64, i64, i64, i64, i64], [i64],
      lkCpp0WhnfCoreAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec, false⟩
  , ⟨"tc_init_obj4", [i64, i64, i64, i64, i64], [], tcInitObj4Spec, false⟩
  , ⟨"tc_init_arena", [i64], [], tcInitArenaSpec, false⟩
  , ⟨"tc_run_s1_4", [i64], [i64], tcRunS14Spec ro, false⟩
  , ⟨"tc_run_s5_7", [i64], [i64], tcRunS57Spec ro, false⟩
  , ⟨"lk_tc_accel_native_drv", [i64], [i64], lkTcDrvSpec ro, false⟩ ]

/-- Full stratified specification environment for all 22 functions of `lkTcNativeMod`. -/
public def lkTcNativeEnv (ro : RoState) : Env :=
  Env.ofTable (lkTcPureSpecs ++ lkTcTailSpecs ro)

/-! ### Small Arithmetic & Region Helpers -/

private theorem region_split_at' {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem peel_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ v, (cell64 a v ⋆ R) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h)

private theorem peel_cell64_r {a : BitVec 64} {L R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (region a 8 ⋆ R)) m) : ∃ v, ((L ⋆ cell64 a v) ⋆ R) m := by
  obtain ⟨v, hv⟩ := peel_cell64 (sep_cast h (by ac_rfl) : (region a 8 ⋆ (L ⋆ R)) m)
  exact ⟨v, sep_cast hv (by ac_rfl)⟩

private theorem peel_reg24 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, region_split_at' (by decide),
    region_split_at' (by decide), show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    at h
  obtain ⟨w0, h1⟩ := peel_cell64
    (sep_cast h (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ R))) m)
  obtain ⟨w1, h2⟩ := peel_cell64_r h1
  obtain ⟨w2, h3⟩ := peel_cell64_r h2
  exact ⟨w0, w1, w2, sep_cast h3 (by ac_rfl)⟩

private theorem peel_reg32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 32 ⋆ R) m) :
    ∃ w0 w1 w2 w3,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ R) m := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide),
    show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h1⟩ := peel_cell64
    (sep_cast h (by ac_rfl) :
      (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆ R)))) m)
  obtain ⟨w1, h2⟩ := peel_cell64_r h1
  obtain ⟨w2, h3⟩ := peel_cell64_r h2
  obtain ⟨w3, h4⟩ := peel_cell64_r h3
  exact ⟨w0, w1, w2, w3, sep_cast h4 (by ac_rfl)⟩

private theorem aligned_obj_props (arena off : BitVec 64)
    (hpos : 0 < off.toNat) (heven : off.toNat % 2 = 0)
    (hfit : arena.toNat + off.toNat + 1 < 2 ^ 64) :
    let p := arena + (arena &&& 1#64) + off
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  dsimp only
  have hpar : arena.toNat % 2 = (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp_toNat : (arena + (arena &&& 1#64) + off).toNat =
      arena.toNat + (arena &&& 1#64).toNat + off.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · intro hz; have h0 := congrArg BitVec.toNat hz; rw [hp_toNat] at h0; simp at h0; omega
  · unfold isTaggedScalar
    have hbit : ((arena + (arena &&& 1#64) + off) &&& 1#64).toNat = 0 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hp_toNat]
      omega
    have hbv : ((arena + (arena &&& 1#64) + off) &&& 1#64) = 0#64 :=
      BitVec.eq_of_toNat_eq hbit
    simp [hbv]

private theorem add_ne0_of_fit (arena off : BitVec 64) (hpos : 0 < off.toNat)
    (hfit : arena.toNat + off.toNat < 2 ^ 64) : arena + off ≠ 0#64 := by
  intro hz
  have h0 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit] at h0
  simp at h0; omega

private theorem aligned_obj_ne (arena o1 o2 : BitVec 64) (hne : o1.toNat ≠ o2.toNat)
    (h1 : arena.toNat + o1.toNat + 1 < 2 ^ 64)
    (h2 : arena.toNat + o2.toNat + 1 < 2 ^ 64) :
    arena + (arena &&& 1#64) + o1 ≠ arena + (arena &&& 1#64) + o2 := by
  have ha1 : (arena &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt arena.toNat (by decide : 0 < 2); omega
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem region512_carve (arena : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region arena 512 ⋆ R) m) :
    let a := arena + (arena &&& 1#64)
    ∃ (FRem : Mem 64 → Prop),
      (region (a + 16#64) 24 ⋆ region (a + 48#64) 32 ⋆ region (a + 88#64) 32 ⋆
       region (a + 128#64) 32 ⋆ region (a + 168#64) 32 ⋆ region (a + 208#64) 32 ⋆
       region (a + 248#64) 32 ⋆ region (arena + 288#64) 48 ⋆
       region (arena + 336#64) 8 ⋆ region (arena + 344#64) 24 ⋆
       region (arena + 400#64) 4 ⋆ region (arena + 404#64) 4 ⋆
       region (arena + 416#64) 8 ⋆ region (arena + 424#64) 8 ⋆
       region (arena + 432#64) 24 ⋆ region (arena + 456#64) 32 ⋆
       region (arena + 488#64) 8 ⋆ FRem) m := by
  dsimp only
  let a := arena + (arena &&& 1#64)
  have hbit : (arena &&& 1#64) = 0#64 ∨ (arena &&& 1#64) = 1#64 := by
    have hlt : (arena &&& 1#64).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hc : (arena &&& 1#64).toNat = 0 ∨ (arena &&& 1#64).toNat = 1 := by omega
    rcases hc with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  have hm0 := hm
  rw [show (512 : Nat) =
      288 + (48 + (8 + (24 + (32 + (4 + (4 + (8 + (8 + (8 + (24 + (32 + (8 + 16))))))))))))
      from rfl] at hm0
  rw [region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide)] at hm0
  rw [show arena + 288#64 + 48#64 = arena + 336#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 336#64 + 8#64 = arena + 344#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 344#64 + 24#64 = arena + 368#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 368#64 + 32#64 = arena + 400#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 400#64 + 4#64 = arena + 404#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 404#64 + 4#64 = arena + 408#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 408#64 + 8#64 = arena + 416#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 416#64 + 8#64 = arena + 424#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 424#64 + 8#64 = arena + 432#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 432#64 + 24#64 = arena + 456#64 by rw [BitVec.add_assoc]; rfl,
      show arena + 456#64 + 32#64 = arena + 488#64 by rw [BitVec.add_assoc]; rfl] at hm0
  have hcarve280 : ∀ m', region arena 288 m' →
      ∃ Pad, (region a 280 ⋆ Pad) m' := fun m' h288 => by
    rcases hbit with h0 | h1
    · have haEq : a = arena := by simp [a, h0]
      rw [show (288 : Nat) = 280 + 8 from rfl, region_split_at' (by decide)] at h288
      rw [haEq]
      exact ⟨region (arena + 280#64) 8, h288⟩
    · have haEq : a = arena + 1#64 := by simp [a, h1]
      rw [show (288 : Nat) = 1 + (280 + 7) from rfl, region_split_at' (by decide),
        region_split_at' (by decide)] at h288
      rw [haEq]
      exact ⟨region arena 1 ⋆ region (arena + 1#64 + 280#64) 7, sep_cast h288 (by ac_rfl)⟩
  obtain ⟨m12, mR, hu0, hd0, h12, hR⟩ := sep_iff.mp hm0
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp h12
  obtain ⟨Pad, hp⟩ := hcarve280 m1 h1
  have hm1 : (((region a 280 ⋆ Pad) ⋆
      (region (arena + 288#64) 48 ⋆ (region (arena + 336#64) 8 ⋆
       (region (arena + 344#64) 24 ⋆ (region (arena + 368#64) 32 ⋆
        (region (arena + 400#64) 4 ⋆ (region (arena + 404#64) 4 ⋆
         (region (arena + 408#64) 8 ⋆ (region (arena + 416#64) 8 ⋆
          (region (arena + 424#64) 8 ⋆ (region (arena + 432#64) 24 ⋆
           (region (arena + 456#64) 32 ⋆ (region (arena + 488#64) 8 ⋆
            region (arena + 488#64 + 8#64) 16))))))))))))) ⋆ R) m :=
    sep_iff.mpr ⟨m12, mR, hu0, hd0, sep_iff.mpr ⟨m1, m2, hu1, hd1, hp, h2⟩, hR⟩
  rw [show (280 : Nat) =
      16 + (24 + (8 + (32 + (8 + (32 + (8 + (32 + (8 + (32 + (8 + (32 + (8 + 32))))))))))))
      from rfl] at hm1
  rw [region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide)] at hm1
  rw [show a + 16#64 + 24#64 = a + 40#64 by rw [BitVec.add_assoc]; rfl,
      show a + 40#64 + 8#64 = a + 48#64 by rw [BitVec.add_assoc]; rfl,
      show a + 48#64 + 32#64 = a + 80#64 by rw [BitVec.add_assoc]; rfl,
      show a + 80#64 + 8#64 = a + 88#64 by rw [BitVec.add_assoc]; rfl,
      show a + 88#64 + 32#64 = a + 120#64 by rw [BitVec.add_assoc]; rfl,
      show a + 120#64 + 8#64 = a + 128#64 by rw [BitVec.add_assoc]; rfl,
      show a + 128#64 + 32#64 = a + 160#64 by rw [BitVec.add_assoc]; rfl,
      show a + 160#64 + 8#64 = a + 168#64 by rw [BitVec.add_assoc]; rfl,
      show a + 168#64 + 32#64 = a + 200#64 by rw [BitVec.add_assoc]; rfl,
      show a + 200#64 + 8#64 = a + 208#64 by rw [BitVec.add_assoc]; rfl,
      show a + 208#64 + 32#64 = a + 240#64 by rw [BitVec.add_assoc]; rfl,
      show a + 240#64 + 8#64 = a + 248#64 by rw [BitVec.add_assoc]; rfl] at hm1
  exact ⟨_, by framecalc using hm1⟩

private theorem hooks_to_reg48 {pHooks cb cbCtx : BitVec 64} {inH wpM : BitVec 32}
    {hits misses rej : BitVec 64} {mH : Mem 64}
    (hh : lkAccelHooksMem pHooks cb cbCtx inH wpM hits misses rej mH) :
    region pHooks 48 mH := by
  unfold lkAccelHooksMem at hh
  have sep2 : ∀ {A A' B B' : Mem 64 → Prop},
      (∀ m, A m → A' m) → (∀ m, B m → B' m) → ∀ m, (A ⋆ B) m → (A' ⋆ B') m :=
    fun ha hb _ hm =>
      let ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      sep_iff.mpr ⟨m1, m2, hu, hd, ha m1 h1, hb m2 h2⟩
  have hh' : (cell (t := i64) pHooks cb ⋆
      (cell (t := i64) (pHooks + 8#64) cbCtx ⋆
       (cell (t := i32) (pHooks + 16#64) inH ⋆
        (cell (t := i32) (pHooks + 20#64) wpM ⋆
         (cell (t := i64) (pHooks + 24#64) hits ⋆
          (cell (t := i64) (pHooks + 32#64) misses ⋆
           cell (t := i64) (pHooks + 40#64) rej)))))) mH := by
    framecalc using hh
  have h1 := sep2 (fun _ h => cell_to_region_bits h)
    (sep2 (fun _ h => cell_to_region_bits h)
      (sep2 (fun _ h => cell_to_region_bits h)
        (sep2 (fun _ h => cell_to_region_bits h)
          (sep2 (fun _ h => cell_to_region_bits h)
            (sep2 (fun _ h => cell_to_region_bits h)
              (fun _ h => cell_to_region_bits h))))))
    mH hh'
  change (region pHooks 8 ⋆ (region (pHooks + 8#64) 8 ⋆
       (region (pHooks + 16#64) 4 ⋆ (region (pHooks + 20#64) 4 ⋆
        (region (pHooks + 24#64) 8 ⋆ (region (pHooks + 32#64) 8 ⋆
         region (pHooks + 40#64) 8)))))) mH at h1
  have hmerge :
      (region pHooks 8 ⋆ (region (pHooks + 8#64) 8 ⋆
       (region (pHooks + 16#64) 4 ⋆ (region (pHooks + 20#64) 4 ⋆
        (region (pHooks + 24#64) 8 ⋆ (region (pHooks + 32#64) 8 ⋆
         region (pHooks + 40#64) 8)))))) = region pHooks 48 := by
    rw [show pHooks + 40#64 = pHooks + 32#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      region_merge_eq (n1 := 8) (n2 := 8) (n := 16) rfl (by decide),
      show pHooks + 32#64 = pHooks + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      region_merge_eq (n1 := 8) (n2 := 16) (n := 24) rfl (by decide),
      show pHooks + 24#64 = pHooks + 20#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
      region_merge_eq (n1 := 4) (n2 := 24) (n := 28) rfl (by decide),
      show pHooks + 20#64 = pHooks + 16#64 + 4#64 by rw [BitVec.add_assoc]; rfl,
      region_merge_eq (n1 := 4) (n2 := 28) (n := 32) rfl (by decide),
      show pHooks + 16#64 = pHooks + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      region_merge_eq (n1 := 8) (n2 := 32) (n := 40) rfl (by decide),
      region_merge_eq (n1 := 8) (n2 := 40) (n := 48) rfl (by decide)]
  rw [hmerge] at h1; exact h1

private theorem drv_sync_of_cells {ctx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hCtxNe : ctx ≠ 0#64) (hm : (lkWhnfCtxSyncCells ctx 0#64 0#64 0#64 ⋆ R) m) :
    lkWhnfCtxSyncAt ctx true m := by
  dsimp only [lkWhnfCtxSyncAt]
  rw [ite_eq_right hCtxNe]
  refine ⟨0#64, 0#64, 0#64, R, hm, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl

private theorem drv_whnf_empty_miss {Ψ : CodeSpecEnv} {rt ctx hooks e fbCb fbCtx pSlot : BitVec 64}
    {eHdr : LeanObjHdr} {eData : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (heNe : e ≠ 0#64) (heNs : isTaggedScalar e = false) (hCtxNe : ctx ≠ 0#64)
    (hSlotNe : pSlot ≠ 0#64)
    (hUc : ∃ R, (cell (t := i32) (ctx + 68#64) 1#32 ⋆ R) m)
    (hSync : lkWhnfCtxSyncAt ctx true m)
    (hData : lkExprObjDataAt e eHdr eData m)
    (hGnd : lkDataIsGround eData = true)
    (hCache : ∃ R, (lkWhnfCacheMem (ctx + 8#64) pSlot 1#64 0#64 ⋆
      lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆ R) m)
    (hAfter : lkCpp0TryReduceAccelSpecGen Ψ lkDecNonFreeSpec (rt, ctx, hooks, e, ()) m
      (fun (accelR, ()) mB =>
        let afterErr : Prop :=
          if accelR ≠ 0#64 then
            if ctx = 0#64 then Q (accelR, ()) mB
            else ∃ (ucB : BitVec 32) (RcB : Mem 64 → Prop),
              (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
              if ucB = 0#32 then Q (accelR, ()) mB
              else lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, e, accelR, ()) mB
                (fun _ mC => Q (accelR, ()) mC) (fun _ _ _ _ => False)
          else if fbCb = 0#64 then Q (0#64, ()) mB
          else Ψ fbCb [i64, i64, i64, i64] [i64] (rt, ctx, e, fbCtx, ()) mB Q
            (fun _ _ _ _ => False)
        if ctx = 0#64 then afterErr
        else ∃ (errB : BitVec 32) (ReB : Mem 64 → Prop),
          (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
          if errB ≠ 0#32 then
            if accelR ≠ 0#64 then
              lkDecNonFreeSpec (rt, accelR, ()) mB (fun _ mC => Q (0#64, ()) mC)
                (fun _ _ _ _ => False)
            else Q (0#64, ()) mB
          else afterErr) (fun _ _ _ _ => False)) :
    lkCpp0WhnfCoreAccelSpecGen Ψ lkDecNonFreeSpec (rt, ctx, hooks, e, fbCb, fbCtx, ()) m Q X := by
  dsimp only [lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
  rw [ite_eq_right heNe, ite_eq_right hCtxNe]
  rcases hUc with ⟨Ruc, huc⟩
  refine ⟨1#32, Ruc, huc, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨true, hSync, ?_⟩
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  dsimp only [lkWhnfCacheLookupSpec]
  rw [ite_eq_right (by simp [heNe, heNs])]
  refine ⟨eHdr, eData, hData, ?_⟩
  rw [ite_eq_right (by rw [hGnd]; decide)]
  rcases hCache with ⟨Rc, hcm⟩
  refine ⟨pSlot, 1#64, 0#64, Rc, ?_⟩
  rw [ite_eq_right (by simp [hSlotNe])]
  refine ⟨[⟨0#64, 0#64, 0#64⟩], rfl, by decide, by decide, hcm, ?_⟩
  have hlk0 : lkWhnfProbeLookup [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat e
      (lkHashU64 e &&& (1#64 - 1#64)).toNat
        ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length = 0#64 := by
    rw [show (lkHashU64 e &&& (1#64 - 1#64)).toNat = 0 by simp]; rfl
  rw [hlk0, ite_eq_right (by intro h; exact h rfl)]
  exact hAfter

private theorem drv_try_enter_cb {Ψ : CodeSpecEnv} {rt ctx hooks e cb cbCtx argPtr : BitVec 64}
    {hits misses rej : BitVec 64} {eHdr aHdr : LeanObjHdr} {eData aData : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hHooksNe : hooks ≠ 0#64) (hcbNe : cb ≠ 0#64)
    (heNe : e ≠ 0#64) (heNs : isTaggedScalar e = false) (heTag : eHdr.tag = 5#8)
    (heGnd : lkDataIsGround eData = true)
    (haNe : argPtr ≠ 0#64) (haNs : isTaggedScalar argPtr = false)
    (haGnd : lkDataIsGround aData = true)
    (hmH : (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 hits misses rej ⋆ R) m)
    (hmHdr : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m)
    (hmData : lkExprObjDataAt e eHdr eData m)
    (hmArg : ∃ Ra, (cell64 (e + 16#64) argPtr ⋆ Ra) m)
    (hmAData : lkExprObjDataAt argPtr aHdr aData m)
    (hCont : ∀ m1, (lkAccelHooksMem hooks cb cbCtx 1#32 1#32 hits misses rej ⋆ R) m1 →
      Ψ cb [i64, i64, i64, i64] [i64] (rt, ctx, e, cbCtx, ()) m1
        (fun (rawR, ()) m2 =>
          ∃ (cb' cbCtx' : BitVec 64) (inH' wpM' : BitVec 32)
            (hits' misses' rej' : BitVec 64) (R2 : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb' cbCtx' inH' wpM' hits' misses' rej' ⋆ R2) m2 ∧
            if rawR = 0#64 then
              if ctx = 0#64 then
                ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                  hits' (misses' + 1#64) rej' ⋆ R2) m3 → Q (0#64, ()) m3
              else
                ∃ (err2 : BitVec 32) (Re2 : Mem 64 → Prop),
                  (cell (t := i32) (ctx + 64#64) err2 ⋆ Re2) m2 ∧
                  if err2 = 0#32 then
                    ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                      hits' (misses' + 1#64) rej' ⋆ R2) m3 → Q (0#64, ()) m3
                  else
                    ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                      hits' misses' rej' ⋆ R2) m3 → Q (0#64, ()) m3
            else if isTaggedScalar rawR = true then
              ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                hits' misses' (rej' + 1#64) ⋆ R2) m3 → Q (0#64, ()) m3
            else
              ∃ (rHdr : LeanObjHdr) (rData : BitVec 64),
                lkExprObjDataAt rawR rHdr rData m2 ∧
                if lkDataIsGround rData = false then
                  ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' inH' wpM'
                    hits' misses' (rej' + 1#64) ⋆ R2) m3 →
                    lkDecNonFreeSpec (rt, rawR, ()) m3
                      (fun _ m4 =>
                        ∃ (inH4 : BitVec 32) (R4 : Mem 64 → Prop),
                          (cell (t := i32) (hooks + 16#64) inH4 ⋆ R4) m4 ∧
                          ∀ m5, (cell (t := i32) (hooks + 16#64) 0#32 ⋆ R4) m5 → Q (0#64, ()) m5)
                      (fun _ _ _ _ => False)
                else
                  ∀ m3, (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                    (hits' + 1#64) misses' rej' ⋆ R2) m3 → Q (rawR, ()) m3)
        (fun _ _ _ _ => False)) :
    lkCpp0TryReduceAccelSpecGen Ψ lkDecNonFreeSpec (rt, ctx, hooks, e, ()) m Q X := by
  dsimp only [lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right hHooksNe]
  refine ⟨cb, cbCtx, 0#32, 1#32, hits, misses, rej, R, hmH, ?_⟩
  rw [ite_eq_right (by simp [hcbNe]), ite_eq_right (by simp [heNe, heNs])]
  rcases hmHdr with ⟨Re, hre⟩
  refine ⟨eHdr, Re, hre, ?_⟩
  rw [ite_eq_right (by rw [heTag]; decide)]
  refine ⟨eData, hmData, ?_⟩
  rw [ite_eq_right (by rw [heGnd]; decide)]
  rcases hmArg with ⟨Ra, hra⟩
  refine ⟨argPtr, Ra, hra, ?_⟩
  rw [ite_eq_right (by simp [haNe, haNs])]
  refine ⟨aHdr, aData, hmAData, ?_⟩
  rw [ite_eq_right (by rw [haGnd]; decide)]
  exact hCont

/-! ### Individual Function WP Proofs (Every Decl `< 200` Lines, `< 50k` Heartbeats) -/

private theorem lk_dec_local_wp (Γ : Env)
    (hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec) :
    ∀ xs m Q X, lkDecNonFreeSpec xs m Q X → Func.wp Γ lk_dec.body xs m Q X := by
  dsimp [lk_dec]
  rintro ⟨rt, o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_dec_body
  apply wp_call_of_spec; apply hDecInl
  dsimp only [vals, Arg.val, lkDecRefInlineSpec, lkDecNonFreeSpec] at hspec ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec ⊢; exact hspec
  · rw [ite_eq_right hskip] at hspec ⊢
    rcases hspec with ⟨hdr, R, hnl, hm, hk⟩
    exact ⟨hdr, R, hnl, hm, fun m' hm' => hk m' hm'⟩

private theorem tc_test_accel_cb_wp (Γ : Env) :
    ∀ xs m Q X, tcTestAccelCbSpec xs m Q X → Func.wp Γ tc_test_accel_cb.body xs m Q X := by
  dsimp [tc_test_accel_cb]
  rintro ⟨rt, ctx, e, cbCtx, ⟨⟩⟩ m Q X ⟨a0, a1, a2, a3, R, hm, hQ⟩
  unfold Func.wp tc_test_accel_cb_body
  by_cases h0 : e = a0
  · rw [ite_eq_left h0] at hQ; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at hQ
    by_cases h2 : e = a2
    · rw [ite_eq_left h2] at hQ; subst h2; sym => fsteps
    · rw [ite_eq_right h2] at hQ; sym => fsteps

private theorem tc_test_fallback_cb_wp (Γ : Env) :
    ∀ xs m Q X, tcTestFallbackCbSpec xs m Q X → Func.wp Γ tc_test_fallback_cb.body xs m Q X := by
  dsimp [tc_test_fallback_cb]
  rintro ⟨rt, ctx, e, fbCtx, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp tc_test_fallback_cb_body
  sym => fsteps

private theorem tc_init_obj4_wp (Γ : Env) :
    ∀ xs m Q X, tcInitObj4Spec xs m Q X → Func.wp Γ tc_init_obj4.body xs m Q X := by
  dsimp [tc_init_obj4]
  rintro ⟨p, w0, w1, w2, w3, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨v0, v1, v2, v3, hc⟩ := peel_reg32 hm
  clear hm
  unfold Func.wp tc_init_obj4_body
  sym =>
    fsteps
    tactic =>
      rename_i hm'
      unfold tcObj4Mem
      framecalc using hm'

private theorem tc_init_arena_wp (Γ : Env)
    (hObj4 : Γ.Has "tc_init_obj4" tcInitObj4Spec) :
    ∀ xs m Q X, tcInitArenaSpec xs m Q X → Func.wp Γ tc_init_arena.body xs m Q X := by
  dsimp [tc_init_arena]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨FRem, hc0⟩ := region512_carve arena hm
  clear hm R
  let a := arena + (arena &&& 1#64)
  let pArg       := a + 16#64
  let pApp       := a + 48#64
  let pNgApp     := a + 88#64
  let pRes       := a + 128#64
  let pMissApp   := a + 168#64
  let pBadRetApp := a + 208#64
  let pBadRetObj := a + 248#64
  let pSlot      := arena + 432#64
  let pCbCfg     := arena + 456#64
  let pFbCfg     := arena + 488#64
  obtain ⟨u0, u1, u2, hc1⟩ := peel_reg24 (by framecalc using hc0 : (region pArg 24 ⋆ _) m)
  clear hc0
  have hWArg : ((24#64 <<< 32) ||| (1#64 <<< 48) ||| (9#64 <<< 56)) = hdrArg.toWord := by decide
  have hWApp : ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56)) = hdrApp.toWord := by decide
  have hWSh2 : (2#64 ||| (32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56)) = hdrSh2.toWord := by
    decide
  unfold Func.wp tc_init_arena_body
  -- Step 1: 3 stores into `pArg`, then 6 calls to `tc_init_obj4`!
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      apply wp_call_of_spec; apply hObj4; dsimp only [vals, Arg.val, tcInitObj4Spec]
      refine ⟨_, by framecalc using hm1, fun m2 hm2 => ?_⟩; clear hm1 m1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hObj4; dsimp only [vals, Arg.val, tcInitObj4Spec]
          refine ⟨_, by framecalc using hm2, fun m3 hm3 => ?_⟩; clear hm2 m2
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hObj4; dsimp only [vals, Arg.val, tcInitObj4Spec]
              refine ⟨_, by framecalc using hm3, fun m4 hm4 => ?_⟩; clear hm3 m3
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hObj4; dsimp only [vals, Arg.val, tcInitObj4Spec]
                  refine ⟨_, by framecalc using hm4, fun m5 hm5 => ?_⟩; clear hm4 m4
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hObj4; dsimp only [vals, Arg.val, tcInitObj4Spec]
                      refine ⟨_, by framecalc using hm5, fun m6 hm6 => ?_⟩; clear hm5 m5
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hObj4
                          dsimp only [vals, Arg.val, tcInitObj4Spec]
                          refine ⟨_, by framecalc using hm6, fun m7 hm7 => ?_⟩; clear hm6 m6 hObj4
                          -- Collapse the 7 initialized objects into `tcObjsMem ⋆ tcBadObjMem`.
                          have hm7' : (region (arena + 288#64) 48 ⋆ region (arena + 336#64) 8 ⋆
                              region (arena + 344#64) 24 ⋆ region (arena + 400#64) 4 ⋆
                              region (arena + 404#64) 4 ⋆ region (arena + 416#64) 8 ⋆
                              region (arena + 424#64) 8 ⋆ region pSlot 24 ⋆ region pCbCfg 32 ⋆
                              region pFbCfg 8 ⋆
                              (tcBadObjMem arena hdrSh2 ⋆ tcObjsMem arena ⋆ FRem)) m7 := by
                            have h1 : (region (arena + 288#64) 48 ⋆ region (arena + 336#64) 8 ⋆
                                region (arena + 344#64) 24 ⋆ region (arena + 400#64) 4 ⋆
                                region (arena + 404#64) 4 ⋆ region (arena + 416#64) 8 ⋆
                                region (arena + 424#64) 8 ⋆ region pSlot 24 ⋆ region pCbCfg 32 ⋆
                                region pFbCfg 8 ⋆
                                (tcObj4Mem pBadRetObj
                                    (2#64 ||| (32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                    1#64 pArg 0x0000010000007777#64 ⋆
                                  ((cell64 pArg
                                      ((24#64 <<< 32) ||| (1#64 <<< 48) ||| (9#64 <<< 56)) ⋆
                                      cell64 (pArg + 8#64) 1#64 ⋆ cell64 (pArg + 16#64) 0x1111#64) ⋆
                                    tcObj4Mem pApp
                                      ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                      1#64 pArg 0x2222#64 ⋆
                                    tcObj4Mem pNgApp
                                      ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                      1#64 pArg 0x0000010000003333#64 ⋆
                                    tcObj4Mem pRes
                                      ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                      1#64 pArg 0x4444#64 ⋆
                                    tcObj4Mem pMissApp
                                      ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                      1#64 pArg 0x5555#64 ⋆
                                    tcObj4Mem pBadRetApp
                                      ((32#64 <<< 32) ||| (2#64 <<< 48) ||| (5#64 <<< 56))
                                      1#64 pArg 0x6666#64) ⋆
                                  FRem)) m7 := by
                              framecalc using hm7
                            rw [hWArg, hWApp, hWSh2] at h1
                            dsimp only [tcObj4Mem] at h1
                            exact h1
                          clear hm7 hWArg hWApp hWSh2
                          -- Peel the tail cells (`env`, `ctx`, `last_err`, `use_cache`, `sync`,
                          -- `slot`, `cb_cfg`, `fb_cfg`)!
                          obtain ⟨env0, h7a⟩ := peel_cell64
                            (by framecalc using hm7' : (region (arena + 336#64) 8 ⋆ _) m7)
                          obtain ⟨c0, c1, c2, h8⟩ := peel_reg24
                            (by framecalc using h7a : (region (arena + 344#64) 24 ⋆ _) m7)
                          obtain ⟨er0, h8e⟩ := sep_ex_l.mp (sep_mono
                            (fun _ hx => region_to_cell_bits (b := 4) hx)
                            (by framecalc using h8 : (region (arena + 400#64) 4 ⋆ _) m7))
                          change (cell (t := i32) (arena + 400#64) er0 ⋆ _) m7 at h8e
                          obtain ⟨uc0, h9⟩ := sep_ex_l.mp (sep_mono
                            (fun _ hx => region_to_cell_bits (b := 4) hx)
                            (by framecalc using h8e : (region (arena + 404#64) 4 ⋆ _) m7))
                          change (cell (t := i32) (arena + 404#64) uc0 ⋆ _) m7 at h9
                          obtain ⟨ce0, h9a⟩ := peel_cell64
                            (by framecalc using h9 : (region (arena + 416#64) 8 ⋆ _) m7)
                          obtain ⟨cv0, h9b⟩ := peel_cell64
                            (by framecalc using h9a : (region (arena + 424#64) 8 ⋆ _) m7)
                          obtain ⟨s0, s1, s2, h10⟩ := peel_reg24
                            (by framecalc using h9b : (region pSlot 24 ⋆ _) m7)
                          obtain ⟨k0, k1, k2, k3, h11⟩ := peel_reg32
                            (by framecalc using h10 : (region pCbCfg 32 ⋆ _) m7)
                          obtain ⟨fb0, h12⟩ := peel_cell64
                            (by framecalc using h11 : (region pFbCfg 8 ⋆ _) m7)
                          clear hm7' h7a h8 h8e h9 h9a h9b h10 h11
                          have hC8 : arena + 336#64 + 8#64 = arena + 344#64 := by
                            rw [BitVec.add_assoc]; rfl
                          have hC64 : arena + 336#64 + 64#64 = arena + 400#64 := by
                            rw [BitVec.add_assoc]; rfl
                          have hC68 : arena + 336#64 + 68#64 = arena + 404#64 := by
                            rw [BitVec.add_assoc]; rfl
                          have hC80 : arena + 336#64 + 80#64 = arena + 416#64 := by
                            rw [BitVec.add_assoc]; rfl
                          have hC88 : arena + 336#64 + 88#64 = arena + 424#64 := by
                            rw [BitVec.add_assoc]; rfl
                          rw [← hC8, ← hC64, ← hC68, ← hC80, ← hC88] at h12
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m8 hm8
                              apply hQ FRem m8
                              dsimp only [tcRestMem, lkWhnfCtxSyncCells, lkWhnfCacheMem,
                                lkWhnfEntriesMem, LkWhnfEntryVal.atPtr, tcCfgsMem]
                              rw [sep_emp]
                              framecalc using hm8

private theorem tc_run_s1_4_wp (ro : RoState) (Γ : Env)
    (hInit : Γ.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel"
      (lkCpp0TryReduceAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec))
    (hWhnf : Γ.Has "lk_cpp0_whnf_core_accel"
      (lkCpp0WhnfCoreAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec)) :
    ∀ xs m Q X, tcRunS14Spec ro xs m Q X →
      Func.wpRoInd ro Γ (tcCbCodeSpec ro) tc_run_s1_4.body xs m Q X := by
  dsimp [tc_run_s1_4]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨pAccel, pFb, FRem, hpAccel, hpFb, hpANe, hpFNe, hfit, hm, hQ⟩
  let a := arena + (arena &&& 1#64)
  let pArg       := a + 16#64
  let pApp       := a + 48#64
  let pNgApp     := a + 88#64
  let pRes       := a + 128#64
  let pMissApp   := a + 168#64
  let pBadRetApp := a + 208#64
  let pBadRetObj := a + 248#64
  let pHooks     := arena + 288#64
  let pCtx       := arena + 336#64
  let pSlot      := arena + 432#64
  let pCbCfg     := arena + 456#64
  let pFbCfg     := arena + 488#64
  have ⟨hArgNe, hArgNs⟩ := aligned_obj_props arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have ⟨hAppNe, hAppNs⟩ := aligned_obj_props arena 48#64 (by decide) (by decide)
    (by show arena.toNat + 48 + 1 < 2 ^ 64; omega)
  have ⟨hNgNe, hNgNs⟩ := aligned_obj_props arena 88#64 (by decide) (by decide)
    (by show arena.toNat + 88 + 1 < 2 ^ 64; omega)
  have ⟨hMissNe, hMissNs⟩ := aligned_obj_props arena 168#64 (by decide) (by decide)
    (by show arena.toNat + 168 + 1 < 2 ^ 64; omega)
  have hHooksNe : pHooks ≠ 0#64 := add_ne0_of_fit arena 288#64 (by decide)
    (by show arena.toNat + 288 < 2 ^ 64; omega)
  have hCtxNe : pCtx ≠ 0#64 := add_ne0_of_fit arena 336#64 (by decide)
    (by show arena.toNat + 336 < 2 ^ 64; omega)
  have hSlotNe : pSlot ≠ 0#64 := add_ne0_of_fit arena 432#64 (by decide)
    (by show arena.toNat + 432 < 2 ^ 64; omega)
  have hMissNeApp : pMissApp ≠ pApp := aligned_obj_ne arena 168#64 48#64 (by decide)
    (by show arena.toNat + 168 + 1 < 2 ^ 64; omega) (by show arena.toNat + 48 + 1 < 2 ^ 64; omega)
  have hMissNeBadA : pMissApp ≠ pBadRetApp := aligned_obj_ne arena 168#64 208#64 (by decide)
    (by show arena.toNat + 168 + 1 < 2 ^ 64; omega) (by show arena.toNat + 208 + 1 < 2 ^ 64; omega)
  clear hfit
  unfold Func.wpRoInd tc_run_s1_4_body
  -- Scenario 1: `init(..., nullptr, ...)` + `whnf_core_accel(..., pApp, &fb, ...)` -> `0xFACE`!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, _, hInit (pHooks, 0#64, pCbCfg, 1#32, ()) m _ _ ?_,
        fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
      dsimp only [lkCpp0AccelHooksInitSpec]
      refine ⟨_, hm, fun m1 hm1 => ?_⟩; clear hm m
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, _, hWhnf (0#64, pCtx, pHooks, pApp, pFb, pFbCfg, ()) m1 _ _ ?_,
            fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
          refine drv_whnf_empty_miss hAppNe hAppNs hCtxNe hSlotNe
            ⟨_, by dsimp only [tcRestMem] at hm1; framecalc using hm1⟩
            (drv_sync_of_cells hCtxNe (by dsimp only [tcRestMem] at hm1; framecalc using hm1))
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm1
                   rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) = pApp + 24#64 by
                     rw [BitVec.add_assoc]; rfl]
                   framecalc using hm1⟩ (by decide)
            ⟨_, by dsimp only [tcRestMem] at hm1; framecalc using hm1⟩ ?_
          dsimp only [lkCpp0TryReduceAccelSpecGen]
          rw [ite_eq_right hHooksNe]
          refine ⟨0#64, pCbCfg, 0#32, 1#32, 0#64, 0#64, 0#64, _, hm1, ?_⟩
          rw [ite_eq_left (Or.inl rfl), ite_eq_right hCtxNe]
          refine ⟨0#32, _, by dsimp only [tcRestMem] at hm1; framecalc using hm1, ?_⟩
          rw [ite_eq_right (by intro h; exact h rfl), ite_eq_right (by intro h; exact h rfl),
            ite_eq_right hpFNe]
          refine Or.inr ⟨⟨hpFb, rfl, rfl⟩, 0xFACE#64, _,
            by dsimp only [tcRestMem, tcCfgsMem] at hm1; framecalc using hm1, ?_⟩
          -- Scenario 2: install `&tc_test_accel_cb` + non-ground `pNgApp` rejected BEFORE cb!
          intro Js hJs
          have hJ1 : Js.1 (1#64, ()) m1 := by
            apply hJs.1
            sym =>
              fsteps
              tactic =>
                have hm1Reg : (region pHooks 48 ⋆
                    tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m1 :=
                  sep_mono (fun _ h => hooks_to_reg48 h) hm1
                refine ⟨_, _, hInit (pHooks, pAccel, pCbCfg, 1#32, ()) m1 _ _ ?_,
                  fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
                dsimp only [lkCpp0AccelHooksInitSpec]
                refine ⟨_, hm1Reg, fun m2 hm2 => ?_⟩; clear hm1 hm1Reg m1 hInit
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨_, _, hWhnf (0#64, pCtx, pHooks, pNgApp, pFb, pFbCfg, ()) m2 _ _ ?_,
                      fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
                    dsimp only [lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
                    rw [ite_eq_right hNgNe, ite_eq_right hCtxNe]
                    refine ⟨1#32, _, by dsimp only [tcRestMem] at hm2; framecalc using hm2, ?_⟩
                    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                    refine ⟨true,
                      drv_sync_of_cells hCtxNe
                        (by dsimp only [tcRestMem] at hm2; framecalc using hm2), ?_⟩
                    rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
                    dsimp only [lkWhnfCacheLookupSpec]
                    have hNgOk : ¬ (pNgApp = 0#64 ∨ isTaggedScalar pNgApp = true) := by
                      intro hc; rcases hc with h0 | hs; exact hNgNe h0; rw [hNgNs] at hs; cases hs
                    rw [ite_eq_right hNgOk]
                    refine ⟨hdrApp, 0x0000010000003333#64,
                      ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm2
                             rw [show pNgApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                               pNgApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                             framecalc using hm2⟩, ?_⟩
                    rw [ite_eq_left (by decide : lkDataIsGround 0x0000010000003333#64 = false),
                      ite_eq_right (by intro h; exact h rfl)]
                    dsimp only [lkCpp0TryReduceAccelSpecGen]
                    rw [ite_eq_right hHooksNe]
                    refine ⟨pAccel, pCbCfg, 0#32, 1#32, 0#64, 0#64, 0#64, _, hm2, ?_⟩
                    rw [ite_eq_right (by simp [hpANe]), ite_eq_right hNgOk]
                    refine ⟨hdrApp, _,
                      by dsimp only [tcRestMem, tcObjsMem] at hm2; framecalc using hm2, ?_⟩
                    rw [ite_eq_right (by decide : ¬ hdrApp.tag ≠ 5#8)]
                    refine ⟨0x0000010000003333#64,
                      ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm2
                             rw [show pNgApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                               pNgApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                             framecalc using hm2⟩, ?_⟩
                    rw [ite_eq_left (by decide : lkDataIsGround 0x0000010000003333#64 = false)]
                    intro m3 hm3; clear hm2 m2
                    rw [ite_eq_right hCtxNe]
                    refine ⟨0#32, _, by dsimp only [tcRestMem] at hm3; framecalc using hm3, ?_⟩
                    rw [ite_eq_right (by intro h; exact h rfl),
                      ite_eq_right (by intro h; exact h rfl), ite_eq_right hpFNe]
                    refine Or.inr ⟨⟨hpFb, rfl, rfl⟩, 0xFACE#64, _,
                      by dsimp only [tcRestMem, tcCfgsMem] at hm3; framecalc using hm3, ?_⟩
                    -- Scenario 3: Active re-entrancy guard blocks nested call!
                    unfold lkAccelHooksMem at hm3
                    intro Js2 hJs2
                    have hJ2 : Js2.1 (1#64, ()) m3 := by
                      apply hJs2.1
                      sym =>
                        fsteps
                        tactic =>
                          rename_i m3a hm3a
                          refine ⟨_, _, hTry (0#64, pCtx, pHooks, pApp, ()) m3a _ _ ?_,
                            fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
                          dsimp only [lkCpp0TryReduceAccelSpecGen]
                          rw [ite_eq_right hHooksNe]
                          refine ⟨pAccel, pCbCfg, 1#32, 1#32, 0#64, 0#64, 1#64,
                            tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem,
                            by unfold lkAccelHooksMem; framecalc using hm3a, ?_⟩
                          rw [ite_eq_left (Or.inr (Or.inr (by decide : (1#32 : BitVec 32) ≠ 0#32)))]
                          clear hm3 hTry
                          -- Scenario 4: Callback miss (`pMissApp`) + RAII restore + fallback!
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m4 hm4 _
                              have hm4' :
                                  (lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 0#64 0#64 1#64 ⋆
                                   tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh2 FRem) m4 := by
                                unfold lkAccelHooksMem; framecalc using hm4
                              clear hm3a hm4
                              refine ⟨_, _,
                                hWhnf (0#64, pCtx, pHooks, pMissApp, pFb, pFbCfg, ()) m4 _ _ ?_,
                                fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
                              refine drv_whnf_empty_miss hMissNe hMissNs hCtxNe hSlotNe
                                ⟨_, by dsimp only [tcRestMem] at hm4'; framecalc using hm4'⟩
                                (drv_sync_of_cells hCtxNe
                                  (by dsimp only [tcRestMem] at hm4'; framecalc using hm4'))
                                ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm4'
                                       rw [show pMissApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                                         pMissApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                                       framecalc using hm4'⟩ (by decide)
                                ⟨_, by dsimp only [tcRestMem] at hm4'; framecalc using hm4'⟩ ?_
                              refine drv_try_enter_cb (eData := 0x5555#64) (aData := 0x1111#64)
                                hHooksNe hpANe hMissNe hMissNs rfl (by decide)
                                hArgNe hArgNs (by decide) hm4'
                                ⟨_, by
                                  dsimp only [tcRestMem, tcObjsMem] at hm4'; framecalc using hm4'⟩
                                ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm4'
                                       rw [show pMissApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                                         pMissApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                                       framecalc using hm4'⟩
                                ⟨_, by
                                  dsimp only [tcRestMem, tcObjsMem] at hm4'; framecalc using hm4'⟩
                                ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm4'
                                       rw [show pArg + 8#64 + (hdrArg.other.setWidth 64 <<< 3) =
                                         pArg + 16#64 by rw [BitVec.add_assoc]; rfl]
                                       framecalc using hm4'⟩ fun m4a hm4a => ?_
                              refine Or.inl ⟨⟨hpAccel, rfl, rfl⟩,
                                pApp, pRes, pBadRetApp, pBadRetObj, _,
                                by dsimp only [tcRestMem, tcCfgsMem] at hm4a
                                   framecalc using hm4a, ?_⟩
                              rw [ite_eq_right hMissNeApp, ite_eq_right hMissNeBadA]
                              refine ⟨pAccel, pCbCfg, 1#32, 1#32, 0#64, 0#64, 1#64, _, hm4a, ?_⟩
                              rw [ite_eq_left rfl, ite_eq_right hCtxNe]
                              refine ⟨0#32, _,
                                by dsimp only [tcRestMem] at hm4a; framecalc using hm4a, ?_⟩
                              rw [ite_eq_left rfl]
                              intro m5 hm5; clear hm4' m4 hm4a m4a hWhnf
                              dsimp only
                              rw [ite_eq_right hCtxNe]
                              refine ⟨0#32, _,
                                by dsimp only [tcRestMem] at hm5; framecalc using hm5, ?_⟩
                              rw [ite_eq_right (by intro h; exact h rfl),
                                ite_eq_right (by intro h; exact h rfl), ite_eq_right hpFNe]
                              refine Or.inr ⟨⟨hpFb, rfl, rfl⟩, 0xFACE#64, _,
                                by dsimp only [tcRestMem, tcCfgsMem] at hm5
                                   framecalc using hm5, ?_⟩
                              unfold lkAccelHooksMem at hm5
                              intro Js4 hJs4
                              have hJ4 : Js4.1 (1#64, ()) m5 := by
                                apply hJs4.1
                                sym =>
                                  fsteps
                                  tactic =>
                                    unfold lkAccelHooksMem; framecalc using hm5
                              sym => fsteps; tactic => exact hJ4
                    sym => fsteps; tactic => exact hJ2
          sym => fsteps; tactic => exact hJ1

private theorem tc_run_s5_7_wp (ro : RoState) (Γ : Env)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel"
      (lkCpp0TryReduceAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec))
    (hWhnf : Γ.Has "lk_cpp0_whnf_core_accel"
      (lkCpp0WhnfCoreAccelSpecGen (tcCbCodeSpec ro) lkDecNonFreeSpec)) :
    ∀ xs m Q X, tcRunS57Spec ro xs m Q X →
      Func.wpRoInd ro Γ (tcCbCodeSpec ro) tc_run_s5_7.body xs m Q X := by
  dsimp [tc_run_s5_7]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨pAccel, pFb, FRem, hpAccel, hpFb, hpANe, hpFNe, hfit, hm, hQ⟩
  let a := arena + (arena &&& 1#64)
  let pArg       := a + 16#64
  let pApp       := a + 48#64
  let pRes       := a + 128#64
  let pBadRetApp := a + 208#64
  let pBadRetObj := a + 248#64
  let pHooks     := arena + 288#64
  let pCtx       := arena + 336#64
  let pSlot      := arena + 432#64
  let pCbCfg     := arena + 456#64
  let pFbCfg     := arena + 488#64
  have ⟨hArgNe, hArgNs⟩ := aligned_obj_props arena 16#64 (by decide) (by decide)
    (by show arena.toNat + 16 + 1 < 2 ^ 64; omega)
  have ⟨hAppNe, hAppNs⟩ := aligned_obj_props arena 48#64 (by decide) (by decide)
    (by show arena.toNat + 48 + 1 < 2 ^ 64; omega)
  have ⟨hResNe, hResNs⟩ := aligned_obj_props arena 128#64 (by decide) (by decide)
    (by show arena.toNat + 128 + 1 < 2 ^ 64; omega)
  have ⟨hBadANe, hBadANs⟩ := aligned_obj_props arena 208#64 (by decide) (by decide)
    (by show arena.toNat + 208 + 1 < 2 ^ 64; omega)
  have ⟨hBadONe, hBadONs⟩ := aligned_obj_props arena 248#64 (by decide) (by decide)
    (by show arena.toNat + 248 + 1 < 2 ^ 64; omega)
  have hHooksNe : pHooks ≠ 0#64 := add_ne0_of_fit arena 288#64 (by decide)
    (by show arena.toNat + 288 < 2 ^ 64; omega)
  have hCtxNe : pCtx ≠ 0#64 := add_ne0_of_fit arena 336#64 (by decide)
    (by show arena.toNat + 336 < 2 ^ 64; omega)
  have hCacheNe : pCtx + 8#64 ≠ 0#64 := by
    rw [show pCtx + 8#64 = arena + 344#64 by rw [BitVec.add_assoc]; rfl]
    exact add_ne0_of_fit arena 344#64 (by decide) (by show arena.toNat + 344 < 2 ^ 64; omega)
  have hSlotNe : pSlot ≠ 0#64 := add_ne0_of_fit arena 432#64 (by decide)
    (by show arena.toNat + 432 < 2 ^ 64; omega)
  have hBadANeApp : pBadRetApp ≠ pApp := aligned_obj_ne arena 208#64 48#64 (by decide)
    (by show arena.toNat + 208 + 1 < 2 ^ 64; omega) (by show arena.toNat + 48 + 1 < 2 ^ 64; omega)
  have hDecSh2 : lkDecRc1 hdrSh2 = hdrSh1 := by decide
  have hIncApp : lkIncRcN hdrApp 1 = hdrApp := by decide
  clear hfit
  unfold Func.wpRoInd tc_run_s5_7_body
  -- Scenario 5: Defensive non-ground callback return + `scoped_obj_ref` `lk_dec` `2 -> 1`!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, _, hTry (0#64, pCtx, pHooks, pBadRetApp, ()) m _ _ ?_,
        fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
      refine drv_try_enter_cb (eData := 0x6666#64) (aData := 0x1111#64)
        hHooksNe hpANe hBadANe hBadANs rfl (by decide)
        hArgNe hArgNs (by decide) hm
        ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm; framecalc using hm⟩
        ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm
               rw [show pBadRetApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                 pBadRetApp + 24#64 by rw [BitVec.add_assoc]; rfl]
               framecalc using hm⟩
        ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm; framecalc using hm⟩
        ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm
               rw [show pArg + 8#64 + (hdrArg.other.setWidth 64 <<< 3) =
                 pArg + 16#64 by rw [BitVec.add_assoc]; rfl]
               framecalc using hm⟩ fun m5a hm5a => ?_
      refine Or.inl ⟨⟨hpAccel, rfl, rfl⟩, pApp, pRes, pBadRetApp, pBadRetObj, _,
        by dsimp only [tcRestMem, tcCfgsMem] at hm5a; framecalc using hm5a, ?_⟩
      rw [ite_eq_right hBadANeApp, ite_eq_left rfl]
      refine ⟨pAccel, pCbCfg, 1#32, 1#32, 0#64, 1#64, 1#64, _, hm5a, ?_⟩
      rw [ite_eq_right hBadONe,
        ite_eq_right (by show ¬ isTaggedScalar pBadRetObj = true; rw [hBadONs]; decide)]
      refine ⟨hdrSh2, 0x0000010000007777#64,
        ⟨_, by dsimp only [tcRestMem, tcBadObjMem] at hm5a
               rw [show pBadRetObj + 8#64 + (hdrSh2.other.setWidth 64 <<< 3) =
                 pBadRetObj + 24#64 by rw [BitVec.add_assoc]; rfl]
               framecalc using hm5a⟩, ?_⟩
      rw [ite_eq_left (by decide : lkDataIsGround 0x0000010000007777#64 = false)]
      intro m5b hm5b; clear hm m hm5a m5a hTry
      dsimp only [lkDecNonFreeSpec]
      have hBadOOk : ¬ (pBadRetObj = 0#64 ∨ isTaggedScalar pBadRetObj = true) := by
        intro hc; rcases hc with h0 | hs; exact hBadONe h0; rw [hBadONs] at hs; cases hs
      rw [ite_eq_right hBadOOk]
      refine ⟨hdrSh2, _, by decide,
        by dsimp only [tcRestMem, tcBadObjMem] at hm5b; framecalc using hm5b,
        fun m5c hm5c => ?_⟩
      rw [hDecSh2] at hm5c
      refine ⟨1#32, _,
        by unfold lkAccelHooksMem at hm5c; framecalc using hm5c,
        fun m6 hm6 => ?_⟩
      clear hm5b m5b hm5c m5c
      -- Scenario 6: Mode-V callback hit on `pApp` + ground cache store!
      have hm6Unf : (cell (t := i32) (pHooks + 16#64) 0#32 ⋆ cell64 pBadRetObj hdrSh1.toWord ⋆
          (cell64 pHooks pAccel ⋆ cell64 (pHooks + 8#64) pCbCfg ⋆
           cell (t := i32) (pHooks + 20#64) 1#32 ⋆ cell64 (pHooks + 24#64) 0#64 ⋆
           cell64 (pHooks + 32#64) 1#64 ⋆ cell64 (pHooks + 40#64) 2#64 ⋆
           lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
           lkWhnfCacheMem (pCtx + 8#64) pSlot 1#64 0#64 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
           lkWhnfEntriesMem pSlot [⟨0#64, 0#64, 0#64⟩] ⋆
           cell64 (pBadRetObj + 8#64) 1#64 ⋆ cell64 (pBadRetObj + 16#64) pArg ⋆
           cell64 (pBadRetObj + 24#64) 0x0000010000007777#64 ⋆
           tcObjsMem arena ⋆ tcCfgsMem arena ⋆ FRem)) m6 := by
        unfold lkAccelHooksMem at hm6
        rw [show LeanObjHdr.bytesRep.atPtr (arena + (arena &&& 1#64) + 248#64) hdrSh1 =
          cell64 pBadRetObj hdrSh1.toWord from rfl] at hm6
        framecalc using hm6
      clear hm6
      sym =>
        fsteps
        tactic =>
          have hm6' : (lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 0#64 1#64 2#64 ⋆
              tcRestMem arena [⟨0#64, 0#64, 0#64⟩] 0#64 hdrSh1 FRem) m6 := by
            dsimp only [lkAccelHooksMem, tcRestMem, tcBadObjMem]
            rw [show LeanObjHdr.bytesRep.atPtr (arena + (arena &&& 1#64) + 248#64) hdrSh1 =
              cell64 pBadRetObj hdrSh1.toWord from rfl]
            framecalc using hm6Unf
          clear hm6Unf
          refine ⟨_, _, hWhnf (0#64, pCtx, pHooks, pApp, pFb, pFbCfg, ()) m6 _ _ ?_,
            fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
          refine drv_whnf_empty_miss hAppNe hAppNs hCtxNe hSlotNe
            ⟨_, by dsimp only [tcRestMem] at hm6'; framecalc using hm6'⟩
            (drv_sync_of_cells hCtxNe (by dsimp only [tcRestMem] at hm6'; framecalc using hm6'))
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6'
                   rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                     pApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6'⟩ (by decide)
            ⟨_, by dsimp only [tcRestMem] at hm6'; framecalc using hm6'⟩ ?_
          refine drv_try_enter_cb (eData := 0x2222#64) (aData := 0x1111#64)
            hHooksNe hpANe hAppNe hAppNs rfl (by decide)
            hArgNe hArgNs (by decide) hm6'
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6'; framecalc using hm6'⟩
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6'
                   rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                     pApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6'⟩
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6'; framecalc using hm6'⟩
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6'
                   rw [show pArg + 8#64 + (hdrArg.other.setWidth 64 <<< 3) =
                     pArg + 16#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6'⟩ fun m6a hm6a => ?_
          refine Or.inl ⟨⟨hpAccel, rfl, rfl⟩, pApp, pRes, pBadRetApp, pBadRetObj, _,
            by dsimp only [tcRestMem, tcCfgsMem] at hm6a; framecalc using hm6a, ?_⟩
          rw [ite_eq_left rfl]
          refine ⟨pAccel, pCbCfg, 1#32, 1#32, 0#64, 1#64, 2#64, _, hm6a, ?_⟩
          rw [ite_eq_right hResNe,
            ite_eq_right (by show ¬ isTaggedScalar pRes = true; rw [hResNs]; decide)]
          refine ⟨hdrApp, 0x4444#64,
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6a
                   rw [show pRes + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                     pRes + 24#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6a⟩, ?_⟩
          rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x4444#64 = false)]
          intro m6b hm6b; clear hm6' m6 hm6a m6a
          dsimp only
          rw [ite_eq_right hCtxNe]
          refine ⟨0#32, _, by dsimp only [tcRestMem] at hm6b; framecalc using hm6b, ?_⟩
          rw [ite_eq_right (by intro h; exact h rfl), ite_eq_left hResNe, ite_eq_right hCtxNe]
          refine ⟨1#32, _, by dsimp only [tcRestMem] at hm6b; framecalc using hm6b, ?_⟩
          rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
          dsimp only [lkCpp0WhnfCachePutGroundSpec]
          rw [ite_eq_right (by intro hc; rcases hc with h1 | h2 | h3 | h4 | h5
                               exact hCacheNe h1; exact hAppNe h2; exact hResNe h3
                               rw [hAppNs] at h4; cases h4; rw [hResNs] at h5; cases h5)]
          refine ⟨hdrApp, hdrApp, 0x2222#64, 0x4444#64,
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6b
                   rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                     pApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6b⟩,
            ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm6b
                   rw [show pRes + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                     pRes + 24#64 by rw [BitVec.add_assoc]; rfl]
                   framecalc using hm6b⟩, ?_⟩
          rw [ite_eq_right (by decide)]
          refine ⟨pSlot, 1#64, 0#64,
            lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 (0#64 + 1#64) 1#64 2#64 ⋆
              lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
              cell (t := i32) (pCtx + 68#64) 1#32 ⋆ tcBadObjMem arena hdrSh1 ⋆
              tcObjsMem arena ⋆ tcCfgsMem arena ⋆ FRem, ?_⟩
          rw [ite_eq_right (by simp [hSlotNe])]
          refine ⟨[⟨0#64, 0#64, 0#64⟩], rfl, by decide, by decide,
            by dsimp only [tcRestMem] at hm6b; framecalc using hm6b, ?_⟩
          have hputEq : lkWhnfProbePut [⟨0#64, 0#64, 0#64⟩] (1#64 - 1#64).toNat
              pApp pRes (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
              ([⟨0#64, 0#64, 0#64⟩] : List LkWhnfEntryVal).length =
              ([⟨pApp, pRes, 1#64⟩], true) := by
            rw [show (lkHashU64 pApp &&& (1#64 - 1#64)).toNat = 0 by simp]; rfl
          rw [hputEq]
          simp only [Bool.true_eq_false, ↓reduceIte]
          dsimp only [lkIncSpec]
          have hAppOk : ¬ (pApp = 0#64 ∨ isTaggedScalar pApp = true) := by
            intro hc; rcases hc with h0 | hs; exact hAppNe h0; rw [hAppNs] at hs; cases hs
          have hResOk : ¬ (pRes = 0#64 ∨ isTaggedScalar pRes = true) := by
            intro hc; rcases hc with h0 | hs; exact hResNe h0; rw [hResNs] at hs; cases hs
          rw [ite_eq_right hAppOk]
          refine ⟨hdrApp, _, by dsimp only [tcRestMem, tcObjsMem] at hm6b; framecalc using hm6b,
            fun m6c hm6c => ?_⟩
          rw [hIncApp] at hm6c
          rw [ite_eq_right hResOk]
          refine ⟨hdrApp, _, by framecalc using hm6c, fun m6d hm6d => ?_⟩
          rw [hIncApp] at hm6d
          refine ⟨lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 1#64 1#64 2#64 ⋆
              lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
              cell (t := i32) (pCtx + 68#64) 1#32 ⋆ tcBadObjMem arena hdrSh1 ⋆
              tcObjsMem arena ⋆ tcCfgsMem arena ⋆ FRem,
            by dsimp only [tcObjsMem]; framecalc using hm6d, fun m7 hm7 => ?_⟩
          clear hm6b m6b hm6c m6c hm6d m6d
          -- Scenario 7: Ground WHNF cache hit parity (`pRes`, `hits` stays `1`)!
          unfold lkAccelHooksMem at hm7
          intro Js6 hJs6
          have hJ6 : Js6.1 (1#64, ()) m7 := by
            apply hJs6.1
            sym =>
              fsteps
              tactic =>
                have hm7' : (lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 1#64 1#64 2#64 ⋆
                    tcRestMem arena [⟨pApp, pRes, 1#64⟩] 1#64 hdrSh1 FRem) m7 := by
                  unfold lkAccelHooksMem tcRestMem; framecalc using hm7
                clear hm7
                refine ⟨_, _, hWhnf (0#64, pCtx, pHooks, pApp, pFb, pFbCfg, ()) m7 _ _ ?_,
                  fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
                dsimp only [lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
                rw [ite_eq_right hAppNe, ite_eq_right hCtxNe]
                refine ⟨1#32, _, by dsimp only [tcRestMem] at hm7'; framecalc using hm7', ?_⟩
                rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                refine ⟨true,
                  drv_sync_of_cells hCtxNe
                    (by dsimp only [tcRestMem] at hm7'; framecalc using hm7'), ?_⟩
                rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
                dsimp only [lkWhnfCacheLookupSpec]
                rw [ite_eq_right hAppOk]
                refine ⟨hdrApp, 0x2222#64,
                  ⟨_, by dsimp only [tcRestMem, tcObjsMem] at hm7'
                         rw [show pApp + 8#64 + (hdrApp.other.setWidth 64 <<< 3) =
                           pApp + 24#64 by rw [BitVec.add_assoc]; rfl]
                         framecalc using hm7'⟩, ?_⟩
                rw [ite_eq_right (by decide : ¬ lkDataIsGround 0x2222#64 = false)]
                refine ⟨pSlot, 1#64, 1#64,
                  lkAccelHooksMem pHooks pAccel pCbCfg 0#32 1#32 1#64 1#64 2#64 ⋆
                    lkWhnfCtxSyncCells pCtx 0#64 0#64 0#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
                    cell (t := i32) (pCtx + 68#64) 1#32 ⋆ tcBadObjMem arena hdrSh1 ⋆
                    tcObjsMem arena ⋆ tcCfgsMem arena ⋆ FRem, ?_⟩
                rw [ite_eq_right (by simp [hSlotNe])]
                refine ⟨[⟨pApp, pRes, 1#64⟩], rfl, by simp, by simp,
                  by dsimp only [tcRestMem] at hm7'; framecalc using hm7', ?_⟩
                have hlk1 : lkWhnfProbeLookup [⟨pApp, pRes, 1#64⟩]
                    (1#64 - 1#64).toNat pApp
                    (lkHashU64 pApp &&& (1#64 - 1#64)).toNat
                    ([⟨pApp, pRes, 1#64⟩] : List LkWhnfEntryVal).length = pRes := by
                  rw [show (lkHashU64 pApp &&& (1#64 - 1#64)).toNat = 0 by simp]
                  simp [lkWhnfProbeLookup]
                rw [hlk1, ite_eq_left hResNe]
                dsimp only [lkIncSpec]
                rw [ite_eq_right hResOk]
                refine ⟨hdrApp, _,
                  by dsimp only [tcRestMem, tcObjsMem] at hm7'; framecalc using hm7',
                  fun m8 hm8 => ?_⟩
                rw [hIncApp] at hm8
                unfold lkAccelHooksMem lkWhnfCacheMem at hm8
                clear hm7' m7 hWhnf
                intro Js7 hJs7
                have hJ7 : Js7.1 (1#64, ()) m8 := by
                  apply hJs7.1
                  sym => fsteps
                sym => fsteps; tactic => exact hJ7
          sym => fsteps; tactic => exact hJ6

private theorem lk_tc_accel_native_drv_wp (ro : RoState) (Γ : Env)
    (hArena : Γ.Has "tc_init_arena" tcInitArenaSpec)
    (hS14 : Γ.Has "tc_run_s1_4" (tcRunS14Spec ro))
    (hS57 : Γ.Has "tc_run_s5_7" (tcRunS57Spec ro)) :
    ∀ xs m Q X, lkTcDrvSpec ro xs m Q X →
      Func.wpRoInd ro Γ (tcCbCodeSpec ro) lk_tc_accel_native_drv.body xs m Q X := by
  dsimp [lk_tc_accel_native_drv]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨pAccel, pFb, R, hpAccel, hpFb, hpANe, hpFNe, hfit, hm, hQ⟩
  unfold Func.wpRoInd lk_tc_accel_native_drv_body
  refine ⟨_, _, hArena (arena, ()) m _ _ ⟨R, hm, fun FRem m1 hm1 => ?_⟩,
    fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
  clear hm m hArena
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, _, hS14 (arena, ()) m1 _ _
        ⟨pAccel, pFb, FRem, hpAccel, hpFb, hpANe, hpFNe, hfit, hm1, fun m2 hm2 => ?_⟩,
        fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
      clear hm1 m1 hS14
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, _, hS57 (arena, ()) m2 _ _
            ⟨pAccel, pFb, FRem, hpAccel, hpFb, hpANe, hpFNe, hfit, hm2, fun m3 => ?_⟩,
            fun _ _ hr => hr, fun _ _ _ _ hf => hf⟩
          clear hm2 m2 hS57
          sym => fsteps

/-! ## 4. Public `StratifiedFnsOk` & Arch-Free `RoHostBuildOk` Realization Theorems -/

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem lkTcNativeSpecs_nodup (ro : RoState) :
    ((lkTcPureSpecs ++ lkTcTailSpecs ro).map SpecEntry.name).Nodup := by
  change (["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_expr_data",
    "lk_inc_n", "lk_inc", "lk_dec_ref_inline", "lk_dec",
    "lk_hash_u64", "lk_expr_is_ground", "lk_whnf_cache_lookup",
    "lk_cpp0_accel_hooks_init", "lk_cpp0_whnf_cache_put_ground",
    "tc_test_accel_cb", "tc_test_fallback_cb",
    "lk_cpp0_try_reduce_accel", "lk_cpp0_whnf_core_accel",
    "tc_init_obj4", "tc_init_arena", "tc_run_s1_4", "tc_run_s5_7",
    "lk_tc_accel_native_drv"] : List Sym).Nodup
  decide

private theorem tcCbCodeSpec_le_stratified {bounds : List (Sym × Nat)}
    (hlen : bounds.length = 22)
    (hcb1 : (bounds.getD 13 ("", 0)).2 ≤ tcIndBudgetVal)
    (hcb2 : (bounds.getD 14 ("", 0)).2 ≤ tcIndBudgetVal)
    (ro : RoState) {pre : List Fn}
    (hpre_eq : pre = lkTcNativeFns.take pre.length) (hpre_ge : 15 ≤ pre.length)
    (hpre_le : pre.length ≤ 22) :
    ∀ p as bs xs m Q X,
      tcCbCodeSpec ro p as bs xs m Q X →
      codeSpecOfBounds ro (lkTcNativeEnv ro) tcIndBudgetVal
        (pre.zipWith (fun g b => (g.sig, b))
          (bounds.take pre.length |>.map Prod.snd)).reverse
        (fun _ _ _ _ _ _ _ => False) p as bs xs m Q X := by
  intro p as bs xs m Q X hcb
  have hSat := Env.Sat.ofTable_self (lkTcNativeSpecs_nodup ro)
  have hmemZip : ∀ (k : Nat) (hk : k < pre.length) (hkB : k < bounds.length),
      (pre[k].sig, bounds[k].2) ∈
        (pre.zipWith (fun g b => (g.sig, b)) (bounds.take pre.length |>.map Prod.snd)).reverse := by
    intro k hk hkB
    rw [List.mem_reverse, List.mem_iff_getElem]
    have hlenZ : (pre.zipWith (fun g b => (g.sig, b))
        (bounds.take pre.length |>.map Prod.snd)).length = pre.length := by
      simp [List.length_zipWith, List.length_take]; omega
    refine ⟨k, by omega, ?_⟩
    simp [List.getElem_zipWith]
  rcases hcb with ⟨⟨hca, rfl, rfl⟩, hs⟩ | ⟨⟨hca, rfl, rfl⟩, hs⟩
  · refine Or.inr ⟨(tc_test_accel_cb.sig, bounds[13]'(by omega) |>.2), ?_, rfl, rfl, ?_, hca, ?_⟩
    · have h13q : pre[13]? = some tc_test_accel_cb := by
        rw [hpre_eq, List.getElem?_take_of_lt (by omega)]; rfl
      have h13 : pre[13]'(by omega) = tc_test_accel_cb :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), h13q])
      simpa [h13] using hmemZip 13 (by omega) (by omega)
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 13 < bounds.length)]
        using hcb1
    · exact has_of_sat_mem hSat (by
        refine List.mem_append_left _ ?_
        dsimp only [lkTcPureSpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ _ _ _ hs
  · refine Or.inr ⟨(tc_test_fallback_cb.sig, bounds[14]'(by omega) |>.2), ?_, rfl, rfl, ?_, hca, ?_⟩
    · have h14q : pre[14]? = some tc_test_fallback_cb := by
        rw [hpre_eq, List.getElem?_take_of_lt (by omega)]; rfl
      have h14 : pre[14]'(by omega) = tc_test_fallback_cb :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), h14q])
      simpa [h14] using hmemZip 14 (by omega) (by omega)
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 14 < bounds.length)]
        using hcb2
    · exact has_of_sat_mem hSat (by
        refine List.mem_append_left _ ?_
        dsimp only [lkTcPureSpecs]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) _ _ _ _ hs

private theorem ofTable_exact {tbl : List SpecEntry} (hnd : (tbl.map SpecEntry.name).Nodup)
    {e : SpecEntry} (hmem : e ∈ tbl) {xs : Tup Val e.as} {m : Mem 64}
    {Q : Post e.rs} {X : XPost} (hno : e.noExit = false)
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) :
    e.spec xs m Q X := by
  induction tbl with
  | nil => exact nomatch hmem
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [Env.ofTable] at h
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rcases h with ⟨⟨_, _, _⟩, hcast⟩ | ⟨hne, _⟩
      · simpa [SpecEntry.cast, SpecEntry.eff, hno] using hcast
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, htail⟩
      · exact absurd (heq ▸ List.mem_map_of_mem hrest) hnd.1
      · exact ih hnd.2 hrest htail

public section

theorem lkTcNative_realization_hfns {bounds certBounds : List (Sym × Nat)}
    (hlen : bounds.length = 22)
    (hcb1 : (bounds.getD 13 ("", 0)).2 ≤ tcIndBudgetVal)
    (hcb2 : (bounds.getD 14 ("", 0)).2 ≤ tcIndBudgetVal)
    (hEqBounds : certBounds = bounds) :
    StratifiedFnsOk lkTcNativeMod lkTcNativeEnv tcIndBudgetVal certBounds := by
  intro ro _hconf pre f post hsp
  have hSat := Env.Sat.ofTable_self (lkTcNativeSpecs_nodup ro)
  have hNd := lkTcNativeSpecs_nodup ro
  have hPreEq : pre = lkTcNativeFns.take pre.length := by
    have h := congrArg (List.take pre.length) hsp
    simpa [lkTcNativeMod, List.take_left] using h.symm
  have hFAt : lkTcNativeFns[pre.length]? = some f := by
    have h : (pre ++ f :: post)[pre.length]? = some f := by simp
    rw [← hsp] at h; exact h
  have hLt : pre.length < 22 := by
    have h := congrArg List.length hsp
    simp [lkTcNativeMod, lkTcNativeFns] at h; omega
  have hHasPure : ∀ {nm as bs S},
      (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkTcPureSpecs →
      (lkTcNativeEnv ro).Has nm S :=
    fun hm => has_of_sat_mem hSat (List.mem_append_left _ hm)
  have hHasTail : ∀ {nm as bs S},
      (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkTcTailSpecs ro →
      (lkTcNativeEnv ro).Has nm S :=
    fun hm => has_of_sat_mem hSat (List.mem_append_right _ hm)
  have hExactPure : ∀ {nm as bs S},
      (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkTcPureSpecs →
      ∀ xs m P E, lkTcNativeEnv ro nm as bs xs m P E → S xs m P E :=
    fun hm xs m P E hs => ofTable_exact hNd (List.mem_append_left _ hm) rfl hs
  have hExactTail : ∀ {nm as bs S},
      (⟨nm, as, bs, S, false⟩ : SpecEntry) ∈ lkTcTailSpecs ro →
      ∀ xs m P E, lkTcNativeEnv ro nm as bs xs m P E → S xs m P E :=
    fun hm xs m P E hs => ofTable_exact hNd (List.mem_append_right _ hm) rfl hs
  have hIdx : pre.length = 0 ∨ pre.length = 1 ∨ pre.length = 2 ∨ pre.length = 3 ∨
      pre.length = 4 ∨ pre.length = 5 ∨ pre.length = 6 ∨ pre.length = 7 ∨
      pre.length = 8 ∨ pre.length = 9 ∨ pre.length = 10 ∨ pre.length = 11 ∨
      pre.length = 12 ∨ pre.length = 13 ∨ pre.length = 14 ∨ pre.length = 15 ∨
      pre.length = 16 ∨ pre.length = 17 ∨ pre.length = 18 ∨ pre.length = 19 ∨
      pre.length = 20 ∨ pre.length = 21 := by omega
  rcases hIdx with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_is_scalar_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_is_scalar_wp _ xs m P E
      (hExactPure (by dsimp only [lk_is_scalar, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_obj_tag_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_obj_tag_wp _ xs m P E
      (hExactPure (by dsimp only [lk_obj_tag, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_ctor_get_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_ctor_get_wp _ xs m P E
      (hExactPure (by dsimp only [lk_ctor_get, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_expr_data_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_expr_data_wp _ xs m P E
      (hExactPure (by dsimp only [lk_expr_data, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_inc_n_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_inc_n_wp _ xs m P E
      (hExactPure (by dsimp only [lk_inc_n, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_inc_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_inc_wp _
      (hHasPure (by simp [lkTcPureSpecs])) xs m P E
      (hExactPure (by dsimp only [lk_inc, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_dec_ref_inline_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_dec_ref_inline_wp _
      xs m P E (hExactPure (by dsimp only [lk_dec_ref_inline, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_dec_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_dec_local_wp _
      (hHasPure (by simp [lkTcPureSpecs])) xs m P E
      (hExactPure (by dsimp only [lk_dec, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_hash_u64_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_hash_u64_wp _ xs m P E
      (hExactPure (by dsimp only [lk_hash_u64, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_expr_is_ground_wf, fun xs m P E hs => func_wp_to_wpRoInd (lk_expr_is_ground_wp _
      (hHasPure (by simp [lkTcPureSpecs])) xs m P E
      (hExactPure (by dsimp only [lk_expr_is_ground, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_whnf_cache_lookup_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (lk_whnf_cache_lookup_wp _ (hHasPure (by simp [lkTcPureSpecs]))
        (hHasPure (by simp [lkTcPureSpecs])) xs m P E
        (hExactPure (by dsimp only [lk_whnf_cache_lookup, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_cpp0_accel_hooks_init_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (lk_cpp0_accel_hooks_init_wp _ xs m P E
        (hExactPure (by dsimp only [lk_cpp0_accel_hooks_init, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_cpp0_whnf_cache_put_ground_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (lk_cpp0_whnf_cache_put_ground_wp _
        (hHasPure (by simp [lkTcPureSpecs])) (hHasPure (by simp [lkTcPureSpecs]))
        (hHasPure (by simp [lkTcPureSpecs])) (hHasPure (by simp [lkTcPureSpecs])) xs m P E
        (hExactPure (by dsimp only [lk_cpp0_whnf_cache_put_ground, lkTcPureSpecs]; simp)
          xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_test_accel_cb_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (tc_test_accel_cb_wp _ xs m P E
        (hExactPure (by dsimp only [tc_test_accel_cb, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_test_fallback_cb_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (tc_test_fallback_cb_wp _ xs m P E
        (hExactPure (by dsimp only [tc_test_fallback_cb, lkTcPureSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_cpp0_try_reduce_accel_wf, fun xs m P E hs => ?_⟩
    have hbase := lk_cpp0_try_reduce_accel_wp_nonfree ro (lkTcNativeEnv ro) (tcCbCodeSpec ro)
      (hHasPure (by simp [lkTcPureSpecs])) (hHasPure (by simp [lkTcPureSpecs]))
      (hHasPure (by simp [lkTcPureSpecs])) (hHasPure (by simp [lkTcPureSpecs]))
      (hHasPure (by simp [lkTcPureSpecs])) xs m P E
      (hExactTail (by dsimp only [lk_cpp0_try_reduce_accel, lkTcTailSpecs]; simp) xs m P E hs)
    rw [hEqBounds]
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ g => g)
      (tcCbCodeSpec_le_stratified hlen hcb1 hcb2 ro hPreEq (by omega) (by omega))
      (fun _ _ p => p) (fun _ _ _ _ x => x) _ m hbase
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_cpp0_whnf_core_accel_wf, fun xs m P E hs => ?_⟩
    have hbase := lk_cpp0_whnf_core_accel_wp_gen ro (lkTcNativeEnv ro) (tcCbCodeSpec ro)
      lkDecNonFreeSpec
      (hHasPure (by simp [lkTcPureSpecs])) (hHasPure (by simp [lkTcPureSpecs]))
      (hHasPure (by simp [lkTcPureSpecs])) (hHasTail (by simp [lkTcTailSpecs]))
      (hHasPure (by simp [lkTcPureSpecs])) xs m P E
      (hExactTail (by dsimp only [lk_cpp0_whnf_core_accel, lkTcTailSpecs]; simp) xs m P E hs)
    rw [hEqBounds]
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ g => g)
      (tcCbCodeSpec_le_stratified hlen hcb1 hcb2 ro hPreEq (by omega) (by omega))
      (fun _ _ p => p) (fun _ _ _ _ x => x) _ m hbase
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_init_obj4_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (tc_init_obj4_wp _ xs m P E
        (hExactTail (by dsimp only [tc_init_obj4, lkTcTailSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_init_arena_wf, fun xs m P E hs => func_wp_to_wpRoInd
      (tc_init_arena_wp _ (hHasTail (by simp [lkTcTailSpecs])) xs m P E
        (hExactTail (by dsimp only [tc_init_arena, lkTcTailSpecs]; simp) xs m P E hs))⟩
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_run_s1_4_wf, fun xs m P E hs => ?_⟩
    have hbase := tc_run_s1_4_wp ro (lkTcNativeEnv ro)
      (hHasPure (by simp [lkTcPureSpecs]))
      (hHasTail (by simp [lkTcTailSpecs])) (hHasTail (by simp [lkTcTailSpecs])) xs m P E
      (hExactTail (by dsimp only [tc_run_s1_4, lkTcTailSpecs]; simp) xs m P E hs)
    rw [hEqBounds]
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ g => g)
      (tcCbCodeSpec_le_stratified hlen hcb1 hcb2 ro hPreEq (by omega) (by omega))
      (fun _ _ p => p) (fun _ _ _ _ x => x) _ m hbase
  · rw [h] at hFAt; cases hFAt
    refine ⟨tc_run_s5_7_wf, fun xs m P E hs => ?_⟩
    have hbase := tc_run_s5_7_wp ro (lkTcNativeEnv ro)
      (hHasTail (by simp [lkTcTailSpecs])) (hHasTail (by simp [lkTcTailSpecs])) xs m P E
      (hExactTail (by dsimp only [tc_run_s5_7, lkTcTailSpecs]; simp) xs m P E hs)
    rw [hEqBounds]
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ g => g)
      (tcCbCodeSpec_le_stratified hlen hcb1 hcb2 ro hPreEq (by omega) (by omega))
      (fun _ _ p => p) (fun _ _ _ _ x => x) _ m hbase
  · rw [h] at hFAt; cases hFAt
    refine ⟨lk_tc_accel_native_drv_wf, fun xs m P E hs => ?_⟩
    have hbase := lk_tc_accel_native_drv_wp ro (lkTcNativeEnv ro)
      (hHasTail (by simp [lkTcTailSpecs]))
      (hHasTail (by simp [lkTcTailSpecs])) (hHasTail (by simp [lkTcTailSpecs])) xs m P E
      (hExactTail (by dsimp only [lk_tc_accel_native_drv, lkTcTailSpecs]; simp) xs m P E hs)
    rw [hEqBounds]
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ g => g)
      (tcCbCodeSpec_le_stratified hlen hcb1 hcb2 ro hPreEq (by omega) (by omega))
      (fun _ _ p => p) (fun _ _ _ _ x => x) _ m hbase

/-- Decidable check that both real 8-byte callback targets live at strictly positive offsets
inside `img.text` (guaranteeing non-null runtime code addresses `pAccel ≠ 0#64` and `pFb ≠ 0#64`
even when `baseAddr = 0`!). -/
@[expose] def checkTcCbOffsetsPos (img : RoCodeImage) : Bool :=
  match img.entry? "tc_test_accel_cb", img.entry? "tc_test_fallback_cb" with
  | some offA, some offF =>
    decide (0 < offA ∧ offA < img.text.size ∧ 0 < offF ∧ offF < img.text.size)
  | _, _ => false

/-- Arch-free direct `RoHostBuildOk` + `DirectCertGen.fnSpecGen_of_stratified` realization theorem
for `lkTcNativeMod` targeting ANY `byteSemRoRel` (`Amd64.Native.byteSemRoRel` or
`Arm64.Native.byteSemRoRel`)! -/
theorem lkTcNative_realize_spec
    (N : NativeMachine) [PostPairOkGen N.abi.T]
    {L : LowInitStateOps N.abi} (hBaseEq : L.arenaBase = N.arenaBase)
    (hL : LowInitStateOk N.addrEq L)
    {semRo semRoRel : RoNativeSem} {nX maxBound : Nat}
    (cert : DirectCertGen N.abi.T lkTcNativeCtx lkTcNativeMod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : lkTcNativeCtx.indBudget + N.abi.T.frame.raBytes ≤ 2 ^ 64)
    (img : RoCodeImage) (hostOf : Int64 → N.abi.T.mach.Host)
    (hbuildOk : RoHostBuildOk N semRo semRoRel lkTcNativeExports cert.code img hostOf)
    (hroConf : RoImgConformsAt img lkTcNativeMod)
    (htables : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∀ {kT : Nat}, (emitTables N.abi.T.toIsa lkTcNativeCtx.tables).IsInfixAt cert.code kT →
        N.abi.T.TablesOk (hostOf baseAddr) lkTcNativeCtx.tables)
    (hlen : cert.bounds.length = 22)
    (hcb1 : (cert.bounds.getD 13 ("", 0)).2 ≤ tcIndBudgetVal)
    (hcb2 : (cert.bounds.getD 14 ("", 0)).2 ≤ tcIndBudgetVal)
    (hOffPos : checkTcCbOffsetsPos img = true) :
    img.Spec semRoRel lkTcNativeDom "lk_tc_accel_native_drv" lkTcNativeAbi lkTcNativePost := by
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hfnMem : "lk_tc_accel_native_drv" ∈ lkTcNativeExports := by decide
  have hconfBase := conformingCallRoRel_of_dom_core N hBaseEq hL (extAddr := fun _ => none)
    (abi := lkTcNativeAbi) (maxBytes := maxNativeArenaBytes) hok.code_le_ro hok.ro_le_size
    hok.size_lt (hok.entry_ok "lk_tc_accel_native_drv" hfnMem) (Nat.le_refl _)
  have hconfEx : HostConfExRoRel N img (fun _ => none) "lk_tc_accel_native_drv"
      lkTcNativeAbi lkTcNativeDom maxNativeStack :=
    fun ins hdom => hconfBase ins ((Bool.and_eq_true _ _).mp hdom).1
  have hmemDrv : (⟨"lk_tc_accel_native_drv", [i64], [i64], lk_tc_accel_native_drv_body⟩ : Fn) ∈
      lkTcNativeMod.fns := by
    simp [lkTcNativeMod, lkTcNativeFns, lk_tc_accel_native_drv]
  have hndFns : (lkTcNativeMod.fns.map Fn.name).Nodup := by decide
  have hhfns := lkTcNative_realization_hfns hlen hcb1 hcb2 rfl
  refine hbuildOk.lift_roRel (bound := cert.bound "lk_tc_accel_native_drv") (nX := nX)
    (Nat.le_trans (cert.bound_le_max "lk_tc_accel_native_drv") hmax) (by decide) hconfEx
    fun baseAddr halign hfit => ?_
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let h := hostOf baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hinfHost : cert.code.IsInfixAt (N.abi.T.mach.prog h) 0 :=
    ⟨tail, by rw [List.drop_zero]; exact hprog.symm⟩
  have hconfRo := hroConf baseAddr halign hfit
  have hfnSpec := (cert.fnSpecGen_of_stratified (ro := ro) (Γ := lkTcNativeEnv ro)
    (Ψ_ext := fun _ _ _ _ _ _ _ => False) hindFit hinfHost hlblUniq hndFns
    (fun _ hx => nomatch hx)
    (htables baseAddr halign hfit (cert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩))
    hroOk hcaOk (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun pre f post hsp => by
      simpa [List.append_nil, lkTcNativeCtx, CompileCtx.roInd] using
        hhfns ro hconfRo pre f post hsp)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hmemDrv).2
  unfold checkTcCbOffsetsPos at hOffPos
  cases hEA : img.entry? "tc_test_accel_cb" with
  | none => simp [hEA] at hOffPos
  | some offA =>
    rw [hEA] at hOffPos
    cases hEF : img.entry? "tc_test_fallback_cb" with
    | none => simp [hEF] at hOffPos
    | some offF =>
      rw [hEF] at hOffPos
      have ⟨hPosA, hLtA, hPosF, hLtF⟩ := of_decide_eq_true hOffPos
      have hpA : ro.codeAddr "tc_test_accel_cb" =
          some (baseAddr.toBitVec + BitVec.ofNat 64 offA) := by
        simp [ro, RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, hEA]
      have hpF : ro.codeAddr "tc_test_fallback_cb" =
          some (baseAddr.toBitVec + BitVec.ofNat 64 offF) := by
        simp [ro, RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, hEF]
      have hBaseToNat : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
      have hpANe : baseAddr.toBitVec + BitVec.ofNat 64 offA ≠ 0#64 := by
        intro hz
        have htn := congrArg BitVec.toNat hz
        rw [BitVec.toNat_add, hBaseToNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
        simp at htn; omega
      have hpFNe : baseAddr.toBitVec + BitVec.ofNat 64 offF ≠ 0#64 := by
        intro hz
        have htn := congrArg BitVec.toNat hz
        rw [BitVec.toNat_add, hBaseToNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
        simp at htn; omega
      refine ⟨lkTcNativeEnv ro "lk_tc_accel_native_drv" [i64] [i64], hfnSpec, ?_⟩
      intro ins hdom inBufs scrBufs hin hscr _ hnws m hm _
      have hsize : ins.size = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom).2
      rcases hin with ⟨hinLen, _⟩
      rcases hscr with ⟨hscrLen, hscrElem⟩
      cases inBufs with
      | cons _ _ => simp [hsize] at hinLen
      | nil =>
        cases scrBufs with
        | nil => simp [lkTcNativeAbi] at hscrLen
        | cons sb0 sbRest =>
          cases sbRest with
          | cons _ _ => simp [lkTcNativeAbi] at hscrLen
          | nil =>
            have hsbLen : sb0.2.length = 512 := by
              have h0 := hscrElem 0 (by simp [lkTcNativeAbi])
              rw [show sb0.2 = List.replicate 512 0 from h0, List.length_replicate]
            have hnw0 : sb0.1.toNat + sb0.2.length < 2 ^ 64 := hnws sb0 List.mem_cons_self
            have hfitSb : sb0.1.toNat + 512 < 2 ^ 64 := by omega
            have hmReg : (region sb0.1 512 ⋆ emp) m := by
              rw [sep_emp]
              exact ⟨sb0.2, hsbLen, (by simpa [arenaMem, sep_emp, emp_sep] using hm :
                sb0.2.At sb0.1 = m).symm⟩
            have hSat := Env.Sat.ofTable_self (lkTcNativeSpecs_nodup ro)
            exact has_of_sat_mem hSat (nm := "lk_tc_accel_native_drv") (S := lkTcDrvSpec ro)
              (List.mem_append_right _ (by simp [lkTcTailSpecs]))
              (sb0.1, ()) m _ (fun _ _ _ _ => False)
              ⟨_, _, emp, hpA, hpF, hpANe, hpFNe, hfitSb, hmReg, fun _ =>
                ⟨#[], ⟨rfl, fun _ hj => by simp [lkTcNativeAbi] at hj⟩, ⟨rfl, rfl⟩⟩⟩

theorem lkTcNative_end_to_end_of_spec {sem : RoNativeSem} {img : RoCodeImage}
    (hspec : img.Spec sem lkTcNativeDom "lk_tc_accel_native_drv" lkTcNativeAbi lkTcNativePost)
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (hret : img.Returns sem "lk_tc_accel_native_drv" lkTcNativeAbi ins obs) :
    obs.rc = expectedTcAccelRc ∧ obs.outs = #[] :=
  img.post_of_returns hspec hdom hret

theorem lkTcNative_exists_run_of_spec {sem : RoNativeSem} {img : RoCodeImage}
    (hspec : img.Spec sem lkTcNativeDom "lk_tc_accel_native_drv" lkTcNativeAbi lkTcNativePost) :
    ∃ obs, img.Returns sem "lk_tc_accel_native_drv" lkTcNativeAbi #[] obs ∧
      obs.rc = expectedTcAccelRc ∧ obs.outs = #[] := by
  obtain ⟨obs, hret, hrc, houts⟩ := img.total_of_spec hspec (ins := #[]) (by decide)
  exact ⟨obs, hret, hrc, houts⟩

theorem lkTcNative_consistent_of_spec {sem : RoNativeSem} {img : RoCodeImage}
    (hspec : img.Spec sem lkTcNativeDom "lk_tc_accel_native_drv" lkTcNativeAbi lkTcNativePost)
    {ins : NativeInputs} {obs₁ obs₂ : NativeObs}
    (hdom : lkTcNativeDom ins = true)
    (h1 : img.Returns sem "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₁)
    (h2 : img.Returns sem "lk_tc_accel_native_drv" lkTcNativeAbi ins obs₂) :
    obs₁ = obs₂ := by
  obtain ⟨hrc1, ho1⟩ := img.post_of_returns hspec hdom h1
  obtain ⟨hrc2, ho2⟩ := img.post_of_returns hspec hdom h2
  cases obs₁; cases obs₂
  simp only [NativeObs.mk.injEq]
  exact ⟨hrc1.trans hrc2.symm, ho1.trans ho2.symm⟩

end

/-! ## 5. `<= std3` Axiom Hygiene Audit -/

private theorem lkTcCommon_std3_bundle : True := by
  let _ := @lkTcNative_realization_hfns
  let _ := @lkTcNative_realize_spec
  let _ := @lkTcNative_end_to_end_of_spec
  let _ := @lkTcNative_exists_run_of_spec
  let _ := @lkTcNative_consistent_of_spec
  trivial

#assert_std3 lkTcCommon_std3_bundle

end LeanQbeTest.T.LkTypeCheckerAccelCommon
