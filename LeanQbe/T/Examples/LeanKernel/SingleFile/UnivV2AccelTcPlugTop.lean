/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugLifts
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Milestone-2B Live V2 Accelerator Capstone (`SingleFile/UnivV2AccelTcPlugTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) Milestone-2B capstone:

1. **Re-exports `lkSfV2AccelCb_total_safe_full`** (via `public import UnivV2AccelTcPlugNb5`):
   full 3-tier Decode-model callback total safety with **ZERO external `hNb5Safe`**.
2. **`lkSfV2AccelCb_mr128_live_safe`**: full live hit/miss MR 128 total memory safety of REAL
   compiled `sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb"` (all `32` compiled C0 functions,
   Tiers 1 + 2 + 3: `plug_nb4Cb_mr128` → `plug_nb5Cb_mr128` → `plug_modeVCb_mr128`) directly over
   `SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov`!
3. **`sfMemSafeAccelReachExtOk_v2Plug_live`**: discharges MR 128's `SfMemSafeAccelReachExtOk`
   directly for **LIVE hit/miss `lk_sf_v2_accel_cb`** (**NO `hCbMiss` miss-only restriction!**).
4. **`sfMpzBoundLe_budgetApi_7entries_v2Plug_live`**: wires LIVE hit/miss `lk_sf_v2_accel_cb`
   directly into ALL `7` MR 128 TC entries (`lk_tc_{check,ensure_sort,is_prop,is_def_eq,whnf,infer,
   ensure_sort_core}`) via `sfMpzBoundLe_budgetApi_7entries_rawExt` (**NO `hCbMiss`!**).
5. **`lkSfV2Ad4_budgetApi_v2Plug_live`**: wires LIVE hit/miss `lk_sf_v2_accel_cb` directly into
   ALL `4` V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`) via
   `lkSfV2Ad{Check,EnsureSort,IsProp,IsDefEq}_budgetApi_rawExt` (**NO `hCbMiss`!**).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineWpState
open TypeChecker.EngineProofs (lkTcInitSpec)
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeCb (lkCpp0MkProdNatNatGenSpec lkCpp0MkResOkPairGenSpec)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMpzBoundLePart1 UnivMpzBoundLePart2
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv sfV2AdMkCfg)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeTopBridge
  (lkSfV2AdCheck_budgetApi_rawExt lkSfV2AdEnsureSort_budgetApi_rawExt
   lkSfV2AdIsProp_budgetApi_rawExt lkSfV2AdIsDefEq_budgetApi_rawExt)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2AccelTcPlugNb5RecMr128 UnivV2AccelTcPlugMvCb UnivV2AccelTcPlugNbCb
open UnivV2AccelTcPlugNb5Cb UnivV2AccelTcPlugLifts
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "architecture-independence violation: imported {arch}"

private theorem pt_whnfCtx_to_region96 {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec
    64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64} {R : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr
      uc pi cpi cenv cver ⋆ R) m) : (region raw 96 ⋆ R) m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
  have hc4 : ∀ (a : BitVec 64) (v : BitVec 32) {P : Mem 64 → Prop},
      (cell (t := i32) a v ⋆ P) m → (region a 4 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell (t := i32) a v) (P' := region a 4)
      (fun _ h0 => ⟨scalarToBytes i32 v, rfl, h0.symm⟩) h
  have hc8 : ∀ (a : BitVec 64) (v : BitVec 64) {P : Mem 64 → Prop},
      (cell64 a v ⋆ P) m → (region a 8 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell64 a v) (P' := region a 8)
      (fun _ h0 => ⟨scalarToBytes i64 v, rfl, h0.symm⟩) h
  have h1 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 68#64) uc (by fperm hm)
        have hb := hc4 (raw + 64#64) werr (by fperm ha)
        rw [show raw + 64#64 + 4#64 = raw + 68#64 by bv_omega]; fperm hb)
  have h2 := FullWpBadHdr.sf_region_merge (a := raw + 72#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 76#64) cpi (by fperm h1)
        have hb := hc4 (raw + 72#64) pi (by fperm ha)
        rw [show raw + 72#64 + 4#64 = raw + 76#64 by bv_omega]; fperm hb)
  have h3 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by rw [show raw + 64#64 + 8#64 = raw + 72#64 by bv_omega]; fperm h2)
  have h4 := FullWpBadHdr.sf_region_merge (a := raw + 80#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 88#64) cver (by fperm h3)
        have hb := hc8 (raw + 80#64) cenv (by fperm ha)
        rw [show raw + 80#64 + 8#64 = raw + 88#64 by bv_omega]; fperm hb)
  have h5 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 16) (n₂ := 16) (by decide)
    (by rw [show raw + 64#64 + 16#64 = raw + 80#64 by bv_omega]; fperm h4)
  have h6 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 56#64) fuel0 (by fperm h5)
        have hb := hc8 (raw + 48#64) dcL (by fperm ha)
        rw [show raw + 48#64 + 8#64 = raw + 56#64 by bv_omega]; fperm hb)
  have h7 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 16) (n₂ := 32) (by decide)
    (by rw [show raw + 48#64 + 16#64 = raw + 64#64 by bv_omega]; fperm h6)
  have h8 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 40#64) dcC (by fperm h7)
        have hb := hc8 (raw + 32#64) dcE (by fperm ha)
        rw [show raw + 32#64 + 8#64 = raw + 40#64 by bv_omega]; fperm hb)
  have h9 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 16) (n₂ := 48) (by decide)
    (by rw [show raw + 32#64 + 16#64 = raw + 48#64 by bv_omega]; fperm h8)
  have h10 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 24#64) wcL (by fperm h9)
        have hb := hc8 (raw + 16#64) wcC (by fperm ha)
        rw [show raw + 16#64 + 8#64 = raw + 24#64 by bv_omega]; fperm hb)
  have h11 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 16) (n₂ := 64) (by decide)
    (by rw [show raw + 16#64 + 16#64 = raw + 32#64 by bv_omega]; fperm h10)
  have h12 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 8#64) wcE (by fperm h11)
        have hb := hc8 raw envP (by fperm ha)
        fperm hb)
  have h13 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 16) (n₂ := 80) (by decide)
    (by fperm h12)
  simpa using h13

public section

/-- **Full Live Hit/Miss MR 128 Total Memory Safety of REAL Compiled `lk_sf_v2_accel_cb`:**
discharges `sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb"` across ALL `3` tiers
(`plug_nb4Cb_mr128` → `plug_nb5Cb_mr128` → `plug_modeVCb_mr128`) over `SfV2AccelPlugExtInv`! -/
theorem lkSfV2AccelCb_mr128_live_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hPlug : SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
      pExec R_env pes mvM shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  apply sfV2AccelCbEnv_has_accel_cb_mr128 ro Ψ Γbase hxb hΨM hCkM hDqM
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hIsSc
    hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
  dsimp only [lkSfV2AccelCbSpec]
  -- Extract fixed `mF0` and `mW0` for clean framing across Tiers 1 -> 2 -> 3!
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hm : (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp (by fperm hmRemW0 : (Eq mEnv ⋆ _) mRemW0)
    subst hEqE0
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0, ← huE0]
        exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW0 hkW (by
          rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0 hkF (by
          rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hMkFr : ∀ (mEnvX : Mem 64),
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      LkExtFramed (allocMapUnion rawBase A)
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnvX ⋆ Eq mF0) := fun mEnvX hDom q c hq mx hmx => by
    have hOld := hFrRest q c hq _ hmOrigWF
    rcases plug_mem_union_iff.mp hOld with hqW | hqEF
    · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ _) mx)
      rw [← huW']
      exact plug_mem_union_iff.mpr (Or.inl ((plug_whnfCtx_sameDom hmW0 hmW' q).mp hqW))
    · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
      · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnvX ⋆ _) mx)
        subst hmE'; rw [← huE']; exact plug_mem_union_iff.mpr (Or.inl (hDom q c hq hqE))
      · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
        subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  have hmF0Lift : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hPlugCells : ∀ {Hx Rx Ax mEx},
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook Hx Rx Ax mEx →
      actx ≠ 0#64 ∧ mctx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
      ∃ R0, (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆ cell64 (mctx + 8#64) hkCfg ⋆
        cell64 (hkCfg + 8#64) ev ⋆ R0) mEx := fun hP => by
    rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hActx, _, hHk, _, hMctx, _, hNb, _, _, _, _, _, _, _, _,
        _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    refine ⟨hActx, hMctx, hHk, hNb, ?_⟩
    unfold lkSfV2AccelCtxMem lkSfModeVCtxMem lkSfHookCfgMem at hmE
    exact ⟨_, by framecalc using hmE⟩
  obtain ⟨hActx0, hMctx0, hHkCfg0, hNbCtx0, Ract0, hmAct0⟩ := hPlugCells hPlug
  rw [ite_eq_right (by
    rintro (h | h | h | h)
    · exact hrt0 h
    · exact hwctx0 h
    · exact hActx0 h
    · exact he0 h)]
  refine ⟨nbCtx, _, by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmAct0) (by fperm hm : (Eq mExt ⋆ _) m)
    fperm h1, ?_⟩
  rw [ite_eq_right hNbCtx0]
  -- Tier 1: `plug_nb4Cb_mr128`
  refine plug_nb4Cb_mr128 api ro Ψ hΓ₀ hΨNb hB hrt0 hwctx0 he0 hmGe hRecAr hPlug hmEnv
    hDisjBE hDisjBA hDisjEA (hMkFr mEnv fun _ _ _ hq => hq) hAlg hMpzR hE hRE hmF0Lift
    fun res4 werr1 H1 R_ext1 A_ext1 mEnv1 mExt1 m1 hle01 hAlg1 hMpz1 hPlug1 hmEnv1 hDom01
      hDBE1 hDEA1 hWerr1 hRes1 hm1 => ?_
  dsimp only
  refine ⟨werr1, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm1; fperm hm1, ?_⟩
  by_cases h1done : res4 ≠ 0#64 ∨ werr1 ≠ 0#32
  · rw [ite_eq_left h1done]
    have hm1F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm1 : (Eq mF0 ⋆ _) m1)
    exact hOut res4 werr1 H1 R_ext1 A_ext1 mEnv1 mExt1 m1 hle01 hAlg1 hMpz1 hPlug1 hmEnv1 hDom01
      hDBE1 hDEA1 hWerr1 hRes1 (by fperm hm1F)
  rw [ite_eq_right h1done]
  have ⟨hr40, hw10⟩ := not_or.mp h1done
  have hr4eq : res4 = 0#64 := Classical.not_not.mp hr40
  have hw1eq : werr1 = 0#32 := Classical.not_not.mp hw10
  subst hr4eq; subst hw1eq; rw [ite_eq_left rfl] at hAlg1 hMpz1
  obtain ⟨_, _, _, _, Ract1, hmAct1⟩ := hPlugCells hPlug1
  have hm1Cells := sep_mono (P := Eq mExt1) (fun _ hx =>
    hx ▸ hmAct1) (by fperm hm1 : (Eq mExt1 ⋆ _) m1)
  refine ⟨mctx, _, by fperm hm1Cells, ?_⟩; rw [ite_eq_right hMctx0]
  refine ⟨hkCfg, _, by fperm hm1Cells, ?_⟩; rw [ite_eq_right hHkCfg0]
  refine ⟨nbCtx, ev, _, by fperm hm1Cells, ?_⟩
  have hE1 := plug_liveExprIn_mono_on_mask hle01 hRE hE
  have hRE1 := heapReach_mask_iff.mp (plug_heapReach_mono_on hle01 (heapReach_mask_iff.mpr hRE))
  -- Tier 2: `plug_nb5Cb_mr128`
  refine plug_nb5Cb_mr128 api ro Ψ hΓ₀ hΨNb hB hrt0 hwctx0 he0 hmGe hRecAr hPlug1 hmEnv1
    hDBE1 hDisjBA hDEA1 (hMkFr mEnv1 hDom01) hAlg1 hMpz1 hE1 hRE1 hm1
    fun res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle12 hAlg2 hMpz2 hPlug2 hmEnv2 hDom12
      hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  have hle02 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) := plug_heapLeOn_trans hle01 hle12
  have hDom02 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv2 :=
    fun q c hq h => hDom12 q c hq (hDom01 q c hq h)
  dsimp only
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases h2done : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2done]
    have hm2F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm2 : (Eq mF0 ⋆ _) m2)
    exact hOut res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hDom02
      hDBE2 hDEA2 hWerr2 hRes2 (by fperm hm2F)
  rw [ite_eq_right h2done]
  have ⟨hr50, hw20⟩ := not_or.mp h2done
  have hr5eq : res5 = 0#64 := Classical.not_not.mp hr50
  have hw2eq : werr2 = 0#32 := Classical.not_not.mp hw20
  subst hr5eq; subst hw2eq; rw [ite_eq_left rfl] at hAlg2 hMpz2
  obtain ⟨_, _, _, _, Ract2, hmAct2⟩ := hPlugCells hPlug2
  have hm2Cells := sep_mono (P := Eq mExt2) (fun _ hx =>
    hx ▸ hmAct2) (by fperm hm2 : (Eq mExt2 ⋆ _) m2)
  refine ⟨mctx, _, by fperm hm2Cells, ?_⟩; rw [ite_eq_right hMctx0]
  have hE2 := plug_liveExprIn_mono_on_mask hle02 hRE hE
  have hRE2 := heapReach_mask_iff.mp (plug_heapReach_mono_on hle02 (heapReach_mask_iff.mpr hRE))
  -- Tier 3: `plug_modeVCb_mr128`
  refine plug_modeVCb_mr128 api ro [bvSolveVerifiedBin] Ψ hΓ₀ hB hrt0 hwctx0 he0 hmGe hRecAr
    hRoGnd hPmGnd hJitExec hPlug2 hmEnv2 hDBE2 hDisjBA hDEA2 (hMkFr mEnv2 hDom02) hAlg2 hMpz2
    hE2 hRE2 hm2 fun res3 werr3 H3 R_ext3 A_ext3 mEnv3 mExt3 m3 hle23 hAlg3 hMpz3 hPlug3 hmEnv3
      hDom23 hDBE3 hDEA3 hWerr3 hRes3 hm3 => ?_
  have hle03 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) := plug_heapLeOn_trans hle02 hle23
  have hDom03 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv3 :=
    fun q c hq h => hDom23 q c hq (hDom02 q c hq h)
  have hm3F := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hm3 : (Eq mF0 ⋆ _) m3)
  exact hOut res3 werr3 H3 R_ext3 A_ext3 mEnv3 mExt3 m3 hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hDom03
    hDBE3 hDEA3 hWerr3 hRes3 (by fperm hm3F)

/-- **MR 128 Live Hit/Miss `SfMemSafeAccelReachExtOk` Discharge
(`sfMemSafeAccelReachExtOk_v2Plug_live`):**
ZERO `hCbMiss` miss-only restriction! Connects REAL compiled `sfV2AccelCbEnv ro Ψ_inner Γbase
"lk_sf_v2_accel_cb"` directly to MR 128's `lkCpp0TryReduceAccelGatedSpec Ψ` over
`SfV2AccelPlugExtInv`! -/
theorem sfMemSafeAccelReachExtOk_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst cfg.M * 129 * stepCost ≤ maxB)
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
        pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
        sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32) := by
  let extInv (inH : BitVec 32) := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool
    cfg.envP cfg.envVer cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
    singH rsl ev roH pm cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter
    F_outer inH
  refine ⟨fun H R_ext A_ext mExt hExt =>
    let ⟨hits, misses, rej, F_ext, hm, hRep⟩ := sfV2AccelPlugExtInv_hooks hExt
    ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, F_ext, hm,
      fun rj' mExt' hm' => hRep 0#32 hits misses rj' mExt' hm'⟩, ?_⟩
  intro H R_loc0 R_ext R A_ext A raw e eE fuel0 mExt mEnv F_rest m Q
  dsimp only
  intro hExt hmEnv hDisjBE hDisjBA hDisjEA hFrNoExt _ hwf hnd hmd hmpz hmpzLe hB0 hcsSz hrc hLive
    he hRe hm hQ
  obtain ⟨hits, misses, rej, F_ext, hmExt, hRepExt⟩ := sfV2AccelPlugExtInv_hooks hExt
  have hmH : (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m := by
    have h0 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExt) (by fperm hm); fperm h0
  have hRet0 : ∀ hi' mi' rj' m',
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m' → Q (0#64, ()) m' :=
    fun hi' mi' rj' m' hm' => by
      obtain ⟨mE', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext) ⋆ _) m')
      refine hQ 0#64 H R_ext A_ext mE' mEnv m' fuel0 0#32 cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
        cfg.envP cfg.envVer 0#32 1#32 1#32 (LkHeapLeOn.refl _ _) (Nat.le_refl _)
        (fun _ => rfl) (hRepExt 0#32 hi' mi' rj' mE' hmE') hmEnv (fun _ _ _ hq =>
          hq) hDisjBE hDisjEA
        hwf hnd hmd hmpz hmpzLe (by simpa using hB0) hcsSz (by simpa using hrc) (by simpa
          using hLive)
        (fun h => absurd rfl h) ?_
      have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', rfl, hmR'⟩; fperm h0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
    ite_eq_right hHk0]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmH, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
  have hExprProps : ∀ {Hx : LkHeapMap} {p : BitVec 64} {ex : LkExpr}, LiveExprIn Hx p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
  have heP := hExprProps he
  rw [ite_eq_right (by rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h)]
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgrE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgrE]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrE]
  have htag5Eq : eHdr.tag = 5#8 := Classical.not_not.mp htag5
  have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
      (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
    have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
      intro t objs sc ht hc
      obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_tag_det (by fperm hmH') (by fperm hmED)
      rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
    cases eE with
    | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | const _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
  obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
  refine ⟨ap, Ra, hmAp, ?_⟩
  have haP := hExprProps ha
  rw [ite_eq_right (by rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h)]
  obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrA]; intro m1 hm1
  -- Flip `inHook : 0#32 -> 1#32` inside `SfV2AccelPlugExtInv` and invoke LIVE `lk_sf_v2_accel_cb`!
  obtain ⟨mExt1, mRest1, hu1, hd1, hmExt1, hmRest1⟩ := sep_iff.mp (by fperm hm1 :
    ((lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ F_ext) ⋆ _) m1)
  have hPlug1 := hRepExt 1#32 hits misses rej mExt1 hmExt1
  have hm1Pack : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ Eq mExt1 ⋆ F_rest) m1 := by
    have h0 := sep_iff.mpr ⟨mExt1, mRest1, hu1, hd1, rfl, hmRest1⟩; fperm h0
  by_cases hraw0 : raw = 0#64
  · -- `raw = 0#64`: `lk_sf_v2_accel_cb` immediately returns `0#64` cleanly!
    apply hCb
    apply sfV2AccelCbEnv_has_accel_cb_mr128 ro Ψ_inner Γbase hxb hΨM hCkM hDqM
      hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hIsSc
      hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
    dsimp only [lkSfV2AccelCbSpec]; rw [ite_eq_left (Or.inr (Or.inl hraw0))]
    refine ⟨pAccelCb, actx, 1#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
    rw [ite_eq_left rfl, ite_eq_left hraw0]
    exact hRet0 hits (misses + 1#64) rej
  have hFrWctx : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest) := fun q c hq mx hmx =>
    hFrNoExt q c hq mx (by
      have h1 := pt_whnfCtx_to_region96 (R := Eq mEnv ⋆ F_rest) (by fperm hmx)
      fperm h1)
  have hAlg0 : LkAlgHeapInvLe cfg.M H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q) :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hRE0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRe
  apply hCb
  refine lkSfV2AccelCb_mr128_live_safe api ro Ψ_inner Γbase hxb hΨM hΓ₀ hΨNb
    hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd hB cfg.rtNe hraw0 heP.1 cfg.mGe
    cfg.recArityLt hRoGnd hPmGnd hJitExec hPlug1 hmEnv.1 hDisjBE hDisjBA hDisjEA hFrWctx hAlg0 hB0
    he hRE0 hm1Pack
    fun rawR werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hDom02
      hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  obtain ⟨hits2, misses2, rej2, F_ext2, hmExt2, hRepExt2⟩ := sfV2AccelPlugExtInv_hooks hPlug2
  have hm2H : (lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits2 misses2 rej2 ⋆
      (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m2 := by
    have h0 := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmExt2) (by fperm hm2); fperm h0
  refine ⟨pAccelCb, actx, 1#32, 1#32, hits2, misses2, rej2, _, hm2H, ?_⟩
  have hFinish : ∀ hi' mi' rj' m3,
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m3 → Q (rawR, ()) m3 :=
    fun hi' mi' rj' m3 hm3 => by
      obtain ⟨mE3, mR3, hu3, hd3, hmE3, hmR3⟩ := sep_iff.mp (by fperm hm3 :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext2) ⋆ _) m3)
      refine hQ rawR H2 R_ext2 A_ext2 mE3 mEnv2 m3 fuel0 werr2 cfg.envP 0#64 0#64 0#64 0#64 0#64
        0#64
        cfg.envP cfg.envVer 0#32 1#32 1#32 hle02 (Nat.le_refl _) hWerr2
        (hRepExt2 0#32 hi' mi' rj' mE3 hmE3) ⟨hmEnv2, hEP mEnv2, hHP H2⟩
        (fun q c hr hq => hDom02 q c (by simp [allocMapUnion, hr]) hq) hDBE2 hDEA2
        hAlg2.1 hAlg2.2.1 hAlg2.2.2.1 hAlg2.2.2.2.1 hAlg2.2.2.2.2.1 hMpz2
        hAlg2.2.2.2.2.2.1 hAlg2.2.2.2.2.2.2.1 hAlg2.2.2.2.2.2.2.2
        (fun h => let ⟨outE, hl, _⟩ := hRes2 h; ⟨outE, hl⟩) ?_
      have h0 := sep_iff.mpr ⟨mE3, mR3, hu3, hd3, rfl, hmR3⟩; fperm h0
  by_cases hr0 : rawR = 0#64
  · rw [ite_eq_left hr0, ite_eq_right hraw0]
    refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2H; fperm hm2H, ?_⟩
    by_cases hw0 : werr2 = 0#32
    · rw [ite_eq_left hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 (misses2 + 1#64) rej2 m3 hm3
    · rw [ite_eq_right hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 misses2 rej2 m3 hm3
  rw [ite_eq_right hr0]
  obtain ⟨outE, houtL, houtG⟩ := hRes2 hr0
  have houtP := hExprProps houtL
  rw [ite_eq_right (by rw [houtP.2]; decide)]
  have hinv2 : LkLiveHeapInv cfg.rt H2 m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hAlg2.2.2.2.2.2.1
  obtain ⟨rHdr, Rr, hmRD⟩ := lkLiveHeapInv_extract_expr_data hinv2 houtL
  refine ⟨rHdr, outE.data, ⟨Rr, hmRD⟩, ?_⟩
  rw [ite_eq_right (by rw [houtG]; decide)]
  exact hFinish (hits2 + 1#64) misses2 rej2

/-- **MR 128 ALL-7 TC Entries Live V2 Accelerator Capstone
(`sfMpzBoundLe_budgetApi_7entries_v2Plug_live`):**
wires LIVE hit/miss `lk_sf_v2_accel_cb` (`hooks ≠ 0#64`, **ZERO `hCbMiss`**!) directly into ALL `7`
MR 128 TC entries via `sfMpzBoundLe_budgetApi_7entries_rawExt`! -/
theorem sfMpzBoundLe_budgetApi_7entries_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe cfg.M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv cfg.rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe cfg.M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (cfg.rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    {fl : Nat}
    (hB128 : minFloor + tcMemSafeDagConst cfg.M * 129 * stepCost ≤ maxB)
    (hB : minFloor + tcMemSafeDagConst cfg.M * (fl + 1) * stepCost ≤ maxB)
    (hEP : ∀ m0, cfg.envMemPin m0 := by intro _; exact trivial)
    (hHP : ∀ H0, cfg.heapEnvPin H0 := by intro _; exact trivial) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer
      cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm
      cw csH sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32
    let invMs := SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv
    (∀ {H R A F d k e lp eE lps m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp cfg.R_env) lp →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] (cfg.tc, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q (fun _ _ _ _ =>
        False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' →
        (res ≠ 2#32 → ∃ k' < k, invMs H' R A F d k' m') → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_prop" [i64, i64] [i32] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k t s tE sE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H t tE → RcReachMs cfg.R_env R H t →
      LiveExprIn H s sE → RcReachMs cfg.R_env R H s →
      (∀ res H' m', MsStep cfg.R_env R H H' → invMs H' R A F d k m' → Q (res, ()) m') →
      semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfg.tc, t, s, ()) m Q (fun _ _ _ _ =>
        False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_whnf" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ k' < k, invMs H' (rcAdd1 R r) A F d k' m' ∧ ∃ rE, LiveExprIn H' r rE) →
        Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_infer" [i64, i64] [i64] (cfg.tc, e, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {H R A F d k e s eE m Q}, k ≤ fl →
      invMs H R A F d k m → LiveExprIn H e eE → RcReachMs cfg.R_env R H e →
      LkLiveObjAtH H s → (s = 0#64 ∨ RcReachMs cfg.R_env R H s) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        invMs H' (if r = 0#64 then R else rcAdd1 R r) A F d k m' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
      semL2 Γ₀ "lk_tc_ensure_sort_core" [i64, i64, i64] [i64] (cfg.tc, e, s, ()) m Q (fun _ _ _ _ =>
        False)) :=
  sfMpzBoundLe_budgetApi_7entries_rawExt api cfg rawBase
    (SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] cfg.rt cfg.pool cfg.envP cfg.envVer cfg.hooks
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH
      sbaH zbaH u64H pExec cfg.R_env pes mvM shWords rest rawOuter F_outer 0#32)
    (fun hle h => sfV2AccelPlugExtInv_mono hle h)
    (fun h => sfV2AccelPlugExtInv_framed h)
    Ψ hΓ₀
    (fun hHk0 => sfMemSafeAccelReachExtOk_v2Plug_live api ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
      hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM hDqM
      hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd cfg rawBase hB128 hHk0 hCb0 hCb
        hRoGnd hPmGnd hJitExec hEP hHP)
    hB

/-- **ALL-4 V2 TC Adapters Live Hit/Miss Capstone (`lkSfV2Ad4_budgetApi_v2Plug_live`):**
wires LIVE hit/miss `lk_sf_v2_accel_cb` (`hooks ≠ 0#64`, **ZERO `hCbMiss`**!) directly into ALL `4`
V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`)! -/
theorem lkSfV2Ad4_budgetApi_v2Plug_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀_in Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec))
    {M : Nat} {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw csH sbaH zbaH u64H pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRoGnd : ∀ e0, mvM.resOkHead = some e0 → lkDataIsGround e0.data = true)
    (hPmGnd : ∀ e0, mvM.prodMkHead = some e0 → lkDataIsGround e0.data = true)
    (hJitExec : ∀ (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap) (F0 : Mem 64 → Prop)
        (pN0 iN0 sL0 : BitVec 64) (nP0 nI0 : Nat) (m1 : Mem 64) (Qj : Post [i32]),
      LkAlgHeapInvLe M H0 R0 → LkHeapMpzBoundWfOnReach H0 (rcSupp R0) →
      LkExtFramed ext0 (cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) →
      LiveNatIn H0 pN0 nP0 → LiveNatIn H0 iN0 nI0 →
      HeapReach H0 (rcSupp R0) pN0 → HeapReach H0 (rcSupp R0) iN0 →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F0) m1 →
      (∀ (ok : BitVec 32) (rcN bufN : BitVec 64) (H1 : LkHeapMap) (ex1 : Bag) (m2 : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
        let R1 := bagAdd ex1 (bagAdd (if rcN = 0#64 then bagEmpty else rcUnit rcN)
                    (bagAdd (if bufN = 0#64 then bagEmpty else rcUnit bufN) R0))
        LkAlgHeapInvLe M H1 R1 → LkHeapMpzBoundWfOnReach H1 (rcSupp R1) →
        (ok ≠ 0#32 → rcN ≠ 0#64 → bufN ≠ 0#64 →
          (∃ nR, LiveNatIn H1 rcN nR) ∧ (∃ nO, LiveNatIn H1 bufN nO)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
          cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F0) m2 →
        Qj (ok, ()) m2) →
      Ψ_inner pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN0, iN0, sL0, mctx + 64#64, mctx + 72#64, ()) m1 Qj (fun _ _ _ _ => False))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
      actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH
      u64H pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv M rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2 Γ₀ "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  let extInv := SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb
    actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
    pExec R_env pes mvM shWords rest rawOuter F_outer 0#32
  have hAcc : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv :=
    fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
      sfMemSafeAccelReachExtOk_v2Plug_live api ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
        hIp hTg hGt hGd hEn hNu hSl hSc hRec hNe hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hCkM
        hDqM hIsSc hInc hDec hNat hNil hApp hMc hMkLit hMkRes hMkProd
        (sfV2AdMkCfg M rt pool envP envVer stRaw tcRaw hooks _ lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        (rawBase.insert tcRaw tcCap) hB hHk0 hCb0 hCb hRoGnd hPmGnd hJitExec
  exact ⟨fun hPre he hRe hlp hRlp hOut =>
      lkSfV2AdCheck_budgetApi_rawExt (extInv := extInv) api ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre he hRe hlp hRlp hOut,
    fun hPre hse hRse hoe hRoe hOut =>
      lkSfV2AdEnsureSort_budgetApi_rawExt (extInv := extInv) api ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hse hRse hoe hRoe hOut,
    fun hPre hty hRty hOut =>
      lkSfV2AdIsProp_budgetApi_rawExt (extInv := extInv) api ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hty hRty hOut,
    fun hPre ht hRt hs hRs hOut =>
      lkSfV2AdIsDefEq_budgetApi_rawExt (extInv := extInv) api ro Ψ hΓ₀
        (fun hle h => sfV2AccelPlugExtInv_mono hle h) (fun h => sfV2AccelPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre ht hRt hs hRs hOut⟩

end -- public section

#assert_std3 lkSfV2AccelCb_mr128_live_safe
#assert_std3 sfMemSafeAccelReachExtOk_v2Plug_live
#assert_std3 sfMpzBoundLe_budgetApi_7entries_v2Plug_live
#assert_std3 lkSfV2Ad4_budgetApi_v2Plug_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
