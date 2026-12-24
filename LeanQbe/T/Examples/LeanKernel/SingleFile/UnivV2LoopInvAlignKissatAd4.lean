/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Gap C Kissat All-4 Mode-V V2 TC Adapters Over `Γ1b`
(`SingleFile/UnivV2LoopInvAlignKissatAd4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Completes **Gap C** end-to-end for ALL `4` V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,
is_prop,is_def_eq}`) on real `mv_kissat` directly over `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b`:
1. `lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live`: wires `sfMemSafeAccelReachExtOk_v2Kissat_live`
   into ALL `4` V2 TC adapters (**ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`, ZERO `hΓ1b`**).
2. `v2AdMvKissatRunMem` & `v2AdMvKissat_cacheWfBridge_holds`: matches `lkSfV2ModeVBlkInv` 1:1
   on real `mv_kissat` (`roH = pm = cw = 0#64`, `shWords = [csH]`, arbitrary `pExec`, existential
   arbitrary `(mvEnv, mvTc.envVer)` including `(0#64, 0#64)`!), constructively bridging BOTH outer
   `td` and embedded Mode-V `mvTc` into/out of `SfV2AdPreInv 0 ... SfV2KissatPlugExtInv`!
3. `v2AdMvKissat_4adapters_Γ1b_uncond`: discharges ALL `4` Mode-V Kissat V2 TC adapters over
   `v2AdMvKissatRunMem` with **ZERO `hΓ1b`, ZERO `hCacheWfBridge`, ZERO `hJitExec`, ZERO `hCbMiss`,
   ZERO `hNb5Safe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatAd4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkCinfoCValFieldSpec)
open Env.AddDeclProofs (lkAddDeclTcOpsMem)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (MsStep RcReachMs SfMemSafeCachesWf)
open UnivTcTotalTermEnv (allocFramedIn_empty)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  rcReachMs_mask_iff heapReach_mask_iff)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec SfV2AdPreInv sfV2AdMkCfg)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_strictSub)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2Layer1bGlueTop
  (lkSfV2AdCheck_budgetApi_Γ1b_rawExt lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt
   lkSfV2AdIsProp_budgetApi_Γ1b_rawExt lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt)
open UnivV2LoopInvAlignState
open UnivV2LoopInvAlignKissatCb
open UnivV2LoopInvAlignKissatNb5
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopInvAlignKissatAd4 leaked arch imports: {arch.toList}"

private theorem ka_msStep_to_mask_heapLeOn {H H' H_sub H_sub' : LkHeapMap}
    {R_tot R_tot' R_env R_ad : BitVec 64 → Nat}
    (hSub : LkHeapStrictSub H_sub H (rcSupp R_tot))
    (hSub' : LkHeapStrictSub H_sub' H' (rcSupp R_tot'))
    (hSubEnv : ∀ q, 0 < R_env q → 0 < R_tot q)
    (hStep : MsStep R_env R_ad (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub')) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') := by
  intro p oM hp hHoM
  have hpR : HeapReach H (rcSupp R_env) p := heapReach_mask_iff.mp hp
  unfold lkHeapMaskTwoZone at hHoM
  cases hHo : H p with
  | none => rw [hHo] at hHoM; cases hHoM
  | some o =>
    rw [hHo] at hHoM; simp only [Option.map_some, Option.some.injEq] at hHoM; subst hHoM
    have hpTot : HeapReach H (rcSupp R_tot) p := heapReach_mono_root hSubEnv p hpR
    have hSubP : H_sub p = some o := hSub.2.2.2 p o hpTot hHo
    have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H_sub := fun q oq hq hHq =>
      ⟨oq, hSub.2.2.2 q oq (heapReach_mono_root hSubEnv q hq) hHq, rfl, rfl, rfl, rfl⟩
    have hpSub0 : HeapReach H_sub (rcSupp R_env) p :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hLePart
        (fun _ hq => TwoZoneReach.root hq) p hpR
    have hpSub : HeapReach H_sub (rcSupp (rcFull R_env R_ad)) p :=
      heapReach_mono_root (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) p hpSub0
    have hpMask : HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp (rcFull R_env R_ad)) p :=
      rcReachMs_mask_iff.mpr hpSub
    have hMaskP : lkHeapMaskTwoZone H_sub p = some (UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o) := by
      unfold lkHeapMaskTwoZone; rw [hSubP]; rfl
    obtain ⟨oM', hMaskP', hpy, htg, hoth, hcs⟩ := hStep p _ hpMask hMaskP
    unfold lkHeapMaskTwoZone at hMaskP'
    cases hS' : H_sub' p with
    | none => rw [hS'] at hMaskP'; cases hMaskP'
    | some o' =>
      rw [hS'] at hMaskP'; simp only [Option.map_some, Option.some.injEq] at hMaskP'
      subst hMaskP'
      exact ⟨UnivMpzBoundLeReach.lkMaskNonTwoZoneObj o',
        by unfold lkHeapMaskTwoZone; rw [hSub'.1 p o' hS']; rfl, hpy, htg, hoth, hcs⟩

public section

/-! ## 1. ALL-4 V2 TC Adapters Directly Over `Γ1b` With Kissat Live Callback (0 `hJitExec`!) -/

/-- **Gap-C ALL-4 V2 TC Adapters Live Kissat Capstone (`lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live`):**
wires `sfMemSafeAccelReachExtOk_v2Kissat_live` directly into ALL `4` V2 TC adapters over
`sfV2AdTcEnv ro Ψ semL2 Γ1b` (**ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`, ZERO `hΓ1b`**!).
-/
theorem lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ Ψ1b : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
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
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt pool envP envVer stRaw ctxRaw hooks mrd fuel
      pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev csH pExec : BitVec 64}
    {le pad : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE) :
    let extInv := SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
    (∀ {safety oldErr : BitVec 32} {e lps outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {eE : LkExpr} {lpV : List LkName} {m : Mem 64}
        {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H e eE → RcReachMs R_env R H e → LiveLpsIn H lps lpV →
      HeapReach H (rcSupp R_env) lps →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ rE : LkExpr, LiveExprIn H' r rE) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, e, lps, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {se oe outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {seE : LkExpr} {m : Mem 64} {Q : Post [i64]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H se seE → RcReachMs R_env R H se →
      LkLiveObjAtH H oe → (oe = 0#64 ∨ RcReachMs R_env R H oe) →
      (∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R H H' → (r ≠ 0#64 → ∃ uE : LkLevel, LiveExprIn H' r (.sort uE)) →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' (if r = 0#64 then R else rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (r, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envP, safety, se, oe, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {ty outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tyE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H ty tyE → RcReachMs R_env R H ty →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envP, safety, ty, outErr, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {safety oldErr : BitVec 32} {t s outErr : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
        {A : AllocMap} {F : Mem 64 → Prop} {tE sE : LkExpr} {m : Mem 64} {Q : Post [i32]},
      (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H R A F ⋆ (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m →
      LiveExprIn H t tE → RcReachMs R_env R H t → LiveExprIn H s sE → RcReachMs R_env R H s →
      (∀ (ret errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        (ret = 0#32 ∨ ret = 1#32) → MsStep R_env R H H' →
        (SfV2AdPreInv 0 rt pool envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m' → Q (ret, ()) m') →
      sfV2AdTcEnv ro Ψ semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envP, safety, t, s, outErr, ()) m Q (fun _ _ _ _ => False)) := by
  let extInv := SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  have hAcc : ∀ {safety : BitVec 32} tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr, hooks ≠ 0#64 →
      UnivMpzBoundLePart3a.SfMemSafeAccelReachExtOk
        (sfV2AdMkCfg 0 rt pool envP envVer stRaw tcRaw hooks safety lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        Ψ (rawBase.insert tcRaw tcCap) extInv :=
    fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
      sfMemSafeAccelReachExtOk_v2Kissat_live api ro Ψ_inner Ψ Γbase hxb hΨM hΓ₀_in hΨNb
        hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
        hInc hDec hNat hNil hApp hMc hMkLit
        (sfV2AdMkCfg 0 rt pool envP envVer stRaw tcRaw hooks _ lkenv R_env
          htc8 hrtNe henvNe hmGe hRecAr)
        (rawBase.insert tcRaw tcCap) rfl hB hHk0 hCb0 hCb
  exact ⟨fun hPre he hRe hlp hRlp hOut =>
      lkSfV2AdCheck_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2KissatPlugExtInv_mono hle h) (fun h => sfV2KissatPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre he hRe hlp hRlp hOut,
    fun hPre hse hRse hoe hRoe hOut =>
      lkSfV2AdEnsureSort_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2KissatPlugExtInv_mono hle h) (fun h => sfV2KissatPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hse hRse hoe hRoe hOut,
    fun hPre hty hRty hOut =>
      lkSfV2AdIsProp_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2KissatPlugExtInv_mono hle h) (fun h => sfV2KissatPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre hty hRty hOut,
    fun hPre ht hRt hs hRs hOut =>
      lkSfV2AdIsDefEq_budgetApi_Γ1b_rawExt (extInv := extInv) api ro Ψ Ψ1b hΨM1 hΨLe
        (fun hle h => sfV2KissatPlugExtInv_mono hle h) (fun h => sfV2KissatPlugExtInv_framed h)
        hB (fun tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0 =>
          hAcc tcRaw tcCap htc8 hrtNe henvNe hmGe hRecAr hHk0)
        hRawOrig hPre ht hRt hs hRs hOut⟩

/-! ## 2. Gap-C Exact 1:1 `v2AdMvKissatRunMem` & Dual-Cache Bridge -/

/-- **Gap-C Exact 1:1 Kissat Mode-V Adapter Run Invariant (`v2AdMvKissatRunMem`):**
matches `lkSfV2ModeVBlkInv` 1:1 on real `mv_kissat` (`roH = pm = cw = 0#64`, `shWords = [csH]`,
arbitrary `pExec`, existential arbitrary `(mvEnv, mvTc.envVer)` including `(0#64, 0#64)`!). -/
@[expose] def v2AdMvKissatRunMem (ro : RoState)
    (rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64)
    (lkenv : LkEnv) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (R_env R_ad rest : Bag) (rawBase rawOuter : AllocMap) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (ext : AllocMap) (ex : Bag) (mvEnv : BitVec 64)
    (td mvTc : LkDecodeTcStateData) (le errSlot : BitVec 32) (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧ nbTbl ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  sfSafeTcInv (H, ext) stRaw envRaw td ∧
  sfSafeTcInv (H, ext) blk mvEnv mvTc ∧
  td.envVer = lkTcEnvVerTag envRaw envVer ∧
  td.ngIdx.toNat ≤ 0xFFFFFFFF ∧ mvTc.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
  v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag) (bagAdd rest (rcFull R_env R_ad)))) ∧
  ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter)
    (v2TcCacheBufs td)) ∧
  (∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none) ∧
  (∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨ v2TcCacheBufs td p = none) ∧
  (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
    lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
  ∃ (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
     mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
     array64 (blk + 624#64) [csH] ⋆
     univPinArrayMem pins pes ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
     F_outer) m

/-- **Constructive Dual-Cache Kissat Mode-V Entry/Exit Bridge
(`v2AdMvKissat_cacheWfBridge_holds`):**
packs ANY `v2AdMvKissatRunMem` state into `SfV2AdPreInv 0 ... SfV2KissatPlugExtInv` and unpacks
ANY post-state back into `v2AdMvKissatRunMem` (**ZERO hypotheses**!). -/
theorem v2AdMvKissat_cacheWfBridge_holds {ro : RoState}
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {F_outer : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    let extInv := SfV2KissatPlugExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
      (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
      (blk + 624#64) rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
    let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
      cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
      cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      cell (t := i32) (opsRaw + 52#64) 0#32
    ∃ H_ad : LkHeapMap,
      (∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) ∧
      (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
        lkenv R_env rawBase extInv H_ad R_ad AllocMap.empty F_ops ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot) m ∧
      (∀ p e, LiveExprIn H p e → HeapReach H (rcSupp (rcFull R_env R_ad)) p →
        LiveExprIn H_ad p e ∧ RcReachMs R_env R_ad H_ad p) ∧
      (∀ p lps, LiveLpsIn H p lps → HeapReach H (rcSupp R_env) p →
        LiveLpsIn H_ad p lps ∧ HeapReach H_ad (rcSupp R_env) p) ∧
      (∀ (rOpt : Option (BitVec 64)) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        MsStep R_env R_ad H_ad H' →
        let R_ad' := match rOpt with
          | none => R_ad | some r => if r = 0#64 then R_ad else rcAdd1 R_ad r
        (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le 0#32
          lkenv R_env rawBase extInv H' R_ad' AllocMap.empty F_ops ⋆
          cell (t := i32) (opsRaw + 48#64) errOut) m' →
        ∃ (H_real' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData),
          LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
            (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_real') ∧
          (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
          v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
            pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad' rest rawBase rawOuter F_outer
            H_real' ext' ex' mvEnv' td' mvTc' le errOut m') := by
  rcases hRun with ⟨hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504,
    h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr, hTc, hMvTc, hTdVer, hTdNg, hMvNg,
    hFrO, hEnvSub, hAllocCl, hDenMv, hCsD, hRoots, hInv, hExtEq, hDisjRE, hDisjRC, hDisjEC,
    hRawOrig, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  let F_ops := cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    cell (t := i32) (opsRaw + 52#64) 0#32
  let MvRest := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mR0)
  obtain ⟨mEnv, mR2, hu2, hd2, hmEnv, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mR1)
  obtain ⟨mMvRest, mR3, hu3, hd3, hmMvRest, hmR3⟩ := sep_iff.mp (by fperm hmR2 : (MvRest ⋆ _) mR2)
  obtain ⟨mOps, mR4, hu4, hd4, hmOps, hmR4⟩ := sep_iff.mp (by
    unfold lkAddDeclTcOpsMem at hmR3; fperm hmR3 : (F_ops ⋆ _) mR3)
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc hmMv
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let R_ext : BitVec 64 → Nat := bagAdd ex
    (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
      rest)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p) + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R_ad p
  have hInvTot : v2HeapInv H R_tot := by
    have h2 := v2HeapInv_add_scalar (s := 1#64)
      (v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))) (Or.inr (by decide))
    refine v2HeapInv_weaken (fun p => ?_) h2
    have h1 := hRcCs p; have h2p := hMvRcCs p
    dsimp only [R_tot, R_loc, R_ext, cs, R_pin, tcCs, R_pinMv, bagAdd, rcAdd1, rcUnit] at h1 h2p ⊢
    by_cases hp1 : p = 1#64
    · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
    · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
  let H_sub := lkHeapReachPart H (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hInvTot
  have hBufTdEq : cs.bufLive = v2TcCacheBufs td := hBufEq
  have hBufMvEq : tcCs.bufLive = v2TcCacheBufs mvTc := hMvBufEq
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hExtEq' : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive))
      AllocMap.empty = ext := by
    funext q; rw [hExtEq]; dsimp only [A_ext]; rw [hBufTdEq, hBufMvEq]
    unfold allocMapUnion AllocMap.empty
    cases rawBase q <;> cases v2TcCacheBufs mvTc q <;> cases rawOuter q <;>
      cases v2TcCacheBufs td q <;> rfl
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.2.2.1
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.2.2.1
  have hdMvRest : mMv.inter mMvRest = ∅ := by
    have hsep := sep_iff.mpr ⟨mMv, mR1, rfl, hd1, rfl,
      sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, rfl⟩⟩⟩
    obtain ⟨mA, mB, _, hdAB, hmA, hmB⟩ := sep_iff.mp
      (by fperm hsep : (Eq mMv ⋆ (Eq mMvRest ⋆ (Eq mEnv ⋆ Eq mR3))) (mMv.union mR1))
    obtain ⟨mC, mD, huCD, _, hmC, _⟩ := sep_iff.mp hmB
    subst hmA; subst hmC
    apply ExtHashMap.ext_getElem?; intro k
    have hk := congrArg (·[k]?) hdAB
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk ⊢
    cases hm1 : mMv[k]? with
    | none => simp
    | some v1 =>
      rw [hm1] at hk
      cases hm2 : mMvRest[k]? with
      | none =>
        have hnm : k ∉ mMvRest := fun h => by
          have := ExtHashMap.mem_iff_isSome_getElem?.mp h; simp [hm2] at this
        simp [hnm]
      | some v2 =>
        have hBmem : k ∈ mB := by
          rw [← huCD, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2]))
        rw [ite_eq_left hBmem] at hk; cases hk
  let mExt := mMv.union mMvRest
  let extInv := SfV2KissatPlugExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
    (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl
    (blk + 624#64) rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  have hPlugExt : extInv H R_ext A_ext mExt := by
    refine ⟨hFrO, hEnvSub, hAllocCl, ex, hits, misses, rej, mvEnv, mvTc.envVer, tcCs, R_pinMv,
      mvTc.ngPfx, mvTc.ngIdx, mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
      h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
      hMvCsWf, hMvPfxDen.2, hMvNg, hDenMv, hCsD, hRoots, ?_⟩
    have hmExtSep := sep_iff.mpr ⟨mMv, mMvRest, rfl, hdMvRest, hmMvCs, hmMvRest⟩
    dsimp only [MvRest] at hmExtSep; fperm hmExtSep
  have hPreM : (SfV2AdPreInv 0 rt 0#64 envRaw envVer stRaw ctxRaw (blk + 400#64) 64#64 128#64 le
      0#32 lkenv R_env rawBase extInv (lkHeapMaskTwoZone H_sub) R_ad AllocMap.empty F_ops ⋆
      cell (t := i32) (opsRaw + 48#64) errSlot) m := by
    have hmRe : ((LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
        sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mOps) ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot) m := by
      rw [hExtEq']
      have h4 := sep_iff.mpr ⟨mOps, mR4, hu4, hd4, rfl, hmR4⟩
      have h3 := sep_iff.mpr ⟨mMvRest, mR3, hu3, hd3, rfl, h4⟩
      have h2 := sep_iff.mpr ⟨mEnv, mR2, hu2, hd2, rfl, h3⟩
      have h1 := sep_iff.mpr ⟨mMv, mR1, hu1, hd1, rfl, h2⟩
      have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs, h1⟩
      have hExtEqM : (Eq mMv ⋆ Eq mMvRest) = Eq mExt := by
        funext mx; apply propext; constructor
        · intro hx; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp hx; rw [← ha, ← hb] at hu; exact hu
        · intro hx; exact sep_iff.mpr ⟨mMv, mMvRest, hx, hdMvRest, rfl, rfl⟩
      have h0' : ((Eq mMv ⋆ Eq mMvRest) ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
          lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
          cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆ Eq mEnv ⋆ Eq mOps ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot)) m := by
        unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
      rw [hExtEqM] at h0'; fperm h0'
    refine sep_mono (P := LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
      sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mOps) (fun _ hmx => ?_) hmRe
    exact ⟨hCtxNe, hStNe, hrtNe, henvNe, Or.inl rfl, hRecAr,
      mOps, mExt, mEnv, H_sub, H, cs, R_pin, R_ext, A_ext, td.ngPfx, td.ngIdx, pfxNm,
      rfl, hmOps, allocFramedIn_empty _, lkExtFramed_empty _, hPlugExt, hmEnv,
      (fun q c hq => (hRawOrig q c hq).imp id fun hE => hE H mEnv hmEnv),
      hSub, (by rw [← hBufMvEq] at hDisjRE; exact hDisjRE),
      (by rw [← hBufTdEq] at hDisjRC; exact hDisjRC),
      (by rw [← hBufMvEq, ← hBufTdEq] at hDisjEC; exact hDisjEC),
      (fun _ => Or.inr rfl),
      hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
      hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2,
      hCsWf, hPfxDen.2, hTdNg, hmx⟩
  have hLePart : LkHeapLeOn (HeapReach H (rcSupp R_tot)) H H_sub := fun p o hp hH =>
    ⟨o, (by unfold H_sub lkHeapReachPart; rw [ite_eq_left hp]; exact hH), rfl, rfl, rfl, rfl⟩
  refine ⟨lkHeapMaskTwoZone H_sub, hRawOrig, hPreM, ?_, ?_, ?_⟩
  · intro p e he hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) hRp
    refine ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLePart (heapClosed_reach _ _) hRpTot he),
      rcReachMs_mask_iff.mpr ?_⟩
    exact UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
      (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, R_tot] at hq ⊢; omega)
      (fun _ hq => TwoZoneReach.root hq) p hRp
  · intro p lps hlp hRp
    have hRpTot : HeapReach H (rcSupp R_tot) p :=
      heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hRp
    refine ⟨liveLpsIn_mask_iff.mpr
      (liveLpsIn_mono_on hLePart (heapClosed_reach _ _) hRpTot hlp), ?_⟩
    have h1 : HeapReach H_sub (rcSupp R_env) p :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (hLePart.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_tot, rcFull] at hq ⊢; omega)
        (fun _ hq => TwoZoneReach.root hq) p hRp
    have h2 := (rcReachMs_mask_iff (R_env := R_env) (R := fun _ => 0) (H := H_sub)).mpr
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h1)
    exact heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) h2
  · intro rOpt errOut H' m' hStep R_ad' hm'
    obtain ⟨mPre', mErr', huE', hdE', hPre', hmErr'⟩ := sep_iff.mp hm'
    rcases hPre' with ⟨_, _, _, _, _, _, mF', mExt', mEnv', H_sub', H_real', cs', R_pin', R_ext',
      A_ext', ngPfx', ngIdx', pfxNm', hH'Eq, hmF', _, _, hPlug', hmEnv', _, hSub', hdisjRE',
      hdisjRC', hdisjEC', _, hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf',
      hng', hngIdx', hm0'⟩
    rcases hPlug' with ⟨_, _, hAllocCl', exBag', hits', misses', rej', mvEnv', mvVer', tcCs',
      R_pinMv', ngPfxMv', ngIdxMv', pfxNmMv', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10',
      u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv',
      hRext'Eq, hAext'Eq, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hMvCsWf', hMvNg', hMvNgIdx', hDenMv', hCsD', _, hmExt'⟩
    let ext' := allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)
    have hExt'Eq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive))
        AllocMap.empty = ext' := by
      funext q; dsimp only [ext']; unfold allocMapUnion AllocMap.empty
      cases rawBase q <;> cases A_ext' q <;> cases cs'.bufLive q <;> rfl
    rw [hExt'Eq] at hm0'
    have hBufSub' : ∀ q c, cs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have h1 : rawBase q = none := (hdisjRC' q).resolve_right (by rw [hq]; simp)
      have h2 : A_ext' q = none := (hdisjEC' q).resolve_right (by rw [hq]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, h2, hq]
    have hMvBufSub' : ∀ q c, tcCs'.bufLive q = some c → ext' q = some c := fun q c hq => by
      have hae : A_ext' q = some c := by rw [hAext'Eq]; unfold allocMapUnion; rw [hq]
      have h1 : rawBase q = none := (hdisjRE' q).resolve_right (by rw [hae]; simp)
      dsimp only [ext']; unfold allocMapUnion; rw [h1, hae]
    obtain ⟨mZ', mR0', huZ', hdZ', hmZ', hmR0'⟩ := sep_iff.mp (by fperm hm0' :
      (LkTwoZoneExtInv rt H_real' LkPersistMap.empty ext' ⋆ _) mPre')
    obtain ⟨mTd', mR1', huT', hdT', hmTd', hmR1'⟩ := sep_iff.mp (by fperm hmR0' :
      ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw envVer)) ⋆ _) mR0')
    obtain ⟨hTc', hBufEq', hBagLe', hmTdDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hStNe hng' hcsWf' hBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmTd'
    obtain ⟨mMv', mExtRest', huM', hdM', hmMv', hmExtRest'⟩ := sep_iff.mp (by fperm hmExt' :
      ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv' ⋆
        lkNameGenMem (blk + 24#64) ngPfxMv' ngIdxMv' ⋆ tcCs'.mem blk ⋆
        cell64 (blk + 208#64) mvVer') ⋆ _) mExt')
    obtain ⟨hMvTc', hMvBufEq', hMvBagLe', hmMvDec'⟩ :=
      sfMemSafeCachesWf_to_lkDecodeTc hBlkNe hMvNg' hMvCsWf' hMvBufSub'
        (fun _ _ h => ce_ext_some_bounds hmZ' h) hmMv'
    let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw envVer)
    let mvTc' := sfCachesToLkDecodeTc tcCs' ngPfxMv' ngIdxMv' mvVer'
    have hV2Tot' : v2HeapInv H_real'
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) +
          R_ext' p) + rcFull R_env R_ad' p) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    have hInv' : v2HeapInv H_real'
        (bagAdd exBag' (bagAdd (bagAdd td'.bag mvTc'.bag) (bagAdd rest (rcFull R_env R_ad')))) :=
      v2HeapInv_weaken (fun p => by
        have h1 := hBagLe' p; have h2 := hMvBagLe' p
        dsimp only [bagAdd, td', mvTc'] at h1 h2 ⊢; rw [hRext'Eq]
        dsimp only [bagAdd]; omega) hV2Tot'
    have hLeMask := ka_msStep_to_mask_heapLeOn hSub hSub'
      (fun q hq => by dsimp only [R_tot, rcFull]; omega) (hH'Eq ▸ hStep)
    refine ⟨H_real', ext', exBag', mvEnv', td', mvTc', hLeMask,
      (fun p e he => liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub')
        (liveExprIn_mask_iff.mp (hH'Eq ▸ he))),
      hCtxNe, hStNe, hrtNe, henvNe, hOps48, hBlkNe, h216, h248, h296, h448, h504, h608, h624,
      hPinsNe, hNp1, hNpLe, hPesL, hTblNe, hRecAr,
      hTc', hMvTc', rfl, hngIdx', hMvNgIdx', hFrO, hEnvSub, hAllocCl', hDenMv', hCsD', hRoots,
      hInv',
      (by dsimp only [ext', td', mvTc']; rw [hAext'Eq, hBufEq', hMvBufEq']),
      (by dsimp only [mvTc']; rw [hMvBufEq', ← hAext'Eq]; exact hdisjRE'),
      (by dsimp only [td']; rw [hBufEq']; exact hdisjRC'),
      (by dsimp only [td', mvTc']; rw [hBufEq', hMvBufEq', ← hAext'Eq]; exact hdisjEC'),
      hRawOrig, hits', misses', rej', t0', t1', t2', t3', t4', t5', t6', u8', u9', u10', u11',
      u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl', nbRsv', ?_⟩
    have hmExtRe : (mvTc'.mem (H_real', ext') blk rt 0#64 mvEnv' ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer) mExt' := by
      have h0 := sep_iff.mpr ⟨mMv', mExtRest', huM', hdM', hmMvDec', hmExtRest'⟩; fperm h0
    have hPre1 := sep_iff.mpr ⟨mZ', mR0', huZ', hdZ', hmZ',
      sep_iff.mpr ⟨mTd', mR1', huT', hdT', hmTdDec', hmR1'⟩⟩
    have hAll := sep_iff.mpr ⟨mPre', mErr', huE', hdE', hPre1, hmErr'⟩
    have h1 := sep_mono (P := Eq mEnv') (fun _ h => h ▸ hmEnv') (by fperm hAll)
    have h2 := sep_mono (P := Eq mExt') (fun _ h => h ▸ hmExtRe) (by fperm h1)
    have h3 := sep_mono (P := Eq mF') (fun _ h => h ▸ hmF') (by fperm h2)
    unfold sfCtxMem at h3; unfold lkSfCtxMem lkAddDeclTcOpsMem; fperm h3

/-- **Gap-C Unconditional `0`-`hΓ1b`, `0`-`hCacheWfBridge`, `0`-`hJitExec` Mode-V Kissat
ALL-4 V2 TC Adapters (`v2AdMvKissat_4adapters_Γ1b_uncond`):**
discharges ALL `4` real compiled V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,
is_def_eq}`) directly over `v2AdMvKissatRunMem` (**ZERO `hΓ1b`, ZERO `hCacheWfBridge`,
ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`**!). -/
theorem v2AdMvKissat_4adapters_Γ1b_uncond
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀_in : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, Env.QuotProofs.SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΓ₀_in : Env.le (sfMpzBoundLeCompiledEnv Ψ_inner) Γ₀_in)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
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
    (hCkM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_check" [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ =>
        False)))
    (hDqM : Env.QuotProofs.SpecMono
      (fun xs m Q _ => semL2 Γ₀_in "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ =>
        False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_inner Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X) :
    let run := v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
        {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lpsV → HeapReach H (rcSupp R_env) lp →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        run (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' → Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {R_ad : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sV → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      run R_ad rest rawBase rawOuter F_outer H ext ex mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        run R_ad rest rawBase rawOuter F_outer H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  let hPlugOf := fun (le : BitVec 32)
      (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
        lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE) =>
    lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live (rt := rt) (pool := 0#64) (envP := envRaw)
      (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (hooks := blk + 400#64) (mrd := 64#64)
      (fuel := 128#64) (pAccelCb := pCb) (actx := blk + 608#64) (tcSt := blk)
      (hkCfg := blk + 216#64) (mvTrig := blk + 248#64) (mctx := blk + 296#64)
      (nbTrig := blk + 448#64) (nbCtx := blk + 504#64) (pins := pins) (np := np) (tbl := nbTbl)
      (singH := blk + 624#64) (rsl := rsl) (ev := ev) (csH := csH) (pExec := pExec) (le := le)
      (pad := 0#32) (lkenv := lkenv) (R_env := R_env) (pes := pes) (mvM := mvM)
      (rest := rest) (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
      api ro Ψ_inner Ψ_tc Ψ1b Γbase hxb hΨM hΨM1 hΨLe hΓ₀_in hΨNb hIp hTg hGt hGd hNu hSl hSc
      hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
      hMkLit hB hCb0 hCb hRawOrig
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R_ad e lp eV lpsV safety le errSlot H ext ex mvEnv td mvTc m Q he hRe hlp hRlp hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, hLpL, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
    obtain ⟨he', hRe'⟩ := hExL e eV he hRe
    obtain ⟨hlp', hRlp'⟩ := hLpL lp lpsV hlp hRlp
    refine hΨAd (Or.inl ⟨rfl, rfl⟩) ?_
    exact (hPlugOf le hRawOrig).1 (by rwa [ite_eq_right hOps48]) he' hRe' hlp' hRlp'
      fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' hLe
          (fun hr => let ⟨rE, hrE⟩ := hRes hr; ⟨rE, hExOut r rE hrE⟩) hRun'
  · intro R_ad se oe seV safety le errSlot H ext ex mvEnv td mvTc m Q hse hRse hoe hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
    obtain ⟨hse', hRse'⟩ := hExL se seV hse hRse
    have ⟨hoeL', hoeR'⟩ : LkLiveObjAtH H_ad oe ∧ (oe = 0#64 ∨ RcReachMs R_env R_ad H_ad oe) := by
      rcases hoe with rfl | ⟨⟨oeV, hoeV⟩, hRoe⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · obtain ⟨hoe', hRoe'⟩ := hExL oe oeV hoeV hRoe
        exact ⟨UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hoe', Or.inr hRoe'⟩
    refine hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_
    exact (hPlugOf le hRawOrig).2.1 (by rwa [ite_eq_right hOps48]) hse' hRse' hoeL' hoeR'
      fun r errOut H' m' hStep hRes hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, hExOut, hRun'⟩ :=
          hExit (some r) errOut H' m' hStep hm'
        exact hCont r H_real' ext' ex' mvEnv' td' mvTc' errOut m' hLe
          (fun hr => let ⟨uE, huE⟩ := hRes hr; ⟨uE, hExOut r (.sort uE) huE⟩) hRun'
  · intro R_ad ty tyV safety le errSlot H ext ex mvEnv td mvTc m Q hty hRty hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
    obtain ⟨hty', hRty'⟩ := hExL ty tyV hty hRty
    refine hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    exact (hPlugOf le hRawOrig).2.2.1 (by rwa [ite_eq_right hOps48]) hty' hRty'
      fun res errOut H' m' hRes hStep hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, _, hRun'⟩ :=
          hExit none errOut H' m' hStep hm'
        exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe hRun'
  · intro R_ad t s tV sV safety le errSlot H ext ex mvEnv td mvTc m Q ht hRt hs hRs hRun hCont
    have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun.2.2.2.2.1
    obtain ⟨H_ad, hRawOrig, hPre, hExL, _, hExit⟩ := v2AdMvKissat_cacheWfBridge_holds hRun
    obtain ⟨ht', hRt'⟩ := hExL t tV ht hRt
    obtain ⟨hs', hRs'⟩ := hExL s sV hs hRs
    refine hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    exact (hPlugOf le hRawOrig).2.2.2 (by rwa [ite_eq_right hOps48]) ht' hRt' hs' hRs'
      fun res errOut H' m' hRes hStep hm' => by
        rw [ite_eq_right hOps48] at hm'
        obtain ⟨H_real', ext', ex', mvEnv', td', mvTc', hLe, _, hRun'⟩ :=
          hExit none errOut H' m' hStep hm'
        exact hCont res H_real' ext' ex' mvEnv' td' mvTc' errOut m' hRes hLe hRun'

end

#assert_std3 lkSfV2Ad4_budgetApi_Γ1b_v2Kissat_live
#assert_std3 v2AdMvKissatRunMem
#assert_std3 v2AdMvKissat_cacheWfBridge_holds
#assert_std3 v2AdMvKissat_4adapters_Γ1b_uncond

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatAd4