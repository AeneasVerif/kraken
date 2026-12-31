/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWitEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatPosWitTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeMeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`hToCic` Live Kissat HIT Compiled `lk_tc_is_def_eq`, `lk_sf_v2_ad_is_def_eq`, & 0-Hyp Witness
(`SingleFile/UnivV2LiveKissatToCicDefEq`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges the remaining `hToCic` / `hHitToDyn` hypothesis on MR 215's real compiled
`lk_tc_is_def_eq` (`leanTcDefEqCoreAfterBool` → `lk_tc_unfold_definition` → `lk_tc_accel_dispatch`
→ `lk_sf_v2_accel_cb` → `lk_sf_v2_native_bin5_cb` → 12-pin `lk_sf_verify_env_pinned` + native
`bv_solve_bytes_buf` → `.lit (.natVal 20)` → `lk_lit_eq` → **`1#32` (`LK_TC_TRUE`)**) and
`lk_sf_v2_ad_is_def_eq`, plus a compile-time `MetaM`-verified `0`-hyp constructive arch-free
master witness inhabiting `v2KissatToCic_of_trEnvCastB_pins_ctorProof` on concrete 12-pin
`(envKissatStrLit, lkenvKissatStrLit)` + `eUnsat` + `eXor` + SAT negative control + obstruction!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicDefEq

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
  Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.DefEq TypeChecker.Whnf
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpCore
  (lkTcIsDefEqSpec leanTcIsDefEqSpec cWrapExpB cCall cCall1 mTcFailOom
   mAdoptTcRes mAdoptTcOptRes mTcStPool mRd32)
open TypeChecker.EngineWpCore2
  (lkTcCoreRecFns leanTcQuickIsDefEqSpec leanTcQuickAfterEqv)
open TypeChecker.EngineWpDefEq (cDec1N mTcUnfoldWhnfCore)
open TypeChecker.EngineWpWhnf (lkTcWhnfRemFns)
open TypeChecker.EngineWpDefEq2
  (leanTcDeltaStepQuick leanTcLazyDeltaReductionStepSpec leanTcLazyDeltaLoop
   leanTcLazyDeltaReductionSpec)
open TypeChecker.EngineWpDefEq3
  (lkTcDefEqExtFns leanTcIsDefEqCoreSpec leanTcDefEqCoreAfterBool leanTcDefEqCoreAfterDelta
   leanTcDefEqCoreFallbacks leanTcDefEqCoreClean)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_defEqExt_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_whnfRem lkTcFullRecMod_mem_defEqExt)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpState (SpecMono)
open Accel.Qbe3WpKernelSound
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore NativeBinWp
  NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivNativeBinSlabIndepBitblast (bvSolve_universal_alignedSlabIndep)
open UnivKissat10ModeVStepsAccel (kissatUnsatBA kissatFuelBA kissatFuelBA_size
  bvSolve_kissatUnsat_8K_qbe3WpSingleton bvSolve_kissatUnsat_evalNativeBinRc_20
  bvSolve_kissatUnsat_alignedSlabIndep_20)
open UnivModeVRootedCbSafeKissat (bvSolve_universal_qbe3WpSingleton)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data LkExprEmptyMData)
open UnivTcCicEnvWpBase (trExprS_of_eqv)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm sfGetMap)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase
  (LkHeapNoDanglingH LkLiveObjAtH liveExprIn_lkObjTagSpec liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1
   RcReachMs lkExprGetAppFn liveExprIn_msStep SfMemSafeCachesWf
   LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivTcFullAssemblyWpBase
  (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_extraCompiledSpecs)
open UnivTcFullCicBase (WFStd3CastB denVOfHC TcCastMeta TrExprCohSub)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivMpzBoundLeBase
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (msReach_psetInsert_spec)
open UnivMpzBoundLePart3b (msReach_isDelta_spec)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcBudgetStepSoundBase (lkTcFullRecEnv_self_le_semL2 lkTcFullRecMod_fns_sub_l2)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivKissatGEnvEnv (vNameEvalNativeBinRc vNameNativeBinWpCtor vBAExpr ocKissat10)
open UnivV2AccelSoundBase (lkV2BaMkApp lkV2Nb5TriggerExpr)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynKissat UnivV2PinFullLink
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatPosWitTop (v2_accel_hits_1_wp_witness)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2LiveKissatHitWhnf (v2KissatMsInvCs v2KissatMsInvCs_to_inv)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatHitDefEqInfer
open UnivV2LiveKissatHitDefEqSteps
open UnivV2LiveKissatToCicBase
open UnivV2LiveKissatToCicWitEnv
open UnivV2LiveKissatToCicWhnf
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatToCicDefEq leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_tcd" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers: `cDec1N`, `mAdoptTcRes`, `quick_is_def_eq`, Fixed-`eE` `lazy_delta` -/

private theorem ktcd_msStep_mask_trans_add2 {cfg rawBase extInv H0 H1 H2 R x y A F d k m0}
    (hI : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 (rcAdd1 (rcAdd1 R y) x) A F d k m0)
    (h1 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h2 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := khd_msReach_live_mask hI
  UnivTcTotalTermBase.msStep_trans hnd
    (fun p hp => hL p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; split <;> split <;> omega))
    h1 h2

private theorem ktcd_dec1N_ok {Γext Ψ} {cfgMs : SfTcMemSafeCfg} {m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False)) :
    ∀ n : Nat, Q0 m0 → cDec1N Γext cfgMs.rt n Q0 m0
  | 0, hK => hK
  | n + 1, hK => khds_dec1_inv hLiftExt (ktcd_dec1N_ok hLiftExt n hK)

private theorem ktcd_clean_ok {Γext Ψ cfgMs rawBase extInv H0 R A F d kf tN sN m0 res}
    {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 (rcAdd1 (rcAdd1 R sN) tN)
      A F d kf m0)
    (hK : ∀ H2 m2, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R A F d kf m2 → Q res m2) :
    leanTcDefEqCoreClean Γext cfgMs.rt cfgMs.tc tN sN Q res m0 := by
  dsimp only [leanTcDefEqCoreClean]
  refine ktcd_dec1N_ok hLiftExt 2 ?_
  refine khds_decObj_inv (extInv := extInv) extMono extFramed hLiftExt hI0 fun H1 m1 hMs1 hI1 => ?_
  refine khds_decObj_inv (extInv := extInv) extMono extFramed hLiftExt hI1 fun H2 m2 hMs2 hI2 => ?_
  refine ktcd_dec1N_ok hLiftExt 2 ?_
  exact khds_recExit_inv hI2 fun m3 hI3 =>
    hK H2 m3 (ktcd_msStep_mask_trans_add2 hI0 (msStep_weaken_add1 hMs1) hMs2) hI3

private theorem ktcd_adoptErrNe0_zero {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf m0 onErr onOk}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hErr : ∀ ec H1 m1, ec ≠ 0#32 →
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → onErr ec m1) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc 0#64 onErr onOk m0 := by
  dsimp only [mAdoptTcRes]
  refine khd_rdErr hI0 fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0, ite_eq_right (by decide)]
    exact hErr err0 H0 m0 he0 (msStep_refl _ _ _) hI0
  · rw [ite_eq_right he0, ite_eq_left rfl]
    refine ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
        (msReach_setErr_spec (extInv := extInv) hI0 (fun hle h => extMono hle h) (by decide)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hext hI1 =>
            khd_rdErr hI1 fun err1 =>
              hErr (if err1 ≠ 0#32 then err1 else 15#32) H1 m1
                (by split <;> first | assumption | decide)
                (msStep_mask (msStep_of_heapExt hext)) hI1)),
      fun _ _ hp => hp⟩

private theorem ktcd_adoptErrNe0_nz {Γext Ψ cfgMs rawBase extInv P_inf H0 R0 A F d kf raw m0
    onErr onOk}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hraw : raw ≠ 0#64)
    (hI0 : khdInvInf cfgMs rawBase extInv P_inf H0 (rcAdd1 R0 raw) A F d kf m0)
    (hErr : ∀ ec H1 m1, ec ≠ 0#32 →
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → onErr ec m1)
    (hOk : onOk raw m0) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc raw onErr onOk m0 := by
  dsimp only [mAdoptTcRes]
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
    hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem; fperm hmem,
    ?_⟩
  dsimp only
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr, ite_eq_left hraw]
    let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
    let R_tot0 := fun q => R_loc q + rcFull cfgMs.R_env (rcAdd1 R0 raw) q
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hRc0 : LkAlgHeapInvLe cfgMs.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hFrRest : LkExtFramed (allocMapUnion A_base A)
        (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
      msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
    have hEq := khd_rcAdd1_eq R_loc cfgMs.R_env R0 raw
    have hpayWf0 := khd_twoZoneExt_payWf hmem
    have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
      lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hRc0' : LkAlgHeapInvLe cfgMs.M H_real
        (rcAdd1 (fun q => R_loc q + rcFull cfgMs.R_env R0 q) raw) := by
      rw [hEq]; exact hRc0
    have hDec : sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfgMs.rt, raw, ()) m0
        (fun _ m1 => mRd32 (cfgMs.tc + 72#64) onErr m1) (fun _ _ _ _ => False) := by
      apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
      refine lkAlgLe_dec hFrRest hRc0' hmem fun _ H_real' m' hle hsub hRc' hm' => ?_
      have hB' : LkHeapMpzBoundWfOnReach H_real'
          (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q)) :=
        lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf0 hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
          dsimp only [rcSupp, R_tot0, R_loc, rcFull, rcAdd1] at hq ⊢; split <;> omega
      let H_sub' := lkHeapReachPart H_real' (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q))
      have hSub' := lkHeapReachPart_strictSub hB'
      have hst' : MsStep cfgMs.R_env R0 H0 H_sub' := by
        intro p o hp hHo
        have hpR : HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q)) p :=
          heapReach_mono_root (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) p
            (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hp)
        obtain ⟨o', ho', h1, h2, h3, h4⟩ := hle p o hpR (hSub.1 p o hHo)
        exact ⟨o', by unfold H_sub' lkHeapReachPart; rw [ite_eq_left (heapReach_mono_leOn_sub
          (heapClosed_reach H_real _) hle (fun _ h => TwoZoneReach.root h) p hpR)]; exact ho',
          h1, h2, h3, h4⟩
      have hLiveR : ∀ p, rcSupp (fun q => R_loc q + rcFull cfgMs.R_env R0 q) p →
          LkLiveObjAtH H_real p := fun p hp =>
        hLive p (by dsimp only [rcSupp, R_loc, rcFull, rcAdd1] at hp ⊢; split <;> omega)
      have hI1 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H_sub' R0 A F d kf m' :=
        khdInvInf_to_inv (khd_repack_sameCs_direct (extInv := extInv) (P_inf := fun _ _ => True)
          (R := R0) (R' := R0) extMono hC trivial hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC
          hdisjEC hdisjBA hnd hLiveR hcsWf hfl herr0 hlen hch hlp hng hngIdx hle hRc' hSub' hm')
      refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm'; fperm hm',
        hErr dyn.err H_sub' m' herr (msStep_mask hst') hI1⟩
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
      hDec, fun _ _ hp => hp⟩
  · rw [ite_eq_right herr, ite_eq_right hraw]; exact hOk

private theorem ktcd_quickDefEq_ok {Γext Ψ bud env oc lkenv lps v Δ cfgMs rawBase extInv P_inf
    H R A F d kf t s tE0 sE0 t' s' Aty m}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (ht0 : LiveExprIn H t tE0) (hs0 : LiveExprIn H s sE0)
    (hcohT : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ tE0)
    (htrT : TrExprS env lkenv lps Δ tE0 t') (htrS : TrExprS env lkenv lps Δ sE0 s')
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' Aty)
    (hTagRel : lkExprTag tE0 ≠ lkExprTag sE0 ∨ lkExprTag tE0 = 9) :
    lkTcFullRecEnv Γext 1 "lean__tc_quick_is_def_eq" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m
      (fun (ok, r, err, ()) m' =>
        ∃ H', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m' ∧
          (ok = false → err ≠ 0#32) ∧
          (ok = true → H' = H ∧ khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m') ∧
          (ok = true → r = 0#32 ∨ r = 1#32 ∨ (r = 2#32 ∧ lkExprTag tE0 ≠ lkExprTag sE0)) ∧
          (ok = true → r = 1#32 →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty))
      (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnQuick : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnQuick ?_
  change leanTcQuickIsDefEqSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, t, s, ()) m _
    (fun _ _ _ _ => False)
  dsimp only [leanTcQuickIsDefEqSpec]
  have hInv0 := khdInvInf_to_inv hm
  by_cases hts : t = s
  · rw [ite_eq_left hts]
    subst hts
    have hEqE : tE0 = sE0 :=
      lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) ht0 hs0
    subst hEqE
    exact ⟨H, msStep_refl _ _ _, hInv0, (fun h => by cases h), (fun _ => ⟨rfl, hm⟩),
      (fun _ => Or.inr (Or.inl rfl)), fun _ _ =>
        hmE.metaCast.tr_defeq (p := t) trivial (VLCtxDefEqCastB.refl Δ) htrT htrS
          (hcohT.top _ _ htrT htrS) htT⟩
  · rw [ite_eq_right hts]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool hInv0
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    have hEqv := hLiftExt (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32])
      (by mext) (by decide) (by decide)
      (khd_exprEqv_ok hm ht0 hs0
        (Q := fun (eqv, ()) m2 => (eqv ≠ 0#32 → eqv ≠ 2#32 → tE0.eqv sE0 = true) ∧
          khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m2)
        fun _ _ hSem hI2 => ⟨hSem, hI2⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_eqv" [i64, i64, i64, i64] [i32]) (by mext) hEqv, ?_⟩
    rintro ⟨eqv, ⟨⟩⟩ m2 ⟨hEqvSem, hEmp2⟩
    have hInv2 := khdInvInf_to_inv hEmp2
    by_cases heqv2 : eqv = 2#32
    · rw [ite_eq_left heqv2]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
            (msReach_setErr_spec (extInv := extInv) hInv2 (fun hle h => extMono hle h) (by decide)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 hext hI3 =>
                khd_rdErr hI3 fun e3 =>
                  ⟨H3, msStep_mask (msStep_of_heapExt hext), hI3,
                    (fun _ => by split <;> first | assumption | decide),
                    (fun h => by cases h), (fun h => by cases h), fun h => by cases h⟩))),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right heqv2]
      by_cases heqv0 : eqv ≠ 0#32
      · rw [ite_eq_left heqv0]
        have htrS' : TrExprS env lkenv lps Δ tE0 s' :=
          trExprS_of_eqv (lkExpr_eqv_symm _ _ (hEqvSem heqv0 heqv2)) htrS
        exact ⟨H, msStep_refl _ _ _, hInv2, (fun h => by cases h), (fun _ => ⟨rfl, hEmp2⟩),
          (fun _ => Or.inr (Or.inl rfl)), fun _ _ =>
          hmE.metaCast.tr_defeq (p := t) trivial (VLCtxDefEqCastB.refl Δ) htrT htrS'
            (hcohT.top _ _ htrT htrS') htT⟩
      · rw [ite_eq_right heqv0]; dsimp only [leanTcQuickAfterEqv]
        obtain ⟨Rp1', Rp2', hmp1', hmp2'⟩ := khds_tcStPool hInv2
        refine ⟨cfgMs.st, Rp1', hmp1', cfgMs.pool, Rp2', hmp2', ?_⟩
        have hPs := hLiftExt (ex := Extern.mk "lk_expr_pset_contains"
            [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_extra (by mem_extra_idx_tcd 35) _ _ _ _
            (khd_emptyPsetContains_spec
              (Q := fun x m' => (x.1 = 0#32 ∨ x.1 = 2#32) ∧
                khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m')
              ht0 hs0 hEmp2 fun _ _ h02 hEmp3 => ⟨h02, hEmp3⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_contains"
          [i64, i64, i64, i64, i64] [i32]) (by mext) hPs, ?_⟩
        rintro ⟨sc, ⟨⟩⟩ m3 ⟨hSc02, hEmp3⟩
        have hInv3 := khdInvInf_to_inv hEmp3
        by_cases hsc2 : sc = 2#32
        · rw [ite_eq_left hsc2]
          refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
                (msReach_setErr_spec (extInv := extInv) hInv3 (fun hle h => extMono hle h)
                  (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H4 m4 hext hI4 =>
                    khd_rdErr hI4 fun e4 =>
                      ⟨H4, msStep_mask (msStep_of_heapExt hext), hI4,
                        (fun _ => by split <;> first | assumption | decide),
                        (fun h => by cases h), (fun h => by cases h), fun h => by cases h⟩))),
            fun _ _ hp => hp⟩
        · have hSc0 : sc = 0#32 := hSc02.resolve_right hsc2; subst hSc0
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          have hTagT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec
                (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag tE0) ∧ m' = m3)
                (msReach_to_liveHeapInv hInv3) ht0 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
          rintro ⟨tk, ⟨⟩⟩ m3a ⟨rfl, hm3a⟩; subst m3a
          have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec
                (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag sE0) ∧ m' = m3)
                (msReach_to_liveHeapInv hInv3) hs0 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagS, ?_⟩
          rintro ⟨sk, ⟨⟩⟩ m3b ⟨rfl, hm3b⟩; subst m3b
          by_cases htsTag : BitVec.ofNat 32 (lkExprTag tE0) = BitVec.ofNat 32 (lkExprTag sE0)
          · rw [ite_eq_left htsTag]
            have hTagNatEq : lkExprTag tE0 = lkExprTag sE0 := by
              have h1 := congrArg BitVec.toNat htsTag
              have hltT : lkExprTag tE0 < 2 ^ 32 := by cases tE0 <;> simp [lkExprTag]
              have hltS : lkExprTag sE0 < 2 ^ 32 := by cases sE0 <;> simp [lkExprTag]
              simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltT, Nat.mod_eq_of_lt hltS] using h1
            have hTag9 : lkExprTag tE0 = 9 := hTagRel.resolve_left (fun h => h hTagNatEq)
            have hTag9Bv : BitVec.ofNat 32 (lkExprTag tE0) = 9#32 := by rw [hTag9]
            rw [hTag9Bv, ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide), ite_eq_left rfl]
            obtain ⟨Rp1'', Rp2'', hmp1'', hmp2''⟩ := khds_tcStPool hInv3
            refine ⟨cfgMs.st, Rp1'', hmp1'', cfgMs.pool, Rp2'', hmp2'', ?_⟩
            cases tE0 with
            | lit lA =>
              cases sE0 with
              | lit lB =>
                rcases ht0 with ⟨lpA, hcA, hlA⟩
                rcases hs0 with ⟨lpB, hcB, hlB⟩
                have hGetA := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) (by decide) (by decide)
                  (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                    (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = lpA ∧ m' = m3)
                      (msReach_to_liveHeapInv hInv3) hcA (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) hGetA, ?_⟩
                rintro ⟨l1, ⟨⟩⟩ m3c ⟨rfl, hm3c⟩; subst m3c
                have hGetB := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) (by decide) (by decide)
                  (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                    (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = lpB ∧ m' = m3)
                      (msReach_to_liveHeapInv hInv3) hcB (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) hGetB, ?_⟩
                rintro ⟨l2, ⟨⟩⟩ m3d ⟨rfl, hm3d⟩; subst m3d
                have hLeq := hLiftExt (ex := Extern.mk "lk_lit_eq" [i64, i64, i64] [i32])
                  (by mext) (by decide) (by decide)
                  (khd_litEq_sem_ok (Q := fun x m' => (x.1 ≠ 0#32 → lA = lB) ∧ m' = m3)
                    hInv3 hlA hlB fun _ hr => ⟨hr, rfl⟩)
                refine ⟨_, hLiftP (ex := Extern.mk "lk_lit_eq" [i64, i64, i64] [i32])
                  (by mext) hLeq, ?_⟩
                rintro ⟨leq, ⟨⟩⟩ m3e ⟨hLeqSem, hm3e⟩; subst m3e
                by_cases hleq0 : leq ≠ 0#32
                · rw [ite_eq_left hleq0]
                  have hlEq : lA = lB := hLeqSem hleq0; subst hlEq
                  exact ⟨H, msStep_refl _ _ _, hInv3, (fun h => by cases h),
                    (fun _ => ⟨rfl, hEmp3⟩), (fun _ => Or.inr (Or.inl rfl)), fun _ _ =>
                    hmE.metaCast.tr_defeq (p := t) trivial (VLCtxDefEqCastB.refl Δ) htrT htrS
                      (hcohT.top _ _ htrT htrS) htT⟩
                · rw [ite_eq_right hleq0]
                  exact ⟨H, msStep_refl _ _ _, hInv3, (fun h => by cases h),
                    (fun _ => ⟨rfl, hEmp3⟩), (fun _ => Or.inl rfl),
                    fun _ h => absurd h (by decide)⟩
              | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
              | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
                simp [lkExprTag] at hTagNatEq hTag9
            | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
            | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
              simp [lkExprTag] at hTag9
          · rw [ite_eq_right htsTag]
            exact ⟨H, msStep_refl _ _ _, hInv3, (fun h => by cases h), (fun _ => ⟨rfl, hEmp3⟩),
              (fun _ => Or.inr (Or.inr ⟨rfl, fun h => htsTag (by rw [h])⟩)),
              fun _ h => absurd h (by decide)⟩

private theorem ktcd_lazyDeltaStepHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat}
    {tE : LkExpr} {lS : LkLiteral} {fnNm : LkName}
    {t' s' Aty : VExpr} {lps : List LkName} {Δ : VLCtx} {m : Mem 64}
    {Q : Post [i64, i64, i32, i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' tE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' tE res)
    (hkf1 : kf ≤ 1)
    (hm : khdInvInf cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32)
      (fun _ _ => True) H (rcAdd1 (rcAdd1 R s) t) A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s (.lit lS))
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ t t')
    (htrS : TrExprS env lkenv lps Δ (.lit lS) s')
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' Aty)
    (hn3 : 3 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm [])
    (hQ : ∀ a' b' st err H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32)
        H' (rcAdd1 (rcAdd1 R b') a') A F d kf m' →
      (err ≠ 0#32 ∨ st = 1#32 ∨ st = 2#32 ∨ st = 3#32) →
      (err = 0#32 → st = 1#32 →
        a' = t ∧ b' = s ∧ LiveExprIn H' t tE ∧ LiveExprIn H' s (.lit lS) ∧
        khdInvInf cfgMs rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32)
          (fun _ _ => True) H' (rcAdd1 (rcAdd1 R s) t) A F d kf m') →
      (err = 0#32 → st = 2#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty) →
      Q (a', b', st, err, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 5 * stepCost)) 7 "lean__tc_lazy_delta_reduction_step"
      [i64, i64, i64, i64] [i64, i64, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 5 * stepCost
  let Γext := semAt Γ1b B_ext
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hBextMax : B_ext ≤ maxB := by dsimp only [B_ext]; omega
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnStep : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnProj : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWhnf : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnQuick : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hInv0 := khdInvInf_to_inv hm
  have hRT0 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) H t :=
    TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
  have hRS0 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) H s :=
    TwoZoneReach.root (by
      dsimp only [rcSupp, rcFull, rcAdd1]; by_cases hst : s = t <;> simp [hst] <;> omega)
  have hRetErr : ∀ {H' m' ec},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' (rcAdd1 (rcAdd1 R s) t) A F d kf m' →
      ec ≠ 0#32 →
      cDec1N (lkTcFullStepPrev Γext 6) cfgMs.rt 4 (fun m'' => Q (t, s, 4#32, ec, ()) m'') m' :=
    fun {H' m' ec} hMs' hI' hec =>
      ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        (hQ t s 4#32 ec H' m' hMs' hI' (Or.inl hec)
          (fun h => absurd h hec) (fun h => absurd h hec))
  refine lkTcFullRecEnv_defEqExt_intro hFnStep ?_
  change leanTcLazyDeltaReductionStepSpec (lkTcFullStepPrev Γext 6)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcLazyDeltaReductionStepSpec]
  obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool hInv0
  refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
  have hDt := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _
      (msReach_isDelta_spec (Q := fun _ m' => m' = m) hInv0 ht fun _ _ => rfl))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) hDt, ?_⟩
  rintro ⟨dt, ⟨⟩⟩ m0 hm0; subst m0
  have hDs := hLiftExt (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _
      (msReach_isDelta_spec (Q := fun (ds, ()) m' => ds = 0#64 ∧ m' = m) hInv0 hs fun ds hds =>
        ⟨(Classical.byContradiction fun hne => let ⟨_, _, _, _, _, heq⟩ := hds hne; nomatch heq),
          rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_delta" [i64, i64] [i64]) (by mext) hDs, ?_⟩
  rintro ⟨ds, ⟨⟩⟩ m0b ⟨rfl, hm0b⟩; subst m0b
  by_cases hdt0 : dt = 0#64
  · rw [ite_eq_left ⟨hdt0, rfl⟩]
    exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
      (hQ t s 1#32 0#32 H m (msStep_refl _ _ _) hInv0 (Or.inr (Or.inl rfl))
        (fun _ _ => ⟨rfl, rfl, ht, hs, hm⟩) fun _ h => absurd h (by decide))
  · rw [ite_eq_right (fun h => hdt0 h.1), ite_eq_left ⟨hdt0, rfl⟩]
    refine ⟨fun x m' => x = (true, false, 0#64, 0#32, ()) ∧ m' = m,
      Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnProj),
        (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          khd_tryUnfoldProjNone_ok hLiftExt hInv0 hs hRS0 ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro ⟨okP, hvP, snP, errP, ⟨⟩⟩ m1 ⟨hEqP, hm1⟩; subst m1
    injection hEqP with h1 h2; injection h2 with h2 h3; subst h1; subst h2
    dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [mTcUnfoldWhnfCore]
    let Qunf : Post [i64] := fun (rawU, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) ∧
      (rawU = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2
        (rcAdd1 (rcAdd1 R s) t) A F d kf m2) ∧
      (rawU ≠ 0#64 →
        khdInvInf cfgMs rawBase extInv (fun _ _ => True) H2
          (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) A F d kf m2 ∧
        ((∃ fE aE, LiveExprIn H2 rawU (.app fE aE)) ∨
         ((∃ rc : Nat, LiveExprIn H2 rawU (.lit (.natVal rc))) ∧
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H2 Δ rawU r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' r' Aty)))
    have hUnf : Γext "lk_tc_unfold_definition" [i64, i64] [i64] (cfgMs.tc, t, ()) m Qunf
        (fun _ _ _ _ => False) := by
      refine v2KissatToCic_unfoldDef_hit_semAt_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb
        hCkM hDqM (k := B_ext) (by dsimp only [B_ext]; omega) hBextMax cfg cfgMs hCfgEq hmE hBP
        hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
        (fun eE H' res hE hLH => by
          have hEq : eE = tE :=
            lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) hE ht
          subst hEq; exact hHitToDyn H' res hLH)
        (P_cs := khdCsEmptyWhnfDefEq) (khdInvInf_to_cs hm) hdt hRT0 htT
        (fun H1 m1 hMs1 hCs1 => ?_) fun ar H2 m2 hMs2 hCs2 hHit => ?_
      · have hI1 := khdInvInf_of_cs hCs1
        have ht1 : LiveExprIn H1 t tE :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRT0)
            (liveExprIn_mask_iff.mpr ht))
        have hRt1 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) H1 t :=
          TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
        have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by
          cases tE with | app _ _ => rfl | _ => simp [lkExprAppNumArgs] at hn3
        have hLiftM : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
            ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
            ∀ {xs m0 Q0},
              sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
              semAt Γ1b (B_ext - stepCost) ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
          fun {ex} hex h1 h2 {xs m0 Q0} h =>
            sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext - stepCost)
              (by dsimp only [B_ext]; omega) (by omega) ex hex h1 h2 xs m0 Q0 _ _ h
        have hTag := hLiftM (ex := Extern.mk "lk_obj_tag" [i64] [i32])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
              (msReach_to_liveHeapInv (khdInvInf_to_inv hI1)) ht1 ⟨hTag5, rfl⟩))
        refine ⟨_, hTag, ?_⟩
        rintro ⟨tg, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
        dsimp only; rw [ite_eq_left rfl]
        refine ⟨_, khd_unfoldAppSpine_isApp_ok (extInv := extInv) api ro hΨM hΨLe
          (kB := B_ext - stepCost) (by dsimp only [B_ext]; omega) (by omega)
          (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h) khdPinfMono_true
          hI1 ht1 hRt1 (by omega) hfn (Q := Qunf) fun out H2 m2 hMs2 hF2 hT2 =>
            ⟨H2, khd_msStep_mask_trans hInv0 hMs1 hMs2, hF2,
              fun ho0 => let ⟨hI2, fE, aE, hApp2⟩ := hT2 ho0; ⟨hI2, Or.inl ⟨fE, aE, hApp2⟩⟩⟩,
          fun _ _ hp => hp⟩
      · refine ⟨H2, hMs2, fun har0 => by
            subst har0; rw [ite_eq_left rfl] at hCs2; exact v2KissatMsInvCs_to_inv hCs2,
          fun har0 => ?_⟩
        rw [ite_eq_right har0] at hCs2
        have hCs2' : v2KissatMsInvCs cfgMs rawBase extInv khdCsEmptyWhnfDefEq H2
            (rcAdd1 (rcAdd1 (rcAdd1 R s) t) ar) A F d kf m2 := by
          rcases hCs2 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
            pfxNm, nodes, hPcs, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, h1, h2, h3, h4, h5, h6,
            h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hmem⟩
          exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
            hPcs har0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, h1, h2, h3, h4, h5, h6, h7, h8,
            h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hmem⟩
        obtain ⟨_, hRc, hDef⟩ := hHit har0
        exact ⟨khdInvInf_of_cs hCs2', Or.inr ⟨hRc, hDef⟩⟩
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_unfold_definition" [i64, i64] [i64])
      (by mext) hUnf, ?_⟩
    rintro ⟨rawU, ⟨⟩⟩ m2 ⟨H2, hMs2, hFU, hTU⟩
    by_cases hu0 : rawU = 0#64
    · subst hu0
      exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hFU rfl)
        fun ec H3 m3 hec hMs3 hI3 =>
          hRetErr (msStep_weaken_add1 (msStep_weaken_add1 (khd_msStep_mask_trans hInv0 hMs2 hMs3)))
            hI3 hec
    · obtain ⟨hI2, hCase⟩ := hTU hu0
      refine ktcd_adoptErrNe0_nz (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
        (fun h => khd_extInv_framed h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hu0 hI2
        (fun ec H3 m3 hec hMs3 hI3 =>
          hRetErr (msStep_weaken_add1 (msStep_weaken_add1 (khd_msStep_mask_trans hInv0 hMs2 hMs3)))
            hI3 hec) ?_
      rcases hCase with ⟨fE, aE, hApp2⟩ | ⟨⟨rc, hLit2⟩, r', hrDen2, hDefTR⟩
      · have hRu2 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) H2 rawU :=
          TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
        refine ⟨fun (rawW, ()) m3 => rawW = 0#64 ∧
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2
              (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) A F d kf m3,
          Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhnf),
            (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
              khd_whnfCoreAppFail1_ok (extInv := extInv) (fun h => khd_extInv_framed h) hLiftExt
                hkf1 hI2 hApp2 hRu2 fun m3 hI3 => ⟨rfl, hI3⟩⟩⟩, ?_⟩
        rintro ⟨rawW, ⟨⟩⟩ m3 ⟨rfl, hI3⟩
        exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
          fun ec H4 m4 hec hMs4 hI4 =>
            khds_decObj_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              (fun h => khd_extInv_framed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 =>
                hRetErr (msStep_weaken_add1 (msStep_weaken_add1
                  (khd_msStep_mask_trans hInv0 hMs2
                    (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                      (msStep_weaken_add1 hMs4) hMs5)))) hI5 hec
      · let Qw : Post [i64] := fun (rawW, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU)
            (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
          (rawW = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3
            (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) A F d kf m3) ∧
          (rawW ≠ 0#64 → rawW = rawU ∧ ∃ kf', kf' + 1 ≤ kf ∧
            khdInvInf cfgMs rawBase extInv (fun _ _ => True) H3
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) rawU) A F d kf' m3)
        refine ⟨Qw, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhnf),
          (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨3, by omega,
            khd_whnfCoreEasy_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              khdPinfMono_true hLiftExt hI2 hLit2 (Or.inr rfl)
              fun _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
        rintro ⟨rawW, ⟨⟩⟩ m3 ⟨H3, hMs3, hFW, hTW⟩
        by_cases hw0 : rawW = 0#64
        · subst hw0
          exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hFW rfl)
            fun ec H4 m4 hec hMs4 hI4 =>
              khds_decObj_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                (fun h => khd_extInv_framed h)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                fun H5 m5 hMs5 hI5 =>
                  hRetErr (msStep_weaken_add1 (msStep_weaken_add1
                    (khd_msStep_mask_trans hInv0 hMs2
                      (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                        (msStep_weaken_add1
                          (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs4))
                        hMs5)))) hI5 hec
        · obtain ⟨hwEq, kf', hkf', hI3⟩ := hTW hw0; subst rawW
          refine ktcd_adoptErrNe0_nz (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
            (fun h => khd_extInv_framed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hw0 hI3
            (fun ec H4 m4 hec hMs4 hI4 =>
              khds_decObj_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                (fun h => khd_extInv_framed h)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
                fun H5 m5 hMs5 hI5 =>
                  hRetErr (msStep_weaken_add1 (msStep_weaken_add1
                    (khd_msStep_mask_trans hInv0 hMs2
                      (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                        (msStep_weaken_add1
                          (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs4))
                        hMs5)))) (msReach_fuel_le (by omega) hI5) hec) ?_
          refine ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
            (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
              (khd_dec_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                (fun h => khd_extInv_framed h) khdPinfMono_true hI3
                (Q := fun _ m4 => ∃ H4,
                  MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU)
                    (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
                  khdInvInf cfgMs rawBase extInv (fun _ _ => True) H4
                    (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU) A F d kf' m4)
                fun _ H4 m4 hMs4 hI4 => ⟨H4, hMs4, hI4⟩)), ?_⟩
          rintro _ m4 ⟨H4, hMs4, hI4⟩
          have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU =
              rcAdd1 (rcAdd1 (rcAdd1 R s) rawU) t := by
            funext q; unfold rcAdd1; split <;> split <;> omega
          rw [hSwap] at hI4
          refine ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
            (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
              (khd_dec_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                (fun h => khd_extInv_framed h) khdPinfMono_true hI4
                (Q := fun _ m5 => ∃ H5,
                  MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R s) rawU)
                    (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) ∧
                  khdInvInf cfgMs rawBase extInv (fun _ _ => True) H5
                    (rcAdd1 (rcAdd1 R s) rawU) A F d kf' m5)
                fun _ H5 m5 hMs5 hI5 => ⟨H5, hMs5, hI5⟩)), ?_⟩
          rintro _ m5 ⟨H5, hMs5, hI5⟩
          refine khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
          dsimp only [leanTcDeltaStepQuick]
          have hMs24 : MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R s) t) rawU)
              (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H4) :=
            khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs4
          have hMs25_ru : MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R s) rawU)
              (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H5) :=
            khd_msStep_mask_trans_add1 (hSwap ▸ khdInvInf_to_inv hI2)
              (msStep_weaken_add1 (hSwap ▸ hMs24)) hMs5
          have hMs05_s : MsStep cfgMs.R_env (rcAdd1 R s)
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
            khd_msStep_mask_trans_add1 hInv0 (msStep_weaken_add1 hMs2) (msStep_weaken_add1 hMs25_ru)
          have hLit5 : LiveExprIn H5 rawU (.lit (.natVal rc)) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs25_ru
              (TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega))
              (liveExprIn_mask_iff.mpr hLit2))
          have hs5 : LiveExprIn H5 s (.lit lS) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs05_s
              (TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega))
              (liveExprIn_mask_iff.mpr hs))
          obtain ⟨rE2, hrL2, _, hcohR, htrR⟩ := hrDen2
          have hEqR : rE2 = .lit (.natVal rc) :=
            lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf (khdInvInf_to_inv hI2)))
              hrL2 hLit2
          subst hEqR
          have hrT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx r' Aty :=
            .trans (.symm hDefTR) hDefTR
          refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQuick),
            (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨1, by omega,
              ktcd_quickDefEq_ok (extInv := extInv) hmE (fun hle h => khd_extInv_mono hle h)
                hLiftExt hI5 hLit5 hs5 hcohR htrR htrS hrT (Or.inr rfl)⟩⟩, ?_⟩
          rintro ⟨okQ, q, errQ, ⟨⟩⟩ m6 ⟨H6, hMs6, hInv6, hErrQ, _, hQ012, hDefRS⟩
          have hMs06 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H6) :=
            ktcd_msStep_mask_trans_add2 hInv0 (msStep_weaken_add1 hMs05_s)
              (msStep_weaken_add1 (msStep_weaken_add1 hMs6))
          cases okQ
          · simp only [↓reduceIte]
            exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
              (hQ rawU s 4#32 errQ H6 m6 hMs06 (msReach_fuel_le (by omega) hInv6)
                (Or.inl (hErrQ rfl)) (fun h => absurd h (hErrQ rfl))
                (fun h => absurd h (hErrQ rfl)))
          · simp only [Bool.true_eq_false, ↓reduceIte]
            by_cases hq1 : q = 1#32
            · rw [ite_eq_left hq1]
              exact ktcd_dec1N_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
                (hQ rawU s 2#32 0#32 H6 m6 hMs06 (msReach_fuel_le (by omega) hInv6)
                  (Or.inr (Or.inr (Or.inl rfl))) (fun _ h => absurd h (by decide))
                  fun _ _ => .trans hDefTR (hDefRS rfl hq1))
            · rw [ite_eq_right hq1]
              by_cases hq0 : q = 0#32
              · rw [ite_eq_left hq0]
                exact ktcd_dec1N_ok
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
                  (hQ rawU s 3#32 0#32 H6 m6 hMs06 (msReach_fuel_le (by omega) hInv6)
                    (Or.inr (Or.inr (Or.inr rfl))) (fun _ h => absurd h (by decide))
                    fun _ h => absurd h (by decide))
              · rcases hQ012 rfl with h0 | h1 | ⟨_, hne⟩
                · exact absurd h0 hq0
                · exact absurd h1 hq1
                · exact absurd rfl hne

private theorem ktcd_lazyDeltaHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d kf : Nat}
    {tE : LkExpr} {lS : LkLiteral} {fnNm : LkName}
    {t' s' Aty : VExpr} {lps : List LkName} {Δ : VLCtx} {m : Mem 64}
    {Q : Post [i64, i64, i32, i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' tE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' tE res)
    (hkf2 : kf ≤ 2)
    (hm : khdInvInf cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32)
      (fun _ _ => True) H (rcAdd1 (rcAdd1 R s) t) A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s (.lit lS))
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ t t')
    (htrS : TrExprS env lkenv lps Δ (.lit lS) s')
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' Aty)
    (hn3 : 3 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm [])
    (hQ : ∀ tN sN dSt dErr H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32)
        H' (rcAdd1 (rcAdd1 R sN) tN) A F d kf m' →
      (dErr = 0#32 → dSt = 2#32 →
        tN = t ∧ sN = s ∧ LiveExprIn H' t tE ∧ LiveExprIn H' s (.lit lS) ∧
        ∃ kf', kf' ≤ 1 ∧ khdInvInf cfgMs rawBase
          (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
            hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM
            rest rawOuter F_outer 0#32)
          (fun _ _ => True) H' (rcAdd1 (rcAdd1 R s) t) A F d kf' m') →
      (dErr = 0#32 → dSt = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty) →
      Q (tN, sN, dSt, dErr, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b (minFloor + 5 * stepCost)) 8 "lean__tc_lazy_delta_reduction"
      [i64, i64, i64, i64] [i64, i64, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 5 * stepCost
  let Γext := semAt Γ1b B_ext
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hBextMax : B_ext ≤ maxB := by dsimp only [B_ext]; omega
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnRed : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnStep : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnOff : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnNat : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hInv0 := khdInvInf_to_inv hm
  refine lkTcFullRecEnv_defEqExt_intro hFnRed ?_
  change leanTcLazyDeltaReductionSpec (lkTcFullStepPrev Γext 7)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  refine ⟨1, ?_⟩
  dsimp only [leanTcLazyDeltaLoop]
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC0, hP0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, h1, h2, h3, h4, hwf, hnd, hmd, hmpz,
    hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.fl, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases hfl0 : dyn.fl = 0#64
  · rw [ite_eq_left hfl0]
    exact khds_setErr_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hInv0 (by decide)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H1 m1 hMs1 hI1 =>
        ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
          (hQ t s 3#32 ec H1 m1 (msStep_weaken_add1 (msStep_weaken_add1 hMs1)) hI1
            (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)))
  · rw [ite_eq_right hfl0]; intro m1 hm1
    have hflPos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hfl0 (BitVec.eq_of_toNat_eq h)
    have hflSub : (dyn.fl - 1#64).toNat ≤ kf - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ dyn.fl.toNat; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    let kf1 := kf - 1
    have hkf1Le : kf1 ≤ 1 := by omega
    have hI1 : khdInvInf cfgMs rawBase extInv (fun _ _ => True) H (rcAdd1 (rcAdd1 R s) t)
        A F d kf1 m1 :=
      ⟨mF, mExt, mEnv, H_real, { dyn with fl := dyn.fl - 1#64 }, cs, R_pin, R_ext, A_ext, ngPfx,
       ngIdx, pfxNm, nodes, hC0, hP0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, h1, h2, h3, h4,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hflSub, herr0, hd1, hd2, hd3, hlen,
       hch, hlp, hng, hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩
    let Qoff : Post [.bool, i32, i32] := fun (ok, rOff, _, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2
        (rcAdd1 (rcAdd1 R s) t) A F d kf1 m2) ∧
      (ok = true → rOff = 2#32 ∧ khdInvInf cfgMs rawBase extInv (fun _ _ => True) H2
        (rcAdd1 (rcAdd1 R s) t) A F d kf1 m2)
    refine ⟨Qoff, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnOff),
      (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        khd_offsetUndef_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
          (fun h => khd_extInv_framed h) khdPinfMono_true hLiftExt hI1 ht hs hn3
          fun _ _ _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
    rintro ⟨okO, rOff, errO, ⟨⟩⟩ m2 ⟨H2, hMs2, hFO, hTO⟩
    cases okO
    · simp only [↓reduceIte]
      exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
        (hQ t s 3#32 errO H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hMs2))
          (msReach_fuel_le (by omega) (hFO rfl)) (fun _ h => absurd h (by decide))
          (fun _ h => absurd h (by decide)))
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, hI2⟩ := hTO rfl
      rw [ite_eq_right (by decide)]
      have ht2 : LiveExprIn H2 t tE :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
          (TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega))
          (liveExprIn_mask_iff.mpr ht))
      have hs2 : LiveExprIn H2 s (.lit lS) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
          (TwoZoneReach.root (by
            dsimp only [rcSupp, rcFull, rcAdd1]; by_cases hst : s = t <;> simp [hst] <;> omega))
          (liveExprIn_mask_iff.mpr hs))
      have hdt2 : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H2 Δ t t' := by
        obtain ⟨eD, heD, hlc, hcoh, htr⟩ := hdt
        have hEqD : eD = tE :=
          lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) heD ht
        subst hEqD; exact ⟨eD, ht2, hlc, hcoh, htr⟩
      have hDoStep : cCall (lkTcFullStepPrev Γext 7) "lean__tc_lazy_delta_reduction_step"
          [i64, i64, i64, i64] [i64, i64, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
          (fun (a', b', st, err, ()) m3 =>
            cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4 (fun m4 =>
              if err ≠ 0#32 then
                cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                  (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                    (fun m' => Q (a', b', 3#32, err, ()) m')) m4
              else if st = 1#32 then
                cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                  (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                    (fun m' => Q (a', b', 2#32, 0#32, ()) m')) m4
              else if st = 2#32 then
                cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                  (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                    (fun m' => Q (a', b', 1#32, 0#32, ()) m')) m4
              else if st = 3#32 then
                cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                  (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                    (fun m' => Q (a', b', 0#32, 0#32, ()) m')) m4
              else cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                (leanTcLazyDeltaLoop (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc Q 0 a' b') m4) m3)
          m2 := by
        let Qst : Post [i64, i64, i32, i32] := fun (a', b', st, err, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 (rcAdd1 (rcAdd1 R b') a')
            A F d kf1 m3 ∧
          (err ≠ 0#32 ∨ st = 1#32 ∨ st = 2#32 ∨ st = 3#32) ∧
          (err = 0#32 → st = 1#32 → a' = t ∧ b' = s ∧ LiveExprIn H3 t tE ∧
            LiveExprIn H3 s (.lit lS) ∧
            khdInvInf cfgMs rawBase extInv (fun _ _ => True) H3
              (rcAdd1 (rcAdd1 R s) t) A F d kf1 m3) ∧
          (err = 0#32 → st = 2#32 →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty)
        refine ⟨Qst, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnStep),
          (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨7, by omega,
            ktcd_lazyDeltaStepHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hBud16
              cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
              hHitToDyn hkf1Le hI2 ht2 hs2 hdt2 htrS htT hn3 hfn
              fun _ _ _ _ H3 m3 hMs3 hI3 hDisj hSt1 hSt2 => ⟨H3, hMs3, hI3, hDisj, hSt1, hSt2⟩⟩⟩,
          ?_⟩
        rintro ⟨a', b', st, err, ⟨⟩⟩ m3 ⟨H3, hMs3, hI3, hDisj, hSt1, hSt2⟩
        have hMs03 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) :=
          ktcd_msStep_mask_trans_add2 hInv0 (msStep_weaken_add1 (msStep_weaken_add1 hMs2)) hMs3
        refine ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4 ?_
        by_cases herr0 : err ≠ 0#32
        · rw [ite_eq_left herr0]
          exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
            (ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
              (hQ a' b' 3#32 err H3 m3 hMs03 (msReach_fuel_le (by omega) hI3)
                (fun h => absurd h herr0) (fun h => absurd h herr0)))
        · rw [ite_eq_right herr0]
          have herrEq : err = 0#32 := Decidable.of_not_not herr0; subst herrEq
          by_cases hs1 : st = 1#32
          · rw [ite_eq_left hs1]
            obtain ⟨haEq, hbEq, ht3, hs3, hI3k⟩ := hSt1 rfl hs1; subst a'; subst b'
            exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
              (ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 2
                (hQ t s 2#32 0#32 H3 m3 hMs03 (msReach_fuel_le (by omega) hI3)
                  (fun _ _ => ⟨rfl, rfl, ht3, hs3, kf1, hkf1Le, hI3k⟩)
                  (fun _ h => absurd h (by decide))))
          · rw [ite_eq_right hs1]
            by_cases hs2 : st = 2#32
            · rw [ite_eq_left hs2]
              exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                4 (ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  2 (hQ a' b' 1#32 0#32 H3 m3 hMs03 (msReach_fuel_le (by omega) hI3)
                    (fun _ h => absurd h (by decide)) fun _ _ => hSt2 rfl hs2))
            · rw [ite_eq_right hs2]
              have hs3 : st = 3#32 := by
                rcases hDisj with h | h | h | h
                · exact absurd rfl h
                · exact absurd h hs1
                · exact absurd h hs2
                · exact h
              rw [ite_eq_left hs3]
              exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                4 (ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  2 (hQ a' b' 0#32 0#32 H3 m3 hMs03 (msReach_fuel_le (by omega) hI3)
                    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))))
      have hTryNat : cCall1 (lkTcFullStepPrev Γext 7) "lk_tc_reduce_nat" [i64, i64] i64
          (cfgMs.tc, t, ()) (fun tvRaw =>
            mAdoptTcOptRes (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc tvRaw
              (fun ec => cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                (fun m' => Q (t, s, 3#32, ec, ()) m'))
              (cCall1 (lkTcFullStepPrev Γext 7) "lk_tc_reduce_nat" [i64, i64] i64
                (cfgMs.tc, s, ()) (fun svRaw =>
                  mAdoptTcOptRes (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc svRaw
                    (fun ec => cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                      (fun m' => Q (t, s, 3#32, ec, ()) m'))
                    (cCall (lkTcFullStepPrev Γext 7) "lean__tc_lazy_delta_reduction_step"
                      [i64, i64, i64, i64] [i64, i64, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ())
                      (fun (a', b', st, err, ()) m3 =>
                        cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4 (fun m4 =>
                          if err ≠ 0#32 then
                            cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                              (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                                (fun m' => Q (a', b', 3#32, err, ()) m')) m4
                          else if st = 1#32 then
                            cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                              (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                                (fun m' => Q (a', b', 2#32, 0#32, ()) m')) m4
                          else if st = 2#32 then
                            cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                              (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                                (fun m' => Q (a', b', 1#32, 0#32, ()) m')) m4
                          else if st = 3#32 then
                            cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                              (cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                                (fun m' => Q (a', b', 0#32, 0#32, ()) m')) m4
                          else cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 2
                            (leanTcLazyDeltaLoop (lkTcFullStepPrev Γext 7) cfgMs.rt cfgMs.tc Q 0
                              a' b') m4) m3))
                    (fun sv => cCall (lkTcFullStepPrev Γext 7) "lean__tc_is_def_eq_core"
                      [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, sv, ())
                      (fun (ok, eq, err, ()) m3 =>
                        if ok = false then
                          cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                            (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 7) cfgMs.rt sv
                              (fun m' => Q (t, s, 3#32, err, ()) m')) m3
                        else cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                          (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 7) cfgMs.rt sv
                            (fun m' => Q (t, s, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))))
              (fun tv => cCall (lkTcFullStepPrev Γext 7) "lean__tc_is_def_eq_core"
                [i64, i64, i64, i64] [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, tv, s, ())
                (fun (ok, eq, err, ()) m3 =>
                  if ok = false then
                    cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                      (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 7) cfgMs.rt tv
                        (fun m' => Q (t, s, 3#32, err, ()) m')) m3
                  else cDec1N (lkTcFullStepPrev Γext 7) cfgMs.rt 4
                    (TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 7) cfgMs.rt tv
                      (fun m' => Q (t, s, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))) m2 := by
        refine ⟨fun x m' => x = (0#64, ()) ∧ m' = m2,
          Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnNat),
            (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              khd_reduceNatNone_ok hLiftExt (khdInvInf_to_inv hI2) ht2 (by omega) (by omega)
                ⟨rfl, rfl⟩⟩⟩, ?_⟩
        rintro ⟨tvRaw, ⟨⟩⟩ m2a ⟨hEqTv, hm2a⟩; subst m2a
        injection hEqTv with htv0; subst htv0
        dsimp only [mAdoptTcOptRes]
        refine khd_rdErr (khdInvInf_to_inv hI2) fun err2 => ?_
        by_cases he2 : err2 ≠ 0#32
        · rw [ite_eq_left he2, ite_eq_right (by decide)]
          exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
            (hQ t s 3#32 err2 H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hMs2))
              (msReach_fuel_le (by omega) (khdInvInf_to_inv hI2))
              (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)))
        · rw [ite_eq_right he2, ite_eq_left rfl]
          refine ⟨fun x m' => x = (0#64, ()) ∧ m' = m2,
            Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnNat),
              (lkTcFullRecBelow_iff Γext 8 _ _ _ _ _ _ _).mpr ⟨2, by omega,
                khd_reduceNatNone_ok hLiftExt (khdInvInf_to_inv hI2) hs2
                  (by simp [lkExprAppNumArgs]) (by simp [lkExprAppNumArgs]) ⟨rfl, rfl⟩⟩⟩, ?_⟩
          rintro ⟨svRaw, ⟨⟩⟩ m2b ⟨hEqSv, hm2b⟩; subst m2b
          injection hEqSv with hsv0; subst hsv0
          dsimp only [mAdoptTcOptRes]
          refine khd_rdErr (khdInvInf_to_inv hI2) fun err2b => ?_
          by_cases he2b : err2b ≠ 0#32
          · rw [ite_eq_left he2b, ite_eq_right (by decide)]
            exact ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4
              (hQ t s 3#32 err2b H2 m2 (msStep_weaken_add1 (msStep_weaken_add1 hMs2))
                (msReach_fuel_le (by omega) (khdInvInf_to_inv hI2))
                (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)))
          · rw [ite_eq_right he2b, ite_eq_left rfl]; exact hDoStep
      have hHfa := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.hasFvar_has (t, ()) m2 (fun _ m' => m' = m2) _
          (let ⟨hdr, R0, hda⟩ :=
            lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) ht2
           ⟨hdr, tE.data, R0, hda, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) hHfa, ?_⟩
      rintro ⟨hfa, ⟨⟩⟩ m2c hm2c; subst m2c
      have hChkEager : ∀ (T E : Mem 64 → Prop), T m2 → E m2 →
          mRd32 (cfgMs.tc + 36#64) (fun er m5 => if er ≠ 0#32 then T m5 else E m5) m2 := by
        intro T E hT hE
        have hI2' := khdInvInf_to_inv hI2
        rcases hI2' with ⟨_, _, _, _, dyn2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2'⟩
        refine ⟨dyn2.er, _, by unfold msTcFixedMem lkTypeCheckerMem at hm2'; fperm hm2', ?_⟩
        dsimp only
        by_cases her : dyn2.er ≠ 0#32
        · rw [ite_eq_left her]; exact hT
        · rw [ite_eq_right her]; exact hE
      by_cases hfa0 : hfa ≠ 0#32
      · rw [ite_eq_left hfa0]; exact hChkEager _ _ hTryNat hDoStep
      · rw [ite_eq_right hfa0]
        have hHfb := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.hasFvar_has (s, ()) m2 (fun _ m' => m' = m2) _
            (let ⟨hdr, R0, hda⟩ :=
              lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) hs2
             ⟨hdr, (LkExpr.lit lS).data, R0, hda, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) hHfb, ?_⟩
        rintro ⟨hfb, ⟨⟩⟩ m2d hm2d; subst m2d
        by_cases hfb0 : hfb ≠ 0#32
        · rw [ite_eq_left hfb0]; exact hChkEager _ _ hTryNat hDoStep
        · rw [ite_eq_right hfb0]; exact hTryNat

private theorem ktcd_afterBool_hit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {tE : LkExpr} {lS : LkLiteral} {fnNm tyNm : LkName}
    {t' s' Aty : VExpr} {lps : List LkName} {Δ : VLCtx} {m : Mem 64}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' tE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' tE res)
    (hm : khdInvInf cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32)
      (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) H R A F d 8 m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s (.lit lS))
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ t t')
    (htrS : TrExprS env lkenv lps Δ (.lit lS) s')
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' Aty)
    (hn3 : 3 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm []) (hne : fnNm ≠ tyNm)
    (hNotQ : fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList)
    (hFnDef : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo →
      ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
        khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type)
    (hTySort : ∀ cinfo, cfgMs.lkenv.find? tyNm = some cinfo →
      cinfo.toConstantVal.levelParams = [] ∧
      ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γext := semAt Γ1b (minFloor + 5 * stepCost)
    let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32
    let Qlean : Post [.bool, .bool, i32] := fun (ok, r, _, ()) m' =>
      ∃ H', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d 9 m' ∧
        (ok = true → r = true →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty)
    leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext 8) cfgMs.rt cfgMs.tc t s Qlean m := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 5 * stepCost
  let Γext := semAt Γ1b B_ext
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  let Qlean : Post [.bool, .bool, i32] := fun (ok, r, _, ()) m' =>
    ∃ H', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d 9 m' ∧
      (ok = true → r = true →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty)
  have hBextMax : B_ext ≤ maxB := by dsimp only [B_ext]; omega
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 8 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnWhnf : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnDelta : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hInv0 := khdInvInf_to_inv hm
  have hNotRec : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv :=
    fun ci hci rv hEq => by obtain ⟨dv, hdv, _⟩ := hFnDef ci hci; rw [hdv] at hEq; cases hEq
  dsimp only [leanTcDefEqCoreAfterBool]
  let Qpi : Post [.bool, i32, i32] := fun (ok, piR, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d 8 m1) ∧
    (ok = true → piR = 2#32 ∧ ∃ kf1, kf1 + 3 ≤ 8 ∧
      khdInvInf cfgMs rawBase extInv (fun _ _ => True) H1 R A F d kf1 m1)
  refine ⟨Qpi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnPI),
    (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨7, by omega,
      khd_proofIrrelUndef_ok (extInv := extInv) api ro hΨM hΨLe (kB := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax (fun hle h => khd_extInv_mono hle h)
        (fun h => khd_extInv_framed h) hm ht hRT hn3 hfn hne hFnDef hTySort
        fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
  rintro ⟨okP, piR, errP, ⟨⟩⟩ m1 ⟨H1, hMs1, hFP, hTP⟩
  cases okP
  · simp only [↓reduceIte]
    exact khds_recExit_inv (hFP rfl) fun m' hI' =>
      ⟨H1, hMs1, msReach_fuel_le (by omega) hI', fun h => by cases h⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨rfl, kf1, hkf1, hI1⟩ := hTP rfl
    rw [ite_eq_right (by decide)]
    have ht1 : LiveExprIn H1 t tE :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRT)
        (liveExprIn_mask_iff.mpr ht))
    have hRT1 : RcReachMs cfgMs.R_env R H1 t :=
      rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step
        (khd_msReach_live_mask hInv0).1 (khd_msReach_live_mask hInv0).2 hMs1
        (rcReachMs_mask_iff.mpr hRT))
    let Qwt : Post [i64] := fun (tN0Raw, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
      (tN0Raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R A F d kf1 m2) ∧
      (tN0Raw ≠ 0#64 → tN0Raw = t ∧ ∃ kf2, kf2 + 2 ≤ kf1 ∧
        khdInvInf cfgMs rawBase extInv (fun _ _ => True) H2 (rcAdd1 R t) A F d kf2 m2)
    refine ⟨Qwt, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhnf),
      (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨6, by omega,
        khd_whnfCoreAppDefn_ok (extInv := extInv) api ro hΨM hΨLe (kB := B_ext)
          (by dsimp only [B_ext]; omega) hBextMax (fun hle h => khd_extInv_mono hle h)
          (fun h => khd_extInv_framed h) khdPinfMono_true hI1 ht1 hRT1 (by omega) hfn hNotQ hNotRec
          fun _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
    rintro ⟨tN0Raw, ⟨⟩⟩ m2 ⟨H2, hMs2, hFwt, hTwt⟩
    by_cases hwt0 : tN0Raw = 0#64
    · subst hwt0
      exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hFwt rfl)
        fun _ H3 m3 _ hMs3 hI3 => khds_recExit_inv hI3 fun m4 hI4 =>
          ⟨H3, khd_msStep_mask_trans hInv0 hMs1
              (khd_msStep_mask_trans (khdInvInf_to_inv hI1) hMs2 hMs3),
            msReach_fuel_le (by omega) hI4, fun h => by cases h⟩
    · obtain ⟨htEq, kf2, hkf2, hI2⟩ := hTwt hwt0; subst tN0Raw
      refine ktcd_adoptErrNe0_nz (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
        (fun h => khd_extInv_framed h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hwt0 hI2
        (fun _ H3 m3 _ hMs3 hI3 => khds_recExit_inv hI3 fun m4 hI4 =>
          ⟨H3, khd_msStep_mask_trans hInv0 hMs1
              (khd_msStep_mask_trans (khdInvInf_to_inv hI1) hMs2 hMs3),
            msReach_fuel_le (by omega) hI4, fun h => by cases h⟩) ?_
      have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
        khd_msStep_mask_trans hInv0 hMs1 hMs2
      have hs2 : LiveExprIn H2 s (.lit lS) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs02 (rcReachMs_mask_iff.mpr hRS)
          (liveExprIn_mask_iff.mpr hs))
      let Qws : Post [i64] := fun (sN0Raw, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env (rcAdd1 R t) (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
        (sN0Raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 (rcAdd1 R t)
          A F d kf2 m3) ∧
        (sN0Raw ≠ 0#64 → sN0Raw = s ∧ ∃ kf3, kf3 + 1 ≤ kf2 ∧
          khdInvInf cfgMs rawBase extInv (fun _ _ => True) H3 (rcAdd1 (rcAdd1 R t) s) A F d kf3 m3)
      refine ⟨Qws, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhnf),
        (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨3, by omega,
          khd_whnfCoreEasy_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
            khdPinfMono_true hLiftExt hI2 hs2 (Or.inr rfl)
            fun _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
      rintro ⟨sN0Raw, ⟨⟩⟩ m3 ⟨H3, hMs3, hFws, hTws⟩
      by_cases hws0 : sN0Raw = 0#64
      · subst hws0
        exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hFws rfl)
          fun _ H4 m4 _ hMs4 hI4 =>
            khds_decObj_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              (fun h => khd_extInv_framed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => khds_recExit_inv hI5 fun m6 hI6 =>
                ⟨H5, khd_msStep_mask_trans hInv0 hMs02
                  (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                    (msStep_weaken_add1 (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs4))
                    hMs5),
                  msReach_fuel_le (by omega) hI6, fun h => by cases h⟩
      · obtain ⟨hsEq, kf3, hkf3, hI3⟩ := hTws hws0; subst sN0Raw
        refine ktcd_adoptErrNe0_nz (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
          (fun h => khd_extInv_framed h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hws0 hI3
          (fun _ H4 m4 _ hMs4 hI4 =>
            khds_decObj_inv (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              (fun h => khd_extInv_framed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => khds_recExit_inv hI5 fun m6 hI6 =>
                ⟨H5, khd_msStep_mask_trans hInv0 hMs02
                  (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                    (msStep_weaken_add1 (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs4))
                    hMs5),
                  msReach_fuel_le (by omega) hI6, fun h => by cases h⟩) ?_
        rw [ite_eq_right (by simp)]
        have hSwapTS : rcAdd1 (rcAdd1 R t) s = rcAdd1 (rcAdd1 R s) t := by
          funext q; unfold rcAdd1; split <;> split <;> omega
        rw [hSwapTS] at hI3
        have hMs03 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) :=
          khd_msStep_mask_trans hInv0 hMs02 (msStep_weaken_add1 hMs3)
        have ht3 : LiveExprIn H3 t tE :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs03 (rcReachMs_mask_iff.mpr hRT)
            (liveExprIn_mask_iff.mpr ht))
        have hs3 : LiveExprIn H3 s (.lit lS) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs03 (rcReachMs_mask_iff.mpr hRS)
            (liveExprIn_mask_iff.mpr hs))
        have hdt3 : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H3 Δ t t' := by
          obtain ⟨eD, heD, hlc, hcoh, htr⟩ := hdt
          have hEqD : eD = tE :=
            lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) heD ht
          subst hEqD; exact ⟨eD, ht3, hlc, hcoh, htr⟩
        let Qdel : Post [i64, i64, i32, i32] := fun (tN, sN, dSt, dErr, ()) m4 => ∃ H4,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
          SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 (rcAdd1 (rcAdd1 R sN) tN)
            A F d kf3 m4 ∧
          (dErr = 0#32 → dSt = 2#32 →
            tN = t ∧ sN = s ∧ LiveExprIn H4 t tE ∧ LiveExprIn H4 s (.lit lS) ∧
            ∃ kf4, kf4 ≤ 1 ∧ khdInvInf cfgMs rawBase extInv (fun _ _ => True) H4
              (rcAdd1 (rcAdd1 R s) t) A F d kf4 m4) ∧
          (dErr = 0#32 → dSt = 1#32 →
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty)
        refine ⟨Qdel, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnDelta),
          (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨8, by omega,
            ktcd_lazyDeltaHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hBud16
              cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
              hHitToDyn (by omega) hI3 ht3 hs3 hdt3 htrS htT hn3 hfn
              fun _ _ _ _ H4 m4 hMs4 hI4 hSt2 hSt1 => ⟨H4, hMs4, hI4, hSt2, hSt1⟩⟩⟩, ?_⟩
        rintro ⟨tN, sN, dSt, dErr, ⟨⟩⟩ m4 ⟨H4, hMs4, hI4, hSt2, hSt1⟩
        have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) :=
          khd_msStep_mask_trans hInv0 hMs03 hMs4
        refine ktcd_dec1N_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) 4 ?_
        by_cases hde0 : dErr ≠ 0#32
        · rw [ite_eq_left hde0]
          exact ktcd_clean_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
            (fun h => khd_extInv_framed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
            fun H5 m5 hMs5 hI5 =>
              ⟨H5, khd_msStep_mask_trans hInv0 hMs04 hMs5, msReach_fuel_le (by omega) hI5,
                fun h => by cases h⟩
        · rw [ite_eq_right hde0]
          have hdeEq : dErr = 0#32 := Decidable.of_not_not hde0; subst hdeEq
          by_cases hds2 : dSt ≠ 2#32
          · rw [ite_eq_left hds2]
            exact ktcd_clean_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
              (fun h => khd_extInv_framed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 =>
                ⟨H5, khd_msStep_mask_trans hInv0 hMs04 hMs5, msReach_fuel_le (by omega) hI5,
                  fun _ hTrue => hSt1 rfl (of_decide_eq_true hTrue)⟩
          · rw [ite_eq_right hds2]
            have hdsEq : dSt = 2#32 := Decidable.of_not_not hds2; subst hdsEq
            obtain ⟨htN, hsN, ht4, _, kf4, hkf4, hI4k⟩ := hSt2 rfl rfl; subst tN; subst sN
            dsimp only [leanTcDefEqCoreAfterDelta]
            obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool hI4
            refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
            have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by
              cases tE with | app _ _ => rfl | _ => simp [lkExprAppNumArgs] at hn3
            have hTagT : Γext "lk_obj_tag" [i64] [i32] (t, ()) m4
                (fun x m' => x.1 = 5#32 ∧ m' = m4) (fun _ _ _ _ => False) :=
              hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
                (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                  (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m4)
                    (msReach_to_liveHeapInv hI4) ht4 ⟨hTag5, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4a ⟨rfl, hm4a⟩; subst m4a; rw [ite_eq_left (by decide)]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4b ⟨rfl, hm4b⟩; subst m4b; rw [ite_eq_left (by decide)]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4c ⟨rfl, hm4c⟩; subst m4c; rw [ite_eq_left (by decide)]
            dsimp only [leanTcDefEqCoreFallbacks]
            cases tE with
            | app fE aE =>
              have hRt4 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 R s) t) H4 t :=
                TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)
              refine ⟨fun (rawF, ()) m5 => rawF = 0#64 ∧
                  SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4
                    (rcAdd1 (rcAdd1 R s) t) A F d kf4 m5,
                Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhnf),
                  (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨6, by omega,
                    khd_whnfCoreAppFail1_ok (extInv := extInv) (fun h => khd_extInv_framed h)
                      hLiftExt hkf4 hI4k ht4 hRt4 fun m5 hI5 => ⟨rfl, hI5⟩⟩⟩, ?_⟩
              rintro ⟨rawF, ⟨⟩⟩ m5 ⟨rfl, hI5⟩
              exact ktcd_adoptErrNe0_zero (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                fun _ H6 m6 _ hMs6 hI6 =>
                  ktcd_clean_ok (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
                    (fun h => khd_extInv_framed h)
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                    fun H7 m7 hMs7 hI7 =>
                      ⟨H7, khd_msStep_mask_trans hInv0 hMs04
                        (ktcd_msStep_mask_trans_add2 (khdInvInf_to_inv hI4k)
                          (msStep_weaken_add1 (msStep_weaken_add1 hMs6)) hMs7),
                        msReach_fuel_le (by omega) hI7, fun h => by cases h⟩
            | _ => simp [lkExprAppNumArgs] at hn3

private theorem ktcd_postDefEqCore_ok {Γext Ψ cfgMs rawBase extInv H R A F d kf t s tE0 sE0}
    {DefP : Prop} {m0 m1 : Mem 64} {ok r : Bool} {err : BitVec 32}
    {Qlean : Post [.bool, .bool, i32]}
    (extMono : ∀ {H1 H2 R1 A1 m}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m → extInv H2 R1 A1 m)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m' Q'}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m' Q' (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m' Q' (fun _ _ _ _ => False))
    (hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m0)
    (ht0 : LiveExprIn H t tE0) (hs0 : LiveExprIn H s sE0)
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    {H1 : LkHeapMap}
    (hMs1 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1))
    (hI1 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1)
    (hDef : ok = true → r = true → DefP)
    (hQlean : ∀ ok' r' e' m',
      (∃ H', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m' ∧
        (ok' = true → r' = true → DefP)) → Qlean (ok', r', e', ()) m') :
    (if ok = false then Qlean (false, false, err, ()) m1
     else if r = true then
       mTcStPool cfgMs.tc (fun st pool =>
         cCall1 (lkTcFullStepPrev Γext 9) "lk_expr_pset_insert" TypeChecker.EngineWpCore.t5 i32
           (cfgMs.rt, pool, st + 160#64, t, s, ()) (fun ins m2 =>
             if ins = 2#32 then mTcFailOom (lkTcFullStepPrev Γext 9) cfgMs.tc
               (fun ec m' => Qlean (false, false, ec, ()) m') m2
             else Qlean (true, true, 0#32, ()) m2)) m1
     else Qlean (true, false, 0#32, ()) m1) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m' Q'}, Γext ex.name ex.as ex.rs xs m' Q' (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 9 ex.name ex.as ex.rs xs m' Q' (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  cases ok
  · simp only [↓reduceIte]; exact hQlean _ _ _ _ ⟨H1, hMs1, hI1, fun h => by cases h⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hQlean _ _ _ _ ⟨H1, hMs1, hI1, fun _ h => by cases h⟩
    · simp only [↓reduceIte]
      obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool hI1
      refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
      have ht1 : LiveExprIn H1 t tE0 :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRT)
          (liveExprIn_mask_iff.mpr ht0))
      have hs1 : LiveExprIn H1 s sE0 :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRS)
          (liveExprIn_mask_iff.mpr hs0))
      have hIns := hLiftExt (ex := Extern.mk "lk_expr_pset_insert"
          [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_extra (by mem_extra_idx_tcd 36) _ _ _ _
          (msReach_psetInsert_spec (slot := .defEq)
            (Q := fun _ m' =>
              ∃ H', MsStep cfgMs.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H') ∧
                SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m')
            hI1 (fun hle h => extMono hle h) ht1 hs1
            fun _ H2 m2 hMs2 hI2 => ⟨H2, msStep_mask hMs2, hI2⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_pset_insert"
        [i64, i64, i64, i64, i64] [i32]) (by mext) hIns, ?_⟩
      rintro ⟨ins, ⟨⟩⟩ m2 ⟨H2, hMs2, hI2⟩
      by_cases hins2 : ins = 2#32
      · rw [ite_eq_left hins2]
        have hS := hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
            (msReach_setErr_spec (extInv := extInv)
              (Q := fun () m3 => mRd32 (cfgMs.tc + 72#64) (fun ec m' =>
                Qlean (false, false, if ec ≠ 0#32 then ec else 15#32, ()) m') m3)
              hI2 (fun hle h => extMono hle h) (by decide : (15#32 : BitVec 32) ≠ 0#32)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 hext hI3 =>
                khd_rdErr hI3 fun _ =>
                  hQlean _ _ _ _ ⟨H3, khd_msStep_mask_trans hInv0 hMs1
                    (khd_msStep_mask_trans hI1 hMs2 (msStep_mask (msStep_of_heapExt hext))),
                   hI3, fun h => by cases h⟩))
        exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) hS, fun _ _ hp => hp⟩
      · rw [ite_eq_right hins2]
        exact hQlean _ _ _ _ ⟨H2, khd_msStep_mask_trans hInv0 hMs1 hMs2, hI2,
          fun _ _ => hDef rfl rfl⟩

/-! ## 1. Fixed-`eE` & ZERO-`hToCic` Compiled `lk_tc_is_def_eq` & `lk_sf_v2_ad_is_def_eq` -/

public section

/-- **Fixed-`eE` Real Compiled `lk_tc_is_def_eq` Live Kissat HIT+MISS Soundness
(`v2KissatToCic_tcIsDefEq_compiled_sound`):**
same real compiled `lk_tc_is_def_eq` Live Kissat `Nat`-literal HIT path returning `1#32` =
Full-CIC `IsDefEqCastB`, with `hHitToDyn` linked directly to `LiveExprIn H t tE`! -/
theorem v2KissatToCic_tcIsDefEq_compiled_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {t' s' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hHitToDyn : ∀ tE H' res, LiveExprIn H t tE → V2KissatLiveNb5Hit lkenv mvM H' tE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' tE res)
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      khdCsEmptyWhnfDefEq cs ∧
      (sfGetMap cs .inferOnly).cap = 0#64 ∧ (sfGetMap cs .inferOnly).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 9 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ t t')
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ s s')
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' Aty)
    (hGoal : ∃ tE lS fnNm tyNm,
      LiveExprIn H t tE ∧ LiveExprIn H s (.lit lS) ∧
      3 ≤ lkExprAppNumArgs tE ∧ lkExprGetAppFn tE = .const fnNm [] ∧ fnNm ≠ tyNm ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenv.find? fnNm = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type) ∧
      (∀ cinfo, lkenv.find? tyNm = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false))
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty) →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_is_def_eq"
      [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let B_ext := minFloor + 5 * stepCost
  let Γext := semAt Γ1b B_ext
  let extInv := SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx
    tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
    rawOuter F_outer 0#32
  have hBextLe : B_ext + 11 * stepCost ≤ maxB := by dsimp only [B_ext]; omega
  have hBextMax : B_ext ≤ maxB := by omega
  have hFloorB : minFloor ≤ B_ext := Nat.le_add_right _ _
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := B_ext)
        (by dsimp only [B_ext]; omega) hBextMax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hEmpAt0 : khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = [])
      H R A F d 9 m := by
    rcases hEmpAt with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
      pfxNm, nodes, hCs, hIc, hIe, hRest⟩
    exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hCs, ⟨hIc, hIe⟩, hRest⟩
  have hInv0 := khdInvInf_to_inv hEmpAt0
  obtain ⟨tE0, lS0, fnNm, tyNm, ht0, hs0, hn3, hfn, hne, hNq1, hNq2, hFnDef, hTySort⟩ := hGoal
  obtain ⟨tE_d, ht_d, hlcT, hcohT, htrT⟩ := hdt
  obtain ⟨sE_d, hs_d, _, _, htrS⟩ := hds
  have htEq : tE0 = tE_d :=
    lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) ht0 ht_d
  subst htEq
  have hsEq : LkExpr.lit lS0 = sE_d :=
    lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) hs0 hs_d
  subst hsEq
  have hTagNe : lkExprTag tE0 ≠ lkExprTag (.lit lS0) := by
    cases tE0 with | app _ _ => simp [lkExprTag] | _ => simp [lkExprAppNumArgs] at hn3
  have hRec11 : lkTcFullRecEnv Γext 11 "lk_tc_is_def_eq" [i64, i64, i64] [i32]
      (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
    have hFnLk : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hFnLean : lean__tc_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hFnCore : lean__tc_is_def_eq_core ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
    have hFnQuick : lean__tc_quick_is_def_eq ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    refine lkTcFullRecEnv_core_intro hFnLk ?_
    change lkTcIsDefEqSpec (lkTcFullStepPrev Γext 10) (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [lkTcIsDefEqSpec, cWrapExpB, TypeChecker.EngineWpCore.mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt hInv0
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qlean : Post [.bool, .bool, i32] := fun (ok, res, _, ()) m1 =>
      ∃ H1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d 9 m1 ∧
        (ok = true → res = true →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx t' s' Aty)
    refine ⟨Qlean, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLean),
      (lkTcFullRecBelow_iff Γext 11 _ _ _ _ _ _ _).mpr ⟨10, by omega,
        lkTcFullRecEnv_core_intro hFnLean ?_⟩⟩, ?_⟩
    · change leanTcIsDefEqSpec (lkTcFullStepPrev Γext 9)
        (cfgMs.rt, cfgMs.tc, t, s, ()) m Qlean (fun _ _ _ _ => False)
      dsimp only [leanTcIsDefEqSpec]
      refine ⟨Qlean, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnCore),
        (lkTcFullRecBelow_iff Γext 10 _ _ _ _ _ _ _).mpr ⟨9, by omega,
          lkTcFullRecEnv_defEqExt_intro hFnCore ?_⟩⟩, ?_⟩
      · change leanTcIsDefEqCoreSpec (lkTcFullStepPrev Γext 8)
          (cfgMs.rt, cfgMs.tc, t, s, ()) m Qlean (fun _ _ _ _ => False)
        dsimp only [leanTcIsDefEqCoreSpec]
        refine khds_scopedEnter
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hEmpAt0
          (fun m1 hI1 => khds_tcErrCode_inv
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
            fun _ m2 hI2 => ⟨H, msStep_refl _ _ _, hI2, fun h => by cases h⟩)
          fun kf1 m1 hkf1 hEmp1 => ?_
        have hEmp8 : khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = [])
            H R A F d 8 m1 := khdInvInf_fuel_le (by omega) hEmp1
        have hInv1 := khdInvInf_to_inv hEmp8
        have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
            (msReach_syncEnv_spec (Q := fun () m' => m' = m1) hInv1 rfl))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
        rintro ⟨⟩ m1b hm1b; subst m1b
        refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQuick),
          (lkTcFullRecBelow_iff Γext 9 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            ktcd_quickDefEq_ok (extInv := extInv) hmE (fun hle h => khd_extInv_mono hle h)
              hLiftExt hEmp8 ht0 hs0 hcohT htrT htrS htT (Or.inl hTagNe)⟩⟩, ?_⟩
        rintro ⟨okQ, rQ, _, ⟨⟩⟩ m2 ⟨H2, hMs2, hInv2, _, hOk2, _, hEq2⟩
        cases okQ
        · simp only [↓reduceIte]
          exact khds_recExit_inv hInv2 fun m3 hI3 =>
            ⟨H2, hMs2, msReach_fuel_le (by omega) hI3, fun h => by cases h⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          by_cases hr2 : rQ ≠ 2#32
          · rw [ite_eq_left hr2]
            exact khds_recExit_inv hInv2 fun m3 hI3 =>
              ⟨H2, hMs2, msReach_fuel_le (by omega) hI3,
                fun _ hd1 => hEq2 rfl (by simpa using hd1)⟩
          · have hrEq2 : rQ = 2#32 := Decidable.of_not_not hr2; subst hrEq2
            rw [ite_eq_right (by decide)]
            obtain ⟨rfl, hEmp2⟩ := hOk2 rfl
            have hAfterBool : leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext 8) cfgMs.rt cfgMs.tc
                t s Qlean m2 :=
              ktcd_afterBool_hit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM hDqM hBud16
                cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
                (hHitToDyn tE0 · · ht0) hEmp2 ht0 hs0 ⟨tE0, ht0, hlcT, hcohT, htrT⟩ htrS hRT hRS
                htT hn3 hfn hne ⟨hNq1, hNq2⟩ (hCfgEq.2.2.2.2.2.2.2.2.2.2.2 ▸ hFnDef)
                (hCfgEq.2.2.2.2.2.2.2.2.2.2.2 ▸ hTySort)
            have hChkBool : ∀ elseB : Mem 64 → Prop,
                cCall1 (lkTcFullStepPrev Γext 8) "lk_tc_is_bool_true" [i64] i32 (s, ())
                  (fun bs m3 => if bs = 0#32 then
                    leanTcDefEqCoreAfterBool (lkTcFullStepPrev Γext 8) cfgMs.rt cfgMs.tc t s
                      Qlean m3
                  else elseB m3) m2 := fun elseB => by
              have hBtS := hLiftExt (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32])
                (by mext) (by decide) (by decide)
                (khd_isBoolTrue_sem_ok
                  (Q := fun (bs, ()) m' => bs = 0#32 ∧ m' = m2) (khdInvInf_to_inv hEmp2) hs0
                  fun bs hbs => ⟨(Classical.byContradiction fun hne0 =>
                    let ⟨_, heq⟩ := hbs hne0; nomatch heq), rfl⟩)
              refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_bool_true" [i64] [i32]) (by mext) hBtS,
                ?_⟩
              rintro ⟨bs, ⟨⟩⟩ m3 ⟨rfl, hm3⟩; subst m3
              rw [ite_eq_left rfl]; exact hAfterBool
            have hHfv := hLiftExt (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm hC.hRtCore.hasFvar_has (t, ()) m2 (fun _ m' => m' = m2) _
                (let ⟨hdr, R0, hda⟩ :=
                  lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hInv2) ht0
                 ⟨hdr, tE0.data, R0, hda, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_fvar" [i64] [i32]) (by mext) hHfv, ?_⟩
            rintro ⟨hfv, ⟨⟩⟩ m3 hm3; subst m3
            by_cases hfv0 : hfv ≠ 0#32
            · rw [ite_eq_left hfv0]
              have hE3 := khdInvInf_to_inv hEmp2
              rcases hE3 with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm3'⟩
              refine ⟨dyn3.er, _,
                by unfold msTcFixedMem lkTypeCheckerMem at hm3'; fperm hm3', ?_⟩
              dsimp only
              by_cases her0 : dyn3.er ≠ 0#32
              · rw [ite_eq_left her0]; exact hChkBool _
              · rw [ite_eq_right her0]; exact hAfterBool
            · rw [ite_eq_right hfv0]; exact hChkBool _
      · rintro ⟨ok, r, err, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hDef⟩
        exact ktcd_postDefEqCore_ok (err := err) (extInv := extInv) (Qlean := Qlean)
          (fun hle h => khd_extInv_mono hle h) hLiftExt hInv0 ht0 hs0 hRT hRS hMs1 hI1 hDef
          (fun _ _ _ _ h => h)
    · rintro ⟨ok, r, err, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hDef⟩
      cases ok
      · simp only [↓reduceIte]
        refine khd_rdErr hI1 fun err1 => ?_
        by_cases hc : err1 = 0#32 ∧ err ≠ 0#32
        · rw [ite_eq_left hc]
          have hS := hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ (fun () m2 => Q (2#32, ()) m2) _
              (msReach_setErr_spec (extInv := extInv) hI1 (fun hle h => khd_extInv_mono hle h)
                hc.2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hext hI2 =>
                  hQ 2#32 H2 m2 (khd_msStep_mask_trans hInv0 hMs1
                    (msStep_mask (msStep_of_heapExt hext))) hI2 (fun h => by cases h)))
          exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
            (by mext) hS, fun _ _ hp => hp⟩
        · rw [ite_eq_right hc]; exact hQ 2#32 H1 m1 hMs1 hI1 (fun h => by cases h)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        exact hQ (if r = true then 1#32 else 0#32) H1 m1 hMs1 hI1 fun h1 => by
          cases r
          · cases h1
          · exact hDef rfl rfl
  have hFnMem : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mfn)
  have hSemL2 : semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) :=
    lkTcFullRecEnv_self_le_semL2 api hFloorB hBextLe hFnMem hRec11
  refine ⟨hSemL2, ?_⟩
  have hInScc : "lk_tc_is_def_eq" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
    List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 lk_tc_is_def_eq hFnMem)
  dsimp only [extendSemEnv]; rw [ite_eq_left hInScc]; exact hSemL2

/-- **ZERO-`hToCic` Live Kissat HIT Compiled `lk_tc_is_def_eq` Soundness
(`v2KissatToCic_tcIsDefEq_noCicHyp_compiled_sound`):**
discharges `hToCic` / `hHitToDyn` AUTOMATICALLY from `TrEnvCastB` + dynamically gated
`lkSfEnvPassesPins → V2KissatPinnedEnvRecsOk` + well-typed input `htT` (`Aty = UInt64 ∨ Aty = Nat`)
for both `NativeBinWp.mk_bv_unsat` constructor triggers AND `lk_env_const_proof_fastpath` constant
proofs (`0` `hToCic`, `0` `hHitToDyn`, `0` `hPrfTy`, `0` `hCb`, `0` `hJitExec`, `0` `hTc4`,
`0` `hΓ₀`, `0` `TcLowerCicInvH`)! -/
theorem v2KissatToCic_tcIsDefEq_noCicHyp_compiled_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hBud16 : minFloor + 16 * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV)
    (cfgMs : SfTcMemSafeCfg)
    (hCfgEq : cfgMs.tc = cfg.base.tc ∧ cfgMs.st = cfg.base.st ∧ cfgMs.rt = cfg.base.rt ∧
      cfgMs.pool = cfg.base.pool ∧ cfgMs.envP = cfg.base.envP ∧ cfgMs.envVer = cfg.base.envVer ∧
      cfgMs.hooks = cfg.base.hooks ∧ cfgMs.defSafety = cfg.base.defSafety ∧
      cfgMs.natMax = cfg.base.natMax ∧ cfgMs.M = 0 ∧
      cfgMs.R_env = cfg.R_env ∧ cfgMs.lkenv = lkenv)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec t s : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase rawOuter A : AllocMap} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {d : Nat}
    {t' s' Aty : VExpr} {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : cfg.base.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, cfgMs.envMemPin mEnv →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hEnvPinOut : ∀ mEnv,
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv →
      cfgMs.envMemPin mEnv)
    (hHeapPinOut : ∀ H_r, cfgMs.heapEnvPin H_r)
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hRecs : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
      V2KissatPinnedEnvRecsOk bud env)
    (hAty : Aty = .const vNameUInt64W [] ∨ Aty = .const vNameNat [])
    (hProofShape : ∀ tE symBs b0 b1 workCap proofExpr,
      LiveExprIn H t tE →
      tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
        symBs b0 b1 workCap proofExpr →
      (symBs = "bv_solve_bytes_buf".toUTF8.data.toList ∧
       proofExpr = .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []) ∨
      (∃ (prfNm : LkName) (ci : LkConstInfo),
        proofExpr = .const prfNm [] ∧
        lkenv.find? prfNm = some ci ∧
        ci.toConstantVal.levelParams = [] ∧
        ci.toConstantVal.type.eqv
          (lkMkAppSpine (.const (lkStrName1 "NativeBinWp") [])
            [.lit (.strVal symBs),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
             lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
             .lit (.natVal workCap)]) = true ∧
        bud.okConst (lkNameToVName prfNm) []))
    (hEmpAt : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfgMs.R_env R p
      let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      khdCsEmptyWhnfDefEq cs ∧
      (sfGetMap cs .inferOnly).cap = 0#64 ∧ (sfGetMap cs .inferOnly).es = [] ∧
      F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfgMs H_real mEnv ∧
      RawBaseFramedIn cfgMs rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
      (∀ p, rawBase p = none ∨ A_ext p = none) ∧
      (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfgMs.M ∧ LkExprEmptyMData ex) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 9 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfgMs.R_env) dyn.lpP))) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hdt : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty t t')
    (hds : denVOfHC (fun k => k ≤ 8) bud env oc lkenv [] (fun _ => 0) H .empty s s')
    (hRT : RcReachMs cfgMs.R_env R H t) (hRS : RcReachMs cfgMs.R_env R H s)
    (htT : HasTypeCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' Aty)
    (hGoal : ∃ tE lS fnNm tyNm,
      LiveExprIn H t tE ∧ LiveExprIn H s (.lit lS) ∧
      3 ≤ lkExprAppNumArgs tE ∧ lkExprGetAppFn tE = .const fnNm [] ∧ fnNm ≠ tyNm ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      fnNm ≠ .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenv.find? fnNm = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type) ∧
      (∀ cinfo, lkenv.find? tyNm = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false))
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
          mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
          rawOuter F_outer 0#32) H' R A F d 9 m' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] t' s' Aty) →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semL2 Γ1b "lk_tc_is_def_eq" [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q
      (fun _ _ _ _ => False) ∧
    extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b "lk_tc_is_def_eq"
      [i64, i64, i64] [i32] (cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  have hInv0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32) H R A F d 9 m :=
    let ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      _, _, _, rest⟩ := hEmpAt
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, rest⟩
  refine v2KissatToCic_tcIsDefEq_compiled_sound api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb
    hCkM hDqM hBud16 cfg cfgMs hCfgEq hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvPinOut hHeapPinOut
    (PinPass := lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (fun tE H' res htE hLiveHit => ?_) hEmpAt hdt hds hRT hRS htT hGoal hQ
  have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
    lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
      (hPinsEq ▸ hLiveHit.1)
  obtain ⟨tEd, htEd, _, _, htrTd⟩ := hdt
  have hEqT : tE = tEd :=
    lkExpr_realizes_det (lkHeapWf_twoZoneWf (msReach_to_heapWf hInv0)) htE htEd
  have htrT : TrExprS env lkenv [] .empty tE t' := hEqT ▸ htrTd
  have hLH := hLiveHit
  obtain ⟨_, evNm, symBs, b0, b1, workCap, proofExpr, _, hEvM, _, heEq, _⟩ := hLH
  have hEvNmEq : evNm = lkStrName1 "evalNativeBinRc" := Option.some.inj (hEvM.symm.trans hEvEq)
  subst hEvNmEq
  have heEqC : tE = lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
      symBs b0 b1 workCap proofExpr := heEq
  have hCic : V2MvKissatCicHitB8 v2KissatLitNbCodec bud env oc lkenv (fun _ => 0) [] .empty
      (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' tE res := by
    rcases hProofShape tE symBs b0 b1 workCap proofExpr htE heEqC with hCtor | hFast
    · refine v2KissatToCic_of_trEnvCastB_pins_ctorProof hTr hPass (hRecs hPass) hEvEq hLiveHit
        htrT htT hAty fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP; injection h1 with h2 _; injection h2 with h3 _
      injection h3 with h4 _; injection h4 with _ hS; injection hS with hL; injection hL with hBs
      rw [hBs, hP]; exact hCtor
    · refine v2KissatToCic_of_trEnvCastB_pins_constFastpath hTr hPass (hRecs hPass) hEvEq hLiveHit
        fun symBs' b0' b1' wc' prf' heEq' => ?_
      have hSame : lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
          symBs' b0' b1' wc' prf' =
          lkV2Nb5TriggerExpr (lkStrName1 "evalNativeBinRc") v2KissatLitNbCodec
            symBs b0 b1 workCap proofExpr := heEq'.symm.trans heEqC
      dsimp only [lkV2Nb5TriggerExpr, lkMkAppSpine, List.foldl, v2KissatLitNbCodec,
        lkV2BaMkApp] at hSame
      injection hSame with h1 hP; injection h1 with h2 hW; injection h2 with h3 hB1
      injection h3 with h4 hB0; injection h4 with _ hS
      injection hS with hL; injection hL with hBs
      injection hW with hWL; injection hWL with hWn
      injection hB1 with _ hB1L; injection hB1L with hB1N; injection hB1N with hB1Eq
      injection hB0 with _ hB0L; injection hB0L with hB0N; injection hB0N with hB0Eq
      rw [hBs, hWn, hB1Eq, hB0Eq, hP]; exact hFast
  exact (v2MvKissatCicHitB8_to_dynHitSound hTr hCic).1

/-- **Real Compiled `lk_sf_v2_ad_is_def_eq` Adapter Realization
(`v2KissatToCic_adIsDefEq_compiled_sound`):**
wires real compiled `lk_sf_v2_ad_is_def_eq` in `sfV2AdTcEnv ro Ψ_ad semL2 Γ1b` directly to
`lk_sf_v2_alloc_tc` → `lk_tc_is_def_eq` → `lk_sf_v2_free_tc`! -/
theorem v2KissatToCic_adIsDefEq_compiled_sound (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (semL2 : Env → Env) (Γ1b : Env)
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_de : Spec [i64, i64, i64] [i32]}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free) (hDeM : SpecMono S_de)
    (hClr : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_state_clear_caches" S_clr)
    (hMal : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_malloc" S_mal)
    (hInit : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_init" S_init)
    (hInc : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_inc" lkIncSpec)
    (hDest : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_destroy" S_dest)
    (hFree : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "c0_mheap_free" S_free)
    (hDe : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_is_def_eq" S_de) :
    (sfV2AdTcEnv ro Ψ_ad semL2 Γ1b).Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init)
        S_de (lkSfFreeTcSpec S_dest S_free)) :=
  sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_ad semL2 Γ1b hClrM hMalM hInM hDM hFM hDeM
    hClr hMal hInit hInc hDest hFree hDe

/-! ## 2. Compile-Time `#eval`-Verified 0-Hyp Constructive Arch-Free Witness -/

/-- **Compile-Time `#eval`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Constructive
Arch-Free Witness (`v2KissatToCic_archFree_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!):
1. **Concrete 12-pin `TrEnvCastB` + `V2KissatPinnedEnvRecsOk` +
   `v2KissatToCic_of_trEnvCastB_pins_ctorProof` inhabitation (`v2KissatToCic_concrete_inhabited`)**
   on `(envKissatStrLit, lkenvKissatStrLit)` + `eUnsat` (`∀ x y : BitVec 1, ((x &&& y) ||| x) = x`)!
2. **Concrete 8-bit `bv_decide` identity (`∀ x : BitVec 8, (x ^^^ x) = 0#8`):**
   `BVProg.parse`, `Unsat`, `tcNoLitProjMData eXor = false`, `lkExprIsGround eXor = true`,
   and universal `NativeBinAlignedSlabIndep`!
3. **Concrete `hGoal` satisfaction + `evalNativeBinRc = 20` on `(eUnsat, lkenvKissatStrLit)`!**
4. **Concrete SAT negative control (`(x : BitVec 8) = 0#8`):** `¬ Unsat` & `rcs ≠ 20#64`!
5. **Candid obstruction (`obstruct_liveNb5Hit_untyped_not_mvKissatCic`)** instantiated on
   `(envKissatStrLit, lkenvKissatStrLit)`!
6. **Live compiled `Mem 64` `hits = 0#64 → 1#64` transition (`v2_accel_hits_1_wp_witness`)!** -/
theorem v2KissatToCic_archFree_zero_hyp_witness :
    let eXor : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.toList),
       lkV2BaMkApp (.lit (.natVal kissatXorSelfProgNat)),
       lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
       .lit (.natVal kissatWorkCap8K),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
    let eUnsat : LkExpr := lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
      [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
       lkV2BaMkApp (.lit (.natVal kissatUnsatProgNat)),
       lkV2BaMkApp (.lit (.natVal kissatFuelNat)),
       .lit (.natVal kissatWorkCap8K),
       .const (lkStrName2 "NativeBinWp" "mk_bv_unsat") []]
    let eUnsatV : VExpr := VExpr.apps (.const vNameEvalNativeBinRc [])
      [trStrLit "bv_solve_bytes_buf".toUTF8.data.toList,
       vBAExpr kissatUnsatProgNat, vBAExpr kissatFuelNat, trNatLit kissatWorkCap8K,
       .const vNameNativeBinWpCtor []]
    let mvM : UnivModeVBlob :=
      { rslWpName := none, evalWpName := some (lkStrName1 "evalNativeBinRc")
      , resOkHead := none, prodMkHead := none, csWithinHead := none
      , csHead := some (.const (lkStrName1 "NativeBinWp") [])
      , pins := (kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
    let xorBA : ByteArray := ByteArray.mk kissatXorSelfProgBytes.toArray
    let satBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray
    (∃ budSub8 bud8,
      WFStd3CastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 ∧
      TrEnvCastB (fun k => k ≤ 8) budSub8 bud8 envKissatStrLit ocKissat10 lkenvKissatStrLit ∧
      lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20) ∧
      V2KissatPinnedEnvRecsOk bud8 envKissatStrLit ∧
      TrExprS envKissatStrLit lkenvKissatStrLit [] .empty eUnsat eUnsatV ∧
      HasTypeCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
        eUnsatV (.const vNameUInt64W []) ∧
      IsDefEqCastB (fun k => k ≤ 8) bud8 envKissatStrLit ocKissat10 0 (fun _ => 0) []
        eUnsatV (trNatLit 20) (.const vNameNat []) ∧
      LkDefEqRel lkenvKissatStrLit eUnsat (.lit (.natVal 20)) ∧
      (∀ H' res, V2KissatLiveNb5Hit lkenvKissatStrLit mvM H' eUnsat res →
        V2MvKissatCicHitB8 v2KissatLitNbCodec bud8 envKissatStrLit ocKissat10
          lkenvKissatStrLit (fun _ => 0) [] .empty
          (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H' eUnsat res ∧
        V2DynHitSoundB8 (bud := bud8) (env := envKissatStrLit) (oc := ocKissat10)
          (lkenv := lkenvKissatStrLit) (v := fun _ => 0) (lps := []) (Δ := .empty)
          (lkSfEnvPassesPins lkenvKissatStrLit (kwPinSpecs kissatWorkCap8K 20)) H' eUnsat res) ∧
      (∀ H' res,
        ¬ V2MvKissatCicHitB8 v2KissatLitNbCodec bud8 envKissatStrLit ocKissat10
            lkenvKissatStrLit (fun _ => 0) [] .empty
            (trStrLit "bv_solve_bytes_buf".toUTF8.data.toList) H'
            (lkMkAppSpine (.const (lkStrName1 "evalNativeBinRc") [])
              [.lit (.strVal "bv_solve_bytes_buf".toUTF8.data.toList),
               lkV2BaMkApp (.lit (.natVal (encodeBytesU8 satBA.data.toList))),
               lkV2BaMkApp (.lit (.natVal (encodeBytesU8 kissatFuelBA.data.toList))),
               .lit (.natVal kissatWorkCap8K), .lit (.natVal 0)]) res)) ∧
    (BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr ∧
     kissatXorSelfExpr.Unsat ∧
     tcNoLitProjMData eXor = false ∧ lkExprIsGround eXor = true ∧
     ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin xorBA kissatFuelBA 8192 rc ∧
       (rc = (20 : UInt64) → kissatXorSelfExpr.Unsat)) ∧
    (tcNoLitProjMData eUnsat = false ∧ lkExprIsGround eUnsat = true ∧
     (3 ≤ lkExprAppNumArgs eUnsat ∧
      lkExprGetAppFn eUnsat = .const (lkStrName1 "evalNativeBinRc") [] ∧
      lkStrName1 "evalNativeBinRc" ≠ lkStrName1 "UInt64" ∧
      lkStrName1 "evalNativeBinRc" ≠
        .str (.str .anonymous "Quot".toUTF8.toList) "lift".toUTF8.toList ∧
      lkStrName1 "evalNativeBinRc" ≠
        .str (.str .anonymous "Quot".toUTF8.toList) "ind".toUTF8.toList ∧
      (∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "evalNativeBinRc") = some cinfo →
        ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
          khdHasPiSpineToConst (lkExprAppNumArgs eUnsat) (lkStrName1 "UInt64")
            dv.toConstantVal.type) ∧
      (∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "UInt64") = some cinfo →
        cinfo.toConstantVal.levelParams = [] ∧
        ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false)) ∧
     evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" kissatUnsatBA kissatFuelBA 8192
       bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20 ∧
     NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA 8192 (20 : UInt64)) ∧
    (BVProg.parse kissatSatProgBytes = some kissatSatExpr ∧
     ¬ kissatSatExpr.Unsat ∧
     ∃ rcs : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin satBA kissatFuelBA 8192 rcs ∧
       rcs ≠ (20 : UInt64)) ∧
    (let hooks : BitVec 64 := 0x10000#64
     let cb : BitVec 64 := 0x20000#64
     let cbCtx : BitVec 64 := 0x30000#64
     let ePtr : BitVec 64 := 0x10030#64
     let argPtr : BitVec 64 := 0x10050#64
     let outPtr : BitVec 64 := 0x10060#64
     let eHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 2#8, tag := 5#8 }
     let aHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 9#8 }
     let rHdr : LeanObjHdr := { rc := 1#32, csSz := 0#16, other := 1#8, tag := 9#8 }
     let Ψ : CodeSpecEnv := fun p as bs _ m Q _ =>
       p = cb ∧ [i64, i64, i64, i64] = as ∧ ∃ (hb : [i64] = bs), (hb ▸ Q) (outPtr, ()) m
     let Γ : Env := fun g as bs xs m Q X =>
       (g = "lk_is_scalar" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
         lkIsScalarSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
       (g = "lk_obj_tag" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
         lkObjTagSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
       (g = "lk_expr_is_ground" ∧ ∃ (ha : [i64] = as) (hb : [i32] = bs),
         lkExprIsGroundSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
       (g = "lk_ctor_get" ∧ ∃ (ha : [i64, i32] = as) (hb : [i64] = bs),
         lkCtorGetSpec (ha ▸ xs) m (hb ▸ Q) X) ∨
       (g = "lk_dec" ∧ ∃ (ha : [i64, i64] = as) (hb : [i32] = bs),
         lkDecCoreSpec (ha ▸ xs) m (hb ▸ Q) X)
     ∃ (m0 : Mem 64),
       (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 0#64 0#64 0#64 ⋆
        LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ cell64 (ePtr + 8#64) 0#64 ⋆
        cell64 (ePtr + 16#64) argPtr ⋆ cell64 (ePtr + 24#64) 0#64 ⋆
        LeanObjHdr.bytesRep.atPtr argPtr aHdr ⋆ cell64 (argPtr + 8#64) 0#64 ⋆
        LeanObjHdr.bytesRep.atPtr outPtr rHdr ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
        cell64 (outPtr + 16#64) 0#64) m0 ∧
       Func.wpRoInd RoState.empty Γ Ψ TypeChecker.AccelHook.lk_cpp0_try_reduce_accel.body
         (0x5000#64, 0x6000#64, hooks, ePtr, ()) m0
         (fun (r, ()) m3 =>
           r = outPtr ∧
           (∃ R3, (lkAccelHooksMem hooks cb cbCtx 0#32 1#32 1#64 0#64 0#64 ⋆ R3) m3) ∧
           evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
             kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton = 20)
         (fun _ _ _ _ => False)) := by
  dsimp only
  obtain ⟨budSub8, bud8, hwf8, hTr8, hPass8, hRecs8, htrU, hTyU, hDef20, hLk20, hBridge⟩ :=
    v2KissatToCic_concrete_inhabited
  let xorBA : ByteArray := ByteArray.mk kissatXorSelfProgBytes.toArray
  let satBA : ByteArray := ByteArray.mk kissatSatProgBytes.toArray
  have hXorFit : xorBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
    have h1 : xorBA.size = 144 := by
      change kissatXorSelfProgBytes.toArray.size = 144
      rw [List.size_toArray, kissatXorSelfProgBytes_length]
    rw [h1, kissatFuelBA_size]; decide
  have hSatFit : satBA.size + kissatFuelBA.size + 8192 ≤ qbe3MaxBytes := by
    have h1 : satBA.size = 104 := by
      change kissatSatProgBytes.toArray.size = 104
      rw [List.size_toArray, kissatSatProgBytes_length]
    rw [h1, kissatFuelBA_size]; decide
  obtain ⟨rcX, hSiX⟩ := bvSolve_universal_alignedSlabIndep xorBA kissatFuelBA 8192
    (bvSolve_universal_qbe3WpSingleton xorBA kissatFuelBA 8192 hXorFit)
  obtain ⟨rcS, hSiS⟩ := bvSolve_universal_alignedSlabIndep satBA kissatFuelBA 8192
    (bvSolve_universal_qbe3WpSingleton satBA kissatFuelBA 8192 hSatFit)
  have hSatNe20 : rcS ≠ (20 : UInt64) := fun h20 => by
    subst h20
    have hWpS := bvSolve_universal_qbe3WpSingleton satBA kissatFuelBA 8192 hSatFit
    have hEval20 : evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" satBA kissatFuelBA
        8192 hWpS = 20 := evalNativeBinRc_eq_of_alignedSlabIndep hSiS hWpS
    exact kissatSatExpr_not_unsat
      (LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_parse
        satBA kissatFuelBA 8192 kissatSatExpr hWpS hEval20 kissatSatProgBytes_parse)
  have hPinExt := lkSfEnvPassesPins_kwPinSpecs_extract hPass8
  have hGoalEv : ∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "evalNativeBinRc") = some cinfo →
      ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
        khdHasPiSpineToConst 5 (lkStrName1 "UInt64") dv.toConstantVal.type := by
    intro ci hci
    rw [hPinExt.2.2.2] at hci; injection hci with hEq; subst hEq
    exact ⟨_, rfl, rfl, rfl⟩
  have hGoalU64 : ∀ cinfo, lkenvKissatStrLit.find? (lkStrName1 "UInt64") = some cinfo →
      cinfo.toConstantVal.levelParams = [] ∧
      ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false := by
    intro ci hci
    rw [hPinExt.1] at hci; injection hci with hEq; subst hEq
    exact ⟨rfl, .succ .zero, rfl, rfl⟩
  have hNeName : ∀ {s1 s2 : String}, s1 ≠ s2 → lkStrName1 s1 ≠ lkStrName1 s2 :=
    fun hne heq => by
      simp only [lkStrName1] at heq; injection heq with _ hbs
      exact hne (String.toUTF8_toList_inj hbs)
  have hNeName12 : ∀ {s1 s2 s3 : String},
      lkStrName1 s1 ≠ .str (.str .anonymous s2.toUTF8.toList) s3.toUTF8.toList :=
    fun heq => by simp only [lkStrName1] at heq; cases heq
  exact ⟨⟨budSub8, bud8, hwf8, hTr8, hPass8, hRecs8, htrU, hTyU, hDef20, hLk20, hBridge,
      fun H' res => (obstruct_liveNb5Hit_untyped_not_mvKissatCic hTr8 (H' := H') (res := res)
        (v := fun _ => 0) (lps := []) (Δ := .empty)
        (symIdx := trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)).2⟩,
    ⟨kissatXorSelfProgBytes_parse, kissatXorSelfExpr_unsat, by decide, by decide,
      ⟨rcX, hSiX, fun _ => kissatXorSelfExpr_unsat⟩⟩,
    ⟨by decide, by decide,
      ⟨by decide, rfl, hNeName (by decide), hNeName12, hNeName12, hGoalEv, hGoalU64⟩,
      bvSolve_kissatUnsat_evalNativeBinRc_20, bvSolve_kissatUnsat_alignedSlabIndep_20⟩,
    ⟨kissatSatProgBytes_parse, kissatSatExpr_not_unsat, ⟨rcS, hSiS, hSatNe20⟩⟩,
    v2_accel_hits_1_wp_witness⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2KissatToCic_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2KissatToCic_archFree_zero_hyp_witness must have 0 binders!"
  Lean.logInfo "UnivV2LiveKissatToCicDefEq OK: 0-hyp (raw & whnf isForall = false) verified!"

#assert_std3 v2KissatToCic_tcIsDefEq_compiled_sound
#assert_std3 v2KissatToCic_tcIsDefEq_noCicHyp_compiled_sound
#assert_std3 v2KissatToCic_adIsDefEq_compiled_sound
#assert_std3 v2KissatToCic_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicDefEq
