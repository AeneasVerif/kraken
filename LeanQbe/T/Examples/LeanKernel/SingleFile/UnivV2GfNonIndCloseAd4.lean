/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Shard 1b: Fused 4-Adapter Soundness Bridge
(`SingleFile/UnivV2GfNonIndCloseAd4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Fuses `UnivV2GfNonIndClosePack.gfNi_mv_tc4_safe_pin` (real-driver LIVE Mode-V Kissat
`hooks = blk + 400#64 ≠ 0#64`, arbitrary stale `td.envVer`, arbitrary `cCap ≥ 40` / `oCap ≥ 56`,
UNMASKED `LkHeapLeOn`, exact `ed` pin) directly with compiled 4-adapter 19-rule `CastB` CIC
soundness (with RO-disjointness preservation `m1.inter ro.mem = ∅` across `lk_sf_v2_alloc_tc`,
pinned aligned Mode-V run frame `F_rest`, and existential post-`clearCaches` heap `H1`) via
`v2ObsCodeSpecAll Ψ_ad` + `v2Obs_liveHeapInv_expr_det`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.ProofsUpstreamBase
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding SpecMono lkCps lkCps_mono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec
  lkTwoZoneExt_dec_nonfree_step lkTwoZoneExt_dec_free_step lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (LkHeapNoDanglingH LkLiveObjAtH rcSupp rcAdd1 rcSupp_sub_add1
  rcAdd1_self_pos rc_le_add1)
open UnivTcWhnfDeepWpInstBase (lkRcAcc_drop_oom_safe lkRcAcc_dec_shared lkRcInv_weaken_R)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC sfTcNonRecDepth sfTcSound_kBudget_mono
  sfTcSound_steps_le_C lkTcFullRecMod_fns_sub_l2 lkTcFullRecEnv_le_semL2)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundTop (sfTcAll7CicIn)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcFullCicClose (lkTcFullCicH_ind)
open UnivTcFullCicSound (isDefEqCastB_wf)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelSoundL2Lift (sfV2CanonΓ1bOf sfV2TcCompiledLiftCore)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  lkTcClearErrExtCoreSpec sfV2AdBridge_tcInit_mono sfV2AdBridge_tcMem_to_region120)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2NonIndTcBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv kBudget

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndCloseAd4 leaked arch imports: {arch.toList}"

private theorem ad4_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem ad4_cell64_upd_disj {roMem m1 m2 : Mem 64} {a v1 v2 : BitVec 64}
    {R : Mem 64 → Prop} (hd : m1.inter roMem = ∅)
    (hm1 : (cell64 a v1 ⋆ R) m1) (hm2 : (cell64 a v2 ⋆ R) m2)
    (hDetR : ∀ mA mB, R mA → R mB → ∀ k, k ∈ mA → k ∈ mB) :
    m2.inter roMem = ∅ := by
  obtain ⟨mc1, mr1, hu1, _, hc1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨mc2, mr2, hu2, _, hc2, hr2⟩ := sep_iff.mp hm2
  apply ExtHashMap.ext_getElem?; intro k
  have hk0 := congrArg (·[k]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at hk0 ⊢
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr] at hk0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hkm2 => ?_
    have hkm1 : k ∈ m1 := by
      rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hkm2
      rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rcases hkm2 with hkc | hkr2
      · left
        have h1 : mc1 = (Int.toBytes 8 v1.toInt).At a := hc1.symm
        have h2 : mc2 = (Int.toBytes 8 v2.toInt).At a := hc2.symm
        rw [h2, mem_At_iff, Int.toBytes_length] at hkc
        rw [h1, mem_At_iff, Int.toBytes_length]; exact hkc
      · exact Or.inr (hDetR mr2 mr1 hr2 hr1 k hkr2)
    rw [ExtHashMap.getElem?_eq_some_getElem hkm1] at hk0; cases hk0
  · rw [ite_eq_right hkr]

private theorem ad4_cell64_upd_disj_eq {roMem m1 m2 mR : Mem 64} {a v1 v2 : BitVec 64}
    (hd : m1.inter roMem = ∅) (hm1 : (cell64 a v1 ⋆ Eq mR) m1) (hm2 : (cell64 a v2 ⋆ Eq mR) m2) :
    m2.inter roMem = ∅ :=
  ad4_cell64_upd_disj hd hm1 hm2 fun _ _ h1 h2 _ hk => h2 ▸ h1 ▸ hk

private theorem ad4_allocTc_roDisj_lift {roMem : Mem 64}
    {S_clr : Spec [i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hClrM : SpecMono S_clr) (hMalM : SpecMono S_mal) (hInM : SpecMono S_init)
    {ctx env safety : BitVec 64} {s32 : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hLctx : safety = 0#64) (hd : m.inter roMem = ∅)
    (h : lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec S_clr) S_mal S_init
      (ctx, env, safety, s32, ()) m Q (fun _ _ _ _ => False)) :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec roMem S_clr))
      (lkSfV2RoDisjSpec roMem S_mal) (lkSfV2RoDisjSpec roMem S_init)
      (ctx, env, safety, s32, ()) m (fun r m' => m'.inter roMem = ∅ ∧ Q r m')
      (fun _ _ _ _ => False) := by
  subst hLctx
  dsimp only [lkSfV2AllocTcSpec] at h ⊢
  simp only [↓reduceIte] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact ⟨hd, h⟩
  rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩; refine ⟨st, R0, hm0, ?_⟩
  by_cases hs : st = 0#64
  · rw [ite_eq_left hs] at hbr ⊢; exact ⟨hd, hbr⟩
  rw [ite_eq_right hs] at hbr ⊢
  have hAfterSync : ∀ m1, m1.inter roMem = ∅ →
      (∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        TypeChecker.EngineWpState.lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            TypeChecker.EngineWpState.lkCps S_init
              (raw, st, s32, UnivV2AccelTcSafeBase.lkSfV2ClampMrd mrd,
               UnivV2AccelTcSafeBase.lkSfV2ClampFuel fuel, hooks, ())
              (fun () m3 => Q (raw, ()) m3) m2) m1) →
      (∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec roMem S_mal) (rt, 120#64, ())
          (fun (raw, ()) m2 =>
            if raw = 0#64 then m2.inter roMem = ∅ ∧ Q (0#64, ()) m2
            else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
              (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
               cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
              TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec roMem S_init)
                (raw, st, s32, UnivV2AccelTcSafeBase.lkSfV2ClampMrd mrd,
                 UnivV2AccelTcSafeBase.lkSfV2ClampFuel fuel, hooks, ())
                (fun () m3 => m3.inter roMem = ∅ ∧ Q (raw, ()) m3) m2) m1) := by
    intro m1 hd1 ⟨rt, R1, hm1, hmal⟩
    refine ⟨rt, R1, hm1, hd1, hMalM _ _ _ _ _ _ hmal fun ⟨raw, ⟨⟩⟩ m2 h2 hd2 => ?_⟩
    dsimp only at h2 ⊢
    by_cases hr : raw = 0#64
    · rw [ite_eq_left hr] at h2 ⊢; exact ⟨hd2, h2⟩
    rw [ite_eq_right hr] at h2 ⊢
    rcases h2 with ⟨hooks, mrd, fuel, R2, hm2, hinit⟩
    refine ⟨hooks, mrd, fuel, R2, hm2, hd2, hInM _ _ _ _ _ _ hinit fun () m3 h3 hd3 => ⟨hd3, h3⟩⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfSyncCtxEnvSpec] at hbr ⊢
  rcases hbr with ⟨ce, cv, ev, Rs, hms, hsb⟩
  refine ⟨ce, cv, ev, Rs, hms, ?_⟩
  by_cases hne : ce ≠ env
  · rw [ite_eq_left hne] at hsb ⊢
    refine ⟨hd, hClrM _ _ _ _ _ _ hsb fun () m1 ⟨e1, v1, R1, hm1, hk1⟩ hd1 => ?_⟩
    obtain ⟨mC1, mRest1, hu1, hdC1, hC1, hRest1⟩ := sep_iff.mp (by fperm hm1 :
      ((cell64 (st + 16#64) e1 ⋆ cell64 (st + 208#64) v1) ⋆ R1) m1)
    have hm1Eq : (cell64 (st + 16#64) e1 ⋆ cell64 (st + 208#64) v1 ⋆ Eq mRest1) m1 := by
      have t := sep_iff.mpr ⟨mC1, mRest1, hu1, hdC1, hC1, rfl⟩; fperm t
    refine ⟨e1, v1, Eq mRest1, hm1Eq, fun m2 hm2 => ?_⟩
    obtain ⟨mA2, mB2, hu2, hd2, hA2, hB2⟩ := sep_iff.mp (by fperm hm2 :
      (cell64 (st + 16#64) env ⋆ (cell64 (st + 208#64) (lkSfMixEnvVer env ev) ⋆ Eq mRest1)) m2)
    obtain ⟨mA1, mB1, hu1', hd1', hA1, hB1⟩ := sep_iff.mp (by fperm hm1Eq :
      (cell64 (st + 16#64) e1 ⋆ (cell64 (st + 208#64) v1 ⋆ Eq mRest1)) m1)
    have hMid : (cell64 (st + 16#64) env ⋆ Eq mB1) (mA2.union mB1) := by
      have hdA : mA2.inter mB1 = ∅ := by
        apply ExtHashMap.ext_getElem?; intro k
        have h0 := congrArg (·[k]?) hd1'
        simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
          ExtHashMap.getElem?_empty] at h0 ⊢
        by_cases hkb : k ∈ mB1
        · rw [ite_eq_left hkb] at h0 ⊢
          refine ExtHashMap.getElem?_eq_none fun hka2 => ?_
          have hka1 : k ∈ mA1 := by
            have h1 : mA1 = (Int.toBytes 8 e1.toInt).At (st + 16#64) := hA1.symm
            have h2 : mA2 = (Int.toBytes 8 env.toInt).At (st + 16#64) := hA2.symm
            rw [h2, mem_At_iff, Int.toBytes_length] at hka2
            rw [h1, mem_At_iff, Int.toBytes_length]; exact hka2
          rw [ExtHashMap.getElem?_eq_some_getElem hka1] at h0; cases h0
        · rw [ite_eq_right hkb]
      exact sep_iff.mpr ⟨mA2, mB1, rfl, hdA, hA2, rfl⟩
    have hdMid : (mA2.union mB1).inter roMem = ∅ :=
      ad4_cell64_upd_disj_eq hd1 (sep_iff.mpr ⟨mA1, mB1, hu1', hd1', hA1, rfl⟩) hMid
    have hMid2 : (cell64 (st + 208#64) v1 ⋆ (cell64 (st + 16#64) env ⋆ Eq mRest1))
        (mA2.union mB1) := by
      have t := sep_mono_r (fun _ he => he ▸ hB1) hMid; fperm t
    have hd2Fin : m2.inter roMem = ∅ := by
      have hmA1 : (cell64 (st + 208#64) v1 ⋆ Eq (mA2.union mRest1)) (mA2.union mB1) := by
        obtain ⟨x1, x2, hux, hdx, hx1, hx2⟩ := sep_iff.mp hMid2
        obtain ⟨y1, y2, huy, _, hy1, hy2⟩ := sep_iff.mp hx2; subst hy2
        have hy1Eq : y1 = mA2 := hy1.symm.trans hA2
        subst hy1Eq; exact sep_iff.mpr ⟨x1, y1.union mRest1, huy ▸ hux, huy ▸ hdx, hx1, rfl⟩
      have hmA2 : (cell64 (st + 208#64) (lkSfMixEnvVer env ev) ⋆ Eq (mA2.union mRest1)) m2 := by
        have h1 : (cell64 (st + 208#64) (lkSfMixEnvVer env ev) ⋆
            (cell64 (st + 16#64) env ⋆ Eq mRest1)) m2 := by fperm hm2
        obtain ⟨x1, x2, hux, hdx, hx1, hx2⟩ := sep_iff.mp h1
        obtain ⟨y1, y2, huy, _, hy1, hy2⟩ := sep_iff.mp hx2; subst hy2
        have hy1Eq : y1 = mA2 := hy1.symm.trans hA2
        subst hy1Eq; exact sep_iff.mpr ⟨x1, y1.union mRest1, huy ▸ hux, huy ▸ hdx, hx1, rfl⟩
      exact ad4_cell64_upd_disj_eq hdMid hmA1 hmA2
    exact hAfterSync m2 hd2Fin (hk1 m2 (sep_mono_r (fun _ he => he ▸ hRest1)
      (by fperm hm2 : ((cell64 (st + 16#64) env ⋆ cell64 (st + 208#64) (lkSfMixEnvVer env ev)) ⋆
        Eq mRest1) m2)))
  · rw [ite_eq_right hne] at hsb ⊢
    by_cases hv : cv ≠ lkSfMixEnvVer env ev
    · rw [ite_eq_left hv] at hsb ⊢
      refine ⟨hd, hClrM _ _ _ _ _ _ hsb fun () m1 ⟨v1, R1, hm1, hk1⟩ hd1 => ?_⟩
      obtain ⟨mC1, mRest1, hu1, hdC1, hC1, hRest1⟩ := sep_iff.mp hm1
      have hm1Eq : (cell64 (st + 208#64) v1 ⋆ Eq mRest1) m1 :=
        sep_iff.mpr ⟨mC1, mRest1, hu1, hdC1, hC1, rfl⟩
      refine ⟨v1, Eq mRest1, hm1Eq, fun m2 hm2 => ?_⟩
      have hd2 := ad4_cell64_upd_disj_eq hd1 hm1Eq hm2
      exact hAfterSync m2 hd2 (hk1 m2 (sep_mono_r (fun _ he => he ▸ hRest1) hm2))
    · rw [ite_eq_right hv] at hsb ⊢; exact hAfterSync m hd hsb

private theorem ad4_disj_of_check {xs ys : List String}
    (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hb heq => by
  subst heq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hc := List.contains_iff_mem.mpr hb; rw [h1.2] at hc; cases hc

private theorem ad4_rtLive_all5Stage_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
     lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
    fun hf hm => by
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
      have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
        (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2)
      rw [hf] at h1; cases h1
  have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
      s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs =>
    let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
    hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  have h3ab := List.nodup_append.mpr
    ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, ad4_disj_of_check hD.1.2⟩
  have h23 := List.nodup_append.mpr
    ⟨listNodup_nodup hS.1.2, h3ab,
     fun a ha b hb => ad4_disj_of_check hD.1.1.2 a (hSub2 a ha) b hb⟩
  have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
    ad4_disj_of_check hD.1.1.1.2 a ha b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h2 | h3a | h3b
      · exact Or.inl (Or.inl (hSub2 b h2))
      · exact Or.inl (Or.inr h3a)
      · exact Or.inr h3b)⟩
  have hL {xs ys : List String}
      (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
      {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
    have h1 := List.all_eq_true.mp h a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
  have hAll := List.nodup_append.mpr ⟨lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
    subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
    · exact hNotLive (hL hD.1.1.1.2 h1b) ha
    · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
    · exact hNotLive (hL hD.1.2 h3a) ha
    · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
  simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll

private theorem ad4_deps_rtLive {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    Sf5StageCanonDeps lkSfRtLiveMod L2PlainMod L2Mod semL2Plain semL2 := by
  rcases deps with ⟨_, h2p, h2, _, hm1, hx1, hm2, hx2⟩
  exact ⟨lkSfRtLive_fns_wf, h2p, h2, by rw [h2]; exact ad4_rtLive_all5Stage_nodup,
    hm1, hx1, hm2, hx2⟩

private theorem ad4_clearCaches_mono : SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e f g => himp _ _ (hQ H' td' m' a b c d e f g)⟩

private theorem ad4_mTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem ad4_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact ad4_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem ad4_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact ad4_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs

private theorem ad4_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γ xs m Q1 X1 Q2 X2, lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkTcCoreStepEnv Γ fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (fun xs m Q _ =>
      lkTcFullRecBelow Γext K fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
  intro xs m Q1 Q2 _ _ h himp
  obtain ⟨j, hj, hrec⟩ := (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mp h
  refine (lkTcFullRecBelow_iff Γext K _ _ _ _ _ _ _).mpr ⟨j, hj, ?_⟩
  cases j with
  | zero => exact hrec.elim
  | succ _ =>
    exact lkTcFullRecEnv_core_intro hcore
      (hspec _ xs m Q1 _ Q2 _ ((lkTcFullStepEnv_core hcore).mp hrec) himp)

private theorem ad4_budget_k_le_M0_fl128 {minFloor stepCost maxB j : Nat}
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hj : j < kBudget 0 128 6 0 + 1) :
    minFloor + (sfTcNonRecDepth + j) * stepCost ≤ maxB := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have h2 : (sfTcNonRecDepth + j) * stepCost ≤ 26 * 129 * stepCost :=
    Nat.mul_le_mul_right stepCost ((show sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 from rfl) ▸ h1)
  omega

private theorem ad4_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem ad4_tcAll7_of_lower {Frame : Type} {bud env oc lkenv v okV rt pool st tc invH}
    {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv Ψ)) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV tc invH 128 Γrec := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hMem : ∀ {fn : Fn}, fn ∈ lkTcCoreRecFns → fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs},
      fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) (kBudget 0 k rk 0) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) →
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) (kBudget 0 128 6 0 + 1) fn.name fn.as fn.rs xs m Q
        (fun _ _ _ _ => False) := by
    intro fn rk k xs m Q _ hrk hk hrec
    refine (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ) _ _ _ _ _ _ _ _).mpr
      ⟨kBudget 0 k rk 0, ?_, hrec⟩
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
  refine ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
        hLift (fn := lk_tc_is_def_eq)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
            fun _ H' _ hbr hm' h =>
              ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
      fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
      fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
        let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx x' (.sort u')
        ⟨hLift (fn := lk_tc_ensure_sort_core) (rk := 4)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) hk
          (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
            fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
              let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
              ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
         hLift (fn := lk_tc_ensure_sort) (rk := 5)
          (hMem (by dsimp only [lkTcCoreRecFns]
                    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
          (by decide) (Nat.le_refl 128) (by
            have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' =>
              ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧ (ok = true → P H' r))
              hk hv hm hfp hSe hSs hd hBw heT
              fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
                let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
                ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
            have hpos := kBudget_pos 0 128 5 0
            rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
            refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
              (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)) ?_
            dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
            have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
              have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk
              unfold kBudget at hm1 ⊢; omega
            exact fullWrapExpEH hs hLe lean__tc_ensure_sort
              (hMem (by dsimp only [lkTcCoreRecFns]
                        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
              _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
      fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop)
        (hMem (by dsimp only [lkTcCoreRecFns]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
        (by decide) hk
        (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
          fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

private theorem ad4_4adapters_cic_roDisj
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
    let S_al := lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem v2TcClearCachesSpec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
    let S_fr := lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) K g a b xs m Q (fun _ _ _ _ => False)
    ΓAd.Has "lk_sf_v2_ad_check" (lkSfAdExprCbSpec S_al (Γrec "lk_tc_check" t3 t1) S_fr 13#32) ∧
    ΓAd.Has "lk_sf_v2_ad_ensure_sort"
      (lkSfAdExprCbSpec S_al (Γrec "lk_tc_ensure_sort" t3 t1) S_fr 7#32) ∧
    ΓAd.Has "lk_sf_v2_ad_is_prop" (lkSfAdIsPropSpec S_al (Γrec "lk_tc_is_prop" t2 [i32]) S_fr) ∧
    ΓAd.Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec S_al (Γrec "lk_tc_is_def_eq" t3 [i32]) S_fr) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have h1step : minFloor + stepCost ≤ maxB := by
    have h1 : 1 * stepCost ≤ 26 * 129 * stepCost := Nat.mul_le_mul_right stepCost (by decide)
    omega
  have h2step : minFloor + 2 * stepCost ≤ maxB := by
    have h2 : 2 * stepCost ≤ 26 * 129 * stepCost := Nat.mul_le_mul_right stepCost (by decide)
    omega
  have hLife := sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b h2step
  have hClr : Γ2.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec := fun xs m Q _ hs => by
    dsimp only [Γ2, extendSemEnv]
    have hMemClr : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
      List.contains_iff_mem.mp (by t_kernel_rfl)
    rw [ite_eq_left hMemClr]
    exact sfL2_has_tc_state_clear_caches_v2 api (ad4_sfCanonΓL1_le_Γ1b ro Ψ1b)
      lkSfRtLiveMod_fns_nodup h1step xs m Q _ hs
  have hClrRo : Γ2.Has "lk_tc_state_clear_caches" (lkSfV2RoDisjSpec ro.mem v2TcClearCachesSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hClr
  have hMalRo : Γ2.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.1
  have hInitRo : Γ2.Has "lk_tc_init" (lkSfV2RoDisjSpec ro.mem lkTcInitSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.2.2.2.1
  have hDepsRt := ad4_deps_rtLive deps
  have hCore := sfV2TcCompiledLiftCore hDepsRt api hL2Sub Ψ1b ro (fun _ _ _ _ _ _ _ h => h)
    hΨtcM hΨ1bLe
  have hΓ1bEq : sfV2CanonΓ1bOf lkSfRtLiveMod Ψ1b ro = Γ1b := rfl
  have hL2Has : ∀ {fn : Fn}, fn ∈ lkTcFullRecMod.fns →
      Γ2.Has fn.name
        (fun xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
          fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) := by
    intro fn hfn xs m Q _ hbelow
    obtain ⟨j, hj, hrec⟩ :=
      (lkTcFullRecBelow_iff (sfTcCompiledExtEnv Ψ_tc) _ _ _ _ _ _ _ _).mp hbelow
    have hBj := ad4_budget_k_le_M0_fl128 hB hj
    have hBj' : minFloor + sfTcNonRecDepth * stepCost + j * stepCost ≤ maxB := by
      rw [Nat.add_mul] at hBj; omega
    have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ y m0 P E,
        sfTcCompiledExtEnv Ψ_tc ex.name ex.as ex.rs y m0 P E →
        semAt Γ1b (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs y m0 P E :=
      fun ex hex y m0 P E h =>
        hΓ1bEq ▸ (hCore.2.1 (by omega)).2 ex hex y m0 P E E h
    dsimp only [Γ2, extendSemEnv]
    rw [ite_eq_left (List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 fn hfn))]
    exact lkTcFullRecEnv_le_semL2 api (Nat.le_add_right _ _) hExt hBj' hfn hrec
  have hMem : ∀ {fn : Fn}, fn ∈ lkTcCoreRecFns → fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core
  have hInChk : lk_tc_check ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hInEs : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hInIp : lk_tc_is_prop ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hInDeq : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  refine ⟨sfV2AdTcEnv_has_ad_check ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem ad4_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_check) hInChk
        fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_check) (hMem hInChk)),
    sfV2AdTcEnv_has_ad_ensure_sort ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem ad4_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort) hInEs
        fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_ensure_sort) (hMem hInEs)),
    sfV2AdTcEnv_has_ad_is_prop ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem ad4_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop) hInIp
        fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_prop) (hMem hInIp)),
    sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem ad4_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq) hInDeq
        fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_def_eq) (hMem hInDeq))⟩

private theorem ad4_envData_ver {H : LkHeapMap} {ext : AllocMap} {envPtr : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envPtr mE) :
    ∃ Rv, (cell64 (envPtr + 40#64) ed.ver ⋆ Rv) mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact ⟨_, by fperm hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm; exact ⟨_, by fperm hm.2.2⟩

private theorem ad4_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine ad4_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem ad4_run_split_for_cic
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    ∃ mH : Mem 64,
      HookInv (H, ext) hBag mH ∧
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))) ∧
      let F_rest : Mem 64 → Prop :=
        ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨_, hCtxNe, _, hOps48, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  refine ⟨mH, hHk, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv, ?_, ?_, ?_⟩
  · intro q c hqc mx hmx
    rcases hSp q c hqc with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact ad4_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_mem_base hT
    · exact ad4_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ hE => dl_env_mem_base hE
    · exact ad4_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
        fun _ hE => ad4_envData_mem_es hes hE
    · exact ad4_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_cacheBufs_mem hTc.1 hBuf hT
    · exact ad4_sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hInH
    · exact ad4_sep_mem_of_left (by fperm hmx :
        (lkSfCtxMem q stRaw hooks 64#64 128#64 le 0#32 ⋆ _) mx)
        fun _ hC => by unfold lkSfCtxMem at hC
                       exact ad4_sep_mem_of_left (by fperm hC : (cell64 q stRaw ⋆ _) _)
                         fun _ hc => dl_cell64_base hc
    · exact ad4_sep_mem_of_left (by fperm hmx : (cell64 q pChk ⋆ _) mx)
        fun _ hc => dl_cell64_base hc
    · exact ad4_sep_mem_of_left (by fperm hmx : (F_out ⋆ _) mx) hInF
  · intro mF hmF
    obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp (by fperm hmF : (ed.mem (H, ext) envRaw ⋆ _) mF)
    obtain ⟨Rv, hRv⟩ := ad4_envData_ver hE
    have hAll : ((cell64 (envRaw + 40#64) ed.ver ⋆ Rv) ⋆ Eq mR) mF :=
      sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
    exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩
  · unfold lkAddDeclTcOpsMem at hm; fperm hm

private theorem ad4_run_liveHeapInv
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m) :
    LkLiveHeapInv rt H m ∧ LkHeapNoDanglingH H ∧
    ∃ F, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m := by
  rcases hRun with ⟨_, _, _, _, _, _, hInv, _, _, _, hm⟩
  exact ⟨lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1, hInv.1.2.1, _, by fperm hm⟩

/-! ## 1b. Same-Memory `MultiHeapInv` Determinism & Zero-`r` `freeTc` Sub-Heap Bridge -/

private theorem ad4_bytes_single_eq_cell (a : BitVec 64) (u : UInt8) :
    bytes a [u] = cell (t := i8) a u.toBitVec := by
  rw [LeanQbe.T.FC.cell_i8_eq_bytes]; congr 1
  show [u] = Int.toBytes 1 (BitVec.setWidth 8 u.toBitVec).toInt
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h u.toBitVec]; congr 1; cases u with | ofBitVec b => exact congrArg UInt8.ofBitVec (by simp)

private theorem ad4_sameMem_bytes_det :
    ∀ {a : BitVec 64} {b1 b2 : List UInt8} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      b1.length = b2.length → b1.length ≤ 2 ^ 64 →
      (bytes a b1 ⋆ R1) m → (bytes a b2 ⋆ R2) m → b1 = b2
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | a, x :: xs, y :: ys, R1, R2, m, hl, hfit, h1, h2 => by
    have hsp1 : bytes a (x :: xs) = (bytes a [x] ⋆ bytes (a + 1#64) xs) :=
      Mem.At_append_sep [x] xs a (by simp at hfit ⊢; omega)
    have hsp2 : bytes a (y :: ys) = (bytes a [y] ⋆ bytes (a + 1#64) ys) :=
      Mem.At_append_sep [y] ys a (by simp at hl hfit ⊢; omega)
    rw [hsp1, ad4_bytes_single_eq_cell] at h1
    rw [hsp2, ad4_bytes_single_eq_cell] at h2
    have hbv : x.toBitVec = y.toBitVec := Option.some.inj
      ((loadVal_cell (t := i8) (by decide) (by fperm h1)).symm.trans
       (loadVal_cell (t := i8) (by decide) (by fperm h2)))
    have hx : x = y := UInt8.eq_of_toBitVec_eq hbv
    subst hx
    exact congrArg (x :: ·)
      (ad4_sameMem_bytes_det (Nat.succ.inj hl) (by simp at hfit; omega) (by fperm h1) (by fperm h2))

private theorem ad4_sameMem_array64_det :
    ∀ {a : BitVec 64} {l1 l2 : List (BitVec 64)} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      l1.length = l2.length → (array64 a l1 ⋆ R1) m → (array64 a l2 ⋆ R2) m → l1 = l2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | a, x :: xs, y :: ys, R1, R2, m, hl, h1, h2 => by
    simp only [array64] at h1 h2
    have hx : x = y := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    subst hx
    exact congrArg (x :: ·) (ad4_sameMem_array64_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem ad4_c0PageMeta_toBytes_inj {pm1 pm2 : C0PageMeta}
    (h : pm1.toBytes = pm2.toBytes) : pm1 = pm2 := by
  rcases pm1 with ⟨⟨l1, hl1⟩, np1, pp1, rp1, fc1, st1, sc1⟩
  rcases pm2 with ⟨⟨l2, hl2⟩, np2, pp2, rp2, fc2, st2, sc2⟩
  rcases l1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hl1
  rcases l2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hl2
  unfold C0PageMeta.toBytes c0ArrToBytes c0ScalarToBytes at h
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  have h8 : ∀ a b : BitVec 64, Int.toBytes 8 a.toInt = Int.toBytes 8 b.toInt → a = b := fun a b e =>
    by have := congrArg (fun s => BitVec.ofInt 64 (Int.ofBytes s)) e
       rwa [ofInt_ofBytes_toBytes_8, ofInt_ofBytes_toBytes_8] at this
  have h4 : ∀ a b : BitVec 32, Int.toBytes 4 a.toInt = Int.toBytes 4 b.toInt → a = b := fun a b e =>
    by have := congrArg (fun s => BitVec.ofInt 32 (Int.ofBytes s)) e
       rwa [ofInt_ofBytes_toBytes_4, ofInt_ofBytes_toBytes_4] at this
  have h2 : ∀ a b : BitVec 16, Int.toBytes 2 a.toInt = Int.toBytes 2 b.toInt → a = b := fun a b e =>
    by have := congrArg (fun s => BitVec.ofInt 16 (Int.ofBytes s)) e
       rwa [ofInt_ofBytes_toBytes_2, ofInt_ofBytes_toBytes_2] at this
  have h1 : ∀ a b : BitVec 8, Int.toBytes 1 a.toInt = Int.toBytes 1 b.toInt → a = b := fun a b e =>
    by have := congrArg (fun s => BitVec.ofInt 8 (Int.ofBytes s)) e
       rwa [ofInt_ofBytes_toBytes_1, ofInt_ofBytes_toBytes_1] at this
  obtain ⟨e0, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨e1, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨e2, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨e3, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨enp, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨epp, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨erp, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨efc, h⟩ := List.append_inj h (by simp [Int.toBytes_length])
  obtain ⟨est, esc⟩ := List.append_inj h (by simp [Int.toBytes_length])
  rw [h8 _ _ e0, h8 _ _ e1, h8 _ _ e2, h8 _ _ e3, h4 _ _ enp, h4 _ _ epp, h4 _ _ erp,
    h2 _ _ efc, h1 _ _ est, h1 _ _ esc]

private theorem ad4_sameMem_pageMetaArray_det :
    ∀ {a : BitVec 64} {p1 p2 : List C0PageMeta} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      p1.length = p2.length → (pageMetaArray a p1 ⋆ R1) m → (pageMetaArray a p2 ⋆ R2) m → p1 = p2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | a, x :: xs, y :: ys, R1, R2, m, hl, h1, h2 => by
    unfold pageMetaArray pageMetaCell at h1 h2
    have hxy := ad4_c0PageMeta_toBytes_inj (ad4_sameMem_bytes_det (b1 := x.toBytes)
      (b2 := y.toBytes) ((C0PageMeta.toBytes_length x).trans (C0PageMeta.toBytes_length y).symm)
      (by rw [C0PageMeta.toBytes_length x]; decide) (by fperm h1) (by fperm h2))
    subst hxy
    exact congrArg (x :: ·)
      (ad4_sameMem_pageMetaArray_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

private theorem ad4_allocHeapInv_live_det {h base : BitVec 64} {cap : Nat}
    {live1 live2 : AllocMap} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (AllocHeapInv h base cap live1 ⋆ F1) m)
    (h2 : (AllocHeapInv h base cap live2 ⋆ F2) m) : live1 = live2 := by
  obtain ⟨m1, mF1, hu1, hd1, ⟨st1, hwf1, rfl, hm1⟩, hF1⟩ := sep_iff.mp h1
  obtain ⟨m2, mF2, hu2, hd2, ⟨st2, hwf2, rfl, hm2⟩, hF2⟩ := sep_iff.mp h2
  have hm1' : (heapMem st1 ⋆ Eq mF1) m := sep_iff.mpr ⟨m1, mF1, hu1, hd1, hm1, rfl⟩
  have hm2' : (heapMem st2 ⋆ Eq mF2) m := sep_iff.mpr ⟨m2, mF2, hu2, hd2, hm2, rfl⟩
  have hl1 := hwf1.1.1; have hl2 := hwf2.1.1
  have hNumEq : st1.numPages = st2.numPages := hl1.2.2.2.2.2.2.2.1.trans hl2.2.2.2.2.2.2.2.1.symm
  have hMetaEq : st1.metaAddr = st2.metaAddr := by
    unfold HeapState.metaAddr; rw [hl1.2.2.2.2.2.2.2.2.2.2.1, hl2.2.2.2.2.2.2.2.2.2.2.1]
  have hDbEq : st1.dataBase = st2.dataBase := by
    unfold HeapState.dataBase
    rw [hl1.2.2.2.2.2.2.2.2.2.2.2.1, hl2.2.2.2.2.2.2.2.2.2.2.2.1, hNumEq]
  have hDeEq : st1.dataEnd = st2.dataEnd := by
    unfold HeapState.dataEnd
    rw [hl1.2.2.2.2.2.2.2.2.2.2.2.2.1, hl2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNumEq]
  have hLenEq : st1.pages.length = st2.pages.length := by
    rw [hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hNumEq]
  unfold heapMem at hm1' hm2'; rw [← hMetaEq] at hm2'
  have hPagesEq : st1.pages = st2.pages :=
    ad4_sameMem_pageMetaArray_det hLenEq (by fperm hm1') (by fperm hm2')
  funext p; unfold HeapState.liveAt; rw [hDbEq, hDeEq, hPagesEq]

private theorem ad4_regionsMem_live_det :
    ∀ {rs1 rs2 : List RegionEntry} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      rs1.length = rs2.length →
      (∀ i (hi1 : i < rs1.length) (hi2 : i < rs2.length),
        (rs1[i]'hi1).h = (rs2[i]'hi2).h ∧ (rs1[i]'hi1).base = (rs2[i]'hi2).base ∧
        (rs1[i]'hi1).cap = (rs2[i]'hi2).cap) →
      (regionsMem rs1 ⋆ R1) m → (regionsMem rs2 ⋆ R2) m → multiLive rs1 = multiLive rs2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | r1 :: t1, r2 :: t2, R1, R2, m, hl, hg, h1, h2 => by
    unfold regionsMem at h1 h2
    obtain ⟨hh, hb, hc⟩ := hg 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    change r1.h = r2.h at hh; change r1.base = r2.base at hb; change r1.cap = r2.cap at hc
    rw [← hh, ← hb, ← hc] at h2
    have hlv : r1.live = r2.live := ad4_allocHeapInv_live_det (by fperm h1) (by fperm h2)
    have htl := ad4_regionsMem_live_det (Nat.succ.inj hl)
      (fun i hi1 hi2 => hg (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      (by fperm h1) (by fperm h2)
    funext p; unfold multiLive; rw [hlv, htl]

private theorem ad4_multiHeapInv_live_det {rt : BitVec 64} {regs1 regs2 : List RegionEntry}
    {live1 live2 : AllocMap} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (MultiHeapInv rt regs1 live1 ⋆ F1) m)
    (h2 : (MultiHeapInv rt regs2 live2 ⋆ F2) m) : live1 = live2 := by
  obtain ⟨m1, mF1, hu1, hd1, ⟨st1, hwf1, rfl, rfl, hm1⟩, _⟩ := sep_iff.mp h1
  obtain ⟨m2, mF2, hu2, hd2, ⟨st2, hwf2, rfl, rfl, hm2⟩, _⟩ := sep_iff.mp h2
  have hm1' : (mheapMem rt st1 ⋆ Eq mF1) m := sep_iff.mpr ⟨m1, mF1, hu1, hd1, hm1, rfl⟩
  have hm2' : (mheapMem rt st2 ⋆ Eq mF2) m := sep_iff.mpr ⟨m2, mF2, hu2, hd2, hm2, rfl⟩
  unfold mheapMem at hm1' hm2'
  have hLenBv : BitVec.ofNat 64 st1.regs.length = BitVec.ofNat 64 st2.regs.length := Option.some.inj
    ((loadVal_cell64 (by fperm hm1')).symm.trans (loadVal_cell64 (by fperm hm2')))
  have hLen : st1.regs.length = st2.regs.length := by
    have := congrArg BitVec.toNat hLenBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have hb1 := hwf1.1; have hb2 := hwf2.1
    unfold mheapMaxRegions at hb1 hb2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
  have hH := ad4_sameMem_array64_det (hwf1.2.1.trans hwf2.2.1.symm) (by fperm hm1') (by fperm hm2')
  have hB := ad4_sameMem_array64_det (hwf1.2.2.1.trans hwf2.2.2.1.symm)
    (by fperm hm1') (by fperm hm2')
  have hE := ad4_sameMem_array64_det (hwf1.2.2.2.1.trans hwf2.2.2.2.1.symm)
    (by fperm hm1') (by fperm hm2')
  refine ad4_regionsMem_live_det hLen (fun i hi1 hi2 => ?_) (by fperm hm1') (by fperm hm2')
  have hg1 := hwf1.2.2.2.2.2.2.2 i hi1; have hg2 := hwf2.2.2.2.2.2.2.2 i hi2
  have hh : (st1.regs[i]'hi1).h = (st2.regs[i]'hi2).h := by
    rw [← hg1.2.1, ← hg2.2.1, hH]
  have hb : (st1.regs[i]'hi1).base = (st2.regs[i]'hi2).base := by
    rw [← hg1.2.2.1, ← hg2.2.2.1, hB]
  have he : (st1.regs[i]'hi1).base + BitVec.ofNat 64 (st1.regs[i]'hi1).cap =
      (st2.regs[i]'hi2).base + BitVec.ofNat 64 (st2.regs[i]'hi2).cap := by
    rw [← hg1.2.2.2, ← hg2.2.2.2, hE]
  have hc : (st1.regs[i]'hi1).cap = (st2.regs[i]'hi2).cap := by
    have h1n := hg1.1.2.2.2.1; have h2n := hg2.1.2.2.2.1
    have ht := congrArg BitVec.toNat he
    rw [hb, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    omega
  exact ⟨hh, hb, hc⟩

private theorem ad4_multiHeapInv_live_pos {rt p : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {c : Nat} {m : Mem 64}
    (h : MultiHeapInv rt regs live m) (hp : live p = some c) : 0 < c := by
  obtain ⟨st, _, rfl, rfl, hm⟩ := h
  have hgo : ∀ (rs : List RegionEntry),
      (∀ r ∈ rs, ∀ q k, r.live q = some k → 0 < k) → ∀ q k, multiLive rs q = some k → 0 < k := by
    intro rs hrs q k hq; induction rs with
    | nil => simp [multiLive, AllocMap.empty] at hq
    | cons r tl ih =>
      unfold multiLive at hq
      cases hrq : r.live q with
      | some v => rw [hrq] at hq; cases hq; exact hrs r List.mem_cons_self q k hrq
      | none => rw [hrq] at hq; exact ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) hq
  refine hgo st.regs (fun r hr q k hqk => ?_) p c hp
  have hEx : ∀ (rs : List RegionEntry) {R : Mem 64 → Prop} {mx : Mem 64},
      (regionsMem rs ⋆ R) mx → ∀ x ∈ rs, ∃ mx', AllocHeapInv x.h x.base x.cap x.live mx' := by
    intro rs; induction rs with
    | nil => intro _ _ _ _ hx; cases hx
    | cons a tl ih =>
      intro R mx hmx x hx; unfold regionsMem at hmx
      rcases List.mem_cons.mp hx with rfl | htl
      · obtain ⟨ma, _, _, _, ha, _⟩ :=
          sep_iff.mp (by fperm hmx : (AllocHeapInv x.h x.base x.cap x.live ⋆ _) mx)
        exact ⟨ma, ha⟩
      · exact ih (by fperm hmx) x htl
  obtain ⟨mR, _, _, _, hRegM, _⟩ :=
    sep_iff.mp (by unfold mheapMem at hm; fperm hm : (regionsMem st.regs ⋆ _) m)
  obtain ⟨_, ⟨stA, hwfA, hliveA, _⟩⟩ :=
    hEx st.regs (by simp only [sep_emp]; exact hRegM : (regionsMem st.regs ⋆ emp) mR) r hr
  rw [← hliveA] at hqk; unfold HeapState.liveAt at hqk
  split at hqk
  · dsimp only at hqk
    cases hpm : stA.pages[(q.toNat - stA.dataBase.toNat) >>> pageShift]? with
    | none => rw [hpm] at hqk; cases hqk
    | some pm =>
      rw [hpm] at hqk; dsimp only at hqk
      by_cases hL : pm.state = pageLarge ∧ ((q.toNat - stA.dataBase.toNat) &&& pageMask) = 0
      · rw [ite_eq_left hL] at hqk; cases hqk
        have hiP : ((q.toNat - stA.dataBase.toNat) >>> pageShift) < stA.pages.length :=
          (List.getElem?_eq_some_iff.mp hpm).1
        have hgd : stA.pages.getD ((q.toNat - stA.dataBase.toNat) >>> pageShift) default = pm := by
          rw [List.getD_eq_getElem?_getD, hpm]; rfl
        obtain ⟨ord, _, hrp, _⟩ := hwfA.2.2 _ hiP (by rw [hgd]; exact hL.1)
        rw [hgd] at hrp
        have hpos1 : 0 < 1 <<< ord := by
          rw [Nat.shiftLeft_eq]; exact Nat.mul_pos Nat.one_pos (Nat.two_pow_pos ord)
        unfold pageSize; omega
      · rw [ite_eq_right hL] at hqk
        by_cases hS : pm.state = pageSlab
        · rw [ite_eq_left hS] at hqk
          split at hqk
          · cases hqk
            match pm.sc_or_ord.toNat with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
            | 16 | 17 | 18 | 19 | 20 | 21 | 22 | _ + 23 => simp [slabStride]
          · cases hqk
        · rw [ite_eq_right hS] at hqk; cases hqk
  · cases hqk

private theorem ad4_lkAlgLe_dec_sub {M : Nat} {rt o : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
        o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
        o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) →
      LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, hrc, hRlive⟩
  have hR0live : ∀ p, rcSupp R p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R o p hp)
  have hLiveBack : ∀ {H' : LkHeapMap},
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
        o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
        o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) →
      ∀ p e, LiveExprIn H' p e → LiveExprIn H p e := fun hsub p e he =>
    liveExprIn_mono_on (S := fun _ => True)
      (fun q oq _ hoq => let ⟨o0, ho0, hp, ht, hot, hcs', _⟩ := hsub q oq hoq
        ⟨o0, ho0, hp.symm, ht.symm, hot.symm, hcs'.symm⟩) (fun _ _ _ _ => trivial) trivial he
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwf 0#64 eo ho).1 rfl)
        · rw [(hwf o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hFr hm (hskip.elim Or.inl (Or.inr ∘ Or.inl))
      fun m' hm' => ?_
    rw [hEq] at hm'
    exact hQ 0#32 H m' (fun _ o' h => ⟨o', h, rfl, rfl, rfl, rfl, rfl⟩)
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, lkRcInv_weaken_R (rc_le_add1 R o) hrc, hR0live⟩ hm'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · refine lkTwoZoneExt_dec_free_step hFr hm heo hlast
        (lkRcAcc_drop_oom_safe hwf hnd hacc heo hlast) fun H' m' hPost hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsub', hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      exact hQ 1#32 H' m' hsub'
        ⟨hwf', hnd', fun p e he => hmd p e (hLiveBack hsub' p e he),
         fun p o' a s d ls c hp' hpay =>
           let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay),
         fun p o' a s d ls c hp' hpay =>
           let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpzLe p o0 a s d ls c ho0 (hpe ▸ hpay),
         fun p o' hp' objs sc hpay =>
           let ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsub' p o' hp'
           hcse ▸ hcape ▸ hcs p o0 ho0 objs sc (hpe ▸ hpay),
         hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hsubD : ∀ p o', (H.decSharedAt o) p = some o' →
          ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧
            o'.hdr.other = o0.hdr.other ∧ o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := by
        intro p o' hp'
        unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'; dsimp only at hp'
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
          refine ⟨eo, heo, rfl, ?_, ?_, ?_, rfl⟩
          · unfold lkDecRc1; split; rfl; split <;> rfl
          · unfold lkDecRc1; split; rfl; split <;> rfl
          · unfold lkDecRc1; split; rfl; split <;> rfl
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
          exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' hsubD
        ⟨fun p o' hp' => let ⟨o0, ho0, _⟩ := hsubD p o' hp'; hwf p o0 ho0,
         fun q o' hq' c hc => let ⟨o0, ho0, hpe, _⟩ := hsubD q o' hq'
           hup c (hnd q o0 ho0 c (hpe ▸ hc)),
         fun p e he => hmd p e (hLiveBack hsubD p e he),
         fun p o' a s d ls c hp' h =>
           let ⟨o0, ho0, e, _⟩ := hsubD p o' hp'; hmpz p o0 a s d ls c ho0 (e ▸ h),
         fun p o' a s d ls c hp' h =>
           let ⟨o0, ho0, e, _⟩ := hsubD p o' hp'; hmpzLe p o0 a s d ls c ho0 (e ▸ h),
         fun p o' hp' os sc h =>
           let ⟨o0, ho0, e, _, _, ce, ke⟩ := hsubD p o' hp'; ce ▸ ke ▸ hcs p o0 ho0 os sc (e ▸ h),
         ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hR0live q hq)⟩ hm'

private theorem ad4_freeTc_step_zero_paySub
    {rt stRaw hooks tc outErr : BitVec 64} {errOut : BitVec 32} {H_tc : LkHeapMap}
    {m2 : Mem 64} {Q : Mem 64 → Prop}
    (htc0 : tc ≠ 0#64) (houtNe : outErr ≠ 0#64)
    (hFreePre : v2NonIndTcFreePreMem rt stRaw hooks tc outErr 0#64 H_tc m2)
    (hQ : ∀ (H_end : LkHeapMap) (ext0 : AllocMap) (F_end : Mem 64 → Prop) (m4 : Mem 64),
      (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆ F_end) m4 →
      LkLiveHeapInv rt H_end m4 →
      LkHeapWf H_tc →
      (∀ p o3, H_end p = some o3 → ∃ o0, H_tc p = some o0 ∧ o3.pay = o0.pay ∧
        o3.hdr.tag = o0.hdr.tag ∧ o3.hdr.other = o0.hdr.other ∧
        o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap) →
      (∀ p o0, H_tc p = some o0 → ext0 p = none ∧
        ∀ q oq lcap, H_tc q = some oq → oq.pay.mpzBuf? ≠ some (p, lcap)) →
      Q m4) :
    ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
      sfWriteOptU32 outErr errOut m2 fun m3 =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tc, ())
          (fun () m4 => Q m4) m3 := by
  rcases hFreePre with ⟨lh, ln, lp, lps, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err0,
    tcCap, ext0, R_keep, F_rest, h120, hfitTc, hextNone, hlhSc, hV2, hFr0, hm2⟩
  have hDisjPre : ∀ p o0, H_tc p = some o0 → ext0 p = none ∧
      ∀ q oq lcap, H_tc q = some oq → oq.pay.mpzBuf? ≠ some (p, lcap) := by
    obtain ⟨mZ, mRest, _, hdZ, ⟨_, hZone⟩, hRest⟩ := sep_iff.mp (by fperm hm2 :
      (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
       ((cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest) ⋆
        lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl te pad d1 d2 dn hooks natMax ⋆
        region (tc + 120#64) (tcCap - 120))) m2)
    obtain ⟨mC, _, huC, _, ⟨regs, live, rm, addrs, _, _, hndA, _, _, hdom, _, _, _, _, _, _, _, _,
      hObjWf, _, hcm⟩, _⟩ := sep_iff.mp hZone
    obtain ⟨_, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hcm : (MultiHeapInv rt regs live ⋆ _) mC)
    obtain ⟨_, _, _, _, hObjs, _⟩ := sep_iff.mp (by fperm hcm : (lkHeapObjsMem H_tc addrs ⋆ _) mC)
    intro p o0 h0
    have hpMem : p ∈ addrs := (hdom p).mp ⟨o0, h0⟩
    have hpInC : p ∈ mC := sep_mem_of_left (by fperm hcm : (lkHeapObjsMem H_tc addrs ⋆ _) mC)
      (fun _ hx => lkHeapObjsMem_mem_of_mem hndA hpMem h0 hx)
    have hpInZ : p ∈ mZ := by
      rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hpInC
    have hdisj : ∀ {a b : Mem 64} {q}, a.inter b = ∅ → q ∈ a → q ∈ b → False :=
      fun {a b q} h ha hb => by
        have h0 := congrArg (q ∈ ·) h
        simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.not_mem_empty] at h0
        exact h0.mp ⟨ha, hb⟩
    refine ⟨?_, fun q oq lcap hq hmpz => ?_⟩
    · cases hex : ext0 p with
      | none => rfl
      | some c =>
        have hInR : p ∈ mRest := sep_mem_of_left
          (by fperm hRest : ((cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest) ⋆ _) mRest)
          (fun _ hF => hFr0 p c hex _ hF)
        exact False.elim (hdisj hdZ hpInZ hInR)
    · have hne : p ≠ q := fun he => by
        subst he; exact ((hObjWf p oq (Or.inl hq)).2.2.2.2.2.2 _ _ hmpz).2.1 rfl
      have hpos : 0 < lcap := ad4_multiHeapInv_live_pos hMh
        ((hObjWf q oq (Or.inl hq)).2.2.2.2.2.2 p lcap hmpz).2.2
      rw [lkHeapObjsMem_split_mem H_tc hndA hpMem h0] at hObjs
      have hqMem' : q ∈ addrs.erase p :=
        (List.mem_erase_of_ne (Ne.symm hne)).mpr ((hdom q).mp ⟨oq, hq⟩)
      obtain ⟨mOp, mOtl, _, hdO, hOp, hOtl⟩ := sep_iff.mp hObjs
      exact hdisj hdO (sep_mem_of_left hOp (fun _ => cell64_mem_base))
        (lkHeapObjsMem_mem_mpzBuf_of_mem (hndA.erase p) hqMem' hq hmpz hpos hOtl)
  refine ⟨te, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
  dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
  refine ⟨err0, _, by fperm hm2, fun m3 hm3 => ?_⟩
  have hFr0W : LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) := by
    have h1 := v2_extFramed_cell32_upd (a := outErr) (v1 := err0) (v2 := errOut)
      (F := cell64 stRaw rt ⋆ F_rest) (fun q c hqc mx hmx => hFr0 q c hqc mx (by fperm hmx))
    exact fun q c hqc mx hmx => h1 q c hqc mx (by fperm hmx)
  dsimp only [lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htc0]
  refine ⟨stRaw, rt, _, by unfold lkTypeCheckerMem at hm3; fperm hm3, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
  refine ⟨stRaw, rt, te, pad, d1, d2, dn, _, by unfold lkTypeCheckerMem at hm3; fperm hm3,
    fun m3a hm3a => ?_⟩
  let F_tcClr : Mem 64 → Prop :=
    lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl 0#32 pad 0#64 0#64 0#64 hooks natMax ⋆
    region (tc + 120#64) (tcCap - 120) ⋆
    cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest
  have hm3a' : (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m3a :=
    by dsimp only [F_tcClr]; unfold lkTypeCheckerMem; fperm hm3a
  have hFr1 : LkExtFramed (ext0.insert tc tcCap) F_tcClr := by
    intro q c hqc mx hmx
    by_cases hqt : q = tc
    · subst hqt
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        (lkTypeCheckerMem q stRaw lh ln lp ds er lps rd mrd fl 0#32 pad 0#64 0#64 0#64 hooks
          natMax ⋆ _) mx)
        fun _ hTcM => region_mem_base (by decide) (sfV2AdBridge_tcMem_to_region120 hTcM)
    · rw [AllocMap.insert_ne _ hqt] at hqc
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        ((cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) ⋆ _) mx)
        fun _ hR => hFr0W q c hqc _ hR
  have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
      (K0 : Mem 64 → Prop),
      LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m0 →
      (∀ H1 m1,
        (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay ∧
          o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
          o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) →
        LkAlgHeapInvLe 0 H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m1 → K0 m1) →
      (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 hSt0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
        funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
      exact ad4_lkAlgLe_dec_sub hFr1 (hEqR ▸ hSt0) hm0 fun _ H1 m1 hsub hSt1 hm1 =>
        hk0 H1 m1 hsub hSt1 hm1
    · rw [ite_eq_right hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
        funext p; simp [hx]
      exact hk0 H0 m0 (fun _ o' h => ⟨o', h, rfl, rfl, rfl, rfl, rfl⟩) (hEqR ▸ hSt0) hm0
  let R_base : BitVec 64 → Nat := bagAdd (v2BagOfOptPtr 0#64) R_keep
  have hAlg0 : LkAlgHeapInvLe 0 H_tc (fun p =>
      ((R_base p + (if dn ≠ 0#64 ∧ p = dn then 1 else 0)) +
        (if d2 ≠ 0#64 ∧ p = d2 then 1 else 0)) +
      (if d1 ≠ 0#64 ∧ p = d1 then 1 else 0)) := by
    refine (v2HeapInv_weaken (fun p => ?_) hV2).1
    dsimp only [R_base, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty]
    have hOpt : ∀ (x : BitVec 64),
        (if x ≠ 0#64 ∧ p = x then 1 else 0) =
          (if x = 0#64 then bagEmpty else bagSingle x) p := fun x => by
      by_cases hx : x = 0#64 <;> by_cases hpx : p = x <;> simp [hx, hpx, bagEmpty, bagSingle]
    rw [hOpt dn, hOpt d2, hOpt d1]; omega
  refine hDecOpt d1 H_tc _ m3a _ hAlg0 hm3a' fun H1 m3b hsub1 hAlg1 hm3b => ?_
  refine hDecOpt d2 H1 _ m3b _ hAlg1 hm3b fun H2 m3c hsub2 hAlg2 hm3c => ?_
  refine hDecOpt dn H2 R_base m3c _ hAlg2 hm3c fun H3 m3d hsub3 hAlg3 hm3d => ?_
  have hSub03 : ∀ p o3, H3 p = some o3 → ∃ o0, H_tc p = some o0 ∧ o3.pay = o0.pay ∧
      o3.hdr.tag = o0.hdr.tag ∧ o3.hdr.other = o0.hdr.other ∧
      o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap := fun p o3 h3 =>
    let ⟨o2, h2, p23, t23, o23, c23, k23⟩ := hsub3 p o3 h3
    let ⟨o1, h1, p12, t12, o12, c12, k12⟩ := hsub2 p o2 h2
    let ⟨o0, h0, p01, t01, o01, c01, k01⟩ := hsub1 p o1 h1
    ⟨o0, h0, p23.trans (p12.trans p01), t23.trans (t12.trans t01),
     o23.trans (o12.trans o01), c23.trans (c12.trans c01), k23.trans (k12.trans k01)⟩
  refine ⟨stRaw, rt, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d, ?_⟩
  dsimp only [lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
  refine ⟨lh, ln, lp, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d,
    fun m3e hm3e => ?_⟩
  refine Or.inr ?_
  dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hlhSc]
  refine ⟨lps, hooks, _, by fperm hm3e, fun m3f hm3f => ?_⟩
  have hRegCap : (region tc tcCap ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m3f := by
    have hTcM : (lkTypeCheckerMem tc stRaw 1#64 0#64 lp ds er 0#64 rd mrd fl 0#32 pad
        0#64 0#64 0#64 0#64 natMax ⋆ (region (tc + 120#64) (tcCap - 120) ⋆
         LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest)) m3f := by
      unfold lkTypeCheckerMem; fperm hm3f
    have h1 : ((region tc 120 ⋆ region (tc + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest)) m3f := by
      have t := sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) hTcM; fperm t
    rw [region_merge_eq (a := tc) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
      (by omega) (by omega)] at h1; fperm h1
  have hEraseEq : (ext0.insert tc tcCap).erase tc = ext0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqt : q = tc
    · subst hqt; simp [hextNone]
    · simp [hqt]
  refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext0 tc tcCap)
    (hEraseEq.symm ▸ hFr0W) (by fperm hRegCap) fun m4 hm4 => ?_
  rw [hEraseEq] at hm4
  exact hQ H3 ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m4 (by fperm hm4)
    (lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hAlg3.2.2.2.2.2.1) hV2.1.1 hSub03 hDisjPre

private theorem ad4_sameMem_children_eq {p : BitVec 64} {o1 o2 : LkHeapObj}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : o1.pay.Wf o1.hdr o1.cap) (hwf2 : o2.pay.Wf o2.hdr o2.cap)
    (h1 : (o1.atPtr p ⋆ R1) m) (h2 : (o2.atPtr p ⋆ R2) m) :
    o1.pay.children = o2.pay.children := by
  unfold LkHeapObj.atPtr at h1 h2
  have hHdr : o1.hdr = o2.hdr := upHdrAt_det ⟨_, by fperm h1⟩ ⟨_, by fperm h2⟩
  have hTagN : o1.hdr.tag.toNat = o2.hdr.tag.toNat := congrArg (fun x => x.tag.toNat) hHdr
  have hOth : o1.hdr.other = o2.hdr.other := congrArg LeanObjHdr.other hHdr
  have hc64 : ∀ {a v1 v2} {Ra Rb : Mem 64 → Prop},
      (cell64 a v1 ⋆ Ra) m → (cell64 a v2 ⋆ Rb) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  cases hp1 : o1.pay <;> cases hp2 : o2.pay <;>
    simp only [hp1, hp2, LkObjPayload.Wf, LkObjPayload.atPtr, LkObjPayload.children,
      lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
      lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2 h1 h2 ⊢
  all_goals try omega
  all_goals try rfl
  · exact ad4_sameMem_array64_det (by rw [← hwf1.2.1, ← hwf2.2.1, hOth]) (by fperm h1)
      (by fperm h2)
  · rename_i fp1 ar1 nf1 pd1 os1 fp2 ar2 nf2 pd2 os2
    have hnf : nf1 = nf2 := Option.some.inj
      ((loadVal_cell (t := i16) (by decide)
          (by fperm h1 : (cell (t := i16) (p + 18#64) nf1 ⋆ _) m)).symm.trans
       (loadVal_cell (t := i16) (by decide)
          (by fperm h2 : (cell (t := i16) (p + 18#64) nf2 ⋆ _) m)))
    exact ad4_sameMem_array64_det (by rw [← hwf1.2.1, ← hwf2.2.1, hnf]) (by fperm h1)
      (by fperm h2)
  · rename_i ac1 es1 ac2 es2
    have hln : BitVec.ofNat 64 es1.length = BitVec.ofNat 64 es2.length :=
      hc64 (by fperm h1 : (cell64 (p + 8#64) _ ⋆ _) m)
        (by fperm h2 : (cell64 (p + 8#64) _ ⋆ _) m)
    have hle : es1.length = es2.length := by
      have ht := congrArg BitVec.toNat hln
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    exact ad4_sameMem_array64_det hle (by fperm h1) (by fperm h2)
  · rename_i v1 c1 v2 c2
    rw [hc64 (by fperm h1 : (cell64 (p + 8#64) v1 ⋆ _) m)
          (by fperm h2 : (cell64 (p + 8#64) v2 ⋆ _) m),
        hc64 (by fperm h1 : (cell64 (p + 16#64) c1 ⋆ _) m)
          (by fperm h2 : (cell64 (p + 16#64) c2 ⋆ _) m)]
  · rename_i v1 _ v2 _
    rw [hc64 (by fperm h1 : (cell64 (p + 8#64) v1 ⋆ _) m)
          (by fperm h2 : (cell64 (p + 8#64) v2 ⋆ _) m)]
  · rename_i v1 v2
    rw [hc64 (by fperm h1 : (cell64 (p + 8#64) v1 ⋆ _) m)
          (by fperm h2 : (cell64 (p + 8#64) v2 ⋆ _) m)]
  · rename_i v1 v2
    rw [hc64 (by fperm h1 : (cell64 (p + 8#64) v1 ⋆ _) m)
          (by fperm h2 : (cell64 (p + 8#64) v2 ⋆ _) m)]

private theorem ad4_liveExpr_dom {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o := by
  have hc : ∀ {t os ss}, LkTwoZoneCtor H LkPersistMap.empty p t os ss → ∃ o, H p = some o :=
    fun h => h.2.2.elim (fun ⟨o, ho, _⟩ => ⟨o, ho⟩) fun ⟨_, hp, _⟩ => nomatch hp
  cases e <;> first
    | (rcases he with ⟨_, h, _⟩; exact hc h)
    | (rcases he with ⟨_, _, h, _⟩; exact hc h)
    | (rcases he with ⟨_, _, _, h, _⟩; exact hc h)
    | (rcases he with ⟨_, _, _, _, h, _⟩; exact hc h)

private theorem ad4_expr_det_of_sub3 {rt r : BitVec 64} {H' H_tc H3 : LkHeapMap}
    {ext' ext0 : AllocMap} {F' F3 : Mem 64 → Prop} {m4 : Mem 64} {rE0' rE : LkExpr}
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ F') m4)
    (hInv' : LkLiveHeapInv rt H' m4) (hNd' : LkHeapNoDanglingH H')
    (hm3 : (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext0 ⋆ F3) m4)
    (hInv3 : LkLiveHeapInv rt H3 m4) (hWfTc : LkHeapWf H_tc)
    (hSub3 : ∀ p o3, H3 p = some o3 → ∃ o0, H_tc p = some o0 ∧ o3.pay = o0.pay ∧
      o3.hdr.tag = o0.hdr.tag ∧ o3.hdr.other = o0.hdr.other ∧
      o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap)
    (hDisjPre : ∀ p o0, H_tc p = some o0 → ext0 p = none ∧
      ∀ q oq lcap, H_tc q = some oq → oq.pay.mpzBuf? ≠ some (p, lcap))
    (hrE0' : LiveExprIn H' r rE0') (hrE : LiveExprIn H_tc r rE) : rE0' = rE := by
  obtain ⟨mZ', mF', hu', hd', ⟨_, hZone'⟩, _⟩ := sep_iff.mp hm'
  obtain ⟨mC', mP', huC', hdC', ⟨regs', live', rm', addrs', dsRest', dsCap', hndA', _, _, hdom',
    _, _, _, _, _, _, hDelPos', _, hObjWf', _, hcm'⟩, _⟩ := sep_iff.mp hZone'
  obtain ⟨mZ3, mF3, hu3, hd3, ⟨_, hZone3⟩, _⟩ := sep_iff.mp hm3
  obtain ⟨mC3, mP3, huC3, hdC3, ⟨regs3, live3, rm3, addrs3, dsRest3, dsCap3, hndA3, _, _, hdom3,
    _, _, _, _, _, _, hDelPos3, _, hObjWf3, hPart3, hcm3⟩, _⟩ := sep_iff.mp hZone3
  have hCm' : (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
      lkDelStackMem rm' [] dsRest' dsCap' ⋆ lkHeapObjsMem H' addrs' ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP' ⋆ Eq mF') m4 := by
    have h1 := sep_iff.mpr ⟨mZ', mF', hu', hd',
      sep_iff.mpr ⟨mC', mP', huC', hdC', hcm', rfl⟩, rfl⟩
    fperm h1
  have hCm3 : (MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆
      lkDelStackMem rm3 [] dsRest3 dsCap3 ⋆ lkHeapObjsMem H3 addrs3 ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP3 ⋆ Eq mF3) m4 := by
    have h1 := sep_iff.mpr ⟨mZ3, mF3, hu3, hd3,
      sep_iff.mpr ⟨mC3, mP3, huC3, hdC3, hcm3, rfl⟩, rfl⟩
    fperm h1
  have hLiveEq : live' = live3 := ad4_multiHeapInv_live_det (by fperm hCm') (by fperm hCm3)
  have hDelStkEq : rm'.delStack = rm3.delStack := by
    unfold lkRtMetaMem at hCm' hCm3
    exact Option.some.inj ((loadVal_cell64 (by fperm hCm')).symm.trans
      (loadVal_cell64 (by fperm hCm3)))
  have hDelCapBv : BitVec.ofNat 64 rm'.delCap = BitVec.ofNat 64 rm3.delCap := by
    unfold lkRtMetaMem at hCm' hCm3
    exact Option.some.inj ((loadVal_cell64 (by fperm hCm')).symm.trans
      (loadVal_cell64 (by fperm hCm3)))
  have hHas3 : ∀ p o' o0, H' p = some o' → H_tc p = some o0 →
      ∃ o3, H3 p = some o3 ∧ o3.pay = o0.pay ∧ o3.hdr.tag = o0.hdr.tag ∧
        o3.hdr.other = o0.hdr.other ∧ o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap := by
    intro p o' o0 hp' h0
    have hlv3 : ∃ c, live3 p = some c := ⟨o'.cap, hLiveEq ▸ (hObjWf' p o' (Or.inl hp')).2.2.2.2.1⟩
    rcases (hPart3 p).mp hlv3 with hpA3 | hpQ | ⟨hcap3, hstk3⟩ | ⟨c, hExt⟩ | ⟨q, oq, lcap, hq3, hm⟩
    · obtain ⟨o3, h3⟩ := (hdom3 p).mpr hpA3
      obtain ⟨o0', h0', hpe, hte, hoe, hce, hke⟩ := hSub3 p o3 h3
      rw [h0] at h0'; injection h0' with heq; subst heq
      exact ⟨o3, h3, hpe, hte, hoe, hce, hke⟩
    · cases hpQ
    · have hcap' : 0 < rm'.delCap := by
        have hlt3 : rm3.delCap < 2 ^ 64 := by
          have := (hDelPos3 hcap3).2.2.1; have := (hDelPos3 hcap3).2.2.2.1; omega
        by_cases hc0 : 0 < rm'.delCap
        · exact hc0
        · exfalso; have he0 : rm'.delCap = 0 := by omega
          rw [he0] at hDelCapBv
          have ht := congrArg BitVec.toNat hDelCapBv
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt3] at ht
          simp at ht; omega
      obtain ⟨mD', mO', _, hdDO, hD', hO'⟩ := sep_iff.mp (by fperm hCm' :
        (lkDelStackMem rm' [] dsRest' dsCap' ⋆
         (lkHeapObjsMem H' addrs' ⋆ MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP' ⋆ Eq mF')) m4)
      have hInD : p ∈ mD' := by
        rw [hstk3, ← hDelStkEq]
        exact lkDelStackMem_mem_base hcap' (hDelPos' hcap').2.2.2.2 hD'
      have hInO : p ∈ mO' := sep_mem_of_left (by fperm hO' : (lkHeapObjsMem H' addrs' ⋆ _) mO')
        (fun _ hx => lkHeapObjsMem_mem_of_mem hndA' ((hdom' p).mp ⟨o', hp'⟩) hp' hx)
      have hdisj : mD'.inter mO' = ∅ → p ∈ mD' → p ∈ mO' → False := fun h ha hb => by
        have h0 := congrArg (p ∈ ·) h
        simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.not_mem_empty] at h0
        exact h0.mp ⟨ha, hb⟩
      exact False.elim (hdisj hdDO hInD hInO)
    · rw [(hDisjPre p o0 h0).1] at hExt; cases hExt
    · rcases hq3 with hq3 | hqQ
      · obtain ⟨oq0, hq0, hpe, _⟩ := hSub3 q oq hq3
        exact False.elim ((hDisjPre p o0 h0).2 q oq0 lcap hq0 (hpe ▸ hm))
      · cases hqQ
  have hReachInH' : ∀ p, HeapReach H_tc (Eq r) p →
      (∃ o0, H_tc p = some o0) → ∃ o', H' p = some o' := by
    intro p hR; induction hR with
    | root h => subst h; intro _; exact ad4_liveExpr_dom hrE0'
    | step hRq hEdge ih =>
      rename_i q c; intro ⟨oc, hoc⟩
      have ⟨oq, hoq, hc⟩ : ∃ oq, H_tc q = some oq ∧ c ∈ oq.pay.children := by
        rcases hEdge with ⟨_, objs, _, hC, hm⟩ | ⟨elems, hA, hm⟩
        · exact hC.2.2.elim (fun ⟨e, he, _, _, hp⟩ => ⟨e, he, hp ▸ hm⟩)
            (fun ⟨_, h, _⟩ => nomatch h)
        · exact hA.2.2.elim (fun ⟨e, _, he, _, hp⟩ => ⟨e, he, hp ▸ hm⟩)
            (fun ⟨_, _, _, h, _⟩ => nomatch h)
      obtain ⟨oq', hoq'⟩ := ih ⟨oq, hoq⟩
      obtain ⟨oq3, hoq3, hpe, _⟩ := hHas3 q oq' oq hoq' hoq
      rw [lkHeapObjsMem_split_mem H' hndA' ((hdom' q).mp ⟨oq', hoq'⟩) hoq'] at hCm'
      rw [lkHeapObjsMem_split_mem H3 hndA3 ((hdom3 q).mp ⟨oq3, hoq3⟩) hoq3] at hCm3
      have ⟨_, hObj'⟩ : ∃ F, (oq'.atPtr q ⋆ F) m4 := ⟨_, by fperm hCm'⟩
      have ⟨_, hObj3⟩ : ∃ F, (oq3.atPtr q ⋆ F) m4 := ⟨_, by fperm hCm3⟩
      have hChEq : oq'.pay.children = oq.pay.children :=
        (ad4_sameMem_children_eq (hObjWf' q oq' (Or.inl hoq')).2.2.2.2.2.1
          (hObjWf3 q oq3 (Or.inl hoq3)).2.2.2.2.2.1 hObj' hObj3).trans (congrArg _ hpe)
      rcases hNd' q oq' hoq' c (hChEq ▸ hc) with rfl | hsc | ⟨oc', hoc'⟩
      · exact False.elim ((hWfTc 0#64 oc hoc).1 rfl)
      · rw [(hWfTc c oc hoc).2] at hsc; cases hsc
      · exact ⟨oc', hoc'⟩
  have hLeOn : LkHeapLeOn (HeapReach H_tc (Eq r)) H_tc H3 := by
    intro p o0 hRp h0
    obtain ⟨o', hp'⟩ := hReachInH' p hRp ⟨o0, h0⟩
    obtain ⟨o3, h3, hpe, hte, hoe, hce, _⟩ := hHas3 p o' o0 hp' h0
    exact ⟨o3, h3, hpe, hte, hoe, hce⟩
  have hrE3 : LiveExprIn H3 r rE :=
    liveExprIn_mono_on hLeOn (heapClosed_reach _ _) (TwoZoneReach.root rfl) hrE
  exact v2Obs_liveHeapInv_expr_det hInv' hInv3 hrE0' hrE3

private theorem ad4_allocTc_roDisj_step {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q_fail : Mem 64 → Prop} {Q_ok : BitVec 64 → Mem 64 → Prop}
    (hDisj : m.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hFail : ∀ m2, Q_fail m2)
    (hOk : ∀ (tc : BitVec 64) (mH m1 : Mem 64),
      tc ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → HookInv (H, ext) hBag mH → m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext
        (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆
         (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1 →
      Q_ok tc m1) :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem v2TcClearCachesSpec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
      (ctxRaw, envRaw, 0#64, 1#32, ()) m
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail else Q_ok tc m1)
      (fun _ _ _ _ => False) := by
  obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
    ad4_run_split_for_cic hRun
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  have hAlRaw := v2NonInd_allocTc_step (Q := fun (tc, ()) m1 =>
    if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail
    else v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext R_keep
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1)
    hCtxNe hStNe henvNe hTc hV2k hFr hEnvVer hmS
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1; exact ⟨errSlot, R, hCell, fun m2 _ => hFail m2⟩)
    (fun tc m1 htc0 hPost => by dsimp only; rw [ite_eq_right htc0]; exact hPost)
  have hAlRo := ad4_allocTc_roDisj_lift ad4_clearCaches_mono c0MheapMallocSpec_mono_d2
    sfV2AdBridge_tcInit_mono rfl hDisj hAlRaw
  refine UnivV2AccelTcSafeBase.lkSfV2AllocTcSpec_mono
    (lkSfSyncCtxEnvSpec_mono (lkSfV2RoDisjSpec_mono ro.mem ad4_clearCaches_mono))
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) _ _ _ _ _ _ hAlRo
    fun ⟨tc, ⟨⟩⟩ m1 ⟨hd1, h1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases htc0 : tc = 0#64
  · rw [ite_eq_left htc0] at h1 ⊢; exact h1
  · rw [ite_eq_right htc0] at h1 ⊢; exact hOk tc mH m1 htc0 hOps48 hHk hd1 h1

public section

/-- **Fused Adapter 1/4 (`lk_sf_v2_ad_check` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.1`) with compiled 19-rule `CastB` CIC soundness
(RO-disjointness-preserving `alloc_tc` + pinned Mode-V frame + existential post-`clearCaches` `H1`)
via `v2ObsCodeSpecAll Ψ_ad` + `v2Obs_liveHeapInv_expr_det`! -/
theorem gfNi_adCheck_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      UnivV2LoopInvAlignState.v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (fun q => 0 < rest q) lp)
    (hCohLvl : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hDisj : m.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ (rE : LkExpr) (e' ty' : VExpr),
        LiveExprIn H' r rE ∧ lkExprLC rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
        e'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          ∃ u : VLevel, u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
              (.sort u))) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) m' =>
      r ≠ 0#64 →
        ∃ (H_tc H_end : LkHeapMap) (ext0 : AllocMap) (F_end : Mem 64 → Prop)
          (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆ F_end) m' ∧
          LkLiveHeapInv rt H_end m' ∧ LkHeapWf H_tc ∧
          (∀ p o3, H_end p = some o3 → ∃ o0, H_tc p = some o0 ∧ o3.pay = o0.pay ∧
            o3.hdr.tag = o0.hdr.tag ∧ o3.hdr.other = o0.hdr.other ∧
            o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap) ∧
          (∀ p o0, H_tc p = some o0 → ext0 p = none ∧
            ∀ q oq lcap, H_tc q = some oq → oq.pay.mpzBuf? ≠ some (p, lcap)) ∧
          LiveExprIn H_tc r rE ∧ lkExprLC rE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort u)
  have hAd4 := ad4_4adapters_cic_roDisj deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hPresL2 hMonoL2 hB
  have hAll : ∀ i : ι, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.1 _ m _ _ ?_)
      dsimp only [lkSfAdExprCbSpec]
      refine ad4_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
        fun tc mH m1 htc0 hOps48 hHk hd1 h1 => ?_
      obtain ⟨H1, Fr, hle01, hInv1, hfp1⟩ := hEnterInv htc0 hlen hok hRun.2.2.2.2.1 hRef hQi hTl
        hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 h1
      have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
        dsimp only [rcSupp, R_keep, bagAdd]; omega
      have hReK : HeapReach H (rcSupp R_keep) e := heapReach_mono_roots hSub hRe
      have hRlpK : HeapReach H (rcSupp R_keep) lp := heapReach_mono_roots hSub hRlp
      have hSe1 : HeapReach H1 (rcSupp R_keep) e :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) e hReK
      have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hReK he
      have hlp1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach _ _) hRlpK hlp
      obtain ⟨hs, hdI, hdE'⟩ := hTriad v tc htc0
      have h7 := ad4_tcAll7_of_lower hmE hs hdI hdE'
      have hChk := h7.2.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) ⟨us, hlen, hok, rfl⟩
        hInv1 hfp1 hSe1 he1 hlp1 rfl (hCohLvl us hlen hok).2
      refine ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_check)
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
        (fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
        _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChk
        fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
      have hExit := hExitInv htc0 hlen hok hInv2
      rcases hExit with
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      let e0 := lkSfTcErrToAdErr te0
      let errOut := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
      have hStep := ad4_freeTc_step_zero_paySub (errOut := errOut)
        (Q := fun m4 => Qs (some ⟨us, hlen, hok⟩) (r, ()) m4) htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun H_end extE F_end m4 hm4E hInvEnd hWfTc hSub3 hDisjPre hr0 => by
          obtain ⟨_, rE, e', ty', u, hrE, hlcR, hcohR, _, htrE, htrR, hT, hBu, htyS⟩ := hPostR hr0
          exact ⟨H', H_end, extE, F_end, rE, e', ty', u, hm4E, hInvEnd, hWfTc, hSub3, hDisjPre,
            hrE, hlcR, hcohR, htrE, htrR, hT, hBu, htyS⟩
      obtain ⟨te1, R1, hTe1, hW1⟩ := hStep
      have hTeEq : te1 = te0 := Option.some.inj
        ((loadVal_cell (by decide) hTe1).symm.trans
          (loadVal_cell (by decide)
            (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
      subst hTeEq
      exact ⟨te1, R1, hTe1, hW1⟩
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨hInv', hNd', _, hmR'⟩ := ad4_run_liveHeapInv hRun'
  obtain ⟨rE0', hrE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_tc0, H_end0, extE0, F_end0, rE0, e', ty', _, hm4E0, hInvEnd0, hWfTc0, hSub30,
    hDisjPre0, hrE0, hlc0, _, htrE, htrR, hT0, _, hty0S⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hrEq0 : rE0' = rE0 := ad4_expr_det_of_sub3 hmR' hInv' hNd' hm4E0 hInvEnd0 hWfTc0 hSub30
    hDisjPre0 hrE0' hrE0
  subst hrEq0
  have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
  have huseE :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0).1
  have huseTy :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hty0S).1
  refine ⟨rE0', e', ty', hrE0', hlc0, htrE, htrR, hwfE, hwfTy, huseE, huseTy,
    fun us hlen hok => ?_⟩
  obtain ⟨H_tc1, H_end1, extE1, F_end1, rE1, e1', ty1', u1, hm4E1, hInvEnd1, hWfTc1, hSub31,
    hDisjPre1, hrE1, _, hcohR1, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hrEq1 : rE1 = rE0' := (ad4_expr_det_of_sub3 hmR' hInv' hNd' hm4E1 hInvEnd1 hWfTc1 hSub31
    hDisjPre1 hrE0' hrE1).symm
  subst hrEq1
  have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE
    ((hCohLvl us hlen hok).1.top e1' e' htrE1 htrE) hT1
  have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR
    (hcohR1.top ty1' ty' htrR1 htrR) hty1S
  exact ⟨hcohR1, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩

/-- **Fused Adapter 2/4 (`lk_sf_v2_ad_ensure_sort` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.1`) with compiled 19-rule `CastB` CIC
soundness (RO-disjointness-preserving `alloc_tc` + pinned Mode-V frame + post-`clearCaches` `H1`)!
-/
theorem gfNi_adEnsureSort_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      UnivV2LoopInvAlignState.v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (hse : LiveExprIn H se sE) (hRse : HeapReach H (fun q => 0 < rest q) se)
    (hoe : oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe)
    (hlcS : lkExprLC sE) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hAllS : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
      ∃ w : VLevel, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] sortE'
          (.sort w))
    (hDisj : m.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ (uE : LkLevel) (u' : VLevel),
        u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        ∀ us, us.length = lps.length → okVal us →
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) m' =>
      r ≠ 0#64 →
        ∃ (H_tc H_end : LkHeapMap) (ext0 : AllocMap) (F_end : Mem 64 → Prop)
          (uE : LkLevel) (u' : VLevel),
          (LkTwoZoneExtInv rt H_end LkPersistMap.empty ext0 ⋆ F_end) m' ∧
          LkLiveHeapInv rt H_end m' ∧ LkHeapWf H_tc ∧
          (∀ p o3, H_end p = some o3 → ∃ o0, H_tc p = some o0 ∧ o3.pay = o0.pay ∧
            o3.hdr.tag = o0.hdr.tag ∧ o3.hdr.other = o0.hdr.other ∧
            o3.hdr.csSz = o0.hdr.csSz ∧ o3.cap = o0.cap) ∧
          (∀ p o0, H_tc p = some o0 → ext0 p = none ∧
            ∀ q oq lcap, H_tc q = some oq → oq.pay.mpzBuf? ≠ some (p, lcap)) ∧
          u'.WF lps.length ∧
          LiveExprIn H_tc r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u')
  have hAd4 := ad4_4adapters_cic_roDisj deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hPresL2 hMonoL2 hB
  have hAll : ∀ i : ι, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, se, oe, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohS, hx, w, hBw, hsT⟩ := hAllS us hlen hok
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.1 _ m _ _ ?_)
      dsimp only [lkSfAdExprCbSpec]
      refine ad4_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
        fun tc mH m1 htc0 hOps48 hHk hd1 h1 => ?_
      obtain ⟨H1, Fr, hle01, hInv1, hfp1⟩ := hEnterInv htc0 hlen hok hRun.2.2.2.2.1 hRef hQi hTl
        hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 h1
      have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
        dsimp only [rcSupp, R_keep, bagAdd]; omega
      have hRseK : HeapReach H (rcSupp R_keep) se := heapReach_mono_roots hSub hRse
      have hSsp1 : HeapReach H1 (rcSupp R_keep) se :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) se hRseK
      have hSty1 : oe = 0#64 ∨ HeapReach H1 (rcSupp R_keep) oe :=
        hoe.imp id fun h => UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) oe (heapReach_mono_roots hSub h.2)
      have hse1 : LiveExprIn H1 se sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRseK hse
      obtain ⟨hs, hdI, hdE'⟩ := hTriad v tc htc0
      have h7 := ad4_tcAll7_of_lower hmE hs hdI hdE'
      have hEs := (h7.2.2.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) ⟨us, hlen, hok, rfl⟩
        hInv1 hfp1 hSsp1 hSty1 ⟨sE, hse1, hlcS, hcohS, htrS⟩ hBw hx hsT).2
      refine ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
        (fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
        _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hEs
        fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
      rcases hExitInv htc0 hlen hok hInv2 with
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      let e0 := lkSfTcErrToAdErr te0
      let errOut := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
      have hStep := ad4_freeTc_step_zero_paySub (errOut := errOut)
        (Q := fun m4 => Qs (some ⟨us, hlen, hok⟩) (r, ()) m4) htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun H_end extE F_end m4 hm4E hInvEnd hWfTc hSub3 hDisjPre hr0 => by
          obtain ⟨_, uE, u', hwfU, hduE, huL, hBu, hT⟩ := hPostR hr0
          exact ⟨H', H_end, extE, F_end, uE, u', hm4E, hInvEnd, hWfTc, hSub3, hDisjPre,
            hwfU, hduE, huL, hBu, hT⟩
      obtain ⟨te1, R1, hTe1, hW1⟩ := hStep
      have hTeEq : te1 = te0 := Option.some.inj
        ((loadVal_cell (by decide) hTe1).symm.trans
          (loadVal_cell (by decide)
            (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
      subst hTeEq
      exact ⟨te1, R1, hTe1, hW1⟩
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨hInv', hNd', _, hmR'⟩ := ad4_run_liveHeapInv hRun'
  obtain ⟨uE0', huE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_tc0, H_end0, extE0, F_end0, uE0, u', hm4E0, hInvEnd0, hWfTc0, hSub30, hDisjPre0,
    hwfU, huE0, huL0, _, _⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hEq0 : LkExpr.sort uE0' = LkExpr.sort uE0 :=
    ad4_expr_det_of_sub3 hmR' hInv' hNd' hm4E0 hInvEnd0 hWfTc0 hSub30 hDisjPre0 huE0' huE0
  injection hEq0 with huEq0; subst huEq0
  refine ⟨uE0', u', hwfU, huE0', huL0, fun us hlen hok => ?_⟩
  obtain ⟨H_tc1, H_end1, extE1, F_end1, uE1, u1', hm4E1, hInvEnd1, hWfTc1, hSub31, hDisjPre1,
    _, huE1, huL1, hBu1, hT1⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hEq1 : LkExpr.sort uE1 = LkExpr.sort uE0' :=
    (ad4_expr_det_of_sub3 hmR' hInv' hNd' hm4E1 hInvEnd1 hWfTc1 hSub31 hDisjPre1 huE0' huE1).symm
  injection hEq1 with huEq1; subst huEq1
  rw [huL0] at huL1; injection huL1 with hu'Eq; subst hu'Eq
  exact ⟨hBu1, hT1⟩

/-- **Fused Adapter 3/4 (`lk_sf_v2_ad_is_prop` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.2.1`) with compiled 19-rule `CastB` CIC
soundness (RO-disjointness-preserving `alloc_tc` + pinned Mode-V frame + post-`clearCaches` `H1`)!
-/
theorem gfNi_adIsProp_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      UnivV2LoopInvAlignState.v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (hty : LiveExprIn H ty tyE) (hRty : HeapReach H (fun q => 0 < rest q) ty)
    (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort u))
    (hDisj : m.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
          (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort .zero)
  have hAd4 := ad4_4adapters_cic_roDisj deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hPresL2 hMonoL2 hB
  have hAll : ∀ i : ι, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, ty, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohTy, hTyS⟩ := hAllTy us hlen hok
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.2.1 _ m _ _ ?_)
      dsimp only [lkSfAdIsPropSpec]
      refine ad4_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
        fun tc mH m1 htc0 hOps48 hHk hd1 h1 => ?_
      obtain ⟨H1, Fr, hle01, hInv1, hfp1⟩ := hEnterInv htc0 hlen hok hRun.2.2.2.2.1 hRef hQi hTl
        hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 h1
      have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
        dsimp only [rcSupp, R_keep, bagAdd]; omega
      have hRtyK : HeapReach H (rcSupp R_keep) ty := heapReach_mono_roots hSub hRty
      have hSty1 : HeapReach H1 (rcSupp R_keep) ty :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) ty hRtyK
      have hty1 : LiveExprIn H1 ty tyE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtyK hty
      obtain ⟨hs, hdI, hdE'⟩ := hTriad v tc htc0
      have h7 := ad4_tcAll7_of_lower hmE hs hdI hdE'
      have hpre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty true tyE ∨
          ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
        by_cases hsrt : ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
        · exact Or.inr hsrt
        · exact Or.inl ⟨(fun hc => by cases hc), fun _ =>
            ⟨⟨ty', .sort u, htrTy, hTyS⟩,
             fun uE u' hst huL => False.elim (hsrt ⟨uE, u', hst, huL⟩)⟩⟩
      have hIp := h7.2.2.2.2.2 (X := fun _ _ _ _ => False) (Nat.le_refl 128) ⟨us, hlen, hok, rfl⟩
        hInv1 hfp1 hSty1 hty1 hlcTy hpre
      refine ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
        (fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
        _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIp
        fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
      rcases hExitInv htc0 hlen hok hInv2 with
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      by_cases h2 : res = 2#32
      · rw [ite_eq_left h2]
        let e0 := lkSfTcErrToAdErr te0
        let errOut := if e0 = 0#32 then 13#32 else e0
        obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
          (Q := fun m' => Qs (some ⟨us, hlen, hok⟩) (0#32, ()) m') htc0 hOps48
          ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
           tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
          fun _ _ _ _ h => absurd rfl h
        have hTeEq : te1 = te0 := Option.some.inj
          ((loadVal_cell (by decide) hTe1).symm.trans
            (loadVal_cell (by decide) (by
              unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
        subst hTeEq
        exact ⟨te1, R1, hTe1, hW1⟩
      · rw [ite_eq_right h2]
        obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32)
          (Q := fun m' => Qs (some ⟨us, hlen, hok⟩) (if res = 1#32 then 1#32 else 0#32, ()) m')
          htc0 hOps48
          ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
           tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
          fun _ _ _ _ hne => by
            by_cases h1 : res = 1#32
            · obtain ⟨_, ty1', htr1, hTy1⟩ := hPostR h1
              have hEq := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty)
                htr1 htrTy (hcohTy.top ty1' ty' htr1 htrTy) hTy1
              exact IsDefEqCastB.refl_r hEq
            · rw [ite_eq_right h1] at hne; exact absurd rfl hne
        exact hW1
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

/-- **Fused Adapter 4/4 (`lk_sf_v2_ad_is_def_eq` on `v2AdAlignRunMem`, LIVE Mode-V):**
conjoins real-driver safety (`gfNi_mv_tc4_safe_pin.2.2.2`) with compiled 19-rule `CastB` CIC
soundness (RO-disjointness-preserving `alloc_tc` + pinned Mode-V frame + post-`clearCaches` `H1`)!
-/
theorem gfNi_adIsDefEq_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps0 => ∃ us, us.length = lps0.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H0 ext0 ex0 hBag0 rest0 ed0 mH0 F_out0 lps0 m1}
        {le0 err0 : BitVec 32} {us : List Nat},
      let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      UnivV2LoopInvAlignState.v2AlignEnvInv (H0, ext0) envRaw ed0 →
      LkEnvDataReflectsLkEnv H0 ed0 lkenv →
      ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit → ed0.tl.toNat = lkenv.trustLevel →
      (∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) →
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) →
      (∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          (H0, ext0) hBag0 mH0) →
      m1.inter ro.mem = ∅ →
      v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 ext0 R_keep
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) err0 ⋆
         (ed0.mem (H0, ext0) envRaw ⋆ Eq mH0 ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1 →
      ∃ (H1 : LkHeapMap) (Fr : Frame),
        LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
        invH (fun i => us.getD i 0) tc H1 Fr .empty lps0 128 m1 ∧
        LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)))
    (hExitInv : ∀ {tc H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) 0#64 H_tc m2)
    (ht : LiveExprIn H t tE) (hRt : HeapReach H (fun q => 0 < rest q) t)
    (hs : LiveExprIn H s sE) (hRs : HeapReach H (fun q => 0 < rest q) s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hAllTS : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      ∃ w u : VLevel, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t'
          (.sort w) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] s'
          (.sort u))
    (hDisj : m.inter ro.mem = ∅)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
            (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
          (.sort u')
  have hAd4 := ad4_4adapters_cic_roDisj deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hPresL2 hMonoL2 hB
  have hAll : ∀ i : ι, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, t, s, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohT, hcohS, w, u, hBw, htW, hsU⟩ := hAllTS us hlen hok
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.2.2 _ m _ _ ?_)
      dsimp only [lkSfAdIsDefEqSpec]
      refine ad4_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
        fun tc mH m1 htc0 hOps48 hHk hd1 h1 => ?_
      obtain ⟨H1, Fr, hle01, hInv1, hfp1⟩ := hEnterInv htc0 hlen hok hRun.2.2.2.2.1 hRef hQi hTl
        hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 h1
      have hSub : ∀ q, 0 < rest q → rcSupp R_keep q := fun q hq => by
        dsimp only [rcSupp, R_keep, bagAdd]; omega
      have hRtK : HeapReach H (rcSupp R_keep) t := heapReach_mono_roots hSub hRt
      have hRsK : HeapReach H (rcSupp R_keep) s := heapReach_mono_roots hSub hRs
      have hSt1 : HeapReach H1 (rcSupp R_keep) t :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) t hRtK
      have hSs1 : HeapReach H1 (rcSupp R_keep) s :=
        UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
          (fun _ hq => TwoZoneReach.root hq) s hRsK
      have ht1 : LiveExprIn H1 t tE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtK ht
      have hs1 : LiveExprIn H1 s sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hs
      obtain ⟨hs', hdI, hdE'⟩ := hTriad v tc htc0
      have h7 := ad4_tcAll7_of_lower hmE hs' hdI hdE'
      have hPair :
          TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v .empty tE sE t' s' (.sort w) :=
        Or.inl ⟨htW, Or.inl ⟨.sort u, hsU⟩⟩
      have hDeq := h7.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) ⟨us, hlen, hok, rfl⟩
        hInv1 hfp1 hSt1 hSs1 ht1 hs1 hlcT hlcS hcohT hcohS htrT htrS hPair
      refine ad4_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
        (fun _ _ _ _ X1 _ X2 h hi => ad4_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
        _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDeq
        fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
      rcases hExitInv htc0 hlen hok hInv2 with
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      by_cases h2 : res = 2#32
      · rw [ite_eq_left h2]
        let e0 := lkSfTcErrToAdErr te0
        let errOut := if e0 = 0#32 then 13#32 else e0
        obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
          (Q := fun m' => Qs (some ⟨us, hlen, hok⟩) (0#32, ()) m') htc0 hOps48
          ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
           tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
          fun _ _ _ _ h => absurd rfl h
        have hTeEq : te1 = te0 := Option.some.inj
          ((loadVal_cell (by decide) hTe1).symm.trans
            (loadVal_cell (by decide) (by
              unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
        subst hTeEq
        exact ⟨te1, R1, hTe1, hW1⟩
      · rw [ite_eq_right h2]
        obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32)
          (Q := fun m' => Qs (some ⟨us, hlen, hok⟩) (if res = 1#32 then 1#32 else 0#32, ()) m')
          htc0 hOps48
          ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
           tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
          fun _ _ _ _ hne => by
            by_cases h1 : res = 1#32
            · exact ⟨w, hBw, hPostR h1⟩
            · rw [ite_eq_right h1] at hne; exact absurd rfl hne
        exact hW1
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

end

#assert_std3 gfNi_adCheck_sound
#assert_std3 gfNi_adEnsureSort_sound
#assert_std3 gfNi_adIsProp_sound
#assert_std3 gfNi_adIsDefEq_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4
