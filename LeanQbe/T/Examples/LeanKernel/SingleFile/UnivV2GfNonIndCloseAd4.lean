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
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Logic.FrameCalc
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
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.QuotProofs (SpecMono)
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
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcSupp)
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
  sfV2AdBridge_tcInit_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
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
      F_out H ext ex hBag ed td le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, hInv, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1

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
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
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
        ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
          LkLiveHeapInv rt H_end m' ∧ LiveExprIn H_end r rE ∧ lkExprLC rE ∧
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
      obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      let okV : List LkName → Prop :=
        fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧ v = fun i => us0.getD i 0
      refine hΨAd (hAd4.1 _ m _ _ ?_)
      dsimp only [lkSfAdExprCbSpec]
      have hAlRaw := v2NonInd_allocTc_step (Q := fun (tc, ()) m1 =>
        if tc = 0#64 then
          sfWriteOptU32 (opsRaw + 48#64) 15#32 m1
            (fun m2 => Qs (some ⟨us, hlen, hok⟩) (0#64, ()) m2)
        else
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) errSlot ⋆
             (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1)
        hCtxNe hStNe henvNe hTc hV2k hFr hEnvVer hmS
        (fun m1 hm1 => by
          dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
          obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
          exact ⟨errSlot, R, hCell, fun _ _ h => absurd rfl h⟩)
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
      rw [ite_eq_right htc0] at h1 ⊢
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
      rcases hExitInv htc0 hlen hok hInv2 with
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      let e0 := lkSfTcErrToAdErr te0
      let errOut := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
      have hStep := v2NonInd_freeTc_step (errOut := errOut)
        (Q := fun m4 => Qs (some ⟨us, hlen, hok⟩) (r, ()) m4) htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun H_end m4 hInvEnd hLiveEnd hr0 => by
          obtain ⟨_, rE, e', ty', u, hrE, hlcR, hcohR, _, htrE, htrR, hT, hBu, htyS⟩ := hPostR hr0
          exact ⟨H_end, rE, e', ty', u, hInvEnd, hLiveEnd hr0 rE hrE, hlcR, hcohR, htrE, htrR,
            hT, hBu, htyS⟩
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
  have hInv' := ad4_run_liveHeapInv hRun'
  obtain ⟨rE0', hrE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, rE0, e', ty', _, hInvEnd0, hrE0, hlc0, _, htrE, htrR, hT0, _, hty0S⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hrEq0 : rE0' = rE0 := v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 hrE0' hrE0
  subst hrEq0
  have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
  have huseE :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0).1
  have huseTy :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hty0S).1
  refine ⟨rE0', e', ty', hrE0', hlc0, htrE, htrR, hwfE, hwfTy, huseE, huseTy,
    fun us hlen hok => ?_⟩
  obtain ⟨H_end1, rE1, e1', ty1', u1, hInvEnd1, hrE1, _, hcohR1, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hrEq1 : rE1 = rE0' := v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' hrE1 hrE0'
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
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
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
        ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
          LkLiveHeapInv rt H_end m' ∧ u'.WF lps.length ∧
          LiveExprIn H_end r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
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
      obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.1 _ m _ _ ?_)
      dsimp only [lkSfAdExprCbSpec]
      have hAlRaw := v2NonInd_allocTc_step (Q := fun (tc, ()) m1 =>
        if tc = 0#64 then
          sfWriteOptU32 (opsRaw + 48#64) 15#32 m1
            (fun m2 => Qs (some ⟨us, hlen, hok⟩) (0#64, ()) m2)
        else
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) errSlot ⋆
             (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1)
        hCtxNe hStNe henvNe hTc hV2k hFr hEnvVer hmS
        (fun m1 hm1 => by
          dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
          obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
          exact ⟨errSlot, R, hCell, fun _ _ h => absurd rfl h⟩)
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
      rw [ite_eq_right htc0] at h1 ⊢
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
      have hStep := v2NonInd_freeTc_step (errOut := errOut)
        (Q := fun m4 => Qs (some ⟨us, hlen, hok⟩) (r, ()) m4) htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun H_end m4 hInvEnd hLiveEnd hr0 => by
          obtain ⟨_, uE, u', hwfU, hduE, huL, hBu, hT⟩ := hPostR hr0
          exact ⟨H_end, uE, u', hInvEnd, hwfU, hLiveEnd hr0 (.sort uE) hduE, huL, hBu, hT⟩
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
  have hInv' := ad4_run_liveHeapInv hRun'
  obtain ⟨uE0', huE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, uE0, u', hInvEnd0, hwfU, huE0, huL0, _, _⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hEq0 : LkExpr.sort uE0' = LkExpr.sort uE0 :=
    v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 huE0' huE0
  injection hEq0 with huEq0; subst huEq0
  refine ⟨uE0', u', hwfU, huE0', huL0, fun us hlen hok => ?_⟩
  obtain ⟨H_end1, uE1, u1', hInvEnd1, _, huE1, huL1, hBu1, hT1⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hEq1 : LkExpr.sort uE1 = LkExpr.sort uE0' :=
    v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' huE1 huE0'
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
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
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
      obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.2.1 _ m _ _ ?_)
      dsimp only [lkSfAdIsPropSpec]
      have hAlRaw := v2NonInd_allocTc_step (Q := fun (tc, ()) m1 =>
        if tc = 0#64 then
          sfWriteOptU32 (opsRaw + 48#64) 15#32 m1
            (fun m2 => Qs (some ⟨us, hlen, hok⟩) (0#32, ()) m2)
        else
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) errSlot ⋆
             (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1)
        hCtxNe hStNe henvNe hTc hV2k hFr hEnvVer hmS
        (fun m1 hm1 => by
          dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
          obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
          exact ⟨errSlot, R, hCell, fun _ _ h => absurd rfl h⟩)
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
      rw [ite_eq_right htc0] at h1 ⊢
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
      rcases hExitInv (r := 0#64) htc0 hlen hok hInv2 with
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
    (hExitInv : ∀ {tc r H_tc Fr lps0 m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps0.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps0 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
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
      obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        ad4_run_split_for_cic hRun
      let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
      let v : Nat → Nat := fun i => us.getD i 0
      refine hΨAd (hAd4.2.2.2 _ m _ _ ?_)
      dsimp only [lkSfAdIsDefEqSpec]
      have hAlRaw := v2NonInd_allocTc_step (Q := fun (tc, ()) m1 =>
        if tc = 0#64 then
          sfWriteOptU32 (opsRaw + 48#64) 15#32 m1
            (fun m2 => Qs (some ⟨us, hlen, hok⟩) (0#32, ()) m2)
        else
          v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H ext R_keep
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) errSlot ⋆
             (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
              cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
              cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
              cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1)
        hCtxNe hStNe henvNe hTc hV2k hFr hEnvVer hmS
        (fun m1 hm1 => by
          dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
          obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
          exact ⟨errSlot, R, hCell, fun _ _ h => absurd rfl h⟩)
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
      rw [ite_eq_right htc0] at h1 ⊢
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
      rcases hExitInv (r := 0#64) htc0 hlen hok hInv2 with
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
