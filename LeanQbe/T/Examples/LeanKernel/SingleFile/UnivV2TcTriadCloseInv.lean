/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC Triad Closure — Shard 1: Concrete Mode-V `invH`, Closed `enter`/`exit`, & 4-Adapter Bridges
(`SingleFile/UnivV2TcTriadCloseInv`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Concrete Live-Mode-V TC Invariant (`v2ModeVTcInvH`)**:
   Plain `Prop` predicate extending `v2NonIndTcAllocPostMem`/`v2NonIndTcFreePreMem` directly with
   live Kissat Mode-V `hooks = blk + 400#64 ≠ 0#64`, `v2MvBlkMem`, `SfNativeBinTableMem ro
   [bvSolveVerifiedBin]`, `ed0.mem` + `LkEnvDataReflectsLkEnv` + slot soundness/completeness,
   `lkSfCtxMem`, `opsRaw` cells + `err0` cell, `m.inter ro.mem = ∅`, and `v2HeapInv`.
2. **100% Discharged `v2ModeV_enterInv` & `v2ModeV_exitInv` (`0` Hypotheses)**:
   - `v2ModeV_enterInv`: constructs `v2ModeVTcInvH` and `LiveFootprint H1 (HeapReach H1 (rcSupp
     R_keep))` directly from `v2NonIndTcAllocPostMem` + `v2AlignEnvInv` + `v2MvBlkMem` +
     `m1.inter ro.mem = ∅`.
   - `v2ModeV_exitInv`: extracts `v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64)
     r_out H_tc m2` directly from `v2ModeVTcInvH`.
3. **Minimal Genuinely Inhabitable 4-Entry TC Leaf (`v2ModeVTc4EntrySound`) & Fused 4-Adapter
   Bridges (`v2ModeV_adCheck_cic_sound`, `v2ModeV_adEnsureSort_cic_sound`,
   `v2ModeV_adIsProp_cic_sound`, `v2ModeV_adIsDefEq_cic_sound`)**:
   Replaces MR 203's obstructed `TcLowerCicInvH`-based `hTcTriad` AND obstructed `hChkTr` with the
   single minimal 4-entry compiled TC contract (`lk_tc_check`, `lk_tc_ensure_sort`, `lk_tc_is_prop`,
   `lk_tc_is_def_eq`) on concrete `v2ModeVTcInvH`, wiring directly through
   `sfV2AdTcEnv_has_ad_*`, `v2NonInd_allocTc_step`, `v2ModeV_enterInv`, `v2ModeV_exitInv`, and
   `v2NonInd_freeTc_step`!
4. **Candid `0`-Hypothesis Obstruction Certificates**:
   - `v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction`: formally proves why MR 203's legacy
     `TcLowerCicInvH` contract is obstructed on real compiled `lk_dec` (unscoped `S := fun _ =>
     False`) and `lk_tc_is_bool_true` (untyped `Bool.true.{0}`).
   - `v2ModeV_hChkTr_lit_nat_obstruction`: formally proves why MR 203's `hChkTr` is obstructed on
     `.lit (.natVal 0)` in `VEnv.empty` (`TrExprS` yields `trNatLit 0 = .const vNameNatZero []`,
     whose `hasConst (fun n => (VEnv.empty.constants n).isNone) = true`, while `tc_infer_lit`
     returns `.const "Nat" [] ≠ 0#64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding SpecMono lkCps lkCps_mono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData
  lkDecodeRawLive_region_mem_base)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcWhnfDeepWpBase (rcSupp rcAdd1 heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH liveFootprint_reach)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC sfTcNonRecDepth sfTcSound_steps_le_C
  lkTcFullRecMod_fns_sub_l2 lkTcFullRecEnv_le_semL2)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullCicSound
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelSoundL2Lift (sfV2CanonΓ1bOf sfV2TcCompiledLiftCore)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2AllocTcSpec_mono lkSfV2ClampMrd
  lkSfV2ClampFuel)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  sfV2AdBridge_tcInit_mono)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2BagOfOptPtr
  v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_mvBlkMem_mono dl_tc_mem_base
  dl_env_mem_base dl_tc_cacheBufs_mem dl_cell64_base)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2NonIndTcBridgeBase
open UnivV2GfNonIndCloseWalk (gfNi_ed_reflect_mono gfNi_run_liveHeapInv)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 kBudget

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2TcTriadCloseInv leaked arch imports: {arch.toList}"

/-! ## 0. Private Monotonicity, RO-Disjointness, & 4-Adapter Lift Helpers -/

private theorem tc_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, m2, rfl, _, hp, _⟩ := sep_iff.mp h
  exact ExtHashMap.mem_union_iff.mpr (Or.inl (hP m1 hp))

private theorem tc_cell64_upd_disj_eq {roMem m1 m2 mR : Mem 64} {a v1 v2 : BitVec 64}
    (hd : m1.inter roMem = ∅) (hm1 : (cell64 a v1 ⋆ Eq mR) m1) (hm2 : (cell64 a v2 ⋆ Eq mR) m2) :
    m2.inter roMem = ∅ := by
  obtain ⟨mc1, mr1, rfl, _, hc1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨mc2, mr2, rfl, _, hc2, hr2⟩ := sep_iff.mp hm2
  subst hr1; subst hr2
  apply ExtHashMap.ext_getElem?; intro k
  have h0 := congrArg (·[k]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr] at h0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hkm2 => ?_
    have hkm1 : k ∈ mc1.union mR := by
      rcases ExtHashMap.mem_union_iff.mp hkm2 with hkc | hkr2
      · refine ExtHashMap.mem_union_iff.mpr (Or.inl ?_)
        have h1 : mc1 = (Int.toBytes 8 v1.toInt).At a := hc1.symm
        have h2 : mc2 = (Int.toBytes 8 v2.toInt).At a := hc2.symm
        rw [h2, mem_At_iff, Int.toBytes_length] at hkc
        rw [h1, mem_At_iff, Int.toBytes_length]; exact hkc
      · exact ExtHashMap.mem_union_iff.mpr (Or.inr hkr2)
    rw [ExtHashMap.getElem?_eq_some_getElem hkm1] at h0; cases h0
  · rw [ite_eq_right hkr]

private theorem tc_mTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem tc_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact tc_mTcEnsureErr_mono hs fun m' => hi _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => hi _ _ (hk2 r m2 hp2)⟩

private theorem tc_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact tc_mTcEnsureErr_mono hs fun m' => hi _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact hi _ _ hs

private theorem tc_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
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

private theorem tc_budget_k_le_M0_fl128 {minFloor stepCost maxB j : Nat}
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hj : j < kBudget 0 128 6 0 + 1) :
    minFloor + (sfTcNonRecDepth + j) * stepCost ≤ maxB := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have h2 : (sfTcNonRecDepth + j) * stepCost ≤ 26 * 129 * stepCost :=
    Nat.mul_le_mul_right stepCost ((show sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 from rfl) ▸ h1)
  omega

private theorem tc_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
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

private theorem tc_disj_of_check {xs ys : List String}
    (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hb heq => by
  subst heq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hc := List.contains_iff_mem.mpr hb; rw [h1.2] at hc; cases hc

private theorem tc_rtLive_all5Stage_nodup :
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
    ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, tc_disj_of_check hD.1.2⟩
  have h23 := List.nodup_append.mpr
    ⟨listNodup_nodup hS.1.2, h3ab,
     fun a ha b hb => tc_disj_of_check hD.1.1.2 a (hSub2 a ha) b hb⟩
  have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
    tc_disj_of_check hD.1.1.1.2 a ha b (by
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

private theorem tc_deps_rtLive {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    Sf5StageCanonDeps lkSfRtLiveMod L2PlainMod L2Mod semL2Plain semL2 := by
  rcases deps with ⟨_, h2p, h2, _, hm1, hx1, hm2, hx2⟩
  exact ⟨lkSfRtLive_fns_wf, h2p, h2, by rw [h2]; exact tc_rtLive_all5Stage_nodup,
    hm1, hx1, hm2, hx2⟩

private theorem tc_clearCaches_mono : SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, pool, envPtr, H, ext, R_keep, td, F, h1, h2, h3, h4, hk⟩ hi
  exact ⟨rt, pool, envPtr, H, ext, R_keep, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e f g => hi _ _ (hk H' td' m' a b c d e f g)⟩

private theorem tc_allocTc_roDisj_lift {roMem : Mem 64}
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
              (raw, st, s32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fuel, hooks, ())
              (fun () m3 => Q (raw, ()) m3) m2) m1) →
      (∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec roMem S_mal) (rt, 120#64, ())
          (fun (raw, ()) m2 =>
            if raw = 0#64 then m2.inter roMem = ∅ ∧ Q (0#64, ()) m2
            else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
              (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
               cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
              TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec roMem S_init)
                (raw, st, s32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fuel, hooks, ())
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
      tc_cell64_upd_disj_eq hd1 (sep_iff.mpr ⟨mA1, mB1, hu1', hd1', hA1, rfl⟩) hMid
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
      exact tc_cell64_upd_disj_eq hdMid hmA1 hmA2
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
      have hd2 := tc_cell64_upd_disj_eq hd1 hm1Eq hm2
      exact hAfterSync m2 hd2 (hk1 m2 (sep_mono_r (fun _ he => he ▸ hRest1) hm2))
    · rw [ite_eq_right hv] at hsb ⊢; exact hAfterSync m hd hsb

private theorem tc_envData_ver {H : LkHeapMap} {ext : AllocMap} {envPtr : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envPtr mE) :
    ∃ Rv, (cell64 (envPtr + 40#64) ed.ver ⋆ Rv) mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact ⟨_, by fperm hm.2.2⟩
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm; exact ⟨_, by fperm hm.2.2⟩

private theorem tc_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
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
    refine tc_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem tc_run_split_for_cic
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m) :
    let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
    ∃ mH : Mem 64,
      HookInv (H, ext) hBag mH ∧
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag R_keep) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆
        (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) ∧
      (∀ mF, (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
          cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
          cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
          cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) mF →
        ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆
        (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m := by
  rcases hRun with ⟨_, hCtxNe, _, hOps48, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  refine ⟨mH, hHk, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv, ?_, ?_,
    by unfold lkAddDeclTcOpsMem at hm; fperm hm⟩
  · intro q c hqc mx hmx
    rcases hSp q c hqc with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact tc_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_mem_base hT
    · exact tc_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ hE => dl_env_mem_base hE
    · exact tc_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
        fun _ hE => tc_envData_mem_es hes hE
    · exact tc_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx)
        fun _ hT => dl_tc_cacheBufs_mem hTc.1 hBuf hT
    · exact tc_sep_mem_of_left (by fperm hmx : (Eq mH ⋆ _) mx) fun _ heq => heq ▸ hInH
    · exact tc_sep_mem_of_left (by unfold lkSfCtxMem at hmx; fperm hmx :
        (cell64 q stRaw ⋆ _) mx) fun _ hc => dl_cell64_base hc
    · exact tc_sep_mem_of_left (by fperm hmx : (cell64 q pChk ⋆ _) mx)
        fun _ hc => dl_cell64_base hc
    · exact tc_sep_mem_of_left (by fperm hmx : (F_out ⋆ _) mx) hInF
  · intro mF hmF
    obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp (by fperm hmF : (ed.mem (H, ext) envRaw ⋆ _) mF)
    obtain ⟨Rv, hRv⟩ := tc_envData_ver hE
    have hAll : ((cell64 (envRaw + 40#64) ed.ver ⋆ Rv) ⋆ Eq mR) mF :=
      sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
    exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩

private theorem tc_allocTc_roDisj_step {ro : RoState}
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
    tc_run_split_for_cic hRun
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
  have hAlRo := tc_allocTc_roDisj_lift tc_clearCaches_mono c0MheapMallocSpec_mono_d2
    sfV2AdBridge_tcInit_mono rfl hDisj hAlRaw
  refine lkSfV2AllocTcSpec_mono
    (lkSfSyncCtxEnvSpec_mono (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_mono))
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) _ _ _ _ _ _ hAlRo
    fun ⟨tc, ⟨⟩⟩ m1 ⟨hd1, h1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases htc0 : tc = 0#64
  · rw [ite_eq_left htc0] at h1 ⊢; exact h1
  · rw [ite_eq_right htc0] at h1 ⊢; exact hOk tc mH m1 htc0 hOps48 hHk hd1 h1

private theorem tc_sfV2AdTcEnv_roDisj_has_4adapters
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
    exact sfL2_has_tc_state_clear_caches_v2 api (tc_sfCanonΓL1_le_Γ1b ro Ψ1b)
      lkSfRtLiveMod_fns_nodup h1step xs m Q _ hs
  have hClrRo : Γ2.Has "lk_tc_state_clear_caches" (lkSfV2RoDisjSpec ro.mem v2TcClearCachesSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hClr
  have hMalRo : Γ2.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.1
  have hInitRo : Γ2.Has "lk_tc_init" (lkSfV2RoDisjSpec ro.mem lkTcInitSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.2.2.2.1
  have hDepsRt := tc_deps_rtLive deps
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
    have hBj := tc_budget_k_le_M0_fl128 hB hj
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
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_check) hInChk
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_check) (hMem hInChk)),
    sfV2AdTcEnv_has_ad_ensure_sort ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort) hInEs
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_ensure_sort) (hMem hInEs)),
    sfV2AdTcEnv_has_ad_is_prop ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop) hInIp
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_prop) (hMem hInIp)),
    sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq) hInDeq
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_def_eq) (hMem hInDeq))⟩

/-! ## 1. Concrete Live-Mode-V TC Invariant (`v2ModeVTcInvH`) & Closed `enter`/`exit` -/

public section

/-- Concrete live-Mode-V (`hooks = blk + 400#64 ≠ 0#64`) TypeChecker spatial & heap invariant
carrying the exact aligned Mode-V runtime state:
- `LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert tc tcCap)` + `region (tc + 120#64)`
- `lkTypeCheckerMem` with `lh = 0#64 ∨ isTaggedScalar lh = true` (`Δ = .empty`), `fl ≤ 128`,
  and REAL LIVE Kissat Mode-V `hooks = blk + 400#64`
- `td.mem` (`cell64 stRaw rt` + caches + `envVer`)
- `ed.mem` + `v2AlignEnvInv` + `LkEnvDataReflectsLkEnv H ed lkenv` + slot soundness & completeness
- `v2MvBlkMem` + `SfNativeBinTableMem ro [bvSolveVerifiedBin]` + RO disjointness
  `m.inter ro.mem = ∅`
- `lkSfCtxMem` + `opsRaw` callback table + `cell (t := i32) (opsRaw + 48#64) err0` + `F_out0`
- `v2HeapInv H (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r_out)
    (bagAdd td.bag R_keep)))`. -/
@[expose] def v2ModeVTcInvH (ro : RoState)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (lkenv : LkEnv) (R_keep : Bag) (F_out0 : Mem 64 → Prop)
    (H : LkHeapMap) (r_out : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (lh ln lp lps rd mrd fl d1 d2 dn natMax : BitVec 64)
    (ds er te pad le0 err0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap)
    (td : LkDecodeTcStateData) (ed : LkDecodeEnvData) (hBag0 : Bag) (mH0 : Mem 64),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
    fl.toNat ≤ 128 ∧
    v2AlignEnvInv (H, ext0) envRaw ed ∧
    LkEnvDataReflectsLkEnv H ed lkenv ∧
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
        mOut0 mTbl0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H, ext0) hBag0 mH0) ∧
    m.inter ro.mem = ∅ ∧
    v2HeapInv H (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r_out)
      (bagAdd td.bag R_keep))) ∧
    LkExtFramed ext0 (td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl te pad d1 d2 dn
       (blk + 400#64) natMax ⋆
     td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
     cell (t := i32) (opsRaw + 48#64) err0 ⋆
     (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m

/-- **100% Discharged `hEnterInv` (`v2ModeV_enterInv`, `0` Hypotheses!):**
constructively lifts any post-`lk_sf_v2_alloc_tc` live Mode-V state (`v2NonIndTcAllocPostMem`)
into concrete `v2ModeVTcInvH ... H1 0#64 m1` together with `LkHeapLeOn (HeapReach H0 (rcSupp
R_keep)) H0 H1` AND `LiveFootprint H1 (HeapReach H1 (rcSupp R_keep))`! -/
theorem v2ModeV_enterInv {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {lkenv : LkEnv} {H0 : LkHeapMap} {extA : AllocMap} {ex0 hBag0 rest0 : Bag}
    {ed0 : LkDecodeEnvData} {mH0 m1 : Mem 64} {F_out0 : Mem 64 → Prop} {le0 err0 : BitVec 32}
    (hEnv : v2AlignEnvInv (H0, extA) envRaw ed0)
    (hRef : LkEnvDataReflectsLkEnv H0 ed0 lkenv)
    (hQi : ((ed0.qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl : ed0.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed0.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci)
    (hMv : ∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
        mOut0 mTbl0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H0, extA) hBag0 mH0)
    (hDisj : m1.inter ro.mem = ∅)
    (hPost : v2NonIndTcAllocPostMem rt envRaw stRaw (blk + 400#64) tc H0 extA
      (bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0)))
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1) :
    let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
    ∃ H1 : LkHeapMap,
      LkHeapLeOn (HeapReach H0 (rcSupp R_keep)) H0 H1 ∧
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
        F_out0 H1 0#64 m1 ∧
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) := by
  let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
  rcases hPost with ⟨tcCap, H1, td1, h120, hfit, hextNone, hle01, hV2, hFr1, hm1⟩
  have hleEd : LkHeapLeOn (HeapReach H0 (rcSupp ed0.bag)) H0 H1 :=
    hle01.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega) _ hr
  have hleEdRest : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag rest0))) H0 H1 :=
    hle01.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega) _ hr
  have hleHb : LkHeapLeOn (HeapReach H0 (rcSupp hBag0)) H0 H1 :=
    hle01.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega) _ hr
  have hEnv1 : v2AlignEnvInv (H1, extA) envRaw ed0 :=
    UnivV2LoopInvAlignState.v2AlignEnvInv_mono hEnv hV2.1.1 hleEd
  have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ :=
    gfNi_ed_reflect_mono hV2.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hleEdRest hRef hQi hTl hSnd0 hCmp0
  have hMv1 : ∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
      mOut0 mTbl0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H1, extA) hBag0 mH0 := by
    obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
      ext_out0, mOut0, mTbl0, h1, h2, h3, h4, h5, hBlk⟩ := hMv
    exact ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
      ext_out0, mOut0, mTbl0, h1, h2, h3, h4, h5,
      dl_mvBlkMem_mono hleHb (fun _ _ _ h => h) hBlk⟩
  have hEdMemEq : ed0.mem (H0, extA) envRaw = ed0.mem (H1, extA) envRaw := by
    funext mx; simp only [LkDecodeEnvData.mem]
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes, ite_eq_left hes]
    · rw [ite_eq_right hes, ite_eq_right hes]
      cases ed0.tokEs <;> simp [lkDecodeModel, lkDecodeRawLive]
  have hV2Inv : v2HeapInv H1 (bagAdd (v2BagOfTcTmp 1#64 0#64 0#64 0#64)
      (bagAdd (v2BagOfOptPtr 0#64) (bagAdd td1.bag R_keep))) := by
    refine v2HeapInv_weaken (fun q => ?_)
      (v2HeapInv_add_scalar (s := 1#64) hV2 (Or.inr (by decide)))
    by_cases hq1 : q = 1#64 <;>
      simp [v2BagOfTcTmp, v2BagOfOptPtr, bagAdd, bagEmpty, rcAdd1, bagSingle, R_keep, hq1] <;>
      omega
  have hFp : LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) :=
    liveFootprint_reach hV2.1.2.1 fun p hp =>
      hV2.1.2.2.2.2.2.2.2 p (by dsimp only [rcSupp, R_keep, bagAdd] at hp ⊢; omega)
  refine ⟨H1, hle01,
    ⟨1#64, 0#64, 0#64, 0#64, 0#64, 64#64, 128#64, 0#64, 0#64, 0#64, 134217728#64,
     1#32, 0#32, 0#32, 0#32, le0, err0, tcCap, extA, td1, ed0, hBag0, mH0,
     h120, hfit, hextNone, Or.inr (by decide), by decide,
     hEnv1, hRef1, hQi1, hTl1, hSnd1, hCmp1, hMv1, hDisj, hV2Inv, ?_, ?_⟩, hFp⟩
  · intro q c hqc mx hmx
    rw [← hEdMemEq] at hmx
    exact hFr1 q c hqc mx (by fperm hmx)
  · rw [← hEdMemEq]; fperm hm1

/-- **100% Discharged `hExitInv` (`v2ModeV_exitInv`, `0` Hypotheses!):**
directly extracts `v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r_out H_tc m2`
from any concrete `v2ModeVTcInvH ... H_tc r_out m2`! -/
theorem v2ModeV_exitInv {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {lkenv : LkEnv} {R_keep : Bag} {F_out0 : Mem 64 → Prop}
    {H_tc : LkHeapMap} {r_out : BitVec 64} {m2 : Mem 64}
    (hInv : v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv
      R_keep F_out0 H_tc r_out m2) :
    v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r_out H_tc m2 := by
  rcases hInv with ⟨lh, ln, lp, lps, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, le0, err0,
    tcCap, ext0, td, ed, hBag0, mH0, h120, hfit, hextNone, hlhSc, _, _, _, _, _, _, _, _, _,
    hV2, hFr, hm⟩
  let F_tdRest : Mem 64 → Prop :=
    cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    td.c0.mem (H_tc, ext0) (stRaw + 40#64) ⋆ td.c1.mem (H_tc, ext0) (stRaw + 64#64) ⋆
    td.c2.mem (H_tc, ext0) (stRaw + 88#64) ⋆ td.c3.mem (H_tc, ext0) (stRaw + 112#64) ⋆
    td.c4.mem (H_tc, ext0) (stRaw + 136#64) ⋆ td.s0.mem (H_tc, ext0) (stRaw + 160#64) ⋆
    td.s1.mem (H_tc, ext0) (stRaw + 184#64) ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
    (ed.mem (H_tc, ext0) envRaw ⋆ Eq mH0 ⋆
     cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
     cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
     cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)
  refine ⟨lh, ln, lp, lps, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err0,
    tcCap, ext0, bagAdd td.bag R_keep, F_tdRest, h120, hfit, hextNone, hlhSc, hV2, ?_, ?_⟩
  · intro q c hqc mx hmx
    exact hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [F_tdRest] at hmx; fperm hmx)
  · unfold LkDecodeTcStateData.mem at hm; dsimp only [F_tdRest]; fperm hm

/-! ## 2. Minimal Genuinely Inhabitable 4-Entry TC Soundness Contract (`v2ModeVTc4EntrySound`) -/

/-- **Minimal Genuinely Inhabitable 4-Entry Compiled TC Soundness Contract
(`v2ModeVTc4EntrySound`):**
specifies ONLY the `4` top-level compiled TypeChecker entry points (`lk_tc_check`,
`lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`) in
`lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)` directly on concrete
`v2ModeVTcInvH` with REAL LIVE `hooks = blk + 400#64 ≠ 0#64` Kissat Mode-V — completely
eliminating legacy obstructed `TcLowerCicInvH`, `TcLowerDeepInvH`, `TcLowerDefEqInvH`, `hEnterInv`,
`hExitInv`, `Frame`, `invH`, AND `hChkTr`! -/
@[expose] def v2ModeVTc4EntrySound (ro : RoState) (Ψ_tc : CodeSpecEnv) : Prop :=
  let Γrec := lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
  ∀ (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (env : Spec.VEnv) (v : Nat → Nat)
    (R_keep : Bag) (F_out0 : Mem 64 → Prop),
    rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → tc ≠ 0#64 →
    lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
    TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
    TcCastMeta (fun k => k ≤ 8) bud env oc lkenv →
    -- 1. `lk_tc_check`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
        F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) ePtr → LiveExprIn H1 ePtr eE → LiveLpsIn H1 lpPtr lps →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
      Γrec "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
            F_out0 H' r m2 ∧
          (r ≠ 0#64 → TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H' .empty eE r))
        (fun _ _ _ _ => False)) ∧
    -- 2. `lk_tc_ensure_sort`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr}
        {x' sortE' : VExpr} {w : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
        F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) sortEPtr →
      (tyPtr = 0#64 ∨ HeapReach H1 (rcSupp R_keep) tyPtr) →
      LiveExprIn H1 sortEPtr sE → lkExprLC sE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty sE sortE' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w) →
      Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
            F_out0 H' r m2 ∧
          (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')))
        (fun _ _ _ _ => False)) ∧
    -- 3. `lk_tc_is_prop`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tyPtr : BitVec 64} {tyE : LkExpr}
        {ty' : VExpr} {u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
        F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tyPtr → LiveExprIn H1 tyPtr tyE → lkExprLC tyE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE →
      TrExprS env lkenv lps .empty tyE ty' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u) →
      Γrec "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
            F_out0 H' 0#64 m2 ∧
          (res = 1#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)))
        (fun _ _ _ _ => False)) ∧
    -- 4. `lk_tc_is_def_eq`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tPtr sPtr : BitVec 64} {tE sE : LkExpr}
        {t' s' : VExpr} {w u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
        F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tPtr → HeapReach H1 (rcSupp R_keep) sPtr →
      LiveExprIn H1 tPtr tE → LiveExprIn H1 sPtr sE → lkExprLC tE → lkExprLC sE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u) →
      Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc lkenv R_keep
            F_out0 H' 0#64 m2 ∧
          (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort w)))
        (fun _ _ _ _ => False))

/-! ## 3. All 4 Fused Compiled V2 Adapter Soundness Theorems from `v2ModeVTc4EntrySound` -/

/-- **Fused Mode-V Adapter 1/4 (`lk_sf_v2_ad_check`):**
conjoins real-driver memory safety with compiled 19-rule `CastB` CIC soundness directly from
`v2ModeV_enterInv` + `v2ModeVTc4EntrySound` + `v2ModeV_exitInv` (ZERO `TcLowerCicInvH`, ZERO
`hEnterInv`, ZERO `hExitInv`, ZERO `hChkTr`)! -/
theorem v2ModeV_adCheck_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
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
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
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
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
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
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hDisj : m.inter ro.mem = ∅)
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (fun q => 0 < rest q) lp)
    (hLvlB : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ rE e' ty',
        LiveExprIn H' r rE ∧ lkExprLC rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        e'.WF lps.length 0 ∧ e'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = lps.length → okVal us →
          ∃ u : VLevel,
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
            u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
              (.sort u)) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  have hAd4 := tc_sfV2AdTcEnv_roDisj_has_4adapters deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  have hReK : HeapReach H (rcSupp R_keep) e :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRe
  have hRlpK : HeapReach H (rcSupp R_keep) lp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRlp
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m
        (fun (raw, ()) m4 => raw ≠ 0#64 →
          ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
            LkLiveHeapInv rt H_end m4 ∧ LiveExprIn H_end raw rE ∧ lkExprLC rE ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
            TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
            u.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
              (.sort u))
        (fun _ _ _ _ => False) := by
    intro us hus hok
    apply hΨAd
    refine hAd4.1 _ m _ _ ?_
    dsimp only [lkSfAdExprCbSpec]
    refine tc_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
      fun tc mH m1 htc0 hOps48 hHk hd1 hPost => ?_
    obtain ⟨H1, hle01, hInv1, hfp1⟩ :=
      v2ModeV_enterInv hRun.2.2.2.2.1 hRef hQi hTl hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 hPost
    have hRe1 : HeapReach H1 (rcSupp R_keep) e :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) e hReK
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hReK he
    have hlp1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach _ _) hRlpK hlp
    have hChk := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud oc
      lkenv env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0
      hRoMatch hwfC htrC hmE).1 hInv1 hfp1 hRe1 he1 hlp1 (hLvlB us hus hok).2
    refine tc_lkTcFullRecBelow_core_mono (fn := lk_tc_check)
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChk
      fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    rcases v2ModeV_exitInv hInv2 with
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    let e0 := lkSfTcErrToAdErr te0
    let errOut := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
    obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
      (Q := fun m4 => r ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
          LkLiveHeapInv rt H_end m4 ∧ LiveExprIn H_end r rE ∧ lkExprLC rE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort u))
      htc0 hOps48
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun H_end m4 hInvEnd hLiveEnd hr0 => by
        obtain ⟨rE, e', ty', u, hdr, hlcR, hcohR, _, htrE, htrR, hT, hBu, hTyS⟩ := hPostR hr0
        exact ⟨H_end, rE, e', ty', u, hInvEnd, hLiveEnd hr0 rE hdr, hlcR, hcohR, htrE, htrR,
          hT, hBu, hTyS⟩
    have hTeEq : te1 = te0 := Option.some.inj
      ((loadVal_cell (by decide) hTe1).symm.trans
        (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
    subst hTeEq; exact ⟨te1, R1, hTe1, hW1⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (raw, ()) m4 => raw ≠ 0#64 →
      ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
        LkLiveHeapInv rt H_end m4 ∧ LiveExprIn H_end raw rE ∧ lkExprLC rE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
        u.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
          (.sort u)
  have hAll : ∀ i : I, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, rE0, e0', ty0', u0, hInv0, hrE0, hlc0, hcoh0, htrE0, htrR0, hT0, _, _⟩ :=
    hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨rE', hrE'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have hrEq : rE0 = rE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hrE0 hrE'
  subst hrEq
  have hwfE0 := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have huseE0 := IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0
  refine ⟨rE0, e0', ty0', hrE', hlc0, htrE0, htrR0, hwfE0, huseE0.1, fun us hus hok => ?_⟩
  obtain ⟨H_end1, rE1, e1', ty1', u1, hInv1, hrE1, _, hcoh1, htrE1, htrR1, hT1, hBu1, hTyS1⟩ :=
    hall (some ⟨us, hus, hok⟩) hr0
  have hrEq1 : rE1 = rE0 := v2Obs_liveHeapInv_expr_det hInv1 hInv' hrE1 hrE'
  subst hrEq1
  have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial
    (VLCtxDefEqCastB.refl .empty) htrE1 htrE0
    ((hLvlB us hus hok).1.top e1' e0' htrE1 htrE0) hT1
  have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial
    (VLCtxDefEqCastB.refl .empty) htrR1 htrR0
    (hcoh1.top ty1' ty0' htrR1 htrR0) hTyS1
  exact ⟨u1, hcoh1, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), hBu1, IsDefEqCastB.refl_r hEqR⟩

/-- **Fused Mode-V Adapter 2/4 (`lk_sf_v2_ad_ensure_sort`):** -/
theorem v2ModeV_adEnsureSort_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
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
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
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
    {rest : Bag} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr}
    {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [i64]}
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
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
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
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hDisj : m.inter ro.mem = ∅)
    (hsE : LiveExprIn H sortEPtr sE) (hRsE : HeapReach H (fun q => 0 < rest q) sortEPtr)
    (hRty : tyPtr = 0#64 ∨ HeapReach H (fun q => 0 < rest q) tyPtr)
    (hlcS : lkExprLC sE) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hTys : ∀ us, us.length = lps.length → okVal us →
      ∃ w : VLevel,
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] sortE'
          (.sort w))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 → ∃ u' : VLevel, u'.WF lps.length ∧
        ∀ us, us.length = lps.length → okVal us →
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  have hAd4 := tc_sfV2AdTcEnv_roDisj_has_4adapters deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  have hRsK : HeapReach H (rcSupp R_keep) sortEPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRsE
  have hRtK : tyPtr = 0#64 ∨ HeapReach H (rcSupp R_keep) tyPtr :=
    hRty.imp id (heapReach_mono_roots fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega)
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m
        (fun (raw, ()) m4 => raw ≠ 0#64 →
          ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
            LkLiveHeapInv rt H_end m4 ∧ u'.WF lps.length ∧ LiveExprIn H_end raw (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
              (.sort u'))
        (fun _ _ _ _ => False) := by
    intro us hus hok
    obtain ⟨w, hcohS, hx, hBw, hsT⟩ := hTys us hus hok
    apply hΨAd
    refine hAd4.2.1 _ m _ _ ?_
    dsimp only [lkSfAdExprCbSpec]
    refine tc_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
      fun tc mH m1 htc0 hOps48 hHk hd1 hPost => ?_
    obtain ⟨H1, hle01, hInv1, hfp1⟩ :=
      v2ModeV_enterInv hRun.2.2.2.2.1 hRef hQi hTl hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 hPost
    have hRs1 : HeapReach H1 (rcSupp R_keep) sortEPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sortEPtr hRsK
    have hRt1 : tyPtr = 0#64 ∨ HeapReach H1 (rcSupp R_keep) tyPtr :=
      hRtK.imp id fun h => UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tyPtr h
    have hs1 : LiveExprIn H1 sortEPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hsE
    have hEs := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud oc
      lkenv env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0
      hRoMatch hwfC htrC hmE).2.1 hInv1 hfp1 hRs1 hRt1 hs1 hlcS hcohS htrS hBw hx hsT
    refine tc_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hEs
      fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    rcases v2ModeV_exitInv hInv2 with
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    let e0 := lkSfTcErrToAdErr te0
    let errOut := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
    obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
      (Q := fun m4 => r ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
          LkLiveHeapInv rt H_end m4 ∧ u'.WF lps.length ∧ LiveExprIn H_end r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x'
            (.sort u'))
      htc0 hOps48
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun H_end m4 hInvEnd hLiveEnd hr0 => by
        obtain ⟨uE, u', hwfU, hduE, huL, hBu, hT⟩ := hPostR hr0
        exact ⟨H_end, uE, u', hInvEnd, hwfU, hLiveEnd hr0 (.sort uE) hduE, huL, hBu, hT⟩
    have hTeEq : te1 = te0 := Option.some.inj
      ((loadVal_cell (by decide) hTe1).symm.trans
        (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
    subst hTeEq; exact ⟨te1, R1, hTe1, hW1⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (raw, ()) m4 => raw ≠ 0#64 →
      ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
        LkLiveHeapInv rt H_end m4 ∧ u'.WF lps.length ∧ LiveExprIn H_end raw (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧ u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' (.sort u')
  have hAll : ∀ i : I, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, uE0, u0', hInv0, hwf0, hdu0, huL0, _, _⟩ := hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨uE', hdu'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have huEq0 : LkExpr.sort uE0 = .sort uE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hdu0 hdu'
  injection huEq0 with huEq0; subst huEq0
  refine ⟨u0', hwf0, fun us hus hok => ?_⟩
  obtain ⟨H_end1, uE1, u1', hInv1, _, hdu1, huL1, hBu1, hT1⟩ := hall (some ⟨us, hus, hok⟩) hr0
  have huEq1 : LkExpr.sort uE1 = .sort uE0 := v2Obs_liveHeapInv_expr_det hInv1 hInv' hdu1 hdu'
  injection huEq1 with huEq1; subst huEq1
  rw [huL0] at huL1; injection huL1 with huEq; subst huEq
  exact ⟨hBu1, hT1⟩

/-- **Fused Mode-V Adapter 3/4 (`lk_sf_v2_ad_is_prop`):** -/
theorem v2ModeV_adIsProp_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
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
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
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
    {rest : Bag} {tyPtr : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel}
    {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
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
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hDisj : m.inter ro.mem = ∅)
    (hty : LiveExprIn H tyPtr tyE) (hRty : HeapReach H (fun q => 0 < rest q) tyPtr)
    (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hTySort : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
          (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  have hAd4 := tc_sfV2AdTcEnv_roDisj_has_4adapters deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  have hRtK : HeapReach H (rcSupp R_keep) tyPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRty
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m
        (fun (r, ()) _ => r ≠ 0#32 →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort .zero))
        (fun _ _ _ _ => False) := by
    intro us hus hok
    obtain ⟨hcohTy, hTS⟩ := hTySort us hus hok
    apply hΨAd
    refine hAd4.2.2.1 _ m _ _ ?_
    dsimp only [lkSfAdIsPropSpec]
    refine tc_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
      fun tc mH m1 htc0 hOps48 hHk hd1 hPost => ?_
    obtain ⟨H1, hle01, hInv1, hfp1⟩ :=
      v2ModeV_enterInv hRun.2.2.2.2.1 hRef hQi hTl hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 hPost
    have hRt1 : HeapReach H1 (rcSupp R_keep) tyPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tyPtr hRtK
    have hty1 : LiveExprIn H1 tyPtr tyE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtK hty
    have hIp := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud oc
      lkenv env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0
      hRoMatch hwfC htrC hmE).2.2.1 hInv1 hfp1 hRt1 hty1 hlcTy hcohTy htrTy hTS
    refine tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIp
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    rcases v2ModeV_exitInv hInv2 with
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      let e0 := lkSfTcErrToAdErr te0
      let errOut := if e0 = 0#32 then 13#32 else e0
      obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
        (Q := fun _ => (0#32 : BitVec 32) ≠ 0#32 →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort .zero))
        htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun _ _ _ _ h => absurd rfl h
      have hTeEq : te1 = te0 := Option.some.inj
        ((loadVal_cell (by decide) hTe1).symm.trans
          (loadVal_cell (by decide)
            (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
      subst hTeEq; exact ⟨te1, R1, hTe1, hW1⟩
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32)
        (Q := fun _ => (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
            (.sort .zero))
        htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun _ _ _ _ hne => by
          by_cases h1 : res = 1#32
          · exact hPostR h1
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ => r ≠ 0#32 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort .zero)
  have hAll : ∀ i : I, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hus hok => hall (some ⟨us, hus, hok⟩) hne

/-- **Fused Mode-V Adapter 4/4 (`lk_sf_v2_ad_is_def_eq`):** -/
theorem v2ModeV_adIsDefEq_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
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
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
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
    {rest : Bag} {tPtr sPtr : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr}
    {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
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
    (hTc4 : v2ModeVTc4EntrySound ro Ψ_tc)
    (hDisj : m.inter ro.mem = ∅)
    (ht : LiveExprIn H tPtr tE) (hRt : HeapReach H (fun q => 0 < rest q) tPtr)
    (hs : LiveExprIn H sPtr sE) (hRs : HeapReach H (fun q => 0 < rest q) sPtr)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hTys : ∀ us, us.length = lps.length → okVal us →
      ∃ w u : VLevel,
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' (.sort w) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] s' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
            (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  have hAd4 := tc_sfV2AdTcEnv_roDisj_has_4adapters deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe
    hPresL2 hMonoL2 hB
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  have hRtK : HeapReach H (rcSupp R_keep) tPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRt
  have hRsK : HeapReach H (rcSupp R_keep) sPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRs
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m
        (fun (r, ()) _ => r ≠ 0#32 →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
              (.sort u'))
        (fun _ _ _ _ => False) := by
    intro us hus hok
    obtain ⟨w, u, hcohT, hcohS, hBw, htW, hsU⟩ := hTys us hus hok
    apply hΨAd
    refine hAd4.2.2.2 _ m _ _ ?_
    dsimp only [lkSfAdIsDefEqSpec]
    refine tc_allocTc_roDisj_step hDisj hRun (fun _ h => absurd rfl h)
      fun tc mH m1 htc0 hOps48 hHk hd1 hPost => ?_
    obtain ⟨H1, hle01, hInv1, hfp1⟩ :=
      v2ModeV_enterInv hRun.2.2.2.2.1 hRef hQi hTl hSnd0 hCmp0 (hHkMv _ _ _ hHk) hd1 hPost
    have hRt1 : HeapReach H1 (rcSupp R_keep) tPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tPtr hRtK
    have hRs1 : HeapReach H1 (rcSupp R_keep) sPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sPtr hRsK
    have ht1 : LiveExprIn H1 tPtr tE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtK ht
    have hs1 : LiveExprIn H1 sPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hs
    have hDeq := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud oc
      lkenv env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0
      hRoMatch hwfC htrC hmE).2.2.2 hInv1 hfp1 hRt1 hRs1 ht1 hs1 hlcT hlcS hcohT hcohS htrT htrS
      hBw htW hsU
    refine tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDeq
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    rcases v2ModeV_exitInv hInv2 with
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      let e0 := lkSfTcErrToAdErr te0
      let errOut := if e0 = 0#32 then 13#32 else e0
      obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut)
        (Q := fun _ => (0#32 : BitVec 32) ≠ 0#32 →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
              (.sort u'))
        htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun _ _ _ _ h => absurd rfl h
      have hTeEq : te1 = te0 := Option.some.inj
        ((loadVal_cell (by decide) hTe1).symm.trans
          (loadVal_cell (by decide)
            (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
      subst hTeEq; exact ⟨te1, R1, hTe1, hW1⟩
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32)
        (Q := fun _ => (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
              (.sort u'))
        htc0 hOps48
        ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
         tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
        fun _ _ _ _ hne => by
          by_cases h1 : res = 1#32
          · exact ⟨w, hBw, hPostR h1⟩
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ => r ≠ 0#32 →
      ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
          (.sort u')
  have hAll : ∀ i : I, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun'
    fun hne us hus hok => hall (some ⟨us, hus, hok⟩) hne

/-! ## 4. Candid `0`-Hypothesis Obstruction Certificates for MR 203's `hTcTriad` & `hChkTr` -/

/-- **Candid `0`-Hypothesis Obstruction Certificate 1
(`v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction`):**
Formally certifies BOTH obstructions showing why MR 203's raw `TcLowerCicInvH`-based `hTcTriad`
cannot be inhabited on real compiled `sfTcCompiledExtEnv Ψ_tc`:
1. Any heap invariant `invH` requiring an `rc = 1#32` leaf object `o` to remain live is refuted by
   `TcLowerCicInvH.dec_drop_ok` at `S := fun _ => False` (real `lk_dec` erases `o`).
2. `TcLowerCicInvH.isBoolTrue_sound` lacks a `HasTypeCastB` guard, so `.const Bool.true [.zero]`
   translates to `.const vNameBoolTrue [.zero] ≠ vBoolCtor true` while compiled `lk_tc_is_bool_true`
   returns `1#32`! -/
theorem v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction :
    (∀ {Frame : Type} {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
        {H : LkHeapMap} {Fr : Frame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
        {o : BitVec 64} {eo : LkHeapObj},
      H o = some eo → eo.hdr.rc = 1#32 → eo.pay.children = [] →
      (∀ H' m', invH H' Fr Δ lps k m' → ∃ obj, H' o = some obj) →
      LiveFootprint H (fun _ => False) ∧
      UnivTcDefEqDeltaWpBase.LkDecDropSafe H (fun _ => False) o ∧
      UnivTcDefEqDeltaWpBase.LkDecStep (fun _ => False) o H (H.erase o) ∧
      (∀ m', ¬ invH (H.erase o) Fr Δ lps k m')) ∧
    (∃ (eE : LkExpr) (e' : VExpr),
      eE = .const (lkStrName2 "Bool" "true") [.zero] ∧
      TrExprS VEnv.empty { constants := [], quotInit := false, trustLevel := 0 } [] .empty eE e' ∧
      e' = .const vNameBoolTrue [.zero] ∧
      e' ≠ vBoolCtor true) := by
  refine ⟨fun {Frame invH H Fr Δ lps k o eo} ho hrc1 hleaf hneed => ?_,
    .const (lkStrName2 "Bool" "true") [.zero], .const vNameBoolTrue [.zero], rfl,
    TrExprS.const (by simp [lkLevelsToVLevels, lkLevelToVLevel]), rfl, fun h => by cases h⟩
  have hStep : UnivTcDefEqDeltaWpBase.LkDecStep (fun _ => False) o H (H.erase o) :=
    UnivTcDefEqDeltaWpBase.lkDecStep_of_free ho hrc1 (fun h => h)
  refine ⟨⟨fun _ _ h _ => False.elim h, fun _ h => False.elim h⟩, ?_, hStep, fun m' hm' => ?_⟩
  · refine Or.inr (Or.inr (Or.inr ⟨eo, 0, ho, by rw [hrc1]; decide, ?_⟩))
    unfold LkWorklistDropOomSafe; rw [hleaf]; exact ⟨rfl, rfl, hStep⟩
  · obtain ⟨obj, hobj⟩ := hneed (H.erase o) m' hm'
    rw [lkHeapMap_erase_self] at hobj; cases hobj

/-- **Candid `0`-Hypothesis Obstruction Certificate 2 (`v2ModeV_hChkTr_lit_nat_obstruction`):**
Formally certifies why MR 203's `hChkTr` is obstructed on `eE = .lit (.natVal 0)` in `VEnv.empty`:
compiled `tc_infer_lit` calls `lk_lit_type` returning `.const "Nat" [] ≠ 0#64` without checking that
`Nat.zero` is declared in `env`, yet EVERY `e'` with `TrExprS VEnv.empty lkEnvEmpty [] .empty
(.lit (.natVal 0)) e'` equals `trNatLit 0 = .const vNameNatZero []` and satisfies
`e'.hasConst (fun n => (VEnv.empty.constants n).isNone) = true ≠ false`! -/
theorem v2ModeV_hChkTr_lit_nat_obstruction :
    let eE : LkExpr := .lit (.natVal 0)
    let lkenv0 : LkEnv := { constants := [], quotInit := false, trustLevel := 0 }
    lkExprLC eE ∧
    TrExprS VEnv.empty lkenv0 [] .empty eE (trNatLit 0) ∧
    (∀ e', TrExprS VEnv.empty lkenv0 [] .empty eE e' →
      e' = trNatLit 0 ∧ e'.hasConst (fun n => (VEnv.empty.constants n).isNone) = true) := by
  refine ⟨rfl, .lit, fun e' htr => ?_⟩
  cases htr
  exact ⟨rfl, by simp [trLit, trNatLit, vNatZero, VExpr.hasConst, VEnv.empty]⟩

end

#assert_std3 v2ModeVTcInvH
#assert_std3 v2ModeV_enterInv
#assert_std3 v2ModeV_exitInv
#assert_std3 v2ModeVTc4EntrySound
#assert_std3 v2ModeV_adCheck_cic_sound
#assert_std3 v2ModeV_adEnsureSort_cic_sound
#assert_std3 v2ModeV_adIsProp_cic_sound
#assert_std3 v2ModeV_adIsDefEq_cic_sound
#assert_std3 v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction
#assert_std3 v2ModeV_hChkTr_lit_nat_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv
