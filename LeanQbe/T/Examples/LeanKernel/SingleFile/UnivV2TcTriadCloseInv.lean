/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpDeclStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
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

1. **Kernel-Hook Non-Shadowing, Non-Inductive Bound-8 Env, & Cache-Soundness Predicates**:
   - `tcBound8Expr` (`.lit`/`.mdata`/`.proj`/`.fvar`/`.mvar`-free, `Quot`-arity-guarded,
     level-bounded `≤ 3`/`≤ 6` at `tcOkVal3`), `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`.
   - `v2TcEnvNoKernelHookShadow`: forbids shadowing any built-in kernel-hook root (`Nat`, `Bool`,
     `String`, `Char`, `List`, `eagerReduce`, `dontcare`) and enforces canonical `Quot*` constants.
   - `v2TcLkEnvNonIndBound8`: ensures `lkenv` contains only canonical `std3` axioms, safe bound-8
     `defn`/`thm` entries, and (when `quotInit = true`) `quotInfo` entries.
   - `v2ModeVTcCachesValid` / `v2ModeVTcCacheSound` / `v2ModeVMvTcSound`: full inductive cache
     soundness across all `LkTcState` caches (`c0`..`c4`, `s0`, `s1`) with `NameGen` freshness
     handling `0xFFFFFFFF` prefix rotation, plus `v2TdClearedOrStale` across `ed.ver` bumps.
2. **Concrete Live-Mode-V TC Invariant (`v2ModeVTcInvH`) & Closed `enter`/`exit`**:
   Carries exact structural `LkTypeChecker` invariants (`lh = 1#64`, `ln = 0#64`, `lp = 0#64`,
   `ds = 1#32`, `er = 0#32`, `lps = 0#64`, `rd = 0#64`, `mrd = 64#64`, `fl ≤ 128`, `cleanEntry`
   `te = 0#32 ∧ fl = 128#64`, `te = 0#32 → d1 = d2 = dn = 0#64`, `natMax = 134217728#64`),
   `v2AlignTcInv`, synced `td.envVer = lkTcEnvVerTag envRaw ed.ver` + `v2ModeVTcCachesValid`,
   pinned Kissat Mode-V blob (`univDecodeModeVBlobPure mv_kissat = some mvM0`) + `v2MvBlkMem` +
   `v2MvBlkCacheAt` + `SfNativeBinTableMem ro [bvSolveVerifiedBin]`, `v2AlignEnvInv` +
   `LkEnvDataReflectsLkEnv` + slot soundness/completeness, `m.inter ro.mem = ∅`, and `v2HeapInv`.
3. **Minimal Hardened 4-Entry TC Leaf (`v2ModeVTc4EntrySound`) & Fused 4-Adapter Bridges**:
   Specifies the `4` top-level compiled TC entry points (`lk_tc_check`, `lk_tc_ensure_sort`,
   `lk_tc_is_prop`, `lk_tc_is_def_eq`) on concrete `v2ModeVTcInvH` under
   `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`, `SfBudAll3ArityOk`, `SfBudAll3DefEqOk`,
   `tcBound8Expr` (for `lk_tc_check`), and `∀ i, v i ≤ 3`, wiring through `sfV2AdTcEnv_has_ad_*`,
   `lkTcStateClearCachesExt2Spec`, `v2ModeV_enterInv`, and `v2ModeV_exitInv`.
4. **Candid `0`-Hypothesis Obstruction Certificates**:
   - `v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction` & `v2ModeV_hChkTr_lit_nat_obstruction`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding SpecMono lkCps lkCps_mono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData bagOfExprMapSlots bagOfExprPsetSlots lkExprMapSlotsMem lkExprPsetSlotsMem
  lkDecodeRawLive_region_mem_base)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots lkHeapLeOn_reach_trans)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
  lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (rcSupp rcAdd1 heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH liveFootprint_reach)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC sfTcNonRecDepth sfTcSound_steps_le_C
  lkTcFullRecMod_fns_sub_l2 lkTcFullRecEnv_le_semL2)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullCicSound
open UnivTcCacheExitBase (lkTcStateClearCachesExt2Spec lkTcStateClearCachesExt2Spec_mono
  v2_exprMap_clear_step v2_exprPset_clear_step)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2AccelSoundL2Lift (sfV2CanonΓ1bOf sfV2TcCompiledLiftCore)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2AllocTcSpec_mono lkSfV2ClampMrd
  lkSfV2ClampFuel)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  lkTcClearErrExtCoreSpec sfV2AdBridge_tcInit_mono sfV2AdBridge_tcMem_to_region120)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_ext2)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2BagOfOptPtr
  v2BagOfTcTmp)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2SoundStepLeafCloseDet (LkLiveHeapInvCoreAt lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_name_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_mvBlkMem_mono dl_tc_mem_base
  dl_env_mem_base dl_tc_cacheBufs_mem dl_cell64_base dl_region_split dl_reg_join)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2NonIndTcBridgeBase
open UnivV2GfNonIndCloseWalk (gfNi_ed_reflect_mono)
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

public theorem tc_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact tc_mTcEnsureErr_mono hs fun m' => hi _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => hi _ _ (hk2 r m2 hp2)⟩

public theorem tc_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (hi : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact tc_mTcEnsureErr_mono hs fun m' => hi _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact hi _ _ hs

public theorem tc_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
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

private theorem tc_clearCaches_ext2_mono : SpecMono lkTcStateClearCachesExt2Spec :=
  lkTcStateClearCachesExt2Spec_mono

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

/-! ## 1. Domain, Kernel-Hook Non-Shadowing, & Inductive Cache-Soundness Predicates -/

public section

/-- Monotone upper bound on `LkLevel` evaluation when every universe parameter evaluates to `≤ 3`.
-/
@[expose] def tcEvalLevel3 : LkLevel → Nat
  | .zero => 0
  | .succ u => tcEvalLevel3 u + 1
  | .max u v => Nat.max (tcEvalLevel3 u) (tcEvalLevel3 v)
  | .imax u v => Nat.max (tcEvalLevel3 u) (tcEvalLevel3 v)
  | .param _ => 3
  | .mvar _ => 99

/-- Non-empty `okVal` predicate permitting all universe-parameter valuations `≤ 3` (NEVER `False`!).
-/
@[expose] def tcOkVal3 (us : List Nat) : Prop :=
  ∀ x ∈ us, x ≤ 3

/-- Length-agnostic `okConst` budget invariant for all non-`Quot` constants plus exact `Quot`
arity (matching `budQuot8`, `budAx8`, `budDefn8 ... tcOkVal3`, `budThm8 ... tcOkVal3` 1-to-1!). -/
@[expose] def SfBudAll3ArityOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ c, env.constants c ≠ none → ∀ us, tcOkVal3 us →
    ((c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) → us.length = 1) →
    (c = vNameQuotLift → us.length = 2) →
    bud.okConst c us

/-- Inductive `okDefEq` budget invariant ensuring EVERY definitional equality rule in `env.defeqs`
is budgeted by `bud.okDefEq` at all valuations `tcOkVal3 us` (`∀ x ∈ us, x ≤ 3`). -/
@[expose] def SfBudAll3DefEqOk (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ df, env.defeqs df → ∀ us, us.length = df.uvars → tcOkVal3 us → bud.okDefEq df us

/-- Exact `Quot`-arity guard for `.const nm ls` (only constrains the 4 kernel `Quot*` names). -/
@[expose] def tcQuotConstArityOk (nm : LkName) (ls : List LkLevel) : Bool :=
  if nm == lkStrName1 "Quot" || nm == lkStrName2 "Quot" "mk" || nm == lkStrName2 "Quot" "ind" then
    decide (ls.length = 1)
  else if nm == lkStrName2 "Quot" "lift" then
    decide (ls.length = 2)
  else true

/-- Exact decidable `.lit`/`.mdata`/`.proj`/`.fvar`/`.mvar`-free, `Quot`-arity-guarded,
`Sort 0..8`-bounded expression predicate guaranteeing `TrExprCohSub` AND
`LkExprLevelsBound (fun k => k ≤ 8) bud env lps v e` for every `v` with `∀ i, v i ≤ 3`. -/
@[expose] def tcBound8Expr : LkExpr → Bool
  | .bvar _ => true
  | .sort u => decide (tcEvalLevel3 u ≤ 6)
  | .const nm ls => tcQuotConstArityOk nm ls && ls.all fun l => decide (tcEvalLevel3 l ≤ 3)
  | .app f a => tcBound8Expr f && tcBound8Expr a
  | .lam _ d b _ => tcBound8Expr d && tcBound8Expr b
  | .forallE _ d b _ => tcBound8Expr d && tcBound8Expr b
  | .letE _ t val b _ => tcBound8Expr t && tcBound8Expr val && tcBound8Expr b
  | .mdata _ _ | .fvar _ | .mvar _ | .lit _ | .proj _ _ _ => false

/-- Root string component of an `LkName` (`none` for `.anonymous` or numeric-rooted names). -/
@[expose] def lkNameRootStr : LkName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => lkNameRootStr p
  | .num p _ => lkNameRootStr p

/-- Root string component of a `VName` (`none` for `.anonymous` or numeric-rooted names). -/
@[expose] def vNameRootStr : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str p _ => vNameRootStr p
  | .num p _ => vNameRootStr p

theorem vNameRootStr_lkNameToVName :
    ∀ nm : LkName, vNameRootStr (lkNameToVName nm) = lkNameRootStr nm
  | .anonymous => rfl
  | .str .anonymous _ => rfl
  | .str (.str p s) _ => vNameRootStr_lkNameToVName (.str p s)
  | .str (.num p n) _ => vNameRootStr_lkNameToVName (.num p n)
  | .num p _ => vNameRootStr_lkNameToVName p

/-- Root namespaces reserved for built-in kernel hooks (`Nat`, `Bool`, `String`, `Char`, `List`,
`eagerReduce`, `dontcare`) so non-inductive user declarations can never collide with
`lk_tc_is_bool_true`, `lk_name_is_nat_op`, `lk_tc_is_nat_zero`/`succ`, `lk_is_str_oflist_app`,
`lk_lit_type`, `lk_tc_is_eager_reduce`, or `lk_tc_mk_dont_care`. -/
@[expose] def v2TcKernelHookRoots : List (List UInt8) :=
  ["Nat", "Bool", "String", "Char", "List", "eagerReduce", "dontcare"].map
    (fun s => s.toUTF8.toList)

/-- Decidable non-shadowing guard on an `LkName`. -/
@[expose] def tcNameNoKernelHookShadow (nm : LkName) : Bool :=
  match lkNameRootStr nm with
  | none => true
  | some r => !v2TcKernelHookRoots.contains r

/-- Environment-level kernel-hook non-shadowing invariant:
1. No declared constant in `env` has a root in `v2TcKernelHookRoots`.
2. All four `Quot` hook constants (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`), if declared in
   `env`, have their exact canonical `VConstant` declarations and `lkenv.quotInit = true`. -/
@[expose] def v2TcEnvNoKernelHookShadow (lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  (∀ nm, env.constants nm ≠ none →
    match vNameRootStr nm with
    | none => True
    | some r => r ∉ v2TcKernelHookRoots) ∧
  (env.constants vNameQuot = none ∨
    (lkenv.quotInit = true ∧ env.constants vNameQuot = some ⟨1, vQuotType⟩)) ∧
  (env.constants vNameQuotMk = none ∨
    (lkenv.quotInit = true ∧ env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)) ∧
  (env.constants vNameQuotLift = none ∨
    (lkenv.quotInit = true ∧ env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)) ∧
  (env.constants vNameQuotInd = none ∨
    (lkenv.quotInit = true ∧ env.constants vNameQuotInd = some ⟨1, vQuotIndType⟩))

/-- Non-inductive bound-8 `LkEnv` shape invariant: every entry in `lkenv` is a canonical axiom,
safe bound-8 `defn`, bound-8 `thm`, or (when `quotInit = true`) `quotInfo` — ruling out rogue
`.inductInfo`/`.ctorInfo`/`.recInfo`/`.opaqueInfo` entries in `lkenv`. -/
@[expose] def v2TcLkEnvNonIndBound8 (lkenv : LkEnv) : Prop :=
  ∀ nm ci, lkenv.find? nm = some ci →
    match ci with
    | .axInfo av => tcBound8Expr av.toConstantVal.type = true ∧ lkExprLC av.toConstantVal.type
    | .defnInfo dv => dv.safety = .safeDef ∧
        tcBound8Expr dv.toConstantVal.type = true ∧ lkExprLC dv.toConstantVal.type ∧
        tcBound8Expr dv.value = true ∧ lkExprLC dv.value
    | .thmInfo tv =>
        tcBound8Expr tv.toConstantVal.type = true ∧ lkExprLC tv.toConstantVal.type ∧
        tcBound8Expr tv.value = true ∧ lkExprLC tv.value
    | .quotInfo qv => lkenv.quotInit = true ∧
        tcBound8Expr qv.toConstantVal.type = true ∧ lkExprLC qv.toConstantVal.type
    | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => False

/-- Closedness w.r.t. free variables (`fvar`-free). -/
@[expose] def lkExprNoFVar : LkExpr → Bool
  | .fvar _ => false
  | .bvar _ | .sort _ | .const _ _ | .mvar _ | .lit _ => true
  | .app f a => lkExprNoFVar f && lkExprNoFVar a
  | .lam _ d b _ | .forallE _ d b _ => lkExprNoFVar d && lkExprNoFVar b
  | .letE _ t val b _ => lkExprNoFVar t && lkExprNoFVar val && lkExprNoFVar b
  | .mdata _ ch | .proj _ _ ch => lkExprNoFVar ch

/-- Absence of `.mdata` wrappers anywhere in an `LkExpr`. -/
@[expose] def lkExprNoMData : LkExpr → Bool
  | .mdata _ _ => false
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => lkExprNoMData f && lkExprNoMData a
  | .lam _ d b _ | .forallE _ d b _ => lkExprNoMData d && lkExprNoMData b
  | .letE _ t val b _ => lkExprNoMData t && lkExprNoMData val && lkExprNoMData b
  | .proj _ _ ch => lkExprNoMData ch

theorem tc_bound8Expr_noMData : ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoMData e = true := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ => intro _; rfl
  | app f a ihf iha =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoMData, ihf h.1, iha h.2]
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoMData, ihd h.1, ihb h.2]
  | letE _ t val b _ iht ihv ihb =>
    intro h; simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoMData, iht h.1.1, ihv h.1.2, ihb h.2]
  | mdata _ _ | fvar _ | mvar _ | lit _ | proj _ _ _ => intro h; simp [tcBound8Expr] at h

/-- Strict non-descendant predicate w.r.t. a `NameGen` rotation root. -/
@[expose] def lkNameNotUnder (root : LkName) : LkName → Prop
  | .anonymous => True
  | .str p _ => p ≠ root ∧ lkNameNotUnder root p
  | .num p _ => p ≠ root ∧ lkNameNotUnder root p

/-- `NameGen` freshness predicate: `nm` can never be emitted by `lk_ngen_next` starting from
`(pfx, idx)`, even across `0xFFFFFFFF` prefix rotations. -/
@[expose] def lkNameGenFresh (pfx : LkName) (idx : Nat) (nm : LkName) : Prop :=
  (∀ j, nm = .num pfx j → j < idx) ∧ lkNameNotUnder (.num pfx 0xFFFFFFFF) nm

/-- Every `.fvar` occurring in `e` is `lkNameGenFresh pfx idx`. -/
@[expose] def lkExprFVarsGenFresh (pfx : LkName) (idx : Nat) : LkExpr → Prop
  | .fvar nm => lkNameGenFresh pfx idx nm
  | .bvar _ | .sort _ | .const _ _ | .mvar _ | .lit _ => True
  | .app f a => lkExprFVarsGenFresh pfx idx f ∧ lkExprFVarsGenFresh pfx idx a
  | .lam _ d b _ | .forallE _ d b _ =>
      lkExprFVarsGenFresh pfx idx d ∧ lkExprFVarsGenFresh pfx idx b
  | .letE _ t val b _ =>
      lkExprFVarsGenFresh pfx idx t ∧ lkExprFVarsGenFresh pfx idx val ∧
      lkExprFVarsGenFresh pfx idx b
  | .mdata _ ch | .proj _ _ ch => lkExprFVarsGenFresh pfx idx ch

/-- All 7 caches of `td` have zero occupied slots. -/
@[expose] def v2ModeVTcCacheEmpty (td : LkDecodeTcStateData) : Prop :=
  (∀ s ∈ td.c0.slots, s.st ≠ 1#32) ∧ (∀ s ∈ td.c1.slots, s.st ≠ 1#32) ∧
  (∀ s ∈ td.c2.slots, s.st ≠ 1#32) ∧ (∀ s ∈ td.c3.slots, s.st ≠ 1#32) ∧
  (∀ s ∈ td.c4.slots, s.st ≠ 1#32) ∧
  (∀ s ∈ td.s0.slots, s.st ≠ 1#64) ∧ (∀ s ∈ td.s1.slots, s.st ≠ 1#64)

/-- Soundness predicate for a WHNF/unfold cache map (`c2`, `c3`, `c4`). -/
@[expose] def v2ModeVTcWhnfMapValid
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (pfxNm : LkName) (ngIdx : Nat)
    (H : LkHeapMap) (mp : LkDecodeExprMapData) : Prop :=
  ∀ s ∈ mp.slots, s.st = 1#32 →
    ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
      lkExprFVarsGenFresh pfxNm ngIdx kE ∧ lkExprFVarsGenFresh pfxNm ngIdx vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (lkExprNoFVar kE = true → lkExprLC kE →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty kE →
        ∀ k' T, TrExprS env lkenv lps .empty kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T →
          ∃ v', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty vE ∧
            TrExprS env lkenv lps .empty vE v' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' v' T)

/-- Full inductive cache-soundness invariant across all 7 caches of an `LkTcState`
(`c0 = infer_type_chk`, `c1 = infer_type_inf`, `c2 = whnf_core_cache`, `c3 = whnf_cache`,
`c4 = unfold_cache`, `s0 = defeq_success`, `s1 = defeq_failure`). -/
@[expose] def v2ModeVTcCachesValid
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (pfxNm : LkName)
    (H : LkHeapMap) (td : LkDecodeTcStateData) : Prop :=
  -- `c0` (`infer_type_chk`):
  (∀ s ∈ td.c0.slots, s.st = 1#32 →
    ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
      lkExprFVarsGenFresh pfxNm td.ngIdx.toNat kE ∧ lkExprFVarsGenFresh pfxNm td.ngIdx.toNat vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (lkExprNoFVar kE = true →
        TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H .empty kE s.val)) ∧
  -- `c1` (`infer_type_inf`):
  (∀ s ∈ td.c1.slots, s.st = 1#32 →
    ∀ kE vE, LiveExprIn H s.key kE → LiveExprIn H s.val vE →
      lkExprFVarsGenFresh pfxNm td.ngIdx.toNat kE ∧ lkExprFVarsGenFresh pfxNm td.ngIdx.toNat vE ∧
      lkExprNoMData kE = true ∧ lkExprNoMData vE = true ∧
      (∀ uE, kE = .sort uE → vE = .sort (.succ uE)) ∧
      (lkExprNoFVar kE = true →
        (∀ k' T, TrExprS env lkenv lps .empty kE k' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T →
          ∃ r', lkExprNoFVar vE = true ∧ lkExprLC vE ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty vE ∧
            TrExprS env lkenv lps .empty vE r' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' r') ∧
        ((∃ k' T, TrExprS env lkenv lps .empty kE k' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] k' T) →
         (∀ uE u', lkStripMData kE = .sort uE → lkLevelToVLevel lps uE = some u' →
           u'.eval v + 2 ≤ 8) →
         TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H .empty kE s.val))) ∧
  -- `c2` (`whnf_core_cache`), `c3` (`whnf_cache`), `c4` (`unfold_cache`):
  v2ModeVTcWhnfMapValid bud env oc lkenv lps v pfxNm td.ngIdx.toNat H td.c2 ∧
  v2ModeVTcWhnfMapValid bud env oc lkenv lps v pfxNm td.ngIdx.toNat H td.c3 ∧
  v2ModeVTcWhnfMapValid bud env oc lkenv lps v pfxNm td.ngIdx.toNat H td.c4 ∧
  -- `s0` (`defeq_success`):
  (∀ s ∈ td.s0.slots, s.st = 1#64 →
    ∀ aE bE, LiveExprIn H s.a aE → LiveExprIn H s.b bE →
      lkExprFVarsGenFresh pfxNm td.ngIdx.toNat aE ∧ lkExprFVarsGenFresh pfxNm td.ngIdx.toNat bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true ∧
      (lkExprNoFVar aE = true → lkExprNoFVar bE = true → lkExprLC aE → lkExprLC bE →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty aE →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty bE →
        (∀ a' b' w u, TrExprS env lkenv lps .empty aE a' → TrExprS env lkenv lps .empty bE b' →
          w.eval v ≤ 8 →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' (.sort w) →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] b' (.sort u) →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' b' (.sort w)) ∧
        (∀ a' b' A, TrExprS env lkenv lps .empty aE a' → TrExprS env lkenv lps .empty bE b' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' A →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] b' A →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] a' b' A))) ∧
  -- `s1` (`defeq_failure`):
  (∀ s ∈ td.s1.slots, s.st = 1#64 →
    ∀ aE bE, LiveExprIn H s.a aE → LiveExprIn H s.b bE →
      lkExprFVarsGenFresh pfxNm td.ngIdx.toNat aE ∧ lkExprFVarsGenFresh pfxNm td.ngIdx.toNat bE ∧
      lkExprNoMData aE = true ∧ lkExprNoMData bE = true)

/-- Version-aware cache soundness for `td`: vacuously true on version mismatch (where
`lk_sf_v2_sync_ctx_env` / `lk_tc_sync_env` clears all caches), and full `v2ModeVTcCachesValid`
when synced to `(envRaw, ed.ver)`. -/
@[expose] def v2ModeVTcCacheSound
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (H : LkHeapMap) (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
  ∃ pfxNm : LkName, LiveNameIn H td.ngPfx pfxNm ∧
    v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td

/-- Loop-carried version/empty invariant across `add_decl` steps: either all 7 caches of `td` are
empty, or `td.envVer` is stamped with a strictly older version `ver0 < ed.ver.toNat`. -/
@[expose] def v2TdClearedOrStale (envRaw : BitVec 64) (ed : LkDecodeEnvData)
    (td : LkDecodeTcStateData) : Prop :=
  v2ModeVTcCacheEmpty td ∨
  ∃ ver0 : Nat, ver0 < ed.ver.toNat ∧ td.envVer = lkTcEnvVerTag envRaw (BitVec.ofNat 64 ver0)

/-- Mode-V internal `mvTc` cache soundness: either bound to a different `mvEnv ≠ envRaw`, cleared
or stale w.r.t. `ed.ver`, or synced to `(envRaw, ed.ver)` with full `v2ModeVTcCachesValid`. -/
@[expose] def v2ModeVMvTcSound
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (H : LkHeapMap) (mvEnv : BitVec 64)
    (mvTc : LkDecodeTcStateData) : Prop :=
  mvEnv ≠ envRaw ∨
  v2TdClearedOrStale envRaw ed mvTc ∨
  (mvTc.envVer = lkTcEnvVerTag envRaw ed.ver ∧
    ∃ mvPfx : LkName, LiveNameIn H mvTc.ngPfx mvPfx ∧
      v2ModeVTcCachesValid bud env oc lkenv lps v mvPfx H mvTc)

/-- Memory-level Mode-V `mvTc` cache soundness at `blk` inside memory `m`. -/
@[expose] def v2MvBlkCacheAt
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (envRaw blk rt : BitVec 64)
    (ed : LkDecodeEnvData) (H : LkHeapMap) (ext : AllocMap) (m : Mem 64) : Prop :=
  ∃ mvEnv mvTc Rmv,
    sfSafeTcInv (H, ext) blk mvEnv mvTc ∧
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ Rmv) m ∧
    v2ModeVMvTcSound bud env oc lkenv lps v envRaw ed H mvEnv mvTc

/-- Loop-level Mode-V `mvTc` cleared-or-stale invariant at `blk` inside `mH`. -/
@[expose] def v2MvBlkCacheClearedOrStale
    (envRaw blk rt : BitVec 64) (ed : LkDecodeEnvData)
    (H : LkHeapMap) (ext : AllocMap) (mH : Mem 64) : Prop :=
  ∃ mvEnv mvTc Rmv,
    sfSafeTcInv (H, ext) blk mvEnv mvTc ∧
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ Rmv) mH ∧
    (mvEnv ≠ envRaw ∨ v2TdClearedOrStale envRaw ed mvTc)

theorem v2ModeVTcCacheEmpty_init (ngPfx envVer : BitVec 64) :
    v2ModeVTcCacheEmpty (LkDecodeTcStateData.init ngPfx envVer) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h)⟩

theorem v2ModeVTcCacheEmpty_to_cachesValid
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {pfxNm : LkName}
    {H : LkHeapMap} {td : LkDecodeTcStateData} (h : v2ModeVTcCacheEmpty td) :
    v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td :=
  ⟨fun s hs hst => absurd hst (h.1 s hs),
   fun s hs hst => absurd hst (h.2.1 s hs),
   fun s hs hst => absurd hst (h.2.2.1 s hs),
   fun s hs hst => absurd hst (h.2.2.2.1 s hs),
   fun s hs hst => absurd hst (h.2.2.2.2.1 s hs),
   fun s hs hst => absurd hst (h.2.2.2.2.2.1 s hs),
   fun s hs hst => absurd hst (h.2.2.2.2.2.2 s hs)⟩

theorem v2TdClearedOrStale_to_cacheSound
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {envRaw stRaw : BitVec 64}
    {ed : LkDecodeEnvData} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
    (henvNe : envRaw ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (h : v2TdClearedOrStale envRaw ed td) :
    v2ModeVTcCacheSound bud env oc lkenv lps v envRaw ed H td := by
  rcases h with hEmp | ⟨ver0, hlt, hEq⟩
  · obtain ⟨pfxNm, _, hPfx⟩ := hTc.2.2.1
    exact Or.inr ⟨pfxNm, hPfx, v2ModeVTcCacheEmpty_to_cachesValid hEmp⟩
  · left; rw [hEq]; intro hBad
    unfold lkTcEnvVerTag at hBad; rw [ite_eq_right henvNe, ite_eq_right henvNe] at hBad
    have hBv : BitVec.ofNat 64 ver0 = ed.ver := by
      have := congrArg (· ^^^ (envRaw * 0x9E3779B97F4A7C15#64)) hBad
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
    have hNat := congrArg BitVec.toNat hBv
    have hlt64 : ver0 < 2 ^ 64 := Nat.lt_trans hlt ed.ver.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hNat; omega

theorem v2MvBlkCacheClearedOrStale_to_at
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {envRaw blk rt : BitVec 64}
    {ed : LkDecodeEnvData} {H : LkHeapMap} {ext : AllocMap} {mH m : Mem 64} {R : Mem 64 → Prop}
    (hm : (Eq mH ⋆ R) m) (h : v2MvBlkCacheClearedOrStale envRaw blk rt ed H ext mH) :
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext m := by
  obtain ⟨mvEnv, mvTc, Rmv, hTc, hmH, hSt⟩ := h
  have hM := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) hm
  exact ⟨mvEnv, mvTc, Rmv ⋆ R, hTc, by fperm hM, hSt.imp id Or.inl⟩

theorem v2TdClearedOrStale_of_ver_lt {envRaw : BitVec 64} {ed ed' : LkDecodeEnvData}
    {td : LkDecodeTcStateData} (hLt : ed.ver.toNat < ed'.ver.toNat)
    (h : v2TdClearedOrStale envRaw ed td ∨ td.envVer = lkTcEnvVerTag envRaw ed.ver) :
    v2TdClearedOrStale envRaw ed' td := by
  rcases h with (hEmp | ⟨v0, hv0, hEq⟩) | hEq
  · exact Or.inl hEmp
  · exact Or.inr ⟨v0, Nat.lt_trans hv0 hLt, hEq⟩
  · exact Or.inr ⟨ed.ver.toNat, hLt, by simpa using hEq⟩

theorem v2ModeVMvTcSound_of_ver_lt
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {envRaw mvEnv : BitVec 64}
    {ed ed' : LkDecodeEnvData} {H : LkHeapMap} {mvTc : LkDecodeTcStateData}
    (hLt : ed.ver.toNat < ed'.ver.toNat)
    (h : v2ModeVMvTcSound bud env oc lkenv lps v envRaw ed H mvEnv mvTc) :
    mvEnv ≠ envRaw ∨ v2TdClearedOrStale envRaw ed' mvTc := by
  rcases h with hNe | hSt | ⟨hVer, _⟩
  · exact Or.inl hNe
  · exact Or.inr (v2TdClearedOrStale_of_ver_lt hLt (Or.inl hSt))
  · exact Or.inr (v2TdClearedOrStale_of_ver_lt hLt (Or.inr hVer))

end

private theorem tc_exprMap_bag_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold bagOfExprMapSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#32
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩

private theorem tc_exprPset_bag_pos {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hs : s ∈ ss) (hst : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hs
  | cons a as ih =>
    unfold bagOfExprPsetSlots
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases ha : a.st = 1#64
      · rw [ite_eq_left ha]; dsimp only [bagAdd]; omega
      · rw [ite_eq_right ha]; exact ⟨h1, h2⟩

public theorem tc_cachesValid_mono_on
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {pfxNm : LkName}
    {H H' : LkHeapMap} {ext : AllocMap} {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hwf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H')
    (hV : v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td) :
    v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H' td := by
  have hMapBack : ∀ {mp : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) mp →
      (∀ q, 0 < mp.bag q → 0 < td.bag q) →
      ∀ s ∈ mp.slots, s.st = 1#32 → ∀ kE vE,
        LiveExprIn H' s.key kE → LiveExprIn H' s.val vE →
        LiveExprIn H s.key kE ∧ LiveExprIn H s.val vE ∧
        HeapReach H (rcSupp td.bag) s.key ∧ HeapReach H (rcSupp td.bag) s.val := by
    intro mp hM hSub s hs hst kE vE hk' hv'
    have hes : mp.es ≠ 0#64 := fun h0 => by rw [(hM.1 h0).2.2.1] at hs; cases hs
    obtain ⟨⟨k0, hk0⟩, ⟨v0, hv0⟩⟩ := (hM.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hpos := tc_exprMap_bag_pos hs hst
    have hRk : HeapReach H (rcSupp td.bag) s.key := TwoZoneReach.root (hSub _ hpos.1)
    have hRv : HeapReach H (rcSupp td.bag) s.val := TwoZoneReach.root (hSub _ hpos.2)
    rw [liveExprIn_func hwf' hk' (liveExprIn_mono_on hle (heapClosed_reach _ _) hRk hk0),
        liveExprIn_func hwf' hv' (liveExprIn_mono_on hle (heapClosed_reach _ _) hRv hv0)]
    exact ⟨hk0, hv0, hRk, hRv⟩
  have hPsetBack : ∀ {sp : LkDecodeExprPsetData}, sfSafeExprPsetInv (H, ext) sp →
      (∀ q, 0 < sp.bag q → 0 < td.bag q) →
      ∀ s ∈ sp.slots, s.st = 1#64 → ∀ aE bE,
        LiveExprIn H' s.a aE → LiveExprIn H' s.b bE →
        LiveExprIn H s.a aE ∧ LiveExprIn H s.b bE := by
    intro sp hP hSub s hs hst aE bE ha' hb'
    have hes : sp.es ≠ 0#64 := fun h0 => by rw [(hP.1 h0).2.2.1] at hs; cases hs
    obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (hP.2 hes).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hpos := tc_exprPset_bag_pos hs hst
    have hRa : HeapReach H (rcSupp td.bag) s.a := TwoZoneReach.root (hSub _ hpos.1)
    have hRb : HeapReach H (rcSupp td.bag) s.b := TwoZoneReach.root (hSub _ hpos.2)
    rw [liveExprIn_func hwf' ha' (liveExprIn_mono_on hle (heapClosed_reach _ _) hRa ha0),
        liveExprIn_func hwf' hb' (liveExprIn_mono_on hle (heapClosed_reach _ _) hRb hb0)]
    exact ⟨ha0, hb0⟩
  have hWhnf : ∀ {mp : LkDecodeExprMapData}, sfSafeExprMapInv (H, ext) mp →
      (∀ q, 0 < mp.bag q → 0 < td.bag q) →
      v2ModeVTcWhnfMapValid bud env oc lkenv lps v pfxNm td.ngIdx.toNat H mp →
      v2ModeVTcWhnfMapValid bud env oc lkenv lps v pfxNm td.ngIdx.toNat H' mp :=
    fun hM hSub hW s hs hst kE vE hk' hv' =>
      let ⟨hk, hv, _, _⟩ := hMapBack hM hSub s hs hst kE vE hk' hv'; hW s hs hst kE vE hk hv
  refine ⟨fun s hs hst kE vE hk' hv' => ?_, fun s hs hst kE vE hk' hv' => ?_,
    hWhnf hTc.2.2.2.2.2.1 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) hV.2.2.1,
    hWhnf hTc.2.2.2.2.2.2.1 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hV.2.2.2.1,
    hWhnf hTc.2.2.2.2.2.2.2.1 (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega)
      hV.2.2.2.2.1,
    fun s hs hst aE bE ha' hb' =>
      let ⟨ha, hb⟩ := hPsetBack hTc.2.2.2.2.2.2.2.2.1
        (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst aE bE ha' hb'
      hV.2.2.2.2.2.1 s hs hst aE bE ha hb,
    fun s hs hst aE bE ha' hb' =>
      let ⟨ha, hb⟩ := hPsetBack hTc.2.2.2.2.2.2.2.2.2
        (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst aE bE ha' hb'
      hV.2.2.2.2.2.2 s hs hst aE bE ha hb⟩
  · obtain ⟨hk, hv, _, hRv⟩ := hMapBack hTc.2.2.2.1
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst kE vE hk' hv'
    obtain ⟨hf1, hf2, hm1, hm2, hp⟩ := hV.1 s hs hst kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, fun hnf => (hp hnf).mono_on hle (heapClosed_reach _ _) hRv⟩
  · obtain ⟨hk, hv, _, hRv⟩ := hMapBack hTc.2.2.2.2.1
      (fun q hq => by unfold LkDecodeTcStateData.bag bagAdd; omega) s hs hst kE vE hk' hv'
    obtain ⟨hf1, hf2, hm1, hm2, hso, hp⟩ := hV.2.1 s hs hst kE vE hk hv
    exact ⟨hf1, hf2, hm1, hm2, hso, fun hnf =>
      ⟨(hp hnf).1, fun hwt hsu => ((hp hnf).2 hwt hsu).mono_on hle (heapClosed_reach _ _) hRv⟩⟩

private theorem tc_tcState_sameMem_eq
    {rt stRaw env1 env2 : BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw env1 td1) (hTc2 : sfSafeTcInv (H2, ext2) stRaw env2 td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt 0#64 env1 ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt 0#64 env2 ⋆ R2) m) :
    env1 = env2 ∧ td1.ngPfx = td2.ngPfx ∧ td1.ngIdx = td2.ngIdx ∧ td1.envVer = td2.envVer ∧
    td1.c0.slots = td2.c0.slots ∧ td1.c1.slots = td2.c1.slots ∧ td1.c2.slots = td2.c2.slots ∧
    td1.c3.slots = td2.c3.slots ∧ td1.c4.slots = td2.c4.slots ∧
    td1.s0.slots = td2.s0.slots ∧ td1.s1.slots = td2.s1.slots := by
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m → (cell64 a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m → (cell (t := i32) a v2 ⋆ P2) m → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell (by decide) ha).symm.trans (loadVal_cell (by decide) hb))
  have hMapEq : ∀ (mp1 mp2 : LkDecodeExprMapData) (off : BitVec 64) (P1 P2 : Mem 64 → Prop),
      sfSafeExprMapInv (H1, ext1) mp1 → sfSafeExprMapInv (H2, ext2) mp2 →
      (mp1.mem (H1, ext1) off ⋆ P1) m → (mp2.mem (H2, ext2) off ⋆ P2) m →
      mp1.slots = mp2.slots := by
    intro mp1 mp2 off P1 P2 h1 h2 ha hb
    have hdr : ∀ (H0 : LkHeapMap) (e0 : AllocMap) (mp : LkDecodeExprMapData) (P : Mem 64 → Prop),
        (mp.mem (H0, e0) off ⋆ P) m →
        ∃ P', (lkExprMapMem off mp.es mp.cap mp.len ⋆
          (if mp.es = 0#64 then emp else lkExprMapSlotsMem mp.es mp.slots) ⋆ P') m := by
      intro H0 e0 mp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
      unfold LkDecodeExprMapData.mem at hA; by_cases hes : mp.es = 0#64
      · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
        exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
      · rw [ite_eq_right hes] at hA ⊢; cases htk : mp.tokEs with
        | none => rw [htk] at hA; exact False.elim hA
        | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                    exact ⟨_, by fperm t⟩
    obtain ⟨P1', h1'⟩ := hdr H1 ext1 mp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr H2 ext2 mp2 P2 hb
    unfold lkExprMapMem at h1' h2'
    have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
    have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
    by_cases hes : mp1.es = 0#64
    · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
    · have hes2 : mp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
      rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
      have hLen : mp1.slots.length = mp2.slots.length := by
        rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
      have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
          s1.length = s2.length → (lkExprMapSlotsMem base s1 ⋆ Q1) m →
          (lkExprMapSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 Q1 Q2 hl hx hy; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            unfold lkExprMapSlotsMem at hx hy; rcases a with ⟨a0, a1, a2, a3⟩
            rcases b with ⟨b0, b1, b2, b3⟩; unfold LkExprMapSlot.atPtr at hx hy; dsimp only at hx hy
            have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
            have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
            have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
            have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
            subst e0 e1 e2 e3; exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
      exact aux hLen (by fperm h1') (by fperm h2')
  have hPsetEq : ∀ (sp1 sp2 : LkDecodeExprPsetData) (off : BitVec 64) (P1 P2 : Mem 64 → Prop),
      sfSafeExprPsetInv (H1, ext1) sp1 → sfSafeExprPsetInv (H2, ext2) sp2 →
      (sp1.mem (H1, ext1) off ⋆ P1) m → (sp2.mem (H2, ext2) off ⋆ P2) m →
      sp1.slots = sp2.slots := by
    intro sp1 sp2 off P1 P2 h1 h2 ha hb
    have hdr : ∀ (H0 : LkHeapMap) (e0 : AllocMap) (sp : LkDecodeExprPsetData) (P : Mem 64 → Prop),
        (sp.mem (H0, e0) off ⋆ P) m →
        ∃ P', (lkExprPsetMem off sp.es sp.cap sp.len ⋆
          (if sp.es = 0#64 then emp else lkExprPsetSlotsMem sp.es sp.slots) ⋆ P') m := by
      intro H0 e0 sp P hx; obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp hx
      unfold LkDecodeExprPsetData.mem at hA; by_cases hes : sp.es = 0#64
      · rw [ite_eq_left hes] at hA ⊢; rw [sep_emp, hes]
        exact ⟨Eq mB, sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2, rfl⟩⟩
      · rw [ite_eq_right hes] at hA ⊢; cases htk : sp.tokEs with
        | none => rw [htk] at hA; exact False.elim hA
        | some _ => rw [htk] at hA; have t := sep_iff.mpr ⟨mA, mB, hu, hd, hA.2.2.2, rfl⟩
                    exact ⟨_, by fperm t⟩
    obtain ⟨P1', h1'⟩ := hdr H1 ext1 sp1 P1 ha; obtain ⟨P2', h2'⟩ := hdr H2 ext2 sp2 P2 hb
    unfold lkExprPsetMem at h1' h2'
    have hEs := eq64 (a := off) (by fperm h1') (by fperm h2')
    have hCap := eq64 (a := off + 8#64) (by fperm h1') (by fperm h2')
    by_cases hes : sp1.es = 0#64
    · rw [(h1.1 hes).2.2.1, (h2.1 (hEs.symm.trans hes)).2.2.1]
    · have hes2 : sp2.es ≠ 0#64 := fun h => hes (hEs.trans h)
      rw [ite_eq_right hes] at h1'; rw [ite_eq_right hes2, ← hEs] at h2'
      have hLen : sp1.slots.length = sp2.slots.length := by
        rw [(h1.2 hes).2.2.2.2.2.2.1, (h2.2 hes2).2.2.2.2.2.2.1, hCap]
      have aux : ∀ {base : BitVec 64} {s1 s2 : List LkExprPsetSlot} {Q1 Q2 : Mem 64 → Prop},
          s1.length = s2.length → (lkExprPsetSlotsMem base s1 ⋆ Q1) m →
          (lkExprPsetSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 Q1 Q2 hl hx hy; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            unfold lkExprPsetSlotsMem at hx hy; rcases a with ⟨a0, a1, a2, a3, a4⟩
            rcases b with ⟨b0, b1, b2, b3, b4⟩
            unfold LkExprPsetSlot.atPtr at hx hy; dsimp only at hx hy
            have e0 := eq64 (a := base) (by fperm hx) (by fperm hy)
            have e1 := eq64 (a := base + 8#64) (by fperm hx) (by fperm hy)
            have e2 := eq32 (a := base + 16#64) (by fperm hx) (by fperm hy)
            have e3 := eq32 (a := base + 20#64) (by fperm hx) (by fperm hy)
            have e4 := eq64 (a := base + 24#64) (by fperm hx) (by fperm hy)
            subst e0 e1 e2 e3 e4
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm hx) (by fperm hy))
      exact aux hLen (by fperm h1') (by fperm h2')
  exact ⟨eq64 (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    eq64 (by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm1
             fperm hm1)
      (by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm2; fperm hm2),
    eq64 (by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm1
             fperm hm1)
      (by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at hm2; fperm hm2),
    eq64 (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hMapEq td1.c0 td2.c0 (stRaw + 40#64) _ _ hTc1.2.2.2.1 hTc2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hMapEq td1.c1 td2.c1 (stRaw + 64#64) _ _ hTc1.2.2.2.2.1 hTc2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hMapEq td1.c2 td2.c2 (stRaw + 88#64) _ _ hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hMapEq td1.c3 td2.c3 (stRaw + 112#64) _ _ hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hMapEq td1.c4 td2.c4 (stRaw + 136#64) _ _ hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hPsetEq td1.s0 td2.s0 (stRaw + 160#64) _ _ hTc1.2.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2),
    hPsetEq td1.s1 td2.s1 (stRaw + 184#64) _ _ hTc1.2.2.2.2.2.2.2.2.2 hTc2.2.2.2.2.2.2.2.2.2
      (by unfold LkDecodeTcStateData.mem at hm1; fperm hm1)
      (by unfold LkDecodeTcStateData.mem at hm2; fperm hm2)⟩

private theorem tc_mvBlkCacheAt_mono_on
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {envRaw blk rt : BitVec 64}
    {ed : LkDecodeEnvData} {H H' : LkHeapMap} {ext : AllocMap} {hBag : Bag} {mH : Mem 64}
    (hwf' : LkHeapWf H')
    (hBlk : ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut,
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H, ext) hBag mH)
    (hle : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H')
    (hC : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext mH) :
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H' ext mH := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hM⟩ := hBlk
  rcases hM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    mvEnv, mvTc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl, hMvTc, hmH⟩
  obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hmH1, hS1⟩ := hC
  obtain ⟨hEnvEq, hPfxEq, hIdxEq, hVerEq, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
    tc_tcState_sameMem_eq hTc1 hMvTc.1 hmH1 (by fperm hmH)
  have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc.bag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hMvTc' : sfSafeTcInv (H', ext) blk mvEnv mvTc :=
    (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc).1
  have hMemEq : mvTc.mem (H, ext) blk rt 0#64 mvEnv = mvTc.mem (H', ext) blk rt 0#64 mvEnv := by
    funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
      LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  refine ⟨mvEnv, mvTc, _, hMvTc', by rw [← hMemEq]; fperm hmH, ?_⟩
  rcases hS1 with hNe | hSt | ⟨hVeq, mvPfx, hPfx, hVal⟩
  · exact Or.inl (hEnvEq ▸ hNe)
  · right; left
    rcases hSt with hE | ⟨v0, hv0, hEq⟩
    · exact Or.inl ⟨hc0 ▸ hE.1, hc1 ▸ hE.2.1, hc2 ▸ hE.2.2.1, hc3 ▸ hE.2.2.2.1,
        hc4 ▸ hE.2.2.2.2.1, hs0 ▸ hE.2.2.2.2.2.1, hs1 ▸ hE.2.2.2.2.2.2⟩
    · exact Or.inr ⟨v0, hv0, hVerEq.symm.trans hEq⟩
  · right; right
    have hPfx' : LiveNameIn H' mvTc.ngPfx mvPfx := liveNameIn_mono_on hleMv (heapClosed_reach _ _)
      (TwoZoneReach.root (by
        unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega))
      (hPfxEq ▸ hPfx)
    have hVal0 : v2ModeVTcCachesValid bud env oc lkenv lps v mvPfx H mvTc := by
      unfold v2ModeVTcCachesValid v2ModeVTcWhnfMapValid at hVal ⊢
      rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4, ← hs0, ← hs1, ← hIdxEq]; exact hVal
    exact ⟨hVerEq.symm.trans hVeq, mvPfx, hPfx', tc_cachesValid_mono_on hMvTc.1 hwf' hleMv hVal0⟩

private theorem tc_sameMem_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨F1, hm1⟩ := h1; obtain ⟨F2, hm2⟩ := h2
  have hm1' : ∃ live1, (LkLiveHeapInvCoreAt rt H1 live1 ⋆ F1) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm1
    obtain ⟨lv1, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv1, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  have hm2' : ∃ live2, (LkLiveHeapInvCoreAt rt H2 live2 ⋆ F2) m := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm2
    obtain ⟨lv2, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
    exact ⟨lv2, sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩⟩
  obtain ⟨_, hm1At⟩ := hm1'; obtain ⟨_, hm2At⟩ := hm2'
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1At
  obtain ⟨_, _, mObj2, hRo2, hmSp2, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm2At
  exact sameMem_name_det hRo1 hRo2 (by fperm hmSp1) (by fperm hmSp2) hn1 hn2

public theorem tc_sameMem_tcState_transfer
    {rt stRaw env1 env2 : BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hInv1 : LkLiveHeapInv rt H1 m) (hInv2 : LkLiveHeapInv rt H2 m)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw env1 td1) (hTc2 : sfSafeTcInv (H2, ext2) stRaw env2 td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt 0#64 env1 ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt 0#64 env2 ⋆ R2) m) :
    env1 = env2 ∧ td1.envVer = td2.envVer ∧
    (v2ModeVTcCacheEmpty td1 → v2ModeVTcCacheEmpty td2) ∧
    (∀ bud env oc lkenv lps v pfxNm,
      LiveNameIn H1 td1.ngPfx pfxNm →
      v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1 →
      LiveNameIn H2 td2.ngPfx pfxNm ∧
      v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H2 td2) := by
  obtain ⟨hEnv, hPfx, hIdx, hVer, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩ :=
    tc_tcState_sameMem_eq hTc1 hTc2 hm1 hm2
  have hMapPair : ∀ {mp1 mp2 : LkDecodeExprMapData}, mp1.slots = mp2.slots →
      sfSafeExprMapInv (H1, ext1) mp1 → ∀ s ∈ mp2.slots, s.st = 1#32 →
      ∀ kE vE, LiveExprIn H2 s.key kE → LiveExprIn H2 s.val vE →
      LiveExprIn H1 s.key kE ∧ LiveExprIn H1 s.val vE := by
    intro mp1 mp2 hEq hM1 s hs hst kE vE hk2 hv2
    have hs1' : s ∈ mp1.slots := hEq.symm ▸ hs
    have hes : mp1.es ≠ 0#64 := fun h0 => by rw [(hM1.1 h0).2.2.1] at hs1'; cases hs1'
    obtain ⟨⟨k1, hk1⟩, ⟨v1, hv1⟩⟩ := (hM1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs1' hst
    rw [v2Obs_liveHeapInv_expr_det hInv1 hInv2 hk1 hk2] at hk1
    rw [v2Obs_liveHeapInv_expr_det hInv1 hInv2 hv1 hv2] at hv1
    exact ⟨hk1, hv1⟩
  have hPsetPair : ∀ {sp1 sp2 : LkDecodeExprPsetData}, sp1.slots = sp2.slots →
      sfSafeExprPsetInv (H1, ext1) sp1 → ∀ s ∈ sp2.slots, s.st = 1#64 →
      ∀ aE bE, LiveExprIn H2 s.a aE → LiveExprIn H2 s.b bE →
      LiveExprIn H1 s.a aE ∧ LiveExprIn H1 s.b bE := by
    intro sp1 sp2 hEq hP1 s hs hst aE bE ha2 hb2
    have hs1' : s ∈ sp1.slots := hEq.symm ▸ hs
    have hes : sp1.es ≠ 0#64 := fun h0 => by rw [(hP1.1 h0).2.2.1] at hs1'; cases hs1'
    obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := (hP1.2 hes).2.2.2.2.2.2.2.2.2.2 s hs1' hst
    rw [v2Obs_liveHeapInv_expr_det hInv1 hInv2 ha1 ha2] at ha1
    rw [v2Obs_liveHeapInv_expr_det hInv1 hInv2 hb1 hb2] at hb1
    exact ⟨ha1, hb1⟩
  have hPostTr : ∀ {bud env oc lkenv lps v eE r},
      (∃ rE2, LiveExprIn H2 r rE2) →
      TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H1 .empty eE r →
      TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H2 .empty eE r := by
    intro bud env oc lkenv lps v eE r ⟨rE2, hr2⟩
      ⟨rE1, e', r', u, hr1, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩
    have hEq := v2Obs_liveHeapInv_expr_det hInv1 hInv2 hr1 hr2; subst hEq
    exact ⟨rE1, e', r', u, hr2, hlc, hcoh, hchk, htrE, htrR, hT, hBu, hrS⟩
  refine ⟨hEnv, hVer, fun hE => ⟨hc0 ▸ hE.1, hc1 ▸ hE.2.1, hc2 ▸ hE.2.2.1, hc3 ▸ hE.2.2.2.1,
      hc4 ▸ hE.2.2.2.2.1, hs0 ▸ hE.2.2.2.2.2.1, hs1 ▸ hE.2.2.2.2.2.2⟩,
    fun bud env oc lkenv lps v pfxNm hPfx1 hV1 => ?_⟩
  obtain ⟨pfx2, _, hPfx2⟩ := hTc2.2.2.1
  have hPfxEq := tc_sameMem_name_det hInv1 hInv2 (hPfx ▸ hPfx1) hPfx2; subst hPfxEq
  refine ⟨hPfx2, fun s hs hst kE vE hk2 hv2 => ?_, fun s hs hst kE vE hk2 hv2 => ?_,
    fun s hs hst kE vE hk2 hv2 => ?_, fun s hs hst kE vE hk2 hv2 => ?_,
    fun s hs hst kE vE hk2 hv2 => ?_, fun s hs hst aE bE ha2 hb2 => ?_,
    fun s hs hst aE bE ha2 hb2 => ?_⟩
  · obtain ⟨hk1, hv1⟩ := hMapPair hc0 hTc1.2.2.2.1 s hs hst kE vE hk2 hv2
    obtain ⟨hf1, hf2, hm1, hm2, hp⟩ := hV1.1 s (hc0 ▸ hs) hst kE vE hk1 hv1
    exact ⟨hIdx ▸ hf1, hIdx ▸ hf2, hm1, hm2, fun hnf => hPostTr ⟨vE, hv2⟩ (hp hnf)⟩
  · obtain ⟨hk1, hv1⟩ := hMapPair hc1 hTc1.2.2.2.2.1 s hs hst kE vE hk2 hv2
    obtain ⟨hf1, hf2, hm1, hm2, hso, hp⟩ := hV1.2.1 s (hc1 ▸ hs) hst kE vE hk1 hv1
    exact ⟨hIdx ▸ hf1, hIdx ▸ hf2, hm1, hm2, hso, fun hnf =>
      ⟨(hp hnf).1, fun hwt hsu => hPostTr ⟨vE, hv2⟩ ((hp hnf).2 hwt hsu)⟩⟩
  · obtain ⟨hk1, hv1⟩ := hMapPair hc2 hTc1.2.2.2.2.2.1 s hs hst kE vE hk2 hv2
    simpa only [← hIdx] using hV1.2.2.1 s (hc2 ▸ hs) hst kE vE hk1 hv1
  · obtain ⟨hk1, hv1⟩ := hMapPair hc3 hTc1.2.2.2.2.2.2.1 s hs hst kE vE hk2 hv2
    simpa only [← hIdx] using hV1.2.2.2.1 s (hc3 ▸ hs) hst kE vE hk1 hv1
  · obtain ⟨hk1, hv1⟩ := hMapPair hc4 hTc1.2.2.2.2.2.2.2.1 s hs hst kE vE hk2 hv2
    simpa only [← hIdx] using hV1.2.2.2.2.1 s (hc4 ▸ hs) hst kE vE hk1 hv1
  · obtain ⟨ha1, hb1⟩ := hPsetPair hs0 hTc1.2.2.2.2.2.2.2.2.1 s hs hst aE bE ha2 hb2
    simpa only [← hIdx] using hV1.2.2.2.2.2.1 s (hs0 ▸ hs) hst aE bE ha1 hb1
  · obtain ⟨ha1, hb1⟩ := hPsetPair hs1 hTc1.2.2.2.2.2.2.2.2.2 s hs hst aE bE ha2 hb2
    simpa only [← hIdx] using hV1.2.2.2.2.2.2 s (hs1 ▸ hs) hst aE bE ha1 hb1

/-! ## 2. Clear-Caches-to-Empty, Alloc, Enter, Exit, & Free Helpers -/

private theorem tc_clearCaches_empty_step {rt envRaw stRaw : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hInv : v2HeapInv H (bagAdd td.bag R))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
      sfSafeTcInv (H', ext) stRaw envRaw td' →
      v2ModeVTcCacheEmpty td' →
      v2HeapInv H' (bagAdd td'.bag R) →
      LkExtFramed ext (td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) m' →
      Q () m') :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hTc with ⟨hstNe, hngNe, ⟨pfxNm, _, hng⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hBagSplit : bagAdd td.bag R =
      bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) R))))))) := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd; omega
  rw [hBagSplit] at hInv
  have hMapMemEq : ∀ (d : LkDecodeExprMapData) (HA HB : LkHeapMap) (off : BitVec 64),
      d.mem (HA, ext) off = d.mem (HB, ext) off := fun d HA HB off => by
    funext mx; simp only [LkDecodeExprMapData.mem, lkDecodeModel, lkDecodeRawLive]
  have hPsetMemEq : ∀ (d : LkDecodeExprPsetData) (HA HB : LkHeapMap) (off : BitVec 64),
      d.mem (HA, ext) off = d.mem (HB, ext) off := fun d HA HB off => by
    funext mx; simp only [LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  have hMapMono : ∀ {d : LkDecodeExprMapData} {HA HB : LkHeapMap} {R1 : Bag},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprMapInv (HA, ext) d → sfSafeExprMapInv (HB, ext) d := fun hSub hle hM =>
    UnivDeclStepTotalSafeBase.sfSafeExprMapInv_preserve (KeepRaw := fun _ => False) hM
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hPsetMono : ∀ {d : LkDecodeExprPsetData} {HA HB : LkHeapMap} {R1 : Bag},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprPsetInv (HA, ext) d → sfSafeExprPsetInv (HB, ext) d := fun hSub hle hP =>
    UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_preserve (KeepRaw := fun _ => False) hP
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hMapClrAny : ∀ {d : LkDecodeExprMapData} {HA HB : LkHeapMap},
      (∀ s ∈ d.slots, s.st ≠ 1#32) → sfSafeExprMapInv (HA, ext) d →
      sfSafeExprMapInv (HB, ext) d := fun h0 hM =>
    ⟨hM.1, fun hes =>
      let ⟨a, b, c, d1, e, f, g, h, i, j, _⟩ := hM.2 hes
      ⟨a, b, c, d1, e, f, g, h, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hPsetClrAny : ∀ {d : LkDecodeExprPsetData} {HA HB : LkHeapMap},
      (∀ s ∈ d.slots, s.st ≠ 1#64) → sfSafeExprPsetInv (HA, ext) d →
      sfSafeExprPsetInv (HB, ext) d := fun h0 hP =>
    ⟨hP.1, fun hes =>
      let ⟨a, b, c, d1, e, f, g, h, i, j, _⟩ := hP.2 hes
      ⟨a, b, c, d1, e, f, g, h, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hMapEmptyOf : ∀ (d : LkDecodeExprMapData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s), s.st ≠ 1#32 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#32) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hPsetEmptyOf : ∀ (d : LkDecodeExprPsetData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s), s.st ≠ 1#64 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#64) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hNg : ∀ {HA HB : LkHeapMap} {R1 : Bag}, 0 < R1 td.ngPfx →
      LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      LiveNameIn HA td.ngPfx pfxNm → LiveNameIn HB td.ngPfx pfxNm := fun hpos hle h =>
    liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos) h
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let Fhdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆ F
  refine v2_exprMap_clear_step
    (F := td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc0 hInv
    (fun q c hqc mx hmx => hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [Fhdr] at hmx; fperm hmx))
    (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fhdr]; fperm hm)
    fun H1 m1 hle1 _ ⟨hc0', hb0', hInv1, hFr1, hm1⟩ => ?_
  let c0' : LkDecodeExprMapData :=
    { td.c0 with len := 0#64, slots := td.c0.slots.map fun s => if s.st = 1#32 then .empty else s }
  have hc1_1 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle1 hc1
  have hc2_1 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle1 hc2
  have hc3_1 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle1 hc3
  have hc4_1 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle1 hs1
  have hng_1 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle1 hng
  simp only [hMapMemEq _ H H1, hPsetMemEq _ H H1] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := c0'.mem (H1, ext) (stRaw + 40#64) ⋆ td.c2.mem (H1, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H1, ext) (stRaw + 112#64) ⋆ td.c4.mem (H1, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H1, ext) (stRaw + 160#64) ⋆ td.s1.mem (H1, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc1_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [c0'] at hmx; fperm hmx))
    (by dsimp only [c0']; fperm hm1) fun H2 m2 hle2 _ ⟨hc1', hb1', hInv2, hFr2, hm2⟩ => ?_
  let c1' : LkDecodeExprMapData :=
    { td.c1 with len := 0#64, slots := td.c1.slots.map fun s => if s.st = 1#32 then .empty else s }
  have hc2_2 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle2 hc2_1
  have hc3_2 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle2 hc3_1
  have hc4_2 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle2 hc4_1
  have hs0_2 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hng_2 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle2 hng_1
  simp only [hMapMemEq _ H1 H2, hPsetMemEq _ H1 H2] at hFr2 hm2
  refine v2_exprMap_clear_step
    (F := c0'.mem (H2, ext) (stRaw + 40#64) ⋆ c1'.mem (H2, ext) (stRaw + 64#64) ⋆
      td.c3.mem (H2, ext) (stRaw + 112#64) ⋆ td.c4.mem (H2, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H2, ext) (stRaw + 160#64) ⋆ td.s1.mem (H2, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc2_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [c1'] at hmx; fperm hmx))
    (by dsimp only [c1']; fperm hm2) fun H3 m3 hle3 _ ⟨hc2', hb2', hInv3, hFr3, hm3⟩ => ?_
  let c2' : LkDecodeExprMapData :=
    { td.c2 with len := 0#64, slots := td.c2.slots.map fun s => if s.st = 1#32 then .empty else s }
  have hc3_3 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle3 hc3_2
  have hc4_3 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle3 hc4_2
  have hs0_3 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle3 hs0_2
  have hs1_3 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hng_3 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle3 hng_2
  simp only [hMapMemEq _ H2 H3, hPsetMemEq _ H2 H3] at hFr3 hm3
  refine v2_exprMap_clear_step
    (F := c0'.mem (H3, ext) (stRaw + 40#64) ⋆ c1'.mem (H3, ext) (stRaw + 64#64) ⋆
      c2'.mem (H3, ext) (stRaw + 88#64) ⋆ td.c4.mem (H3, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H3, ext) (stRaw + 160#64) ⋆ td.s1.mem (H3, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc3_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [c2'] at hmx; fperm hmx))
    (by dsimp only [c2']; fperm hm3) fun H4 m4 hle4 _ ⟨hc3', hb3', hInv4, hFr4, hm4⟩ => ?_
  let c3' : LkDecodeExprMapData :=
    { td.c3 with len := 0#64, slots := td.c3.slots.map fun s => if s.st = 1#32 then .empty else s }
  have hc4_4 := hMapMono (fun q => by dsimp only [bagAdd]; omega) hle4 hc4_3
  have hs0_4 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle4 hs0_3
  have hs1_4 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle4 hs1_3
  have hng_4 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle4 hng_3
  simp only [hMapMemEq _ H3 H4, hPsetMemEq _ H3 H4] at hFr4 hm4
  refine v2_exprMap_clear_step
    (F := c0'.mem (H4, ext) (stRaw + 40#64) ⋆ c1'.mem (H4, ext) (stRaw + 64#64) ⋆
      c2'.mem (H4, ext) (stRaw + 88#64) ⋆ c3'.mem (H4, ext) (stRaw + 112#64) ⋆
      td.s0.mem (H4, ext) (stRaw + 160#64) ⋆ td.s1.mem (H4, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc4_4 hInv4
    (fun q c hqc mx hmx => hFr4 q c hqc mx (by dsimp only [c3'] at hmx; fperm hmx))
    (by dsimp only [c3']; fperm hm4) fun H5 m5 hle5 _ ⟨hc4', hb4', hInv5, hFr5, hm5⟩ => ?_
  let c4' : LkDecodeExprMapData :=
    { td.c4 with len := 0#64, slots := td.c4.slots.map fun s => if s.st = 1#32 then .empty else s }
  have hs0_5 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle5 hs0_4
  have hs1_5 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle5 hs1_4
  have hng_5 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle5 hng_4
  simp only [hMapMemEq _ H4 H5, hPsetMemEq _ H4 H5] at hFr5 hm5
  refine v2_exprPset_clear_step
    (F := c0'.mem (H5, ext) (stRaw + 40#64) ⋆ c1'.mem (H5, ext) (stRaw + 64#64) ⋆
      c2'.mem (H5, ext) (stRaw + 88#64) ⋆ c3'.mem (H5, ext) (stRaw + 112#64) ⋆
      c4'.mem (H5, ext) (stRaw + 136#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆ Fhdr)
    hs0_5 hInv5
    (fun q c hqc mx hmx => hFr5 q c hqc mx (by dsimp only [c4'] at hmx; fperm hmx))
    (by dsimp only [c4']; fperm hm5) fun H6 m6 hle6 _ ⟨hs0', hsb0', hInv6, hFr6, hm6⟩ => ?_
  let s0' : LkDecodeExprPsetData :=
    { td.s0 with len := 0#64, slots := td.s0.slots.map fun s => if s.st = 1#64 then .empty else s }
  have hs1_6 := hPsetMono (fun q => by dsimp only [bagAdd]; omega) hle6 hs1_5
  have hng_6 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle6 hng_5
  simp only [hMapMemEq _ H5 H6, hPsetMemEq _ H5 H6] at hFr6 hm6
  refine v2_exprPset_clear_step
    (F := c0'.mem (H6, ext) (stRaw + 40#64) ⋆ c1'.mem (H6, ext) (stRaw + 64#64) ⋆
      c2'.mem (H6, ext) (stRaw + 88#64) ⋆ c3'.mem (H6, ext) (stRaw + 112#64) ⋆
      c4'.mem (H6, ext) (stRaw + 136#64) ⋆ s0'.mem (H6, ext) (stRaw + 160#64) ⋆ Fhdr)
    hs1_6 hInv6
    (fun q c hqc mx hmx => hFr6 q c hqc mx (by dsimp only [s0'] at hmx; fperm hmx))
    (by dsimp only [s0']; fperm hm6) fun H7 m7 hle7 _ ⟨hs1', hsb1', hInv7, hFr7, hm7⟩ => ?_
  let s1' : LkDecodeExprPsetData :=
    { td.s1 with len := 0#64, slots := td.s1.slots.map fun s => if s.st = 1#64 then .empty else s }
  have hng_7 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle7 hng_6
  simp only [hMapMemEq _ H6 H7, hPsetMemEq _ H6 H7] at hFr7 hm7
  let td' : LkDecodeTcStateData :=
    { td with c0 := c0', c1 := c1', c2 := c2', c3 := c3', c4 := c4', s0 := s0', s1 := s1' }
  have hEmp' : v2ModeVTcCacheEmpty td' :=
    ⟨hMapEmptyOf td.c0, hMapEmptyOf td.c1, hMapEmptyOf td.c2, hMapEmptyOf td.c3, hMapEmptyOf td.c4,
     hPsetEmptyOf td.s0, hPsetEmptyOf td.s1⟩
  have hTc' : sfSafeTcInv (H7, ext) stRaw envRaw td' :=
    ⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng_7⟩, hMapClrAny hEmp'.1 hc0', hMapClrAny hEmp'.2.1 hc1',
     hMapClrAny hEmp'.2.2.1 hc2', hMapClrAny hEmp'.2.2.2.1 hc3', hMapClrAny hEmp'.2.2.2.2.1 hc4',
     hPsetClrAny hEmp'.2.2.2.2.2.1 hs0', hPsetClrAny hEmp'.2.2.2.2.2.2 hs1'⟩
  have hTd'Bag : td'.bag = bagSingle td.ngPfx := by
    unfold LkDecodeTcStateData.bag; dsimp only [td']
    change c0'.bag = bagEmpty at hb0'; change c1'.bag = bagEmpty at hb1'
    change c2'.bag = bagEmpty at hb2'; change c3'.bag = bagEmpty at hb3'
    change c4'.bag = bagEmpty at hb4'; change s0'.bag = bagEmpty at hsb0'
    change s1'.bag = bagEmpty at hsb1'
    rw [hb0', hb1', hb2', hb3', hb4', hsb0', hsb1']; funext q; simp [bagAdd, bagEmpty]
  have hle07 : LkHeapLeOn (HeapReach H (rcSupp R)) H H7 := by
    have w : ∀ {HA HB : LkHeapMap} {R1 : Bag}, (∀ q, 0 < R q → 0 < R1 q) →
        LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
        LkHeapLeOn (HeapReach HA (rcSupp R)) HA HB :=
      fun hsub hle => hle.anti fun _ => heapReach_mono_roots hsub
    exact lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
      (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle1)
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle2))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle3))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle4))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle5))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle6))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle7)
  exact hQ H7 td' m7 hle07 rfl rfl hTc' hEmp' (hTd'Bag ▸ hInv7)
    (fun q c hqc mx hmx => hFr7 q c hqc mx
      (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td', Fhdr] at hmx ⊢; fperm hmx))
    (by unfold LkDecodeTcStateData.mem; dsimp only [td', Fhdr] at hm7 ⊢; fperm hm7)

public theorem tc_allocTc_roDisj_step {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q_fail : Mem 64 → Prop} {Q_ok : BitVec 64 → Mem 64 → Prop}
    (hDisj : m.inter ro.mem = ∅)
    (hTdCache : v2ModeVTcCacheSound bud env oc lkenv lps v envRaw ed H td)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hFail : ∀ m2, Q_fail m2)
    (hOk : ∀ (tc : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (mH m1 : Mem 64),
      tc ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → HookInv (H, ext) hBag mH →
      (∃ RmH, (Eq mH ⋆ RmH) m) → m1.inter ro.mem = ∅ →
      120 ≤ tcCap → tc.toNat + tcCap < 2 ^ 64 → ext tc = none →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))))) H H1 →
      v2AlignTcInv (H1, ext) stRaw envRaw td1 →
      td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      (∃ pfxNm : LkName, LiveNameIn H1 td1.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1) →
      v2HeapInv H1 (bagAdd td1.bag (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))) →
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆
        (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.insert tc tcCap) ⋆
       lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
       region (tc + 120#64) (tcCap - 120) ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m1 →
      Q_ok tc m1) :
    lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
      (ctxRaw, envRaw, 0#64, 1#32, ()) m
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail else Q_ok tc m1)
      (fun _ _ _ _ => False) := by
  have hNgBound : td.ngIdx.toNat ≤ 0xFFFFFFFF := hRun.2.2.2.2.2.1.2
  obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
    tc_run_split_for_cic hRun
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  let F_rest := ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  let Q_ok_raw : BitVec 64 → Mem 64 → Prop := fun tc m1 =>
    ∃ tcCap H1 td1,
      tc ≠ 0#64 ∧ 120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext tc = none ∧
      LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 ∧
      v2AlignTcInv (H1, ext) stRaw envRaw td1 ∧ td1.envVer = lkTcEnvVerTag envRaw ed.ver ∧
      (∃ pfxNm, LiveNameIn H1 td1.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1) ∧
      v2HeapInv H1 (bagAdd td1.bag R_keep) ∧
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.insert tc tcCap) ⋆
       lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ region (tc + 120#64) (tcCap - 120) ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m1
  have hAlRaw : lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec lkTcStateClearCachesExt2Spec)
      c0MheapMallocSpec lkTcInitSpec (ctxRaw, envRaw, 0#64, 1#32, ()) m
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail else Q_ok_raw tc m1)
      (fun _ _ _ _ => False) := by
    dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
    refine ⟨stRaw, _, by unfold lkSfCtxMem at hmS; fperm hmS, ?_⟩
    rw [ite_eq_right hStNe]
    have hAfter : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 →
        v2AlignTcInv (H1, ext) stRaw envRaw td1 → td1.envVer = lkTcEnvVerTag envRaw ed.ver →
        (∃ pfxNm, LiveNameIn H1 td1.ngPfx pfxNm ∧
          v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1) →
        v2HeapInv H1 (bagAdd td1.bag R_keep) →
        LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
         lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m1 →
        ∃ (rt0 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ R1) m1 ∧
        TypeChecker.EngineWpState.lkCps c0MheapMallocSpec (rt0, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m2 Q_fail
          else ∃ (hk mrd fl : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctxRaw + 8#64) hk ⋆ cell64 (ctxRaw + 16#64) mrd ⋆
             cell64 (ctxRaw + 24#64) fl ⋆ R2) m2 ∧
            TypeChecker.EngineWpState.lkCps lkTcInitSpec
              (raw, stRaw, 1#32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fl, hk, ())
              (fun () m3 =>
                if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m3 Q_fail
                else Q_ok_raw raw m3) m2) m1 := by
      intro H1 td1 m1 hle1 hTc1 hVer1 hVal1 hV21 hFr1 hm1
      refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
      refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
      rcases hres with ⟨rfl, hm2⟩ |
        ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, hextNone, _, hm2⟩
      · dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
        exact ⟨errSlot, _, by fperm hm2, fun m3 _ => hFail m3⟩
      · dsimp only; rw [ite_eq_right htc0]
        have h120 : 120 ≤ tcCap := by simpa using h120le
        have hsp := dl_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
          (by omega) (by omega) (by fperm hm2 : (region tcRaw tcCap ⋆ _) m2)
        refine ⟨blk + 400#64, 64#64, 128#64, _, by unfold lkSfCtxMem at hsp; fperm hsp, ?_⟩
        rw [show lkSfV2ClampMrd 64#64 = 64#64 by decide,
          show lkSfV2ClampFuel 128#64 = 128#64 by decide]
        dsimp only [TypeChecker.EngineWpState.lkCps, lkTcInitSpec]
        refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hsp; fperm hsp, fun m3 hm3 => ?_⟩
        rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
          ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
        rw [ite_eq_right htc0]
        exact ⟨tcCap, H1, td1, htc0, h120, hfitTc, hextNone, hle1, hTc1, hVer1, hVal1, hV21,
          hFr1, by unfold LkDecodeTcStateData.mem; fperm hm3⟩
    obtain ⟨Rv, hRv⟩ := sep_ex_l.mp (sep_mono (P := F_rest) hEnvVer (by fperm hmS))
    dsimp only [TypeChecker.EngineWpState.lkCps, lkSfSyncCtxEnvSpec]
    refine ⟨envRaw, td.envVer, ed.ver, _,
      by rw [ite_eq_right henvNe]; unfold LkDecodeTcStateData.mem at hRv; fperm hRv, ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hTagEq : lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver := rfl
    by_cases hveq : td.envVer = lkSfMixEnvVer envRaw ed.ver
    · rw [ite_eq_right (Classical.not_not.mpr hveq)]
      have hVal0 : ∃ pfxNm, LiveNameIn H td.ngPfx pfxNm ∧
          v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td :=
        hTdCache.elim (fun hne => absurd (hveq.trans hTagEq) hne) id
      exact hAfter H td m (LkHeapLeOn.refl _ H) ⟨hTc, hNgBound⟩ (hveq.trans hTagEq) hVal0 hV2k
        hFr hmS
    · rw [ite_eq_left hveq]
      refine tc_clearCaches_empty_step (rt := rt)
        (F := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)
        hTc hV2k (fun q c hqc mx hmx => hFr q c hqc mx (by fperm hmx))
        (by fperm hmS) fun H1 td1 m1 hle1 hNg1 _ hTc1 hEmp1 hV21 hFr1 hm1 => ?_
      refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
      let td2 : LkDecodeTcStateData := { td1 with envVer := lkSfMixEnvVer envRaw ed.ver }
      have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) := by
        intro q c hqc mx hmx
        have hm1q : (cell64 (stRaw + 208#64) (lkSfMixEnvVer envRaw ed.ver) ⋆
            (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
             TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
             td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
             td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
             td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
             td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
             lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
             cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)) mx := by
          dsimp only [td2] at hmx; unfold LkDecodeTcStateData.mem at hmx; fperm hmx
        obtain ⟨mC, mRest, huC, hdC, hC, hRest⟩ := sep_iff.mp hm1q
        have hDisjC : ((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).inter mRest = ∅ := by
          apply ExtHashMap.ext_getElem?; intro k; have hk := congrArg (·[k]?) hdC
          simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
            ExtHashMap.getElem?_empty] at hk ⊢
          by_cases hkR : k ∈ mRest
          · rw [ite_eq_left hkR] at hk ⊢
            refine ExtHashMap.getElem?_eq_none fun hm => ?_
            rw [mem_At_iff, scalarToBytes_length] at hm
            have hnm : k ∉ mC := fun hc => by
              have := ExtHashMap.mem_iff_isSome_getElem?.mp hc; rw [hk] at this; simp at this
            exact hnm (by
              have hC' : mC = (Int.toBytes 8 (lkSfMixEnvVer envRaw ed.ver).toInt).At
                  (stRaw + 208#64) := hC.symm
              rw [hC', mem_At_iff, Int.toBytes_length]; exact hm)
          · rw [ite_eq_right hkR]
        have hSwap : (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
            cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)
            (((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).union mRest) := by
          have t : (cell64 (stRaw + 208#64) td1.envVer ⋆ _)
              (((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).union mRest) :=
            sep_iff.mpr ⟨_, mRest, rfl, hDisjC, rfl, hRest⟩
          unfold LkDecodeTcStateData.mem; fperm t
        have hIn := hFr1 q c hqc _ (by fperm hSwap)
        rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hIn
        rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        rcases hIn with hInA | hInB
        · rw [mem_At_iff, scalarToBytes_length] at hInA
          exact Or.inl (by
            have hC' : mC = (Int.toBytes 8 (lkSfMixEnvVer envRaw ed.ver).toInt).At
                (stRaw + 208#64) := hC.symm
            rw [hC', mem_At_iff, Int.toBytes_length]; exact hInA)
        · exact Or.inr hInB
      obtain ⟨pfxNm, _, hPfx1⟩ := hTc1.2.2.1
      exact hAfter H1 td2 m2 hle1 ⟨hTc1, hNg1 ▸ hNgBound⟩ hTagEq
        ⟨pfxNm, hPfx1, v2ModeVTcCacheEmpty_to_cachesValid hEmp1⟩ hV21 hFr2
        (by dsimp only [td2]; unfold LkDecodeTcStateData.mem; fperm hm2)
  have hAlRo := tc_allocTc_roDisj_lift tc_clearCaches_ext2_mono c0MheapMallocSpec_mono_d2
    sfV2AdBridge_tcInit_mono rfl hDisj hAlRaw
  refine lkSfV2AllocTcSpec_mono
    (lkSfSyncCtxEnvSpec_mono (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_ext2_mono))
    (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
    (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) _ _ _ _ _ _ hAlRo
    fun ⟨tc, ⟨⟩⟩ m1 ⟨hd1, h1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases htc0 : tc = 0#64
  · rw [ite_eq_left htc0] at h1 ⊢; exact h1
  · rw [ite_eq_right htc0] at h1 ⊢
    obtain ⟨tcCap, H1, td1, _, h120, hfit, hext, hle1, hTc1, hVer1, hVal1, hV21, hFr1, hm1⟩ := h1
    exact hOk tc tcCap H1 td1 mH m1 htc0 hOps48 hHk ⟨_, by fperm hmS⟩ hd1 h120 hfit hext hle1
      hTc1 hVer1 hVal1 hV21 hFr1 hm1

public theorem tc_sfV2AdTcEnv_roDisj_has_4adapters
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
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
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
  have hClr : Γ2.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExt2Spec :=
    fun xs m Q _ hs => by
    dsimp only [Γ2, extendSemEnv]
    have hMemClr : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
      List.contains_iff_mem.mp (by t_kernel_rfl)
    rw [ite_eq_left hMemClr]
    have hAt := sfL2_has_tc_state_clear_caches_ext2 api (tc_sfCanonΓL1_le_Γ1b ro Ψ1b)
      lkSfRtLiveMod_fns_nodup (k := minFloor + stepCost) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _) h1step
    exact api.hsem Γ1b "lk_tc_state_clear_caches" [i64] [] xs m Q (fun _ _ _ _ => False)
      (api.hbmono Γ1b _ _ h1step "lk_tc_state_clear_caches" [i64] [] xs m Q (fun _ _ _ _ => False)
        (hAt xs m Q (fun _ _ _ _ => False) hs))
  have hClrRo : Γ2.Has "lk_tc_state_clear_caches"
      (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec) :=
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
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_ext2_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_check) hInChk
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_check) (hMem hInChk)),
    sfV2AdTcEnv_has_ad_ensure_sort ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_ext2_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort) hInEs
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_ensure_sort) (hMem hInEs)),
    sfV2AdTcEnv_has_ad_is_prop ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_ext2_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop) hInIp
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_prop) (hMem hInIp)),
    sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem tc_clearCaches_ext2_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (tc_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq) hInDeq
        fun _ _ _ _ X1 _ X2 h hi => tc_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_def_eq) (hMem hInDeq))⟩

/-! ## 3. Hardened Concrete Live-Mode-V TC Invariant (`v2ModeVTcInvH`) & Closed `enter`/`exit` -/

public section

/-- Concrete live-Mode-V (`hooks = blk + 400#64 ≠ 0#64`) TypeChecker spatial, structural,
cache-soundness, and Kissat Mode-V invariant:
- Exact structural `LkTypeChecker` fields (`lh = 1#64`, `ln = 0#64`, `lp = 0#64`, `ds = 1#32`,
  `er = 0#32`, `lps = 0#64`, `rd = 0#64`, `mrd = 64#64`, `fl ≤ 128`, `cleanEntry → te = 0 ∧
  fl = 128`, `te = 0 → d1 = d2 = dn = 0`, `natMax = 134217728#64`)
- `v2AlignTcInv (H, ext0) stRaw envRaw td` (`sfSafeTcInv`, `stRaw ≠ 0#64`, `ngIdx ≤ 2^32-1`)
- Synced & sound caches: `td.envVer = lkTcEnvVerTag envRaw ed.ver` + `v2ModeVTcCachesValid`
- Pinned Kissat Mode-V blob (`univDecodeModeVBlobPure mv_kissat = some mvM0`) + `v2MvBlkMem` +
  `v2MvBlkCacheAt` + `SfNativeBinTableMem ro [bvSolveVerifiedBin]` + `m.inter ro.mem = ∅`
- `v2AlignEnvInv` + `LkEnvDataReflectsLkEnv` + slot soundness & completeness + `v2HeapInv`. -/
@[expose] def v2ModeVTcInvH (ro : RoState)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (bud : VBudget) (env : Spec.VEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat) (cleanEntry : Bool)
    (R_keep : Bag) (F_out0 : Mem 64 → Prop)
    (H : LkHeapMap) (r_out : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (fl d1 d2 dn : BitVec 64) (te pad le0 err0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap)
    (td : LkDecodeTcStateData) (ed : LkDecodeEnvData) (hBag0 : Bag) (mH0 : Mem 64),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    fl.toNat ≤ 128 ∧
    (cleanEntry = true → te = 0#32 ∧ fl = 128#64) ∧
    (te = 0#32 → d1 = 0#64 ∧ d2 = 0#64 ∧ dn = 0#64) ∧
    v2AlignTcInv (H, ext0) stRaw envRaw td ∧
    td.envVer = lkTcEnvVerTag envRaw ed.ver ∧
    (∃ pfxNm : LkName, LiveNameIn H td.ngPfx pfxNm ∧
      v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td) ∧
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
      univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H, ext0) hBag0 mH0) ∧
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext0 mH0 ∧
    (∀ q, 0 < hBag0 q → 0 < R_keep q) ∧
    m.inter ro.mem = ∅ ∧
    v2HeapInv H (bagAdd (v2BagOfTcTmp 1#64 d1 d2 dn) (bagAdd (v2BagOfOptPtr r_out)
      (bagAdd td.bag R_keep))) ∧
    LkExtFramed ext0 (td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 fl te pad d1 d2 dn
       (blk + 400#64) 134217728#64 ⋆
     td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
     cell (t := i32) (opsRaw + 48#64) err0 ⋆
     (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m

/-- **100% Discharged `hEnterInv` (`v2ModeV_enterInv`, `0` Hypotheses!):**
constructively lifts the post-`lk_sf_v2_alloc_tc` live Kissat Mode-V state into hardened
`v2ModeVTcInvH ... true ... H1 0#64 m1` together with `LiveFootprint H1 (HeapReach H1 (rcSupp
R_keep))`! -/
theorem v2ModeV_enterInv {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {H0 H1 : LkHeapMap} {extA : AllocMap} {ex0 hBag0 rest0 : Bag}
    {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData} {tcCap : Nat}
    {mH0 m1 : Mem 64} {F_out0 : Mem 64 → Prop} {le0 err0 : BitVec 32}
    (h120 : 120 ≤ tcCap) (hfit : tc.toNat + tcCap < 2 ^ 64) (hextNone : extA tc = none)
    (hle01 : LkHeapLeOn
      (HeapReach H0 (rcSupp (bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))))) H0 H1)
    (hTc1 : v2AlignTcInv (H1, extA) stRaw envRaw td1)
    (hVer1 : td1.envVer = lkTcEnvVerTag envRaw ed0.ver)
    (hVal1 : ∃ pfxNm : LkName, LiveNameIn H1 td1.ngPfx pfxNm ∧
      v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1)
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
      univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H0, extA) hBag0 mH0)
    (hMvC0 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed0 H0 extA mH0)
    (hDisj : m1.inter ro.mem = ∅)
    (hV2 : v2HeapInv H1 (bagAdd td1.bag (bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0)))))
    (hFr1 : LkExtFramed extA (td1.mem (H1, extA) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)))
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (extA.insert tc tcCap) ⋆
      lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
      td1.mem (H1, extA) stRaw rt 0#64 envRaw ⋆ region (tc + 120#64) (tcCap - 120) ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed0.mem (H0, extA) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m1) :
    let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
    v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
      lps v true R_keep F_out0 H1 0#64 m1 ∧
    LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) := by
  let R_keep := bagAdd ex0 (bagAdd ed0.bag (bagAdd hBag0 rest0))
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
  obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
    ext_out0, mOut0, mTbl0, hKiss, h1, h2, h3, h4, h5, hBlk⟩ := hMv
  have hMv1 : ∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
      mOut0 mTbl0,
      univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H1, extA) hBag0 mH0 :=
    ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
     ext_out0, mOut0, mTbl0, hKiss, h1, h2, h3, h4, h5,
     dl_mvBlkMem_mono hleHb (fun _ _ _ h => h) hBlk⟩
  have hMvC1 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed0 H1 extA mH0 :=
    tc_mvBlkCacheAt_mono_on hV2.1.1 ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0,
      pinCap0, pes0, mvM0, ext_out0, mOut0, hBlk⟩ hleHb hMvC0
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
  refine ⟨⟨128#64, 0#64, 0#64, 0#64, 0#32, 0#32, le0, err0, tcCap, extA, td1, ed0, hBag0, mH0,
     h120, hfit, hextNone, by decide, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩,
     hTc1, hVer1, hVal1, hEnv1, hRef1, hQi1, hTl1, hSnd1, hCmp1, hMv1, hMvC1,
     (fun q hq => by dsimp only [R_keep, bagAdd]; omega), hDisj, hV2Inv, ?_, ?_⟩, hFp⟩
  · intro q c hqc mx hmx; rw [← hEdMemEq] at hmx; exact hFr1 q c hqc mx (by fperm hmx)
  · rw [← hEdMemEq]; fperm hm1

/-- **100% Discharged `hExitInv` (`v2ModeV_exitInv`, `0` Hypotheses!):**
directly extracts `v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r_out H_tc m2`
from hardened `v2ModeVTcInvH`! -/
theorem v2ModeV_exitInv {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {cleanEntry : Bool}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H_tc : LkHeapMap} {r_out : BitVec 64} {m2 : Mem 64}
    (hInv : v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
      lkenv lps v cleanEntry R_keep F_out0 H_tc r_out m2) :
    v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r_out H_tc m2 := by
  rcases hInv with ⟨fl, d1, d2, dn, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfit, hextNone, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV2, hFr, hm⟩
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
  refine ⟨1#64, 0#64, 0#64, 0#64, 0#64, 64#64, fl, d1, d2, dn, 134217728#64, 1#32, 0#32, te, pad,
    err0, tcCap, ext0, bagAdd td.bag R_keep, F_tdRest, h120, hfit, hextNone, Or.inr (by decide),
    hV2, ?_, ?_⟩
  · intro q c hqc mx hmx
    exact hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [F_tdRest] at hmx; fperm hmx)
  · unfold LkDecodeTcStateData.mem at hm; dsimp only [F_tdRest]; fperm hm

end

public theorem tc_freeTc_step_pres {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc r_out : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H_tc : LkHeapMap} {m2 : Mem 64}
    {Q : Mem 64 → Prop}
    (htc0 : tc ≠ 0#64) (houtNe : opsRaw + 48#64 ≠ 0#64)
    (hInv : v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
      lkenv lps v false R_keep F_out0 H_tc r_out m2)
    (errFn : BitVec 32 → BitVec 32)
    (hQ : ∀ (H_end : LkHeapMap) (ext0 : AllocMap) (td : LkDecodeTcStateData)
        (ed : LkDecodeEnvData) (m4 : Mem 64),
      LkLiveHeapInv rt H_end m4 →
      (r_out ≠ 0#64 → ∀ rE, LiveExprIn H_tc r_out rE → LiveExprIn H_end r_out rE) →
      sfSafeTcInv (H_end, ext0) stRaw envRaw td →
      td.envVer = lkTcEnvVerTag envRaw ed.ver →
      (∃ pfxNm, LiveNameIn H_end td.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H_end td) →
      (∃ R1, (td.mem (H_end, ext0) stRaw rt 0#64 envRaw ⋆ R1) m4) →
      (∃ R2, (cell64 (envRaw + 40#64) ed.ver ⋆ R2) m4) →
      v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H_end ext0 m4 →
      Q m4) :
    ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
      sfWriteOptU32 (opsRaw + 48#64) (errFn te) m2 fun m3 =>
        TypeChecker.EngineWpState.lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec)
          (tc, ()) (fun () m4 => Q m4) m3 := by
  rcases hInv with ⟨fl, d1, d2, dn, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfit, hextNone, _, _, _, hTc, hVer, ⟨pfxNm, hPfx, hCVal⟩, _, _, _, _, _, _,
    hMv, hMvC, hHbSub, _, hV2, hFr, hm2⟩
  let errOut := errFn te
  refine ⟨te, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm2; fperm hm2, ?_⟩
  dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
  refine ⟨err0, _, by fperm hm2, fun m3 hm3 => ?_⟩
  let F_rest : Mem 64 → Prop :=
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
    (ed.mem (H_tc, ext0) envRaw ⋆ Eq mH0 ⋆
     cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
     cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
     cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)
  have hFrW : LkExtFramed ext0 (td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest) := by
    have h1 := v2_extFramed_cell32_upd (a := opsRaw + 48#64) (v1 := err0)
      (v2 := errOut) (F := td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ F_rest)
      (fun q c hqc mx hmx => hFr q c hqc mx (by dsimp only [F_rest] at hmx; fperm hmx))
    exact fun q c hqc mx hmx => h1 q c hqc mx (by fperm hmx)
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htc0]
  refine ⟨stRaw, rt, _, by unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3; fperm hm3, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
  refine ⟨stRaw, rt, te, pad, d1, d2, dn, _,
    by unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3; fperm hm3, fun m3a hm3a => ?_⟩
  let F_tcClr : Mem 64 → Prop :=
    lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 fl 0#32 pad 0#64 0#64 0#64
      (blk + 400#64) 134217728#64 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
    td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest
  have hm3a' : (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m3a :=
    by dsimp only [F_tcClr, F_rest]; unfold lkTypeCheckerMem LkDecodeTcStateData.mem; fperm hm3a
  have hFr1 : LkExtFramed (ext0.insert tc tcCap) F_tcClr := by
    intro q c hqc mx hmx
    by_cases hqt : q = tc
    · subst hqt
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        (lkTypeCheckerMem q stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 fl 0#32 pad 0#64 0#64
          0#64 (blk + 400#64) 134217728#64 ⋆ _) mx)
        fun _ hTcM => region_mem_base (by decide) (sfV2AdBridge_tcMem_to_region120 hTcM)
    · rw [AllocMap.insert_ne _ hqt] at hqc
      exact sep_mem_of_left (by dsimp only [F_tcClr] at hmx; fperm hmx :
        ((td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆ cell (t := i32) (opsRaw + 48#64) errOut ⋆
          F_rest) ⋆ _) mx) fun _ hR => hFrW q c hqc _ hR
  have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
      (K0 : Mem 64 → Prop),
      LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m0 →
      (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 → LkAlgHeapInvLe 0 H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m1 → K0 m1) →
      (if x ≠ 0#64 then TypeChecker.EngineWpState.lkCps lkDecExtCoreSpec (rt, x, ())
        (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 hSt0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
        funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
      exact UnivMpzBoundLePin.lkAlgLe_dec hFr1 (hEqR ▸ hSt0) hm0 fun _ H1 m1 hle _ hSt1 hm1 =>
        hk0 H1 m1 hle hSt1 hm1
    · rw [ite_eq_right hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
        funext p; simp [hx]
      exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (hEqR ▸ hSt0) hm0
  let R_base : BitVec 64 → Nat := bagAdd (v2BagOfOptPtr r_out) (bagAdd td.bag R_keep)
  have hAlg0 : LkAlgHeapInvLe 0 H_tc (fun p =>
      ((R_base p + (if dn ≠ 0#64 ∧ p = dn then 1 else 0)) +
        (if d2 ≠ 0#64 ∧ p = d2 then 1 else 0)) +
      (if d1 ≠ 0#64 ∧ p = d1 then 1 else 0)) := by
    refine (v2HeapInv_weaken (fun p => ?_) hV2).1
    dsimp only [R_base, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty]
    have hOpt : ∀ (x : BitVec 64), (if x ≠ 0#64 ∧ p = x then 1 else 0) =
        (if x = 0#64 then bagEmpty else bagSingle x) p := fun x => by
      by_cases hx : x = 0#64 <;> by_cases hpx : p = x <;> simp [hx, hpx, bagEmpty, bagSingle]
    rw [hOpt dn, hOpt d2, hOpt d1]; omega
  refine hDecOpt d1 H_tc _ m3a _ hAlg0 hm3a' fun H1 m3b hle1 hAlg1 hm3b => ?_
  refine hDecOpt d2 H1 _ m3b _ hAlg1 hm3b fun H2 m3c hle2 hAlg2 hm3c => ?_
  refine hDecOpt dn H2 R_base m3c _ hAlg2 hm3c fun H3 m3d hle3 hAlg3 hm3d => ?_
  have hle03 : LkHeapLeOn (HeapReach H_tc (rcSupp R_base)) H_tc H3 :=
    lkHeapLeOn_reach_trans
      (lkHeapLeOn_reach_trans
        (hle1.anti fun _ hr => heapReach_mono_root
          (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) _ hr)
        (hle2.anti fun _ hr => heapReach_mono_root
          (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) _ hr))
      hle3
  refine ⟨stRaw, rt, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem LkDecodeTcStateData.mem at hm3d
       fperm hm3d, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
  refine ⟨1#64, 0#64, 0#64, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d,
    fun m3e hm3e => ?_⟩
  refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨0#64, blk + 400#64, _, by fperm hm3e, fun m3f hm3f => ?_⟩
  have hReg120 : (region tc 120 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
      cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest) m3f := by
    have hTcM : (lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 fl 0#32 pad
        0#64 0#64 0#64 0#64 134217728#64 ⋆
        (region (tc + 120#64) (tcCap - 120) ⋆
         LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         td.mem (H_tc, ext0) stRaw rt 0#64 envRaw ⋆
         cell (t := i32) (opsRaw + 48#64) errOut ⋆ F_rest)) m3f := by
      unfold lkTypeCheckerMem; fperm hm3f
    have h1 := sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) hTcM; fperm h1
  have hRegCap :=
    dl_reg_join (a := tc) (n1 := 120) (n2 := tcCap - 120) (by omega) (by fperm hReg120)
  rw [show 120 + (tcCap - 120) = tcCap by omega] at hRegCap
  have hEraseEq : (ext0.insert tc tcCap).erase tc = ext0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqt : q = tc; · subst hqt; simp [hextNone]
    · simp [hqt]
  refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext0 tc tcCap)
    (by rw [hEraseEq]; exact hFrW) (by fperm hRegCap) fun m4 hm4 => ?_
  rw [hEraseEq] at hm4
  have hInv4 : LkLiveHeapInv rt H3 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hAlg3.2.2.2.2.2.1
  have hleTd : LkHeapLeOn (HeapReach H_tc (rcSupp td.bag)) H_tc H3 :=
    hle03.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_base, bagAdd] at hq ⊢; omega
  have hleHb : LkHeapLeOn (HeapReach H_tc (rcSupp hBag0)) H_tc H3 :=
    hle03.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_base, bagAdd] at hq ⊢; have := hHbSub q hq; omega
  have hTc3 : sfSafeTcInv (H3, ext0) stRaw envRaw td :=
    (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleTd hTc).1
  have hPfx3 : LiveNameIn H3 td.ngPfx pfxNm := liveNameIn_mono_on hleTd (heapClosed_reach _ _)
    (TwoZoneReach.root (by
      unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle; simp only [↓reduceIte]; omega)) hPfx
  have hCVal3 := tc_cachesValid_mono_on hTc.1 hAlg3.1 hleTd hCVal
  have hTdMemEq : td.mem (H_tc, ext0) stRaw rt 0#64 envRaw =
      td.mem (H3, ext0) stRaw rt 0#64 envRaw := by
    funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
      LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
    ext_out0, mOut0, _, _, _, _, _, _, _, hBlk⟩ := hMv
  have hMvC3 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H3 ext0 mH0 :=
    tc_mvBlkCacheAt_mono_on hAlg3.1 ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0,
      pinCap0, pes0, mvM0, ext_out0, mOut0, hBlk⟩ hleHb hMvC
  obtain ⟨mvEnv3, mvTc3, Rmv3, hMvTc3, hmH3, hMvS3⟩ := hMvC3
  have hm4Mv : ∃ Rmv4, (mvTc3.mem (H3, ext0) blk rt 0#64 mvEnv3 ⋆ Rmv4) m4 := by
    have h0 := sep_mono (P := Eq mH0) (fun _ he => he ▸ hmH3)
      (by dsimp only [F_rest] at hm4; fperm hm4 : (Eq mH0 ⋆ _) m4)
    exact ⟨_, by fperm h0⟩
  obtain ⟨Rmv4, hm4Mv⟩ := hm4Mv
  have hm4Ver : ∃ R2, (cell64 (envRaw + 40#64) ed.ver ⋆ R2) m4 := by
    obtain ⟨mE, mR, huE, hdE, hE, _⟩ := sep_iff.mp (by dsimp only [F_rest] at hm4; fperm hm4 :
      (ed.mem (H_tc, ext0) envRaw ⋆ _) m4)
    obtain ⟨Rv, hRv⟩ := tc_envData_ver hE
    exact ⟨Rv ⋆ Eq mR, by have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hRv, rfl⟩; fperm t⟩
  exact hQ H3 ext0 td ed m4 hInv4
    (fun hr0 rE hrE => liveExprIn_mono_on hle03 (heapClosed_reach _ _)
      (TwoZoneReach.root (by
        dsimp only [rcSupp, R_base, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle, ↓reduceIte]; omega)) hrE)
    hTc3 hVer ⟨pfxNm, hPfx3, hCVal3⟩ ⟨_, by rw [← hTdMemEq]; fperm hm4⟩ hm4Ver
    ⟨mvEnv3, mvTc3, _, hMvTc3, hm4Mv, hMvS3⟩

/-! ## 4. Hardened Minimal Genuinely Inhabitable 4-Entry TC Leaf (`v2ModeVTc4EntrySound`) -/

public section

/-- **Minimal Hardened 4-Entry Compiled TC Soundness Contract (`v2ModeVTc4EntrySound`):**
specifies ONLY the `4` top-level compiled TypeChecker entry points (`lk_tc_check`,
`lk_tc_ensure_sort`, `lk_tc_is_prop`, `lk_tc_is_def_eq`) in
`lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)` directly on hardened
concrete `v2ModeVTcInvH` with REAL LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`,
`univDecodeModeVBlobPure mv_kissat = some mvM0`, synced & sound `td` + `mvTc` caches, exact
structural `LkTypeChecker` fields, `v2TcEnvNoKernelHookShadow`, `v2TcLkEnvNonIndBound8`,
`SfBudAll3ArityOk`, `SfBudAll3DefEqOk`, `∀ i, v i ≤ 3`, and `tcBound8Expr eE = true` on
`lk_tc_check`). -/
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
    SfBudAll3ArityOk bud env →
    SfBudAll3DefEqOk bud env →
    EnvFreshAligned lkenv env →
    EnvUsesOnlyDeclared env →
    v2TcEnvNoKernelHookShadow lkenv env →
    v2TcLkEnvNonIndBound8 lkenv →
    (∀ i, v i ≤ 3) →
    -- 1. `lk_tc_check`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) ePtr → LiveExprIn H1 ePtr eE →
      HeapReach H1 (rcSupp R_keep) lpPtr → LiveLpsIn H1 lpPtr lps → lps.Nodup →
      tcBound8Expr eE = true → lkExprLC eE →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
      Γrec "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H' .empty eE r ∧
            ∀ rE, LiveExprIn H' r rE → lkExprNoMData rE = true))
        (fun _ _ _ _ => False)) ∧
    -- 2. `lk_tc_ensure_sort`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr}
        {x' sortE' : VExpr} {w : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) sortEPtr →
      (tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr) →
      LiveExprIn H1 sortEPtr sE → lkExprNoMData sE = true → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty sE sortE' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w) →
      Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')))
        (fun _ _ _ _ => False)) ∧
    -- 3. `lk_tc_is_prop`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tyPtr : BitVec 64} {tyE : LkExpr}
        {ty' : VExpr} {u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tyPtr → LiveExprIn H1 tyPtr tyE →
      tcBound8Expr tyE = true → lkExprNoMData tyE = true → lkExprLC tyE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE →
      TrExprS env lkenv lps .empty tyE ty' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u) →
      Γrec "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)))
        (fun _ _ _ _ => False)) ∧
    -- 4. `lk_tc_is_def_eq`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tPtr sPtr : BitVec 64} {tE sE : LkExpr}
        {t' s' : VExpr} {w u : VLevel} {m1 : Mem 64},
      v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tPtr → HeapReach H1 (rcSupp R_keep) sPtr →
      LiveExprIn H1 tPtr tE → LiveExprIn H1 sPtr sE →
      lkExprNoMData tE = true → lkExprNoMData sE = true → lkExprLC tE → lkExprLC sE → lps.Nodup →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u) →
      Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          BorrowStepH (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort w)))
        (fun _ _ _ _ => False))


/-- Transfer `v2MvBlkCacheAt` across two `LkLiveHeapInv` witnesses on the exact same memory `m`,
given a `v2MvBlkMem` witness at `blk` in `(H2, ext2)`! -/
theorem tc_sameMem_mvBlkCacheAt_transfer
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat} {envRaw blk rt : BitVec 64}
    {ed1 ed2 : LkDecodeEnvData} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {mvEnv2 : BitVec 64} {mvTc2 : LkDecodeTcStateData} {R2 : Mem 64 → Prop} {m : Mem 64}
    (hInv1 : LkLiveHeapInv rt H1 m) (hInv2 : LkLiveHeapInv rt H2 m)
    (hVerEq : ed1.ver = ed2.ver)
    (hTc2 : sfSafeTcInv (H2, ext2) blk mvEnv2 mvTc2)
    (hm2 : (mvTc2.mem (H2, ext2) blk rt 0#64 mvEnv2 ⋆ R2) m)
    (hC1 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed1 H1 ext1 m) :
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed2 H2 ext2 m := by
  obtain ⟨mvEnv1, mvTc1, Rmv1, hTc1, hm1, hS1⟩ := hC1
  obtain ⟨hEnvEq, hTdVerEq, hEmpTr, hValTr⟩ :=
    tc_sameMem_tcState_transfer hInv1 hInv2 hTc1 hTc2 hm1 hm2
  refine ⟨mvEnv2, mvTc2, R2, hTc2, hm2, ?_⟩
  rcases hS1 with hNe | (hE | ⟨v0, hv0, hEq⟩) | ⟨hVeq, mvPfx, hPfx, hVal⟩
  · exact Or.inl (hEnvEq ▸ hNe)
  · exact Or.inr (Or.inl (Or.inl (hEmpTr hE)))
  · exact Or.inr (Or.inl (Or.inr ⟨v0, hVerEq ▸ hv0, hTdVerEq ▸ hEq⟩))
  · obtain ⟨hPfx2, hVal2⟩ := hValTr bud env oc lkenv lps v mvPfx hPfx hVal
    exact Or.inr (Or.inr ⟨by rw [← hTdVerEq, ← hVerEq]; exact hVeq, mvPfx, hPfx2, hVal2⟩)

/-! ## 5. Candid `0`-Hypothesis Obstruction Certificates for MR 203's `hTcTriad` & `hChkTr` -/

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

#assert_std3 tc_wrapExpE_mono
#assert_std3 tc_wrapExpB_mono
#assert_std3 tc_lkTcFullRecBelow_core_mono
#assert_std3 tcEvalLevel3
#assert_std3 tcOkVal3
#assert_std3 SfBudAll3ArityOk
#assert_std3 SfBudAll3DefEqOk
#assert_std3 tcQuotConstArityOk
#assert_std3 tcBound8Expr
#assert_std3 lkNameRootStr
#assert_std3 vNameRootStr
#assert_std3 vNameRootStr_lkNameToVName
#assert_std3 v2TcKernelHookRoots
#assert_std3 tcNameNoKernelHookShadow
#assert_std3 v2TcEnvNoKernelHookShadow
#assert_std3 v2TcLkEnvNonIndBound8
#assert_std3 lkExprNoFVar
#assert_std3 lkExprNoMData
#assert_std3 tc_bound8Expr_noMData
#assert_std3 lkNameNotUnder
#assert_std3 lkNameGenFresh
#assert_std3 lkExprFVarsGenFresh
#assert_std3 v2ModeVTcCacheEmpty
#assert_std3 v2ModeVTcWhnfMapValid
#assert_std3 v2ModeVTcCachesValid
#assert_std3 v2ModeVTcCacheSound
#assert_std3 v2TdClearedOrStale
#assert_std3 v2ModeVMvTcSound
#assert_std3 v2MvBlkCacheAt
#assert_std3 v2MvBlkCacheClearedOrStale
#assert_std3 v2ModeVTcCacheEmpty_init
#assert_std3 v2ModeVTcCacheEmpty_to_cachesValid
#assert_std3 v2TdClearedOrStale_to_cacheSound
#assert_std3 v2MvBlkCacheClearedOrStale_to_at
#assert_std3 v2TdClearedOrStale_of_ver_lt
#assert_std3 v2ModeVMvTcSound_of_ver_lt
#assert_std3 tc_cachesValid_mono_on
#assert_std3 tc_sameMem_tcState_transfer
#assert_std3 tc_allocTc_roDisj_step
#assert_std3 tc_sfV2AdTcEnv_roDisj_has_4adapters
#assert_std3 v2ModeVTcInvH
#assert_std3 v2ModeV_enterInv
#assert_std3 v2ModeV_exitInv
#assert_std3 tc_freeTc_step_pres
#assert_std3 v2ModeVTc4EntrySound
#assert_std3 tc_sameMem_mvBlkCacheAt_transfer
#assert_std3 v2ModeV_hTcTriad_dec_drop_and_boolTrue_obstruction
#assert_std3 v2ModeV_hChkTr_lit_nat_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2TcTriadCloseInv
