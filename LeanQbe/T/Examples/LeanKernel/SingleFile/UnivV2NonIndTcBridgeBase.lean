/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Non-Inductive 4-Adapter TC Callback Bridge — Core Compiled Realization & Lifecycle
(`SingleFile/UnivV2NonIndTcBridgeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively discharges ALL `4` real compiled V2 TC adapters (`lk_sf_v2_ad_check`,
`lk_sf_v2_ad_ensure_sort`, `lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq`) over
`sfV2AdTcEnv ro Ψ_tc semL2 Γ1b` at `M = 0, fl = 128` for **ARBITRARY `hooks`** (`0#64` Plain AND
`blk + 400#64 ≠ 0#64` LIVE Kissat Mode-V):

1. **Concrete Post-`alloc_tc` / Pre-`free_tc` Spatial Predicates (`v2NonIndTcAllocPostMem`,
   `v2NonIndTcFreePreMem`):**
   uniform across Plain (`hooks = 0#64`) and Live Mode-V (`hooks = blk + 400#64 ≠ 0#64`).
2. **Real Compiled `sfV2AdTcEnv` 4-Adapter CIC Realization
   (`sfV2AdTcEnv_has_4adapters_cic_M0_fl128`):**
   lifts `sfV2AdBridge_extSem_has_lifecycle_Γ1b`, `sfL2_has_tc_state_clear_caches_v2`, AND
   `lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)` into ALL `4` adapters
   directly inside `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b`!
3. **Constructive `alloc_tc` & `free_tc` Walkers (`v2NonInd_allocTc_step`,
   `v2NonInd_freeTc_step`):**
   executes `lk_sf_v2_sync_ctx_env` (handling BOTH synced AND stale `td.envVer`!),
   `c0_mheap_malloc`, `lk_tc_init`, `sfWriteOptU32`, `lk_tc_destroy` (`lkTcDestroyExtCoreSpec`),
   and `c0_mheap_free` directly on `LkTwoZoneExtInv`, preserving `LkLiveHeapInv` and live
   expressions across `free_tc`.
4. **All `4` Compiled V2 Adapter CIC Soundness Bridges (`v2NonInd_adCheck_cic_sound`,
   `v2NonInd_adEnsureSort_cic_sound`, `v2NonInd_adIsProp_cic_sound`,
   `v2NonInd_adIsDefEq_cic_sound`):**
   directly prove the 19-rule `CastB` CIC soundness of ALL `4` compiled adapters (`HasTypeCastB`,
   `HasTypeCastB ... (.sort u')`, `HasTypeCastB ... (.sort .zero)`, `IsDefEqCastB`) for arbitrary
   `hooks` and arbitrary `v` (`us.length = lps.length ∧ okVal us`), eliminating `v2NonIndTcBridge`
   and `hDet`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.Engine
open TypeChecker.EngineProofs TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding SpecMono lkCps lkCps_mono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivDeclStepTotalSafeBase
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH FreshOwnedH liveFootprint_reach)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicClose
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC sfTcNonRecDepth sfTcSound_kBudget_mono
  sfTcSound_steps_le_C lkTcFullRecMod_fns_sub_l2 lkTcFullRecEnv_le_semL2)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundTop (sfTcAll7CicIn)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2AccelSoundL2Lift (sfV2CanonΓ1bOf sfV2TcCompiledLiftCore)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcClearErrExtCoreSpec lkTcDestroyExtCoreSpec
  lkTcDestroyExtCoreSpec_mono sfV2AdBridge_tcInit_mono sfV2AdBridge_tcMem_to_region120)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_v2)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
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
    throwError "SingleFile.UnivV2NonIndTcBridgeBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers (Monotonicity, `Sf5StageCanonDeps` on `lkSfRtLiveMod`, & `LkTc` Lift) -/

private theorem nb_disj_of_check {xs ys : List String}
    (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hb heq => by
  subst heq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hc := List.contains_iff_mem.mpr hb; rw [h1.2] at hc; cases hc

private theorem nb_rtLive_all5Stage_nodup :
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
    ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, nb_disj_of_check hD.1.2⟩
  have h23 := List.nodup_append.mpr
    ⟨listNodup_nodup hS.1.2, h3ab,
     fun a ha b hb => nb_disj_of_check hD.1.1.2 a (hSub2 a ha) b hb⟩
  have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
    nb_disj_of_check hD.1.1.1.2 a ha b (by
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

private theorem nb_deps_rtLive {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) :
    Sf5StageCanonDeps lkSfRtLiveMod L2PlainMod L2Mod semL2Plain semL2 := by
  rcases deps with ⟨_, h2p, h2, _, hm1, hx1, hm2, hx2⟩
  exact ⟨lkSfRtLive_fns_wf, h2p, h2, by rw [h2]; exact nb_rtLive_all5Stage_nodup,
    hm1, hx1, hm2, hx2⟩

private theorem nb_clearCaches_mono : SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e f g => himp _ _ (hQ H' td' m' a b c d e f g)⟩

private theorem nb_mTcEnsureErr_mono {Γc : Env} {tc : BitVec 64} {err : BitVec 32} {m1 : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : mTcEnsureErr Γc tc err P1 m1) (hi : ∀ m', P1 m' → P2 m') :
    mTcEnsureErr Γc tc err P2 m1 := by
  rcases h with ⟨cur, R3, h3, hbr⟩; refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc] at hbr ⊢; rcases hbr with ⟨P, h1, h2⟩
    exact ⟨P, h1, fun r m2 hp => hi m2 (h2 r m2 hp)⟩
  · rw [ite_eq_right hc] at hbr ⊢; exact hi _ hbr

private theorem nb_wrapExpE_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact nb_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; rcases hs with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem nb_wrapExpB_mono {Γc fn as tc mkArgs m Q1 Q2 X1 X2}
    (h : cWrapExpB Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpB Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, P, hcall, hk⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hs := hk (ok, v, err, ()) m1 hp; dsimp only at hs ⊢; cases ok
  · simp only [↓reduceIte] at hs ⊢; exact nb_mTcEnsureErr_mono hs fun m' => himp _ m'
  · simp only [Bool.true_eq_false, ↓reduceIte] at hs ⊢; exact himp _ _ hs

private theorem nb_lkTcFullRecBelow_core_mono {Γext : Env} {K : Nat} {fn : Fn}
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

private theorem nb_budget_k_le_M0_fl128 {minFloor stepCost maxB j : Nat}
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hj : j < kBudget 0 128 6 0 + 1) :
    minFloor + (sfTcNonRecDepth + j) * stepCost ≤ maxB := by
  have hstep := sfTcSound_steps_le_C 0 128 6 (by decide)
  have h1 : sfTcNonRecDepth + j ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have h2 : (sfTcNonRecDepth + j) * stepCost ≤ 26 * 129 * stepCost :=
    Nat.mul_le_mul_right stepCost ((show sfTcSoundBudgetC 0 * (128 + 1) = 26 * 129 from rfl) ▸ h1)
  omega

private theorem nb_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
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

private theorem nb_tcAll7_of_lower {Frame : Type} {bud env oc lkenv v okV rt pool st tc invH}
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

private theorem nb_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [← region_merge_eq hs hfit] at hm; fperm hm

private theorem nb_region_merge {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region p n ⋆ R) m := by
  have h1 : ((region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) ⋆ R) m := by fperm hm
  rwa [region_merge_eq hs hfit] at h1

/-! ## 1. Concrete Post-`alloc_tc` & Pre-`free_tc` Spatial Predicates (Arbitrary `hooks`) -/

public section

/-- Concrete post-`lk_sf_v2_alloc_tc` memory state at `m1` when `tc ≠ 0#64` (pure `Prop`,
uniform across Plain `hooks = 0#64` AND Live Mode-V `hooks = blk + 400#64 ≠ 0#64`!). -/
@[expose] def v2NonIndTcAllocPostMem (rt envPtr stRaw hooks tc : BitVec 64)
    (H : LkHeapMap) (ext : AllocMap) (R_keep : Bag) (F_rest : Mem 64 → Prop)
    (m1 : Mem 64) : Prop :=
  ∃ (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext tc = none ∧
    LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 ∧
    v2HeapInv H1 (bagAdd td1.bag R_keep) ∧
    LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envPtr ⋆ F_rest) ∧
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
       0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
     td1.mem (H1, ext) stRaw rt 0#64 envPtr ⋆
     region (tc + 120#64) (tcCap - 120) ⋆ F_rest) m1

/-- Concrete pre-`lk_sf_v2_free_tc` memory state at `m2` right after `lk_tc_*` returns at `Δ =
.empty` (`lh = 0#64 ∨ isTaggedScalar lh = true`), exposing `LkTwoZoneExtInv`, `lkTypeCheckerMem`,
`region (tc + 120)`, `cell64 stRaw rt`, and `cell (t := i32) outErr err0` (pure `Prop`, uniform
across Plain `hooks = 0#64` AND Live Mode-V `hooks = blk + 400#64 ≠ 0#64`!). -/
@[expose] def v2NonIndTcFreePreMem (rt stRaw hooks tc outErr r : BitVec 64) (H_tc : LkHeapMap)
    (m2 : Mem 64) : Prop :=
  ∃ (lh ln lp lps rd mrd fl d1 d2 dn natMax : BitVec 64)
    (ds er te pad err0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep : Bag)
    (F_rest : Mem 64 → Prop),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
    v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep)) ∧
    LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest) ∧
    (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw lh ln lp ds er lps rd mrd fl te pad d1 d2 dn hooks natMax ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     cell64 stRaw rt ⋆ cell (t := i32) outErr err0 ⋆ F_rest) m2

/-! ## 2. Real Compiled `sfV2AdTcEnv` 4-Adapter CIC Realization (`M = 0, fl = 128`) -/

/-- **All-4 Real Compiled V2 TC Adapters Realized with `lkTcFullRecBelow` Directly in
`sfV2AdTcEnv ro Ψ_tc semL2 Γ1b` (`sfV2AdTcEnv_has_4adapters_cic_M0_fl128`):**
discharges ALL `4` real compiled V2 adapters (`lk_sf_v2_ad_check`, `lk_sf_v2_ad_ensure_sort`,
`lk_sf_v2_ad_is_prop`, `lk_sf_v2_ad_is_def_eq`) inside `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b` with
`v2TcClearCachesSpec`, `c0MheapMallocSpec`, `lkTcInitSpec`, `lkTcDestroyExtCoreSpec`,
`c0MheapFreeSpec`, and `lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)`! -/
theorem sfV2AdTcEnv_has_4adapters_cic_M0_fl128
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
    let S_al := lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
      lkTcInitSpec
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
    exact sfL2_has_tc_state_clear_caches_v2 api (nb_sfCanonΓL1_le_Γ1b ro Ψ1b)
      lkSfRtLiveMod_fns_nodup h1step xs m Q _ hs
  have hDepsRt := nb_deps_rtLive deps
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
    have hBj := nb_budget_k_le_M0_fl128 hB hj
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
  refine ⟨sfV2AdTcEnv_has_ad_check ro Ψ_tc semL2 Γ1b nb_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (nb_lkTcFullRecBelow_core_mono (fn := lk_tc_check) hInChk
        fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClr hLife.1 hLife.2.2.2.1 hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_check) (hMem hInChk)),
    sfV2AdTcEnv_has_ad_ensure_sort ro Ψ_tc semL2 Γ1b nb_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (nb_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort) hInEs
        fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
      hClr hLife.1 hLife.2.2.2.1 hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_ensure_sort) (hMem hInEs)),
    sfV2AdTcEnv_has_ad_is_prop ro Ψ_tc semL2 Γ1b nb_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (nb_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop) hInIp
        fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClr hLife.1 hLife.2.2.2.1 hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_prop) (hMem hInIp)),
    sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_tc semL2 Γ1b nb_clearCaches_mono
      c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2
      (nb_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq) hInDeq
        fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
      hClr hLife.1 hLife.2.2.2.1 hLife.2.2.1 hLife.2.2.2.2 hLife.2.1
      (hL2Has (fn := lk_tc_is_def_eq) (hMem hInDeq))⟩

/-! ## 3. Constructive `alloc_tc` & `free_tc` Walkers (Arbitrary `hooks`, Synced & Unsynced) -/

/-- **Constructive `lk_sf_v2_alloc_tc` Step (`v2NonInd_allocTc_step`, Arbitrary `hooks` &
`td.envVer`!):**
runs `lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec lkTcInitSpec`
directly on `LkTwoZoneExtInv`, handling BOTH synced AND stale `td.envVer` via `v2TcClearCachesSpec`,
handling `c0_mheap_malloc` OOM (`tc = 0#64`), and delivering `v2NonIndTcAllocPostMem` on
`tc ≠ 0#64`! -/
theorem v2NonInd_allocTc_step
    {rt envPtr envVer stRaw hooks ctxRaw outErr : BitVec 64} {le err0 : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      cell (t := i32) outErr err0 ⋆ F_rest) m)
    (hOom : ∀ m1, (cell (t := i32) outErr err0 ⋆
      (fun mx => ∃ R : Mem 64 → Prop, R mx)) m1 → Q (0#64, ()) m1)
    (hOk : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      Q (tc, ()) m1) :
    lkCps (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
      lkTcInitSpec) (ctxRaw, envPtr, 0#64, 1#32, ()) Q m := by
  dsimp only [lkCps, lkSfV2AllocTcSpec]
  rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hStNe]
  have hAfterSync : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 →
      v2HeapInv H1 (bagAdd td1.bag R_keep) →
      LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
        F_rest) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envPtr ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) outErr err0 ⋆ F_rest) m1 →
      ∃ (rt0 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ R1) m1 ∧
      lkCps c0MheapMallocSpec (rt0, 120#64, ()) (fun (raw, ()) m2 =>
        if raw = 0#64 then Q (0#64, ()) m2
        else ∃ (hk mrd fl : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (ctxRaw + 8#64) hk ⋆ cell64 (ctxRaw + 16#64) mrd ⋆
           cell64 (ctxRaw + 24#64) fl ⋆ R2) m2 ∧
          lkCps lkTcInitSpec (raw, stRaw, 1#32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fl, hk, ())
            (fun () m3 => Q (raw, ()) m3) m2) m1 := by
    intro H1 td1 m1 hle1 hV21 hFr1 hm1
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOom m2 (sep_mono_r (Q' := fun mx => ∃ R : Mem 64 → Prop, R mx)
        (fun _ hx => ⟨_, hx⟩) (by fperm hm2 : (cell (t := i32) outErr err0 ⋆ _) m2))
    · dsimp only; rw [ite_eq_right htc0]
      have h120 : 120 ≤ tcCap := by simpa using h120le
      have hsp := nb_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
        (by omega) (by omega) (by fperm hm2 : (region tcRaw tcCap ⋆ _) m2)
      refine ⟨hooks, 64#64, 128#64, _, by unfold lkSfCtxMem at hsp; fperm hsp, ?_⟩
      have hcm : lkSfV2ClampMrd 64#64 = 64#64 := by decide
      have hcf : lkSfV2ClampFuel 128#64 = 128#64 := by decide
      rw [hcm, hcf]
      dsimp only [lkCps, lkTcInitSpec]
      refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hsp; fperm hsp, fun m3 hm3 => ?_⟩
      rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
        ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
      exact hOk tcRaw m3 htc0
        ⟨tcCap, H1, td1, h120, hfitTc, hextNone, hle1, hV21,
          (fun q c hqc mx hmx => hFr1 q c hqc mx (by fperm hmx)), by
          unfold LkDecodeTcStateData.mem; fperm hm3⟩
  -- Run `lkSfSyncCtxEnvSpec v2TcClearCachesSpec`:
  obtain ⟨Rv, hRv⟩ := sep_ex_l.mp (sep_mono (P := F_rest) hEnvVer (by fperm hm))
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envPtr, td.envVer, envVer, _,
    by rw [ite_eq_right hEnvNe]; unfold LkDecodeTcStateData.mem at hRv; fperm hRv, ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases hveq : td.envVer = lkSfMixEnvVer envPtr envVer
  · rw [ite_eq_right (Classical.not_not.mpr hveq)]
    exact hAfterSync H td m (LkHeapLeOn.refl _ H) hV2 hFr hm
  · rw [ite_eq_left hveq]
    refine ⟨rt, 0#64, envPtr, H, ext, R_keep, td,
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest,
      hTc, hV2, (fun q c hqc mx hmx => hFr q c hqc mx (by fperm hmx)),
      by fperm hm, fun H1 td1 m1 hle1 _ _ _ _ ⟨_, hV21, hFr1⟩ hm1 => ?_⟩
    refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkSfMixEnvVer envPtr envVer }
    have hBagEq : td2.bag = td1.bag := rfl
    have hFr2 : LkExtFramed ext (td2.mem (H1, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
        F_rest) := by
      intro q c hqc mx hmx
      have hm1q : (cell64 (stRaw + 208#64) (lkSfMixEnvVer envPtr envVer) ⋆
          (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envPtr ⋆
           TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
           td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
           td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
           td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
           td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
           lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
           F_rest)) mx := by
        dsimp only [td2] at hmx; unfold LkDecodeTcStateData.mem at hmx; fperm hmx
      obtain ⟨mC, mRest, huC, hdC, hC, hRest⟩ := sep_iff.mp hm1q
      have hSwap : (td1.mem (H1, ext) stRaw rt 0#64 envPtr ⋆
          lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
          F_rest) (((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).union mRest) := by
        have hDisj : ((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).inter mRest = ∅ := by
          apply ExtHashMap.ext_getElem?; intro k
          have hk := congrArg (·[k]?) hdC
          simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
            ExtHashMap.getElem?_empty] at hk ⊢
          by_cases hkR : k ∈ mRest
          · rw [ite_eq_left hkR] at hk ⊢
            have hnm : k ∉ mC := fun hm => by
              have := ExtHashMap.mem_iff_isSome_getElem?.mp hm
              rw [hk] at this; simp at this
            have hnm' : k ∉ (scalarToBytes i64 td1.envVer).At (stRaw + 208#64) := fun hm => by
              rw [mem_At_iff, scalarToBytes_length] at hm
              exact hnm (by
                have hC' : mC = (Int.toBytes 8 (lkSfMixEnvVer envPtr envVer).toInt).At
                    (stRaw + 208#64) := hC.symm
                rw [hC', mem_At_iff, Int.toBytes_length]; exact hm)
            exact ExtHashMap.getElem?_eq_none hnm'
          · rw [ite_eq_right hkR]
        have t : (cell64 (stRaw + 208#64) td1.envVer ⋆
            (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envPtr ⋆
             TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
             td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
             td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
             td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
             td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
             lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆
             F_rest)) (((scalarToBytes i64 td1.envVer).At (stRaw + 208#64)).union mRest) :=
          sep_iff.mpr ⟨_, mRest, rfl, hDisj, rfl, hRest⟩
        unfold LkDecodeTcStateData.mem; fperm t
      have hIn := hFr1 q c hqc _ (by fperm hSwap)
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hIn
      rw [← huC, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      rcases hIn with hInA | hInB
      · rw [mem_At_iff, scalarToBytes_length] at hInA
        exact Or.inl (by
          have hC' : mC = (Int.toBytes 8 (lkSfMixEnvVer envPtr envVer).toInt).At
              (stRaw + 208#64) := hC.symm
          rw [hC', mem_At_iff, Int.toBytes_length]; exact hInA)
      · exact Or.inr hInB
    exact hAfterSync H1 td2 m2 hle1 (hBagEq ▸ hV21) hFr2
      (by dsimp only [td2]; unfold LkDecodeTcStateData.mem; fperm hm2)

/-- **Constructive `sfWriteOptU32` + `lk_sf_v2_free_tc` Step (`v2NonInd_freeTc_step`):**
writes `errOut` into `outErr` (`outErr ≠ 0#64`), runs `lkSfFreeTcSpec lkTcDestroyExtCoreSpec
c0MheapFreeSpec`, and delivers `LkLiveHeapInv rt H_end m4` + `LiveExprIn H_tc r rE →
LiveExprIn H_end r rE`! -/
theorem v2NonInd_freeTc_step
    {rt stRaw hooks tc outErr r : BitVec 64} {errOut : BitVec 32} {H_tc : LkHeapMap}
    {m2 : Mem 64} {Q : Mem 64 → Prop}
    (htc0 : tc ≠ 0#64) (houtNe : outErr ≠ 0#64)
    (hFreePre : v2NonIndTcFreePreMem rt stRaw hooks tc outErr r H_tc m2)
    (hQ : ∀ (H_end : LkHeapMap) (m4 : Mem 64),
      LkLiveHeapInv rt H_end m4 →
      (r ≠ 0#64 → ∀ rE, LiveExprIn H_tc r rE → LiveExprIn H_end r rE) →
      Q m4) :
    ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
      sfWriteOptU32 outErr errOut m2 fun m3 =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tc, ())
          (fun () m4 => Q m4) m3 := by
  rcases hFreePre with ⟨lh, ln, lp, lps, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err0,
    tcCap, ext0, R_keep, F_rest, h120, hfitTc, hextNone, hlhSc, hV2, hFr0, hm2⟩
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
      (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
        LkAlgHeapInvLe 0 H1 Rx →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆ F_tcClr) m1 → K0 m1) →
      (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
    intro x H0 Rx m0 K0 hSt0 hm0 hk0
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
        funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
      exact lkAlgLe_dec hFr1 (hEqR ▸ hSt0) hm0 fun _ H1 m1 hle _ hSt1 hm1 => hk0 H1 m1 hle hSt1 hm1
    · rw [ite_eq_right hx]
      have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
        funext p; simp [hx]
      exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (hEqR ▸ hSt0) hm0
  let R_base : BitVec 64 → Nat := bagAdd (v2BagOfOptPtr r) R_keep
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
  refine hDecOpt d1 H_tc _ m3a _ hAlg0 hm3a' fun H1 m3b hle1 hAlg1 hm3b => ?_
  refine hDecOpt d2 H1 _ m3b _ hAlg1 hm3b fun H2 m3c hle2 hAlg2 hm3c => ?_
  refine hDecOpt dn H2 R_base m3c _ hAlg2 hm3c fun H3 m3d hle3 hAlg3 hm3d => ?_
  have hleR1 : LkHeapLeOn (HeapReach H_tc (rcSupp R_base)) H_tc H1 :=
    hle1.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; omega) _ hr
  have hleR2 : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 :=
    hle2.anti fun _ hr => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; omega) _ hr
  have hle03 : LkHeapLeOn (HeapReach H_tc (rcSupp R_base)) H_tc H3 :=
    LkHeapLeOn.trans hleR1 fun p o hp ho =>
      let ⟨o2, ho2, a, b, c, d⟩ := hleR2 p o
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
          (fun _ hq => TwoZoneReach.root hq) p hp) ho
      let ⟨o3, ho3, a', b', c', d'⟩ := hle3 p o2
        (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
          (LkHeapLeOn.trans hleR1 fun q oq hq hoq => hleR2 q oq
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR1
              (fun _ h => TwoZoneReach.root h) q hq) hoq)
          (fun _ hq => TwoZoneReach.root hq) p hp) ho2
      ⟨o3, ho3, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
  -- `lkLctxDestroySpec` with scalar `lh` (`lh = 0 ∨ isTaggedScalar lh = true`):
  refine ⟨stRaw, rt, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d, ?_⟩
  dsimp only [lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
  refine ⟨lh, ln, lp, _,
    by dsimp only [F_tcClr] at hm3d; unfold lkTypeCheckerMem at hm3d; fperm hm3d,
    fun m3e hm3e => ?_⟩
  refine Or.inr ?_
  dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hlhSc]
  refine ⟨lps, hooks, _, by fperm hm3e, fun m3f hm3f => ?_⟩
  have hReg120 : (region tc 120 ⋆ region (tc + 120#64) (tcCap - 120) ⋆
      LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest) m3f := by
    have hTcM : (lkTypeCheckerMem tc stRaw 1#64 0#64 lp ds er 0#64 rd mrd fl 0#32 pad
        0#64 0#64 0#64 0#64 natMax ⋆
        (region (tc + 120#64) (tcCap - 120) ⋆
         LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) outErr errOut ⋆ F_rest)) m3f := by
      unfold lkTypeCheckerMem; fperm hm3f
    have h1 := sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) hTcM
    fperm h1
  have hRegCap := nb_region_merge (p := tc) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
    (by omega) (by omega) (by fperm hReg120)
  have hEraseEq : (ext0.insert tc tcCap).erase tc = ext0 := by
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hqt : q = tc
    · subst hqt; simp [hextNone]
    · simp [hqt]
  refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self ext0 tc tcCap)
    (hEraseEq.symm ▸ hFr0W) (by fperm hRegCap) fun m4 hm4 => ?_
  have hInv4 : LkLiveHeapInv rt H3 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm4) hAlg3.2.2.2.2.2.1
  exact hQ H3 m4 hInv4 fun hr0 rE hrE => by
    have hrIn : HeapReach H_tc (rcSupp R_base) r :=
      TwoZoneReach.root (by
        dsimp only [rcSupp, R_base, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle, ↓reduceIte]; omega)
    exact liveExprIn_mono_on hle03 (heapClosed_reach _ _) hrIn hrE

/-! ## 4. All `4` Compiled V2 TC Adapter CIC Soundness Bridges (Arbitrary `hooks`) -/

/-- **Compiled Adapter 1/4 (`lk_sf_v2_ad_check` → `TcInferPostCastB` at `M = 0, fl = 128`):**
discharges `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_check"` for ANY `v` (`okV lps`), ANY
`hooks` (`0#64` Plain OR `blk + 400#64 ≠ 0#64` Live Mode-V), and ANY post-`alloc_tc`/`free_tc`
hooked `invH`! -/
theorem v2NonInd_adCheck_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw e lp outErr : BitVec 64} {le err0 : BitVec 32}
    {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      cell (t := i32) outErr err0 ⋆ F_rest) m)
    (hOkV : okV lps)
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S e ∧ LiveExprIn H1 e eE ∧ LiveLpsIn H1 lp lps)
    (hExitInv : ∀ tc r H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw hooks tc outErr r H_tc m2)
    (hLvlB : LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envPtr, 1#32, e, lp, outErr, ()) m
      (fun (raw, ()) m4 =>
        raw ≠ 0#64 →
          ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
            LkLiveHeapInv rt H_end m4 ∧
            LiveExprIn H_end raw rE ∧
            lkExprLC rE ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty rE ∧
            TrExprS env lkenv lps .empty eE e' ∧
            TrExprS env lkenv lps .empty rE ty' ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' ty' ∧
            u.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u))
      (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.1 _ m _ _ ?_
  dsimp only [lkSfAdExprCbSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSe, hdE, hdlp⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have h7 := nb_tcAll7_of_lower hmE hs hdI hdE'
  have hChk := h7.2.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv1 hfp hSe hdE
    hdlp rfl hLvlB
  refine nb_lkTcFullRecBelow_core_mono (fn := lk_tc_check)
    (by dsimp only [lkTcCoreRecFns];
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChk
    fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
  have hFrPre := hExitInv tc r H' Fr m2 htc0 hInv2
  rcases hFrPre with ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
    tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
  let e0 := lkSfTcErrToAdErr te0
  let errOut := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
  let Qout : Mem 64 → Prop := fun m4 =>
    r ≠ 0#64 →
      ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
        LkLiveHeapInv rt H_end m4 ∧ LiveExprIn H_end r rE ∧ lkExprLC rE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' ty' ∧
        u.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u)
  have hStep := v2NonInd_freeTc_step (errOut := errOut) (Q := Qout) htc0 houtNe
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    fun H_end m4 hInvEnd hLiveEnd hr0 => by
      obtain ⟨_, rE, e', ty', u, hdr, hlcR, hcohR, _, htrE, htrR, hT, hBu, hTyS⟩ := hPostR hr0
      exact ⟨H_end, rE, e', ty', u, hInvEnd, hLiveEnd hr0 rE hdr, hlcR, hcohR, htrE, htrR, hT,
        hBu, hTyS⟩
  obtain ⟨te1, R1, hTe1, hW1⟩ := hStep
  have hTeEq : te1 = te0 := Option.some.inj
    ((loadVal_cell (by decide) hTe1).symm.trans
      (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
  subst hTeEq
  exact ⟨te1, R1, hTe1, hW1⟩

/-- **Compiled Adapter 2/4 (`lk_sf_v2_ad_ensure_sort` → `HasTypeCastB ... (.sort u')` at
`M = 0, fl = 128`):** -/
theorem v2NonInd_adEnsureSort_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw sortEPtr tyPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {sE : LkExpr} {x' sortE' : VExpr} {w : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      cell (t := i32) outErr err0 ⋆ F_rest) m)
    (hOkV : okV lps)
    (hlcS : lkExprLC sE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hBw : w.eval v ≤ 8)
    (hx : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE')
    (hsT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧ LiveExprIn H1 sortEPtr sE)
    (hExitInv : ∀ tc r H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw hooks tc outErr r H_tc m2) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envPtr, 1#32, sortEPtr, tyPtr, outErr, ()) m
      (fun (raw, ()) m4 =>
        raw ≠ 0#64 →
          ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
            LkLiveHeapInv rt H_end m4 ∧
            u'.WF lps.length ∧
            LiveExprIn H_end raw (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧
            u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u'))
      (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.1 _ m _ _ ?_
  dsimp only [lkSfAdExprCbSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSsp, hSty, hdSE⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have h7 := nb_tcAll7_of_lower hmE hs hdI hdE'
  have hEs := (h7.2.2.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv1 hfp hSsp
    hSty ⟨sE, hdSE, hlcS, hcohS, htrS⟩ hBw hx hsT).2
  refine nb_lkTcFullRecBelow_core_mono (fn := lk_tc_ensure_sort)
    (by dsimp only [lkTcCoreRecFns];
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpE_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hEs
    fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
  rcases hExitInv tc r H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
  let e0 := lkSfTcErrToAdErr te0
  let errOut := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
  let Qout : Mem 64 → Prop := fun m4 =>
    r ≠ 0#64 →
      ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
        LkLiveHeapInv rt H_end m4 ∧ u'.WF lps.length ∧
        LiveExprIn H_end r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        u'.eval v ≤ 8 ∧ HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')
  have hStep := v2NonInd_freeTc_step (errOut := errOut) (Q := Qout) htc0 houtNe
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
    fun H_end m4 hInvEnd hLiveEnd hr0 => by
      obtain ⟨_, uE, u', hwfU, hduE, huL, hBu, hT⟩ := hPostR hr0
      exact ⟨H_end, uE, u', hInvEnd, hwfU, hLiveEnd hr0 (.sort uE) hduE, huL, hBu, hT⟩
  obtain ⟨te1, R1, hTe1, hW1⟩ := hStep
  have hTeEq : te1 = te0 := Option.some.inj
    ((loadVal_cell (by decide) hTe1).symm.trans
      (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
  subst hTeEq
  exact ⟨te1, R1, hTe1, hW1⟩

/-- **Compiled Adapter 3/4 (`lk_sf_v2_ad_is_prop` → `HasTypeCastB ... (.sort .zero)` at
`M = 0, fl = 128`):** -/
theorem v2NonInd_adIsProp_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw tyPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      cell (t := i32) outErr err0 ⋆ F_rest) m)
    (hOkV : okV lps)
    (hlcTy : lkExprLC tyE)
    (hcohTy : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE)
    (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hTySort : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S tyPtr ∧ LiveExprIn H1 tyPtr tyE)
    (hExitInv : ∀ tc H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw hooks tc outErr 0#64 H_tc m2) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envPtr, 1#32, tyPtr, outErr, ()) m
      (fun (r, ()) _ =>
        r ≠ 0#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero))
      (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.2.1 _ m _ _ ?_
  dsimp only [lkSfAdIsPropSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSty, hdTy⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have h7 := nb_tcAll7_of_lower hmE hs hdI hdE'
  have hpre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty true tyE ∨
      ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u' := by
    by_cases hsrt : ∃ uE u', lkStripMData tyE = .sort uE ∧ lkLevelToVLevel lps uE = some u'
    · exact Or.inr hsrt
    · exact Or.inl ⟨(fun hc => by cases hc), fun _ =>
        ⟨⟨ty', .sort u, htrTy, hTySort⟩, fun uE u' hst huL => False.elim (hsrt ⟨uE, u', hst, huL⟩)⟩⟩
  have hIp := h7.2.2.2.2.2 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv1 hfp hSty
    hdTy hlcTy hpre
  refine nb_lkTcFullRecBelow_core_mono (fn := lk_tc_is_prop)
    (by dsimp only [lkTcCoreRecFns];
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hIp
    fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
  rcases hExitInv tc H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    let e0 := lkSfTcErrToAdErr te0
    let errOut := if e0 = 0#32 then 13#32 else e0
    let Qerr : Mem 64 → Prop := fun _ =>
      (0#32 : BitVec 32) ≠ 0#32 →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)
    obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut) (Q := Qerr) htc0 houtNe
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun _ _ _ _ h => absurd rfl h
    have hTeEq : te1 = te0 := Option.some.inj
      ((loadVal_cell (by decide) hTe1).symm.trans
        (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
    subst hTeEq
    exact ⟨te1, R1, hTe1, hW1⟩
  · rw [ite_eq_right h2]
    let Qok : Mem 64 → Prop := fun _ =>
      (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)
    obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32) (Q := Qok) htc0 houtNe
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun _ _ _ _ hne => by
        by_cases h1 : res = 1#32
        · obtain ⟨_, ty1', htr1, hTy1⟩ := hPostR h1
          have hEq := hmE.metaCast.tr_defeq (p := 0#64) trivial
            (Spec.TcEnvMetaSound.VLCtxDefEqCastB.refl .empty)
            htr1 htrTy (hcohTy.top ty1' ty' htr1 htrTy) hTy1
          exact IsDefEqCastB.refl_r hEq
        · rw [ite_eq_right h1] at hne; exact absurd rfl hne
    exact hW1

/-- **Compiled Adapter 4/4 (`lk_sf_v2_ad_is_def_eq` → `IsDefEqCastB ... (.sort u')` at
`M = 0, fl = 128`):** -/
theorem v2NonInd_adIsDefEq_cic_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {Frame : Type} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    {rt envPtr envVer stRaw hooks ctxRaw tPtr sPtr outErr : BitVec 64} {le err0 : BitVec 32}
    {tE sE : LkExpr} {t' s' : VExpr} {w u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {R_keep : Bag} {td : LkDecodeTcStateData}
    {F_rest : Mem 64 → Prop} {m : Mem 64}
    {invH : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64) (hEnvNe : envPtr ≠ 0#64)
    (houtNe : outErr ≠ 0#64)
    (hTc : sfSafeTcInv (H, ext) stRaw envPtr td)
    (hV2 : v2HeapInv H (bagAdd td.bag R_keep))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest))
    (hEnvVer : ∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      cell (t := i32) outErr err0 ⋆ F_rest) m)
    (hOkV : okV lps)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hBw : w.eval v ≤ 8)
    (htW : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w))
    (hsU : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u))
    (hTriad : ∀ tc, tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc) 0
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt 0#64 stRaw tc (invH tc)
        (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ tc m1, tc ≠ 0#64 →
      v2NonIndTcAllocPostMem rt envPtr stRaw hooks tc H ext R_keep
        (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆ cell (t := i32) outErr err0 ⋆ F_rest)
        m1 →
      ∃ H1 S Fr, invH tc H1 Fr .empty lps 128 m1 ∧ LiveFootprint H1 S ∧
        S tPtr ∧ S sPtr ∧ LiveExprIn H1 tPtr tE ∧ LiveExprIn H1 sPtr sE)
    (hExitInv : ∀ tc H_tc Fr m2, tc ≠ 0#64 → invH tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw hooks tc outErr 0#64 H_tc m2) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ_tc semL2 Γ1b "lk_sf_v2_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] (ctxRaw, envPtr, 1#32, tPtr, sPtr, outErr, ()) m
      (fun (r, ()) _ =>
        r ≠ 0#32 →
          ∃ u' : VLevel, u'.eval v ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort u'))
      (fun _ _ _ _ => False) := by
  have hAd4 := sfV2AdTcEnv_has_4adapters_cic_M0_fl128 deps api hL2Sub ro Ψ_tc Ψ1b hΨtcM hΨ1bLe hB
  refine hAd4.2.2.2 _ m _ _ ?_
  dsimp only [lkSfAdIsDefEqSpec]
  refine v2NonInd_allocTc_step hCtxNe hStNe hEnvNe hTc hV2 hFr hEnvVer hm
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right houtNe]
      obtain ⟨R, hCell⟩ := sep_ex_r.mp hm1
      exact ⟨err0, R, hCell, fun _ _ h => absurd rfl h⟩)
    fun tc m1 htc0 hPost => ?_
  dsimp only; rw [ite_eq_right htc0]
  obtain ⟨H1, S, Fr, hInv1, hfp, hSt, hSs, hdt, hds⟩ := hEnterInv tc m1 htc0 hPost
  obtain ⟨hs, hdI, hdE'⟩ := hTriad tc htc0
  have h7 := nb_tcAll7_of_lower hmE hs hdI hdE'
  have hPair : TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v .empty tE sE t' s' (.sort w) :=
    Or.inl ⟨htW, Or.inl ⟨.sort u, hsU⟩⟩
  have hDeq := h7.2.2.1 (X := fun _ _ _ _ => False) (Nat.le_refl 128) hOkV hInv1 hfp hSt hSs
    hdt hds hlcT hlcS hcohT hcohS htrT htrS hPair
  refine nb_lkTcFullRecBelow_core_mono (fn := lk_tc_is_def_eq)
    (by dsimp only [lkTcCoreRecFns];
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    (fun _ _ _ _ X1 _ X2 h hi => nb_wrapExpB_mono (X1 := X1) (X2 := X2) h hi)
    _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDeq
    fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
  rcases hExitInv tc H' Fr m2 htc0 hInv2 with
    ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
     tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    let e0 := lkSfTcErrToAdErr te0
    let errOut := if e0 = 0#32 then 13#32 else e0
    let Qerr : Mem 64 → Prop := fun _ =>
      (0#32 : BitVec 32) ≠ 0#32 →
        ∃ u' : VLevel, u'.eval v ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort u')
    obtain ⟨te1, R1, hTe1, hW1⟩ := v2NonInd_freeTc_step (errOut := errOut) (Q := Qerr) htc0 houtNe
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun _ _ _ _ h => absurd rfl h
    have hTeEq : te1 = te0 := Option.some.inj
      ((loadVal_cell (by decide) hTe1).symm.trans
        (loadVal_cell (by decide) (by unfold lkTypeCheckerMem lkKernelDiagMem at hm2'; fperm hm2')))
    subst hTeEq
    exact ⟨te1, R1, hTe1, hW1⟩
  · rw [ite_eq_right h2]
    let Qok : Mem 64 → Prop := fun _ =>
      (if res = 1#32 then 1#32 else 0#32) ≠ 0#32 →
        ∃ u' : VLevel, u'.eval v ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort u')
    obtain ⟨_, _, _, hW1⟩ := v2NonInd_freeTc_step (errOut := 0#32) (Q := Qok) htc0 houtNe
      ⟨lh, ln, lp0, lps0, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te0, pad, err1,
       tcCap, ext0, R_keep0, F_rest0, h120, hfitTc, hextNone, hlhSc, hV2', hFr0', hm2'⟩
      fun _ _ _ _ hne => by
        by_cases h1 : res = 1#32
        · exact ⟨w, hBw, hPostR h1⟩
        · rw [ite_eq_right h1] at hne; exact absurd rfl hne
    exact hW1

end

#assert_std3 v2NonIndTcAllocPostMem
#assert_std3 v2NonIndTcFreePreMem
#assert_std3 sfV2AdTcEnv_has_4adapters_cic_M0_fl128
#assert_std3 v2NonInd_allocTc_step
#assert_std3 v2NonInd_freeTc_step
#assert_std3 v2NonInd_adCheck_cic_sound
#assert_std3 v2NonInd_adEnsureSort_cic_sound
#assert_std3 v2NonInd_adIsProp_cic_sound
#assert_std3 v2NonInd_adIsDefEq_cic_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeBase
