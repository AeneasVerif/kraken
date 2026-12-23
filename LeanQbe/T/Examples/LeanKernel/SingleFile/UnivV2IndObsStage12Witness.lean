/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Observation & Stages 1–2 Zero-Hypothesis Witness
(`SingleFile/UnivV2IndObsStage12Witness`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) compile-time
`#eval`-verified **`0`-hypothesis (`isForall = false`, both raw and `Meta.whnf`)** non-vacuity
witness exercising ALL three modules of `P4-IndObs-1` (`UnivV2IndObsBase`,
`UnivV2IndObsHeader`, `UnivV2IndObsStage12`):

1. **Real 778-Fn Compiled `sfV2IndCanonPreEnv` Conjunction (`v2ObsEnvAll` & `v2ObsEnvConj`)**:
   - Constructs `witObsSemAt` / `witObsSemL2` (`Func.wpRoInd` budget-indexed Layer-2 semantics
     over real `155`-fn `lkSfTcEngineSccMod` at `M = 0, fl = 128`, `maxB = 3354`), proving
     `sfV2IndCanonPreEnv_postMono`, `sfV2IndCanonPreEnv_all`, `sfV2IndCanonPreEnv_conj`, AND
     `sfV2IndPreEnv_l1l2_le_canon` on the real compiled `592 + 155 + 31`-fn environment!
2. **Concrete Finite `Mem 64` `V2IndObsEntryInv` & Live `lk_sf_v2_ad_add_inductive`**:
   - Constructs a concrete finite `Mem 64` inside genuine `MultiHeapInv` (reusing
     `wit_base_9reg_heap` with live heap-allocated `.mutualDefnDecl []` at `pMut`!) inhabiting
     EVERY conjunct of `V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64
     witEnvRaw pMut outErr (.mutualDefnDecl []) m0`, and fires
     `sfV2IndCanonΓ_has_ad_add_inductive_canon` on `sfV2IndCanonΓ` returning `rc = 13#32`!
3. **Semantic Layer-1, Hook, & Stage-1 Extraction Bridges (`False : Prop`)**:
   - Exercises `lkLevel_isNeverZero_to_vLevel`, `lkLevel_isAlwaysZero_to_vLevel`,
     `lkMkRecName_eq_vNameMkRec`, `V2IndObsHookGuard` on `witBoxLkIt`,
     `v2Stage1CheckOkCastB` + `v2Obs_teleWFCastB_append`, and `v2Obs_rd32_step`!
4. **Compiled `lk_v2_ind_check_dup_lparams` Refinement & Obstruction Lemma**:
   - Fires `sfV2IndPreEnv_has_check_dup_lparams` + `v2Obs_check_dup_lparams_refine` on `[]`
     (`1#64`) in concrete `m0` AND instantiates `v2IndHeaderObs_nil_forces_lpsOk` in `∅`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage12Witness: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivAddIndSnapWpBase UnivAddDeclIndWpBase UnivDecodeSpec UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (lkInDeg rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivMpzBoundLeBase (lkNatPairCompat_of_liveHeapInv_sub)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundScc UnivTcBudgetStepSoundTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSoundWitness
open UnivV2SimpleIndExtractTop UnivV2SimpleIndExtractWitness
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2SimpleIndSafeWitness
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage1Loop UnivV2IndObsStage1Walk UnivV2IndObsStage12
open scoped LeanQbe.T.FC

private theorem witObs_l1_mem_and_xfree (ro : RoState) (M : Module)
    {g : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : sfCanonΓL1 M ro g as bs xs m Q X) :
    g ∈ M.fns.map Fn.name ∧ sfCanonΓL1 M ro g as bs xs m Q (fun _ _ _ _ => False) :=
  ⟨Classical.byContradiction fun hnin => (foldFnEnv_eq_of_not_mem hnin).mp h,
   foldFnEnv_xFree ro sfBotCodeSpec _ M.fns g as bs xs m Q X _ h⟩

private theorem witObs_1bPlain_xMono (M : Module) (ro : RoState) :
    EnvXMono (sfCanonΓ1bPlain M ro) :=
  v2Obs_envXFree_to_xMono (foldFnEnv_xFree ro sfBotCodeSpec (sfCanonΓL1 M ro) lkSfAccHookMod.fns)

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ2
  sfV2IndCanonPreEnv sfV2IndCanonΓ sfV2IndPreEnv

private theorem witObs_l1_le_l1l2 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfV2IndL1L2Base ro) :=
  fun _ _ _ _ _ _ _ h => Or.inl (witObs_l1_mem_and_xfree ro lkSfRtLiveMod h)

/-! ## 1. `Func.wpRoInd`-Based Budgeted Layer-2 Semantics (`witObsSemAt` / `witObsSemL2`) -/

public section

/-- Budget-indexed `Func.wpRoInd` Layer-2 semantics over real `155`-fn `lkSfTcEngineSccMod`,
supporting BOTH `SfL2BudgetApi` (`M = 0, fl = 128`, `maxB = 3354`) AND universal postcondition
conjunction (`v2ObsEnvAll`). -/
@[expose] def witObsSemAt (Γ₀ : Env) : Nat → Env
  | 0 => fun nm as bs xs m Q X =>
      (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧ Γ₀ nm as bs xs m Q X
  | k + 1 => fun nm as bs xs m Q X => witObsSemAt Γ₀ k nm as bs xs m Q X ∨
      ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧ ∃ (ha : f.as = as) (hb : f.rs = bs),
        Func.wpRoInd RoState.empty (witObsSemAt Γ₀ k) sfBotCodeSpec f.body (ha ▸ xs) m
          (fun r m' => Q (hb ▸ r) m') X

/-- Concrete Layer-2 `Func.wpRoInd` semantics at `MR 123` `M = 0, fl = 128` ceiling
`sfTcSoundBudgetC 0 * (128 + 1) = 3354`. -/
@[expose] def witObsSemL2 (Γ₀ : Env) : Env := witObsSemAt Γ₀ (sfTcSoundBudgetC 0 * (128 + 1))

end

private theorem witObs_l2Scc_wf : ∀ f ∈ lkSfTcEngineSccMod.fns, f.Wf :=
  fun f hf => lkSfTcEngine_fns_wf f hf

private theorem witObs_l2Scc_nodup : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
  have hS := sfBudSccCovers_b.1
  simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.2

private theorem witObs_fn_unique_of_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem witObsSemAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty) ih
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp⟩

private theorem witObsSemAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witObsSemAt_postMono (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q₁ Q₂ X himp ⟨hs, hn, h⟩ => ⟨hs, hn, hM g as bs xs m Q₁ Q₂ X himp h⟩
  | k + 1 => fun g as bs xs m Q₁ Q₂ X himp h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witObsSemAt_postMono Γ₀ hM k g as bs xs m Q₁ Q₂ X himp h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_mono (fun r m' hq => himp r m' hq) (fun _ _ _ _ hx => hx) _ m hwp⟩

private theorem witObsSemAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witObsSemAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem witObsSemAt_fn_body (Γ₀ : Env) :
    ∀ (k : Nat) {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X : XPost},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      witObsSemAt Γ₀ k nm as bs xs m Q X →
      ∃ j < k, ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧
        ∃ (ha : f.as = as) (hb : f.rs = bs),
          Func.wpRoInd RoState.empty (witObsSemAt Γ₀ j) sfBotCodeSpec f.body (ha ▸ xs) m
            (fun r m' => Q (hb ▸ r) m') X
  | 0, _, _, _, _, _, _, _, hmem, ⟨_, hnot, _⟩ => False.elim (hnot hmem)
  | k + 1, _, _, _, _, _, _, _, hmem, Or.inl h => by
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := witObsSemAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem witObsSemAt_all (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) (k : Nat) : v2ObsEnvAll (witObsSemAt Γ₀ k) := by
  induction k with
  | zero =>
    intro ι hne nm as bs xs m Qs X hAll
    haveI : Nonempty ι := hne
    obtain ⟨i0⟩ := hne
    exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
  | succ k ih =>
    intro ι hne nm as bs xs m Qs X hAll
    haveI : Nonempty ι := hne
    obtain ⟨i0⟩ := hne
    by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · obtain ⟨j0, hj0, f0, hf0, hnm0, ha0, hb0, _⟩ :=
        witObsSemAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
      subst hnm0; subst ha0; subst hb0
      refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
      refine v2Obs_func_wpRoInd_all (witObs_l2Scc_wf f0 hf0)
        (witObsSemAt_postMono Γ₀ hM k) (witObsSemAt_xMono Γ₀ hX k)
        ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
      obtain ⟨ji, hji, fi, hfi, hnmi, hai, hbi, hwpi⟩ :=
        witObsSemAt_fn_body Γ₀ (k + 1) hmem (hAll i)
      have hfeq : fi = f0 := witObs_fn_unique_of_nodup witObs_l2Scc_nodup hfi hf0 hnmi
      subst hfeq
      exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
        (witObsSemAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
    · refine Or.inl (ih fun i => ?_)
      rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
      · exact h1
      · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))

private theorem witObsApi :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := witObsSemAt_mono
  hbmono := witObsSemAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ hsc _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem witObs_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witObs_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem witObs_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [witObs_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact witObs_fn_unique_of_nodup (listNodup_nodup hS.2)
    (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem witObsDeps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) witObs_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witObs_l2Mod_fns_eq
  hAllNodup := by
    rw [witObs_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witObs_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witObs_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witObs_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hAll := List.nodup_append.mpr ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23,
      fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
    simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll
  hSemPlainMono _ _ h := witObsSemAt_mono _ _ _ h
  hSemPlainXMono _ h := witObsSemAt_xMono _ h _
  hSemMono _ _ h := witObsSemAt_mono _ _ _ h
  hSemXMono _ h := witObsSemAt_xMono _ h _

/-! ## 2. Concrete Finite `Mem 64` `V2IndObsEntryInv` Builder (`.mutualDefnDecl []`) -/

private def witObsMutObj : LkHeapObj :=
  ⟨⟨1#32, 16#16, 1#8, 5#8⟩, 16, .ctor [1#64] []⟩

private theorem witObs_cell32_bytes (p : BitVec 64) (v : BitVec 32) :
    ∃ mC : Mem 64, cell (t := i32) p v mC ∧ region p 4 mC :=
  ⟨(scalarToBytes i32 v).At p, rfl, ⟨scalarToBytes i32 v, scalarToBytes_length i32 v, rfl⟩⟩

private theorem witObs_cell64_zero_split (a : BitVec 64) :
    cell64 a 0#64 = (cell (t := i32) a 0#32 ⋆ cell (t := i32) (a + 4#64) 0#32) := by
  let b4 := scalarToBytes i32 0#32
  have hBytes : Int.toBytes 8 (0#64 : BitVec 64).toInt = b4 ++ b4 := by decide
  have hLen4 : b4.length = 4 := scalarToBytes_length i32 0#32
  have hDisj : (b4.At a).inter (b4.At (a + 4#64)) = ∅ := by
    ext k x; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases h1 : k ∈ b4.At a
    · by_cases h2 : k ∈ b4.At (a + 4#64)
      · exfalso
        obtain ⟨i, hi, heqi⟩ := (mem_At_iff b4 a k).mp h1
        obtain ⟨j, hj, heqj⟩ := (mem_At_iff b4 (a + 4#64) k).mp h2
        rw [hLen4] at hi hj
        have heq : a + BitVec.ofNat 64 i = a + (4#64 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]; exact heqi.symm.trans heqj
        have hEq0 : BitVec.ofNat 64 i = 4#64 + BitVec.ofNat 64 j := by
          have := congrArg (· - a) heq; bv_omega
        have h0 := congrArg BitVec.toNat hEq0
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h0
        omega
      · simp [h2]
    · simp [ExtHashMap.getElem?_eq_none h1]
  funext mx; apply propext
  unfold cell64 cell; change (Int.toBytes 8 (0#64 : BitVec 64).toInt).At a = mx ↔
    (Eq (b4.At a) ⋆ Eq (b4.At (a + 4#64))) mx
  rw [hBytes, List.At_append, hLen4]
  · constructor
    · intro h; exact sep_iff.mpr ⟨b4.At a, b4.At (a + 4#64), h, hDisj, rfl, rfl⟩
    · intro h; obtain ⟨_, _, hu, _, rfl, rfl⟩ := sep_iff.mp h; exact hu
  · rw [hLen4]; decide

private theorem witObs_sfCtxOut_bytes (ctxRaw stRaw : BitVec 64) :
    ∃ mC : Mem 64,
      (sfCtxMem ctxRaw stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell (t := i32) (ctxRaw + 40#64) 0#32) mC ∧ region ctxRaw 44 mC := by
  let ws : List (BitVec 64) := [stRaw, 0#64, 64#64, 128#64, 0#64]
  have hmA := array64_bytes ctxRaw ws (by simp [ws])
  have hRegA : region ctxRaw 40 ((bytes64 ws).At ctxRaw) :=
    ⟨bytes64 ws, by simp [bytes64_length, ws], rfl⟩
  let mA := (bytes64 ws).At ctxRaw
  obtain ⟨mO, hmO, hRegO⟩ := witObs_cell32_bytes (ctxRaw + 40#64) 0#32
  have hDisj : mA.inter mO = ∅ := by
    obtain ⟨bsA, hlenA, hEqA⟩ := hRegA
    obtain ⟨bsO, hlenO, hEqO⟩ := hRegO
    dsimp only [mA] at hEqA ⊢
    rw [hEqA, hEqO]
    ext k a; simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases h1 : k ∈ bsA.At ctxRaw
    · by_cases h2 : k ∈ bsO.At (ctxRaw + 40#64)
      · exfalso
        obtain ⟨i, hi, heqi⟩ := (mem_At_iff bsA ctxRaw k).mp h1
        obtain ⟨j, hj, heqj⟩ := (mem_At_iff bsO (ctxRaw + 40#64) k).mp h2
        rw [hlenA] at hi; rw [hlenO] at hj
        have heq : ctxRaw + BitVec.ofNat 64 i = ctxRaw + (40#64 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]; exact heqi.symm.trans heqj
        have hEq0 : BitVec.ofNat 64 i = 40#64 + BitVec.ofNat 64 j := by
          have := congrArg (· - ctxRaw) heq; bv_omega
        have h0 := congrArg BitVec.toNat hEq0
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h0
        omega
      · simp [h2]
    · simp [ExtHashMap.getElem?_eq_none h1]
  have hReg44 : region ctxRaw 44 (mA.union mO) := by
    have hsep : (region ctxRaw 40 ⋆ region (ctxRaw + 40#64) 4) (mA.union mO) :=
      sep_iff.mpr ⟨mA, mO, rfl, hDisj, hRegA, hRegO⟩
    rw [region_merge_eq (n1 := 40) (n2 := 4) (n := 44) (by decide) (by decide)] at hsep
    exact hsep
  have hmA1 : (array64 ctxRaw ws ⋆ cell (t := i32) (ctxRaw + 40#64) 0#32) (mA.union mO) :=
    sep_iff.mpr ⟨mA, mO, rfl, hDisj, hmA, hmO⟩
  refine ⟨mA.union mO, ?_, hReg44⟩
  have ha : ∀ (a b c : BitVec 64), a + b + c = a + (b + c) := fun a b c => BitVec.add_assoc a b c
  dsimp only [ws] at hmA1; simp only [array64_cons, array64_nil, sep_emp, ha] at hmA1
  rw [show (8 : BitVec 64) = 8#64 from rfl,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
      show (8#64 : BitVec 64) + 16#64 = 24#64 by decide,
      show (8#64 : BitVec 64) + 24#64 = 32#64 by decide,
      witObs_cell64_zero_split (ctxRaw + 32#64), ha,
      show (32#64 : BitVec 64) + 4#64 = 36#64 by decide] at hmA1
  unfold sfCtxMem; fperm hmA1

private theorem witObs_entryInv_builder :
    ∃ (ctxRaw decl outErr : BitVec 64) (m0 : Mem 64),
      outErr ≠ 0#64 ∧
      (∃ R, (cell (t := i32) outErr 0#32 ⋆ R) m0) ∧
      V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64 witEnvRaw decl outErr
        (.mutualDefnDecl []) m0 := by
  obtain ⟨pDs, pMut, pSort, pCval, pAxVal, pAxDecl, pSlots, regs, m0,
    hDs0, _, _, _, hMut0, hMutAl, hMutNs, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hSl0, _, hSlNw, _, hnd7, _, _, hm0⟩ := wit_base_9reg_heap
  let live :=
    (((((AllocMap.empty.insert pDs 128).insert pMut 16).insert pSort 32).insert
      pCval 32).insert pAxVal 32).insert pAxDecl 16 |>.insert pSlots 512
  let rm : LkRtMeta := ⟨pDs, 0, 16, 1, 0, 0⟩
  let H : LkHeapMap := fun q => if q = pMut then some witObsMutObj else none
  let ext : AllocMap :=
    ((((AllocMap.empty.insert pSort 32).insert pCval 32).insert pAxVal 32).insert
      pAxDecl 16).insert pSlots 512
  let ed := LkDecodeEnvData.empty
  let td := LkDecodeTcStateData.init 1#64 (lkTcEnvVerTag witEnvRaw 0#64)
  let outErr := pSlots + 40#64
  have hOut0 : outErr ≠ 0#64 := fun hz => by
    have h1 := congrArg BitVec.toNat hz
    simp [outErr, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : pSlots.toNat + 40 < 2 ^ 64)] at h1
  let F := region (pSlots + 44#64) 468 ⋆ region pSort 32 ⋆ region pCval 32 ⋆
    region pAxVal 32 ⋆ region pAxDecl 16
  let F_call : BitVec 32 → Mem 64 → Prop := fun oe =>
    sfCtxMem pSlots witStRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
  obtain ⟨mRm, hmRm, hRegRm⟩ := rtMeta_mem_bytes_w witRt rm
  obtain ⟨m1, hm1⟩ := region_replace_w (by fperm hm0) mRm hmRm hRegRm
  obtain ⟨mE, hmE, hRegE⟩ :=
    envStruct_mem_bytes_w witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64
  obtain ⟨m2, hm2⟩ := region_replace_w (by fperm hm1) mE hmE hRegE
  obtain ⟨mT, hmT, hRegT⟩ := tcInit_mem_bytes_w (H, ext) witStRaw witRt witEnvRaw 1#64
    (lkTcEnvVerTag witEnvRaw 0#64)
  obtain ⟨m3, hm3⟩ := region_replace_w (by fperm hm2) mT hmT hRegT
  obtain ⟨mMut, hmMut, hRegMut⟩ := ctorObj_mem_bytes_w (p := pMut) (hdr := witObsMutObj.hdr)
    (cap := 16) (objs := [1#64]) (sc := []) (by decide) (by decide)
  obtain ⟨m4, hm4⟩ := region_replace_w (by fperm hm3) mMut hmMut hRegMut
  have hm4Sp : ((region pSlots 44 ⋆ region (pSlots + 44#64) 468) ⋆
      (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
       lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
       td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ region pDs 128 ⋆
       witObsMutObj.atPtr pMut ⋆ region pSort 32 ⋆ region pCval 32 ⋆
       region pAxVal 32 ⋆ region pAxDecl 16)) m4 := by
    have h0 : (region pSlots 512 ⋆
        (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
         lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆
         td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ region pDs 128 ⋆
         witObsMutObj.atPtr pMut ⋆ region pSort 32 ⋆ region pCval 32 ⋆
         region pAxVal 32 ⋆ region pAxDecl 16)) m4 := by fperm hm4
    rw [region_split_at (a := 44) (b := 512) (by decide) (by omega)] at h0
    exact h0
  obtain ⟨mCtx, hmCtx, hRegCtx⟩ := witObs_sfCtxOut_bytes pSlots witStRaw
  obtain ⟨m5, hm5⟩ := region_replace_w (by fperm hm4Sp) mCtx hmCtx hRegCtx
  obtain ⟨mDs, mRest5, hu5, hd5, hDsReg, hRest5⟩ := sep_iff.mp (by fperm hm5 :
    (region pDs 128 ⋆ _) m5)
  obtain ⟨dsRest, hdsLen, hdsArr⟩ := region_to_array64 16 (by decide) hDsReg
  have hDelMem : lkDelStackMem rm [] dsRest 128 mDs := by
    unfold lkDelStackMem; rw [ite_eq_right (by decide : (16 : Nat) ≠ 0)]
    simp only [List.nil_append]
    rw [show (128 - 16 * 8 : Nat) = 0 from rfl, region_zero, sep_emp]; exact hdsArr
  have hm6 := sep_iff.mpr ⟨mDs, mRest5, hu5, hd5, hDelMem, hRest5⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd7
  obtain ⟨⟨hDsMut, hDsSort, hDsCv, hDsAv, hDsAd, hDsSl⟩,
    ⟨hMutSort, hMutCv, hMutAv, hMutAd, hMutSl⟩,
    ⟨hSortCv, hSortAv, hSortAd, hSortSl⟩,
    ⟨hCvAv, hCvAd, hCvSl⟩, ⟨hAvAd, hAvSl⟩, hAdSl⟩ := hnd7
  have hLiveEq : ∀ q, live q =
      if q = pSlots then some 512 else if q = pAxDecl then some 16
      else if q = pAxVal then some 32 else if q = pCval then some 32
      else if q = pSort then some 32 else if q = pMut then some 16
      else if q = pDs then some 128 else none := fun q => by
    simp [live, AllocMap.insert, AllocMap.empty]
  have hExtSub : ∀ p c, ext p = some c → live p = some c := by
    intro p c hp; simp only [ext, AllocMap.insert, AllocMap.empty] at hp; rw [hLiveEq]
    split at hp
    · subst_vars; cases hp; simp
    · split at hp
      · subst_vars; cases hp; simp [hAdSl]
      · split at hp
        · subst_vars; cases hp; simp [hAvSl, hAvAd]
        · split at hp
          · subst_vars; cases hp; simp [hCvSl, hCvAd, hCvAv]
          · split at hp
            · subst_vars; cases hp; simp [hSortSl, hSortAd, hSortAv, hSortCv]
            · cases hp
  have hLiveIff : ∀ p, (∃ c, live p = some c) ↔
      p ∈ ([pMut] : List (BitVec 64)) ∨ p ∈ ([] : List (BitVec 64)) ∨
      (0 < rm.delCap ∧ p = rm.delStack) ∨ (∃ c, ext p = some c) ∨
      (∃ q o lcap, (H q = some o ∨ LkHeapMap.empty q = some o) ∧
        o.pay.mpzBuf? = some (p, lcap)) := by
    intro p; constructor
    · rintro ⟨c, hc⟩; rw [hLiveEq] at hc
      by_cases h1 : p = pSlots
      · subst h1; right; right; right; left; exact ⟨512, by simp [ext]⟩
      by_cases h2 : p = pAxDecl
      · subst h2; right; right; right; left; exact ⟨16, by simp [ext, h1]⟩
      by_cases h3 : p = pAxVal
      · subst h3; right; right; right; left; exact ⟨32, by simp [ext, h1, h2]⟩
      by_cases h4 : p = pCval
      · subst h4; right; right; right; left; exact ⟨32, by simp [ext, h1, h2, h3]⟩
      by_cases h5 : p = pSort
      · subst h5; right; right; right; left; exact ⟨32, by simp [ext, h1, h2, h3, h4]⟩
      by_cases h6 : p = pMut
      · subst h6; left; simp
      by_cases h7 : p = pDs
      · subst h7; right; right; left; exact ⟨by simp [rm], rfl⟩
      simp [h1, h2, h3, h4, h5, h6, h7] at hc
    · rintro (hpM | hpQ | ⟨_, rfl⟩ | ⟨c, hc⟩ | ⟨q, o, lcap, hq | hq, hmpz⟩)
      · simp at hpM; subst hpM
        exact ⟨16, by rw [hLiveEq]; simp [hMutSl, hMutAd, hMutAv, hMutCv, hMutSort]⟩
      · cases hpQ
      · exact ⟨128, by rw [hLiveEq]; simp [hDsSl, hDsAd, hDsAv, hDsCv, hDsSort, hDsMut]⟩
      · exact ⟨c, hExtSub p c hc⟩
      · dsimp only [H] at hq; split at hq
        · cases hq; simp [witObsMutObj, LkObjPayload.mpzBuf?] at hmpz
        · cases hq
      · cases hq
  have hmZone : (LkTwoZoneExtInv witRt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ ed.mem (H, ext) witEnvRaw ⋆
      F_call 0#32) m5 := by
    have hCore : (LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 ⋆
        (td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ ed.mem (H, ext) witEnvRaw ⋆
         F_call 0#32)) m5 := by
      have hmSplit : ((MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆
          lkDelStackMem rm [] dsRest 128 ⋆ lkHeapObjsMem H [pMut] ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆
          (td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ ed.mem (H, ext) witEnvRaw ⋆
           F_call 0#32)) m5 := by
        have hObjs : lkHeapObjsMem H [pMut] = witObsMutObj.atPtr pMut := by
          funext mx; simp [lkHeapObjsMem, H, sep_emp]
        have hEdMem : ed.mem (H, ext) witEnvRaw =
            lkEnvFullMem witEnvRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 := by
          funext mx; apply propext; unfold LkDecodeEnvData.mem ed LkDecodeEnvData.empty; simp
        rw [hObjs, hEdMem]; simp only [lkHeapObjsMem, sep_emp]
        dsimp only [F_call, F, td]; rw [ite_eq_right hOut0]; fperm hm6
      refine sep_mono (fun mx hmx => ?_) hmSplit
      refine ⟨regs, live, rm, [pMut], dsRest, 128, by simp, by simp, fun _ => Or.inr rfl,
        fun p => by simp [H], fun _ => by simp [LkHeapMap.empty],
        by simp [rm], by simp [rm], by simp [rm], by simp [rm],
        fun h => by simp [rm] at h,
        fun _ => ⟨hDs0, by
          rw [hLiveEq]; simp [rm, hDsSl, hDsAd, hDsAv, hDsCv, hDsSort, hDsMut],
          by simp [rm], by decide, by simp [hdsLen, rm]⟩,
        hExtSub,
        (fun p o hpo => by
          rcases hpo with hp | hp
          · dsimp only [H] at hp; split at hp
            · subst_vars; cases hp
              exact ⟨hMut0, hMutNs, hMutAl, by decide,
                by rw [hLiveEq]; simp [witObsMutObj, hMutSl, hMutAd, hMutAv, hMutCv, hMutSort],
                ⟨by decide, by decide, by decide, by decide⟩,
                fun _ _ h => by simp [witObsMutObj, LkObjPayload.mpzBuf?] at h⟩
            · cases hp
          · cases hp),
        hLiveIff, hmx⟩
    have hPers : LkTwoZoneExtInv witRt H LkPersistMap.empty ext =
        LkZoneCoreInv witRt H [] LkHeapMap.empty 0 ext 0 := by
      funext mx; apply propext; unfold LkTwoZoneExtInv
      have hP0 : LkPersistMem LkPersistMap.empty = emp := by
        funext my; apply propext; constructor
        · rintro ⟨pAddrs, _, hdom, _, hmem⟩
          cases pAddrs with
          | nil => exact hmem
          | cons x _ => obtain ⟨_, ho⟩ := (hdom x).mpr List.mem_cons_self; cases ho
        · intro hmy
          exact ⟨[], List.nodup_nil, (fun _ => by simp [LkPersistMap.empty]),
            (fun _ _ h => by cases h), hmy⟩
      rw [hP0, sep_emp]; exact ⟨fun h => h.2, fun h => ⟨fun _ => Or.inr rfl, h⟩⟩
    rw [hPers]; fperm hCore
  have hMpzB : LkHeapMpzBoundWf H := fun _ _ _ _ _ _ _ hp hpay => by
    dsimp only [H] at hp; split at hp
    · cases hp; cases hpay
    · cases hp
  have hTdBag : td.bag = bagSingle 1#64 := LkDecodeTcStateData.init_bag _ _
  have hEdBag : ed.bag = bagEmpty := rfl
  have hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagSingle pMut))) := by
    have h1ne : pMut ≠ 1#64 := fun he => by subst he; exact absurd hMutNs (by decide)
    have hNoExpr : ∀ p e, ¬ LiveExprIn H p e := by
      intro p e he
      have hBad : ∀ tg objs sc, LkTwoZoneCtor H LkPersistMap.empty p tg objs sc →
          tg = 5 ∧ objs.length = 1 := by
        intro tg objs sc hc
        rcases hc.2.2 with ⟨o, ho, htg, _, hpay⟩ | ⟨_, hp, _⟩
        · dsimp only [H] at ho; split at ho
          · cases ho; cases hpay; simp [witObsMutObj] at htg ⊢; omega
          · cases ho
        · cases hp
      cases e with
      | bvar _ => rcases he with ⟨_, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | fvar _ => rcases he with ⟨_, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | mvar _ => rcases he with ⟨_, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | sort _ => rcases he with ⟨_, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | app _ _ => rcases he with ⟨_, _, hc, _⟩; have h2 := (hBad _ _ _ hc).2; simp at h2
      | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | forallE _ _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | lit _ => rcases he with ⟨_, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
      | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact absurd (hBad _ _ _ hc).1 (by decide)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p o hp; dsimp only [H] at hp; split at hp
      · subst_vars; cases hp; exact ⟨hMut0, hMutNs⟩
      · cases hp
    · intro p o hp c hc; dsimp only [H] at hp; split at hp
      · cases hp; simp [witObsMutObj, LkObjPayload.children] at hc
        subst hc; exact Or.inr (Or.inl (by decide))
      · cases hp
    · intro p e he; exact False.elim (hNoExpr p e he)
    · intro p o _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay; cases hp
    · intro p o _ _ _ _ _ hp hpay; dsimp only [H] at hp; split at hp; cases hp; cases hpay; cases hp
    · intro p o hp objs sc hpay; dsimp only [H] at hp; split at hp
      · cases hp; injection hpay with h1 h2; subst h1; subst h2
        exact ⟨by decide, by decide⟩
      · cases hp
    · refine ⟨[pMut], by simp, fun p => by simp [H], fun p o hp => ?_⟩
      dsimp only [H] at hp; split at hp
      · rename_i hpeq; subst hpeq; cases hp; right
        have hInDeg : lkInDeg H [p] p = 0 := by
          simp [lkInDeg, H, witObsMutObj, LkObjPayload.children, Ne.symm h1ne]
        have hBag : bagAdd td.bag (bagAdd ed.bag (bagSingle p)) p = 1 := by
          rw [hTdBag, hEdBag]; simp [bagAdd, bagSingle, bagEmpty, h1ne]
        rw [hInDeg, hBag]; simp [witObsMutObj]
      · cases hp
    · intro q hq
      rw [hTdBag, hEdBag] at hq
      simp only [rcSupp, bagAdd, bagSingle, bagEmpty] at hq
      by_cases h1 : q = 1#64
      · subst h1; exact Or.inr (Or.inl (by decide))
      · by_cases hqm : q = pMut
        · subst hqm; exact Or.inr (Or.inr ⟨witObsMutObj, by simp [H]⟩)
        · simp [h1, hqm] at hq
    · exact fun p o a s d ls c hp hpay => Nat.le_of_lt (hMpzB p o a s d ls c hp hpay)
    · intro p o a s d ls c _ hp hpay; exact hMpzB p o a s d ls c hp hpay
  have hEnv : sfSafeEnvInv (H, ext) witEnvRaw ed :=
    sfSafeEnvInv_empty (H, ext) witEnvRaw (by decide)
  have hTc : sfSafeTcInv (H, ext) witStRaw witEnvRaw td :=
    ⟨by decide, by decide, ⟨.anonymous, by decide, rfl⟩,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprMapInv_empty _, sfSafeExprMapInv_empty _,
     sfSafeExprPsetInv_empty _, sfSafeExprPsetInv_empty _⟩
  have hAr : v2EnvRecArityOk (H, ext) ed := fun _ _ hm => nomatch hm
  have hDecl : LiveDeclIn H pMut (.mutualDefnDecl []) :=
    ⟨1#64, ⟨hMut0, hMutNs, Or.inl ⟨witObsMutObj, by simp [H], rfl, rfl, rfl⟩⟩, rfl⟩
  have hDeclR : HeapReach H (rcSupp (bagSingle pMut)) pMut :=
    TwoZoneReach.root (by simp [rcSupp, bagSingle])
  have hLh : LkLiveHeapInv witRt H m5 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hmZone) hInv.1.2.2.2.2.2.1
  have hPair : LkNatPairCompat (LiveNatIn H) m5 :=
    lkNatPairCompat_of_liveHeapInv_sub hLh (fun _ _ h => h) hMpzB
  have hSplit : v2ExtFramedSplit ext 0#64 witStRaw witEnvRaw ed td (F_call 0#32) := by
    intro q c hq
    right; right; right; right; right; intro mF hmF
    simp only [ext, AllocMap.insert, AllocMap.empty] at hq
    dsimp only [F_call, F] at hmF; rw [ite_eq_right hOut0] at hmF
    split at hq
    · subst_vars
      obtain ⟨m1, m2, hu, _, hm1, _⟩ := sep_iff.mp (by
        unfold sfCtxMem at hmF; fperm hmF : (cell64 q witStRaw ⋆ _) mF)
      rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
      change (scalarToBytes i64 witStRaw).At q = m1 at hm1; subst hm1
      rw [mem_At_iff, scalarToBytes_length]; exact ⟨0, by decide, by simp⟩
    · split at hq
      · subst_vars
        exact sep_mem_of_left (by fperm hmF : (region q 16 ⋆ _) mF)
          (fun _ => mem_dom_of_region_pos (by decide))
      · split at hq
        · subst_vars
          exact sep_mem_of_left (by fperm hmF : (region q 32 ⋆ _) mF)
            (fun _ => mem_dom_of_region_pos (by decide))
        · split at hq
          · subst_vars
            exact sep_mem_of_left (by fperm hmF : (region q 32 ⋆ _) mF)
              (fun _ => mem_dom_of_region_pos (by decide))
          · split at hq
            · subst_vars
              exact sep_mem_of_left (by fperm hmF : (region q 32 ⋆ _) mF)
                (fun _ => mem_dom_of_region_pos (by decide))
            · cases hq
  have hFr : LkExtFramed ext
      (td.mem (H, ext) witStRaw witRt 0#64 witEnvRaw ⋆ ed.mem (H, ext) witEnvRaw ⋆ F_call 0#32) :=
    fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H) (rt := witRt) (pool := 0#64) hSplit q c hq mx hmx
  have hAl : V2IndObsEnvTableAligned m5 ed ({} : LkEnv) := by
    unfold V2IndObsEnvTableAligned
    have hnot : ¬ (ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64) := fun ⟨_, h⟩ => h rfl
    rw [ite_eq_right hnot]; intro _; rfl
  have hCellOut : ∃ R, (cell (t := i32) outErr 0#32 ⋆ R) m5 := by
    dsimp only [F_call] at hmZone; rw [ite_eq_right hOut0] at hmZone
    exact ⟨_, by fperm hmZone⟩
  exact ⟨pSlots, pMut, outErr, m5, hOut0, hCellOut,
    witStRaw, 0#64, 64#64, 128#64, 0#32, 0#32, 0#32, H, ext, ed, td, bagSingle pMut, F,
    by decide, hSl0, by decide, by decide, hMut0, hEnv, hTc, hAr, by decide,
    hLh, hPair, hDecl, hDeclR, hInv, hSplit, hFr, hmZone, hAl, fun _ _ _ h => nomatch h⟩

/-! ## 3. Zero-Hypothesis (`isForall = false`) Master Witness for `UnivV2IndObs*` -/

private theorem witObs_vName1_ne_1 {a b : String} (hne : a ≠ b) :
    VName.mkStr1 a ≠ VName.mkStr1 b := by
  intro h; unfold VName.mkStr1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem witObs_vName1_ne_2 (a b c : String) : VName.mkStr1 a ≠ VName.mkStr2 b c := by
  intro h; unfold VName.mkStr1 VName.mkStr2 at h; injection h with h1 _; cases h1

private theorem witObs_part1 :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    v2ObsEnvPostMono Γpre ∧ v2ObsEnvAll Γpre ∧ v2ObsEnvConj Γpre ∧
    Env.le (sfV2IndPreEnv witV2Ro sfBotCodeSpec (sfV2IndL1L2Base witV2Ro)) Γpre := by
  have h1bX : EnvXMono (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) :=
    witObs_1bPlain_xMono lkSfRtLiveMod witV2Ro
  have hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvPostMono (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hM => witObsSemAt_postMono _ hM _
  have hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvAll (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hA => witObsSemAt_all _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro) h1bX hA
      (sfTcSoundBudgetC 0 * (128 + 1))
  have hMonoPre : v2ObsEnvPostMono
      (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro) :=
    sfV2IndCanonPreEnv_postMono lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro hSemM
  have hAllPre : v2ObsEnvAll
      (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro) :=
    sfV2IndCanonPreEnv_all lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
      lkSfRtLive_fns_wf hSemM hSemA
  have hConjPre : v2ObsEnvConj
      (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro) :=
    sfV2IndCanonPreEnv_conj lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
      lkSfRtLive_fns_wf hSemM hSemA
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by
    rw [Nat.zero_add, Nat.mul_one]; exact Nat.le_refl _
  have hEmb := sfV2IndPreEnv_l1l2_le_canon witObsDeps witObsApi witObs_l2Sub witV2Ro hL1Le hB128
  exact ⟨hMonoPre, hAllPre, hConjPre, hEmb⟩

private theorem witObs_part2 :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let Γcan := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    ∃ (ctxRaw decl outErr : BitVec 64) (m0 : Mem 64),
      V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64 witEnvRaw decl outErr
        (.mutualDefnDecl []) m0 ∧
      Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, witRt, 0#64, witEnvRaw, decl, outErr, ()) m0
        (fun r m' => r.1 = 13#32 ∧ ∃ F', (cell (t := i32) outErr 13#32 ⋆ F') m')
        (fun _ _ _ _ => False) ∧
      Γpre "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ()) m0
        (fun r m' => (r.1 = 0#32 ∧ m' = m0) ∧ m' = m0 ∧ (r.1 = 0#32 → ([] : List LkName).Nodup))
        (fun _ _ _ _ => False) := by
  obtain ⟨hMonoPre, _, hConjPre, hEmb⟩ := witObs_part1
  obtain ⟨ctxRaw, decl, outErr, m0, hOut0, ⟨Rcell, hmCell⟩, hEntry⟩ := witObs_entryInv_builder
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hScalPre : (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro).Has
      "lk_is_scalar" lkIsScalarSpec := fun xs m Q X hs =>
    hEmb _ _ _ _ _ _ _ (sfV2IndL1L2Base_le_preEnv witV2Ro sfBotCodeSpec _ _ _ _ _ _ _
      (witObs_l1_le_l1l2 witV2Ro _ _ _ _ _ _ _
        ((UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_getters witV2Ro hndRt).1 xs m Q X hs)))
  have hDeclKindPre : (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro).Has
      "lk_decl_kind" lkObjTagSpec := fun xs m Q X hs =>
    hEmb _ _ _ _ _ _ _ (sfV2IndL1L2Base_le_preEnv witV2Ro sfBotCodeSpec _ _ _ _ _ _ _
      (witObs_l1_le_l1l2 witV2Ro _ _ _ _ _ _ _
        (FullWpL1Env.sfCanonΓL1_has_decl_kind witV2Ro hndRt xs m Q X hs)))
  have hEntry' := hEntry
  obtain ⟨_, _, _, _, _, _, _, H0, _, _, _, _, _,
    hrtNe, htcNe, henvNe, _, hdeclNe, _, _, _, _,
    hLh0, hPair0, hDecl0, _, _, _, _, _, _, _⟩ := hEntry'
  have hPreErr : v2AdAddInductiveSpec
      (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro)
      (ctxRaw, witRt, 0#64, witEnvRaw, decl, outErr, ()) m0
      (fun r m' => r.1 = 13#32 ∧ ∃ F', (cell (t := i32) outErr 13#32 ⋆ F') m')
      (fun _ _ _ _ => False) := by
    dsimp only [v2AdAddInductiveSpec]
    have hNonNull : ¬ (ctxRaw = 0#64 ∨ witRt = 0#64 ∨ witEnvRaw = 0#64 ∨ decl = 0#64) := by
      intro h; rcases h with h | h | h | h
      · exact htcNe h
      · exact hrtNe h
      · exact henvNe h
      · exact hdeclNe h
    rw [ite_eq_right hNonNull]
    rcases hDecl0 with ⟨_, hcDecl, _⟩
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun scD m1 => scD = 0#32 ∧ m1 = m0) hScalPre (by
      dsimp only [lkIsScalarSpec]; rw [hcDecl.2.1]; exact ⟨rfl, rfl⟩)) fun scD m1 ⟨hSc, hM1⟩ => ?_
    cases hSc; cases hM1
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    rcases hcDecl with ⟨_, hNs, ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Fo, hmo⟩ := lkLiveHeapInv_obj_sep hLh0 ho
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun dk m2 => dk = 5#32 ∧ m2 = m0) hDeclKindPre
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hNs]; decide)]
            refine ⟨o.hdr, _, by dsimp only [LkHeapObj.atPtr] at hmo; fperm hmo, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]))
        fun dk m2 ⟨hDk, hM2⟩ => ?_
      cases hDk; cases hM2
      rw [ite_eq_left (by decide : (5#32 : BitVec 32) ≠ 6#32)]
      dsimp only [v2AdRetErr]
      rw [ite_eq_left hOut0]
      exact ⟨0#32, Rcell, hmCell, fun m' hm' => ⟨rfl, Rcell, hm'⟩⟩
    · cases hp
  have hLive := sfV2IndCanonΓ_has_ad_add_inductive_canon lkSfRtLiveMod witV2L2Mod witObsSemL2
    witV2Ro (ctxRaw, witRt, 0#64, witEnvRaw, decl, outErr, ()) m0 _ (fun _ _ _ _ => False) hPreErr
  have hDupSpecPre : (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro).Has
      "lk_v2_ind_check_dup_lparams" lkV2IndCheckDupLparamsSpec := fun xs m Q X hs =>
    hEmb _ _ _ _ _ _ _
      (sfV2IndPreEnv_has_check_dup_lparams witV2Ro
        (sfV2IndL1L2Base_xFree witV2Ro)
        (fun a m' q x h => witObs_l1_le_l1l2 witV2Ro _ _ _ _ _ _ _
          ((UnivV2SimpleIndSafeL1.sfCanonΓL1_has_v2_getters witV2Ro hndRt).1 a m' q x h))
        (fun a m' q x h => witObs_l1_le_l1l2 witV2Ro _ _ _ _ _ _ _
          (FullWpL1Env.sfCanonΓL1_has_ctor_get witV2Ro hndRt a m' q x h))
        (fun a m' q x h => witObs_l1_le_l1l2 witV2Ro _ _ _ _ _ _ _
          (UnivLeafQuotSafeBase.sfCanonΓL1_has_name_eq_alg witV2Ro hndRt a m' q x h))
        xs m Q X hs)
  have hDupQ0 : (sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro)
      "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ()) m0
      (fun r m' => r.1 = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) :=
    hDupSpecPre (0#64, 1#64, ()) m0 _ _ ⟨H0, witRt, [], hLh0, hPair0, rfl, by simp⟩
  have hDupRef := v2Obs_check_dup_lparams_refine hConjPre hMonoPre hDupSpecPre
    hLh0 hPair0 (lps := []) rfl hDupQ0
  exact ⟨ctxRaw, decl, outErr, m0, hEntry, hLive, hDupRef⟩

private theorem witObs_part3 :
    VLevel.IsNotZero (.succ .zero) ∧ VLevel.IsZero .zero ∧
    LkName.str witFalseLkIt.name "rec".toUTF8.toList =
      vNameToLkName (lkNameToVName witFalseLkIt.name).mkRec ∧
    V2IndObsHookGuard Spec.VEnv.empty ({} : LkEnv) [lkStrName1 "u"] 1 witBoxLkIt ∧
    v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] witFalseLkIt [] [] .zero (fun _ => True) ∧
    V2IndObsTeleWFCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] ([] ++ [.sort .zero]) ∧
    v2Rd32 0x50000#64 (fun v _ => v = 7#32) ((scalarToBytes i32 7#32).At 0x50000#64) := by
  have hNz : VLevel.IsNotZero (.succ .zero) :=
    lkLevel_isNeverZero_to_vLevel (lps := []) (u := .succ .zero) rfl rfl
  have hZ : VLevel.IsZero .zero :=
    lkLevel_isAlwaysZero_to_vLevel (lps := []) (u := .zero) rfl rfl
  have hRecNm := lkMkRecName_eq_vNameMkRec witFalseLkIt.name
  have hHookB : V2IndObsHookGuard Spec.VEnv.empty ({} : LkEnv) [lkStrName1 "u"] 1 witBoxLkIt := by
    refine ⟨witObs_vName1_ne_1 (by decide), witObs_vName1_ne_2 _ _ _, ?_, ?_, fun _ => rfl⟩
    · intro c hc
      simp only [witBoxLkIt, List.mem_singleton] at hc; subst hc
      exact ⟨(witObs_vName1_ne_2 _ _ _).symm, fun h => by
        unfold lkNameToVName lkStrName2 vNameQuotMk VName.mkStr2 VName.mkStr1 at h
        injection h with hp _; injection hp with _ hs
        exact absurd (String.toUTF8_toList_inj hs) (by decide)⟩
    · left
      intro nm hmem hdecl
      simp only [lkStdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [lkInductDeclaredNames, witBoxLkIt, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hdecl
      have hB2Ne : ∀ (a b c : String), lkNameToVName (lkStrName2 a b) ≠ VName.mkStr1 c :=
        fun a b c h => witObs_vName1_ne_2 c a b h.symm
      have hBRNe : ∀ (a c : String), (lkNameToVName (lkStrName1 a)).mkRec ≠ VName.mkStr1 c :=
        fun a c h => witObs_vName1_ne_2 c a "rec" h.symm
      have h2Eq : ∀ (a b c d : String), a ≠ c ∨ b ≠ d →
          VName.mkStr2 a b ≠ VName.mkStr2 c d := fun a b c d hne h => by
        unfold VName.mkStr2 at h; injection h with hp hs
        rcases hne with h1 | h2
        · exact witObs_vName1_ne_1 h1 hp
        · exact h2 (String.toUTF8_toList_inj hs)
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hdecl with hd | hd | hd
      · exact witObs_vName1_ne_1 (by decide) hd
      · exact hB2Ne _ _ _ hd.symm
      · exact hBRNe _ _ hd.symm
      · exact witObs_vName1_ne_1 (by decide) hd
      · exact hB2Ne _ _ _ hd.symm
      · exact hBRNe _ _ hd.symm
      · exact witObs_vName1_ne_1 (by decide) hd
      · exact hB2Ne _ _ _ hd.symm
      · exact hBRNe _ _ hd.symm
      · exact witObs_vName1_ne_1 (by decide) hd
      · exact hB2Ne _ _ _ hd.symm
      · exact hBRNe _ _ hd.symm
      · exact witObs_vName1_ne_2 _ _ _ hd.symm
      · exact h2Eq _ _ _ _ (Or.inl (by decide)) hd
      · exact h2Eq _ _ _ _ (Or.inl (by decide)) hd
      · exact witObs_vName1_ne_1 (by decide) hd
      · exact hB2Ne _ _ _ hd.symm
      · exact hBRNe _ _ hd.symm
  have hCastB : v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] witFalseLkIt [] [] .zero (fun _ => True) :=
    ⟨⟨[], rfl, trivial⟩, trivial, rfl, rfl,
      ⟨witObs_vName1_ne_1 (by decide), witObs_vName1_ne_2 _ _ _⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], trivial, trivial⟩⟩
  have hTeleOne : V2IndObsTeleWFCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] ([] ++ [.sort .zero]) :=
    v2Obs_teleWFCastB_append (Γ := []) (tele := []) (A := .sort .zero) (u := .succ .zero)
      trivial (by simp [VLevel.eval])
      (IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
  have hRd7 : v2Rd32 0x50000#64 (fun v _ => v = 7#32) ((scalarToBytes i32 7#32).At 0x50000#64) :=
    v2Obs_rd32_step (a := 0x50000#64) (v0 := 7#32) (F0 := emp) (k1 := fun _ _ => True)
      (by rw [sep_emp]; rfl) ⟨7#32, emp, by rw [sep_emp]; rfl, trivial⟩ (fun _ => rfl)
  exact ⟨hNz, hZ, hRecNm, hHookB, hCastB, hTeleOne, hRd7⟩

public section

/-- **Master `0`-Hypothesis Witness (`nv_univV2IndObsStage12_zero_hyp`, `isForall = false` raw &
`Meta.whnf`, `<= std3`)**:
non-vacuously exercises ALL three modules of `P4-IndObs-1` with ZERO open hypotheses:
1. Real 778-fn compiled `sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro`
   satisfies `v2ObsEnvPostMono`, `v2ObsEnvAll`, `v2ObsEnvConj`, AND `sfV2IndPreEnv_l1l2_le_canon`
   at `M = 0, fl = 128` (`maxB = 3354`).
2. Concrete finite `Mem 64` (inside genuine `MultiHeapInv`) inhabits EVERY conjunct of
   `V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64 witEnvRaw decl outErr
   (.mutualDefnDecl []) m0`, and real compiled `lk_sf_v2_ad_add_inductive` in `sfV2IndCanonΓ`
   runs on **non-null `ctxRaw`** via `sfV2IndCanonΓ_has_ad_add_inductive_canon`, stepping past
   the null guard through real compiled `lk_is_scalar(decl) → 0#32` and
   `lk_decl_kind(decl) → 5#32 ≠ 6#32`, returning `rc = 13#32` and writing `13#32` to `outErr`.
3. Semantic Layer-1 & Stage-1 bridges fire on concrete `False : Prop` / `Box.{u}`:
   `lkLevel_isNeverZero_to_vLevel`, `lkLevel_isAlwaysZero_to_vLevel`,
   `lkMkRecName_eq_vNameMkRec`, `V2IndObsHookGuard`, `v2Stage1CheckOkCastB`,
   `v2Obs_teleWFCastB_append`, and `v2Obs_rd32_step`.
4. Real compiled `lk_v2_ind_check_dup_lparams` (`sfV2IndPreEnv_has_check_dup_lparams`) +
   `v2Obs_check_dup_lparams_refine` runs on `[]` (`1#64`) in concrete `m0`, and
   `v2IndHeaderObs_nil_forces_lpsOk` fires on `∅`. -/
theorem nv_univV2IndObsStage12_zero_hyp :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let Γcan := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    -- 1. Real 778-fn compiled `sfV2IndCanonPreEnv` conjunction & M=0 fl=128 embedding:
    v2ObsEnvPostMono Γpre ∧ v2ObsEnvAll Γpre ∧ v2ObsEnvConj Γpre ∧
    Env.le (sfV2IndPreEnv witV2Ro sfBotCodeSpec (sfV2IndL1L2Base witV2Ro)) Γpre ∧
    -- 2. Concrete finite `Mem 64` `V2IndObsEntryInv` + live compiled `lk_sf_v2_ad_add_inductive`
    --    + compiled `lk_v2_ind_check_dup_lparams` refinement on `[]` (`1#64`):
    (∃ (ctxRaw decl outErr : BitVec 64) (m0 : Mem 64),
      V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64 witEnvRaw decl outErr
        (.mutualDefnDecl []) m0 ∧
      Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, witRt, 0#64, witEnvRaw, decl, outErr, ()) m0
        (fun r m' => r.1 = 13#32 ∧ ∃ F', (cell (t := i32) outErr 13#32 ⋆ F') m')
        (fun _ _ _ _ => False) ∧
      Γpre "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ()) m0
        (fun r m' => (r.1 = 0#32 ∧ m' = m0) ∧ m' = m0 ∧ (r.1 = 0#32 → ([] : List LkName).Nodup))
        (fun _ _ _ _ => False)) ∧
    -- 3. Semantic Layer-1, HookGuard, & Stage-1 CastB bridges on `False : Prop` / `Box.{u}`:
    (VLevel.IsNotZero (.succ .zero) ∧ VLevel.IsZero .zero ∧
     LkName.str witFalseLkIt.name "rec".toUTF8.toList =
       vNameToLkName (lkNameToVName witFalseLkIt.name).mkRec ∧
     V2IndObsHookGuard Spec.VEnv.empty ({} : LkEnv) [lkStrName1 "u"] 1 witBoxLkIt ∧
     v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] witFalseLkIt [] [] .zero (fun _ => True) ∧
     V2IndObsTeleWFCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
       (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] ([] ++ [.sort .zero]) ∧
     v2Rd32 0x50000#64 (fun v _ => v = 7#32) ((scalarToBytes i32 7#32).At 0x50000#64)) ∧
    -- 4. Unguarded `v2IndHeaderObs` obstruction lemma on `∅`:
    (let Γnil : Env := fun f as bs xs m Q _ =>
       f = "lk_v2_ind_check_dup_lparams" ∧ as = [i64, i64] ∧ bs = [i32] ∧
       ∃ (ha : [i64, i64] = as) (hb : [i32] = bs),
         (ha ▸ xs).2.1 = 1#64 ∧ Q (hb ▸ (0#32, ())) m
     ∀ (LpsOk : BitVec 64 → List LkName → Prop)
       (St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop),
      v2IndHeaderObs Γnil 1#64 2#64 0#64 3#64 4#64 LpsOk St0 →
      Γnil "lk_v2_ind_check_dup_lparams" [i64, i64] [i32] (0#64, 1#64, ()) ∅
        (fun r m' => (r.1 = 0#32 ∧ m' = ∅) ∧
          (r.1 = 0#32 → ∃ lps : List LkName, lps.Nodup ∧ LpsOk 1#64 lps))
        (fun _ _ _ _ => False)) :=
  ⟨witObs_part1.1, witObs_part1.2.1, witObs_part1.2.2.1, witObs_part1.2.2.2,
    witObs_part2, witObs_part3,
    fun LpsOk St0 hObs =>
      v2IndHeaderObs_nil_forces_lpsOk (by decide) (by decide) (by decide) (by decide)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩ hObs⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2IndObsStage12_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witObsSemAt
#assert_std3 witObsSemL2
#assert_std3 nv_univV2IndObsStage12_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
