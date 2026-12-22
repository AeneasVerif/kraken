/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Zero-Hypothesis (`isForall = false`) Extraction Witness
(`SingleFile/UnivV2SimpleIndExtractWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
compile-time `#eval`-verified **`isForall = false`** witness exercising `UnivV2SimpleIndExtractTop`
over real `592`-fn `lkSfRtLiveMod` + Tarjan-SCC `136`-fn `witV2L2Mod` + `0`-axiom `SfL2BudgetApi`
at **`M = 0, fl = 128`** (`maxB = sfTcSoundBudgetC 0 * (128 + 1) = 3354`) + all `32/32` compiled
functions of `lkSfV2SimpleIndMod`:

1. **Live Compiled `lk_sf_v2_ad_add_inductive` (`32/32`) True `0`-`hwfb`, `0`-`hExec`-Cheat
   Extraction in `sfV2IndCanonΓ` (`M = 0, fl = 128`)**:
   - Invokes `lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128` over `envF`
     (`False : Prop`) and `witFalseEnvA` with an honest `hPre` mentioning ONLY `Q` (ZERO `hwfb`,
     ZERO `hExec` cheat!), exercising live `Mem 64` execution (`rc = 13#32`, writing `13#32` to
     `0x50000#64`) AND exporting the universal `r.1 = 0#32 → ∃ vd okInd lkenv', ...` postcondition!
2. **True `0`-`hwfb` Extraction — Regime D (`v2PolyEtaBoxDecl` = `Box.{u} (A : Sort u) : Sort u`)**:
   - Invokes `v2Ind_extract_sound_all_regimes` + `v2IndExtractOutcome_consistent_sort8` on concrete
     `witBoxLkIt` / `witBoxEnvD` over `witFalseEnvA` with ZERO `hwfb` input hyp, extracting
     `v2CanLargeElimSem v2PolyEtaBoxDecl`, `¬ v2PolyEtaBoxDecl.CanLargeElim`, `v2InductWFBSem`,
     `v2NonRecEnvTyped`, `RespectsStdHooks`, `EnvFreshAligned`, `v2TrEnvFields`, full
     `boundedHierarchy8` `Model` (including `OneCtorProjSem` on `Box.mk`!), AND `Sort 0..8`
     consistency!
3. **True `0`-`hwfb` Extraction — Regime A (`False : Prop` & `PBool : Prop`)**:
   - Invokes `v2Ind_extract_sound_all_regimes` + `v2IndExtractOutcome_consistent_sort8` with ZERO
     `hwfb` input hyp on BOTH large-elim `False` (`witFalseEnvA`) and `¬ CanLargeElim` small-elim
     `PBool` (`witPBoolEnvB`), extracting `InductWFB`, `AddDeclCastB`, `WFStd3CastB`, `TrEnvCastB`,
     `EnvFreshAligned`, and `Sort 0..8` consistency!
4. **True `0`-`hwfb` Extraction — Regime C (`Prop`-Impredicative `has_large_elim = 0` Empty-Rules
   `False : Prop`)**:
   - Invokes `v2Ind_extract_sound_all_regimes` + `v2IndExtractOutcome_consistent_sort8` with ZERO
     `hwfb` input hyp on `witFalseEnvC`, extracting canonicalized `canonFalseDecl`, `InductWFB`,
     `WFStd3CastB`, `boundedHierarchy8` `Model`, `rv.rules = [] ∧ rv.k = false`, `HasTypeCastB` at
     `u = 0`, `EnvFreshAligned`, and `Sort 0..8` consistency!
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
    throwError "architecture-specific import leaked into UnivV2SimpleIndExtractWitness: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractWitness

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain SingleFile.UnivAddIndSnapWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundSem
open SingleFile.UnivV2SimpleIndSoundTop SingleFile.UnivV2SimpleIndSoundWitness
open SingleFile.UnivV2SimpleIndExtractBase SingleFile.UnivV2SimpleIndExtractSemBase
open SingleFile.UnivV2SimpleIndExtractSem SingleFile.UnivV2SimpleIndExtractChecks
open SingleFile.UnivV2SimpleIndExtractTop
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ2

public section

/-- Concrete `LkInductiveType` for `Box.{u} (A : Sort u) : Sort u` (1 ctor `Box.mk`). -/
@[expose] def witBoxLkIt : LkInductiveType :=
  let nmU := lkStrName1 "u"
  let nmB := lkStrName1 "Box"
  { name := nmB
  , type := .forallE (lkStrName1 "A") (.sort (.param nmU)) (.sort (.param nmU)) .default
  , ctors :=
      [{ name := lkStrName2 "Box" "mk"
       , type := .forallE (lkStrName1 "A") (.sort (.param nmU))
           (.forallE (lkStrName1 "a") (.bvar 0)
             (.app (.const nmB [.param nmU]) (.bvar 1)) .default) .default }] }

/-- Concrete Regime-D (`v2CanLargeElimSem`, `largeElim = true`, `recUvars = 2`) `LkEnv` extending
`witFalseEnvA` with `Box.{u}`, `Box.mk`, and `Box.rec`. -/
@[expose] def witBoxEnvD : LkEnv :=
  let nmU := lkStrName1 "u"
  let nmUe := lkStrName1 "u_elim"
  let nmB := lkStrName1 "Box"
  let nmM := lkStrName2 "Box" "mk"
  let nmR := lkStrName2 "Box" "rec"
  let iv : LkInductiveVal :=
    { toConstantVal :=
        { name := nmB, levelParams := [nmU]
        , type := .forallE (lkStrName1 "A") (.sort (.param nmU)) (.sort (.param nmU)) .default }
    , numParams := 1, numIndices := 0, all := [nmB], ctors := [nmM], numNested := 0
    , isRec := false, isUnsafe := false, isImpredicative := false, hasLargeElim := true }
  let cv : LkConstructorVal :=
    { toConstantVal :=
        { name := nmM, levelParams := [nmU]
        , type := .forallE (lkStrName1 "A") (.sort (.param nmU))
            (.forallE (lkStrName1 "a") (.bvar 0)
              (.app (.const nmB [.param nmU]) (.bvar 1)) .default) .default }
    , induct := nmB, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false }
  let recTy : LkExpr :=
    .forallE (lkStrName1 "A") (.sort (.param nmU))
      (.forallE (lkStrName1 "motive")
        (.forallE (lkStrName1 "t") (.app (.const nmB [.param nmU]) (.bvar 0))
          (.sort (.param nmUe)) .default)
        (.forallE (lkStrName1 "h")
          (.forallE (lkStrName1 "a") (.bvar 1)
            (.app (.bvar 1) (.app (.app (.const nmM [.param nmU]) (.bvar 2)) (.bvar 0))) .default)
          (.forallE (lkStrName1 "x") (.app (.const nmB [.param nmU]) (.bvar 2))
            (.app (.bvar 2) (.bvar 0)) .default) .default) .default) .default
  let rv : LkRecursorVal :=
    { toConstantVal := { name := nmR, levelParams := [nmUe, nmU], type := recTy }
    , all := [nmB], numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1
    , rules := [], k := false, isUnsafe := false }
  { constants := (nmB, .inductInfo iv) :: (nmM, .ctorInfo cv) :: (nmR, .recInfo rv) ::
      witFalseEnvA.constants
  , quotInit := false }

end

/-! ## 1. `SfL2BudgetApi` & `Sf5StageCanonDeps` (`M = 0, fl = 128`, `maxB = 3354`) -/

private theorem witExtSemAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witV2SemAt Γ₁ k) (witV2SemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩

private theorem witExtSemAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witV2SemAt Γ₀ k₁) (witV2SemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witExtSemAt_xMono (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witV2SemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witExtSemAt_xMono Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩

private theorem witExtApi :
    SfL2BudgetApi witV2SemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witV2SemAt where
  hmono := witExtSemAt_mono; hbmono := witExtSemAt_bmono; hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with | zero => exact ⟨hsig, hnin, h⟩ | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ hsc _ _ _ _ _ hwp := by
    cases k with | zero => omega | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

private theorem witExt_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witExtL2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem witExt_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [witExtL2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf; obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with | nil => exact fun ha => nomatch ha | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem witExtDeps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witV2SemL2 witV2SemL2 where
  hL1Wf := lkSfRtLive_fns_wf; hL2PlainNames := congrArg (List.map Fn.name) witExtL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witExtL2Mod_fns_eq
  hAllNodup := by
    rw [witExtL2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witExt_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witExt_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witExt_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String} (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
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
  hSemPlainMono _ _ h := witExtSemAt_mono _ _ _ h
  hSemPlainXMono _ h := witExtSemAt_xMono _ h _
  hSemMono _ _ h := witExtSemAt_mono _ _ _ h
  hSemXMono _ h := witExtSemAt_xMono _ h _

/-! ## 2. True `0`-`hwfb` Extraction Witnesses (Regimes A, C, and D `Box.{u}`) -/

private theorem lkStr1_ne_2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro h; unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem lkStr1_ne_1 {a b : String} (hne : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro h; unfold lkStrName1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem lkStr2_ne_2 {a b c d : String} (hne : a ≠ c ∨ b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro h; unfold lkStrName2 at h; injection h with hp hs
  rcases hne with h1 | h2
  · injection hp with _ hs1; exact h1 (String.toUTF8_toList_inj hs1)
  · exact h2 (String.toUTF8_toList_inj hs)

private theorem vName1_ne_1 {a b : String} (hne : a ≠ b) : VName.mkStr1 a ≠ VName.mkStr1 b := by
  intro h; unfold VName.mkStr1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem vName2_ne_2 {a b c d : String} (hne : a ≠ c ∨ b ≠ d) :
    VName.mkStr2 a b ≠ VName.mkStr2 c d := by
  intro h; unfold VName.mkStr2 at h; injection h with hp hs
  rcases hne with h1 | h2
  · exact vName1_ne_1 h1 hp
  · exact h2 (String.toUTF8_toList_inj hs)

private theorem vName1_ne_2 (a b c : String) : VName.mkStr1 a ≠ VName.mkStr2 b c := by
  intro h; unfold VName.mkStr1 VName.mkStr2 at h; injection h with h1 _; cases h1

private theorem witExt_false_regimeA_extract :
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let ocF := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) canonFalseDecl (fun _ => True) witFalseEnvA ∧
    TrEnvCastB (fun k => k ≤ 8) budF budF envF ocF witFalseEnvA ∧
    EnvFreshAligned witFalseEnvA envF ∧
    envF.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budF envF ocF 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witFalseLkIt
      [] [] .zero (fun _ => True) :=
    ⟨⟨[], rfl, trivial⟩, trivial, rfl, rfl, ⟨vName1_ne_1 (by decide), vName1_ne_2 _ _ _⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hS2 : v2Stage2CheckOk witFalseLkIt [] .zero false false false false false true false :=
    ⟨(fun h => by cases h), fun _ => rfl, (fun h => by cases h), (fun h => by cases h),
      fun _ => ⟨rfl, fun _ => ⟨by decide, fun h => by cases h⟩⟩, fun h => by cases h⟩
  have hS3 : v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witFalseLkIt
      [] [] .zero [] (fun _ => True) false false false false true := by
    have hNotEq : ∀ s : String, s ≠ "False" → VName.mkStr1 s ∉ canonFalseDecl.allDeclaredNames := by
      intro s hs hm; simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hm
      exact hm.elim (vName1_ne_1 hs) (vName1_ne_2 _ _ _)
    refine ⟨rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun h => by cases h), fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun hm => False.elim (hNotEq "Eq" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Iff" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Nonempty" (by decide) hm)), fun _ => Or.inr rfl⟩
  have hS6 : v2Stage6DeclOk Spec.VEnv.empty {} witFalseEnvA [] witFalseLkIt [] [] .zero []
      true false := by
    refine ⟨rfl, (fun _ _ h => by simp [LkEnv.find?] at h), ?_, ?_,
      (fun _ _ _ h => by cases h), ?_⟩
    · intro nm ci hfind
      simp only [witFalseEnvA, LkEnv.find?, List.find?] at hfind
      split at hfind
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        injection hfind with h1; subst h1
        exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
      · split at hfind
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
          injection hfind with h1; subst h1
          exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
        · cases hfind
    · let iv : LkInductiveVal :=
        { toConstantVal := { name := lkStrName1 "False", levelParams := [], type := .sort .zero }
        , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := [], numNested := 0
        , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := true }
      exact ⟨iv, by simp [witFalseEnvA, witFalseLkIt, LkEnv.find?, iv],
        List.nodup_nil, rfl, .sort rfl⟩
    · have hNm : vNameToLkName (lkNameToVName witFalseLkIt.name).mkRec =
          lkStrName2 "False" "rec" := rfl
      rw [hNm]
      let nmF := lkStrName1 "False"
      let nmU := lkStrName1 "u"
      let rv : LkRecursorVal :=
        { toConstantVal :=
            { name := lkStrName2 "False" "rec", levelParams := [nmU]
            , type := .forallE (lkStrName1 "motive")
                (.forallE (lkStrName1 "x") (.const nmF []) (.sort (.param nmU)) .default)
                (.forallE (lkStrName1 "t") (.const nmF []) (.app (.bvar 1) (.bvar 0)) .default)
                .default }
        , all := [nmF], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
        , rules := [], k := false, isUnsafe := false }
      refine ⟨rv, by simp [witFalseEnvA, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "False" "False" "rec"), rv, nmF, nmU],
        (fun h => by cases h), List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_⟩
      have hLu : lkLevelToVLevel rv.toConstantVal.levelParams (.param nmU) = some (.param 0) := by
        simp [rv, lkLevelToVLevel, lkLookupParamIdx]
      exact .forallE (.forallE (.const rfl) (.sort hLu))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
  have hExt := (v2Ind_extract_sound_all_regimes.{10} [] witFalseLkIt [] [] .zero []
    false false false false false true false (fun _ => True)
    hTr0 hFresh0 List.nodup_nil hS1 hS2 hS3 hS6).2
  change v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
    (fun _ _ _ _ _ _ => False) canonFalseDecl (fun _ => True) witFalseEnvA at hExt
  rcases hExt with hA | ⟨_, hNoC, _⟩ |
      ⟨hCanC, isKC, hK, hwfbC, hstdC, hstepC, hwfC', hleC, hFreshC', hC⟩
  · have hFConst : (canonFalseDecl.addInduct Spec.VEnv.empty).constants stdFalseName =
        some ⟨0, .sort .zero⟩ := by
      have hL := (addInduct_const_lookup hA.1.wf).1 0 (by decide)
      simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using hL
    have hCons := wfStd3CastB_consistent_bounded hA.2.2.2.1 hFConst
    exact ⟨Or.inl hA, hA.2.2.2.2.1, hA.2.2.2.2.2.2, hFConst, hCons⟩
  · exact False.elim (hNoC (Or.inr (by simp [canonFalseDecl])))
  · rcases hC with ⟨hLE, hTrC⟩ | ⟨hF, _⟩
    · have hK0 : isKC = false := by
        cases h : isKC with
        | false => rfl
        | true =>
          exact False.elim (by
            have := hK.mp h; simp [VInductDecl.IsKTarget, canonFalseDecl] at this)
      subst hK0
      have hFConst : (canonFalseDecl.addInduct Spec.VEnv.empty).constants stdFalseName =
          some ⟨0, .sort .zero⟩ := by
        have hL := (addInduct_const_lookup hwfbC.wf).1 0 (by decide)
        simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using hL
      have hCons := wfStd3CastB_consistent_bounded hwfC' hFConst
      exact ⟨Or.inr (Or.inr ⟨hCanC, false, hK, hwfbC, hstdC, hstepC, hwfC', hleC, hFreshC',
        Or.inl ⟨hLE, hTrC⟩⟩), hTrC, hFreshC', hFConst, hCons⟩
    · cases hF

private theorem witExt_false_regimeC_extract :
    let vdSmall : VInductDecl := { canonFalseDecl with largeElim := false, isK := false }
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let ocF := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) vdSmall (fun _ => True) witFalseEnvC ∧
    WFStd3CastB (fun k => k ≤ 8) budF budF envF ocF ∧
    EnvFreshAligned witFalseEnvC envF ∧
    (∃ rv : LkRecursorVal,
      witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false) ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budF envF ocF 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witFalseLkIt
      [] [] .zero (fun _ => True) :=
    ⟨⟨[], rfl, trivial⟩, trivial, rfl, rfl, ⟨vName1_ne_1 (by decide), vName1_ne_2 _ _ _⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hS2 : v2Stage2CheckOk witFalseLkIt [] .zero false true false false false false false :=
    ⟨fun _ _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), fun h => by cases h⟩
  have hS3 : v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witFalseLkIt
      [] [] .zero [] (fun _ => True) false true false false false := by
    have hNotEq : ∀ s : String, s ≠ "False" → VName.mkStr1 s ∉ canonFalseDecl.allDeclaredNames := by
      intro s hs hm; simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hm
      exact hm.elim (vName1_ne_1 hs) (vName1_ne_2 _ _ _)
    refine ⟨rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun h => by cases h), fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun hm => False.elim (hNotEq "Eq" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Iff" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Nonempty" (by decide) hm)), fun _ => Or.inr rfl⟩
  have hS6 : v2Stage6DeclOk Spec.VEnv.empty {} witFalseEnvC [] witFalseLkIt [] [] .zero []
      false false := by
    refine ⟨rfl, (fun _ _ h => by simp [LkEnv.find?] at h), ?_, ?_,
      (fun _ _ _ h => by cases h), ?_⟩
    · intro nm ci hfind
      simp only [witFalseEnvC, LkEnv.find?, List.find?] at hfind
      split at hfind
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        injection hfind with h1; subst h1
        exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
      · split at hfind
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
          injection hfind with h1; subst h1
          exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
        · cases hfind
    · let iv : LkInductiveVal :=
        { toConstantVal := { name := lkStrName1 "False", levelParams := [], type := .sort .zero }
        , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := [], numNested := 0
        , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
      exact ⟨iv, by simp [witFalseEnvC, witFalseLkIt, LkEnv.find?, iv],
        List.nodup_nil, rfl, .sort rfl⟩
    · have hNm : vNameToLkName (lkNameToVName witFalseLkIt.name).mkRec =
          lkStrName2 "False" "rec" := rfl
      rw [hNm]
      let nmF := lkStrName1 "False"
      let rv : LkRecursorVal :=
        { toConstantVal :=
            { name := lkStrName2 "False" "rec", levelParams := []
            , type := .forallE (lkStrName1 "motive")
                (.forallE (lkStrName1 "x") (.const nmF []) (.sort .zero) .default)
                (.forallE (lkStrName1 "t") (.const nmF []) (.app (.bvar 1) (.bvar 0)) .default)
                .default }
        , all := [nmF], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
        , rules := [], k := false, isUnsafe := false }
      refine ⟨rv, by simp [witFalseEnvC, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "False" "False" "rec"), rv, nmF],
        fun _ => ⟨rfl, rfl⟩, List.nodup_nil, rfl, ?_⟩
      exact .forallE (.forallE (.const rfl) (.sort rfl))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
  have hExt := (v2Ind_extract_sound_all_regimes.{10} [] witFalseLkIt [] [] .zero []
    false true false false false false false (fun _ => True)
    hTr0 hFresh0 List.nodup_nil hS1 hS2 hS3 hS6).2
  have hOut : v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) { canonFalseDecl with largeElim := false, isK := false }
      (fun _ => True) witFalseEnvC := hExt
  rcases hOut with ⟨hwfb, _⟩ | ⟨hT, _⟩ |
      ⟨_, isKC, hK, hwfbC, _, _, hwfC', _, hFreshC', hSub⟩
  · exact False.elim (by
      have := hwfb.wf.largeElim_iff.mpr (Or.inr (by simp [canonFalseDecl])); cases this)
  · cases hT
  · have hK0 : isKC = false := by
      cases h : isKC with
      | false => rfl
      | true =>
        exact False.elim (by
          have := hK.mp h; simp [VInductDecl.IsKTarget, canonFalseDecl] at this)
    subst hK0
    rcases hSub with ⟨hT, _⟩ | ⟨_, _, hRec⟩
    · cases hT
    · obtain ⟨rv, hrv, hrr, hrk, _⟩ := hRec canonFalseDecl.types[0] rfl
      have hFConst : (canonFalseDecl.addInduct Spec.VEnv.empty).constants stdFalseName =
          some ⟨0, .sort .zero⟩ := by
        have hL := (addInduct_const_lookup hwfbC.wf).1 0 (by decide)
        simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using hL
      exact ⟨hExt, hwfC', hFreshC', ⟨rv, hrv, hrr, hrk⟩,
        wfStd3CastB_consistent_bounded hwfC' hFConst⟩

private theorem witExt_pbool_regimeA_extract :
    let budP := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty witPBoolDecl
      (fun _ => True)
    let envP := witPBoolDecl.addInduct Spec.VEnv.empty
    let ocP := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct witPBoolDecl) I np ni nf nrecs curIdx
    v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) witPBoolDecl (fun _ => True) witPBoolEnvB ∧
    TrEnvCastB (fun k => k ≤ 8) budP budP envP ocP witPBoolEnvB ∧
    EnvFreshAligned witPBoolEnvB envP := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  let vCtorsP : List VInductCtor :=
    [{ name := VName.mkStr2 "PBool" "ptrue", fields := [], fieldSorts := [], indices := [] }
    ,{ name := VName.mkStr2 "PBool" "pfalse", fields := [], fieldSorts := [], indices := [] }]
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witPBoolLkIt
      [] [] .zero (fun _ => True) :=
    ⟨⟨[], rfl, trivial⟩, trivial, rfl, rfl, ⟨vName1_ne_1 (by decide), vName1_ne_2 _ _ _⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hS2 : v2Stage2CheckOk witPBoolLkIt [] .zero false true false false false false false :=
    ⟨fun _ _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), fun h => by cases h⟩
  have hS3 : v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty {} [] witPBoolLkIt
      [] [] .zero vCtorsP (fun _ => True) false true false false false := by
    have hNotEq : ∀ s : String, s ≠ "PBool" → VName.mkStr1 s ∉ witPBoolDecl.allDeclaredNames := by
      intro s hs hm; simp [VInductDecl.allDeclaredNames, witPBoolDecl] at hm
      rcases hm with h | h | h | h
      · exact vName1_ne_1 hs h
      · exact vName1_ne_2 _ _ _ h
      · exact vName1_ne_2 _ _ _ h
      · exact vName1_ne_2 _ _ _ h
    refine ⟨rfl, ?_, ?_, ?_, (fun h => by cases h), fun _ => rfl, ?_, ?_, ?_, ?_,
      (fun hm => False.elim (hNotEq "Eq" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Iff" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Nonempty" (by decide) hm)),
      fun hm => False.elim (hNotEq "False" (by decide) hm)⟩
    · simp only [witPBoolLkIt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact vName2_ne_2 (Or.inr (by decide : "ptrue" ≠ "pfalse"))
    · intro c hc; simp only [witPBoolLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨rfl, (vName1_ne_2 _ _ _).symm, vName2_ne_2 (Or.inr (by decide))⟩
    · intro c hc; simp only [vCtorsP, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨(vName1_ne_2 _ _ _).symm, vName2_ne_2 (Or.inl (by decide))⟩
    · intro c hc idx hidx
      simp only [vCtorsP, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> cases hidx
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ c hc
      simp only [vCtorsP, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩
    · intro _ _ _ _ _ c hc
      simp only [vCtorsP, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩
  have hS6 : v2Stage6DeclOk Spec.VEnv.empty {} witPBoolEnvB [] witPBoolLkIt [] [] .zero vCtorsP
      false false := by
    refine ⟨rfl, (fun _ _ h => by simp [LkEnv.find?] at h), ?_, ?_, ?_, ?_⟩
    · intro nm ci hfind
      simp only [witPBoolEnvB, LkEnv.find?, List.find?] at hfind
      split at hfind
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection hfind with h1; subst h1
        exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
      · split at hfind
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection hfind with h1; subst h1
          exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, _, rfl⟩)⟩
        · split at hfind
          · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
            injection hfind with h1; subst h1
            exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inr (Or.inl ⟨1, _, rfl, rfl, _, rfl⟩)⟩
          · split at hfind
            · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
              injection hfind with h1; subst h1
              exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
            · cases hfind
    · let nmP := lkStrName1 "PBool"
      let iv : LkInductiveVal :=
        { toConstantVal := { name := nmP, levelParams := [], type := .sort .zero }
        , numParams := 0, numIndices := 0, all := [nmP]
        , ctors := [lkStrName2 "PBool" "ptrue", lkStrName2 "PBool" "pfalse"], numNested := 0
        , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
      exact ⟨iv, by simp [witPBoolEnvB, witPBoolLkIt, LkEnv.find?, iv, nmP],
        List.nodup_nil, rfl, .sort rfl⟩
    · intro ci lkC vC hlkC hvC
      cases ci with
      | zero =>
        simp only [witPBoolLkIt, List.getElem?_cons_zero, Option.some.injEq] at hlkC; subst hlkC
        simp only [vCtorsP, List.getElem?_cons_zero, Option.some.injEq] at hvC; subst hvC
        let nmP := lkStrName1 "PBool"
        let cvT : LkConstructorVal :=
          { toConstantVal :=
              { name := lkStrName2 "PBool" "ptrue", levelParams := [], type := .const nmP [] }
          , induct := nmP, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
        exact ⟨rfl, cvT, by simp [witPBoolEnvB, LkEnv.find?, List.find?,
            beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "ptrue"), cvT, nmP],
          List.nodup_nil, rfl, .const rfl⟩
      | succ ci' =>
        cases ci' with
        | zero =>
          simp only [witPBoolLkIt, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hlkC; subst hlkC
          simp only [vCtorsP, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hvC; subst hvC
          let nmP := lkStrName1 "PBool"
          let cvF : LkConstructorVal :=
            { toConstantVal :=
                { name := lkStrName2 "PBool" "pfalse", levelParams := [], type := .const nmP [] }
            , induct := nmP, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
          exact ⟨rfl, cvF, by simp [witPBoolEnvB, LkEnv.find?, List.find?,
              beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "pfalse"),
              beq_false_of_ne (lkStr2_ne_2 (Or.inr (by decide : "ptrue" ≠ "pfalse"))), cvF, nmP],
            List.nodup_nil, rfl, .const rfl⟩
        | succ _ => simp [witPBoolLkIt] at hlkC
    · have hNm : vNameToLkName (lkNameToVName witPBoolLkIt.name).mkRec =
          lkStrName2 "PBool" "rec" := rfl
      rw [hNm]
      let nmP := lkStrName1 "PBool"
      let nmT := lkStrName2 "PBool" "ptrue"
      let nmF := lkStrName2 "PBool" "pfalse"
      let rv : LkRecursorVal :=
        { toConstantVal :=
            { name := lkStrName2 "PBool" "rec", levelParams := []
            , type := .forallE (lkStrName1 "motive")
                (.forallE (lkStrName1 "x") (.const nmP []) (.sort .zero) .default)
                (.forallE (lkStrName1 "m0") (.app (.bvar 0) (.const nmT []))
                  (.forallE (lkStrName1 "m1") (.app (.bvar 1) (.const nmF []))
                    (.forallE (lkStrName1 "t") (.const nmP []) (.app (.bvar 3) (.bvar 0)) .default)
                    .default)
                  .default)
                .default }
        , all := [nmP], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
        , rules := [], k := false, isUnsafe := false }
      refine ⟨rv, by simp [witPBoolEnvB, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "rec"),
          beq_false_of_ne (lkStr2_ne_2 (Or.inr (by decide : "ptrue" ≠ "rec"))),
          beq_false_of_ne (lkStr2_ne_2 (Or.inr (by decide : "pfalse" ≠ "rec"))), rv, nmP, nmT, nmF],
        fun _ => ⟨rfl, rfl⟩, List.nodup_nil, rfl, ?_⟩
      exact .forallE (.forallE (.const rfl) (.sort rfl))
        (.forallE (.app (.bvar rfl) (.const rfl))
          (.forallE (.app (.bvar rfl) (.const rfl))
            (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
  have hExt := (v2Ind_extract_sound_all_regimes.{10} [] witPBoolLkIt [] [] .zero vCtorsP
    false true false false false false false (fun _ => True)
    hTr0 hFresh0 List.nodup_nil hS1 hS2 hS3 hS6).2
  change v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
    (fun _ _ _ _ _ _ => False) witPBoolDecl (fun _ => True) witPBoolEnvB at hExt
  rcases hExt with hA | ⟨hT, _⟩ | ⟨hCanC, _⟩
  · exact ⟨Or.inl hA, hA.2.2.2.2.1, hA.2.2.2.2.2.2⟩
  · cases hT
  · exact False.elim (by
      rcases hCanC with hNZ | hSub
      · exact absurd (hNZ (fun _ => 0)) (by decide)
      · simp [witPBoolDecl] at hSub)

private theorem witExt_box_regimeD_extract :
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let ocF := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    let okBox := fun us : List Nat => us.length = 1 ∧ us.getD 0 0 ≤ 7
    let envBox := v2PolyEtaBoxDecl.addInduct envF
    let budBox := addInductBudget (InBound := fun k => k ≤ 8) budF v2PolyEtaBoxDecl okBox
    let ocBox := fun I np ni nf nrecs curIdx =>
      ocF I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.induct v2PolyEtaBoxDecl) I np ni nf nrecs curIdx ∨
      (¬ v2PolyEtaBoxDecl.CanLargeElim ∧
        v2DeclOneCtorFieldSem v2PolyEtaBoxDecl I np ni nf nrecs curIdx)
    v2IndExtractOutcome.{10} (fun k => k ≤ 8) budF budF envF ocF v2PolyEtaBoxDecl okBox witBoxEnvD ∧
    v2CanLargeElimSem v2PolyEtaBoxDecl ∧
    ¬ v2PolyEtaBoxDecl.CanLargeElim ∧
    v2TrEnvFields envBox witBoxEnvD ∧
    EnvFreshAligned witBoxEnvD envBox ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budBox envBox M ∧
      DefEqSubtermOk boundedHierarchy8 budBox envBox M ∧
      HasAllStdHooks boundedHierarchy8 envBox M ∧
      DefEqSemHasType boundedHierarchy8 budBox envBox M ∧
      OneCtorProjSem boundedHierarchy8 budBox envBox M ocBox) ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budBox envBox ocBox 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  intro envF budF ocF okBox envBox budBox ocBox
  obtain ⟨_, hTrF, hFreshF, hFConst, _⟩ := witExt_false_regimeA_extract
  let nmU := lkStrName1 "u"
  let vCtorsB : List VInductCtor :=
    [{ name := VName.mkStr2 "Box" "mk", fields := [.bvar 0], fieldSorts := [.param 0]
     , indices := [] }]
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) budF envF witFalseEnvA [nmU] witBoxLkIt
      [.sort (.param 0)] [] (.param 0) okBox := by
    refine ⟨⟨[0], rfl, ⟨rfl, by decide⟩⟩, Nat.zero_lt_one, ?_, ?_,
      ⟨vName1_ne_1 (by decide), vName1_ne_2 _ _ _⟩, fun us _ hok => ?_⟩
    · simp [witFalseEnvA, witBoxLkIt, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_1 (by decide : "False" ≠ "Box")),
        beq_false_of_ne (lkStr1_ne_2 "Box" "False" "rec").symm]
    · have hNm : vNameToLkName (lkNameToVName witBoxLkIt.name).mkRec =
          lkStrName2 "Box" "rec" := rfl
      rw [hNm]
      simp [witFalseEnvA, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_2 "False" "Box" "rec"),
        beq_false_of_ne (lkStr2_ne_2 (Or.inl (by decide : "False" ≠ "Box")))]
    · refine ⟨by simpa [VLevel.eval] using Nat.le_succ_of_le hok.2,
        .cons (by simpa [VLevel.eval] using Nat.succ_le_succ hok.2)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
            (by simpa [VLevel.eval] using Nat.succ_le_succ hok.2)) .nil,
        .nil⟩
  have hS2 : v2Stage2CheckOk witBoxLkIt [] (.param 0) false false false true true true false :=
    ⟨(fun h => by cases h), (fun h => by cases h),
      fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, (fun h => by cases h),
      fun _ => ⟨rfl, fun _ => ⟨by decide, fun _ => Or.inl rfl⟩⟩, fun h => by cases h⟩
  have hS3 : v2Stage3CheckOk (fun k => k ≤ 8) budF envF witFalseEnvA [nmU] witBoxLkIt
      [.sort (.param 0)] [] (.param 0) vCtorsB okBox false false false true true := by
    have hNotEq : ∀ s : String, s ≠ "Box" → VName.mkStr1 s ∉ v2PolyEtaBoxDecl.allDeclaredNames := by
      intro s hs hm; simp [VInductDecl.allDeclaredNames, v2PolyEtaBoxDecl] at hm
      rcases hm with h | h | h
      · exact vName1_ne_1 hs h
      · exact vName1_ne_2 _ _ _ h
      · exact vName1_ne_2 _ _ _ h
    refine ⟨rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_, ?_,
      (fun h => by cases h), fun _ => rfl, ?_, ?_, ?_, ?_,
      (fun hm => False.elim (hNotEq "Eq" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Iff" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Nonempty" (by decide) hm)),
      fun hm => False.elim (hNotEq "False" (by decide) hm)⟩
    · intro c hc; simp only [witBoxLkIt, List.mem_singleton] at hc; subst hc
      refine ⟨?_, (vName1_ne_2 _ _ _).symm, vName2_ne_2 (Or.inr (by decide))⟩
      simp [witFalseEnvA, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_2 "False" "Box" "mk"),
        beq_false_of_ne (lkStr2_ne_2 (Or.inl (by decide : "False" ≠ "Box")))]
    · intro c hc; simp only [vCtorsB, List.mem_singleton] at hc; subst hc
      exact ⟨(vName1_ne_2 _ _ _).symm, vName2_ne_2 (Or.inl (by decide))⟩
    · intro c hc idx hidx
      simp only [vCtorsB, List.mem_singleton] at hc; subst hc; cases hidx
    · intro c hc i hi _
      simp only [vCtorsB, List.mem_singleton] at hc; subst hc
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact Or.inl (fun _ => Nat.le_refl _)
    · intro us _ hok v _ c hc
      simp only [vCtorsB, List.mem_singleton] at hc; subst hc
      exact ⟨.cons Nat.zero_lt_one (Or.inl fun _ => Nat.le_refl _)
        (by simpa [v, VLevel.eval] using Nat.le_succ_of_le hok.2)
        (.bvar VLookup.zero) (Or.inl rfl) .nil, .nil⟩
    · intro _ us _ hok v c hc
      simp only [vCtorsB, List.mem_singleton] at hc; subst hc
      exact ⟨.cons Nat.zero_lt_one (Or.inl fun _ => Nat.le_refl _)
        (by simpa [v, VLevel.eval] using Nat.le_succ_of_le hok.2)
        (.bvar VLookup.zero) (Or.inl rfl) .nil, .nil⟩
  have hS6 : v2Stage6DeclOk envF witFalseEnvA witBoxEnvD [nmU] witBoxLkIt
      [.sort (.param 0)] [] (.param 0) vCtorsB true false := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm ci hfind
      have hMem : nm = lkStrName1 "False" ∨ nm = lkStrName2 "False" "rec" := by
        simp only [witFalseEnvA, LkEnv.find?, List.find?] at hfind
        split at hfind
        · rename_i heq; simp only [beq_iff_eq] at heq; exact Or.inl heq.symm
        · split at hfind
          · rename_i heq; simp only [beq_iff_eq] at heq; exact Or.inr heq.symm
          · cases hfind
      rcases hMem with rfl | rfl
      · simpa [witBoxEnvD, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_1 (by decide : "Box" ≠ "False")),
          beq_false_of_ne (lkStr1_ne_2 "False" "Box" "mk").symm,
          beq_false_of_ne (lkStr1_ne_2 "False" "Box" "rec").symm] using hfind
      · simpa [witBoxEnvD, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "Box" "False" "rec"),
          beq_false_of_ne (lkStr2_ne_2 (Or.inl (by decide : "Box" ≠ "False")))] using hfind
    · intro nm ci hfind
      simp only [witBoxEnvD, LkEnv.find?, List.find?] at hfind
      split at hfind
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection hfind with h1; subst h1
        exact Or.inr ⟨0, witBoxLkIt, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
      · split at hfind
        · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; injection hfind with h1; subst h1
          exact Or.inr ⟨0, witBoxLkIt, rfl, Or.inr (Or.inl ⟨0, _, rfl, rfl, _, rfl⟩)⟩
        · split at hfind
          · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
            injection hfind with h1; subst h1
            exact Or.inr ⟨0, witBoxLkIt, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
          · exact Or.inl hfind
    · let nmB := lkStrName1 "Box"
      let iv : LkInductiveVal :=
        { toConstantVal :=
            { name := nmB, levelParams := [nmU]
            , type := .forallE (lkStrName1 "A") (.sort (.param nmU)) (.sort (.param nmU)) .default }
        , numParams := 1, numIndices := 0, all := [nmB], ctors := [lkStrName2 "Box" "mk"]
        , numNested := 0, isRec := false, isUnsafe := false, isImpredicative := false
        , hasLargeElim := true }
      have hLu : lkLevelToVLevel iv.toConstantVal.levelParams (.param nmU) = some (.param 0) := by
        simp [iv, lkLevelToVLevel, lkLookupParamIdx]
      exact ⟨iv, by simp [witBoxEnvD, witBoxLkIt, LkEnv.find?, iv, nmB, nmU],
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
        .forallE (.sort hLu) (.sort hLu)⟩
    · intro ci lkC vC hlkC hvC
      cases ci with
      | zero =>
        simp only [witBoxLkIt, List.getElem?_cons_zero, Option.some.injEq] at hlkC; subst hlkC
        simp only [vCtorsB, List.getElem?_cons_zero, Option.some.injEq] at hvC; subst hvC
        let nmB := lkStrName1 "Box"
        let cv : LkConstructorVal :=
          { toConstantVal :=
              { name := lkStrName2 "Box" "mk", levelParams := [nmU]
              , type := .forallE (lkStrName1 "A") (.sort (.param nmU))
                  (.forallE (lkStrName1 "a") (.bvar 0)
                    (.app (.const nmB [.param nmU]) (.bvar 1)) .default) .default }
          , induct := nmB, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false }
        have hLu : lkLevelToVLevel cv.toConstantVal.levelParams (.param nmU) = some (.param 0) := by
          simp [cv, lkLevelToVLevel, lkLookupParamIdx]
        have hLsu : lkLevelsToVLevels cv.toConstantVal.levelParams [.param nmU] =
            some [.param 0] := by
          simp [cv, lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
        exact ⟨rfl, cv, by simp [witBoxEnvD, LkEnv.find?, List.find?,
            beq_false_of_ne (lkStr1_ne_2 "Box" "Box" "mk"), cv, nmB, nmU],
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
          .forallE (.sort hLu) (.forallE (.bvar rfl) (.app (.const hLsu) (.bvar rfl)))⟩
      | succ _ => simp [witBoxLkIt] at hlkC
    · have hNm : vNameToLkName (lkNameToVName witBoxLkIt.name).mkRec =
          lkStrName2 "Box" "rec" := rfl
      rw [hNm]
      let nmUe := lkStrName1 "u_elim"
      let nmB := lkStrName1 "Box"
      let nmM := lkStrName2 "Box" "mk"
      let rv : LkRecursorVal :=
        { toConstantVal :=
            { name := lkStrName2 "Box" "rec", levelParams := [nmUe, nmU]
            , type := .forallE (lkStrName1 "A") (.sort (.param nmU))
                (.forallE (lkStrName1 "motive")
                  (.forallE (lkStrName1 "t") (.app (.const nmB [.param nmU]) (.bvar 0))
                    (.sort (.param nmUe)) .default)
                  (.forallE (lkStrName1 "h")
                    (.forallE (lkStrName1 "a") (.bvar 1)
                      (.app (.bvar 1) (.app (.app (.const nmM [.param nmU]) (.bvar 2)) (.bvar 0)))
                      .default)
                    (.forallE (lkStrName1 "x") (.app (.const nmB [.param nmU]) (.bvar 2))
                      (.app (.bvar 2) (.bvar 0)) .default) .default) .default) .default }
        , all := [nmB], numParams := 1, numIndices := 0, numMotives := 1, numMinors := 1
        , rules := [], k := false, isUnsafe := false }
      refine ⟨rv, by simp [witBoxEnvD, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "Box" "Box" "rec"),
          beq_false_of_ne (lkStr2_ne_2 (Or.inr (by decide : "mk" ≠ "rec"))),
          rv, nmUe, nmU, nmB, nmM],
        (fun h => by cases h),
        List.nodup_cons.mpr ⟨fun h => lkStr1_ne_1 (by decide : "u_elim" ≠ "u")
            (List.mem_singleton.mp h),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩,
        rfl, ?_⟩
      have hNeU : (nmUe == nmU) = false :=
        beq_false_of_ne (lkStr1_ne_1 (by decide : "u_elim" ≠ "u"))
      have hL0 : lkLevelToVLevel rv.toConstantVal.levelParams (.param nmUe) = some (.param 0) := by
        simp [rv, lkLevelToVLevel, lkLookupParamIdx]
      have hL1 : lkLevelToVLevel rv.toConstantVal.levelParams (.param nmU) = some (.param 1) := by
        simp [rv, lkLevelToVLevel, lkLookupParamIdx, hNeU]
      have hLs1 : lkLevelsToVLevels rv.toConstantVal.levelParams [.param nmU] =
          some [.param 1] := by
        simp [lkLevelsToVLevels, hL1]
      exact .forallE (.sort hL1)
        (.forallE (.forallE (.app (.const hLs1) (.bvar rfl)) (.sort hL0))
          (.forallE (.forallE (.bvar rfl)
              (.app (.bvar rfl) (.app (.app (.const hLs1) (.bvar rfl)) (.bvar rfl))))
            (.forallE (.app (.const hLs1) (.bvar rfl)) (.app (.bvar rfl) (.bvar rfl)))))
  have hExt := (v2Ind_extract_sound_all_regimes.{10} [nmU] witBoxLkIt
    [.sort (.param 0)] [] (.param 0) vCtorsB
    false false false true true true false okBox
    hTrF hFreshF (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) hS1 hS2 hS3 hS6).2
  change v2IndExtractOutcome.{10} (fun k => k ≤ 8) budF budF envF ocF
    v2PolyEtaBoxDecl okBox witBoxEnvD at hExt
  rcases hExt with ⟨hwfb, _⟩ |
      ⟨hLE, hNoC, hCanSem, hwfbSem, hNR, hstd, _, _, hFreshB, hTrFB, hMod⟩ | ⟨hCanC, _⟩
  · exact False.elim (v2Ind_obstruct_polyEtaBox_vs_canLargeElim.2 (hwfb.wf.largeElim_iff.mp rfl))
  · exact ⟨Or.inr (Or.inl ⟨hLE, hNoC, hCanSem, hwfbSem, hNR, hstd,
      (v2InductWFSem_closed_addInduct hTrF.wf_cast.closed hwfbSem.1 (Or.inr hLE)),
      (v2InductWFSem_le_addInduct hwfbSem.1 (Or.inr hLE)), hFreshB, hTrFB, hMod⟩),
      hCanSem, hNoC, hTrFB, hFreshB, (hMod boundedHierarchy8).2,
      wfStd3CastB_addInduct_canLargeElimSem_consistent_sort8 hTrF.wf_cast hwfbSem
        (Or.inr ⟨hLE, hNR⟩) hstd hFConst⟩
  · exact False.elim (v2Ind_obstruct_polyEtaBox_vs_canLargeElim.2 hCanC)

public section

/-- **Master `0`-Hypothesis (`isForall = false`!) True `0`-`hwfb` Extraction Witness**:
1. Instantiates `MR 123` Pass-1 Plain `SfL2BudgetApi` at **`M = 0, fl = 128`** (`maxB = 3354`) over
   real `592`-fn `lkSfRtLiveMod` + `136`-fn `witV2L2Mod` + `32/32`-fn `lkSfV2SimpleIndMod`;
2. Executes live compiled **`lk_sf_v2_ad_add_inductive`** (`32/32`) in `sfV2IndCanonΓ` via
   `lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128` (ZERO `hwfb`, ZERO `hExec`
   cheat!) over `envF`/`witFalseEnvA` on concrete `Mem 64`;
3. Demonstrates true `0`-`hwfb` extraction across ALL 3 regimes — **Regime D (`Box.{u}` via
   `v2CanLargeElimSem` + `boundedHierarchy8` `Model` + `OneCtorProjSem` + `Sort 0..8`
   consistency)**,
   **Regime A (`False : Prop` large-elim + `PBool : Prop` `¬ CanLargeElim` small-elim)**, AND
   **Regime C (`Prop`-impredicative `has_large_elim = 0` empty-rules `False : Prop`)** — all with
   **`0` hypotheses (`isForall = false`)**! -/
theorem nv_univV2SimpleIndExtract_zero_hyp :
    let mErr0 : Mem 64 := ([0, 0, 0, 0] : List UInt8).At 0x50000#64
    let Γcan := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witV2SemL2 witV2Ro
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let ocF := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    let okBox := fun us : List Nat => us.length = 1 ∧ us.getD 0 0 ≤ 7
    let envBox := v2PolyEtaBoxDecl.addInduct envF
    let budBox := addInductBudget (InBound := fun k => k ≤ 8) budF v2PolyEtaBoxDecl okBox
    let ocBox := fun I np ni nf nrecs curIdx =>
      ocF I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.induct v2PolyEtaBoxDecl) I np ni nf nrecs curIdx ∨
      (¬ v2PolyEtaBoxDecl.CanLargeElim ∧
        v2DeclOneCtorFieldSem v2PolyEtaBoxDecl I np ni nf nrecs curIdx)
    let budP := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty witPBoolDecl
      (fun _ => True)
    let ocP := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct witPBoolDecl) I np ni nf nrecs curIdx
    -- 1. Exact MR 123 Pass-1 Plain budget (M = 0, fl = 128, maxB = 3354):
    sfTcSoundBudgetC 0 * (128 + 1) = 3354 ∧
    sfTcNonRecDepth + kBudget 0 128 6 0 ≤ sfTcSoundBudgetC 0 * (128 + 1) ∧
    -- 2. Live compiled `lk_sf_v2_ad_add_inductive` true 0-hwfb, 0-hExec-cheat extraction:
    Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
      (0#64, 0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0x50000#64, ()) mErr0
      (fun r m' => (r.1 = 13#32 ∧ cell (t := i32) 0x50000#64 13#32 m') ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budF budF envF ocF vd okInd lkenv' ∧
          ∃ (vdEff : VInductDecl) (ocEff : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            envF.LE (vdEff.addInduct envF) ∧
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
              (addInductBudget (InBound := fun k => k ≤ 8) budF vdEff okInd)
              (vdEff.addInduct envF) ocEff 0 (fun _ => 0) [] t (.const stdFalseName [])))
      (fun _ _ _ _ => False) ∧
    -- 3. Regime D (`Box.{u}`): true 0-hwfb extraction + CanLargeElimSem Model + Sort 0..8 cons:
    (v2CanLargeElimSem v2PolyEtaBoxDecl ∧ ¬ v2PolyEtaBoxDecl.CanLargeElim ∧
     v2TrEnvFields envBox witBoxEnvD ∧ EnvFreshAligned witBoxEnvD envBox ∧
     (∃ M : ConstInterp boundedHierarchy8,
       EnvModel boundedHierarchy8 budBox envBox M ∧
       DefEqSubtermOk boundedHierarchy8 budBox envBox M ∧
       HasAllStdHooks boundedHierarchy8 envBox M ∧
       DefEqSemHasType boundedHierarchy8 budBox envBox M ∧
       OneCtorProjSem boundedHierarchy8 budBox envBox M ocBox) ∧
     ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budBox envBox ocBox 0 (fun _ => 0) [] t
       (.const stdFalseName [])) ∧
    -- 4. Regime A (`False` & `PBool`): true 0-hwfb extraction → TrEnvCastB + EnvFreshAligned:
    (TrEnvCastB (fun k => k ≤ 8) budF budF envF ocF witFalseEnvA ∧
     TrEnvCastB (fun k => k ≤ 8) budP budP (witPBoolDecl.addInduct Spec.VEnv.empty) ocP
       witPBoolEnvB) ∧
    -- 5. Regime C (`False`, `has_large_elim = 0` empty-rules): true 0-hwfb → WFStd3CastB:
    (WFStd3CastB (fun k => k ≤ 8) budF budF envF ocF ∧
     EnvFreshAligned witFalseEnvC envF ∧
     ∃ rv : LkRecursorVal,
       witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
       rv.rules = [] ∧ rv.k = false) := by
  let mErr0 : Mem 64 := ([0, 0, 0, 0] : List UInt8).At 0x50000#64
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by
    rw [Nat.zero_add, Nat.mul_one]; exact Nat.le_refl _
  obtain ⟨_, hTrF, hFreshF, hFConst, _⟩ := witExt_false_regimeA_extract
  obtain ⟨_, hTrP, _⟩ := witExt_pbool_regimeA_extract
  obtain ⟨_, hWfC, hFreshC, hRecC, _⟩ := witExt_false_regimeC_extract
  obtain ⟨_, hCanBox, hNoCBox, hTrBox, hFreshBox, hModBox, hConsBox⟩ := witExt_box_regimeD_extract
  have hCell0 : (cell (t := i32) 0x50000#64 0#32 ⋆ Std.ExtHashMap.emp) mErr0 := by
    rw [Std.ExtHashMap.sep_emp]; rfl
  have hPre0 : v2AdAddInductiveSpec
      (sfV2IndPreEnv witV2Ro sfBotCodeSpec (sfV2IndL1L2Base witV2Ro))
      (0#64, 0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0x50000#64, ()) mErr0
      (fun r m' => r.1 = 13#32 ∧ cell (t := i32) 0x50000#64 13#32 m')
      (fun _ _ _ _ => False) := by
    dsimp only [v2AdAddInductiveSpec]
    rw [ite_eq_left (Or.inl rfl)]
    dsimp only [v2AdRetErr]
    rw [ite_eq_left (by decide : (0x50000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨0#32, Std.ExtHashMap.emp, hCell0,
      fun m' hm' => ⟨rfl, by rw [Std.ExtHashMap.sep_emp] at hm'; exact hm'⟩⟩
  have hLive := lk_sf_v2_ad_add_inductive_univ_extract_consistent_sort8_m0_fl128.{10}
    (X := fun _ _ _ _ => False)
    (LpsOk := fun _ _ => False)
    (St0 := fun _ _ _ _ => False)
    (St1 := fun _ _ _ _ _ _ _ _ => False)
    (St2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False)
    (St3 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False)
    (St4 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False)
    (St5 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False)
    witExtDeps witExtApi witExt_l2Sub witV2Ro hL1Le hB128 hTrF hFreshF hFConst
    ⟨fun _ _ _ hne _ _ _ _ => False.elim (hne rfl), fun _ _ _ _ _ h => False.elim h⟩
    ⟨fun _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ _ _ _ h => False.elim h,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h⟩
    hPre0
  exact ⟨by rw [sfTcSoundBudgetC_zero], sfTcSound_steps_le_C 0 128 6 (by decide),
    hLive,
    ⟨hCanBox, hNoCBox, hTrBox, hFreshBox, hModBox, hConsBox⟩,
    ⟨hTrF, hTrP⟩,
    ⟨hWfC, hFreshC, hRecC⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2SimpleIndExtract_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witBoxLkIt
#assert_std3 witBoxEnvD
#assert_std3 nv_univV2SimpleIndExtract_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractWitness
