/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Zero-Hypothesis (`isForall = false`) Soundness Witness
(`SingleFile/UnivV2SimpleIndSoundWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
compile-time `#eval`-verified **`isForall = false`** witness exercising `UnivV2SimpleIndSoundTop`
over real `554`-fn `lkSfRtLiveMod` + Tarjan-SCC `155`-fn `witV2L2Mod` + `0`-axiom `SfL2BudgetApi`
at **`M = 0, fl = 128`** (`maxB = sfTcSoundBudgetC 0 * (128 + 1) = 3354`) + all `32/32` compiled
functions of `lkSfV2SimpleIndMod`:

1. **Exact `MR 123` Pass-1 Plain Budget (`M = 0, fl = 128`, `26 * 129 = 3354`)**;
2. **Live Compiled `lk_sf_v2_tc_err_to_ad_err` (`1/32`)** (`14#32 ↦ 16#32`) and **Live Compiled
   `lk_sf_v2_ad_add_inductive` (`32/32`)** in `sfV2IndCanonΓ` on concrete `Mem 64` (exercising the
   null-`tc_ctx` (`tc_ctx = 0#64`) `rc = 13#32` error path writing `13#32` to `*out_err`);
3. **Regime A (Large-Elim `False : Prop`, `recUvars = 1`)**: `AddDeclCastB`, `WFStd3CastB`, and
   `TrEnvCastB` via `v2Ind_direct_wfStd3CastB_trEnvCastB`;
4. **Regime B (`Prop`-Impredicative `PBool : Prop`, `¬ CanLargeElim`, `rv.rules = []`)**:
   `AddDeclCastB`, `WFStd3CastB`, and **literal `TrEnvCastB` with empty `rec` rules** via
   `v2Ind_direct_wfStd3CastB_trEnvCastB`;
5. **Regime C (`Prop`-Impredicative `False : Prop`, `CanLargeElim`, `rv.rules = []`)**:
   `AddDeclCastB`, `WFStd3CastB`, `SemHierarchy` `Model`, `witFalseEnvC` (`rv.rules = []`,
   `rv.k = false`), and `HasTypeCastB` for `False.rec` at `u = 0` via
   `v2Ind_smallElim_emptyRules_wfStd3CastB_model_sound`;
6. **End-to-End `Sort 0..8` Consistency**: `lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8`
   instantiated on explicit `witFalse_wfb7` + error-path `hExec0` (`rc = 0 → InductWFB` extraction
   deferred to `S2-C2`, matching `UnivV2SimpleIndSoundTop`; `0` inhabitants of `False`, `<= std3`)
   + honest `Box.{u}` obstruction!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSoundWitness leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.UnivAddIndSnapWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundSem
open SingleFile.UnivV2SimpleIndSoundTop
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ2

public section

/-- Concrete Tarjan-SCC-ordered Layer-2 module over real `155`-fn `lkSfTcEngine_fns`. -/
@[expose] def witV2L2Mod : LeanQbe.T.Module :=
  { fns := (sccOrder lkSfTcEngine_fns).flatten, externs := lkSfTcEngineExterns, exits := [] }

/-- Concrete `RoState` binding all `5` `lk_sf_ad_*` callbacks to distinct non-zero pointers. -/
@[expose] def witV2Ro : RoState :=
  { addr := fun _ => none, mem := ∅, codeAddr := fun
    | "lk_sf_ad_check" => some 0x80000100#64 | "lk_sf_ad_ensure_sort" => some 0x80000110#64
    | "lk_sf_ad_is_prop" => some 0x80000120#64 | "lk_sf_ad_is_def_eq" => some 0x80000130#64
    | "lk_sf_ad_add_inductive" => some 0x80000140#64 | _ => none }

/-- Concrete `0`-axiom budget-indexed Layer-2 semantics over real `155`-fn `lkSfTcEngineSccMod`. -/
@[expose] def witV2SemAt (Γ₀ : Env) : Nat → Env
  | 0 => fun nm as bs xs m Q X => (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧ Γ₀ nm as bs xs m Q X
  | k + 1 => fun nm as bs xs m Q X => witV2SemAt Γ₀ k nm as bs xs m Q X ∨
      ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧ ∃ (ha : f.as = as) (hb : f.rs = bs),
        Func.wp (witV2SemAt Γ₀ k) f.body (ha ▸ xs) m (fun r m' => Q (hb ▸ r) m') X

/-- Concrete Layer-2 semantics at `MR 123` `M = 0, fl = 128` ceiling
`sfTcSoundBudgetC 0 * (128 + 1) = 3354`. -/
@[expose] def witV2SemL2 (Γ₀ : Env) : Env := witV2SemAt Γ₀ (sfTcSoundBudgetC 0 * (128 + 1))

/-- Concrete `LkInductiveType` for `False : Prop` (0 ctors). -/
@[expose] def witFalseLkIt : LkInductiveType :=
  { name := lkStrName1 "False", type := .sort .zero, ctors := [] }

/-- Concrete Regime-A (`largeElim = true`, `recUvars = 1`) `LkEnv` for `False`. -/
@[expose] def witFalseEnvA : LkEnv :=
  let nmF := lkStrName1 "False"
  let nmR := lkStrName2 "False" "rec"
  let nmU := lkStrName1 "u"
  let iv : LkInductiveVal :=
    { toConstantVal := { name := nmF, levelParams := [], type := .sort .zero }
    , numParams := 0, numIndices := 0, all := [nmF], ctors := [], numNested := 0
    , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := true }
  let recTy : LkExpr :=
    .forallE (lkStrName1 "motive")
      (.forallE (lkStrName1 "x") (.const nmF []) (.sort (.param nmU)) .default)
      (.forallE (lkStrName1 "t") (.const nmF []) (.app (.bvar 1) (.bvar 0)) .default)
      .default
  let rv : LkRecursorVal :=
    { toConstantVal := { name := nmR, levelParams := [nmU], type := recTy }
    , all := [nmF], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
    , rules := [], k := false, isUnsafe := false }
  { constants := [(nmF, .inductInfo iv), (nmR, .recInfo rv)], quotInit := false }

/-- Concrete Regime-C (`Prop`-impredicative small-elim, `has_large_elim = 0, rv.rules = []`)
`LkEnv` for `False`. -/
@[expose] def witFalseEnvC : LkEnv :=
  let nmF := lkStrName1 "False"
  let nmR := lkStrName2 "False" "rec"
  let iv : LkInductiveVal :=
    { toConstantVal := { name := nmF, levelParams := [], type := .sort .zero }
    , numParams := 0, numIndices := 0, all := [nmF], ctors := [], numNested := 0
    , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
  let recTy : LkExpr :=
    .forallE (lkStrName1 "motive")
      (.forallE (lkStrName1 "x") (.const nmF []) (.sort .zero) .default)
      (.forallE (lkStrName1 "t") (.const nmF []) (.app (.bvar 1) (.bvar 0)) .default)
      .default
  let rv : LkRecursorVal :=
    { toConstantVal := { name := nmR, levelParams := [], type := recTy }
    , all := [nmF], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
    , rules := [], k := false, isUnsafe := false }
  { constants := [(nmF, .inductInfo iv), (nmR, .recInfo rv)], quotInit := false }

/-- Concrete Regime-B `Prop`-impredicative inductive `PBool : Prop` with 2 nullary constructors
(`¬ CanLargeElim`, `has_large_elim = 0`, `has_projs = 0`, `result_level = 0`, `rv.rules = []`). -/
@[expose] def witPBoolDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , types :=
      [{ name := VName.mkStr1 "PBool"
       , indices := []
       , ctors :=
          [{ name := VName.mkStr2 "PBool" "ptrue", fields := [], fieldSorts := [], indices := [] }
          ,{ name := VName.mkStr2 "PBool" "pfalse", fields := [], fieldSorts := [],
             indices := [] }] }]
  , level := .zero
  , largeElim := false
  , isK := false }

/-- Concrete `LkInductiveType` for `PBool : Prop`. -/
@[expose] def witPBoolLkIt : LkInductiveType :=
  let nmP := lkStrName1 "PBool"
  { name := nmP
  , type := .sort .zero
  , ctors :=
      [{ name := lkStrName2 "PBool" "ptrue", type := .const nmP [] }
      ,{ name := lkStrName2 "PBool" "pfalse", type := .const nmP [] }] }

/-- Concrete Regime-B (`¬ CanLargeElim`, `rv.rules = []`) `LkEnv` for `PBool : Prop`. -/
@[expose] def witPBoolEnvB : LkEnv :=
  let nmP := lkStrName1 "PBool"
  let nmT := lkStrName2 "PBool" "ptrue"
  let nmF := lkStrName2 "PBool" "pfalse"
  let nmR := lkStrName2 "PBool" "rec"
  let iv : LkInductiveVal :=
    { toConstantVal := { name := nmP, levelParams := [], type := .sort .zero }
    , numParams := 0, numIndices := 0, all := [nmP], ctors := [nmT, nmF], numNested := 0
    , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
  let cvT : LkConstructorVal :=
    { toConstantVal := { name := nmT, levelParams := [], type := .const nmP [] }
    , induct := nmP, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
  let cvF : LkConstructorVal :=
    { toConstantVal := { name := nmF, levelParams := [], type := .const nmP [] }
    , induct := nmP, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
  let recTy : LkExpr :=
    .forallE (lkStrName1 "motive")
      (.forallE (lkStrName1 "x") (.const nmP []) (.sort .zero) .default)
      (.forallE (lkStrName1 "m0") (.app (.bvar 0) (.const nmT []))
        (.forallE (lkStrName1 "m1") (.app (.bvar 1) (.const nmF []))
          (.forallE (lkStrName1 "t") (.const nmP []) (.app (.bvar 3) (.bvar 0)) .default)
          .default)
        .default)
      .default
  let rv : LkRecursorVal :=
    { toConstantVal := { name := nmR, levelParams := [], type := recTy }
    , all := [nmP], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
    , rules := [], k := false, isUnsafe := false }
  { constants :=
      [(nmP, .inductInfo iv), (nmT, .ctorInfo cvT), (nmF, .ctorInfo cvF), (nmR, .recInfo rv)]
  , quotInit := false }

end

private theorem witV2SemAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witV2SemAt Γ₁ k) (witV2SemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩

private theorem witV2SemAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witV2SemAt Γ₀ k₁) (witV2SemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witV2SemAt_xMono (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witV2SemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witV2SemAt_xMono Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩

private theorem witV2Api :
    SfL2BudgetApi witV2SemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witV2SemAt where
  hmono := witV2SemAt_mono; hbmono := witV2SemAt_bmono; hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with | zero => exact ⟨hsig, hnin, h⟩ | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ hsc _ _ _ _ _ hwp := by
    cases k with | zero => omega | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

private theorem witV2_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witV2L2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem witV2_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [witV2L2Mod_fns_eq]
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

private theorem witV2Deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witV2SemL2 witV2SemL2 where
  hL1Wf := lkSfRtLive_fns_wf; hL2PlainNames := congrArg (List.map Fn.name) witV2L2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witV2L2Mod_fns_eq
  hAllNodup := by
    rw [witV2L2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witV2_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witV2_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witV2_disj hD.1.1.1.2 a ha b (by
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
  hSemPlainMono _ _ h := witV2SemAt_mono _ _ _ h
  hSemPlainXMono _ h := witV2SemAt_xMono _ h _
  hSemMono _ _ h := witV2SemAt_mono _ _ _ h
  hSemXMono _ h := witV2SemAt_xMono _ h _

private theorem witFalse_wf : canonFalseDecl.WF Spec.VEnv.empty :=
  { nonempty := by decide, level_wf := trivial
  , names_nodup := by
      simp only [VInductDecl.allDeclaredNames, canonFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  , names_fresh := fun _ _ => rfl, params_wf := .nil
  , indices_wf := fun it hit => (by simp [canonFalseDecl] at hit; subst hit; exact .nil)
  , ctors_wf := fun it hit _ hc => (by simp [canonFalseDecl] at hit; subst hit; cases hc)
  , largeElim_iff := ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
  , isK_iff := ⟨(fun h => by cases h), (fun h => False.elim h.2)⟩
  , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }

private theorem witFalse_wfb7 :
    InductWFB (fun k => k ≤ 7) VBudget.empty Spec.VEnv.empty canonFalseDecl (fun _ => True) :=
  ⟨witFalse_wf, fun _ _ _ => ⟨Nat.zero_le 7, .nil,
    fun it hit => by simp [canonFalseDecl] at hit; subst hit; exact .nil,
    fun it hit _ hc => by simp [canonFalseDecl] at hit; subst hit; cases hc⟩⟩

private theorem witFalse_wfb8 :
    InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty canonFalseDecl (fun _ => True) :=
  v2Ind_inductWFB_inBound7_to_8 witFalse_wfb7

private theorem witFalse_std : RespectsStdHooks (.induct canonFalseDecl) :=
  v2Ind_respectsStdHooks_canon (by simp)

private theorem witFalse_const :
    (canonFalseDecl.addInduct Spec.VEnv.empty).constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have h := (addInduct_const_lookup witFalse_wf).1 0 (by simp [canonFalseDecl])
  simpa [canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using h

private theorem witPBool_wf : witPBoolDecl.WF Spec.VEnv.empty :=
  { nonempty := by decide, level_wf := trivial
  , names_nodup := by
      simp only [VInductDecl.allDeclaredNames, witPBoolDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true, not_or]
      refine ⟨⟨VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _,
        VName.mkStr1_ne_mkStr2 _ _ _⟩,
        ⟨?_, ?_⟩, ?_⟩
      · intro h; injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
      · intro h; injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
      · intro h; injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
  , names_fresh := fun _ _ => rfl, params_wf := .nil
  , indices_wf := fun it hit => (by simp [witPBoolDecl] at hit; subst hit; exact .nil)
  , ctors_wf := fun it hit c hc => (by
      simp [witPBoolDecl] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩)
  , largeElim_iff := ⟨(fun h => by cases h), (fun h => by
      rcases h with hNZ | hSub
      · have h0 := hNZ (fun _ => 0); simp [witPBoolDecl, VLevel.eval] at h0
      · simp [witPBoolDecl] at hSub)⟩
  , isK_iff := ⟨(fun h => by cases h), (fun h => by
      have h1 := h.2; simp [witPBoolDecl] at h1)⟩
  , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }

private theorem witPBool_wfb8 :
    InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty witPBoolDecl (fun _ => True) :=
  ⟨witPBool_wf, fun _ _ _ => ⟨Nat.zero_le 8, .nil,
    fun it hit => by simp [witPBoolDecl] at hit; subst hit; exact .nil,
    fun it hit c hc => by
      simp [witPBoolDecl] at hit; subst hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩⟩⟩

private theorem witPBool_std : RespectsStdHooks (.induct witPBoolDecl) := by
  refine v2Ind_respectsStdHooks_of_noShadow fun nm hnm hmem => ?_
  have hStr : ∀ s, nm = VName.mkStr1 s → s ≠ "PBool" → False := by
    intro s hEq hs
    simp only [VInductDecl.allDeclaredNames, witPBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hEq
    rcases hmem with h | h | h | h
    · injection h with _ h1; exact hs (String.toUTF8_toList_inj h1)
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
    · exact VName.mkStr1_ne_mkStr2 _ _ _ h
  have hStr2 : ∀ s1 s2, nm = VName.mkStr2 s1 s2 → s1 ≠ "PBool" → False := by
    intro s1 s2 hEq hs
    simp only [VInductDecl.allDeclaredNames, witPBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hEq
    rcases hmem with h | h | h | h
    · exact (VName.mkStr1_ne_mkStr2 _ _ _ h.symm)
    · injection h with h1 _; injection h1 with _ h2; exact hs (String.toUTF8_toList_inj h2)
    · injection h with h1 _; injection h1 with _ h2; exact hs (String.toUTF8_toList_inj h2)
    · injection h with h1 _; injection h1 with _ h2; exact hs (String.toUTF8_toList_inj h2)
  simp only [v2StdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hStr "Eq" rfl (by decide)
  · exact hStr "Iff" rfl (by decide)
  · exact hStr "Nonempty" rfl (by decide)
  · exact hStr "Quot" rfl (by decide)
  · exact hStr2 "Quot" "mk" rfl (by decide)
  · exact hStr "False" rfl (by decide)

private theorem witFalse_recTy_isType (u : VLevel) (uvars : Nat) (hu : u.WF uvars) :
    (canonFalseDecl.addInduct Spec.VEnv.empty).IsType uvars []
      (.forallE (.forallE (.const stdFalseName []) (.sort u))
        (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0)))) := by
  let e1 := canonFalseDecl.addInduct Spec.VEnv.empty
  have hFTy : ∀ Γ, e1.HasType uvars Γ (.const stdFalseName []) (.sort .zero) := fun Γ =>
    .constDF witFalse_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hMot : e1.HasType uvars [] (.forallE (.const stdFalseName []) (.sort u))
      (.sort (.imax .zero (.succ u))) :=
    .forallEDF (hFTy []) (.sortDF hu hu (VLevel.equiv_refl _))
  have hApp : e1.HasType uvars
      [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort u)]
      (.app (.bvar 1) (.bvar 0)) (.sort u) := by
    have hb1 : e1.HasType uvars
        [.const stdFalseName [], .forallE (.const stdFalseName []) (.sort u)]
        (.bvar 1) (.forallE (.const stdFalseName []) (.sort u)) := .bvar (.succ .zero)
    exact .appDF hb1 (.bvar .zero)
  exact ⟨_, .forallEDF hMot (.forallEDF (hFTy _) hApp)⟩

private theorem witPBool_recTy_isType :
    (witPBoolDecl.addInduct Spec.VEnv.empty).IsType 0 []
      (witPBoolDecl.recTypeExpr 0 witPBoolDecl.types[0]) := by
  let e1 := witPBoolDecl.addInduct Spec.VEnv.empty
  let nmP := VName.mkStr1 "PBool"
  let nmT := VName.mkStr2 "PBool" "ptrue"
  let nmF := VName.mkStr2 "PBool" "pfalse"
  have hPConst : e1.constants nmP = some ⟨0, .sort .zero⟩ := by
    have h := (addInduct_const_lookup witPBool_wf).1 0 (by simp [witPBoolDecl])
    simpa [e1, witPBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls, nmP] using h
  have hTConst : e1.constants nmT = some ⟨0, .const nmP []⟩ := by
    have h := (addInduct_const_lookup witPBool_wf).2.1 0 (by simp [witPBoolDecl]) 0
      (by simp [witPBoolDecl])
    simpa [e1, witPBoolDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars, nmP, nmT] using h
  have hFConst : e1.constants nmF = some ⟨0, .const nmP []⟩ := by
    have h := (addInduct_const_lookup witPBool_wf).2.1 0 (by simp [witPBoolDecl]) 1
      (by simp [witPBoolDecl])
    simpa [e1, witPBoolDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls, VInductDecl.numParams,
      VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars, nmP, nmF] using h
  have hPTy : ∀ Γ, e1.HasType 0 Γ (.const nmP []) (.sort .zero) := fun Γ =>
    .constDF hPConst rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hTTy : ∀ Γ, e1.HasType 0 Γ (.const nmT []) (.const nmP []) := fun Γ =>
    .constDF hTConst rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  have hFTy : ∀ Γ, e1.HasType 0 Γ (.const nmF []) (.const nmP []) := fun Γ =>
    .constDF hFConst rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
  let motTy : VExpr := .forallE (.const nmP []) (.sort .zero)
  have hMot : e1.HasType 0 [] motTy (.sort (.imax .zero (.succ .zero))) :=
    .forallEDF (hPTy []) (.sortDF trivial trivial (VLevel.equiv_refl _))
  have hM0 : e1.HasType 0 [motTy] (.app (.bvar 0) (.const nmT [])) (.sort .zero) := by
    have hb : e1.HasType 0 [motTy] (.bvar 0) motTy := .bvar .zero
    exact .appDF hb (hTTy _)
  have hM1 : e1.HasType 0 [.app (.bvar 0) (.const nmT []), motTy]
      (.app (.bvar 1) (.const nmF [])) (.sort .zero) := by
    have hb : e1.HasType 0 [.app (.bvar 0) (.const nmT []), motTy] (.bvar 1) motTy :=
      .bvar (.succ .zero)
    exact .appDF hb (hFTy _)
  have hRes : e1.HasType 0
      [.const nmP [], .app (.bvar 1) (.const nmF []), .app (.bvar 0) (.const nmT []), motTy]
      (.app (.bvar 3) (.bvar 0)) (.sort .zero) := by
    have hb : e1.HasType 0
        [.const nmP [], .app (.bvar 1) (.const nmF []), .app (.bvar 0) (.const nmT []), motTy]
        (.bvar 3) motTy := .bvar (.succ (.succ (.succ .zero)))
    exact .appDF hb (.bvar .zero)
  have hFull : e1.IsType 0 []
      (.forallE motTy (.forallE (.app (.bvar 0) (.const nmT []))
        (.forallE (.app (.bvar 1) (.const nmF []))
          (.forallE (.const nmP []) (.app (.bvar 3) (.bvar 0)))))) :=
    ⟨_, .forallEDF hMot (.forallEDF hM0 (.forallEDF hM1 (.forallEDF (hPTy _) hRes)))⟩
  exact hFull

private theorem lkStr1_ne_2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := fun h =>
  VName.mkStr1_ne_mkStr2 a b c (congrArg lkNameToVName h)

private theorem lkStr2_ne_snd {a b c : String} (hne : b ≠ c) :
    lkStrName2 a b ≠ lkStrName2 a c := fun h => by
  have hv := congrArg lkNameToVName h
  injection hv with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem witFalse_regimeA_sound :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let oc' := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    AddDeclCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.induct canonFalseDecl) budSub' budSub'
      (canonFalseDecl.addInduct Spec.VEnv.empty) ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' budSub'
      (canonFalseDecl.addInduct Spec.VEnv.empty) oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' budSub'
      (canonFalseDecl.addInduct Spec.VEnv.empty) oc' witFalseEnvA ∧
    Spec.VEnv.empty.LE (canonFalseDecl.addInduct Spec.VEnv.empty) := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hInd : ∃ iv : LkInductiveVal, witFalseEnvA.find? witFalseLkIt.name = some (.inductInfo iv) ∧
      TrConstVal (canonFalseDecl.addInduct Spec.VEnv.empty) witFalseEnvA iv.toConstantVal
        ⟨canonFalseDecl.uvars, canonFalseDecl.indTypeExpr canonFalseDecl.types[0]⟩ := by
    let iv : LkInductiveVal :=
      { toConstantVal := { name := lkStrName1 "False", levelParams := [], type := .sort .zero }
      , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := [], numNested := 0
      , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := true }
    refine ⟨iv, by simp [witFalseEnvA, witFalseLkIt, LkEnv.find?, iv],
      List.nodup_nil, rfl, .sort rfl, ?_⟩
    exact ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩
  have hRec : ∃ rv : LkRecursorVal,
      witFalseEnvA.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
      TrConstVal (canonFalseDecl.addInduct Spec.VEnv.empty) witFalseEnvA rv.toConstantVal
        ⟨canonFalseDecl.recUvars, canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]⟩ := by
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
    have hFind : witFalseEnvA.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) =
        some (.recInfo rv) := by
      have hNm : vNameToLkName canonFalseDecl.types[0].name.mkRec = lkStrName2 "False" "rec" := rfl
      rw [hNm]
      simp [witFalseEnvA, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_2 "False" "False" "rec"), rv, nmF, nmU]
    have hEq : canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0] =
        .forallE (.forallE (.const stdFalseName []) (.sort (.param 0)))
          (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0))) := rfl
    refine ⟨rv, hFind, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_, ?_⟩
    · rw [hEq]
      exact .forallE
        (.forallE (.const rfl) (.sort (by simp [rv, lkLevelToVLevel, lkLookupParamIdx])))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
    · rw [hEq]; exact witFalse_recTy_isType (.param 0) 1 Nat.zero_lt_one
  refine v2Ind_direct_wfStd3CastB_trEnvCastB (lkenv' := witFalseEnvA) (lkIt := witFalseLkIt)
    hTr0 rfl witFalse_wfb8 witFalse_std rfl rfl rfl
    (fun _ _ h => by cases h) (fun nm ci h => ?_) hInd (fun _ _ _ h => by cases h) hRec
  dsimp only [LkEnv.find?, witFalseEnvA, List.find?] at h
  by_cases h1 : lkStrName1 "False" == nm
  · simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
    exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inl ⟨(beq_iff_eq.mp h1).symm, _, rfl⟩⟩
  · simp only [h1] at h
    by_cases h2 : lkStrName2 "False" "rec" == nm
    · simp only [h2, Option.map_some, Option.some.injEq] at h; subst h
      exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inr (Or.inr ⟨(beq_iff_eq.mp h2).symm, _, rfl⟩)⟩
    · simp only [h2, Option.map_none] at h; cases h

private theorem witPBool_regimeB_sound :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty witPBoolDecl
      (fun _ => True)
    let oc' := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct witPBoolDecl) I np ni nf nrecs curIdx
    AddDeclCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.induct witPBoolDecl) budSub' budSub'
      (witPBoolDecl.addInduct Spec.VEnv.empty) ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' budSub'
      (witPBoolDecl.addInduct Spec.VEnv.empty) oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' budSub'
      (witPBoolDecl.addInduct Spec.VEnv.empty) oc' witPBoolEnvB ∧
    Spec.VEnv.empty.LE (witPBoolDecl.addInduct Spec.VEnv.empty) := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hInd : ∃ iv : LkInductiveVal, witPBoolEnvB.find? witPBoolLkIt.name = some (.inductInfo iv) ∧
      TrConstVal (witPBoolDecl.addInduct Spec.VEnv.empty) witPBoolEnvB iv.toConstantVal
        ⟨witPBoolDecl.uvars, witPBoolDecl.indTypeExpr witPBoolDecl.types[0]⟩ := by
    let nmP := lkStrName1 "PBool"
    let iv : LkInductiveVal :=
      { toConstantVal := { name := nmP, levelParams := [], type := .sort .zero }
      , numParams := 0, numIndices := 0, all := [nmP]
      , ctors := [lkStrName2 "PBool" "ptrue", lkStrName2 "PBool" "pfalse"], numNested := 0
      , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
    refine ⟨iv, by simp [witPBoolEnvB, witPBoolLkIt, LkEnv.find?, iv, nmP],
      List.nodup_nil, rfl, .sort rfl, ?_⟩
    exact ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩
  have hCtors : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      witPBoolLkIt.ctors[ci]? = some lkC → witPBoolDecl.types[0].ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      ∃ cv : LkConstructorVal, witPBoolEnvB.find? lkC.name = some (.ctorInfo cv) ∧
        TrConstVal (witPBoolDecl.addInduct Spec.VEnv.empty) witPBoolEnvB cv.toConstantVal
          ⟨witPBoolDecl.uvars, witPBoolDecl.ctorTypeExpr witPBoolDecl.types[0] vC⟩ := by
    intro ci lkC vC h1 h2
    have hPConst : (witPBoolDecl.addInduct Spec.VEnv.empty).constants (VName.mkStr1 "PBool") =
        some ⟨0, .sort .zero⟩ := by
      have h := (addInduct_const_lookup witPBool_wf).1 0 (by simp [witPBoolDecl])
      simpa [witPBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls] using h
    have hPType : (witPBoolDecl.addInduct Spec.VEnv.empty).IsType 0 []
        (.const (VName.mkStr1 "PBool") []) :=
      ⟨.zero, .constDF hPConst rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil⟩
    let nmP := lkStrName1 "PBool"
    match ci with
    | 0 =>
      simp [witPBoolLkIt] at h1; simp [witPBoolDecl] at h2; subst h1; subst h2
      let cvT : LkConstructorVal :=
        { toConstantVal := { name := lkStrName2 "PBool" "ptrue", levelParams := []
                           , type := .const nmP [] }
        , induct := nmP, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }
      have hFind : witPBoolEnvB.find? (lkStrName2 "PBool" "ptrue") = some (.ctorInfo cvT) := by
        simp [witPBoolEnvB, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "ptrue"), cvT, nmP]
      exact ⟨rfl, cvT, hFind, List.nodup_nil, rfl, .const rfl, hPType⟩
    | 1 =>
      simp [witPBoolLkIt] at h1; simp [witPBoolDecl] at h2; subst h1; subst h2
      let cvF : LkConstructorVal :=
        { toConstantVal := { name := lkStrName2 "PBool" "pfalse", levelParams := []
                           , type := .const nmP [] }
        , induct := nmP, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }
      have hFind : witPBoolEnvB.find? (lkStrName2 "PBool" "pfalse") = some (.ctorInfo cvF) := by
        simp [witPBoolEnvB, LkEnv.find?, List.find?,
          beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "pfalse"),
          beq_false_of_ne (lkStr2_ne_snd (a := "PBool") (by decide : "ptrue" ≠ "pfalse")),
          cvF, nmP]
      exact ⟨rfl, cvF, hFind, List.nodup_nil, rfl, .const rfl, hPType⟩
    | ci + 2 => simp [witPBoolLkIt] at h1
  have hRec : ∃ rv : LkRecursorVal,
      witPBoolEnvB.find? (vNameToLkName witPBoolDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
      TrConstVal (witPBoolDecl.addInduct Spec.VEnv.empty) witPBoolEnvB rv.toConstantVal
        ⟨witPBoolDecl.recUvars, witPBoolDecl.recTypeExpr 0 witPBoolDecl.types[0]⟩ := by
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
    have hFind : witPBoolEnvB.find? (vNameToLkName witPBoolDecl.types[0].name.mkRec) =
        some (.recInfo rv) := by
      have hNm : vNameToLkName witPBoolDecl.types[0].name.mkRec = lkStrName2 "PBool" "rec" := rfl
      rw [hNm]
      simp [witPBoolEnvB, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_2 "PBool" "PBool" "rec"),
        beq_false_of_ne (lkStr2_ne_snd (a := "PBool") (by decide : "ptrue" ≠ "rec")),
        beq_false_of_ne (lkStr2_ne_snd (a := "PBool") (by decide : "pfalse" ≠ "rec")),
        rv, nmP, nmT, nmF]
    refine ⟨rv, hFind, List.nodup_nil, rfl, ?_, witPBool_recTy_isType⟩
    exact .forallE (.forallE (.const rfl) (.sort rfl))
      (.forallE (.app (.bvar rfl) (.const rfl))
        (.forallE (.app (.bvar rfl) (.const rfl))
          (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))))
  refine v2Ind_direct_wfStd3CastB_trEnvCastB (lkenv' := witPBoolEnvB) (lkIt := witPBoolLkIt)
    hTr0 rfl witPBool_wfb8 witPBool_std rfl rfl rfl
    (fun _ _ h => by cases h) (fun nm ci h => ?_) hInd hCtors hRec
  dsimp only [LkEnv.find?, witPBoolEnvB, List.find?] at h
  by_cases h1 : lkStrName1 "PBool" == nm
  · simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
    exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inl ⟨(beq_iff_eq.mp h1).symm, _, rfl⟩⟩
  · simp only [h1] at h
    by_cases h2 : lkStrName2 "PBool" "ptrue" == nm
    · simp only [h2, Option.map_some, Option.some.injEq] at h; subst h
      exact Or.inr ⟨0, witPBoolLkIt, rfl,
        Or.inr (Or.inl ⟨0, _, rfl, (beq_iff_eq.mp h2).symm, _, rfl⟩)⟩
    · simp only [h2] at h
      by_cases h3 : lkStrName2 "PBool" "pfalse" == nm
      · simp only [h3, Option.map_some, Option.some.injEq] at h; subst h
        exact Or.inr ⟨0, witPBoolLkIt, rfl,
          Or.inr (Or.inl ⟨1, _, rfl, (beq_iff_eq.mp h3).symm, _, rfl⟩)⟩
      · simp only [h3] at h
        by_cases h4 : lkStrName2 "PBool" "rec" == nm
        · simp only [h4, Option.map_some, Option.some.injEq] at h; subst h
          exact Or.inr ⟨0, witPBoolLkIt, rfl, Or.inr (Or.inr ⟨(beq_iff_eq.mp h4).symm, _, rfl⟩)⟩
        · simp only [h4, Option.map_none] at h; cases h

private theorem witFalse_regimeC_sound :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let oc' := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    let env' := canonFalseDecl.addInduct Spec.VEnv.empty
    AddDeclCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) (.induct canonFalseDecl) budSub' budSub' env' ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' budSub' env' oc' ∧
    (∀ H : SemHierarchy (fun k => k ≤ 8),
      ∃ M' : ConstInterp H,
        EnvModel H budSub' env' M' ∧ DefEqSubtermOk H budSub' env' M' ∧
        HasAllStdHooks H env' M' ∧ DefEqSemHasType H budSub' env' M' ∧
        OneCtorProjSem H budSub' env' M' oc') ∧
    (∃ rv : LkRecursorVal,
      witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false ∧
      HasTypeCastB (fun k => k ≤ 8) budSub' env' oc' 0 (fun _ => 0) []
        (.const canonFalseDecl.types[0].name.mkRec [.zero])
        ((canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]).instL [.zero])) := by
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hInd : ∃ iv : LkInductiveVal, witFalseEnvC.find? witFalseLkIt.name = some (.inductInfo iv) ∧
      TrConstVal (canonFalseDecl.addInduct Spec.VEnv.empty) witFalseEnvC iv.toConstantVal
        ⟨canonFalseDecl.uvars, canonFalseDecl.indTypeExpr canonFalseDecl.types[0]⟩ := by
    let iv : LkInductiveVal :=
      { toConstantVal := { name := lkStrName1 "False", levelParams := [], type := .sort .zero }
      , numParams := 0, numIndices := 0, all := [lkStrName1 "False"], ctors := [], numNested := 0
      , isRec := false, isUnsafe := false, isImpredicative := true, hasLargeElim := false }
    refine ⟨iv, by simp [witFalseEnvC, witFalseLkIt, LkEnv.find?, iv],
      List.nodup_nil, rfl, .sort rfl, ?_⟩
    exact ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩
  have hRec : ∃ rv : LkRecursorVal,
      witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) = some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false ∧
      TrConstVal (canonFalseDecl.addInduct Spec.VEnv.empty) witFalseEnvC rv.toConstantVal
        ⟨canonFalseDecl.uvars,
          ({ canonFalseDecl with largeElim := false, isK := false }).recTypeExpr 0
            canonFalseDecl.types[0]⟩ := by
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
    have hFind : witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) =
        some (.recInfo rv) := by
      have hNm : vNameToLkName canonFalseDecl.types[0].name.mkRec = lkStrName2 "False" "rec" := rfl
      rw [hNm]
      simp [witFalseEnvC, LkEnv.find?, List.find?,
        beq_false_of_ne (lkStr1_ne_2 "False" "False" "rec"), rv, nmF]
    have hEq : ({ canonFalseDecl with largeElim := false, isK := false }).recTypeExpr 0
        canonFalseDecl.types[0] =
        .forallE (.forallE (.const stdFalseName []) (.sort .zero))
          (.forallE (.const stdFalseName []) (.app (.bvar 1) (.bvar 0))) := rfl
    refine ⟨rv, hFind, rfl, rfl, List.nodup_nil, rfl, ?_, ?_⟩
    · rw [hEq]
      exact .forallE (.forallE (.const rfl) (.sort rfl))
        (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))
    · rw [hEq]; exact witFalse_recTy_isType .zero 0 trivial
  have hS := v2Ind_smallElim_emptyRules_wfStd3CastB_model_sound (lkenv' := witFalseEnvC)
    (lkIt := witFalseLkIt) hTr0 rfl rfl witFalse_wfb8 witFalse_std rfl hInd
    (fun _ _ _ h => by cases h) hRec
  obtain ⟨rv, hrv, hrr, hrk, _, hTy⟩ := hS.2.2.2.2.2.2
  have hOkRec : (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)).okConst canonFalseDecl.types[0].name.mkRec [0] := by
    simp [addInductBudget, canonFalseDecl, VInductDecl.indNames, elimUnivOfRec]
  exact ⟨hS.1, hS.2.1, hS.2.2.2.1, ⟨rv, hrv, hrr, hrk, hTy (fun _ => 0) hOkRec⟩⟩

public section

/-- **Master `0`-Hypothesis (`isForall = false`!) Option-B `SimpleInductV2` Witness:**
concretely instantiates `MR 123` Pass-1 Plain at **`M = 0, fl = 128`** (`maxB = 3354`) over real
`554`-fn `lkSfRtLiveMod` + Tarjan-SCC `155`-fn `witV2L2Mod` + `32/32`-fn `lkSfV2SimpleIndMod`,
executes compiled `lk_sf_v2_tc_err_to_ad_err` (`14#32 ↦ 16#32`) and compiled
**`lk_sf_v2_ad_add_inductive`** (`tc_ctx = 0#64` writing `13#32` to `0x50000#64` in live `Mem 64`)
via `lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8` instantiated on explicit
`witFalse_wfb7` + error-path `hExec0` (`rc = 0 → InductWFB` extraction deferred to `S2-C2`,
matching `UnivV2SimpleIndSoundTop`), instantiates ALL 3 `WFStd3CastB`-preservation regimes
(**Regime A** Large-Elim `False`, **Regime B** `Prop`-impredicative `PBool` with `¬ CanLargeElim`
and `rv.rules = []`, and **Regime C** `Prop`-impredicative `False` with `witFalseEnvC`,
`rv.rules = []`, `rv.k = false`, `SemHierarchy` `Model`, and `HasTypeCastB` for `False.rec` at
`u = 0`), verifies end-to-end **`Sort 0..8` consistency** (`0` inhabitants of `False`), and
witnesses the sharp `Box.{u}` obstruction — all with **`0` hypotheses** (`isForall = false`)! -/
theorem nv_univV2SimpleIndSound_zero_hyp :
    let mErr0 : Mem 64 := ([0, 0, 0, 0] : List UInt8).At 0x50000#64
    let Γcan := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witV2SemL2 witV2Ro
    let Γpre := sfV2IndPreEnv witV2Ro sfBotCodeSpec (sfV2IndL1L2Base witV2Ro)
    let budFalse := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let ocFalse := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx
    let budPBool := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty witPBoolDecl
      (fun _ => True)
    let ocPBool := fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct witPBoolDecl) I np ni nf nrecs curIdx
    sfTcSoundBudgetC 0 * (128 + 1) = 3354 ∧
    sfTcNonRecDepth + kBudget 0 128 6 0 ≤ sfTcSoundBudgetC 0 * (128 + 1) ∧
    Γpre "lk_sf_v2_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
      (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
      (0#64, 0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0x50000#64, ()) mErr0
      (fun (r, ()) m' => (r = 13#32 ∧ cell (t := i32) 0x50000#64 13#32 m') ∧
        WFStd3CastB (fun k => k ≤ 8) budFalse budFalse
          (canonFalseDecl.addInduct Spec.VEnv.empty) ocFalse ∧
        ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budFalse
          (canonFalseDecl.addInduct Spec.VEnv.empty) ocFalse 0 (fun _ => 0) [] t
          (.const stdFalseName []))
      (fun _ _ _ _ => False) ∧
    TrEnvCastB (fun k => k ≤ 8) budFalse budFalse
      (canonFalseDecl.addInduct Spec.VEnv.empty) ocFalse witFalseEnvA ∧
    TrEnvCastB (fun k => k ≤ 8) budPBool budPBool
      (witPBoolDecl.addInduct Spec.VEnv.empty) ocPBool witPBoolEnvB ∧
    (∀ H : SemHierarchy (fun k => k ≤ 8),
      ∃ M' : ConstInterp H,
        EnvModel H budFalse (canonFalseDecl.addInduct Spec.VEnv.empty) M' ∧
        HasAllStdHooks H (canonFalseDecl.addInduct Spec.VEnv.empty) M') ∧
    (∃ rv : LkRecursorVal,
      witFalseEnvC.find? (vNameToLkName canonFalseDecl.types[0].name.mkRec) =
        some (.recInfo rv) ∧
      rv.rules = [] ∧ rv.k = false ∧
      HasTypeCastB (fun k => k ≤ 8) budFalse
        (canonFalseDecl.addInduct Spec.VEnv.empty) ocFalse 0 (fun _ => 0) []
        (.const canonFalseDecl.types[0].name.mkRec [.zero])
        ((canonFalseDecl.recTypeExpr 0 canonFalseDecl.types[0]).instL [.zero])) ∧
    ¬ v2PolyEtaBoxDecl.CanLargeElim := by
  let mErr0 : Mem 64 := ([0, 0, 0, 0] : List UInt8).At 0x50000#64
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by
    rw [Nat.zero_add, Nat.mul_one]; exact Nat.le_refl _
  have hStg := sfV2IndCanonΓ_has_ad_add_inductive_and_stages witV2Deps witV2Api witV2_l2Sub
    witV2Ro hL1Le hB128
  have hCell0 : (cell (t := i32) 0x50000#64 0#32 ⋆ Std.ExtHashMap.emp) mErr0 := by
    rw [Std.ExtHashMap.sep_emp]; rfl
  have hExec0 : v2AdAddInductiveSpec (sfV2IndPreEnv witV2Ro sfBotCodeSpec (sfV2IndL1L2Base witV2Ro))
      (0#64, 0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64, 0x50000#64, ()) mErr0
      (fun (r, ()) m' => r = 13#32 ∧ cell (t := i32) 0x50000#64 13#32 m')
      (fun _ _ _ _ => False) := by
    dsimp only [v2AdAddInductiveSpec]
    rw [ite_eq_left (Or.inl rfl)]
    dsimp only [v2AdRetErr]
    rw [ite_eq_left (by decide : (0x50000#64 : BitVec 64) ≠ 0#64)]
    exact ⟨0#32, Std.ExtHashMap.emp, hCell0,
      fun m' hm' => ⟨rfl, by rw [Std.ExtHashMap.sep_emp] at hm'; exact hm'⟩⟩
  have hCons := lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8
    (X := fun _ _ _ _ => False) witV2Deps witV2Api
    witV2_l2Sub witV2Ro hL1Le hB128
    (WFStd3CastB.empty (InBound := fun k => k ≤ 8) (budSub := VBudget.empty) (bud := VBudget.empty)
      rfl (fun _ _ h => h)) witFalse_wfb7 witFalse_std witFalse_const hExec0
  have hRegA := witFalse_regimeA_sound
  have hRegB := witPBool_regimeB_sound
  have hRegC := witFalse_regimeC_sound
  exact ⟨by rw [sfTcSoundBudgetC_zero], sfTcSound_steps_le_C 0 128 6 (by decide),
    hStg.2.1 (14#32, ()) ∅ (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False)
      ⟨by decide, rfl⟩,
    hCons, hRegA.2.2.1, hRegB.2.2.1,
    fun H => let ⟨M', h1, _, h3, _, _⟩ := hRegC.2.2.1 H; ⟨M', h1, h3⟩,
    hRegC.2.2.2,
    v2Ind_obstruct_polyEtaBox_vs_canLargeElim.2⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2SimpleIndSound_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witV2L2Mod
#assert_std3 witV2Ro
#assert_std3 witV2SemAt
#assert_std3 witV2SemL2
#assert_std3 witFalseLkIt
#assert_std3 witFalseEnvA
#assert_std3 witFalseEnvC
#assert_std3 witPBoolDecl
#assert_std3 witPBoolLkIt
#assert_std3 witPBoolEnvB
#assert_std3 nv_univV2SimpleIndSound_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
