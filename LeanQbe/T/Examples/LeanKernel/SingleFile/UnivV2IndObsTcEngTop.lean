/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Walk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 5: 10-Inductive Instantiation & `0`-Hyp Arch-Free Master
  Witness (`SingleFile/UnivV2IndObsTcEngTop`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **Additional Concrete Inductive Fixtures (`v2IndTcEngMyNatLkIt`, `v2IndTcEngMyListLkIt`,
   `v2IndTcEngOrLkIt`, `v2IndTcEngMyProdLkIt`):**
   non-hook-shadowing `MyNat : Type` and `MyList.{u} : Type u → Type u` (for Stage-3
   non-inductive TC-engine instantiation avoiding `v2TcKernelHookRoots`), plus
   `Or : Prop → Prop → Prop` (small-elim disjunctive `Prop`) and
   `MyProd.{u, v} : Type u → Type v → Type (max u v)` (2-universe polymorphic structure with
   eta + large elim), complementing `Nat`, `False`, `True`, `PUnit.{u}`, `And`, `List.{u}`,
   `Option.{u}`, and indexed polymorphic K-like `MyEq.{u}`!
2. **`v2IndTcEng_stage3_envAndTc_of_empty` (`0` TC hyps!):**
   single-shot Stage-3 temporary non-inductive environment lift (`v2IndTcEng_stage3_envOk`) +
   ALL 4 compiled Stage-3 TC wrappers (`v2IndTcEngS3TcSound`) on `sfV2IndCanonPreEnv`!
3. **`v2IndObsTcEng_archFree_zero_hyp_witness`** (`raw & whnf isForall = false`, compile-time
   `MetaM`-verified with every whnf conjunct non-trivial!):
   certifies with **ZERO hypotheses** on real compiled
   `sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro`:
   - **0-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type`** (`v2IndTcEngWireSt0Ready →
     v2Stage1CheckOkCastB ∧ V2IndObsWireSt1`) across ALL 10 inductives including `Nat` and
     `List.{u}` (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`,
     `MyProd.{u, v}`, `MyEq.{u}`),
   - **0-TC-hyp Stage-3 temporary non-inductive env + ALL 4 compiled Stage-3 TC wrappers**
     (`lk_v2_ind_tc_check`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_tc_infer`,
     `lk_v2_ind_tc_ensure_sort`) across ALL 10 non-hook-shadowing shapes (`MyNat`, `False`,
     `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`),
   - **Law 1 (empty-cache initialization) of `v2IndTcEngTdOkFresh`** (with all `5/6` verbatim
     laws 1, 2, 4, 5, 6 + strengthened Law 3' proved unconditionally in
     `v2IndTcEng_s3TdOkFresh_props`),
   - **Both machine-verified obstruction certificates** (`v2IndTcEng_gap1_poisoned_c0_obstruction`
     and `v2IndTcEng_gap2_law3_lit_obstruction`)!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsTcEngTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop

open LeanQbe.T LeanQbe.T.Native
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Spec Env.Decl Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL2Api FullWpL3Plain
open UnivDeclStepTotalSafeWitnessBase (witRt)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivGEnvIndBase (gEnvIndState_empty)
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2IndObsStage1 (v2Stage1CheckOkCastB)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll sfV2IndCanonPreEnv sfCanonΓ1bPlain_postMono
  v2Obs_func_wpRoInd_all sfBotCodeSpec_mono sfBotCodeSpec_all v2Obs_envXFree_to_xMono)
open UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase (V2IndObsWireSt1)
open UnivV2IndObsStage12Witness (witObsSemAt witObsSemL2)
open UnivV2SimpleIndSoundWitness (witV2Ro witV2L2Mod)
open UnivV2IndObsSemCloseTop (v2IndSemListLkIt)
open UnivV2IndObsPolyPropTop (v2PolyPropFalseLkIt v2PolyPropTrueLkIt v2PolyPropAndLkIt
  v2PolyPropOptionLkIt v2PolyPropPUnitLkIt v2PolyPropMyEqLkIt)
open UnivV2TcTriadCloseInv (tcBound8Expr v2TcKernelHookRoots vNameRootStr)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2IndObsTcEngCore (v2IndTcEngEnvOk)
open UnivV2IndObsTcEngEnv (v2IndTcEng_empty_envOk v2IndTcEng_stage3_envOk)
open UnivV2IndObsTcEngStage1 (v2IndTcEngWireSt0Ready v2IndTcEng_gap1_poisoned_c0_obstruction)
open UnivV2IndObsTcEngS1Walk (v2IndTcEng_stage1_check_type_discharged)
open UnivV2IndObsTcEngStage3TdOk (v2IndTcEngTdOkFresh v2IndTcEng_s3TdOkFresh_props
  v2IndTcEng_gap2_law3_lit_obstruction)
open UnivV2IndObsTcEngStage3 (v2IndTcEngS3TcSound v2IndTcEng_s3TcSound_discharged)

attribute [local irreducible] sfCanonΓL1 sfCanonΓ2Plain sfV2IndCanonPreEnv lkSfAccHookMod

/-! ## 1. Additional Concrete Inductive Fixtures (`MyNat`, `MyList.{u}`, `Or`, `MyProd.{u, v}`) -/

public section

/-- Non-hook-shadowing `Nat`-shaped inductive `MyNat : Type` (0 params, 2 ctors `zero`/`succ`),
for Stage-3 non-inductive TC-engine instantiation avoiding `v2TcKernelHookRoots` (`"Nat"`). -/
@[expose] def v2IndTcEngMyNatLkIt : LkInductiveType :=
  let nm := lkStrName1 "MyNat"
  { name := nm
  , type := .sort (.succ .zero)
  , ctors :=
      [ { name := .str nm "zero".toUTF8.toList, type := .const nm [] }
      , { name := .str nm "succ".toUTF8.toList
        , type := .forallE (lkStrName1 "n") (.const nm []) (.const nm []) .default } ]
  , isImpredicative := false, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Non-hook-shadowing `List`-shaped polymorphic inductive `MyList.{u} : Type u → Type u`
(1 param, 2 ctors `nil`/`cons`), for Stage-3 non-inductive TC-engine instantiation avoiding
`v2TcKernelHookRoots` (`"List"`). -/
@[expose] def v2IndTcEngMyListLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let typeU := LkExpr.sort (.succ lu)
  let nm := lkStrName1 "MyList"
  let listC := LkExpr.const nm [lu]
  let nilTy := LkExpr.forallE (lkStrName1 "α") typeU (LkExpr.app listC (.bvar 0)) .implicit
  let consTy :=
    LkExpr.forallE (lkStrName1 "α") typeU
      (LkExpr.forallE (lkStrName1 "hd") (.bvar 0)
        (LkExpr.forallE (lkStrName1 "tl") (LkExpr.app listC (.bvar 1))
          (LkExpr.app listC (.bvar 2)) .default) .default) .implicit
  { name := nm
  , type := LkExpr.forallE (lkStrName1 "α") typeU typeU .default
  , ctors :=
      [ { name := .str nm "nil".toUTF8.toList, type := nilTy }
      , { name := .str nm "cons".toUTF8.toList, type := consTy } ]
  , isImpredicative := false, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Impredicative disjunctive `Prop` inductive `Or : Prop → Prop → Prop` (2 params, 2 ctors
`Or.inl`/`Or.inr`, small elim). -/
@[expose] def v2IndTcEngOrLkIt : LkInductiveType :=
  let nm := lkStrName1 "Or"
  let prop := LkExpr.sort .zero
  let orAB := LkExpr.app (LkExpr.app (.const nm []) (.bvar 2)) (.bvar 1)
  let inlTy :=
    LkExpr.forallE (lkStrName1 "a") prop
      (LkExpr.forallE (lkStrName1 "b") prop
        (LkExpr.forallE (lkStrName1 "h") (.bvar 1) orAB .default) .default) .default
  let inrTy :=
    LkExpr.forallE (lkStrName1 "a") prop
      (LkExpr.forallE (lkStrName1 "b") prop
        (LkExpr.forallE (lkStrName1 "h") (.bvar 0) orAB .default) .default) .default
  { name := nm
  , type := LkExpr.forallE (lkStrName1 "a") prop
      (LkExpr.forallE (lkStrName1 "b") prop prop .default) .default
  , ctors := [{ name := .str nm "inl".toUTF8.toList, type := inlTy },
              { name := .str nm "inr".toUTF8.toList, type := inrTy }]
  , isImpredicative := true, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := false }

/-- Two-universe polymorphic structure `MyProd.{u, v} : Type u → Type v → Type (max u v)`
(2 universe params, 2 type params, 1 ctor `MyProd.mk`, eta + large elim). -/
@[expose] def v2IndTcEngMyProdLkIt : LkInductiveType :=
  let u := lkStrName1 "u"; let v := lkStrName1 "v"
  let lu := LkLevel.param u; let lv := LkLevel.param v
  let nm := lkStrName1 "MyProd"
  let typeU := LkExpr.sort (.succ lu)
  let typeV := LkExpr.sort (.succ lv)
  let typeUV := LkExpr.sort (.succ (.max lu lv))
  let prodAB := LkExpr.app (LkExpr.app (.const nm [lu, lv]) (.bvar 3)) (.bvar 2)
  let mkTy :=
    LkExpr.forallE (lkStrName1 "α") typeU
      (LkExpr.forallE (lkStrName1 "β") typeV
        (LkExpr.forallE (lkStrName1 "fst") (.bvar 1)
          (LkExpr.forallE (lkStrName1 "snd") (.bvar 1) prodAB .default) .default)
        .default) .default
  { name := nm
  , type := LkExpr.forallE (lkStrName1 "α") typeU
      (LkExpr.forallE (lkStrName1 "β") typeV typeUV .default) .default
  , ctors := [{ name := .str nm "mk".toUTF8.toList, type := mkTy }]
  , isImpredicative := false, isK := false, hasProjections := true, hasEta := true
  , hasLargeElim := true }

/-- **Single-Shot Empty-Env Stage-3 Lift + All-4 Compiled TC Wrappers
(`v2IndTcEng_stage3_envAndTc_of_empty`, `0` TC hyps!):**
lifts empty `(VBudget.empty, Spec.VEnv.empty, {})` directly to Stage-3's temporary non-inductive
environment `(budInd, envInd, lkenvTmp)` AND discharges ALL 4 compiled Stage-3 TC wrappers
(`v2IndTcEngS3TcSound`) on `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2IndTcEng_stage3_envAndTc_of_empty
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {isKB hasLEB : Bool}
    (hNoShInd :
      (match vNameRootStr (lkNameToVName lkIt.name) with
       | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
      lkNameToVName lkIt.name ≠ vNameQuot ∧ lkNameToVName lkIt.name ≠ vNameQuotMk ∧
      lkNameToVName lkIt.name ≠ vNameQuotLift ∧ lkNameToVName lkIt.name ≠ vNameQuotInd)
    (hLpsNd : lps.Nodup)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps lkIt
      params indices resLvl (v2Obs_okInd1 lps))
    (hTrIt : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hB8It : tcBound8Expr lkIt.type = true ∧ lkExprLC lkIt.type ∧ v2ObsExprNoLet lkIt.type = true)
    (hRes8 : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps)
    let envInd := vd0.addIndTypes Spec.VEnv.empty
    let lkenvTmp := ({} : LkEnv).setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
    v2IndTcEngEnvOk budInd envInd lkenvTmp ∧
    v2IndTcEngS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool budInd envInd lkenvTmp lps := by
  intro vIt0 vd0 budInd envInd lkenvTmp
  have hEnv3 : v2IndTcEngEnvOk budInd envInd lkenvTmp :=
    v2IndTcEng_stage3_envOk v2IndTcEng_empty_envOk
      (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
      (fun _ _ => rfl) hNoShInd hLpsNd h1 hTrIt hB8It hRes8
  exact ⟨hEnv3,
    v2IndTcEng_s3TcSound_discharged deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv3⟩

end

/-! ## 2. Private Witness Scaffold & Concrete 10-Inductive Helpers -/

private theorem top_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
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

private theorem top_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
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

private theorem top_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem top_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (top_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem top_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := top_semAt_mono
  hbmono := top_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem top_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem top_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [top_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact top_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem top_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem top_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) top_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) top_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [top_wit_l2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, top_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => top_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      top_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := top_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := top_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := top_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := top_semAt_xMono Γ₀ hX _

private theorem top_wit_semAt_postMono (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₁ k)
  | 0 => fun _ _ _ _ _ _ _ _ hImp ⟨hs, hn, h0⟩ => ⟨hs, hn, h _ _ _ _ _ _ _ _ hImp h0⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hImp h0 => by
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (top_wit_semAt_postMono Γ₁ h k _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ _ hwp⟩

private theorem top_wit_semM (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    v2ObsEnvPostMono (witObsSemL2 Γ₁) :=
  top_wit_semAt_postMono Γ₁ h _

private theorem top_wit_semAt_fn_body (Γ₀ : Env) :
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
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := top_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem top_wit_semA (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) : v2ObsEnvAll (witObsSemL2 Γ₀) := by
  have hnd : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.2
  have hPm : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k) := top_wit_semAt_postMono Γ₀ hM
  have go : ∀ k, v2ObsEnvAll (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
    | succ k ih =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
      · obtain ⟨_, _, f0, hf0, hnm0, ha0, hb0, _⟩ :=
          top_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
        subst hnm0; subst ha0; subst hb0
        refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
        refine v2Obs_func_wpRoInd_all (ι := ι) (lkSfTcEngine_fns_wf f0 hf0)
          (hPm k) (top_semAt_xMono Γ₀ hX k) ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
        obtain ⟨ji, hji, fi, hfi, hnmi, _, _, hwpi⟩ :=
          top_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
        have hfeq : fi = f0 := top_fn_unique hnd hfi hf0 hnmi; subst hfeq
        exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (top_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
      · refine Or.inl (ih fun i => ?_)
        rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
        · exact h1
        · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))
  intro ι hne nm as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  exact go (sfTcSoundBudgetC 0 * (128 + 1)) hAll

private theorem top_monoSemAt : ∀ {k'}, k' ≤ sfTcSoundBudgetC 0 * (128 + 1) →
    ∀ g a b xs m P Q E,
      witObsSemAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      witObsSemAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E := fun {k'} _ g a b xs m P Q E h hImp =>
  top_wit_semAt_postMono _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod RoState.empty) k'
    g a b xs m P Q E hImp h

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp Arch-Free Master Witness (ALL 10 Inductives!) -/

public section

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis Arch-Free TC-Engine Master Witness
(`v2IndObsTcEng_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf conjunct
non-trivial!):**
certifies with **ZERO hypotheses** on real compiled
`Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro`:
1. **0-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type`** (`v2IndTcEngWireSt0Ready →
   v2Stage1CheckOkCastB ∧ V2IndObsWireSt1`) across ALL 10 inductives:
   `Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`, `MyProd.{u, v}`,
   AND indexed polymorphic K-like `MyEq.{u}`!
2. **0-TC-hyp Stage-3 temporary non-inductive env + ALL 4 compiled Stage-3 TC wrappers**
   (`lk_v2_ind_tc_check`, `lk_v2_ind_tc_is_def_eq`, `lk_v2_ind_tc_infer`,
   `lk_v2_ind_tc_ensure_sort`) across ALL 10 non-hook-shadowing inductive shapes
   (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`,
   `MyProd.{u, v}`, `MyEq.{u}`; using `MyNat`/`MyList` in Stage 3 because literal `"Nat"` and
   `"List"` belong to `v2TcKernelHookRoots` of MR 207 Part 2's non-inductive TC engine)!
3. **Law 1 (empty-cache initialization) of `v2IndTcEngTdOkFresh`** (with all `5/6` verbatim
   laws 1, 2, 4, 5, 6 + strengthened Law 3' proved unconditionally in
   `v2IndTcEng_s3TdOkFresh_props`)!
4. **Both machine-verified obstruction certificates** (`v2IndTcEng_gap1_poisoned_c0_obstruction`
   and `v2IndTcEng_gap2_law3_lit_obstruction`)! -/
theorem v2IndObsTcEng_archFree_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    let s1ZeroHyp := fun (lps : List LkName) (lkIt : LkInductiveType) =>
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        v2IndTcEngWireSt0Ready VBudget.empty Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt
          m0 →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False)
    let s3ZeroHyp := fun (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (isKB hasLEB : Bool) =>
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let budInd := addIndTypesBudget VBudget.empty vd0 (v2Obs_okInd1 lps)
      let envInd := vd0.addIndTypes Spec.VEnv.empty
      let lkenvTmp := ({} : LkEnv).setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      v2IndTcEngEnvOk budInd envInd lkenvTmp ∧
      v2IndTcEngS3TcSound lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro witRt 0#64
        budInd envInd lkenvTmp lps
    -- 1. 0-TC-hyp full compiled Stage-1 `lk_v2_ind_check_type` on ALL 10 inductives:
    (s1ZeroHyp [] v2ObsNatLkIt ∧ s1ZeroHyp [] v2PolyPropFalseLkIt ∧
      s1ZeroHyp [] v2PolyPropTrueLkIt ∧ s1ZeroHyp [uNm] v2PolyPropPUnitLkIt ∧
      s1ZeroHyp [] v2PolyPropAndLkIt ∧ s1ZeroHyp [] v2IndTcEngOrLkIt ∧
      s1ZeroHyp [uNm] v2IndSemListLkIt ∧ s1ZeroHyp [uNm] v2PolyPropOptionLkIt ∧
      s1ZeroHyp [uNm, vNm] v2IndTcEngMyProdLkIt ∧ s1ZeroHyp [uNm] v2PolyPropMyEqLkIt) ∧
    -- 2. 0-TC-hyp Stage-3 temporary env + ALL 4 compiled Stage-3 TC wrappers on ALL 10 shapes:
    (s3ZeroHyp [] v2IndTcEngMyNatLkIt [] [] (.succ .zero) false true ∧
      s3ZeroHyp [] v2PolyPropFalseLkIt [] [] .zero false true ∧
      s3ZeroHyp [] v2PolyPropTrueLkIt [] [] .zero true true ∧
      s3ZeroHyp [uNm] v2PolyPropPUnitLkIt [] [] (.param 0) false true ∧
      s3ZeroHyp [] v2PolyPropAndLkIt [.sort .zero, .sort .zero] [] .zero false false ∧
      s3ZeroHyp [] v2IndTcEngOrLkIt [.sort .zero, .sort .zero] [] .zero false false ∧
      s3ZeroHyp [uNm] v2IndTcEngMyListLkIt [.sort (.succ (.param 0))] [] (.succ (.param 0)) false
        true ∧
      s3ZeroHyp [uNm] v2PolyPropOptionLkIt [.sort (.succ (.param 0))] [] (.succ (.param 0)) false
        true ∧
      s3ZeroHyp [uNm, vNm] v2IndTcEngMyProdLkIt
        [.sort (.succ (.param 0)), .sort (.succ (.param 1))] []
        (.succ (.max (.param 0) (.param 1))) false true ∧
      s3ZeroHyp [uNm] v2PolyPropMyEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero true true) ∧
    -- 3. Law 1 (empty-cache init) of `v2IndTcEngTdOkFresh` (all 5/6 verbatim laws
    --    1, 2, 4, 5, 6 + strengthened Law 3' proved in `v2IndTcEng_s3TdOkFresh_props`):
    (∀ (lps : List LkName) (budInd : VBudget) (envInd : Spec.VEnv) (lkenvTmp : LkEnv),
      (∀ pfxNm ngIdx H1 ed1 lctxN1 td1,
        (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
        (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
        (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
        (∀ s ∈ td1.s1.slots, s.st = 0#64) →
        v2IndTcEngTdOkFresh budInd envInd lkenvTmp lps pfxNm ngIdx H1 ed1 lctxN1 td1)) ∧
    -- 4. Machine-verified Gap-1 & Gap-2 obstruction certificates:
    (∀ (eV ty0 : VExpr),
      TrExprS Spec.VEnv.empty ({} : LkEnv) [] .empty
        (.forallE (.str .anonymous [120]) (.const (.num .anonymous 999) []) (.sort .zero) .default)
        eV →
      HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] eV ty0 → False) ∧
    (lkExprLC (.lit (.natVal 0)) ∧ tcNoLitProjMData (.lit (.natVal 0)) = false) := by
  have hS1 : ∀ (lps : List LkName) {lkIt : LkInductiveType},
      tcBound8Expr lkIt.type = true →
      (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
        LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty lps
          (fun i => us.getD i 0) lkIt.type) →
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        v2IndTcEngWireSt0Ready VBudget.empty Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt
          m0 →
        sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
          "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
          "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False) := fun _ {_} hB8 hLB {_ _ _} hSt0 hQ0 =>
    v2IndTcEng_stage1_check_type_discharged top_wit_deps top_wit_api top_wit_l2Sub witV2Ro
      (fun _ _ _ _ _ _ _ h => h) (by omega) lkSfRtLive_fns_wf
      (top_wit_semM _)
      (top_wit_semA _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
        (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)))
      top_monoSemAt v2IndTcEng_empty_envOk hB8 hLB hSt0 hQ0
  have hS3 := fun {lps lkIt params indices resLvl isKB hasLEB} hNoSh hNd h1 hTr hB8 hRes8 =>
    v2IndTcEng_stage3_envAndTc_of_empty top_wit_deps top_wit_api top_wit_l2Sub witV2Ro witRt 0#64
      (fun _ _ _ _ _ _ _ h => h) (by omega) top_monoSemAt (lps := lps) (lkIt := lkIt)
      (params := params) (indices := indices) (resLvl := resLvl) (isKB := isKB) (hasLEB := hasLEB)
      hNoSh hNd h1 hTr hB8 hRes8
  have hUVNe : lkStrName1 "u" ≠ lkStrName1 "v" := fun h => by
    injection h with _ hs
    exact (of_decide_eq_true (by t_kernel_rfl) : "u".toUTF8.toList ≠ "v".toUTF8.toList) hs
  have hUV : (lkStrName1 "u" == lkStrName1 "v") = false := beq_false_of_ne hUVNe
  have hLkU : lkLookupParamIdx [lkStrName1 "u"] (lkStrName1 "u") = some 0 := by
    simp [lkLookupParamIdx]
  have hLkUV0 : lkLookupParamIdx [lkStrName1 "u", lkStrName1 "v"] (lkStrName1 "u") = some 0 := by
    simp [lkLookupParamIdx]
  have hLkUV1 : lkLookupParamIdx [lkStrName1 "u", lkStrName1 "v"] (lkStrName1 "v") = some 1 := by
    simp [lkLookupParamIdx, hUV]
  have hB8Nat : tcBound8Expr v2ObsNatLkIt.type = true := rfl
  have hB8MyNat : tcBound8Expr v2IndTcEngMyNatLkIt.type = true := rfl
  have hB8False : tcBound8Expr v2PolyPropFalseLkIt.type = true := rfl
  have hB8True : tcBound8Expr v2PolyPropTrueLkIt.type = true := rfl
  have hB8PUnit : tcBound8Expr v2PolyPropPUnitLkIt.type = true := by decide
  have hB8And : tcBound8Expr v2PolyPropAndLkIt.type = true := rfl
  have hB8Or : tcBound8Expr v2IndTcEngOrLkIt.type = true := rfl
  have hB8List : tcBound8Expr v2IndSemListLkIt.type = true := by decide
  have hB8MyList : tcBound8Expr v2IndTcEngMyListLkIt.type = true := by decide
  have hB8Opt : tcBound8Expr v2PolyPropOptionLkIt.type = true := by decide
  have hB8Prod : tcBound8Expr v2IndTcEngMyProdLkIt.type = true := by decide
  have hB8Eq : tcBound8Expr v2PolyPropMyEqLkIt.type = true := by decide
  have hLbNat : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2ObsNatLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbFalse : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropFalseLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbTrue : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropTrueLkIt.type := fun us _ hok u' hu' => by
    subst hok; simp [lkLevelToVLevel] at hu'; subst hu'; decide
  have hLbPUnit : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropPUnitLkIt.type := fun us _ hok u' hu' => by
    have hEq : us = [1] := hok; subst hEq
    simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide
  have hLbAnd : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2PolyPropAndLkIt.type := fun us _ hok => by
    subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel] at hu'; subst hu'; decide)
  have hLbOr : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty []
        (fun i => us.getD i 0) v2IndTcEngOrLkIt.type := fun us _ hok => by
    subst hok; refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel] at hu'; subst hu'; decide)
  have hLbList : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2IndSemListLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hLbOpt : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropOptionLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hLbProd : ∀ us, us.length = 2 → v2Obs_okInd1 [lkStrName1 "u", lkStrName1 "v"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        [lkStrName1 "u", lkStrName1 "v"]
        (fun i => us.getD i 0) v2IndTcEngMyProdLkIt.type := fun us _ hok => by
    have hEq : us = [1, 1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩
    · simp [lkLevelToVLevel, hLkUV0] at hu'; subst hu'; decide
    · simp [lkLevelToVLevel, hLkUV1] at hu'; subst hu'; decide
    · simp [lkLevelToVLevel, hLkUV0, hLkUV1] at hu'; subst hu'; decide
  have hLbEq : ∀ us, us.length = 1 → v2Obs_okInd1 [lkStrName1 "u"] us →
      LkExprLevelsBound (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty [lkStrName1 "u"]
        (fun i => us.getD i 0) v2PolyPropMyEqLkIt.type := fun us _ hok => by
    have hEq : us = [1] := hok; subst hEq
    refine ⟨fun u' hu' => ?_, trivial, trivial, fun u' hu' => ?_⟩ <;>
      (simp [lkLevelToVLevel, hLkU] at hu'; subst hu'; decide)
  have hNd1 : ∀ x : LkName, [x].Nodup := fun _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  have hNd2 : [lkStrName1 "u", lkStrName1 "v"].Nodup :=
    List.nodup_cons.mpr ⟨fun h => hUVNe (List.mem_singleton.mp h), hNd1 _⟩
  have hNoShStr : ∀ (s : String),
      decide (s.toUTF8.toList ∉ v2TcKernelHookRoots) = true →
      decide (s.toUTF8.toList ≠ "Quot".toUTF8.toList) = true →
      (match vNameRootStr (lkNameToVName (lkStrName1 s)) with
       | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuot ∧ lkNameToVName (lkStrName1 s) ≠ vNameQuotMk ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuotLift ∧
      lkNameToVName (lkStrName1 s) ≠ vNameQuotInd := fun s hNotIn hNotQ =>
    ⟨(of_decide_eq_true hNotIn : s.toUTF8.toList ∉ v2TcKernelHookRoots),
      fun h => (of_decide_eq_true hNotQ : s.toUTF8.toList ≠ "Quot".toUTF8.toList) (by injection h),
      fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  refine ⟨⟨hS1 [] hB8Nat hLbNat, hS1 [] hB8False hLbFalse, hS1 [] hB8True hLbTrue,
      hS1 [lkStrName1 "u"] hB8PUnit hLbPUnit, hS1 [] hB8And hLbAnd, hS1 [] hB8Or hLbOr,
      hS1 [lkStrName1 "u"] hB8List hLbList, hS1 [lkStrName1 "u"] hB8Opt hLbOpt,
      hS1 [lkStrName1 "u", lkStrName1 "v"] hB8Prod hLbProd, hS1 [lkStrName1 "u"] hB8Eq hLbEq⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun lps budInd envInd lkenvTmp =>
      (v2IndTcEng_s3TdOkFresh_props (budInd := budInd) (envInd := envInd) (lkenvTmp := lkenvTmp)
        (lps := lps) witRt 0#64).1,
    v2IndTcEng_gap1_poisoned_c0_obstruction.2.2.2.2.2.2.2.2.2,
    ⟨v2IndTcEng_gap2_law3_lit_obstruction.1, v2IndTcEng_gap2_law3_lit_obstruction.2.2⟩⟩
  · -- MyNat (Nat-shaped, non-hook-shadowing)
    have hNS := hNoShStr "MyNat" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8MyNat, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · -- False
    have hNS := hNoShStr "False" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8False, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · -- True
    have hNS := hNoShStr "True" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by subst hok; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort rfl) ⟨hB8True, rfl, rfl⟩ (fun us _ hok => by subst hok; decide)
  · -- PUnit.{u}
    have hNS := hNoShStr "PUnit" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by have hEq : us = [1] := hok; subst hEq; exact ⟨by decide, .nil, .nil⟩⟩
      (.sort (by simp [lkLevelToVLevel, hLkU])) ⟨hB8PUnit, rfl, rfl⟩
      (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · -- And
    have hNS := hNoShStr "And" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        subst hok; refine ⟨by decide, ?_, .nil⟩
        refine .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) ?_
        exact .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl))) ⟨hB8And, rfl, rfl⟩
      (fun us _ hok => by subst hok; decide)
  · -- Or
    have hNS := hNoShStr "Or" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS .nil
      ⟨⟨[], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        subst hok; refine ⟨by decide, ?_, .nil⟩
        refine .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) ?_
        exact .cons (u := .succ .zero) (by decide)
          (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort rfl) (.forallE (.sort rfl) (.sort rfl))) ⟨hB8Or, rfl, rfl⟩
      (fun us _ hok => by subst hok; decide)
  · -- MyList.{u} (List-shaped, non-hook-shadowing)
    have hNS := hNoShStr "MyList" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
        exact .cons (u := .succ (.succ (.param 0))) (by decide)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU])) (.sort (by simp [lkLevelToVLevel, hLkU])))
      ⟨hB8MyList, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · -- Option.{u}
    have hNS := hNoShStr "Option" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, Nat.zero_lt_one, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
        exact .cons (u := .succ (.succ (.param 0))) (by decide)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU])) (.sort (by simp [lkLevelToVLevel, hLkU])))
      ⟨hB8Opt, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)
  · -- MyProd.{u, v}
    have hNS := hNoShStr "MyProd" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS hNd2
      ⟨⟨[1, 1], rfl, rfl⟩, ⟨Nat.zero_lt_two, Nat.one_lt_two⟩, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩,
        fun us _ hok => by
          have hEq : us = [1, 1] := hok; subst hEq; refine ⟨by decide, ?_, .nil⟩
          refine .cons (u := .succ (.succ (.param 0))) (by decide)
            (.sortDF Nat.zero_lt_two Nat.zero_lt_two (VLevel.equiv_refl _) (by decide)) ?_
          exact .cons (u := .succ (.succ (.param 1))) (by decide)
            (.sortDF Nat.one_lt_two Nat.one_lt_two (VLevel.equiv_refl _) (by decide)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkUV0]))
        (.forallE (.sort (by simp [lkLevelToVLevel, hLkUV1]))
          (.sort (by simp [lkLevelToVLevel, hLkUV0, hLkUV1]))))
      ⟨hB8Prod, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1, 1] := hok; subst hEq; decide)
  · -- MyEq.{u}
    have hNS := hNoShStr "MyEq" (by t_kernel_rfl) (by t_kernel_rfl)
    exact hS3 hNS (hNd1 _)
      ⟨⟨[1], rfl, rfl⟩, trivial, rfl, rfl, ⟨hNS.2.1, hNS.2.2.1⟩, fun us _ hok => by
        have hEq : us = [1] := hok; subst hEq; refine ⟨by decide, ?_, ?_⟩
        · refine .cons (u := .succ (.param 0)) (by decide)
            (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by decide)) ?_
          exact .cons (u := .param 0) (by decide)
            (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty)
              (env := Spec.VEnv.empty) (U := 1) (v := fun i => ([1] : List Nat).getD i 0)
              (Γ := [.sort (.param 0)]) (i := 0) (A := .sort (.param 0)) .zero) .nil
        · exact .cons (u := .param 0) (by decide)
            (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty)
              (env := Spec.VEnv.empty) (U := 1) (v := fun i => ([1] : List Nat).getD i 0)
              (Γ := [.bvar 0, .sort (.param 0)]) (i := 1) (A := .sort (.param 0))
              (.succ .zero)) .nil⟩
      (.forallE (.sort (by simp [lkLevelToVLevel, hLkU]))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))))
      ⟨hB8Eq, rfl, rfl⟩ (fun us _ hok => by have hEq : us = [1] := hok; subst hEq; decide)

end

-- Compile-time MetaM guard: raw & whnf isForall = false, every whnf conjunct non-trivial!
#eval show Lean.MetaM Unit from do
  let nm := ``v2IndObsTcEng_archFree_zero_hyp_witness
  let env ← Lean.getEnv
  let some ci := env.find? nm | throwError "missing {nm}"
  if ci.type.isForall then
    throwError "{nm} has raw outer ∀!"
  let wt ← Lean.Meta.whnf ci.type
  if wt.isForall then
    throwError "{nm} has whnf outer ∀!"
  let rec checkConj (e : Lean.Expr) : Lean.MetaM Nat := do
    let e' ← Lean.Meta.whnf e
    if e'.isAppOfArity ``And 2 then
      let n1 ← checkConj (e'.getArg! 0)
      let n2 ← checkConj (e'.getArg! 1)
      return n1 + n2
    else
      if e'.isConstOf ``True || e'.isConstOf ``False then
        throwError "{nm} has trivial conjunct: {e'}"
      return 1
  let n ← checkConj wt
  if n < 20 then
    throwError "{nm} expected >= 20 non-trivial whnf conjuncts, got {n}"
  Lean.logInfo m!"UnivV2IndObsTcEngTop OK: 0-hyp (raw & whnf isForall = false, {n} conjuncts)!"

#assert_std3 v2IndTcEngMyNatLkIt
#assert_std3 v2IndTcEngMyListLkIt
#assert_std3 v2IndTcEngOrLkIt
#assert_std3 v2IndTcEngMyProdLkIt
#assert_std3 v2IndTcEng_stage3_envAndTc_of_empty
#assert_std3 v2IndObsTcEng_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngTop
