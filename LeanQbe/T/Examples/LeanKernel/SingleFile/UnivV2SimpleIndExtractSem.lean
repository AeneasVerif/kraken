/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Per-Valuation `CanLargeElimSem` Model & `Box.{u}` Closure
(`SingleFile/UnivV2SimpleIndExtractSem`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) split-budget
`WFStd3CastB` model preservation, unconditional `Sort 0..8` consistency closure, and `0`-hyp
`v2PolyEtaBoxDecl` (`Box.{u}`) closure!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSem

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMono
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractMonoRel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSemBase

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndExtractSem leaked arch imports: {arch.toList}"

public section

/-! ## 1. Split-Budget `WFStd3CastB` Model & `Sort 0..8` Consistency Closure -/

theorem wfStd3CastB_addInduct_canLargeElimSem_model_exists {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    (hwfbSem : v2InductWFBSem InBound budSub env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped InBound budSub env decl okInd))
    (hstd : RespectsStdHooks (.induct decl)) :
    let budSub' := addInductBudget (InBound := InBound) budSub decl okInd
    let bud' := addInductBudget (InBound := InBound) bud decl okInd
    let env' := decl.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
      DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
      (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx)
    env'.Closed ∧ EnvUsesOnlyDeclared env' ∧
    (∀ {I np ni nf nrecs curIdx}, oc' I np ni nf nrecs curIdx →
      (env'.constants I).isSome = true ∧ (env'.constants I.mkRec).isSome = true) ∧
    ∃ M' : ConstInterp H,
      EnvModel H bud' env' M' ∧
      DefEqSubtermOk H budSub' env' M' ∧
      HasAllStdHooks H env' M' ∧
      DefEqSemHasType H bud' env' M' ∧
      OneCtorProjSem H bud' env' M' oc' := by
  have hsubLE := hwf.sub_le
  obtain ⟨hcl, huses, hdom, M, hM, hsub, hhooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast H hwf
  have hMsub : EnvModel H budSub env M :=
    ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hsubLE.1 ▸ hok),
     fun df us hd hl hok => hM.defeqs_ok df us hd hl (hsubLE.2 df us hok)⟩
  have hDefsub : DefEqSemHasType H budSub env M :=
    fun df us hd hl hok => hDef df us hd hl (hsubLE.2 df us hok)
  have h1cSub : OneCtorProjSem H budSub env M oc :=
    oneCtorProjSem_mono huses h1c hdom (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ h => hsubLE.1 ▸ h)
  have hCasesShort : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ decl.isRec = false) := by
    rcases hElim with h | ⟨hLE, hNR⟩; exact Or.inl h; exact Or.inr ⟨hLE, hNR.1⟩
  have hCasesCl : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true := by
    rcases hCasesShort with h | ⟨hLE, _⟩; exact Or.inl h; exact Or.inr hLE
  have hle := v2InductWFSem_le_addInduct hwfbSem.1 hCasesCl
  have hcl' := v2InductWFSem_closed_addInduct hcl hwfbSem.1 hCasesCl
  have huses' := v2InductWFSem_usesOnlyDeclared_addInduct huses hwfbSem.1 hCasesShort
  have hdom' : ∀ {I np ni nf nrecs curIdx},
      (oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx)) →
      ((decl.addInduct env).constants I).isSome = true ∧
      ((decl.addInduct env).constants I.mkRec).isSome = true := by
    intro I np ni nf nrecs curIdx hOc
    rcases hOc with hOld | hDecl1c | ⟨_, hSem⟩
    · obtain ⟨hI, hR⟩ := hdom hOld
      exact ⟨by cases h0 : env.constants I with
          | none => simp [h0] at hI | some _ => rw [hle.1 _ _ h0]; rfl,
        by cases h0 : env.constants I.mkRec with
          | none => simp [h0] at hR | some _ => rw [hle.1 _ _ h0]; rfl⟩
    · rcases hDecl1c with ⟨it, c, hts, hcs, rfl, _, _, _, _, _, _, _⟩
      obtain ⟨hLInd, _, hLRec⟩ := v2AddInduct_single_lookup hwfbSem.1.2.2.1 hts hcs
      rw [hLInd, hLRec]; exact ⟨rfl, rfl⟩
    · rcases hSem with ⟨it, c, hts, hcs, rfl, _, _, _, _, _, _, _⟩
      obtain ⟨hLInd, _, hLRec⟩ := v2AddInduct_single_lookup hwfbSem.1.2.2.1 hts hcs
      rw [hLInd, hLRec]; exact ⟨rfl, rfl⟩
  have hMindSub := envModel_addInduct_canLargeElimSem hcl huses hMsub hsub hwfbSem hElim
  have hDefSub' := defEqSemHasType_addInduct_canLargeElimSem hcl huses hMsub hsub hDefsub
    hwfbSem hElim
  have hSub' := defEqSubtermOk_addInduct_canLargeElimSem huses hwfbSem hCasesCl hsub
  have hHooks' := hasAllStdHooks_addInduct_canLargeElimSem hhooks hstd
  have h1cSub' : OneCtorProjSem H (addInductBudget (InBound := InBound) budSub decl okInd)
      (decl.addInduct env) (addInductInterp H M decl)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx)) :=
    oneCtorProjSem_addInduct_canLargeElimSem hcl huses hMsub hsub hwfbSem hElim h1cSub hdom
  have hEqC : (addInductBudget (InBound := InBound) budSub decl okInd).okConst =
      (addInductBudget (InBound := InBound) bud decl okInd).okConst := by
    funext c us; simp only [addInductBudget, hsubLE.1]
  have hAgN : ∀ nm vs, (env.constants nm).isNone = false →
      (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hn =>
    addInductInterp_old fun hm => by rw [hwfbSem.1.2.2.2.1 nm hm] at hn; cases hn
  have hleC : ∀ nm, (env.constants nm).isSome = true →
      (decl.addInduct env).constants nm = env.constants nm := fun nm hc => by
    cases h0 : env.constants nm with | none => simp [h0] at hc | some ci => exact hle.1 nm ci h0
  have hAgS : ∀ nm vs, (env.constants nm).isSome = true →
      (addInductInterp H M decl).val nm vs = M.val nm vs := fun nm vs hc => by
    cases h0 : env.constants nm with | none => simp [h0] at hc | some _ =>
      exact hAgN nm vs (by simp [h0])
  have hPrefDefeqs : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).defeqs = env.defeqs := by
    have h1 : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (ts.foldl (fun acc it =>
          acc.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) e).defeqs = e.defeqs := by
      intro ts; induction ts with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
    have h2 : ∀ (ts : List VInductType) (e : Spec.VEnv),
        (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
          acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) e).defeqs =
          e.defeqs := by
      intro ts; induction ts with
      | nil => intro _; rfl
      | cons it _ ih =>
        intro e; rw [List.foldl_cons, ih]
        generalize it.ctors = cs; induction cs generalizing e with
        | nil => rfl | cons _ _ ihc => exact ihc _
    have h3 : ∀ (d0 : Nat) (e : Spec.VEnv) (ts : List VInductType),
        (VInductDecl.addRecs.go decl d0 e ts).defeqs = e.defeqs := by
      intro d0 e ts; induction ts generalizing d0 e with
      | nil => rfl | cons _ _ ih => exact ih (d0 + 1) _
    exact (h3 0 _ decl.types).trans ((h2 decl.types _).trans (h1 decl.types env))
  have hBudMemB : ∀ {df : VDefEq} {us : List Nat}, df ∈ decl.allDefEqs →
      (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us →
      (addInductBudget (InBound := InBound) budSub decl okInd).okDefEq df us := by
    intro df us hmem hok
    simp only [VInductDecl.allDefEqs, List.mem_append] at hmem
    dsimp only [addInductBudget] at hok ⊢
    by_cases h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList
    · simpa only [h1, ↓reduceIte] using hok
    · have h2 : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
          df ∈ decl.unitEqDefEq?.toList := by
        rcases hmem with (((h | h) | h) | h) | h
        · exact False.elim (h1 (Or.inl h))
        · exact False.elim (h1 (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      simpa only [h1, h2, ↓reduceIte] using hok
  have hFreshDF := v2InductWFSem_allDefEqs_fresh huses hwfbSem.1 hCasesCl
  have hM' : EnvModel H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
    refine ⟨fun c ci us hc hlen hok => hMindSub.consts_ok c ci us hc hlen (hEqC ▸ hok),
      fun df us hdf hlen hok => ?_⟩
    rcases hdf with hdfOld | hmem
    · rw [hPrefDefeqs] at hdfOld
      have hnf := hFreshDF df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnf
      have hokO : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right (by rintro (h | h); exact hnf.1.1.1.1 h; exact hnf.1.1.1.2 h),
          ite_eq_right (by
            rintro (h | h | h); exact hnf.1.1.2 h; exact hnf.1.2 h; exact hnf.2 h)] at hok
        exact hok
      have hu := huses.2 df hdfOld
      dsimp only
      rw [evalExpr_hasConst_false H _ hu.1 hAgN [], evalExpr_hasConst_false H _ hu.2.1 hAgN [],
        evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact hM.defeqs_ok df us hdfOld hlen hokO
    · exact hMindSub.defeqs_ok df us (Or.inr hmem) hlen (hBudMemB hmem hok)
  have hDef' : DefEqSemHasType H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl) := by
    intro df us hdf hlen hok
    rcases hdf with hdfOld | hmem
    · rw [hPrefDefeqs] at hdfOld
      have hnf := hFreshDF df hdfOld
      simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnf
      have hokO : bud.okDefEq df us := by
        dsimp only [addInductBudget] at hok
        rw [ite_eq_right (by rintro (h | h); exact hnf.1.1.1.1 h; exact hnf.1.1.1.2 h),
          ite_eq_right (by
            rintro (h | h | h); exact hnf.1.1.2 h; exact hnf.1.2 h; exact hnf.2 h)] at hok
        exact hok
      obtain ⟨hsL, hsR⟩ := hDef df us hdfOld hlen hokO
      have hu := huses.2 df hdfOld
      dsimp only; rw [evalExpr_hasConst_false H _ hu.2.2 hAgN []]
      exact ⟨semHasType_congr_env hleC hAgS huses hu.1 hsL,
        semHasType_congr_env hleC hAgS huses hu.2.1 hsR⟩
    · exact hDefSub' df us (Or.inr hmem) hlen (hBudMemB hmem hok)
  have h1c' : OneCtorProjSem H (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (addInductInterp H M decl)
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx)) :=
    oneCtorProjSem_mono huses' h1cSub' hdom' (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ h => hEqC ▸ h)
  exact ⟨hcl', huses', hdom', _, hM', hSub', hHooks', hDef', h1c'⟩

theorem wfStd3CastB_addInduct_canLargeElimSem_consistent {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    (hwfbSem : v2InductWFBSem InBound budSub env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped InBound budSub env decl okInd))
    (hstd : RespectsStdHooks (.induct decl))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound (addInductBudget (InBound := InBound) bud decl okInd)
      (decl.addInduct env) (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx))
      0 (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨hcl', huses', _, M', hM', _, hHooks', hDef', h1c'⟩ :=
    wfStd3CastB_addInduct_canLargeElimSem_model_exists H hwf hwfbSem hElim hstd
  have hCasesCl : (decl.largeElim = true ↔ decl.CanLargeElim) ∨ decl.largeElim = true := by
    rcases hElim with h | ⟨hLE, _⟩; exact Or.inl h; exact Or.inr hLE
  have hle := v2InductWFSem_le_addInduct hwfbSem.1 hCasesCl
  have hFalse' : (decl.addInduct env).constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    hle.1 _ _ hFalse
  have hCanF : HasCanonicalFalse H M' stdFalseName := hHooks'.2.2.2.2 (by rw [hFalse']; rfl)
  rintro ⟨t, ht⟩
  have hS := ht.sound hcl' huses' hM' hDef' h1c'
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil
  have hMem : H.mem (evalExpr H M' (fun _ => 0) [] t) (H.car (M'.val stdFalseName [])) :=
    hS.2.1.sEq_mem_left hS.2.2.1
  rw [hCanF, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hMem
  exact H.not_mem_empty _ hMem

theorem wfStd3CastB_addInduct_canLargeElimSem_consistent_sort8 {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hwfbSem : v2InductWFBSem (fun k => k ≤ 8) budSub env decl okInd)
    (hElim : (decl.largeElim = true ↔ decl.CanLargeElim) ∨
      (decl.largeElim = true ∧ v2NonRecEnvTyped (fun k => k ≤ 8) budSub env decl okInd))
    (hstd : RespectsStdHooks (.induct decl))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t,
      HasTypeCastB (fun k => k ≤ 8) (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd)
      (decl.addInduct env) (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx ∨
        (¬ decl.CanLargeElim ∧ v2DeclOneCtorFieldSem decl I np ni nf nrecs curIdx))
      0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3CastB_addInduct_canLargeElimSem_consistent boundedHierarchy8 hwf hwfbSem hElim hstd hFalse

/-! ## 2. Unconditional `0`-Hyp `Box.{u}` (`v2PolyEtaBoxDecl`) Closure -/

theorem v2CanLargeElimSem_polyEtaBox : v2CanLargeElimSem v2PolyEtaBoxDecl := by
  intro v hv
  simp only [v2PolyEtaBoxDecl, VLevel.eval] at hv ⊢
  intro i hi; simp only [List.length_singleton] at hi
  have hi0 : i = 0 := by omega
  subst hi0; left; exact hv

theorem v2DeclOneCtorFieldSem_polyEtaBox :
    v2DeclOneCtorFieldSem v2PolyEtaBoxDecl (.str .anonymous "Box".toUTF8.toList) 1 0 1 0 0 := by
  refine ⟨⟨.str .anonymous "Box".toUTF8.toList, [],
    [⟨.str (.str .anonymous "Box".toUTF8.toList) "mk".toUTF8.toList, [.bvar 0], [.param 0], []⟩]⟩,
    ⟨.str (.str .anonymous "Box".toUTF8.toList) "mk".toUTF8.toList, [.bvar 0], [.param 0], []⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_lt_one, rfl, fun v hv => Or.inr hv⟩

private theorem boxFalse_wf : canonFalseDecl.WF Spec.VEnv.empty :=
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

private theorem boxFalse_wfStd3CastB :
    WFStd3CastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True))
      (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True))
      (canonFalseDecl.addInduct Spec.VEnv.empty)
      (fun I np ni nf nrecs curIdx => False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf
        nrecs curIdx) := by
  have hwfb8 : InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty canonFalseDecl
      (fun _ => True) :=
    ⟨boxFalse_wf, fun _ _ _ => ⟨Nat.zero_le 8, .nil,
      fun it hit => by simp [canonFalseDecl] at hit; subst hit; exact .nil,
      fun it hit _ hc => by simp [canonFalseDecl] at hit; subst hit; cases hc⟩⟩
  exact WFStd3CastB.decl (WFStd3CastB.empty rfl fun _ _ h => h)
    (AddDeclCastB.induct hwfb8 (v2Ind_respectsStdHooks_canon (by simp)))

private theorem boxName_ne_str1 (s : String) (h : "Box" ≠ s) :
    VName.str .anonymous "Box".toUTF8.toList ≠ VName.mkStr1 s := by
  intro heq; injection heq with _ hs; exact h (String.toUTF8_toList_inj hs)

private theorem boxCtor_ne_str1 (s : String) :
    VName.str (.str .anonymous "Box".toUTF8.toList) "mk".toUTF8.toList ≠ VName.mkStr1 s := by
  intro heq; cases heq

private theorem boxRec_ne_str1 (s : String) :
    (VName.str .anonymous "Box".toUTF8.toList).mkRec ≠ VName.mkStr1 s := by
  intro heq; cases heq

private theorem boxName_ne_false :
    ∀ nm ∈ v2PolyEtaBoxDecl.allDeclaredNames,
      (canonFalseDecl.addInduct Spec.VEnv.empty).constants nm = none := by
  intro nm hm
  have hNotF : nm ∉ canonFalseDecl.allDeclaredNames := by
    simp only [VInductDecl.allDeclaredNames, v2PolyEtaBoxDecl, canonFalseDecl, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · rintro (h | h); exact boxName_ne_str1 "False" (by decide) h; cases h
    · rintro (h | h)
      · exact boxCtor_ne_str1 "False" h
      · injection h with h1 _; injection h1 with _ hs
        exact absurd (String.toUTF8_toList_inj hs) (by decide)
    · rintro (h | h)
      · exact boxRec_ne_str1 "False" h
      · injection h with h1 _; injection h1 with _ hs
        exact absurd (String.toUTF8_toList_inj hs) (by decide)
  rw [addInduct_lookup_old hNotF]; rfl

theorem v2PolyEtaBoxDecl_wfbSem_over_false :
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let okBox := fun us : List Nat => us.length = 1 ∧ us.getD 0 0 ≤ 7
    v2InductWFBSem (fun k => k ≤ 8) budF envF v2PolyEtaBoxDecl okBox ∧
    v2NonRecEnvTyped (fun k => k ≤ 8) budF envF v2PolyEtaBoxDecl okBox ∧
    RespectsStdHooks (.induct v2PolyEtaBoxDecl) := by
  intro envF budF okBox
  have hnd : v2PolyEtaBoxDecl.allDeclaredNames.Nodup := by
    simp only [VInductDecl.allDeclaredNames, v2PolyEtaBoxDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_, by decide⟩
    intro h; injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
  have hLwf0 : (VLevel.param 0).WF 1 := Nat.zero_lt_one
  have hPW : VTelescopeWF envF 1 [] v2PolyEtaBoxDecl.params :=
    .cons (VEnv.HasType.sort hLwf0) .nil
  have hIW : ∀ it ∈ v2PolyEtaBoxDecl.types,
      VTelescopeWF envF 1 v2PolyEtaBoxDecl.params.reverse it.indices := by
    intro it hit; simp [v2PolyEtaBoxDecl] at hit; subst hit; exact .nil
  have hCFEnv : ∀ it ∈ v2PolyEtaBoxDecl.types, ∀ c ∈ it.ctors,
      VCtorFieldsWF v2PolyEtaBoxDecl envF 0 v2PolyEtaBoxDecl.params.reverse c.fields c.fieldSorts ∧
      VIndexArgsWF envF 1 1 c.fields.length (c.fields.reverse ++ v2PolyEtaBoxDecl.params.reverse)
        [] c.indices it.indices := by
    intro it hit c hc
    simp only [v2PolyEtaBoxDecl, List.mem_singleton] at hit; subst hit
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨.cons hLwf0 (Or.inl fun _ => Nat.le_refl _)
      (VEnv.HasType.bvar VLookup.zero) (Or.inl rfl) .nil, .nil⟩
  have hCW : ∀ it ∈ v2PolyEtaBoxDecl.types, ∀ c ∈ it.ctors,
      VCtorFieldsWF v2PolyEtaBoxDecl (v2PolyEtaBoxDecl.addIndTypes envF) 0
        v2PolyEtaBoxDecl.params.reverse c.fields c.fieldSorts ∧
      (∀ idx ∈ c.indices, v2PolyEtaBoxDecl.hasIndOcc idx = false) ∧
      VIndexArgsWF (v2PolyEtaBoxDecl.addIndTypes envF) 1 1 c.fields.length
        (c.fields.reverse ++ v2PolyEtaBoxDecl.params.reverse) [] c.indices it.indices := by
    intro it hit c hc
    simp only [v2PolyEtaBoxDecl, List.mem_singleton] at hit; subst hit
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨.cons hLwf0 (Or.inl fun _ => Nat.le_refl _)
      (VEnv.HasType.bvar VLookup.zero) (Or.inl rfl) .nil,
      (fun _ h => by cases h), .nil⟩
  have hWF : v2InductWFSem envF v2PolyEtaBoxDecl :=
    ⟨by decide, hLwf0, hnd, boxName_ne_false, hPW, hIW, hCW,
      fun _ => v2CanLargeElimSem_polyEtaBox,
      ⟨(fun h => by cases h), (fun h => by
        have h2 := h.2; simp [v2PolyEtaBoxDecl] at h2)⟩,
      VInductDecl.synthClosed_of_bool (by decide)⟩
  have hOkB : ∀ us, us.length = 1 → okBox us →
      let v := fun i => us.getD i 0
      let budInd := addIndTypesBudget budF v2PolyEtaBoxDecl okBox
      v2PolyEtaBoxDecl.level.eval v ≤ 8 ∧
      VTelescopeWFB (fun k => k ≤ 8) budF envF 1 v [] v2PolyEtaBoxDecl.params ∧
      (∀ it ∈ v2PolyEtaBoxDecl.types,
        VTelescopeWFB (fun k => k ≤ 8) budF envF 1 v v2PolyEtaBoxDecl.params.reverse it.indices) ∧
      (∀ it ∈ v2PolyEtaBoxDecl.types, ∀ c ∈ it.ctors,
        VCtorFieldsWFB (fun k => k ≤ 8) budInd v2PolyEtaBoxDecl (v2PolyEtaBoxDecl.addIndTypes envF)
          v 0 v2PolyEtaBoxDecl.params.reverse c.fields c.fieldSorts ∧
        VIndexArgsWFB (fun k =>
          k ≤ 8) budInd (v2PolyEtaBoxDecl.addIndTypes envF) 1 1 c.fields.length
          v (c.fields.reverse ++ v2PolyEtaBoxDecl.params.reverse) [] c.indices it.indices) := by
    intro us _ hok v budInd
    have h0 : v 0 ≤ 7 := hok.2
    refine ⟨by simp [v2PolyEtaBoxDecl, VLevel.eval]; omega,
      .cons (by simp [VLevel.eval]; omega)
        (IsDefEqB.sortDF hLwf0 hLwf0 (fun _ => rfl) (by simp [VLevel.eval]; omega)) .nil,
      fun it hit => by simp [v2PolyEtaBoxDecl] at hit; subst hit; exact .nil,
      fun it hit c hc => ?_⟩
    simp only [v2PolyEtaBoxDecl, List.mem_singleton] at hit; subst hit
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨.cons hLwf0 (Or.inl fun _ => Nat.le_refl _) (by simp [VLevel.eval]; omega)
      (IsDefEqB.bvar VLookup.zero) (Or.inl rfl) .nil, .nil⟩
  have hNR : v2NonRecEnvTyped (fun k => k ≤ 8) budF envF v2PolyEtaBoxDecl okBox := by
    refine ⟨rfl, hCFEnv, fun us _ hok it hit c hc => ?_⟩
    have h0 : us.getD 0 0 ≤ 7 := hok.2
    simp only [v2PolyEtaBoxDecl, List.mem_singleton] at hit; subst hit
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨.cons hLwf0 (Or.inl fun _ => Nat.le_refl _)
      (by simp only [VLevel.eval]; dsimp only [List.getD] at h0; omega)
      (IsDefEqB.bvar VLookup.zero) (Or.inl rfl) .nil, .nil⟩
  have hStd : RespectsStdHooks (.induct v2PolyEtaBoxDecl) := by
    apply v2Ind_respectsStdHooks_of_noShadow
    intro nm hHook hIn
    simp only [VInductDecl.allDeclaredNames, v2PolyEtaBoxDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hIn
    simp only [v2StdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hHook
    rcases hIn with rfl | rfl | rfl
    · rcases hHook with h | h | h | h | h | h
      · exact boxName_ne_str1 "Eq" (by decide) h
      · exact boxName_ne_str1 "Iff" (by decide) h
      · exact boxName_ne_str1 "Nonempty" (by decide) h
      · exact boxName_ne_str1 "Quot" (by decide) h
      · cases h
      · exact boxName_ne_str1 "False" (by decide) h
    · rcases hHook with h | h | h | h | h | h
      · exact boxCtor_ne_str1 "Eq" h
      · exact boxCtor_ne_str1 "Iff" h
      · exact boxCtor_ne_str1 "Nonempty" h
      · exact boxCtor_ne_str1 "Quot" h
      · injection h with h1 _; injection h1 with _ hs
        exact absurd (String.toUTF8_toList_inj hs) (by decide)
      · exact boxCtor_ne_str1 "False" h
    · rcases hHook with h | h | h | h | h | h
      · exact boxRec_ne_str1 "Eq" h
      · exact boxRec_ne_str1 "Iff" h
      · exact boxRec_ne_str1 "Nonempty" h
      · exact boxRec_ne_str1 "Quot" h
      · injection h with _ hs; exact absurd (String.toUTF8_toList_inj hs) (by decide)
      · exact boxRec_ne_str1 "False" h
  exact ⟨⟨hWF, hOkB⟩, hNR, hStd⟩

/-- **Unconditional `0`-Hyp `Box.{u}` (`v2PolyEtaBoxDecl`) Model & `Sort 0..8` Consistency
  Closure**:
closes `v2Ind_obstruct_polyEtaBox_vs_canLargeElim` with ZERO hypotheses, proving BOTH full
`SemHierarchy (fun k => k ≤ 8)` model existence (including `OneCtorProjSem` on `Box.mk` field 0!)
AND `Sort 0..8` consistency for `Box.{u}` across ALL `u ≤ 7`! -/
theorem v2PolyEtaBoxDecl_model_and_consistent_zero_hyp :
    let envF := canonFalseDecl.addInduct Spec.VEnv.empty
    let budF := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl
      (fun _ => True)
    let okBox := fun us : List Nat => us.length = 1 ∧ us.getD 0 0 ≤ 7
    let envBox := v2PolyEtaBoxDecl.addInduct envF
    let budBox := addInductBudget (InBound := fun k => k ≤ 8) budF v2PolyEtaBoxDecl okBox
    let ocBox := fun I np ni nf nrecs curIdx =>
      (False ∨ DeclOneCtorField (.induct canonFalseDecl) I np ni nf nrecs curIdx) ∨
      DeclOneCtorField (.induct v2PolyEtaBoxDecl) I np ni nf nrecs curIdx ∨
      (¬ v2PolyEtaBoxDecl.CanLargeElim ∧
        v2DeclOneCtorFieldSem v2PolyEtaBoxDecl I np ni nf nrecs curIdx)
    v2CanLargeElimSem v2PolyEtaBoxDecl ∧
    ¬ v2PolyEtaBoxDecl.CanLargeElim ∧
    envBox.Closed ∧ EnvUsesOnlyDeclared envBox ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budBox envBox M ∧
      DefEqSubtermOk boundedHierarchy8 budBox envBox M ∧
      HasAllStdHooks boundedHierarchy8 envBox M ∧
      DefEqSemHasType boundedHierarchy8 budBox envBox M ∧
      OneCtorProjSem boundedHierarchy8 budBox envBox M ocBox) ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budBox envBox ocBox 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  intro envF budF okBox envBox budBox ocBox
  obtain ⟨hwfbSem, hNR, hStd⟩ := v2PolyEtaBoxDecl_wfbSem_over_false
  have hFalse : envF.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
    have h := (addInduct_const_lookup boxFalse_wf).1 0 (by simp [canonFalseDecl])
    simpa [envF, canonFalseDecl, VInductDecl.indTypeExpr, VExpr.foralls, stdFalseName] using h
  obtain ⟨hcl', huses', _, M, hM, hsub, hhooks, hDef, h1c⟩ :=
    wfStd3CastB_addInduct_canLargeElimSem_model_exists boundedHierarchy8 boxFalse_wfStd3CastB
      hwfbSem (Or.inr ⟨rfl, hNR⟩) hStd
  have hCons := wfStd3CastB_addInduct_canLargeElimSem_consistent_sort8 boxFalse_wfStd3CastB
    hwfbSem (Or.inr ⟨rfl, hNR⟩) hStd hFalse
  exact ⟨v2CanLargeElimSem_polyEtaBox, v2Ind_obstruct_polyEtaBox_vs_canLargeElim.2,
    hcl', huses', ⟨M, hM, hsub, hhooks, hDef, h1c⟩, hCons⟩

end

#assert_std3 wfStd3CastB_addInduct_canLargeElimSem_model_exists
#assert_std3 wfStd3CastB_addInduct_canLargeElimSem_consistent
#assert_std3 wfStd3CastB_addInduct_canLargeElimSem_consistent_sort8
#assert_std3 v2CanLargeElimSem_polyEtaBox
#assert_std3 v2DeclOneCtorFieldSem_polyEtaBox
#assert_std3 v2PolyEtaBoxDecl_wfbSem_over_false
#assert_std3 v2PolyEtaBoxDecl_model_and_consistent_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndExtractSem
