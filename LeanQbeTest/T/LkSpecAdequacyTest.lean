/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
meta import LeanQbe.T.Native.Std3Guard

/-!
# Semantic Adequacy & Non-Vacuity Tests for `Spec/CallSafeAdequacy` (`LkSpecAdequacyTest`)

Leaf test module (`0` ISA imports, `0` `import Lean`, `<= std3`, `0` `sorry`) verifying:
1. Direct W-tree distinctness (`addInductInterp_bool_false_ne_true`) and general `EnvModel`
   distinctness (`evalExpr_bool_false_ne_true`) of `Bool.false` vs `Bool.true`,
2. Concrete rejection of `Eq.{1} Bool Bool.false Bool.true` on BOTH `Cert.envPrelude` and
   `envPreludeFullStd3` (simultaneously containing `Iff`, `Nonempty`, `propext`, `Quot.sound`,
   and `Classical.choice`), both unconditionally bounded (`Sort 0 .. Sort 8`, `0` extra
   hypotheses) and unbounded (`∀ u`, parametric over `H : OmegaInaccessible`),
3. Positive non-vacuity: `Eq.{1} Bool Bool.true Bool.true` IS inhabited in `Cert.envPrelude`
   while `Eq.{1} Bool Bool.false Bool.true` is provably uninhabited,
4. Concrete `Nat` $\omega$-standardness on `Cert.envPrelude` in `boundedHierarchy8`,
5. Concrete `envPreludeExists` extending `envPreludeFullStd3` with canonical `Exists.{u}`:
   simultaneously satisfying `VEnvHasBool`, `VEnvHasNat`, `VEnvHasExists`, `Eq`, and ALL THREE
   `std3` axioms, rejecting `Exists.{1} Nat (fun _ => Eq.{1} Bool Bool.false Bool.true)` while
   inhabiting `Exists.{1} Nat (fun _ => Eq.{1} Bool Bool.true Bool.true)`,
6. End-to-end eliminated-`hadeq` Mode-V `LkWhnfAccelTopSpec` instantiation with `refInterp`,
7. `#assert_std3` guards on EVERY exported theorem and test witness.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkSpecAdequacyTest

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs

/-! ## 1. Direct W-Tree & `EnvModel` Distinctness of `Bool.false ≠ Bool.true` -/

/-- Direct W-tree distinctness (`natVal 0 ≠ natVal 1`) for `vBoolDecl` over `envNat` in
`boundedHierarchy8`. -/
private theorem test_bool_false_ne_true_direct_wtype :
    ∃ M : ConstInterp boundedHierarchy8,
      (addInductInterp boundedHierarchy8 M vBoolDecl).val vNameBoolFalse [] ≠
        (addInductInterp boundedHierarchy8 M vBoolDecl).val vNameBoolTrue [] := by
  have hNatWf : envNat.WFStd3 := nv_nat_wfStd3
  have hUses : EnvUsesOnlyDeclared envNat := by
    have hEqU : EnvUsesOnlyDeclared envEq :=
      envUsesOnlyDeclared_addInduct envUsesOnlyDeclared_empty vEqDecl_wf
    have hQU : EnvUsesOnlyDeclared envQuot := envUsesOnlyDeclared_addQuot nv_quot_precond hEqU
    exact envUsesOnlyDeclared_addInduct hQU vNatDecl_wf
  let _ := hNatWf
  exact ⟨⟨fun _ _ => boundedHierarchy8.empty⟩,
    addInductInterp_bool_false_ne_true hUses vBoolDecl_wf⟩

/-- General `EnvModel` distinctness (`¬ sEq ⟦Bool⟧ false true`, `⟦false⟧ ≠ ⟦true⟧`, and
`⟦Eq.{1} Bool false true⟧ = propFalse`) directly on `Cert.envPrelude` in `boundedHierarchy8`! -/
private theorem test_bool_false_ne_true_in_prelude_model :
    ∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budPrelude8 envPrelude M ∧
      ¬ boundedHierarchy8.sEq (M.val vNameBool [])
          (M.val vNameBoolFalse []) (M.val vNameBoolTrue []) ∧
      evalExpr boundedHierarchy8 M (fun _ => 0) [] (.const vNameBoolFalse []) ≠
        evalExpr boundedHierarchy8 M (fun _ => 0) [] (.const vNameBoolTrue []) ∧
      evalExpr boundedHierarchy8 M (fun _ => 0) [] vEqBoolFalseTrue =
        boundedHierarchy8.propFalse := by
  obtain ⟨_, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists boundedHierarchy8 nv_prelude_wfStd3B8
  have hNe := evalExpr_bool_false_ne_true hM envPrelude_hasBool_bud8 (fun _ => 0) []
  have hEqF := evalExpr_eq_bool_false_true_eq_propFalse hM envPrelude_hasBool_bud8
    (hhooks.1 envPrelude_has_eq).1
  exact ⟨M, hM, hNe.1, hNe.2, hEqF⟩

/-! ## 2. Concrete Rejection of `Eq.{1} Bool Bool.false Bool.true` (Bounded & Unbounded) -/

/-- Unconditional `Sort 0 .. Sort 8` (`<= std3`) and unbounded (`OmegaInaccessible`) rejection of
`Eq.{1} Bool Bool.false Bool.true` on BOTH `Cert.envPrelude` and `envPreludeFullStd3`! -/
private theorem test_eq_bool_false_true_rejected_all (H : OmegaInaccessible) :
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t
      vEqBoolFalseTrue) ∧
    (¬ ∃ t, envPrelude.HasType 0 [] t vEqBoolFalseTrue) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      vEqBoolFalseTrue) ∧
    (¬ ∃ t, envPreludeFullStd3.HasType 0 [] t vEqBoolFalseTrue) :=
  ⟨nv_eq_bool_false_true_rejected_bounded,
   nv_eq_bool_false_true_rejected_unbounded H,
   nv_fullStd3_eq_bool_false_true_rejected_bounded,
   nv_fullStd3_eq_bool_false_true_rejected_unbounded H⟩

/-! ## 3. Positive Non-Vacuity: `Eq Bool true true` Inhabited vs `Eq Bool false true` Empty -/

/-- Pure `VExpr` encoding `@Eq.{1} Bool Bool.true Bool.true`. -/
private def vEqBoolTrueTrue : VExpr :=
  VExpr.apps (.const vNameEq [.succ .zero])
    [.const vNameBool [], .const vNameBoolTrue [], .const vNameBoolTrue []]

private theorem budEq8_lift_to_prelude8 {c : VName} {us : List Nat}
    (hc : vNameRoot c = some "Eq".toUTF8.toList) (hok : budEq8.okConst c us) :
    budPrelude8.okConst c us := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → "Eq" ≠ s → c ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hc] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hNotDecl : ∀ (InBound : Nat → Prop) (bud : VBudget) (decl : VInductDecl)
      (okInd : List Nat → Prop) (rd : String),
      (∀ it ∈ decl.types, vNameRoot it.name = some rd.toUTF8.toList ∧
        ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList) →
      "Eq" ≠ rd → bud.okConst c us →
      (addInductBudget (InBound := InBound) bud decl okInd).okConst c us :=
    fun InBound bud decl okInd rd hrt hne hb => by
    have hAll : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList := by
      intro nm hnm
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
        List.mem_flatMap] at hnm
      rcases hnm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
      · exact (hrt it hit).1
      · exact (hrt it hit).2 ct hct
      · have h1 := (hrt it hit).1
        cases hnm' : it.name with
        | anonymous => rw [hnm'] at h1; cases h1
        | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
        | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
    have hnotmem : c ∉ decl.allDeclaredNames := fun hm => by
      have h0 := hAll c hm; rw [hc] at h0; injection h0 with heq
      exact hne (String.toUTF8_toList_inj heq)
    have h1 : decl.indNames.contains c = false := by
      cases h : decl.indNames.contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_left _
          (List.elem_iff.mp h))))
    have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
      cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_right _
          (List.elem_iff.mp h))))
    have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (decl.types.map fun it => it.name.mkRec).contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hb
  have hQ : budQuot8.okConst c us := by
    simp [budQuot8, hneOf vNameQuot "Quot" rfl (by decide),
      hneOf vNameQuotMk "Quot" rfl (by decide), hneOf vNameQuotInd "Quot" rfl (by decide),
      hneOf vNameQuotLift "Quot" rfl (by decide), hok]
  have hN := hNotDecl (fun k => k ≤ 8) budQuot8 vNatDecl (fun _ => True) "Nat"
    (fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩) (by decide) hQ
  have hB := hNotDecl (fun k => k ≤ 8) budNat8 vBoolDecl (fun _ => True) "Bool"
    (fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩) (by decide) hN
  have hP := hNotDecl (fun k => k ≤ 8) budBool8 vProdDecl okLe6 "Prod"
    (fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide) hB
  have hU := hNotDecl (fun k => k ≤ 8) budProd8 vPUnitDecl okLe6 "PUnit"
    (fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide) hP
  have hF := hNotDecl (fun k => k ≤ 8) budPUnit8 vFalseDecl (fun _ => True) "False"
    (fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun _ hx => nomatch hx⟩) (by decide) hU
  have hT := hNotDecl (fun k => k ≤ 8) budFalse8 vTrueDecl (fun _ => True) "True"
    (fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide) hF
  simp [budPrelude8, budId8, hneOf vNameId "id" rfl (by decide),
    hneOf vNameIdRfl "id_rfl" rfl (by decide)]
  exact hT

/-- Non-vacuity witness: in `Cert.envPrelude` (`budPrelude8`), `Eq.{1} Bool Bool.true Bool.true`
IS genuinely inhabited by `Eq.refl.{1} Bool Bool.true`, while `Eq.{1} Bool Bool.false Bool.true`
is provably uninhabited! -/
private theorem test_nonvacuous_eq_bool_true_true_vs_false_true :
    (∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t vEqBoolTrueTrue) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t
      vEqBoolFalseTrue) := by
  refine ⟨?_, nv_eq_bool_false_true_rejected_bounded⟩
  have hEqLe : envEq.LE envPrelude :=
    VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
      (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                  (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)))))))
  have hReflC : envPrelude.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    hEqLe.1 _ _ nv_quot_precond.2.1
  have hReflOk : budPrelude8.okConst vNameEqRefl [1] :=
    budEq8_lift_to_prelude8 rfl (by
      simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6])
  have hReflTy : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) []
      (.const vNameEqRefl [.succ .zero]) (vEqReflType.instL [.succ .zero]) :=
    .constDF hReflC rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil)
      (by simpa [VLevel.eval] using hReflOk)
  have hBoolTy : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) []
      (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF envPrelude_hasBool_bud8.bool_const rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil envPrelude_hasBool_bud8.ok_bool
  have hTrueTy : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) []
      (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF envPrelude_hasBool_bud8.true_const rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil envPrelude_hasBool_bud8.ok_true
  exact ⟨VExpr.apps (.const vNameEqRefl [.succ .zero])
      [.const vNameBool [], .const vNameBoolTrue []],
    .appDF (.appDF hReflTy hBoolTy) hTrueTy⟩

/-! ## 4. Concrete `Nat` $\omega$-Standardness on `Cert.envPrelude` -/

/-- Concrete $\omega$-standardness witness on `Cert.envPrelude` in `boundedHierarchy8`:
every element of `H.car (M.val vNameNat [])` is setoid-equal to a standard numeral `trNatLit n`! -/
private theorem test_nat_omega_standard_prelude_bounded :
    ∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budPrelude8 envPrelude M ∧
      ∀ x, boundedHierarchy8.mem x (boundedHierarchy8.car (M.val vNameNat [])) →
        ∃ n : Nat,
          boundedHierarchy8.sEq (M.val vNameNat []) x
            (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit n)) := by
  obtain ⟨_, _, M, hM, _, _⟩ := wfStd3B_model_exists boundedHierarchy8 nv_prelude_wfStd3B8
  exact ⟨M, hM, nat_omega_standard_of_envModel hM envPrelude_hasNat_bud8⟩

/-! ## 5. Concrete Full-`std3` + `Exists` Environment Witness (`envPreludeExists`) -/

/-- Extends `envPreludeFullStd3` (which already contains `Eq`, `Quot`, `Nat`, `Bool`, `Prod`,
`PUnit`, `False`, `True`, `Iff`, `Nonempty`, `propext`, `Quot.sound`, and `Classical.choice`)
with canonical Lean 4 `Exists.{u}` (`vExistsDecl`)! -/
private def envPreludeExists : VEnv :=
  vExistsDecl.addInduct envPreludeFullStd3

private def budPreludeExists8 : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8) budPreludeFullStd3_8 vExistsDecl okLe6

private theorem vExistsDecl_roots :
    ∀ nm ∈ vExistsDecl.allDeclaredNames, vNameRoot nm = some "Exists".toUTF8.toList := by
  intro nm hnm
  simp only [VInductDecl.allDeclaredNames, vExistsDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl <;> rfl

private theorem envPreludeFullStd3_const_none_exists (nm : VName)
    (hnm : nm ∈ vExistsDecl.allDeclaredNames) :
    envPreludeFullStd3.constants nm = none := by
  have hk := vExistsDecl_roots nm hnm
  have hneOf : ∀ (c : VName) (s : String),
      vNameRoot c = some s.toUTF8.toList → "Exists" ≠ s → nm ≠ c := fun c s hc hne heq => by
    subst heq; rw [hk] at hc; injection hc with h
    exact hne (String.toUTF8_toList_inj h)
  have hIndNone : ∀ (env : VEnv) (decl : VInductDecl) (rd : String),
      env.constants nm = none →
      (∀ it ∈ decl.types, vNameRoot it.name = some rd.toUTF8.toList ∧
        ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList) →
      "Exists" ≠ rd → (decl.addInduct env).constants nm = none :=
    fun env decl rd h0 hrt hne => by
    rw [addInduct_lookup_old (fun hm => by
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
        List.mem_flatMap] at hm
      have hroot : vNameRoot nm = some rd.toUTF8.toList := by
        rcases hm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
        · exact (hrt it hit).1
        · exact (hrt it hit).2 ct hct
        · have h1 := (hrt it hit).1
          cases hnm' : it.name with
          | anonymous => rw [hnm'] at h1; cases h1
          | str _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
          | num _ _ => simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1
      rw [hk] at hroot; injection hroot with heq
      exact hne (String.toUTF8_toList_inj heq))]
    exact h0
  have hEqNone : envEq.constants nm = none :=
    hIndNone VEnv.empty vEqDecl "Eq" rfl (fun it hit => by
      simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hQNone : envQuot.constants nm = none := by
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw,
      hneOf vNameQuotInd "Quot" rfl (by decide), hneOf vNameQuotLift "Quot" rfl (by decide),
      hneOf vNameQuotMk "Quot" rfl (by decide), hneOf vNameQuot "Quot" rfl (by decide), hEqNone]
  have hNatNone : envNat.constants nm = none :=
    hIndNone envQuot vNatDecl "Nat" hQNone (fun it hit => by
      simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩) (by decide)
  have hBoolNone : envBool.constants nm = none :=
    hIndNone envNat vBoolDecl "Bool" hNatNone (fun it hit => by
      simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl⟩) (by decide)
  have hProdNone : envProd.constants nm = none :=
    hIndNone envBool vProdDecl "Prod" hBoolNone (fun it hit => by
      simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hPUnitNone : envPUnit.constants nm = none :=
    hIndNone envProd vPUnitDecl "PUnit" hProdNone (fun it hit => by
      simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hFalseNone : envFalse.constants nm = none :=
    hIndNone envPUnit vFalseDecl "False" hPUnitNone (fun it hit => by
      simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun _ hx => nomatch hx⟩) (by decide)
  have hTrueNone : envTrue.constants nm = none :=
    hIndNone envFalse vTrueDecl "True" hFalseNone (fun it hit => by
      simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hPrelNone : envPreludeQuotSound.constants nm = none := by
    simp [envPreludeQuotSound, envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw,
      hneOf vNameQuotSound "Quot" rfl (by decide), hneOf vNameIdRfl "id_rfl" rfl (by decide),
      hneOf vNameId "id" rfl (by decide), hTrueNone]
  have hIffNone : envPreludeIff.constants nm = none :=
    hIndNone envPreludeQuotSound canonIffDecl "Iff" hPrelNone (fun it hit => by
      simp only [canonIffDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  have hNeNone : envPreludeNonempty.constants nm = none :=
    hIndNone envPreludeIff canonNonemptyDecl "Nonempty" hIffNone (fun it hit => by
      simp only [canonNonemptyDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
      exact ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl⟩) (by decide)
  simp [envPreludeFullStd3, envPreludePropext, VEnv.addConstRaw,
    hneOf vNameClassicalChoice "Classical" rfl (by decide),
    hneOf vNamePropext "propext" rfl (by decide), hNeNone]

private theorem vExistsDecl_wf : vExistsDecl.WF envPreludeFullStd3 := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := envPreludeFullStd3_const_none_exists
    , params_wf := ?_
    , indices_wf := fun it hit => by
        simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .nil
    , ctors_wf := ?_
    , largeElim_iff := ⟨(fun h => by cases h), (fun h => by
        rcases h with hnz | hall
        · exact False.elim (Nat.lt_irrefl 0 (hnz (fun _ => 0)))
        · rcases hall 0 (by decide) with hz | hmem
          · have h1 := hz (fun _ => 1); simp [VLevel.eval] at h1
          · cases hmem)⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by
        have h2 := h.2; simp [vExistsDecl] at h2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vExistsDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Exists" "Exists" "intro",
      VName.mkStr1_ne_mkStr2 "Exists" "Exists" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · exact .cons (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one)
      (.cons (VEnv.IsDefEq.forallEDF (VEnv.HasType.bvar .zero)
        (VEnv.HasType.sort (l := .zero) trivial)) .nil)
  · intro it hit c hc
    simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
    have hField1 : (vExistsDecl.addIndTypes envPreludeFullStd3).HasType 1
        [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
        (.app (.bvar 1) (.bvar 0)) (.sort .zero) := by
      have hp : (vExistsDecl.addIndTypes envPreludeFullStd3).HasType 1
          [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
          (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) :=
        VEnv.HasType.bvar (.succ .zero)
      exact .appDF hp (VEnv.HasType.bvar .zero)
    exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (VEnv.HasType.bvar (.succ .zero))
      (Or.inl rfl)
      (.cons trivial (Or.inr fun _ => rfl) hField1 (Or.inl rfl) .nil),
      (fun _ h => nomatch h), .nil⟩

private theorem envPreludeExists_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budPreludeExists8 envPreludeExists := by
  have hExWFB : InductWFB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3
      vExistsDecl okLe6 := by
    refine ⟨vExistsDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vExistsDecl, VLevel.eval], ?_,
        fun it hit => by
          simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; exact .nil,
        fun it hit c hc => ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
          (.cons (by
              simp only [VLevel.eval, List.getD_cons_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                and_false, ↓reduceIte]
              have hm : Nat.max u (0 + 1) ≤ 6 := Nat.max_le.mpr ⟨hu, by decide⟩
              omega)
            (.forallEDF (by simp [VLevel.eval]; omega) (by simp [VLevel.eval])
              (.bvar .zero) (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])))
            .nil)
      · simp only [vExistsDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        have hF1 : HasTypeB (fun k => k ≤ 8)
            (addIndTypesBudget budPreludeFullStd3_8 vExistsDecl okLe6)
            (vExistsDecl.addIndTypes envPreludeFullStd3) 1 (fun i => [u].getD i 0)
            [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
            (.app (.bvar 1) (.bvar 0)) (.sort .zero) := by
          have hp : HasTypeB (fun k => k ≤ 8)
              (addIndTypesBudget budPreludeFullStd3_8 vExistsDecl okLe6)
              (vExistsDecl.addIndTypes envPreludeFullStd3) 1 (fun i => [u].getD i 0)
              [.bvar 1, .forallE (.bvar 0) (.sort .zero), .sort (.param 0)]
              (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) :=
            IsDefEqB.bvar (.succ .zero)
          exact .appDF hp (.bvar .zero)
        exact ⟨.cons Nat.zero_lt_one (Or.inr fun _ => rfl) (by simp [VLevel.eval]; omega)
          (.bvar (.succ .zero)) (Or.inl rfl)
          (.cons trivial (Or.inr fun _ => rfl) (by simp [VLevel.eval]) hF1 (Or.inl rfl) .nil),
          .nil⟩
  have hHooks : RespectsStdHooks (.induct vExistsDecl) := by
    have hne : ∀ s, s ≠ "Exists" → ∀ nm ∈ declDeclaredNames (.induct vExistsDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [vExistsDecl_roots nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun hm => False.elim (hne "Eq" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  exact .decl nv_prelude_fullStd3_wfStd3B8 (.induct hExWFB hHooks)

/-- Concrete rejection of `Exists.{1} Nat (fun _ : Nat => Eq.{1} Bool Bool.false Bool.true)` in
`envPreludeExists` (containing `Eq`, `Quot`, `Nat`, `Bool`, `Prod`, `PUnit`, `False`, `True`,
`Iff`, `Nonempty`, `Exists`, AND ALL THREE `std3` axioms `propext`, `Quot.sound`,
`Classical.choice` simultaneously)! -/
private theorem test_exists_nat_false_eq_true_rejected_concrete :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) [] t
      (.app (.app (.const vNameExists [.succ .zero]) (.const vNameNat []))
        (.lam (.const vNameNat []) vEqBoolFalseTrue)) := by
  rintro ⟨t, ht⟩
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ :=
    wfStd3B_model_exists boundedHierarchy8 envPreludeExists_wfStd3B8
  have hExLe : envPreludeFullStd3.LE envPreludeExists := VInductDecl.le_addInduct vExistsDecl_wf
  have hEqIn : (envPreludeExists.constants vNameEq).isSome = true := by
    have hEq0 := envPreludeFullStd3_has_eq
    cases h0 : envPreludeFullStd3.constants vNameEq with
    | none => simp [h0] at hEq0
    | some ci => rw [hExLe.1 _ _ h0]; rfl
  have hNotEx : ∀ c us, vNameRoot c ≠ some "Exists".toUTF8.toList →
      budPreludeFullStd3_8.okConst c us → budPreludeExists8.okConst c us := fun c us hne hok => by
    have hnotmem : c ∉ vExistsDecl.allDeclaredNames := fun hm => hne (vExistsDecl_roots c hm)
    have h1 : vExistsDecl.indNames.contains c = false := by
      cases h : vExistsDecl.indNames.contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_left _
          (List.elem_iff.mp h))))
    have h2 : (vExistsDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
        false := by
      cases h : (vExistsDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_left _ (List.mem_append_right _
          (List.elem_iff.mp h))))
    have h3 : (vExistsDecl.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (vExistsDecl.types.map fun it => it.name.mkRec).contains c with
      | false => rfl
      | true => exact False.elim (hnotmem (List.mem_append_right _ (List.elem_iff.mp h)))
    dsimp only [budPreludeExists8, addInductBudget]; rw [h1, h2, h3]; exact hok
  have hNotExDF : ∀ df us, (df = vBoolIotaFalse ∨ df = vBoolIotaTrue) →
      budPreludeFullStd3_8.okDefEq df us → budPreludeExists8.okDefEq df us :=
    fun df us hdf hok => by
    have hMap : vExistsDecl.allDefEqs.map (fun d => match d.lhs with
        | .lam (.forallE _ _) _ => true | _ => false) = [false] := rfl
    have hnotAll : df ∉ vExistsDecl.allDefEqs := by
      intro hm
      have h1 : (match df.lhs with | .lam (.forallE _ _) _ => true | _ => false) ∈ [false] :=
        hMap ▸ List.mem_map.mpr ⟨df, hm, rfl⟩
      have hT : (match df.lhs with | .lam (.forallE _ _) _ => true | _ => false) = true := by
        rcases hdf with rfl | rfl <;> rfl
      rw [hT] at h1; simp at h1
    simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hnotAll
    dsimp only [budPreludeExists8, addInductBudget]
    rw [ite_eq_right (by rintro (h | h); exact hnotAll.1.1.1.1 h; exact hnotAll.1.1.1.2 h),
      ite_eq_right (by
        rintro (h | h | h); exact hnotAll.1.1.2 h; exact hnotAll.1.2 h; exact hnotAll.2 h)]
    exact hok
  have hBoolEx : VEnvHasBool budPreludeExists8 envPreludeExists := by
    have h0 := envPreludeFullStd3_hasBool_bud8
    have hneB : ∀ c, vNameRoot c = some "Bool".toUTF8.toList →
        vNameRoot c ≠ some "Exists".toUTF8.toList := fun c hc heq => by
      rw [hc] at heq; injection heq with h
      exact (by decide : "Bool" ≠ "Exists") (String.toUTF8_toList_inj h)
    exact
      { bool_const := hExLe.1 _ _ h0.bool_const
      , false_const := hExLe.1 _ _ h0.false_const
      , true_const := hExLe.1 _ _ h0.true_const
      , rec_const := hExLe.1 _ _ h0.rec_const
      , iota_false := hExLe.2 _ h0.iota_false
      , iota_true := hExLe.2 _ h0.iota_true
      , ok_bool := hNotEx _ _ (hneB _ rfl) h0.ok_bool
      , ok_false := hNotEx _ _ (hneB _ rfl) h0.ok_false
      , ok_true := hNotEx _ _ (hneB _ rfl) h0.ok_true
      , ok_rec1 := hNotEx _ _ (hneB _ rfl) h0.ok_rec1
      , ok_iota_false1 := hNotExDF _ _ (Or.inl rfl) h0.ok_iota_false1
      , ok_iota_true1 := hNotExDF _ _ (Or.inr rfl) h0.ok_iota_true1 }
  have hNatEx : VEnvHasNat budPreludeExists8 envPreludeExists := by
    have h0 := envPrelude_hasNat_bud8
    have hle := VEnv.le_trans envPrelude_le_envPreludeFullStd3 hExLe
    have hLiftN : ∀ c us, vNameRoot c = some "Nat".toUTF8.toList →
        budPrelude8.okConst c us → budPreludeExists8.okConst c us := fun c us hc hok => by
      have hneOf : ∀ (nm : VName) (s : String),
          vNameRoot nm = some s.toUTF8.toList → "Nat" ≠ s → c ≠ nm := fun nm s hnm hne heq => by
        subst heq; rw [hc] at hnm; injection hnm with h
        exact hne (String.toUTF8_toList_inj h)
      have h1 : budPreludeQuotSound8.okConst c us := by
        simp [budPreludeQuotSound8, hneOf vNameQuotSound "Quot" rfl (by decide), hok]
      have hNotIn : ∀ (bud : VBudget) (decl : VInductDecl) (okInd : List Nat → Prop) (rd : String),
          (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList) →
          "Nat" ≠ rd → bud.okConst c us →
          (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd).okConst c us :=
        fun bud decl okInd rd hall hne hb => by
          have hnm : c ∉ decl.allDeclaredNames := fun hm => by
            have h := hall c hm; rw [hc] at h; injection h with heq
            exact hne (String.toUTF8_toList_inj heq)
          have ha : decl.indNames.contains c = false := by
            cases h : decl.indNames.contains c with
            | false => rfl
            | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_left _
                (List.elem_iff.mp h))))
          have hb' : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
              false := by
            cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
            | false => rfl
            | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_right _
                (List.elem_iff.mp h))))
          have hc' : (decl.types.map fun it => it.name.mkRec).contains c = false := by
            cases h : (decl.types.map fun it => it.name.mkRec).contains c with
            | false => rfl
            | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
          dsimp only [addInductBudget]; rw [ha, hb', hc']; exact hb
      have hIffR : ∀ nm ∈ canonIffDecl.allDeclaredNames,
          vNameRoot nm = some "Iff".toUTF8.toList := by
        intro nm hm
        simp only [VInductDecl.allDeclaredNames, canonIffDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> rfl
      have hNeR : ∀ nm ∈ canonNonemptyDecl.allDeclaredNames,
          vNameRoot nm = some "Nonempty".toUTF8.toList := by
        intro nm hm
        simp only [VInductDecl.allDeclaredNames, canonNonemptyDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> rfl
      have h2 := hNotIn budPreludeQuotSound8 canonIffDecl (fun _ => True) "Iff" hIffR (by decide) h1
      have h3 := hNotIn budPreludeIff8 canonNonemptyDecl okLe6 "Nonempty" hNeR (by decide) h2
      have h4 : budPreludeFullStd3_8.okConst c us := by
        simp [budPreludeFullStd3_8, budPreludePropext8,
          hneOf vNameClassicalChoice "Classical" rfl (by decide),
          hneOf vNamePropext "propext" rfl (by decide)]
        exact h3
      exact hNotEx c us (fun heq => by
        rw [hc] at heq; injection heq with h
        exact (by decide : "Nat" ≠ "Exists") (String.toUTF8_toList_inj h)) h4
    exact
      { nat_const := hle.1 _ _ h0.nat_const
      , zero_const := hle.1 _ _ h0.zero_const
      , succ_const := hle.1 _ _ h0.succ_const
      , rec_const := hle.1 _ _ h0.rec_const
      , ok_nat := hLiftN _ _ rfl h0.ok_nat
      , ok_zero := hLiftN _ _ rfl h0.ok_zero
      , ok_succ := hLiftN _ _ rfl h0.ok_succ
      , ok_rec0 := hLiftN _ _ rfl h0.ok_rec0 }
  have hExIn : VEnvHasExists budPreludeExists8 envPreludeExists := by
    have hlk := addInduct_const_lookup vExistsDecl_wf
    have hne1 : vNameExists.mkRec ≠ vNameExists := VName.mkStr2_ne_mkStr1 "Exists" "rec" "Exists"
    have hne2 : vNameExists.mkRec ≠ vNameExistsIntro := VName.mkStr2_ne_of_snd_ne (by decide)
    refine
      { exists_const := by
          simpa [envPreludeExists, vExistsDecl, VInductDecl.indTypeExpr, VExpr.foralls] using
            hlk.1 0 (by simp [vExistsDecl])
      , rec_const := by
          simpa [envPreludeExists, vExistsRecType, VInductDecl.recUvars, vExistsDecl] using
            hlk.2.2 0 (by simp [vExistsDecl])
      , ok_exists1 := by
          simp [budPreludeExists8, addInductBudget, VInductDecl.indNames, vExistsDecl, okLe6]
      , ok_rec1 := by
          have h1 : (vExistsDecl.indNames.contains vNameExists.mkRec ||
              (vExistsDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
                vNameExists.mkRec) = false := by
            simp [VInductDecl.indNames, vExistsDecl, hne1, hne2]
          have h2 : (vExistsDecl.types.map fun it => it.name.mkRec).contains
              vNameExists.mkRec = true := by simp [vExistsDecl]
          dsimp only [budPreludeExists8, addInductBudget]
          rw [h1, h2]
          exact ⟨by intro u hu; simp [usIndOfRec, vExistsDecl] at hu; omega,
            by simp [elimUnivOfRec, vExistsDecl]⟩ }
  have hsd := ht.sound hcl hM .nil
  have hmem := hsd.2.1.sEq_mem_left hsd.2.2
  simp only [evalExpr, List.map_cons, List.map_nil, VLevel.eval] at hmem
  have hEqFalse := evalExpr_eq_bool_false_true_eq_propFalse hM hBoolEx (hhooks.1 hEqIn).1
  have hNatS : boundedHierarchy8.IsSetoid (M.val vNameNat []) :=
    boundedHierarchy8.isSetoid_of_mem_USetoid (by
      simpa [evalExpr, VLevel.eval, evalSort_inBound boundedHierarchy8
        boundedHierarchy8.inBound_one] using
        (hM.consts_ok vNameNat ⟨0, .sort (.succ .zero)⟩ []
          hNatEx.nat_const rfl hNatEx.ok_nat).2)
  have hRP : boundedHierarchy8.IsRespFam (M.val vNameNat [])
      (fun _ => boundedHierarchy8.USetoid 0 boundedHierarchy8.inBound_zero) :=
    ⟨hNatS, fun _ _ => boundedHierarchy8.isSetoid_USetoid 0 boundedHierarchy8.inBound_zero,
      fun _ _ _ => rfl⟩
  let Psem := boundedHierarchy8.rawLam (boundedHierarchy8.car (M.val vNameNat []))
    fun x => evalExpr boundedHierarchy8 M (fun _ => 0) [x] vEqBoolFalseTrue
  have hPconst : ∀ x, evalExpr boundedHierarchy8 M (fun _ => 0) [x] vEqBoolFalseTrue =
      boundedHierarchy8.propFalse := fun x => by
    rw [evalExpr_closed0 boundedHierarchy8 M (fun _ => 0)
      (VExpr.wf_of_wfBool (by decide : vEqBoolFalseTrue.wfBool 0 0 = true)).2 [x], hEqFalse]
  have hPMem : boundedHierarchy8.mem Psem
      (boundedHierarchy8.car (boundedHierarchy8.sPi (M.val vNameNat [])
        fun _ => boundedHierarchy8.USetoid 0 boundedHierarchy8.inBound_zero)) := by
    apply boundedHierarchy8.sLam_mem_sPi hRP
    intro x y _
    rw [hPconst x, hPconst y, boundedHierarchy8.sEq_USetoid]
    exact ⟨boundedHierarchy8.mem_USetoid_zero.mpr (boundedHierarchy8.mem_propSet.mpr (Or.inl rfl)),
      rfl⟩
  have hAllF : ∀ n : Nat,
      boundedHierarchy8.rawApp Psem (evalExpr boundedHierarchy8 M (fun _ => 0) [] (trNatLit n)) =
        boundedHierarchy8.propFalse := fun n => by
    rw [boundedHierarchy8.rawApp_rawLam
      (evalExpr_trNatLit_mem_nat hM hNatEx (fun _ => 0) [] n), hPconst]
  exact venv_exists_nat_uninhabited_of_all_propFalse hM hNatEx hExIn hPMem hAllF ⟨_, hmem⟩

/-- Lift `budPrelude8.okConst c us` to `budPreludeExists8.okConst c us` for any prelude constant
whose root is distinct from `Quot`, `Iff`, `Nonempty`, `propext`, `Classical`, `Exists`. -/
private theorem budPrelude8_lift_to_exists8 {c : VName} {us : List Nat} {rc : String}
    (hc : vNameRoot c = some rc.toUTF8.toList)
    (hQ : rc ≠ "Quot") (hIff : rc ≠ "Iff") (hNe : rc ≠ "Nonempty")
    (hPr : rc ≠ "propext") (hCh : rc ≠ "Classical") (hEx : rc ≠ "Exists")
    (hok : budPrelude8.okConst c us) :
    budPreludeExists8.okConst c us := by
  have hneOf : ∀ (nm : VName) (s : String),
      vNameRoot nm = some s.toUTF8.toList → rc ≠ s → c ≠ nm := fun nm s hnm hne heq => by
    subst heq; rw [hc] at hnm; injection hnm with h
    exact hne (String.toUTF8_toList_inj h)
  have hNotIn : ∀ (bud : VBudget) (decl : VInductDecl) (okInd : List Nat → Prop) (rd : String),
      (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some rd.toUTF8.toList) →
      rc ≠ rd → bud.okConst c us →
      (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd).okConst c us :=
    fun bud decl okInd rd hall hne hb => by
      have hnm : c ∉ decl.allDeclaredNames := fun hm => by
        have h := hall c hm; rw [hc] at h; injection h with heq
        exact hne (String.toUTF8_toList_inj heq)
      have ha : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c with
        | false => rfl
        | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_left _
            (List.elem_iff.mp h))))
      have hb' : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
          false := by
        cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
        | false => rfl
        | true => exact False.elim (hnm (List.mem_append_left _ (List.mem_append_right _
            (List.elem_iff.mp h))))
      have hc' : (decl.types.map fun it => it.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it => it.name.mkRec).contains c with
        | false => rfl
        | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [addInductBudget]; rw [ha, hb', hc']; exact hb
  have hIffR : ∀ nm ∈ canonIffDecl.allDeclaredNames,
      vNameRoot nm = some "Iff".toUTF8.toList := by
    intro nm hm
    simp only [VInductDecl.allDeclaredNames, canonIffDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  have hNeR : ∀ nm ∈ canonNonemptyDecl.allDeclaredNames,
      vNameRoot nm = some "Nonempty".toUTF8.toList := by
    intro nm hm
    simp only [VInductDecl.allDeclaredNames, canonNonemptyDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  have h1 : budPreludeQuotSound8.okConst c us := by
    simp [budPreludeQuotSound8, hneOf vNameQuotSound "Quot" rfl hQ, hok]
  have h2 := hNotIn budPreludeQuotSound8 canonIffDecl (fun _ => True) "Iff" hIffR hIff h1
  have h3 := hNotIn budPreludeIff8 canonNonemptyDecl okLe6 "Nonempty" hNeR hNe h2
  have h4 : budPreludeFullStd3_8.okConst c us := by
    simp [budPreludeFullStd3_8, budPreludePropext8,
      hneOf vNameClassicalChoice "Classical" rfl hCh,
      hneOf vNamePropext "propext" rfl hPr]
    exact h3
  exact hNotIn budPreludeFullStd3_8 vExistsDecl okLe6 "Exists" vExistsDecl_roots hEx h4

/-- Positive non-vacuity witness in `envPreludeExists`:
`Exists.{1} Nat (fun _ : Nat => Eq.{1} Bool Bool.true Bool.true)` IS genuinely inhabited by
`Exists.intro.{1} Nat (fun _ => Eq.{1} Bool Bool.true Bool.true) Nat.zero
(Eq.refl.{1} Bool Bool.true)`! -/
private theorem test_nonvacuous_exists_nat_true_eq_true_inhabited :
    ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) [] t
      (.app (.app (.const vNameExists [.succ .zero]) (.const vNameNat []))
        (.lam (.const vNameNat []) vEqBoolTrueTrue)) := by
  have hExLe : envPreludeFullStd3.LE envPreludeExists := VInductDecl.le_addInduct vExistsDecl_wf
  have hPrelLe : envPrelude.LE envPreludeExists :=
    VEnv.le_trans envPrelude_le_envPreludeFullStd3 hExLe
  have hEqLe : envEq.LE envPrelude :=
    VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
      (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                  (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)))))))
  have hNatTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun Γ =>
    .constDF (hPrelLe.1 _ _ envPrelude_hasNat_bud8.nat_const) rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (budPrelude8_lift_to_exists8 (rc := "Nat") rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) envPrelude_hasNat_bud8.ok_nat)
  have hZeroTy : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      vNatZero (.const vNameNat []) :=
    .constDF (hPrelLe.1 _ _ envPrelude_hasNat_bud8.zero_const) rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (budPrelude8_lift_to_exists8 (rc := "Nat") rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) envPrelude_hasNat_bud8.ok_zero)
  have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) Γ
      (.const vNameBool []) (.sort (.succ .zero)) := fun Γ =>
    .constDF (hPrelLe.1 _ _ envPrelude_hasBool_bud8.bool_const) rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (budPrelude8_lift_to_exists8 (rc := "Bool") rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) envPrelude_hasBool_bud8.ok_bool)
  have hTrueTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) Γ
      (.const vNameBoolTrue []) (.const vNameBool []) := fun Γ =>
    .constDF (hPrelLe.1 _ _ envPrelude_hasBool_bud8.true_const) rfl rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (budPrelude8_lift_to_exists8 (rc := "Bool") rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) envPrelude_hasBool_bud8.ok_true)
  have hEqOk : budPreludeExists8.okConst vNameEq [1] :=
    budPrelude8_lift_to_exists8 (rc := "Eq") rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (budEq8_lift_to_prelude8 rfl
        (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6]))
  have hReflOk : budPreludeExists8.okConst vNameEqRefl [1] :=
    budPrelude8_lift_to_exists8 (rc := "Eq") rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (budEq8_lift_to_prelude8 rfl
        (by simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6]))
  have hEqProp : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0)
      [.const vNameNat []] vEqBoolTrueTrue (.sort .zero) := by
    have hEqC : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0)
        [.const vNameNat []] (.const vNameEq [.succ .zero]) (vEqType.instL [.succ .zero]) :=
      .constDF (hPrelLe.1 _ _ (hEqLe.1 _ _ nv_quot_precond.1)) rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hEqOk)
    exact .appDF (.appDF (.appDF hEqC (hBoolTy _)) (hTrueTy _)) (hTrueTy _)
  have hPredTy : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      (.lam (.const vNameNat []) vEqBoolTrueTrue) (.forallE (.const vNameNat []) (.sort .zero)) :=
    .lamDF (by simp [VLevel.eval]) (hNatTy []) hEqProp
  have hReflPf : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameBool [], .const vNameBoolTrue []])
      vEqBoolTrueTrue := by
    have hRC : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
        (.const vNameEqRefl [.succ .zero]) (vEqReflType.instL [.succ .zero]) :=
      .constDF (hPrelLe.1 _ _ (hEqLe.1 _ _ nv_quot_precond.2.1)) rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hReflOk)
    exact .appDF (.appDF hRC (hBoolTy [])) (hTrueTy [])
  have hBeta : IsDefEqB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      (.app (.lam (.const vNameNat []) vEqBoolTrueTrue) vNatZero) vEqBoolTrueTrue (.sort .zero) :=
    .beta (by simp [VLevel.eval]) (hNatTy []) hEqProp hZeroTy
  have hHwTy : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      (VExpr.apps (.const vNameEqRefl [.succ .zero]) [.const vNameBool [], .const vNameBoolTrue []])
      (.app (.lam (.const vNameNat []) vEqBoolTrueTrue) vNatZero) :=
    .defeq (by simp [VLevel.eval]) (.symm hBeta) hReflPf
  have hIntroC : envPreludeExists.constants vNameExistsIntro =
      some ⟨1, vExistsDecl.ctorTypeExpr vExistsDecl.types[0] vExistsDecl.types[0].ctors[0]⟩ := by
    simpa [envPreludeExists, vExistsDecl] using
      (addInduct_const_lookup vExistsDecl_wf).2.1 0 (by simp [vExistsDecl])
        0 (by simp [vExistsDecl])
  have hIntroOk : budPreludeExists8.okConst vNameExistsIntro [1] := by
    simp [budPreludeExists8, addInductBudget, VInductDecl.indNames, vExistsDecl, okLe6]
  have hIntroTy : HasTypeB (fun k => k ≤ 8) budPreludeExists8 envPreludeExists 0 (fun _ => 0) []
      (.const vNameExistsIntro [.succ .zero])
      ((vExistsDecl.ctorTypeExpr vExistsDecl.types[0] vExistsDecl.types[0].ctors[0]).instL
        [.succ .zero]) :=
    .constDF hIntroC rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (.cons (fun _ => rfl) .nil) (by simpa [VLevel.eval] using hIntroOk)
  exact ⟨VExpr.apps (.const vNameExistsIntro [.succ .zero])
      [ .const vNameNat []
      , .lam (.const vNameNat []) vEqBoolTrueTrue
      , vNatZero
      , VExpr.apps (.const vNameEqRefl [.succ .zero])
          [.const vNameBool [], .const vNameBoolTrue []] ],
    .appDF (.appDF (.appDF (.appDF hIntroTy (hNatTy [])) hPredTy) hZeroTy) hHwTy⟩

/-! ## 6. Eliminated-`hadeq` End-to-End Mode-V Top-Spec Instantiation (`refInterp`) -/

/-- End-to-end bounded (`Sort 0 .. Sort 8`, `0` `hadeq`, `0` `OmegaInaccessible`, `<= std3`)
Mode-V `LkWhnfAccelTopSpec` instantiation on `Accel.refInterp`! -/
private theorem test_modeV_topSpec_bounded_refInterp (ns : LkAccelNames)
    (budOf : LkEnv → VBudget) (envOf : LkEnv → SpecVEnv)
    (hwf : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      WFStd3B (fun k => k ≤ 8) (budOf lkenv) (envOf lkenv))
    (hfaith : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun k => k ≤ 8) ns (budOf lkenv) (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns
        (fun lkenv => lkTrSpecGateB8 (budOf lkenv) (envOf lkenv) lkenv) refInterp) :=
  lkTcEngine_modeV_topSpec_bounded_of_consistency ns refInterp budOf envOf hwf hfaith

/-- End-to-end unbounded (`∀ u`, `0` `hadeq`, no vacuous `TrEnvStd3`, parametric ONLY over
`H : OmegaInaccessible`, `<= std3`) Mode-V `LkWhnfAccelTopSpec` instantiation on
`Accel.refInterp`! -/
private theorem test_modeV_topSpec_unbounded_refInterp (H : OmegaInaccessible)
    (ns : LkAccelNames) (envOf : LkEnv → SpecVEnv)
    (hwf : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv → WFStd3StdHooks (envOf lkenv))
    (hfaith : ∀ lkenv, LkEnvPinnedForLqb0 ns lkenv →
      VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top (envOf lkenv)) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSpecGate (envOf lkenv) lkenv) refInterp) :=
  lkTcEngine_modeV_topSpec_unbounded_of_inaccessible H ns refInterp envOf hwf hfaith

/-! ## 7. Concrete `VEnvFaithfulLqb0` Witness & `lkenv|_h` Sub-Environment Tests -/

/-- Concrete inhabitant witness of unmodified `VEnvFaithfulLqb0` in BOTH bounded (`Sort 0..8`,
unconditional `<= std3`) and unbounded (`∀ u`, `VBudget.top`) modes, plus positive (`progRet0`
inhabited) vs negative (`progTrap` uninhabited) `CallSafeWithin` witnesses! -/
private theorem test_faithful_lqb0_concrete_witness (H : OmegaInaccessible) :
    (∃ ns bud env,
      WFStd3B (fun k => k ≤ 8) bud env ∧ VEnvFaithfulLqb0 (fun k => k ≤ 8) ns bud env) ∧
    (∃ ns env, WFStd3StdHooks env ∧ VEnvFaithfulLqb0 (fun _ => True) ns VBudget.top env) ∧
    (let t := VExpr.apps (.const vNameEqRefl [.succ .zero])
        [.const vNameBool [], .const vNameBoolTrue []];
      HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
        (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4) ∧
      envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progRet0 emptyInBuf 0 4)) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 0 (fun _ => 0) [] t
      (vCallSafeWithinApp {} progTrap emptyInBuf 0 4)) ∧
    (¬ ∃ t, envFaithfulLqb0.HasType 0 [] t (vCallSafeWithinApp {} progTrap emptyInBuf 0 4)) :=
  ⟨exists_faithful_lqb0_bounded8,
   exists_faithful_lqb0_unbounded,
   nv_faithful_lqb0_safe_inhabited,
   nv_faithful_lqb0_trap_uninhabited_bounded,
   nv_faithful_lqb0_trap_uninhabited_unbounded H⟩

/-- Concrete `lkenv|_h` sub-environment projection instantiation on `subEnvProjB8Concrete` &
`subEnvProjUnboundedConcrete`, positive polluted-env gate acceptance (`lkenvPolluted` +
`lkenvPollutedRefl` for `CallSafeWithin progRet0`), negative rejection on `progTrap`, and
`mutation_trSpecGate_no_std3_refuted`! -/
private theorem test_subenv_projection_and_sorryAx_mutation (H : OmegaInaccessible) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel {} (fun lkenv => lkTrSubEnvGateB8 subEnvProjB8Concrete lkenv)
        refInterp) ∧
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel {} (fun lkenv => lkTrSubEnvGate subEnvProjUnboundedConcrete lkenv)
        refInterp) ∧
    subEnvProjB8Concrete.Dom (lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro) ∧
    lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPolluted hCleanTrueIntro
      (.const (lkStrName1 "True") []) ∧
    lkTrSubEnvGate subEnvProjUnboundedConcrete lkenvPolluted hCleanTrueIntro
      (.const (lkStrName1 "True") []) ∧
    lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPollutedRefl hCleanEqReflBoolTrue
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4) ∧
    lkTrSubEnvGate subEnvProjUnboundedConcrete lkenvPollutedRefl hCleanEqReflBoolTrue
      (lkMkCallSafeWithinType {} progRet0 emptyInBuf 0 4) ∧
    (∀ h, ¬ lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPollutedRefl h
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)) ∧
    (∀ h, ¬ lkTrSubEnvGate subEnvProjUnboundedConcrete lkenvPollutedRefl h
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)) ∧
    (let lkenvSub := lkEnvRestrictClosedStd3 lkenvPolluted hCleanTrueIntro;
      lkenvSub.find? (lkStrName1 "sorryAx") = none ∧
      lkenvSub.find? (lkStrName1 "boom") = none ∧
      TrEnvStd3 lkenvSub envFaithfulLqb0 ∧
      WFStd3StdHooks envFaithfulLqb0) ∧
    (envFaithfulWithSorryAx.WF ∧
      (¬ LkKernelStd3Sound {} lkenvPolluted
        (lkTrSpecGateNoStd3 envFaithfulWithSorryAx lkenvPolluted)) ∧
      (∀ (isPinned : LkEnv → Prop), isPinned lkenvPolluted →
        ¬ LkWhnfAccelTopSpec
          (mutatedTrSpecGateNoStd3Kernel {} isPinned envFaithfulWithSorryAx))) := by
  have hS := nv_sorryAx_polluted_subEnv_trEnvStd3.{0}
  have hD := nv_subEnvProj_polluted_dom_and_accept
  have hA := nv_subEnvProj_polluted_callSafeWithin_accept
  exact
    ⟨lkTcEngine_modeV_topSpec_subEnv_bounded {} refInterp subEnvProjB8Concrete,
     lkTcEngine_modeV_topSpec_subEnv_unbounded H {} refInterp subEnvProjUnboundedConcrete,
     hD.1, hD.2.2.1, hD.2.2.2, hA.2.2.2.1, hA.2.2.2.2,
     nv_subEnvProj_trap_rejected_bounded lkenvPollutedRefl,
     nv_subEnvProj_trap_rejected_unbounded H lkenvPollutedRefl,
     ⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1⟩,
     mutation_trSpecGate_no_std3_refuted⟩

/-- Polymorphic sub-env projection `LkWhnfAccelTopSpec` check over arbitrary `(ns, PB, PU)`. -/
private theorem test_subenv_projection_polymorphic (H : OmegaInaccessible) (ns : LkAccelNames)
    (PB : LkSubEnvProjB (fun k => k ≤ 8) ns) (PU : LkSubEnvProjUnbounded ns) :
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGateB8 PB lkenv) refInterp) ∧
    LkWhnfAccelTopSpec
      (lkVerifiedAccelKernel ns (fun lkenv => lkTrSubEnvGate PU lkenv) refInterp) :=
  ⟨lkTcEngine_modeV_topSpec_subEnv_bounded ns refInterp PB,
   lkTcEngine_modeV_topSpec_subEnv_unbounded H ns refInterp PU⟩

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 test_faithful_lqb0_concrete_witness
#assert_std3 test_subenv_projection_and_sorryAx_mutation
#assert_std3 test_subenv_projection_polymorphic
#assert_std3 exists_faithful_lqb0_bounded8
#assert_std3 exists_faithful_lqb0_unbounded
#assert_std3 nv_faithful_lqb0_safe_inhabited
#assert_std3 nv_faithful_lqb0_trap_uninhabited_bounded
#assert_std3 nv_faithful_lqb0_trap_uninhabited_unbounded
#assert_std3 lkVEnvCallSafeAdequate_of_subEnv_projection_bounded
#assert_std3 lkVEnvCallSafeAdequate_of_subEnv_projection
#assert_std3 lkTcEngine_modeV_topSpec_subEnv_bounded
#assert_std3 lkTcEngine_modeV_topSpec_subEnv_unbounded
#assert_std3 nv_sorryAx_polluted_subEnv_trEnvStd3
#assert_std3 subEnvProjB8Concrete
#assert_std3 subEnvProjUnboundedConcrete
#assert_std3 nv_subEnvProj_polluted_dom_and_accept
#assert_std3 nv_subEnvProj_polluted_callSafeWithin_accept
#assert_std3 nv_subEnvProj_trap_rejected_bounded
#assert_std3 nv_subEnvProj_trap_rejected_unbounded
#assert_std3 mutation_trSpecGate_no_std3_refuted_of
#assert_std3 mutation_trSpecGate_no_std3_refuted

#assert_std3 test_bool_false_ne_true_direct_wtype
#assert_std3 test_bool_false_ne_true_in_prelude_model
#assert_std3 test_eq_bool_false_true_rejected_all
#assert_std3 test_nonvacuous_eq_bool_true_true_vs_false_true
#assert_std3 test_nat_omega_standard_prelude_bounded
#assert_std3 test_exists_nat_false_eq_true_rejected_concrete
#assert_std3 test_nonvacuous_exists_nat_true_eq_true_inhabited
#assert_std3 test_modeV_topSpec_bounded_refInterp
#assert_std3 test_modeV_topSpec_unbounded_refInterp
#assert_std3 evalExpr_bool_false_ne_true
#assert_std3 venv_eq_bool_false_true_uninhabited
#assert_std3 venv_eq_bool_false_true_uninhabited_bounded
#assert_std3 venv_eq_bool_false_true_uninhabited_unbounded
#assert_std3 lkVEnvCallSafeAdequateB8_of_consistency
#assert_std3 lkVEnvCallSafeAdequate_unbounded
#assert_std3 lkKernelStd3Sound_bounded_of_consistency
#assert_std3 lkKernelStd3Sound_unbounded_of_inaccessible
#assert_std3 lkTcEngine_modeV_topSpec_bounded_of_consistency
#assert_std3 lkTcEngine_modeV_topSpec_unbounded_of_inaccessible
#assert_std3 envPrelude_le_envPreludeFullStd3
#assert_std3 nv_eq_bool_false_true_rejected_bounded
#assert_std3 nv_eq_bool_false_true_rejected_unbounded
#assert_std3 nv_fullStd3_eq_bool_false_true_rejected_bounded
#assert_std3 nv_fullStd3_eq_bool_false_true_rejected_unbounded

end LeanQbeTest.T.LkSpecAdequacyTest
