/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
meta import LeanQbe.T.Native.Std3Guard

/-!
# Consistency & Semantic Soundness Tests for `LeanKernel/Spec` (`LkSpecConsistencyTest`)

Leaf test module (`0` `import Lean`, `<= std3`, `0` `sorry`) verifying:
1. Non-degeneracy of the unconditional `Sort 0 .. Sort 8` semantic hierarchy (`boundedHierarchy8`),
2. Unconditional `<= std3` bounded-universe consistency (`0` extra hypotheses) for `VEnv`,
   Layer 1B `TrExpr`, `Cert.envPrelude`, and `Cert.envPreludeQuotSound` (with `Quot.sound`),
3. Unbounded-universe (`∀ u`) consistency parameterized by `OmegaInaccessible` (explicit
   hypothesis parameter, NOT a Lean `axiom`),
4. Positive non-vacuity: `Cert.envPrelude` genuinely inhabits `Nat` (`Nat.zero`) while rejecting
   any closed term of type `False`,
5. `#assert_std3` guards on every top-level consistency theorem and test theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkSpecConsistencyTest

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency

/-- Non-degeneracy of `boundedHierarchy8`: `propFalse ≠ propTrue` and `U 1 ∈ U 2 ∈ ... ∈ U 8 ∈
UTop`. -/
private theorem test_boundedHierarchy8_nondegenerate :
    boundedHierarchy8.propFalse ≠ boundedHierarchy8.propTrue ∧
    boundedHierarchy8.mem
      (boundedHierarchy8.U 1 (by decide) (by decide))
      (boundedHierarchy8.U 2 (by decide) (by decide)) ∧
    boundedHierarchy8.mem
      (boundedHierarchy8.U 7 (by decide) (by decide))
      (boundedHierarchy8.U 8 (by decide) (by decide)) ∧
    boundedHierarchy8.mem
      (boundedHierarchy8.U 8 (by decide) (by decide))
      boundedHierarchy8.UTop :=
  ⟨boundedHierarchy8.propFalse_ne_propTrue,
   boundedHierarchy8.U_succ 1 (by decide) (by decide) (by decide),
   boundedHierarchy8.U_succ 7 (by decide) (by decide) (by decide),
   boundedHierarchy8.U_mem_UTop 8 (by decide) (by decide)⟩

/-- End-to-end unconditional `<= std3` bounded-universe consistency (`Sort 0 .. Sort 8`)
on both `Cert.envPrelude` and `Cert.envPreludeQuotSound` (including `Quot.sound`). -/
private theorem test_prelude_consistent_bounded :
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t
      (.const vNameFalse [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeQuotSound8 envPreludeQuotSound 0 (fun _ => 0) [] t
      (.const vNameFalse [])) :=
  ⟨nv_prelude_consistent_bounded, nv_prelude_quotSound_consistent_bounded⟩

/-- End-to-end unconditional Layer 1B `TrExpr` consistency on `Cert.envPrelude` (`Sort 0 .. Sort
8`):
no closed `LkExpr` can translate via `TrExpr` and type-check as `False`! -/
private theorem test_trExpr_prelude_consistent_bounded (lkenv : LkEnv) :
    ¬ ∃ (e : LkExpr) (e' : VExpr),
        TrExpr envPrelude lkenv [] .empty e e' ∧
        HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] e'
          (.const vNameFalse []) :=
  trExpr_wfStd3_consistent_bounded nv_prelude_wfStd3B8 envPrelude_has_false

/-- End-to-end unbounded-universe (`∀ u`) consistency under `H : OmegaInaccessible` for
`Cert.envPrelude`, `Cert.envPreludeQuotSound`, and arbitrary `TrEnvStd3` / `TrExpr` terms. -/
private theorem test_prelude_consistent_unbounded (H : OmegaInaccessible) (lkenv : LkEnv)
    (htrenv : TrEnvStd3 lkenv envPrelude) :
    (¬ ∃ t, envPrelude.HasType 0 [] t (.const vNameFalse [])) ∧
    (¬ ∃ t, envPreludeQuotSound.HasType 0 [] t (.const vNameFalse [])) ∧
    (¬ ∃ (e : LkExpr) (e' : VExpr),
      TrExpr envPrelude lkenv [] .empty e e' ∧
      envPrelude.HasType 0 [] e' (.const vNameFalse [])) :=
  ⟨nv_prelude_consistent_unbounded H,
   nv_prelude_quotSound_consistent_unbounded H,
   trExpr_wfStd3_consistent_unbounded H htrenv nv_prelude_wfStd3StdHooks envPrelude_has_false⟩

/-- Non-vacuity check: `envPrelude` genuinely inhabits `Nat` (via `nv_trExpr_prod_proj`) while
simultaneously prohibiting any inhabitant of `False`! -/
private theorem test_nonvacuous_inhabited_vs_false :
    (∃ t, envPrelude.HasType 0 [] t (.const vNameNat [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) [] t
      (.const vNameFalse [])) := by
  obtain ⟨projE, _, hty⟩ := nv_trExpr_prod_proj
  exact ⟨⟨projE, hty⟩, nv_prelude_consistent_bounded⟩

/-- Concrete model existence witness: `envPreludeQuotSound` admits a full `EnvModel` in
`boundedHierarchy8` (`Sort 0 .. Sort 8`) satisfying `HasCanonicalFalse` and `HasCanonicalQuot`! -/
private theorem test_prelude_quotSound_model_exists :
    ∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 budPreludeQuotSound8 envPreludeQuotSound M ∧
      HasCanonicalFalse boundedHierarchy8 M vNameFalse ∧
      HasCanonicalQuot boundedHierarchy8 M := by
  obtain ⟨_, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists boundedHierarchy8
    nv_prelude_quotSound_wfStd3B8
  have hF : (envPreludeQuotSound.constants stdFalseName).isSome = true := by
    rw [envPreludeQuotSound_has_false]; rfl
  have hQ : (envPreludeQuotSound.constants vNameQuot).isSome = true := by
    have hQuotLe : envQuot.LE envPrelude :=
      VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
                (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                  (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))
    have hne : vNameQuot ≠ vNameQuotSound := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "sound"
    have hQeq : envPreludeQuotSound.constants vNameQuot = envPrelude.constants vNameQuot := by
      simp [envPreludeQuotSound, VEnv.addConstRaw, hne]
    rw [hQeq, hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).1]; rfl
  exact ⟨M, hM, hhooks.2.2.2.2 hF, hhooks.2.2.2.1 hQ⟩

/-- Full-`std3` prelude witness (`Iff` + `Nonempty` + ALL THREE `std3` axioms `propext`,
`Quot.sound`, `Classical.choice` simultaneously): genuinely well-formed (`VEnv.WFStd3`) and
logically consistent (both bounded `Sort 0 .. Sort 8` and unbounded under `OmegaInaccessible`)! -/
private theorem test_prelude_fullStd3 (H : OmegaInaccessible) :
    envPreludeFullStd3.WFStd3 ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) budPreludeFullStd3_8 envPreludeFullStd3 0 (fun _ => 0) [] t
      (.const vNameFalse [])) ∧
    (¬ ∃ t, envPreludeFullStd3.HasType 0 [] t (.const vNameFalse [])) :=
  ⟨nv_prelude_fullStd3_wfStd3, nv_prelude_fullStd3_consistent_bounded,
   nv_prelude_fullStd3_consistent_unbounded H⟩

#assert_std3 test_boundedHierarchy8_nondegenerate
#assert_std3 test_prelude_consistent_bounded
#assert_std3 test_trExpr_prelude_consistent_bounded
#assert_std3 test_prelude_consistent_unbounded
#assert_std3 test_nonvacuous_inhabited_vs_false
#assert_std3 test_prelude_quotSound_model_exists
#assert_std3 test_prelude_fullStd3
#assert_std3 boundedHierarchy8
#assert_std3 venv_wfStd3_consistent_bounded
#assert_std3 venv_wfStd3_consistent_bounded6
#assert_std3 trExpr_wfStd3_consistent_bounded
#assert_std3 venv_wfStd3_consistent_unbounded
#assert_std3 trExpr_wfStd3_consistent_unbounded
#assert_std3 nv_prelude_consistent_bounded
#assert_std3 nv_prelude_consistent_unbounded
#assert_std3 nv_prelude_quotSound_consistent_bounded
#assert_std3 nv_prelude_quotSound_consistent_unbounded
#assert_std3 nv_prelude_fullStd3_wfStd3
#assert_std3 nv_prelude_fullStd3_consistent_bounded
#assert_std3 nv_prelude_fullStd3_consistent_unbounded

end LeanQbeTest.T.LkSpecConsistencyTest
