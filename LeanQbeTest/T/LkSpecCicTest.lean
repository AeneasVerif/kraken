/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Spec.Cert
meta import LeanQbe.T.Native.Std3Guard

/-!
# Sanity Tests for Unified 2-Layer Declarative CIC Spec (`LkSpecCicTest`)

Leaf sanity test module (`0` `import Lean`, `<= std3`, `0` `sorry`) exercising:
1. Layer 1A universe-level algebra, de Bruijn substitution/lifting laws, strict positivity
   rejection of negative occurrences (`(Bad → Bool) → Bad`), and `VInductDecl` classifiers
   (`isK`, `isRec`, `isNonRecStruct`, `isUnitStruct`),
2. Layer 1B `LkName ↔ VName` bijection, `LkLevel → Option VLevel` mvar rejection, `VLCtx`
   $\zeta$-lookup, and `TrExprS` groundness bridge,
3. End-to-end non-vacuity witnesses exported by `LeanKernel.Spec.Cert`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LkSpecCicTest

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert

private def badName : VName := VName.mkStr1 "Bad"

private def badNegDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := badName
        , indices := []
        , ctors :=
            [ { name := VName.mkStr2 "Bad" "mk"
              , fields := [.forallE (.forallE (.const badName []) (.const vNameBool []))
                  (.const badName [])]
              , fieldSorts := [.succ .zero]
              , indices := [] } ] } ] }

/-- Negative occurrence `(Bad → Bool) → Bad` is strictly rejected by `VInductDecl.IsPosField`! -/
private theorem test_neg_occ_rejected :
    ¬ badNegDecl.IsPosField 0
      (.forallE (.forallE (.const badName []) (.const vNameBool [])) (.const badName [])) := by
  intro hpos
  rcases hpos with hno | hrec
  · simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, badNegDecl] at hno
  · simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VExpr.hasConst, badNegDecl] at hrec

/-- Index occurrence `IdxBad (x : IdxBad) → IdxBad` is also rejected by `IsPosField`. -/
private theorem test_index_occ_rejected :
    let idxBad : VName := VName.mkStr1 "IdxBad"
    let d : VInductDecl :=
      { uvars := 0
      , params := []
      , level := .succ .zero
      , largeElim := true
      , isK := false
      , types := [{ name := idxBad, indices := [.const idxBad []], ctors := [] }] }
    ¬ d.IsPosField 0 (.app (.const idxBad []) (.const idxBad [])) := by
  intro idxBad d hpos
  rcases hpos with hno | hrec
  · simp [VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, d] at hno
  · simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
      VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.indLvls, VInductDecl.numParams, VLevel.params,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, VExpr.hasConst, d]
      at hrec

/-- Verify all classifiers on the prelude inductive declarations. -/
private theorem test_prelude_classifiers :
    vEqDecl.isK = true ∧ vEqDecl.largeElim = true ∧
    vNatDecl.isRec = true ∧ vNatDecl.isNonRecStruct = false ∧
    vProdDecl.isNonRecStruct = true ∧ vProdDecl.isUnitStruct = false ∧
    vPUnitDecl.isNonRecStruct = true ∧ vPUnitDecl.isUnitStruct = true ∧
    vFalseDecl.largeElim = true ∧ vFalseDecl.isK = false ∧
    vTrueDecl.largeElim = true ∧ vTrueDecl.isK = true := by
  have hNatRec : vNatDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]
  have hNatNonRec : vNatDecl.isNonRecStruct = false := by
    simp [VInductDecl.isNonRecStruct, hNatRec]
  refine ⟨rfl, rfl, hNatRec, hNatNonRec, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verify `LkLevel.mvar` is rejected by `lkLevelToVLevel`. -/
private theorem test_level_mvar_rejected (lps : List LkName) (id : LkName) :
    lkLevelToVLevel lps (.mvar id) = none :=
  rfl

/-- Verify `VLCtx` $\zeta$-unfolds `.vlet` and lifts `.vlam` cleanly. -/
private theorem test_vlctx_zeta_and_lift :
    let Δ := (VLCtx.empty.pushLet (some (lkStrName1 "x")) (.const vNameNat []) vNatZero).pushLam
      (some (lkStrName1 "y")) (.const vNameNat [])
    Δ.lookupBVar 0 = some (.bvar 0) ∧
    Δ.lookupBVar 1 = some vNatZero ∧
    Δ.lookupFVar (lkStrName1 "y") = some (.bvar 0) ∧
    Δ.lookupFVar (lkStrName1 "x") = some vNatZero := by
  have hne : (lkStrName1 "y" == lkStrName1 "x") = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    exact VName.mkStr1_ne_of_ne (by decide) (congrArg lkNameToVName heq)
  simp [VLCtx.empty, VLCtx.pushLet, VLCtx.pushLam, VLCtx.lookupBVar, VLCtx.lookupFVar,
    vLCtxLookupBVar, vLCtxLookupFVar, VExpr.liftN, vNatZero, hne]

/-- End-to-end summary theorem combining `VEnv.WFStd3`, `VEnv.WF`, `VEnv.Closed`, and all
Layer 1A + 1B non-vacuity witnesses. -/
private theorem test_prelude_end_to_end :
    envPrelude.WFStd3 ∧ envPrelude.WF ∧ envPrelude.Closed ∧ QuotInitialized envQuot ∧
    envPreludeQuotSound.WFStd3 :=
  ⟨nv_id_rfl_wfStd3, nv_prelude_wf, nv_prelude_wf.closed, VEnv.quotInitialized_addQuot envEq,
    nv_quot_sound_wfStd3⟩

/-- P1-2 regression test: spoofed `axiom propext : False` is strictly rejected by `IsStd3Safe`. -/
private theorem test_fake_propext_false_rejected :
    ¬ (VDecl.ax vNamePropext 0 (.const vNameFalse [])).IsStd3Safe := by
  rintro (⟨_, _, hty⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩)
  · cases hty
  · exact VName.mkStr1_ne_mkStr2 "propext" "Quot" "sound" hnm
  · exact VName.mkStr1_ne_mkStr2 "propext" "Classical" "choice" hnm

/-- P1-1 regression test: a swapped minor premise `fun (a b : Nat) => b` (selecting field 1)
cannot satisfy `IsRecProjApp` for field index `0` of `Prod` (`nfields = 2`). -/
private theorem test_wrong_proj_field_rejected :
    let natTy := VExpr.const vNameNat []
    let pairTy := VExpr.apps (.const vNameProd [.zero, .zero]) [natTy, natTy]
    let pairVal := VExpr.apps (.const vNameProdMk [.zero, .zero])
      [natTy, natTy, trNatLit 1, trNatLit 2]
    let motive := VExpr.lam pairTy natTy
    let wrongMinor := VExpr.lam natTy (.lam natTy (.bvar 0))
    let wrongProj := VExpr.apps (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
      [natTy, natTy, motive, wrongMinor, pairVal]
    ¬ IsRecProjApp envPrelude 0 [] vNameProd [.zero, .zero] [natTy, natTy] [] pairVal
        false 2 0 (.succ .zero) wrongProj natTy := by
  intro natTy pairTy pairVal motive wrongMinor wrongProj hrec
  obtain ⟨_, _, _, minor, _, _, fieldTys, ihTys,
    _, _, _, _, _, _, _, _, hft, hih, hmin, hproj, _⟩ := hrec
  have hihNil : ihTys = [] := hih rfl
  subst hihNil
  -- Unwrap `wrongProj = apps (const Prod.rec recLs) [natTy, natTy, motive', minor, pairVal]`
  simp only [wrongProj, VExpr.apps, List.append_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil] at hproj
  injection hproj with h1 _
  injection h1 with _ hminorEq
  -- `wrongMinor = .lam natTy (.lam natTy (.bvar 0))`, whereas `minor = lams fieldTys (.bvar 1)`
  match fieldTys, hft with
  | [f0, f1], _ =>
    rw [hmin] at hminorEq
    simp only [wrongMinor, VExpr.lams, List.append_nil, List.foldr_cons, List.foldr_nil] at hminorEq
    injection hminorEq with _ hinner
    injection hinner with _ hbv
    cases hbv

#assert_std3 test_neg_occ_rejected
#assert_std3 test_index_occ_rejected
#assert_std3 test_prelude_classifiers
#assert_std3 test_level_mvar_rejected
#assert_std3 test_vlctx_zeta_and_lift
#assert_std3 test_prelude_end_to_end
#assert_std3 test_fake_propext_false_rejected
#assert_std3 test_wrong_proj_field_rejected

end LeanQbeTest.T.LkSpecCicTest
