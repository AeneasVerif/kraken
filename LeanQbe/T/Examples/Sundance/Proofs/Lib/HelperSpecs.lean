/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Sundance.Spec.Check
public import LeanQbe.T.Examples.Sundance.Check.Full
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.SubLink
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsValidate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsRules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsSubCcLfk
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsSubBvpLrat

/-!
# Unified 68-Function Specification Table & Environment (`Sundance.Proofs.Lib.HelperSpecs`)

Assembles the exact 1-to-1 `SpecEntry` table `sundanceCheckNewSpecs` matching
`sundanceCheckNewFns` (`Validate` 19 + `Rules` 16 + `SubCcLfk` 14 + `SubBvpLrat` 18 + `Driver` 1),
using the 10 frozen contracts from `Sundance.Spec.Check` for the 10 public functions and the
58 helper contracts from `HelperSpecs{Validate,Rules,SubCcLfk,SubBvpLrat}`.

Also defines the full module environment `sundanceCheckEnv`, proves signature alignment,
disjointness from the `59` reused sub-checker functions, `AgreesSubCheckers sundanceCheckEnv`,
`sundanceCheckEnv.Sat sundanceCheckNewSpecs`, and provides O(1) capability extractors `has_*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check

@[expose] public section

/-- `29`-row specification table aligned 1-to-1 with `Validate.fns`. -/
def validateSpecs : List SpecEntry :=
  [ ⟨"sc_align8", [i64], [i64], scAlign8Spec, true⟩
  , ⟨"sc_rd32", [i64, i64], [i64], scRd32Spec, true⟩
  , ⟨"sc_rd64", [i64, i64], [i64], scRd64Spec, true⟩
  , ⟨"sc_is_valid_node_op", [i64], [i64], scIsValidNodeOpSpec, true⟩
  , ⟨"sc_is_valid_step_op", [i64], [i64], scIsValidStepOpSpec, true⟩
  , ⟨"sc_prob_section_off", [i64, i64], [i64], scProbSectionOffSpec, true⟩
  , ⟨"sc_cert_section_off", [i64, i64], [i64], scCertSectionOffSpec, true⟩
  , ⟨"sc_find_step_off", [i64, i64, i64, i64], [i64], scFindStepOffSpec, true⟩
  , ⟨"sc_validate_sorts", [i64, i64, i64, i64], [i64], scValidateSortsSpec, true⟩
  , ⟨"sc_validate_syms", [i64, i64, i64, i64], [i64], scValidateSymsSpec, true⟩
  , ⟨"sc_validate_ids_lt", [i64, i64, i64, i64], [i64], scValidateIdsLtSpec, true⟩
  , ⟨"sc_validate_prob_nodes", [i64, i64, i64, i64, i64, i64], [i64], scValidateProbNodesSpec, true⟩
  , ⟨"sc_validate_dt", [i64, i64, i64], [i64], scValidateDtSpec, true⟩
  , ⟨"sc_dt_has_dtid", [i64, i64, i64, i64, i64], [i64], scDtHasDtidSpec, true⟩
  , ⟨"sc_dt_sym_count", [i64, i64, i64, i64], [i64], scDtSymCountSpec, true⟩
  , ⟨"sc_dt_validate_ctor", [i64, i64, i64, i64], [i64], scDtValidateCtorSpec, true⟩
  , ⟨"sc_dt_sort_inhab", [i64, i64, i64, i64, i64, i64], [i64], scDtSortInhabSpec, true⟩
  , ⟨"sc_dt_ctor_inhab", [i64, i64, i64, i64, i64, i64], [i64], scDtCtorInhabSpec, true⟩
  , ⟨"sc_validate_dt_decls", [i64], [i64], scValidateDtDeclsSpec, true⟩
  , ⟨"sc_validate_prob_ext_closed", [i64], [i64], scValidateProbExtClosedSpec, true⟩
  , ⟨"sc_validate_cert_nodes", [i64, i64, i64], [i64], scValidateCertNodesSpec, true⟩
  , ⟨"sc_validate_steps", [i64, i64, i64, i64, i64], [i64], scValidateStepsSpec, true⟩
  , ⟨"sc_check_lit_typed", [i64, i64, i64, i64, i64], [i64], scCheckLitTypedSpec, true⟩
  , ⟨"sc_read_nat_lit", [i64, i64, i64, i64, i64, i64], [i64], scReadNatLitSpec, true⟩
  , ⟨"sc_check_pool_kinds_eq", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckPoolKindsEqSpec, true⟩
  , ⟨"sc_check_pool_sorts_eq", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckPoolSortsEqSpec, true⟩
  , ⟨"sc_check_pool_bv_concat", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckPoolBvConcatSpec, true⟩
  , ⟨"sc_check_binder_pool", [i64, i64, i64, i64, i64, i64], [i64], scCheckBinderPoolSpec, true⟩
  , ⟨"sc_check_dt_tester_sym", [i64, i64, i64, i64], [i64], scCheckDtTesterSymSpec, true⟩
  , ⟨"sc_check_inline1_typed", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckInline1TypedSpec, true⟩
  , ⟨"sc_check_inline2_typed", [i64, i64, i64, i64], [i64], scCheckInline2TypedSpec, true⟩
  , ⟨"sc_check_pooled_typed", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckPooledTypedSpec, true⟩
  , ⟨"sc_check_node_typed_one", [i64, i64, i64, i64, i64, i64], [i64],
      scCheckNodeTypedOneSpec, true⟩
  , ⟨"sc_check_prob_typed", [i64, i64], [i64], scCheckProbTypedSpec, true⟩
  , ⟨"sc_validate_prob", [i64, i64, i64], [i64], scValidateProbSpec, true⟩
  , ⟨"sc_validate_cert", [i64, i64, i64], [i64], scValidateCertSpec, true⟩ ]

/-- `16`-row specification table aligned 1-to-1 with `Rules.fns`. -/
def rulesSpecs : List SpecEntry :=
  [ ⟨"sc_match_not", [i64, i64, i64, i64], [i64], scMatchNotSpec, true⟩
  , ⟨"sc_unwrap_not", [i64, i64, i64], [i64], scUnwrapNotSpec, true⟩
  , ⟨"sc_is_fact_proven", [i64, i64, i64], [i64], scIsFactProvenSpec, true⟩
  , ⟨"sc_child_in_op", [i64, i64, i64, i64, i64, i64], [i64], scChildInOpSpec, true⟩
  , ⟨"sc_check_tseitin_2lit", [i64, i64, i64, i64, i64, i64], [i64], scCheckTseitin2LitSpec, true⟩
  , ⟨"sc_check_tseitin_3lit", [i64, i64, i64, i64, i64, i64], [i64], scCheckTseitin3LitSpec, true⟩
  , ⟨"sc_check_tseitin_nary", [i64, i64, i64, i64, i64], [i64], scCheckTseitinNarySpec, true⟩
  , ⟨"sc_check_tseitin", [i64, i64], [i64], scCheckTseitinSpec, true⟩
  , ⟨"sc_dt_find_ctor", [i64, i64, i64, i64, i64], [i64], scDtFindCtorSpec, true⟩
  , ⟨"sc_dt_find_pair", [i64, i64, i64, i64, i64, i64], [i64], scDtFindPairSpec, true⟩
  , ⟨"sc_dt_term_ctor", [i64, i64, i64, i64], [i64], scDtTermCtorSpec, true⟩
  , ⟨"sc_check_dt_split", [i64, i64, i64, i64, i64, i64], [i64], scCheckDtSplitSpec, true⟩
  , ⟨"sc_check_dt_core", [i64, i64, i64, i64, i64, i64], [i64], scCheckDtCoreSpec, true⟩
  , ⟨"sc_check_dt_cycle", [i64, i64, i64, i64, i64], [i64], scCheckDtCycleSpec, true⟩
  , ⟨"sc_check_subst_iter", [i64, i64, i64, i64, i64, i64], [i64], scCheckSubstIterSpec, true⟩
  , ⟨"sc_check_dt_quant", [i64, i64], [i64], scCheckDtQuantSpec, true⟩ ]

/-- `14`-row specification table aligned 1-to-1 with `SubCcLfk.fns`. -/
def subCcLfkSpecs : List SpecEntry :=
  [ ⟨"sc_eq_matches", [i64, i64, i64, i64, i64, i64], [i64], scEqMatchesSpec, true⟩
  , ⟨"sc_lit_justifies_eq", [i64, i64, i64, i64, i64, i64], [i64], scLitJustifiesEqSpec, true⟩
  , ⟨"sc_justify_eq", [i64, i64, i64, i64, i64], [i64], scJustifyEqSpec, true⟩
  , ⟨"sc_check_sub_cc", [i64, i64], [i64], scCheckSubCcSpec, true⟩
  , ⟨"sc_lin_mul_i64", [i64, i64], [i64], scLinMulI64Spec, true⟩
  , ⟨"sc_lin_read_const", [i64, i64, i64, i64, i64, i64], [i64], scLinReadConstSpec, true⟩
  , ⟨"sc_lin_accum_expr", [i64, i64, i64, i64, i64, i64], [i64], scLinAccumExprSpec, true⟩
  , ⟨"sc_match_lfk_atom", [i64, i64, i64, i64, i64, i64], [i64], scMatchLfkAtomSpec, true⟩
  , ⟨"sc_justify_lfk_hyp", [i64, i64, i64, i64, i64, i64], [i64], scJustifyLfkHypSpec, true⟩
  , ⟨"sc_validate_vmap", [i64, i64, i64, i64, i64], [i64], scValidateVmapSpec, true⟩
  , ⟨"sc_check_ord_edges", [i64, i64, i64, i64, i64, i64], [i64], scCheckOrdEdgesSpec, true⟩
  , ⟨"sc_check_sub_lfk", [i64, i64], [i64], scCheckSubLfkSpec, true⟩
  , ⟨"sc_match_bb_path_bound", [i64, i64, i64, i64, i64], [i64], scMatchBbPathBoundSpec, true⟩
  , ⟨"sc_check_bb_leaf", [i64, i64, i64, i64, i64, i64], [i64], scCheckBbLeafSpec, true⟩
  , ⟨"sc_check_sub_lia_bb", [i64, i64], [i64], scCheckSubLiaBbSpec, true⟩ ]

/-- `18`-row specification table aligned 1-to-1 with `SubBvpLrat.fns`. -/
def subBvpLratSpecs : List SpecEntry :=
  [ ⟨"sc_bv_read_monom", [i64, i64, i64, i64, i64, i64], [i64], scBvReadMonomSpec, true⟩
  , ⟨"sc_bv_accum_expr", [i64, i64, i64, i64, i64, i64], [i64], scBvAccumExprSpec, true⟩
  , ⟨"sc_bv_neg_poly_acc", [i64, i64, i64, i64], [i64], scBvNegPolyAccSpec, true⟩
  , ⟨"sc_bv_check_poly_match", [i64, i64, i64, i64, i64], [i64], scBvCheckPolyMatchSpec, true⟩
  , ⟨"sc_bv_check_diff_eq", [i64, i64, i64, i64, i64], [i64], scBvCheckDiffEqSpec, true⟩
  , ⟨"sc_bv_lit_matches_hyp", [i64, i64, i64, i64, i64, i64], [i64], scBvLitMatchesHypSpec, true⟩
  , ⟨"sc_bv_justify_hyp", [i64, i64, i64, i64, i64], [i64], scBvJustifyHypSpec, true⟩
  , ⟨"sc_bv_check_sop", [i64, i64, i64, i64, i64, i64], [i64], scBvCheckSopSpec, true⟩
  , ⟨"sc_bv_match_goal_lit", [i64, i64, i64, i64, i64, i64], [i64], scBvMatchGoalLitSpec, true⟩
  , ⟨"sc_bv_justify_goal", [i64, i64, i64, i64, i64], [i64], scBvJustifyGoalSpec, true⟩
  , ⟨"sc_check_sub_bvp", [i64, i64], [i64], scCheckSubBvpSpec, true⟩
  , ⟨"sc_lrat_is_ws", [i64], [i64], scLratIsWsSpec, true⟩
  , ⟨"sc_lrat_skip_ws_comments",[i64, i64], [i64], scLratSkipWsCommentsSpec, true⟩
  , ⟨"sc_lrat_parse_nat", [i64, i64, i64], [i64], scLratParseNatSpec, true⟩
  , ⟨"sc_lrat_parse_clause", [i64, i64, i64, i64, i64, i64], [i64], scLratParseClauseSpec, true⟩
  , ⟨"sc_lrat_lit_in_clause", [i64, i64, i64, i64, i64, i64], [i64], scLratLitInClauseSpec, true⟩
  , ⟨"sc_lrat_formula_entails_cl", [i64, i64, i64, i64, i64, i64], [i64],
      scLratFormulaEntailsClSpec, true⟩
  , ⟨"sc_check_sub_lrat", [i64, i64], [i64], scCheckSubLratSpec, true⟩ ]

/-- `1`-row specification table aligned with `driver_fns` (`sundance_check_bytes`). -/
def driverSpecs : List SpecEntry :=
  [ ⟨"sundance_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      sundanceCheckBytesSpec, true⟩ ]

/-- Complete `68`-row specification table aligned 1-to-1 with `sundanceCheckNewFns`. -/
def sundanceCheckNewSpecs : List SpecEntry :=
  validateSpecs ++ rulesSpecs ++ subCcLfkSpecs ++ subBvpLratSpecs ++ driverSpecs

/-- Complete contract environment for `sundanceCheckModule` (`59` reused + `68` Sundance fns). -/
def sundanceCheckEnv : Env :=
  Env.override (sundanceCheckNewFns.map Fn.name)
    (Env.ofTable sundanceCheckNewSpecs) subCheckersEnv

end -- @[expose] public section

public section

theorem validateSpecs_sigs :
    validateSpecs.map SpecEntry.sig = Validate.fns.map Fn.sig := rfl

theorem rulesSpecs_sigs :
    rulesSpecs.map SpecEntry.sig = Rules.fns.map Fn.sig := rfl

theorem subCcLfkSpecs_sigs :
    subCcLfkSpecs.map SpecEntry.sig = SubCcLfk.fns.map Fn.sig := rfl

theorem subBvpLratSpecs_sigs :
    subBvpLratSpecs.map SpecEntry.sig = SubBvpLrat.fns.map Fn.sig := rfl

theorem driverSpecs_sigs :
    driverSpecs.map SpecEntry.sig = driver_fns.map Fn.sig := rfl

theorem sundanceCheckNewSpecs_sigs :
    sundanceCheckNewSpecs.map SpecEntry.sig = sundanceCheckNewFns.map Fn.sig := rfl

theorem sundanceCheckNewSpecs_names :
    sundanceCheckNewSpecs.map SpecEntry.name = sundanceCheckNewFns.map Fn.name :=
  names_eq_of_sigs_eq sundanceCheckNewSpecs_sigs

theorem sundanceCheckNewSpecs_nodup :
    (sundanceCheckNewSpecs.map SpecEntry.name).Nodup := by
  have hnd := Module.fns_namesNodup_of_checkAcyclic sundanceCheckModule_checkAcyclic
  simp only [sundanceCheckModule, sundanceCheckFns, List.map_append, List.nodup_append] at hnd
  rw [sundanceCheckNewSpecs_names]
  exact hnd.2.1

theorem sundanceCheckNewSpecs_noExit :
    sundanceCheckNewSpecs.all SpecEntry.noExit = true := rfl

theorem sundanceCheckNewFns_disj_sub :
    ∀ fn ∈ sundanceSubCheckerFns, fn.name ∉ sundanceCheckNewFns.map Fn.name := by
  have hnd := Module.fns_namesNodup_of_checkAcyclic sundanceCheckModule_checkAcyclic
  simp only [sundanceCheckModule, sundanceCheckFns, List.map_append, List.nodup_append] at hnd
  intro fn hfn hmem
  exact hnd.2.2 fn.name (List.mem_map.mpr ⟨fn, hfn, rfl⟩) fn.name hmem rfl

theorem sundanceCheckEnv_agreesSubCheckers : AgreesSubCheckers sundanceCheckEnv := by
  intro fn hfn xs m Q X
  exact Env.override_neg (sundanceCheckNewFns_disj_sub fn hfn)

theorem sundanceCheckEnv_sat_new : sundanceCheckEnv.Sat sundanceCheckNewSpecs := by
  refine Env.Sat.override_new (Env.Sat.ofTable_self sundanceCheckNewSpecs_nodup) fun e he => ?_
  rw [← sundanceCheckNewSpecs_names]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-! ## Sub-table Projections & O(1) Capability Extractors -/

theorem sat_validate {Γ : Env} (h : Γ.Sat sundanceCheckNewSpecs) : Γ.Sat validateSpecs :=
  (((h.left).left).left).left

theorem sat_rules {Γ : Env} (h : Γ.Sat sundanceCheckNewSpecs) : Γ.Sat rulesSpecs :=
  (((h.left).left).left).right

theorem sat_subCcLfk {Γ : Env} (h : Γ.Sat sundanceCheckNewSpecs) : Γ.Sat subCcLfkSpecs :=
  ((h.left).left).right

theorem sat_subBvpLrat {Γ : Env} (h : Γ.Sat sundanceCheckNewSpecs) : Γ.Sat subBvpLratSpecs :=
  (h.left).right

theorem sat_driver {Γ : Env} (h : Γ.Sat sundanceCheckNewSpecs) : Γ.Sat driverSpecs :=
  h.right

theorem sat_has_get {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl)
    (i : Nat) {e : SpecEntry} (he : tbl[i]? = some e) (hX : Spec.XFree e.spec) :
    Γ.Has e.name e.spec :=
  Env.Sat.has h (List.mem_of_getElem? he) hX

-- Validate (0..28)
theorem has_sc_align8 {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_align8" scAlign8Spec := sat_has_get h 0 rfl scAlign8Spec_xfree

theorem has_sc_rd32 {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_rd32" scRd32Spec := sat_has_get h 1 rfl scRd32Spec_xfree

theorem has_sc_rd64 {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_rd64" scRd64Spec := sat_has_get h 2 rfl scRd64Spec_xfree

theorem has_sc_is_valid_node_op {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_is_valid_node_op" scIsValidNodeOpSpec :=
  sat_has_get h 3 rfl scIsValidNodeOpSpec_xfree

theorem has_sc_is_valid_step_op {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_is_valid_step_op" scIsValidStepOpSpec :=
  sat_has_get h 4 rfl scIsValidStepOpSpec_xfree

theorem has_sc_prob_section_off {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_prob_section_off" scProbSectionOffSpec :=
  sat_has_get h 5 rfl scProbSectionOffSpec_xfree

theorem has_sc_cert_section_off {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_cert_section_off" scCertSectionOffSpec :=
  sat_has_get h 6 rfl scCertSectionOffSpec_xfree

theorem has_sc_find_step_off {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_find_step_off" scFindStepOffSpec :=
  sat_has_get h 7 rfl scFindStepOffSpec_xfree

theorem has_sc_validate_sorts {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_sorts" scValidateSortsSpec :=
  sat_has_get h 8 rfl scValidateSortsSpec_xfree

theorem has_sc_validate_syms {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_syms" scValidateSymsSpec :=
  sat_has_get h 9 rfl scValidateSymsSpec_xfree

theorem has_sc_validate_ids_lt {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec :=
  sat_has_get h 10 rfl scValidateIdsLtSpec_xfree

theorem has_sc_validate_prob_nodes {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_prob_nodes" scValidateProbNodesSpec :=
  sat_has_get h 11 rfl scValidateProbNodesSpec_xfree

theorem has_sc_validate_dt {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_dt" scValidateDtSpec :=
  sat_has_get h 12 rfl scValidateDtSpec_xfree

theorem has_sc_dt_has_dtid {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_dt_has_dtid" scDtHasDtidSpec :=
  sat_has_get h 13 rfl scDtHasDtidSpec_xfree

theorem has_sc_dt_sym_count {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_dt_sym_count" scDtSymCountSpec :=
  sat_has_get h 14 rfl scDtSymCountSpec_xfree

theorem has_sc_dt_validate_ctor {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_dt_validate_ctor" scDtValidateCtorSpec :=
  sat_has_get h 15 rfl scDtValidateCtorSpec_xfree

theorem has_sc_dt_sort_inhab {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_dt_sort_inhab" scDtSortInhabSpec :=
  sat_has_get h 16 rfl scDtSortInhabSpec_xfree

theorem has_sc_dt_ctor_inhab {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_dt_ctor_inhab" scDtCtorInhabSpec :=
  sat_has_get h 17 rfl scDtCtorInhabSpec_xfree

theorem has_sc_validate_dt_decls {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_dt_decls" scValidateDtDeclsSpec :=
  sat_has_get h 18 rfl scValidateDtDeclsSpec_xfree

theorem has_sc_validate_prob_ext_closed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_prob_ext_closed" scValidateProbExtClosedSpec :=
  sat_has_get h 19 rfl scValidateProbExtClosedSpec_xfree

theorem has_sc_validate_cert_nodes {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_cert_nodes" scValidateCertNodesSpec :=
  sat_has_get h 20 rfl scValidateCertNodesSpec_xfree

theorem has_sc_validate_steps {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_steps" scValidateStepsSpec :=
  sat_has_get h 21 rfl scValidateStepsSpec_xfree

theorem has_sc_check_lit_typed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_lit_typed" scCheckLitTypedSpec :=
  sat_has_get h 22 rfl scCheckLitTypedSpec_xfree

theorem has_sc_read_nat_lit {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_read_nat_lit" scReadNatLitSpec :=
  sat_has_get h 23 rfl scReadNatLitSpec_xfree

theorem has_sc_check_pool_kinds_eq {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_pool_kinds_eq" scCheckPoolKindsEqSpec :=
  sat_has_get h 24 rfl scCheckPoolKindsEqSpec_xfree

theorem has_sc_check_pool_sorts_eq {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_pool_sorts_eq" scCheckPoolSortsEqSpec :=
  sat_has_get h 25 rfl scCheckPoolSortsEqSpec_xfree

theorem has_sc_check_pool_bv_concat {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_pool_bv_concat" scCheckPoolBvConcatSpec :=
  sat_has_get h 26 rfl scCheckPoolBvConcatSpec_xfree

theorem has_sc_check_binder_pool {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_binder_pool" scCheckBinderPoolSpec :=
  sat_has_get h 27 rfl scCheckBinderPoolSpec_xfree

theorem has_sc_check_dt_tester_sym {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_dt_tester_sym" scCheckDtTesterSymSpec :=
  sat_has_get h 28 rfl scCheckDtTesterSymSpec_xfree

theorem has_sc_check_inline1_typed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_inline1_typed" scCheckInline1TypedSpec :=
  sat_has_get h 29 rfl scCheckInline1TypedSpec_xfree

theorem has_sc_check_inline2_typed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_inline2_typed" scCheckInline2TypedSpec :=
  sat_has_get h 30 rfl scCheckInline2TypedSpec_xfree

theorem has_sc_check_pooled_typed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_pooled_typed" scCheckPooledTypedSpec :=
  sat_has_get h 31 rfl scCheckPooledTypedSpec_xfree

theorem has_sc_check_node_typed_one {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_node_typed_one" scCheckNodeTypedOneSpec :=
  sat_has_get h 32 rfl scCheckNodeTypedOneSpec_xfree

theorem has_sc_check_prob_typed {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec :=
  sat_has_get h 33 rfl scCheckProbTypedSpec_xfree

theorem has_sc_validate_prob' {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_prob" scValidateProbSpec :=
  sat_has_get h 34 rfl scValidateProbSpec_xfree

theorem has_sc_validate_cert' {Γ : Env} (h : Γ.Sat validateSpecs) :
    Γ.Has "sc_validate_cert" scValidateCertSpec :=
  sat_has_get h 35 rfl scValidateCertSpec_xfree

-- Rules (0..15)
theorem has_sc_match_not {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_match_not" scMatchNotSpec := sat_has_get h 0 rfl scMatchNotSpec_xfree

theorem has_sc_unwrap_not {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_unwrap_not" scUnwrapNotSpec := sat_has_get h 1 rfl scUnwrapNotSpec_xfree

theorem has_sc_is_fact_proven {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_is_fact_proven" scIsFactProvenSpec :=
  sat_has_get h 2 rfl scIsFactProvenSpec_xfree

theorem has_sc_child_in_op {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_child_in_op" scChildInOpSpec := sat_has_get h 3 rfl scChildInOpSpec_xfree

theorem has_sc_check_tseitin_2lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_tseitin_2lit" scCheckTseitin2LitSpec :=
  sat_has_get h 4 rfl scCheckTseitin2LitSpec_xfree

theorem has_sc_check_tseitin_3lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_tseitin_3lit" scCheckTseitin3LitSpec :=
  sat_has_get h 5 rfl scCheckTseitin3LitSpec_xfree

theorem has_sc_check_tseitin_nary {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_tseitin_nary" scCheckTseitinNarySpec :=
  sat_has_get h 6 rfl scCheckTseitinNarySpec_xfree

theorem has_sc_check_tseitin' {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_tseitin" scCheckTseitinSpec :=
  sat_has_get h 7 rfl scCheckTseitinSpec_xfree

theorem has_sc_dt_find_ctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_dt_find_ctor" scDtFindCtorSpec := sat_has_get h 8 rfl scDtFindCtorSpec_xfree

theorem has_sc_dt_find_pair {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_dt_find_pair" scDtFindPairSpec := sat_has_get h 9 rfl scDtFindPairSpec_xfree

theorem has_sc_dt_term_ctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_dt_term_ctor" scDtTermCtorSpec := sat_has_get h 10 rfl scDtTermCtorSpec_xfree

theorem has_sc_check_dt_split {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_dt_split" scCheckDtSplitSpec :=
  sat_has_get h 11 rfl scCheckDtSplitSpec_xfree

theorem has_sc_check_dt_core {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_dt_core" scCheckDtCoreSpec :=
  sat_has_get h 12 rfl scCheckDtCoreSpec_xfree

theorem has_sc_check_dt_cycle {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_dt_cycle" scCheckDtCycleSpec :=
  sat_has_get h 13 rfl scCheckDtCycleSpec_xfree

theorem has_sc_check_subst_iter {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_subst_iter" scCheckSubstIterSpec :=
  sat_has_get h 14 rfl scCheckSubstIterSpec_xfree

theorem has_sc_check_dt_quant' {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "sc_check_dt_quant" scCheckDtQuantSpec :=
  sat_has_get h 15 rfl scCheckDtQuantSpec_xfree

-- SubCcLfk (0..13)
theorem has_sc_eq_matches {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_eq_matches" scEqMatchesSpec := sat_has_get h 0 rfl scEqMatchesSpec_xfree

theorem has_sc_lit_justifies_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_lit_justifies_eq" scLitJustifiesEqSpec :=
  sat_has_get h 1 rfl scLitJustifiesEqSpec_xfree

theorem has_sc_justify_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_justify_eq" scJustifyEqSpec := sat_has_get h 2 rfl scJustifyEqSpec_xfree

theorem has_sc_check_sub_cc' {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_check_sub_cc" scCheckSubCcSpec := sat_has_get h 3 rfl scCheckSubCcSpec_xfree

theorem has_sc_lin_mul_i64 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_lin_mul_i64" scLinMulI64Spec :=
  sat_has_get h 4 rfl scLinMulI64Spec_xfree

theorem has_sc_lin_read_const {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_lin_read_const" scLinReadConstSpec :=
  sat_has_get h 5 rfl scLinReadConstSpec_xfree

theorem has_sc_lin_accum_expr {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_lin_accum_expr" scLinAccumExprSpec :=
  sat_has_get h 6 rfl scLinAccumExprSpec_xfree

theorem has_sc_match_lfk_atom {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_match_lfk_atom" scMatchLfkAtomSpec :=
  sat_has_get h 7 rfl scMatchLfkAtomSpec_xfree

theorem has_sc_justify_lfk_hyp {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec :=
  sat_has_get h 8 rfl scJustifyLfkHypSpec_xfree

theorem has_sc_validate_vmap {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_validate_vmap" scValidateVmapSpec :=
  sat_has_get h 9 rfl scValidateVmapSpec_xfree

theorem has_sc_check_ord_edges {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_check_ord_edges" scCheckOrdEdgesSpec :=
  sat_has_get h 10 rfl scCheckOrdEdgesSpec_xfree

theorem has_sc_check_sub_lfk' {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_check_sub_lfk" scCheckSubLfkSpec :=
  sat_has_get h 11 rfl scCheckSubLfkSpec_xfree

theorem has_sc_match_bb_path_bound {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_match_bb_path_bound" scMatchBbPathBoundSpec :=
  sat_has_get h 12 rfl scMatchBbPathBoundSpec_xfree

theorem has_sc_check_bb_leaf {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_check_bb_leaf" scCheckBbLeafSpec :=
  sat_has_get h 13 rfl scCheckBbLeafSpec_xfree

theorem has_sc_check_sub_lia_bb' {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "sc_check_sub_lia_bb" scCheckSubLiaBbSpec :=
  sat_has_get h 14 rfl scCheckSubLiaBbSpec_xfree

-- SubBvpLrat (0..17)
theorem has_sc_bv_read_monom {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_read_monom" scBvReadMonomSpec :=
  sat_has_get h 0 rfl scBvReadMonomSpec_xfree

theorem has_sc_bv_accum_expr {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_accum_expr" scBvAccumExprSpec :=
  sat_has_get h 1 rfl scBvAccumExprSpec_xfree

theorem has_sc_bv_neg_poly_acc {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_neg_poly_acc" scBvNegPolyAccSpec :=
  sat_has_get h 2 rfl scBvNegPolyAccSpec_xfree

theorem has_sc_bv_check_poly_match {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_check_poly_match" scBvCheckPolyMatchSpec :=
  sat_has_get h 3 rfl scBvCheckPolyMatchSpec_xfree

theorem has_sc_bv_check_diff_eq {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_check_diff_eq" scBvCheckDiffEqSpec :=
  sat_has_get h 4 rfl scBvCheckDiffEqSpec_xfree

theorem has_sc_bv_lit_matches_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_lit_matches_hyp" scBvLitMatchesHypSpec :=
  sat_has_get h 5 rfl scBvLitMatchesHypSpec_xfree

theorem has_sc_bv_justify_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_justify_hyp" scBvJustifyHypSpec :=
  sat_has_get h 6 rfl scBvJustifyHypSpec_xfree

theorem has_sc_bv_check_sop {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_check_sop" scBvCheckSopSpec :=
  sat_has_get h 7 rfl scBvCheckSopSpec_xfree

theorem has_sc_bv_match_goal_lit {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_match_goal_lit" scBvMatchGoalLitSpec :=
  sat_has_get h 8 rfl scBvMatchGoalLitSpec_xfree

theorem has_sc_bv_justify_goal {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_bv_justify_goal" scBvJustifyGoalSpec :=
  sat_has_get h 9 rfl scBvJustifyGoalSpec_xfree

theorem has_sc_check_sub_bvp' {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_check_sub_bvp" scCheckSubBvpSpec :=
  sat_has_get h 10 rfl scCheckSubBvpSpec_xfree

theorem has_sc_lrat_is_ws {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_is_ws" scLratIsWsSpec :=
  sat_has_get h 11 rfl scLratIsWsSpec_xfree

theorem has_sc_lrat_skip_ws_comments {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec :=
  sat_has_get h 12 rfl scLratSkipWsCommentsSpec_xfree

theorem has_sc_lrat_parse_nat {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_parse_nat" scLratParseNatSpec :=
  sat_has_get h 13 rfl scLratParseNatSpec_xfree

theorem has_sc_lrat_parse_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_parse_clause" scLratParseClauseSpec :=
  sat_has_get h 14 rfl scLratParseClauseSpec_xfree

theorem has_sc_lrat_lit_in_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_lit_in_clause" scLratLitInClauseSpec :=
  sat_has_get h 15 rfl scLratLitInClauseSpec_xfree

theorem has_sc_lrat_formula_entails_cl {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_lrat_formula_entails_cl" scLratFormulaEntailsClSpec :=
  sat_has_get h 16 rfl scLratFormulaEntailsClSpec_xfree

theorem has_sc_check_sub_lrat' {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "sc_check_sub_lrat" scCheckSubLratSpec :=
  sat_has_get h 17 rfl scCheckSubLratSpec_xfree

-- Driver (0)
theorem has_sundance_check_bytes' {Γ : Env} (h : Γ.Sat driverSpecs) :
    Γ.Has "sundance_check_bytes" sundanceCheckBytesSpec :=
  sat_has_get h 0 rfl sundanceCheckBytesSpec_xfree

end

end LeanQbe.T.Examples.Sundance.Proofs.Lib
