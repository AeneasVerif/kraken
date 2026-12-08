/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta

/-!
# Extended Validator Specification Meta-Theorems (`Cpc.CheckCore.Proofs.Validate.ExtMeta`)

`*_xfree`, `extSpecs_sigs`, `extSpecs_nodup`, and `has_*` lookup theorems for the 66-function
`cpcValidateExtMod` (`42` base functions + `24` mode-parameterized `Real`/`DT`/`Quant` functions),
kept outside `Spec/` to preserve 100% `[P-Spec]` purity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

public section

theorem cpcGcd64Spec_xfree : cpcGcd64Spec.XFree := by xfree
theorem cpcProbDtOffSpec_xfree : cpcProbDtOffSpec.XFree := by xfree
theorem cpcProbHdrOkModeSpec_xfree : cpcProbHdrOkModeSpec.XFree := by xfree
theorem cpcCheckOneSortModeSpec_xfree : cpcCheckOneSortModeSpec.XFree := by xfree
theorem cpcCheckSortTableModeSpec_xfree : cpcCheckSortTableModeSpec.XFree := by xfree
theorem cpcCheckSymKindModeSpec_xfree : cpcCheckSymKindModeSpec.XFree := by xfree
theorem cpcCheckSymTableModeSpec_xfree : cpcCheckSymTableModeSpec.XFree := by xfree
theorem cpcDtDeclCountSpec_xfree : cpcDtDeclCountSpec.XFree := by xfree
theorem cpcDtFindDeclIdxSpec_xfree : cpcDtFindDeclIdxSpec.XFree := by xfree
theorem cpcDtSymUsesSpec_xfree : cpcDtSymUsesSpec.XFree := by xfree
theorem cpcDtCheckCtorSpec_xfree : cpcDtCheckCtorSpec.XFree := by xfree
theorem cpcDtCtorInhabSpec_xfree : cpcDtCtorInhabSpec.XFree := by xfree
theorem cpcValidateDtSpec_xfree : cpcValidateDtSpec.XFree := by xfree
theorem cpcCheckRealLitSpec_xfree : cpcCheckRealLitSpec.XFree := by xfree
theorem cpcCheckOpRealSpec_xfree : cpcCheckOpRealSpec.XFree := by xfree
theorem cpcIsVarSymNodeSpec_xfree : cpcIsVarSymNodeSpec.XFree := by xfree
theorem cpcCheckNodeDtQuantSpec_xfree : cpcCheckNodeDtQuantSpec.XFree := by xfree
theorem cpcCheckNodeSymModeSpec_xfree : cpcCheckNodeSymModeSpec.XFree := by xfree
theorem cpcCheckOneNodeModeSpec_xfree : cpcCheckOneNodeModeSpec.XFree := by xfree
theorem cpcCheckNodeTableModeSpec_xfree : cpcCheckNodeTableModeSpec.XFree := by xfree
theorem cpcValidateProbModeSpec_xfree : cpcValidateProbModeSpec.XFree := by xfree
theorem cpcValidateCertCoreModeSpec_xfree : cpcValidateCertCoreModeSpec.XFree := by xfree
theorem cpcValidateCertModeSpec_xfree : cpcValidateCertModeSpec.XFree := by xfree
theorem cpcValidateDagSundanceSpec_xfree : cpcValidateDagSundanceSpec.XFree := by xfree

/-- Canonical 66-entry specification table for `cpcValidateExtMod`. -/
@[expose] def extSpecs : List SpecEntry :=
  Validate.specs ++ extSuffixSpecs

theorem extSpecs_sigs : extSpecs.map SpecEntry.sig = cpcValidateExtMod.fns.map Fn.sig := rfl

theorem extSpecs_nodup : (extSpecs.map SpecEntry.name).Nodup := by decide

theorem sat_validate_of_ext {Γ : Env} (h : Γ.Sat extSpecs) : Γ.Sat Validate.specs :=
  fun e he => h e (List.mem_append_left _ he)

theorem has_cpc_gcd64 {Γ : Env} (h : Γ.Sat extSpecs) : Γ.Has "cpc_gcd64" cpcGcd64Spec :=
  h.has (e := ⟨"cpc_gcd64", [i64, i64], [i64], cpcGcd64Spec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcGcd64Spec_xfree

theorem has_cpc_prob_dt_off {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec :=
  h.has (e := ⟨"cpc_prob_dt_off", [i64], [i64], cpcProbDtOffSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcProbDtOffSpec_xfree

theorem has_cpc_prob_hdr_ok_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_prob_hdr_ok_mode" cpcProbHdrOkModeSpec :=
  h.has (e := ⟨"cpc_prob_hdr_ok_mode", [i64, i64, i64], [i64], cpcProbHdrOkModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcProbHdrOkModeSpec_xfree

theorem has_cpc_check_one_sort_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_one_sort_mode" cpcCheckOneSortModeSpec :=
  h.has (e := ⟨"cpc_check_one_sort_mode", [i64, i32, i32, i64], [i64],
    cpcCheckOneSortModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckOneSortModeSpec_xfree

theorem has_cpc_check_sort_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec :=
  h.has (e := ⟨"cpc_check_sort_table_mode", [i64, i32, i32, i64], [i64],
    cpcCheckSortTableModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckSortTableModeSpec_xfree

theorem has_cpc_check_sym_kind_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sym_kind_mode" cpcCheckSymKindModeSpec :=
  h.has (e := ⟨"cpc_check_sym_kind_mode", [i32, i64], [i64], cpcCheckSymKindModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckSymKindModeSpec_xfree

theorem has_cpc_check_sym_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec :=
  h.has (e := ⟨"cpc_check_sym_table_mode", [i64, i64, i32, i64], [i64],
    cpcCheckSymTableModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckSymTableModeSpec_xfree

theorem has_cpc_dt_decl_count {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_decl_count" cpcDtDeclCountSpec :=
  h.has (e := ⟨"cpc_dt_decl_count", [i64, i32], [i64], cpcDtDeclCountSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcDtDeclCountSpec_xfree

theorem has_cpc_dt_find_decl_idx {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec :=
  h.has (e := ⟨"cpc_dt_find_decl_idx", [i64, i64, i32, i32], [i64], cpcDtFindDeclIdxSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcDtFindDeclIdxSpec_xfree

theorem has_cpc_dt_sym_uses {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec :=
  h.has (e := ⟨"cpc_dt_sym_uses", [i64, i32, i32], [i64], cpcDtSymUsesSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcDtSymUsesSpec_xfree

theorem has_cpc_dt_check_ctor {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_check_ctor" cpcDtCheckCtorSpec :=
  h.has (e := ⟨"cpc_dt_check_ctor", [i64, i64, i32, i32, i64], [i64], cpcDtCheckCtorSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcDtCheckCtorSpec_xfree

theorem has_cpc_dt_ctor_inhab {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_ctor_inhab" cpcDtCtorInhabSpec :=
  h.has (e := ⟨"cpc_dt_ctor_inhab", [i64, i64, i32, i32, i64], [i64], cpcDtCtorInhabSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcDtCtorInhabSpec_xfree

theorem has_cpc_validate_dt {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_dt" cpcValidateDtSpec :=
  h.has (e := ⟨"cpc_validate_dt", [i64], [i64], cpcValidateDtSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcValidateDtSpec_xfree

theorem has_cpc_check_real_lit {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_real_lit" cpcCheckRealLitSpec :=
  h.has (e := ⟨"cpc_check_real_lit", [i64, i32, i32, i32], [i64], cpcCheckRealLitSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckRealLitSpec_xfree

theorem has_cpc_check_op_real {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_op_real" cpcCheckOpRealSpec :=
  h.has (e := ⟨"cpc_check_op_real", [i64, i64, i32, i32, i32, i64], [i64],
    cpcCheckOpRealSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckOpRealSpec_xfree

theorem has_cpc_is_var_sym_node {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_is_var_sym_node" cpcIsVarSymNodeSpec :=
  h.has (e := ⟨"cpc_is_var_sym_node", [i64, i64, i32], [i64], cpcIsVarSymNodeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcIsVarSymNodeSpec_xfree

theorem has_cpc_check_node_dt_quant {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_dt_quant" cpcCheckNodeDtQuantSpec :=
  h.has (e := ⟨"cpc_check_node_dt_quant", [i64, i64, i32, i32], [i64],
    cpcCheckNodeDtQuantSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckNodeDtQuantSpec_xfree

theorem has_cpc_check_node_sym_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_sym_mode" cpcCheckNodeSymModeSpec :=
  h.has (e := ⟨"cpc_check_node_sym_mode", [i64, i64, i32, i32, i64], [i64],
    cpcCheckNodeSymModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckNodeSymModeSpec_xfree

theorem has_cpc_check_one_node_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_one_node_mode" cpcCheckOneNodeModeSpec :=
  h.has (e := ⟨"cpc_check_one_node_mode", [i64, i64, i32, i32, i64], [i64],
    cpcCheckOneNodeModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckOneNodeModeSpec_xfree

theorem has_cpc_check_node_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec :=
  h.has (e := ⟨"cpc_check_node_table_mode", [i64, i64, i32, i32, i64], [i64],
    cpcCheckNodeTableModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcCheckNodeTableModeSpec_xfree

theorem has_cpc_validate_prob_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_prob_mode" cpcValidateProbModeSpec :=
  h.has (e := ⟨"cpc_validate_prob_mode", [i64, i64, i64], [i64], cpcValidateProbModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcValidateProbModeSpec_xfree

theorem has_cpc_validate_cert_core_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_cert_core_mode" cpcValidateCertCoreModeSpec :=
  h.has (e := ⟨"cpc_validate_cert_core_mode", [i64, i64, i64, i64, i64], [i64],
    cpcValidateCertCoreModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcValidateCertCoreModeSpec_xfree

theorem has_cpc_validate_cert_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec :=
  h.has (e := ⟨"cpc_validate_cert_mode", [i64, i64, i64, i64, i64], [i64],
    cpcValidateCertModeSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcValidateCertModeSpec_xfree

theorem has_cpc_validate_dag_sundance {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_dag_sundance" cpcValidateDagSundanceSpec :=
  h.has (e := ⟨"cpc_validate_dag_sundance", [i64, i64, i64, i64, i64, i64], [i64],
    cpcValidateDagSundanceSpec, true⟩)
    (by simp [extSpecs, extSuffixSpecs]) cpcValidateDagSundanceSpec_xfree

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
