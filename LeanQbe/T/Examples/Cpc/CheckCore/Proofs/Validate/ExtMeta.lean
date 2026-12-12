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

`extSpecs_sigs`, `sat_has_at`, and `has_*` lookup theorems for the 66-function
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

private theorem list_mem_of_getElem? {α : Type _} :
    ∀ {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → x ∈ xs
  | _ :: _, 0, _, h => (Option.some.inj h) ▸ List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (list_mem_of_getElem? h)

public section

/-- Indexed `O(1)` proof-term helper for `Env.Sat` lookup without unfolding the full table. -/
theorem sat_has_at {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl) (i : Nat)
    {e : SpecEntry} (hget : tbl[i]? = some e) (hxf : e.spec.XFree) :
    Γ.Has e.name e.spec :=
  h.has (list_mem_of_getElem? hget) hxf

/-- Canonical 66-entry specification table for `cpcValidateExtMod`. -/
@[expose] def extSpecs : List SpecEntry :=
  Validate.specs ++ extSuffixSpecs

theorem extSpecs_sigs : extSpecs.map SpecEntry.sig = cpcValidateExtMod.fns.map Fn.sig := rfl

theorem sat_validate_of_ext {Γ : Env} (h : Γ.Sat extSpecs) : Γ.Sat Validate.specs :=
  fun e he => h e (List.mem_append_left _ he)

theorem has_cpc_gcd64 {Γ : Env} (h : Γ.Sat extSpecs) : Γ.Has "cpc_gcd64" cpcGcd64Spec :=
  sat_has_at h 42 rfl (by xfree)
theorem has_cpc_prob_dt_off {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec :=
  sat_has_at h 43 rfl (by xfree)
theorem has_cpc_prob_hdr_ok_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_prob_hdr_ok_mode" cpcProbHdrOkModeSpec :=
  sat_has_at h 44 rfl (by xfree)
theorem has_cpc_check_one_sort_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_one_sort_mode" cpcCheckOneSortModeSpec :=
  sat_has_at h 45 rfl (by xfree)
theorem has_cpc_check_sort_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec :=
  sat_has_at h 46 rfl (by xfree)
theorem has_cpc_check_sym_kind_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sym_kind_mode" cpcCheckSymKindModeSpec :=
  sat_has_at h 47 rfl (by xfree)
theorem has_cpc_check_sym_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec :=
  sat_has_at h 48 rfl (by xfree)
theorem has_cpc_dt_decl_count {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_decl_count" cpcDtDeclCountSpec :=
  sat_has_at h 49 rfl (by xfree)
theorem has_cpc_dt_find_decl_idx {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec :=
  sat_has_at h 50 rfl (by xfree)
theorem has_cpc_dt_sym_uses {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec :=
  sat_has_at h 51 rfl (by xfree)
theorem has_cpc_dt_check_ctor {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_check_ctor" cpcDtCheckCtorSpec :=
  sat_has_at h 52 rfl (by xfree)
theorem has_cpc_dt_ctor_inhab {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_dt_ctor_inhab" cpcDtCtorInhabSpec :=
  sat_has_at h 53 rfl (by xfree)
theorem has_cpc_validate_dt {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_dt" cpcValidateDtSpec :=
  sat_has_at h 54 rfl (by xfree)
theorem has_cpc_check_real_lit {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_real_lit" cpcCheckRealLitSpec :=
  sat_has_at h 55 rfl (by xfree)
theorem has_cpc_check_op_real {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_op_real" cpcCheckOpRealSpec :=
  sat_has_at h 56 rfl (by xfree)
theorem has_cpc_is_var_sym_node {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_is_var_sym_node" cpcIsVarSymNodeSpec :=
  sat_has_at h 57 rfl (by xfree)
theorem has_cpc_check_node_dt_quant {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_dt_quant" cpcCheckNodeDtQuantSpec :=
  sat_has_at h 58 rfl (by xfree)
theorem has_cpc_check_node_sym_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_sym_mode" cpcCheckNodeSymModeSpec :=
  sat_has_at h 59 rfl (by xfree)
theorem has_cpc_check_one_node_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_one_node_mode" cpcCheckOneNodeModeSpec :=
  sat_has_at h 60 rfl (by xfree)
theorem has_cpc_check_node_table_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec :=
  sat_has_at h 61 rfl (by xfree)
theorem has_cpc_validate_prob_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_prob_mode" cpcValidateProbModeSpec :=
  sat_has_at h 62 rfl (by xfree)
theorem has_cpc_validate_cert_core_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_cert_core_mode" cpcValidateCertCoreModeSpec :=
  sat_has_at h 63 rfl (by xfree)
theorem has_cpc_validate_cert_mode {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec :=
  sat_has_at h 64 rfl (by xfree)
theorem has_cpc_validate_dag_sundance {Γ : Env} (h : Γ.Sat extSpecs) :
    Γ.Has "cpc_validate_dag_sundance" cpcValidateDagSundanceSpec :=
  sat_has_at h 65 rfl (by xfree)

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
