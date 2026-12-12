/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta

/-!
# Theory-of-Arrays Rule Specification Meta-Theorems (`Cpc.CheckCore.Proofs.Rules.ArrayMeta`)

`*_xfree`, `rulesArraySpecs_sigs`, `rulesArraySpecs_nodup`, and `has_cpc_arr_*` /
`has_cpc_check_array` lookup extractors for the 14-function `cpc_rules_array_fns` segment, kept
outside `Spec/` to preserve 100% `[P-Spec]` purity and out of `RulesSubMeta.lean` to keep every file
well below `2,500` LOC.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs

private theorem has_at {Γ : Env} {specs : List SpecEntry} (h : Γ.Sat specs)
    (k : Nat) {nm : String} {as bs : List Ty} {sp : Spec as bs}
    (hget : specs[k]? = some ⟨nm, as, bs, sp, true⟩)
    (hxf : sp.XFree) : Γ.Has nm sp :=
  h.has (List.mem_of_getElem? hget) hxf

public section

theorem cpcArrOrHasLitSpec_xfree : cpcArrOrHasLitSpec.XFree := by xfree
theorem cpcArrJustifyEqSpec_xfree : cpcArrJustifyEqSpec.XFree := by xfree
theorem cpcArrEqOrJustSpec_xfree : cpcArrEqOrJustSpec.XFree := by xfree
theorem cpcArrFindPosEqSpec_xfree : cpcArrFindPosEqSpec.XFree := by xfree
theorem cpcArrVerifyRow1DirSpec_xfree : cpcArrVerifyRow1DirSpec.XFree := by xfree
theorem cpcArrCheckRow1Spec_xfree : cpcArrCheckRow1Spec.XFree := by xfree
theorem cpcArrMatchRow2DirSpec_xfree : cpcArrMatchRow2DirSpec.XFree := by xfree
theorem cpcArrTryRow2LitSpec_xfree : cpcArrTryRow2LitSpec.XFree := by xfree
theorem cpcArrFindRow2CandSpec_xfree : cpcArrFindRow2CandSpec.XFree := by xfree
theorem cpcArrVerifyRow2Spec_xfree : cpcArrVerifyRow2Spec.XFree := by xfree
theorem cpcArrTryExtLitSpec_xfree : cpcArrTryExtLitSpec.XFree := by xfree
theorem cpcArrFindExtCandSpec_xfree : cpcArrFindExtCandSpec.XFree := by xfree
theorem cpcArrVerifyExtSpec_xfree : cpcArrVerifyExtSpec.XFree := by xfree
theorem cpcCheckArraySpec_xfree : cpcCheckArraySpec.XFree := by xfree

theorem rulesArraySpecs_sigs :
    rulesArraySpecs.map SpecEntry.sig = cpc_rules_array_fns.map Fn.sig := rfl

theorem rulesArraySpecs_nodup : (rulesArraySpecs.map SpecEntry.name).Nodup := by decide

theorem has_cpc_arr_or_has_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_or_has_lit" cpcArrOrHasLitSpec := has_at h 0 rfl cpcArrOrHasLitSpec_xfree

theorem has_cpc_arr_justify_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec := has_at h 1 rfl cpcArrJustifyEqSpec_xfree

theorem has_cpc_arr_eq_or_just {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec := has_at h 2 rfl cpcArrEqOrJustSpec_xfree

theorem has_cpc_arr_find_pos_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_pos_eq" cpcArrFindPosEqSpec := has_at h 3 rfl cpcArrFindPosEqSpec_xfree

theorem has_cpc_arr_verify_row1_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_row1_dir" cpcArrVerifyRow1DirSpec :=
  has_at h 4 rfl cpcArrVerifyRow1DirSpec_xfree

theorem has_cpc_arr_check_row1 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_check_row1" cpcArrCheckRow1Spec := has_at h 5 rfl cpcArrCheckRow1Spec_xfree

theorem has_cpc_arr_match_row2_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec :=
  has_at h 6 rfl cpcArrMatchRow2DirSpec_xfree

theorem has_cpc_arr_try_row2_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_try_row2_lit" cpcArrTryRow2LitSpec :=
  has_at h 7 rfl cpcArrTryRow2LitSpec_xfree

theorem has_cpc_arr_find_row2_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_row2_cand" cpcArrFindRow2CandSpec :=
  has_at h 8 rfl cpcArrFindRow2CandSpec_xfree

theorem has_cpc_arr_verify_row2 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_row2" cpcArrVerifyRow2Spec := has_at h 9 rfl cpcArrVerifyRow2Spec_xfree

theorem has_cpc_arr_try_ext_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_try_ext_lit" cpcArrTryExtLitSpec := has_at h 10 rfl cpcArrTryExtLitSpec_xfree

theorem has_cpc_arr_find_ext_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_ext_cand" cpcArrFindExtCandSpec :=
  has_at h 11 rfl cpcArrFindExtCandSpec_xfree

theorem has_cpc_arr_verify_ext {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_ext" cpcArrVerifyExtSpec := has_at h 12 rfl cpcArrVerifyExtSpec_xfree

theorem has_cpc_check_array {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_check_array" cpcCheckArraySpec := has_at h 13 rfl cpcCheckArraySpec_xfree

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
