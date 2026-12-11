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
    Γ.Has "cpc_arr_or_has_lit" cpcArrOrHasLitSpec :=
  h.has (e := ⟨"cpc_arr_or_has_lit", [i64, i64, i32, i32, i32, i32], [i64],
    cpcArrOrHasLitSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrOrHasLitSpec_xfree

theorem has_cpc_arr_justify_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_justify_eq" cpcArrJustifyEqSpec :=
  h.has (e := ⟨"cpc_arr_justify_eq", [i64, i64, i32, i32, i32], [i64],
    cpcArrJustifyEqSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrJustifyEqSpec_xfree

theorem has_cpc_arr_eq_or_just {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_eq_or_just" cpcArrEqOrJustSpec :=
  h.has (e := ⟨"cpc_arr_eq_or_just", [i64, i64, i32, i32], [i64],
    cpcArrEqOrJustSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrEqOrJustSpec_xfree

theorem has_cpc_arr_find_pos_eq {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_pos_eq" cpcArrFindPosEqSpec :=
  h.has (e := ⟨"cpc_arr_find_pos_eq", [i64, i64, i32], [i32],
    cpcArrFindPosEqSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrFindPosEqSpec_xfree

theorem has_cpc_arr_verify_row1_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_row1_dir" cpcArrVerifyRow1DirSpec :=
  h.has (e := ⟨"cpc_arr_verify_row1_dir", [i64, i64, i32, i32], [i64],
    cpcArrVerifyRow1DirSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrVerifyRow1DirSpec_xfree

theorem has_cpc_arr_check_row1 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_check_row1" cpcArrCheckRow1Spec :=
  h.has (e := ⟨"cpc_arr_check_row1", [i64, i64, i32], [i64],
    cpcArrCheckRow1Spec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrCheckRow1Spec_xfree

theorem has_cpc_arr_match_row2_dir {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_match_row2_dir" cpcArrMatchRow2DirSpec :=
  h.has (e := ⟨"cpc_arr_match_row2_dir", [i64, i64, i32, i32], [i64],
    cpcArrMatchRow2DirSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrMatchRow2DirSpec_xfree

theorem has_cpc_arr_try_row2_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_try_row2_lit" cpcArrTryRow2LitSpec :=
  h.has (e := ⟨"cpc_arr_try_row2_lit", [i64, i64, i32], [i64],
    cpcArrTryRow2LitSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrTryRow2LitSpec_xfree

theorem has_cpc_arr_find_row2_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_row2_cand" cpcArrFindRow2CandSpec :=
  h.has (e := ⟨"cpc_arr_find_row2_cand", [i64, i64, i32], [i64],
    cpcArrFindRow2CandSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrFindRow2CandSpec_xfree

theorem has_cpc_arr_verify_row2 {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_row2" cpcArrVerifyRow2Spec :=
  h.has (e := ⟨"cpc_arr_verify_row2", [i64, i64, i32, i32], [i64],
    cpcArrVerifyRow2Spec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrVerifyRow2Spec_xfree

theorem has_cpc_arr_try_ext_lit {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_try_ext_lit" cpcArrTryExtLitSpec :=
  h.has (e := ⟨"cpc_arr_try_ext_lit", [i64, i64, i32], [i64],
    cpcArrTryExtLitSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrTryExtLitSpec_xfree

theorem has_cpc_arr_find_ext_cand {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_find_ext_cand" cpcArrFindExtCandSpec :=
  h.has (e := ⟨"cpc_arr_find_ext_cand", [i64, i64, i32], [i64],
    cpcArrFindExtCandSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrFindExtCandSpec_xfree

theorem has_cpc_arr_verify_ext {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_arr_verify_ext" cpcArrVerifyExtSpec :=
  h.has (e := ⟨"cpc_arr_verify_ext", [i64, i64, i32, i32], [i64],
    cpcArrVerifyExtSpec, true⟩)
    (by simp [rulesArraySpecs]) cpcArrVerifyExtSpec_xfree

theorem has_cpc_check_array {Γ : Env} (h : Γ.Sat rulesArraySpecs) :
    Γ.Has "cpc_check_array" cpcCheckArraySpec :=
  h.has (e := ⟨"cpc_check_array", [i64, i64, i64], [i64], cpcCheckArraySpec, true⟩)
    (by simp [rulesArraySpecs]) cpcCheckArraySpec_xfree

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
