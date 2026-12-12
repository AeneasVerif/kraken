/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Src.Minimize
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_minimize_mark` (`Proofs.Minimize.kissat_minimize_mark`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

private theorem mm_zext32_and_ne0 {a b : BitVec 8}
    (h : (a.setWidth 32 &&& b.setWidth 32) ≠ 0#32) : (a &&& b) ≠ 0#8 := by
  intro h0; apply h; rw [← BitVec.setWidth_and, h0]; rfl

private theorem mm_zext32_and_eq0 {a b : BitVec 8}
    (h : (a.setWidth 32 &&& b.setWidth 32) = 0#32) : (a &&& b) = 0#8 := by
  have := congrArg (BitVec.setWidth 8) h; simpa using this

private theorem mm_zext32_eq0 {a : BitVec 8} (h : a.setWidth 32 = 0#32) : a = 0#8 := by
  have := congrArg (BitVec.setWidth 8) h; simpa using this

private theorem mm_zext32_ne0 {a : BitVec 8} (h : a.setWidth 32 ≠ 0#32) : a ≠ 0#8 :=
  fun h0 => h (by rw [h0]; rfl)

private theorem mm_or_zero_tag (tag : BitVec 8) :
    ((0#8).setWidth 32 ||| tag.setWidth 32).setWidth 8 = tag := by
  revert tag; decide

/-- WP soundness proof for `kissat_minimize_mark` against `kissatMinimizeMarkSpec`. -/
public theorem kissat_minimize_mark_wp (Γ : Env) :
    ∀ xs m Q X, kissatMinimizeMarkSpec xs m Q X →
      Func.wp Γ kissat_minimize_mark_body xs m Q X := by
  rintro ⟨hp, v, tag, ⟨⟩⟩ m Q X ⟨h, mrk, mclr, R, hcv_lt, hmrk_len, hmclr_len, hm, hQ⟩
  have hv_mod : v.toNat % 2 ^ 64 = v.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))
  unfold Func.wp kissat_minimize_mark_body
  sym =>
    fsteps
    · ftactic =>
        have hoob : h.cur_vars.toNat ≤ v.toNat := by
          have h1 : h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rwa [hv_mod] at h1
        simp only [minMarkHdr, minMarkMrk, minMarkMclr, hoob, true_or, ↓reduceIte]
        exact hm
    · ftactic =>
        have hnot_oob : ¬ h.cur_vars.toNat ≤ v.toNat := by
          have h1 : ¬ h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rwa [hv_mod] at h1
        have hv_mrk : v.toNat < mrk.length := by omega
        have hne : (mrk[v.toNat]?.getD 0#8 &&& tag) ≠ 0#8 := by
          have hraw : ((mrk[v.toNat]).setWidth 32 &&& tag.setWidth 32) ≠ 0#32 := by
            assumption
          rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some]
          exact mm_zext32_and_ne0 hraw
        simp only [minMarkHdr, minMarkMrk, minMarkMclr, hnot_oob, hne, or_true, ↓reduceIte,
          ne_eq, not_false_eq_true]
        exact hm
    · ftactic =>
        have hnot_oob : ¬ h.cur_vars.toNat ≤ v.toNat := by
          have h1 : ¬ h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rwa [hv_mod] at h1
        have hv_mrk : v.toNat < mrk.length := by omega
        have hcur0' : mrk[v.toNat]'hv_mrk = 0#8 := by
          have hraw : (mrk[v.toNat]).setWidth 32 = 0#32 := by assumption
          exact mm_zext32_eq0 hraw
        have hcur0 : mrk[v.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some, hcur0']
        have hcl_lt : h.min_clr_len.toNat < h.cur_vars.toNat := by assumption
        simp only [minMarkHdr, minMarkMrk, minMarkMclr, hnot_oob, hcur0, BitVec.zero_and,
          BitVec.zero_or, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hcl_lt, and_self]
        have hbv_v : BitVec.ofNat 32 v.toNat = v := by simp
        have hset : ((mrk[v.toNat]'hv_mrk).setWidth 32 ||| tag.setWidth 32).setWidth 8 = tag := by
          rw [hcur0']; exact mm_or_zero_tag tag
        rw [hbv_v, ← hset]
        framecalc
    · ftactic =>
        have hnot_oob : ¬ h.cur_vars.toNat ≤ v.toNat := by
          have h1 : ¬ h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rwa [hv_mod] at h1
        have hv_mrk : v.toNat < mrk.length := by omega
        have hcur0' : mrk[v.toNat]'hv_mrk = 0#8 := by
          have hraw : (mrk[v.toNat]).setWidth 32 = 0#32 := by assumption
          exact mm_zext32_eq0 hraw
        have hcur0 : mrk[v.toNat]?.getD 0#8 = 0#8 := by
          rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some, hcur0']
        have hcl_ge : ¬ h.min_clr_len.toNat < h.cur_vars.toNat := by assumption
        simp only [minMarkHdr, minMarkMrk, minMarkMclr, hnot_oob, hcur0, BitVec.zero_and,
          BitVec.zero_or, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hcl_ge, and_false]
        have hset : ((mrk[v.toNat]'hv_mrk).setWidth 32 ||| tag.setWidth 32).setWidth 8 = tag := by
          rw [hcur0']; exact mm_or_zero_tag tag
        rw [← hset]
        framecalc
    · ftactic =>
        have hnot_oob : ¬ h.cur_vars.toNat ≤ v.toNat := by
          have h1 : ¬ h.cur_vars.toNat ≤ v.toNat % 2 ^ 64 := by assumption
          rwa [hv_mod] at h1
        have hv_mrk : v.toNat < mrk.length := by omega
        have hget : mrk[v.toNat]?.getD 0#8 = mrk[v.toNat]'hv_mrk := by
          rw [List.getElem?_eq_getElem hv_mrk, Option.getD_some]
        have hcur_nz : mrk[v.toNat]?.getD 0#8 ≠ 0#8 := by
          have hraw : (mrk[v.toNat]).setWidth 32 ≠ 0#32 := by assumption
          rw [hget]; exact mm_zext32_ne0 hraw
        have htag0 : (mrk[v.toNat]?.getD 0#8 &&& tag) = 0#8 := by
          have hraw : ((mrk[v.toNat]).setWidth 32 &&& tag.setWidth 32) = 0#32 := by
            assumption
          rw [hget]; exact mm_zext32_and_eq0 hraw
        have hcond : (h.cur_vars.toNat ≤ v.toNat ∨ (mrk[v.toNat]?.getD 0#8 &&& tag) ≠ 0#8) =
            False := by simp [hnot_oob, htag0]
        simp only [minMarkHdr, minMarkMrk, minMarkMclr, hcond, ↓reduceIte, hcur_nz, false_and]
        rw [hget, ← bv8_or_zext32_trunc8 (mrk[v.toNat]'hv_mrk) tag]
        framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
