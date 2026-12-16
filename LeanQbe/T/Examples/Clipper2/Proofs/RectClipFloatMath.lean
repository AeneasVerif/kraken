/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.RectClip
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.RectClipMath
import LeanQbe.T.Examples.Clipper2.Proofs.RectClipArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.RectClipFloatMath: Track B (Part 2) machine-checked
  IEEE-754 binary64 (`IsIEEE64Rounding`) tangential error bounds for axis-aligned
  `GetSegmentIntersection` and `GetLineIntersectPt`-based `GetSegmentIntersection` in
  `LeanQbe.T.Examples.Clipper2.Ref.RectClip`.
  Proves:
  1. `rectClipAxisIntersectF64_tangential_bound`: universal IEEE-754 binary64 tangential error
     bound `≤ 1/2 + 7 * B / 2^53` for `|c| ≤ B ≤ 2^52` (and `≤ 1/2` when `28 * B^2 < 2^53`).
  2. `rectClipGetLineF64_tangential_bound`: honest IEEE-754 binary64 tangential error bound
     `≤ 1/2 + 10 * B / 2^53` (and `≤ 1/2` when `40 * B^2 < 2^53`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Int`/`Rat` Helpers & Binary64 Constant Bounds -/

private theorem rcf_i_sub_ne {a b : Int} (h : a ≠ b) : a - b ≠ 0 :=
  fun hz => h (Int.eq_of_sub_eq_zero hz)
private theorem rcf_i_min_eq_l {a b : Int} (h : a ≤ b) : min a b = a := ite_eq_left h
private theorem rcf_i_min_eq_r {a b : Int} (h : b ≤ a) : min a b = b := by
  change (if a ≤ b then a else b) = b
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h1 h else ite_eq_right h1
private theorem rcf_i_max_eq_r {a b : Int} (h : a ≤ b) : max a b = b := ite_eq_left h
private theorem rcf_i_max_eq_l {a b : Int} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  exact if h1 : a ≤ b then ite_eq_left h1 ▸ Int.le_antisymm h h1 else ite_eq_right h1
private theorem rcf_i_natAbs_of_nonpos {a : Int} (h : a ≤ 0) : (a.natAbs : Int) = -a := by
  rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos h)
private theorem rcf_i_bounds_of_natAbs {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    -(B : Int) ≤ x ∧ x ≤ (B : Int) := by
  have hi : (x.natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr h
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx] at hi
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg B)) hx, hi⟩
  · have hnp : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    rw [rcf_i_natAbs_of_nonpos hnp] at hi
    have h1 := Int.neg_le_neg hi; rw [Int.neg_neg] at h1
    exact ⟨h1, Int.le_trans hnp (Int.natCast_nonneg B)⟩
private theorem rcf_i_natAbs_le_of_bounds {x : Int} {B : Nat}
    (h1 : -(B : Int) ≤ x) (h2 : x ≤ (B : Int)) : x.natAbs ≤ B := by
  by_cases hx : 0 ≤ x
  · exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg hx]; exact h2)
  · have hnp : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    exact Int.ofNat_le.mp (by
      rw [rcf_i_natAbs_of_nonpos hnp]
      have h3 := Int.neg_le_neg h1; rwa [Int.neg_neg] at h3)
private theorem rcf_i_sub_natAbs_le {a b : Int} {B : Nat} (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B) :
    (a - b).natAbs ≤ 2 * B := by
  rcases rcf_i_bounds_of_natAbs ha with ⟨ha1, ha2⟩
  rcases rcf_i_bounds_of_natAbs hb with ⟨hb1, hb2⟩
  have h2B : ((2 * B : Nat) : Int) = (B : Int) + (B : Int) := by
    rw [Int.natCast_mul]; change (2 : Int) * (B : Int) = _; exact Int.two_mul _
  apply rcf_i_natAbs_le_of_bounds
  · rw [h2B, Int.neg_add, Int.sub_eq_add_neg]; exact Int.add_le_add ha1 (Int.neg_le_neg hb2)
  · rw [h2B, Int.sub_eq_add_neg]
    have hnb : -b ≤ (B : Int) := by have := Int.neg_le_neg hb1; rwa [Int.neg_neg] at this
    exact Int.add_le_add ha2 hnb

private theorem rcf_rat_int_ne_zero {n : Int} (h : n ≠ 0) : (n : Rat) ≠ 0 :=
  fun heq => h (Rat.intCast_inj.mp (by rw [heq]; rfl))
private theorem rcf_rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem rcf_rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem rcf_rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
private theorem rcf_rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
private theorem rcf_rat_add_div (a b c : Rat) : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
private theorem rcf_rat_mul_div (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem rcf_rat_div_mul (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, rcf_rat_mul_right_comm]
private theorem rcf_rat_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc a,
    Rat.mul_comm b⁻¹ (c * _), Rat.mul_assoc c, Rat.mul_comm d⁻¹ b⁻¹, ← Rat.mul_assoc a c,
    Rat.mul_assoc]
private theorem rcf_rat_one_add_div {a b : Rat} (hb : b ≠ 0) : (1 : Rat) + a / b = (b + a) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.add_mul, Rat.mul_inv_cancel _ hb]
private theorem rcf_rat_one_sub_div {a b : Rat} (hb : b ≠ 0) : (1 : Rat) - a / b = (b - a) / b := by
  rw [Rat.div_def, Rat.div_def, rcf_rat_sub_mul, Rat.mul_inv_cancel _ hb]

private theorem rc_ratAbs_sub_le (a b c : Rat) :
    ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
      ← Rat.add_assoc (-b) b, Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]; exact ratAbs_add_le (a - b) (b - c)

private theorem rc_rat_div_le_div {a b c : Rat} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (Rat.le_of_lt (Rat.inv_pos.mpr hc))

private theorem rc_rat_div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rc_rat_div_le_div_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  rw [← Rat.intCast_natCast a, ← Rat.intCast_natCast b, ← Rat.intCast_natCast c,
    ← Rat.intCast_natCast d]
  exact rat_div_le_div (Int.natCast_pos.mpr hb) (Int.natCast_pos.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)

private theorem rc_rat_div_le_nat {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  rw [← Rat.intCast_natCast a, ← Rat.intCast_natCast b, ← Rat.intCast_natCast c]
  exact rat_div_le_int (Int.natCast_pos.mpr hb)
    (by rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr h)

private theorem rc_int_abs_le_rat {x : Int} {B : Nat} (h : x.natAbs ≤ B) :
    ratAbs (x : Rat) ≤ (B : Rat) := by
  rw [ratAbs_intCast]; exact rat_natCast_le h

private theorem rc_int_abs_ge1 {x : Int} (hx : x ≠ 0) : (1 : Rat) ≤ ratAbs (x : Rat) := by
  rw [ratAbs_intCast]; exact rat_natCast_le (Int.natAbs_pos.mpr hx)

private theorem rc_nat_pow2_mul_le (a m k n : Nat) (h1 : a ≤ 2 ^ m) (h2 : m + k ≤ n) :
    a * 2 ^ k ≤ 2 ^ n := by
  have h3 : a * 2 ^ k ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
  rw [← Nat.pow_add] at h3
  exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) h2)

private theorem rc_f64_const_bounds :
    (0 : Rat) < f64Eps ∧
    f64Eps ≤ (1 : Rat) / 1000 ∧
    f64SubnormalHalfUlp ≤ (1 : Rat) / 1000 * f64Eps * f64Eps ∧
    ((2^200 : Nat) : Rat) ≤ f64MaxFinite := by
  have h2_53 : (0 : Rat) < ((2^53 : Nat) : Rat) := rat_pow2_pos 53
  have h1000 : (0 : Rat) < ((1000 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
  refine ⟨by unfold f64Eps; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr h2_53, ?_, ?_, ?_⟩
  · unfold f64Eps; rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact rat_inv_le_inv h1000 (rat_natCast_le (by decide))
  · unfold f64SubnormalHalfUlp f64Eps
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul]
    have hinv : (1000 : Rat)⁻¹ * ((2^53 : Nat) : Rat)⁻¹ * ((2^53 : Nat) : Rat)⁻¹ =
        (((2^53 : Nat) : Rat) * (((2^53 : Nat) : Rat) * (1000 : Rat)))⁻¹ := by
      rw [Rat.inv_mul_rev, Rat.inv_mul_rev]
    rw [hinv]
    have hnat1 : 1000 * 2^53 ≤ 2^63 := rc_nat_pow2_mul_le 1000 10 53 63 (by decide) (by decide)
    have hnat2 : 2^53 * (2^53 * 1000) ≤ 2^1075 := by
      rw [Nat.mul_comm (2^53) 1000, Nat.mul_comm (2^53)]
      exact rc_nat_pow2_mul_le (1000 * 2^53) 63 53 1075 hnat1 (by decide)
    have hcast : ((2^53 : Nat) : Rat) * (((2^53 : Nat) : Rat) * (1000 : Rat)) ≤
        ((2^1075 : Nat) : Rat) := by
      have h1000c : (1000 : Rat) = ((1000 : Nat) : Rat) := rfl
      rw [h1000c]; simpa only [Rat.natCast_mul] using rat_natCast_le hnat2
    exact rat_inv_le_inv (Rat.mul_pos h2_53 (Rat.mul_pos h2_53 h1000)) hcast
  · unfold f64MaxFinite
    have h1 : 2^200 ≤ 2^971 :=
      Nat.pow_le_pow_right (n := 2) (i := 200) (j := 971) (by decide) (by decide)
    have h3 : 2^200 ≤ (2^53 - 1) * 2^971 := by
      have h4 := Nat.mul_le_mul (by decide : 1 ≤ 2^53 - 1) h1; rwa [Nat.one_mul] at h4
    rw [← Rat.natCast_mul]; exact rat_natCast_le h3

private theorem rc_le_f64Max_of_pow2 {x : Rat} {k : Nat} (hk : k ≤ 200)
    (hx : ratAbs x ≤ ((2^k : Nat) : Rat)) : ratAbs x ≤ f64MaxFinite :=
  Rat.le_trans hx (Rat.le_trans (rat_pow2_le hk) rc_f64_const_bounds.2.2.2)

private theorem rc_f64_eta_100u : f64SubnormalHalfUlp ≤ (1 : Rat) / 100 * f64Eps := by
  rcases rc_f64_const_bounds with ⟨hu_pos, hu_le, heta_le, _⟩
  have hu1 : f64Eps ≤ (1 : Rat) := Rat.le_trans hu_le
    (rc_rat_div_le_nat (a := 1) (b := 1000) (c := 1) (by decide) (by decide))
  have hsm : (1 : Rat) / 1000 * f64Eps ≤ (1 : Rat) / 100 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hu1
      (rc_rat_div_nn (@Rat.natCast_nonneg 1) (Rat.natCast_pos (a := 1000).mpr (by decide)))
    rw [Rat.mul_one] at hm
    exact Rat.le_trans hm (rc_rat_div_le_div_nat (a := 1) (b := 1000) (c := 1) (d := 100)
      (by decide) (by decide) (by decide))
  exact Rat.le_trans heta_le (Rat.mul_le_mul_of_nonneg_right hsm (Rat.le_of_lt hu_pos))

/-! ## 1. Rounding Sub-Gap & Floating-Point Interpolation Error -/

private theorem rc_round_sub_gap {B : Nat} {M D : Int} {vFl : Rat}
    (hDpos : 0 < D) (hDle : D ≤ 2 * (B : Int))
    (herr : ratAbs (vFl - (M : Rat) / (D : Rat)) < (1 : Rat) / ((4 * B : Nat) : Rat)) :
    ratAbs ((roundEvenRat vFl : Rat) - (M : Rat) / (D : Rat)) ≤ (1 : Rat) / 2 := by
  let n := roundEvenRat vFl
  have hr : ratAbs ((n : Rat) - vFl) ≤ (1 : Rat) / 2 :=
    ratAbs_le_iff.mpr (roundEvenRat_error_le_half vFl)
  have htri : ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) ≤
      ratAbs ((n : Rat) - vFl) + ratAbs (vFl - (M : Rat) / (D : Rat)) :=
    rc_ratAbs_sub_le (n : Rat) vFl ((M : Rat) / (D : Rat))
  have hlt1 : ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) <
      (1 : Rat) / 2 + (1 : Rat) / ((4 * B : Nat) : Rat) :=
    rat_lt_of_le_of_lt htri
      (rat_lt_of_le_of_lt (Rat.add_le_add_right.mpr hr) (Rat.add_lt_add_left.mpr herr))
  have h2D_pos_i : 0 < 2 * D := Int.mul_pos (by decide) hDpos
  have h2D_pos : (0 : Rat) < ((2 * D : Int) : Rat) := Rat.intCast_pos.mpr h2D_pos_i
  have h2D_le : ((2 * D : Int) : Rat) ≤ ((4 * B : Nat) : Rat) := by
    rw [← Rat.intCast_natCast]; apply rat_intCast_le
    have hm := Int.mul_le_mul_of_nonneg_left hDle (by decide : (0 : Int) ≤ 2)
    rw [← Int.mul_assoc] at hm
    have h4 : (2 * 2 : Int) * (B : Int) = ((4 * B : Nat) : Int) := by rw [Int.natCast_mul]; rfl
    rwa [h4] at hm
  have h4B_inv : (1 : Rat) / ((4 * B : Nat) : Rat) ≤ (1 : Rat) / ((2 * D : Int) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    exact rat_inv_le_inv h2D_pos h2D_le
  have hlt2 : ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) <
      (1 : Rat) / 2 + (1 : Rat) / ((2 * D : Int) : Rat) :=
    rat_lt_of_lt_of_le hlt1 (rat_add_le_add Rat.le_refl h4B_inv)
  have hmul_lt := Rat.mul_lt_mul_of_pos_right hlt2 h2D_pos
  have hD_ne : (D : Rat) ≠ 0 := rcf_rat_int_ne_zero (Int.ne_of_gt hDpos)
  have h2D_ne : ((2 * D : Int) : Rat) ≠ 0 := rcf_rat_int_ne_zero (Int.ne_of_gt h2D_pos_i)
  have h2q : ((2 : Int) : Rat) = 2 := rfl
  have hL_eq : ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) * ((2 * D : Int) : Rat) =
      ratAbs (((2 * D * n - 2 * M : Int) : Rat)) := by
    rw [← ratAbs_of_nonneg (Rat.le_of_lt h2D_pos), ← ratAbs_mul]; congr 1
    rw [Rat.div_def, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_mul, h2q, rcf_rat_sub_mul, Rat.mul_comm (n : Rat), Rat.mul_assoc (M : Rat),
      rcf_rat_mul_left_comm (D : Rat)⁻¹ 2, Rat.inv_mul_cancel _ hD_ne, Rat.mul_one,
      Rat.mul_comm (M : Rat) 2]
  have hR_eq : ((1 : Rat) / 2 + (1 : Rat) / ((2 * D : Int) : Rat)) * ((2 * D : Int) : Rat) =
      ((D + 1 : Int) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.intCast_add, Rat.intCast_one,
      Rat.add_mul, Rat.inv_mul_cancel _ h2D_ne, Rat.intCast_mul, h2q, ← Rat.mul_assoc,
      Rat.inv_mul_cancel _ (by decide : (2 : Rat) ≠ 0), Rat.one_mul]
  rw [hL_eq, hR_eq] at hmul_lt
  have hint_le : -(D : Int) ≤ 2 * D * n - 2 * M ∧ 2 * D * n - 2 * M ≤ D := by
    have ha := ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs ((2 * D * n - 2 * M : Int) : Rat)))
    have hlt_l : -((D + 1 : Int) : Rat) < ((2 * D * n - 2 * M : Int) : Rat) :=
      rat_lt_of_lt_of_le (Rat.neg_lt_neg hmul_lt) ha.1
    have hlt_r : ((2 * D * n - 2 * M : Int) : Rat) < ((D + 1 : Int) : Rat) :=
      rat_lt_of_le_of_lt ha.2 hmul_lt
    rw [← Rat.intCast_neg] at hlt_l
    have hi1 : -(D : Int) ≤ 2 * D * n - 2 * M := by
      have := Int.add_one_le_iff.mpr (Rat.intCast_lt_intCast.mp hlt_l)
      rwa [Int.neg_add, Int.add_assoc, Int.add_comm (-1) 1, ← Int.sub_eq_add_neg, Int.sub_self,
        Int.add_zero] at this
    exact ⟨hi1, Int.le_of_lt_add_one (Rat.intCast_lt_intCast.mp hlt_r)⟩
  have hle_scaled : ratAbs (((2 * D * n - 2 * M : Int) : Rat)) ≤ (D : Rat) := by
    rw [ratAbs_le_iff]
    have i1 := rat_intCast_le hint_le.1; rw [Rat.intCast_neg] at i1
    exact ⟨i1, rat_intCast_le hint_le.2⟩
  rw [← hL_eq] at hle_scaled
  have hdiv := rc_rat_div_le_div h2D_pos hle_scaled
  have hL2 : ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) * ((2 * D : Int) : Rat) /
      ((2 * D : Int) : Rat) = ratAbs ((n : Rat) - (M : Rat) / (D : Rat)) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ h2D_ne, Rat.mul_one]
  have hR2 : (D : Rat) / ((2 * D : Int) : Rat) = (1 : Rat) / 2 := by
    rw [Rat.div_def, Rat.div_def, Rat.intCast_mul, h2q, Rat.inv_mul_rev, ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ hD_ne]
  rwa [hL2, hR2] at hdiv

private theorem rc_f64_interp_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (B : Nat) (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    (av bv : Int) (hav : av.natAbs ≤ B) (hbv : bv.natAbs ≤ B)
    (tExact tFl Ct : Rat) (ht0 : 0 < tExact) (ht1 : tExact < 1)
    (hCt0 : 0 ≤ Ct) (hCt4 : Ct ≤ 4)
    (ht_err : ratAbs (tFl - tExact) ≤ Ct * f64Eps) :
    let vExact : Rat := (av : Rat) + tExact * ((bv - av : Int) : Rat)
    let vFl : Rat := fadd64 rn (av : Rat) (fmul64 rn tFl ((bv - av : Int) : Rat))
    ratAbs (vFl - vExact) ≤ (2 * Ct + (31 : Rat) / 10) * (B : Rat) * f64Eps := by
  dsimp only
  rcases rc_f64_const_bounds with ⟨hu_pos, hu_le, heta_le, _⟩
  have hu_nn := Rat.le_of_lt hu_pos
  have hB_nn : (0 : Rat) ≤ (B : Rat) := Rat.natCast_nonneg
  have hB_le52 : (B : Rat) ≤ ((2^52 : Nat) : Rat) := rat_natCast_le hB52
  have h1000p : (0 : Rat) < (1000 : Rat) := Rat.natCast_pos.mpr (by decide)
  have h1000ne : (1000 : Rat) ≠ 0 := Rat.ne_of_gt h1000p
  have heta_Bu : f64SubnormalHalfUlp ≤ (1 : Rat) / 1000 * (B : Rat) * f64Eps := by
    have h1 : f64Eps ≤ (1 : Rat) := Rat.le_trans hu_le
      (rc_rat_div_le_nat (a := 1) (b := 1000) (c := 1) (by decide) (by decide))
    exact Rat.le_trans heta_le (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 (rat_natCast_le hB1))
        (rc_rat_div_nn (@Rat.natCast_nonneg 1) h1000p)) hu_nn)
  have hdv_abs : ratAbs ((bv - av : Int) : Rat) ≤ (2 : Rat) * (B : Rat) := by
    have h2 : ((2 : Nat) : Rat) = 2 := rfl
    simpa only [Rat.natCast_mul, h2] using rc_int_abs_le_rat (rcf_i_sub_natAbs_le hbv hav)
  have htFl_abs : ratAbs tFl ≤ (1004 : Rat) / 1000 := by
    have h1 := ratAbs_add_le tExact (tFl - tExact)
    rw [Rat.add_comm tExact, Rat.sub_add_cancel, ratAbs_of_nonneg (Rat.le_of_lt ht0)] at h1
    have h2 : Ct * f64Eps ≤ (4 : Rat) / 1000 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hu_le (@Rat.natCast_nonneg 4)
      rw [rcf_rat_mul_div, Rat.mul_one] at hm
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hCt4 hu_nn) hm
    have h3 : (1 : Rat) + (4 : Rat) / 1000 = (1004 : Rat) / 1000 := by
      rw [rcf_rat_one_add_div h1000ne,
        show (1000 : Rat) + 4 = 1004 from (Rat.natCast_add 1000 4).symm]
    exact Rat.le_trans h1 (h3 ▸ rat_add_le_add (Rat.le_of_lt ht1) (Rat.le_trans ht_err h2))
  have hprod_abs : ratAbs (tFl * ((bv - av : Int) : Rat)) ≤ (2008 : Rat) / 1000 * (B : Rat) := by
    rw [ratAbs_mul]
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right htFl_abs (ratAbs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdv_abs (rc_rat_div_nn (@Rat.natCast_nonneg 1004) h1000p))
    have hre : (1004 : Rat) / 1000 * ((2 : Rat) * (B : Rat)) = (2008 : Rat) / 1000 * (B : Rat) := by
      rw [← Rat.mul_assoc, rcf_rat_div_mul,
        show (1004 : Rat) * 2 = 2008 from (Rat.natCast_mul 1004 2).symm]
    rwa [hre] at h1
  have hprod_fin : ratAbs (tFl * ((bv - av : Int) : Rat)) ≤ f64MaxFinite := by
    apply rc_le_f64Max_of_pow2 (k := 54) (by decide)
    have hle4 := rc_rat_div_le_nat (a := 2008) (b := 1000) (c := 4) (by decide) (by decide)
    have ha := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hle4 hB_nn)
      (Rat.mul_le_mul_of_nonneg_left hB_le52 (@Rat.natCast_nonneg 4))
    have hpow : (4 : Rat) * ((2^52 : Nat) : Rat) = ((2^54 : Nat) : Rat) := by
      change ((4 : Nat) : Rat) * ((2^52 : Nat) : Rat) = _; rw [← Rat.natCast_mul]
    exact Rat.le_trans hprod_abs (hpow ▸ ha)
  let prodFl := fmul64 rn tFl ((bv - av : Int) : Rat)
  have hmul_err1 : ratAbs (prodFl - tFl * ((bv - av : Int) : Rat)) ≤
      (2009 : Rat) / 1000 * (B : Rat) * f64Eps := by
    have hb := hrn.err_bound (tFl * ((bv - av : Int) : Rat)) hprod_fin
    have h1 := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left hprod_abs hu_nn) heta_Bu
    have hre : f64Eps * ((2008 : Rat) / 1000 * (B : Rat)) + (1 : Rat) / 1000 * (B : Rat) * f64Eps =
        (2009 : Rat) / 1000 * (B : Rat) * f64Eps := by
      rw [Rat.mul_comm f64Eps, ← Rat.add_mul, ← Rat.add_mul, rcf_rat_add_div,
        show (2008 : Rat) + 1 = 2009 from (Rat.natCast_add 2008 1).symm]
    exact Rat.le_trans hb (hre ▸ h1)
  have hmul_err2 : ratAbs (tFl * ((bv - av : Int) : Rat) - tExact * ((bv - av : Int) : Rat)) ≤
      2 * Ct * (B : Rat) * f64Eps := by
    rw [← rcf_rat_sub_mul, ratAbs_mul]
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ht_err (ratAbs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdv_abs (Rat.mul_nonneg hCt0 hu_nn))
    have hre : Ct * f64Eps * ((2 : Rat) * (B : Rat)) = 2 * Ct * (B : Rat) * f64Eps := by
      rw [← Rat.mul_assoc, rcf_rat_mul_right_comm Ct f64Eps 2, Rat.mul_comm Ct 2,
        rcf_rat_mul_right_comm (2 * Ct) f64Eps]
    rwa [hre] at h1
  have hprod_tot : ratAbs (prodFl - tExact * ((bv - av : Int) : Rat)) ≤
      (2 * Ct + (2009 : Rat) / 1000) * (B : Rat) * f64Eps := by
    have htri := rc_ratAbs_sub_le prodFl (tFl * ((bv - av : Int) : Rat))
      (tExact * ((bv - av : Int) : Rat))
    have hsum := rat_add_le_add hmul_err1 hmul_err2
    have hre : (2009 : Rat) / 1000 * (B : Rat) * f64Eps + 2 * Ct * (B : Rat) * f64Eps =
        (2 * Ct + (2009 : Rat) / 1000) * (B : Rat) * f64Eps := by
      rw [← Rat.add_mul, ← Rat.add_mul, Rat.add_comm ((2009 : Rat) / 1000)]
    exact Rat.le_trans htri (hre ▸ hsum)
  have hvEx_abs : ratAbs ((av : Rat) + tExact * ((bv - av : Int) : Rat)) ≤ (B : Rat) := by
    have hcvx : (av : Rat) + tExact * ((bv - av : Int) : Rat) =
        ((1 : Rat) - tExact) * (av : Rat) + tExact * (bv : Rat) := by
      rw [Rat.intCast_sub, rcf_rat_mul_sub, rcf_rat_sub_mul, Rat.one_mul,
        Rat.sub_eq_add_neg (av : Rat), Rat.sub_eq_add_neg (tExact * (bv : Rat)),
        Rat.add_comm (tExact * (bv : Rat)), ← Rat.add_assoc]
    rw [hcvx]
    have h1mt : 0 ≤ (1 : Rat) - tExact := (Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt ht1)
    have h1 := ratAbs_add_le (((1 : Rat) - tExact) * (av : Rat)) (tExact * (bv : Rat))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg h1mt, ratAbs_of_nonneg (Rat.le_of_lt ht0)] at h1
    have h2 := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left (rc_int_abs_le_rat hav) h1mt)
      (Rat.mul_le_mul_of_nonneg_left (rc_int_abs_le_rat hbv) (Rat.le_of_lt ht0))
    have hre : ((1 : Rat) - tExact) * (B : Rat) + tExact * (B : Rat) = (B : Rat) := by
      rw [← Rat.add_mul, Rat.sub_add_cancel, Rat.one_mul]
    exact Rat.le_trans h1 (hre ▸ h2)
  have hsum_abs : ratAbs ((av : Rat) + prodFl) ≤ (1011 : Rat) / 1000 * (B : Rat) := by
    have heq : (av : Rat) + prodFl =
        ((av : Rat) + tExact * ((bv - av : Int) : Rat)) +
        (prodFl - tExact * ((bv - av : Int) : Rat)) := by
      rw [Rat.add_assoc, Rat.add_comm (tExact * _), Rat.sub_add_cancel]
    rw [heq]
    have hcoef_u : (2 * Ct + (2009 : Rat) / 1000) * f64Eps ≤ (11 : Rat) / 1000 := by
      have hle11 : 2 * Ct + (2009 : Rat) / 1000 ≤ (11 : Rat) := by
        have h2009 := rc_rat_div_le_nat (a := 2009) (b := 1000) (c := 3) (by decide) (by decide)
        have h2c : 2 * Ct ≤ (8 : Rat) := by
          have h := Rat.mul_le_mul_of_nonneg_left hCt4 (@Rat.natCast_nonneg 2)
          change (2 : Rat) * Ct ≤ (2 : Rat) * (4 : Rat) at h
          rwa [show (2 : Rat) * 4 = 8 from (Rat.natCast_mul 2 4).symm] at h
        exact (show (8 : Rat) + 3 = 11 from (Rat.natCast_add 8 3).symm) ▸ rat_add_le_add h2c h2009
      have hm := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hle11 hu_nn)
        (Rat.mul_le_mul_of_nonneg_left hu_le (@Rat.natCast_nonneg 11))
      rwa [rcf_rat_mul_div, Rat.mul_one] at hm
    have h2 := Rat.mul_le_mul_of_nonneg_right hcoef_u hB_nn
    rw [rcf_rat_mul_right_comm _ f64Eps (B : Rat)] at h2
    have h1011 : (B : Rat) + (11 : Rat) / 1000 * (B : Rat) = (1011 : Rat) / 1000 * (B : Rat) := by
      conv => lhs; arg 1; rw [← Rat.one_mul (B : Rat)]
      rw [← Rat.add_mul, rcf_rat_one_add_div h1000ne,
        show (1000 : Rat) + 11 = 1011 from (Rat.natCast_add 1000 11).symm]
    exact Rat.le_trans (ratAbs_add_le _ _)
      (Rat.le_trans (rat_add_le_add hvEx_abs hprod_tot) (h1011 ▸ rat_add_le_add Rat.le_refl h2))
  have hsum_fin : ratAbs ((av : Rat) + prodFl) ≤ f64MaxFinite := by
    apply rc_le_f64Max_of_pow2 (k := 53) (by decide)
    have hle2 := rc_rat_div_le_nat (a := 1011) (b := 1000) (c := 2) (by decide) (by decide)
    have ha := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hle2 hB_nn)
      (Rat.mul_le_mul_of_nonneg_left hB_le52 (@Rat.natCast_nonneg 2))
    have hpow : (2 : Rat) * ((2^52 : Nat) : Rat) = ((2^53 : Nat) : Rat) := by
      change ((2 : Nat) : Rat) * ((2^52 : Nat) : Rat) = _; rw [← Rat.natCast_mul]
    exact Rat.le_trans hsum_abs (hpow ▸ ha)
  have hadd_err : ratAbs (fadd64 rn (av : Rat) prodFl - ((av : Rat) + prodFl)) ≤
      (1012 : Rat) / 1000 * (B : Rat) * f64Eps := by
    have hb := hrn.err_bound ((av : Rat) + prodFl) hsum_fin
    have h1 := rat_add_le_add (Rat.mul_le_mul_of_nonneg_left hsum_abs hu_nn) heta_Bu
    have hre : f64Eps * ((1011 : Rat) / 1000 * (B : Rat)) + (1 : Rat) / 1000 * (B : Rat) * f64Eps =
        (1012 : Rat) / 1000 * (B : Rat) * f64Eps := by
      rw [Rat.mul_comm f64Eps, ← Rat.add_mul, ← Rat.add_mul, rcf_rat_add_div,
        show (1011 : Rat) + 1 = 1012 from (Rat.natCast_add 1011 1).symm]
    exact Rat.le_trans hb (hre ▸ h1)
  have htri_fin := rc_ratAbs_sub_le (fadd64 rn (av : Rat) prodFl) ((av : Rat) + prodFl)
    ((av : Rat) + tExact * ((bv - av : Int) : Rat))
  have hsub_eq : ((av : Rat) + prodFl) - ((av : Rat) + tExact * ((bv - av : Int) : Rat)) =
      prodFl - tExact * ((bv - av : Int) : Rat) := by
    rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc,
      Rat.add_left_comm prodFl (-(av : Rat)), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add,
      ← Rat.sub_eq_add_neg]
  rw [hsub_eq] at htri_fin
  have hsum_err := rat_add_le_add hadd_err hprod_tot
  have hcoef_fin : (1012 : Rat) / 1000 + (2009 : Rat) / 1000 ≤ (31 : Rat) / 10 := by
    rw [rcf_rat_add_div, show (1012 : Rat) + 2009 = ((3021 : Nat) : Rat) from
      (Rat.natCast_add 1012 2009).symm]
    exact rc_rat_div_le_div_nat (a := 3021) (b := 1000) (c := 31) (d := 10)
      (by decide) (by decide) (by decide)
  have hsum_re : (1012 : Rat) / 1000 * (B : Rat) * f64Eps +
      (2 * Ct + (2009 : Rat) / 1000) * (B : Rat) * f64Eps =
      (2 * Ct + ((1012 : Rat) / 1000 + (2009 : Rat) / 1000)) * (B : Rat) * f64Eps := by
    rw [← Rat.add_mul, ← Rat.add_mul, Rat.add_comm ((1012 : Rat) / 1000), Rat.add_assoc,
      Rat.add_comm ((2009 : Rat) / 1000)]
  rw [hsum_re] at hsum_err
  exact Rat.le_trans htri_fin (Rat.le_trans hsum_err (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.add_le_add_left (c := 2 * Ct).mpr hcoef_fin) hB_nn) hu_nn))

private theorem rc_f64_t_axis_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (num den : Int) (ht0 : (0 : Rat) < (num : Rat) / (den : Rat))
    (ht1 : (num : Rat) / (den : Rat) < 1) :
    ratAbs (fdiv64 rn (num : Rat) (den : Rat) - (num : Rat) / (den : Rat)) ≤
      (101 : Rat) / 100 * f64Eps := by
  have hu_nn := Rat.le_of_lt rc_f64_const_bounds.1
  let tEx := (num : Rat) / (den : Rat)
  have hfin : ratAbs tEx ≤ f64MaxFinite := rc_le_f64Max_of_pow2 (k := 0) (by decide)
    (by rw [ratAbs_of_nonneg (Rat.le_of_lt ht0)]; exact Rat.le_of_lt ht1)
  have hb := hrn.err_bound tEx hfin
  rw [ratAbs_of_nonneg (Rat.le_of_lt ht0)] at hb
  have h1 : f64Eps * tEx ≤ f64Eps := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt ht1) hu_nn; rwa [Rat.mul_one] at this
  have hre : f64Eps + (1 : Rat) / 100 * f64Eps = (101 : Rat) / 100 * f64Eps := by
    conv => lhs; arg 1; rw [← Rat.one_mul f64Eps]
    rw [← Rat.add_mul, rcf_rat_one_add_div (by decide : (100 : Rat) ≠ 0),
      show (100 : Rat) + 1 = 101 from (Rat.natCast_add 100 1).symm]
  exact Rat.le_trans hb (hre ▸ rat_add_le_add h1 rc_f64_eta_100u)

/-! ## 2. Strict-Crossing Geometry & Final Coordinate Clamping -/

private def StrictCrossI64 (p1 p2 p3 p4 : PointI64) : Prop :=
  let r1 := crossProductSignI64 p1 p3 p4; let r2 := crossProductSignI64 p2 p3 p4
  let r3 := crossProductSignI64 p3 p1 p2; let r4 := crossProductSignI64 p4 p1 p2
  r1 ≠ 0 ∧ r2 ≠ 0 ∧ (decide (r1 > 0) == decide (r2 > 0)) = false ∧
  r3 ≠ 0 ∧ r4 ≠ 0 ∧ (decide (r3 > 0) == decide (r4 > 0)) = false

private abbrev F64AxisPost (B K M : Nat) (p1 p2 p3 p4 ip : PointI64) : Prop :=
  ValidI64 ip ∧
  SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true ∧
  onAxisAlignedEdge ip.toPoint64 p3.toPoint64 p4.toPoint64 ∧
  let (qx, qy) := exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
  (p3.x = p4.x → ip.x = p3.x ∧
    ratAbs ((ip.y.toInt : Rat) - qy) ≤
      (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
    (M * B * B < 2^53 → ratAbs ((ip.y.toInt : Rat) - qy) ≤ (1 : Rat) / 2)) ∧
  (p3.y = p4.y → ip.y = p3.y ∧
    ratAbs ((ip.x.toInt : Rat) - qx) ≤
      (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
    (M * B * B < 2^53 → ratAbs ((ip.x.toInt : Rat) - qx) ≤ (1 : Rat) / 2))

private theorem rc_mul_neg_of_opp {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : (decide (x > 0) == decide (y > 0)) = false) : x * y < 0 := by
  by_cases hxp : x > 0
  · by_cases hyp : y > 0
    · simp only [hxp, hyp, decide_true] at hs; exact Bool.noConfusion hs
    · have hyn : 0 < -y := Int.neg_pos_of_neg (i_lt_of_le_ne (Int.not_lt.mp hyp) hy)
      have hp := Int.mul_pos hxp hyn; rw [Int.mul_neg] at hp
      have h := Int.neg_neg_of_pos hp; rwa [Int.neg_neg] at h
  · have hxn : 0 < -x := Int.neg_pos_of_neg (i_lt_of_le_ne (Int.not_lt.mp hxp) hx)
    by_cases hyp : y > 0
    · have hp := Int.mul_pos hxn hyp; rw [Int.neg_mul] at hp
      have h := Int.neg_neg_of_pos hp; rwa [Int.neg_neg] at h
    · simp only [hxp, hyp, decide_false] at hs; exact Bool.noConfusion hs

private theorem rc_strict_cross_seg_ex {p1 p2 p3 p4 : PointI64}
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (hs : StrictCrossI64 p1 p2 p3 p4) :
    SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true := by
  rw [← segmentsIntersect_iff_exact]; unfold segmentsIntersect; dsimp only
  have hc1 := (rectClip_crossProductSignI64_exact p1 p3 p4 h1 h3 h4).2.2.2.2
  have hc2 := (rectClip_crossProductSignI64_exact p2 p3 p4 h2 h3 h4).2.2.2.2
  have hc3 := (rectClip_crossProductSignI64_exact p3 p1 p2 h3 h1 h2).2.2.2.2
  have hc4 := (rectClip_crossProductSignI64_exact p4 p1 p2 h4 h1 h2).2.2.2.2
  rw [crossProductSign64_cyclic p3.toPoint64 p1.toPoint64 p2.toPoint64,
    crossProductSign64_cyclic p4.toPoint64 p1.toPoint64 p2.toPoint64,
    crossProductSign64_cyclic p1.toPoint64 p3.toPoint64 p4.toPoint64,
    crossProductSign64_cyclic p2.toPoint64 p3.toPoint64 p4.toPoint64,
    ← hc1, ← hc2, ← hc3, ← hc4]
  have hm12 := rc_mul_neg_of_opp hs.1 hs.2.1 hs.2.2.1
  have hm34 := rc_mul_neg_of_opp hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  rw [beq_false_of_ne hs.2.2.2.1, beq_false_of_ne hs.1,
    decide_eq_false (Int.not_lt.mpr (Int.le_of_lt hm34)), decide_eq_true (Int.le_of_lt hm12)]
  rfl

private theorem rc_rat_div_01 {n d : Int} (hn : 0 < n) (hnd : n < d) :
    (0 : Rat) < (n : Rat) / (d : Rat) ∧ (n : Rat) / (d : Rat) < 1 := by
  have hd : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr (Int.lt_trans hn hnd)
  have hinv : (0 : Rat) < (d : Rat)⁻¹ := Rat.inv_pos.mpr hd
  refine ⟨rat_div_pos hn (Int.lt_trans hn hnd), ?_⟩
  have hm := Rat.mul_lt_mul_of_pos_right (rat_intCast_lt hnd) hinv
  rwa [← Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)] at hm

private theorem rc_t01_of_strad {a b e : Int} (h : (a < e ∧ e < b) ∨ (b < e ∧ e < a)) :
    a ≠ b ∧ (0 : Rat) < ((e - a : Int) : Rat) / ((b - a : Int) : Rat) ∧
      ((e - a : Int) : Rat) / ((b - a : Int) : Rat) < 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨Int.ne_of_lt (Int.lt_trans h1 h2), rc_rat_div_01 (Int.sub_pos.mpr h1) ?_⟩
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]; exact Int.add_lt_add_right h2 (-a)
  · have hneg : ((e - a : Int) : Rat) / ((b - a : Int) : Rat) =
        ((a - e : Int) : Rat) / ((a - b : Int) : Rat) := by
      have h0 := rc_rat_div_cancel_mul_left (a := e - a) (b := b - a) (c := -1) (by decide)
      rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_sub, Int.neg_sub] at h0
      exact h0.symm
    rw [hneg]
    refine ⟨Int.ne_of_gt (Int.lt_trans h1 h2), rc_rat_div_01 (Int.sub_pos.mpr h2) ?_⟩
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact Int.add_lt_add_left (Int.neg_lt_neg h1) a

private theorem rc_strict_canon_1d {u1 u2 v1 v2 ua ub va vb uE : Int}
    (hpair : (ua = u1 ∧ ub = u2 ∧ va = v1 ∧ vb = v2) ∨ (ua = u2 ∧ ub = u1 ∧ va = v2 ∧ vb = v1))
    (hlo : min u1 u2 ≤ uE) (hhi : uE ≤ max u1 u2) (hne1 : uE ≠ u1) (hne2 : uE ≠ u2) :
    ua ≠ ub ∧
    (0 : Rat) < ((uE - ua : Int) : Rat) / ((ub - ua : Int) : Rat) ∧
    ((uE - ua : Int) : Rat) / ((ub - ua : Int) : Rat) < 1 ∧
    (va : Rat) + ((uE - ua : Int) : Rat) / ((ub - ua : Int) : Rat) * ((vb - va : Int) : Rat) =
      (v1 : Rat) + ((uE - u1 : Int) : Rat) * ((v2 - v1 : Int) : Rat) /
        ((u2 - u1 : Int) : Rat) := by
  have hstrad : (u1 < uE ∧ uE < u2) ∨ (u2 < uE ∧ uE < u1) := by
    by_cases h12 : u1 ≤ u2
    · rw [rcf_i_min_eq_l h12] at hlo; rw [rcf_i_max_eq_r h12] at hhi
      exact Or.inl ⟨i_lt_of_le_ne hlo hne1.symm, i_lt_of_le_ne hhi hne2⟩
    · have h21 := Int.le_of_lt (Int.not_le.mp h12)
      rw [rcf_i_min_eq_r h21] at hlo; rw [rcf_i_max_eq_l h21] at hhi
      exact Or.inr ⟨i_lt_of_le_ne hlo hne2.symm, i_lt_of_le_ne hhi hne1⟩
  rcases hpair with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases rc_t01_of_strad hstrad with ⟨hne, ht0, ht1⟩
    exact ⟨hne, ht0, ht1, by rw [rcf_rat_div_mul]⟩
  · rcases rc_t01_of_strad hstrad.symm with ⟨hne, ht0, ht1⟩
    refine ⟨hne, ht0, ht1, ?_⟩
    rw [rcf_rat_div_mul, ← Rat.intCast_mul]; exact rc_lerp_swap_eq ub ua vb va uE hne.symm

private theorem rc_canon_pair {p1 p2 a b : PointI64}
    (hcab : canonicalizeSegI64 p1 p2 = (a, b)) :
    (a = p1 ∧ b = p2) ∨ (a = p2 ∧ b = p1) := by
  unfold canonicalizeSegI64 at hcab
  by_cases hc : (decide (p2.y > p1.y) || (p2.y == p1.y && decide (p2.x < p1.x))) = true
  · rw [ite_eq_left hc] at hcab; injection hcab with ha hb; exact Or.inr ⟨ha.symm, hb.symm⟩
  · rw [ite_eq_right hc] at hcab; injection hcab with ha hb; exact Or.inl ⟨ha.symm, hb.symm⟩

private theorem rc_canon_bounds {B : Nat} {p1 p2 a b : PointI64}
    (hcab : canonicalizeSegI64 p1 p2 = (a, b))
    (hp1 : p1.x.toInt.natAbs ≤ B ∧ p1.y.toInt.natAbs ≤ B)
    (hp2 : p2.x.toInt.natAbs ≤ B ∧ p2.y.toInt.natAbs ≤ B) :
    (a.x.toInt.natAbs ≤ B ∧ a.y.toInt.natAbs ≤ B) ∧
    (b.x.toInt.natAbs ≤ B ∧ b.y.toInt.natAbs ≤ B) :=
  (rc_canon_pair hcab).elim (fun ⟨ha, hb⟩ => ha ▸ hb ▸ ⟨hp1, hp2⟩)
    (fun ⟨ha, hb⟩ => ha ▸ hb ▸ ⟨hp2, hp1⟩)

private theorem rc_ne_vert_x {p p3 p4 : PointI64}
    (hp : ValidI64 p) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (hr : crossProductSignI64 p p3 p4 ≠ 0) (hx : p3.x.toInt = p4.x.toInt) :
    p3.x.toInt ≠ p.x.toInt := by
  intro heq
  rw [(rectClip_crossProductSignI64_exact p p3 p4 hp h3 h4).2.2.2.2, crossProductSign64_exact] at hr
  have hz : cross2 p.toPoint64 p3.toPoint64 p4.toPoint64 = 0 := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [← hx, Int.sub_self, Int.mul_zero, Int.sub_zero, heq, Int.sub_self, Int.zero_mul]
  rw [hz] at hr; exact hr (by decide)

private theorem rc_ne_horz_y {p p3 p4 : PointI64}
    (hp : ValidI64 p) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (hr : crossProductSignI64 p p3 p4 ≠ 0) (hy : p3.y.toInt = p4.y.toInt) :
    p3.y.toInt ≠ p.y.toInt := by
  intro heq
  rw [(rectClip_crossProductSignI64_exact p p3 p4 hp h3 h4).2.2.2.2, crossProductSign64_exact] at hr
  have hz : cross2 p.toPoint64 p3.toPoint64 p4.toPoint64 = 0 := by
    unfold cross2 PointI64.toPoint64; dsimp only
    rw [← hy, Int.sub_self, Int.mul_zero, Int.zero_sub, heq, Int.sub_self, Int.zero_mul,
      Int.neg_zero]
  rw [hz] at hr; exact hr (by decide)

private theorem rc_strict_cross_vert {p1 p2 p3 p4 a b : PointI64}
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (hr1 : crossProductSignI64 p1 p3 p4 ≠ 0) (hr2 : crossProductSignI64 p2 p3 p4 ≠ 0)
    (hseg : SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true)
    (hcab : canonicalizeSegI64 p1 p2 = (a, b)) (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) :
    p1.x ≠ p2.x ∧ a.x ≠ b.x ∧
    let tEx : Rat :=
      ((p3.x.toInt - a.x.toInt : Int) : Rat) / ((b.x.toInt - a.x.toInt : Int) : Rat)
    let yEx : Rat := (a.y.toInt : Rat) + tEx * ((b.y.toInt - a.y.toInt : Int) : Rat)
    0 < tEx ∧ tEx < 1 ∧
    ((min p3.y.toInt p4.y.toInt : Int) : Rat) ≤ yEx ∧
    yEx ≤ ((max p3.y.toInt p4.y.toInt : Int) : Rat) ∧
    yEx = (exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64).2 := by
  have hxe : p3.x.toInt = p4.x.toInt := by rw [hx]
  have hnyI : p3.y.toInt ≠ p4.y.toInt := fun h => hny (Int64.toInt_inj.mp h)
  rcases (rc_segsIntersectSpecQ_vert_iff p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
    hxe hnyI).mp hseg with ⟨hp12, hmin, hmax, hylo, hyhi⟩
  rcases rc_strict_canon_1d (u1 := p1.x.toInt) (u2 := p2.x.toInt)
    (v1 := p1.y.toInt) (v2 := p2.y.toInt) (ua := a.x.toInt) (ub := b.x.toInt)
    (va := a.y.toInt) (vb := b.y.toInt)
    (by rcases rc_canon_pair hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    hmin hmax (rc_ne_vert_x h1 h3 h4 hr1 hxe)
    (rc_ne_vert_x h2 h3 h4 hr2 hxe) with ⟨habx, ht0, ht1, hyeq⟩
  have hcr := rc_exactCrossingQ_vert p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
    hxe hnyI hp12
  exact ⟨fun h => hp12 (congrArg Int64.toInt h), fun h => habx (congrArg Int64.toInt h),
    ht0, ht1, hyeq.symm ▸ hylo, hyeq.symm ▸ hyhi, by rw [hcr]; exact hyeq⟩

private theorem rc_strict_cross_horz {p1 p2 p3 p4 a b : PointI64}
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (hr1 : crossProductSignI64 p1 p3 p4 ≠ 0) (hr2 : crossProductSignI64 p2 p3 p4 ≠ 0)
    (hseg : SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true)
    (hcab : canonicalizeSegI64 p1 p2 = (a, b)) (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) :
    p1.y ≠ p2.y ∧ a.y ≠ b.y ∧
    let tEx : Rat :=
      ((p3.y.toInt - a.y.toInt : Int) : Rat) / ((b.y.toInt - a.y.toInt : Int) : Rat)
    let xEx : Rat := (a.x.toInt : Rat) + tEx * ((b.x.toInt - a.x.toInt : Int) : Rat)
    0 < tEx ∧ tEx < 1 ∧
    ((min p3.x.toInt p4.x.toInt : Int) : Rat) ≤ xEx ∧
    xEx ≤ ((max p3.x.toInt p4.x.toInt : Int) : Rat) ∧
    xEx = (exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64).1 := by
  have hye : p3.y.toInt = p4.y.toInt := by rw [hy]
  have hnxI : p3.x.toInt ≠ p4.x.toInt := fun h => hnx (Int64.toInt_inj.mp h)
  rcases (rc_segsIntersectSpecQ_horz_iff p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
    hye hnxI).mp hseg with ⟨hp12, hmin, hmax, hxlo, hxhi⟩
  rcases rc_strict_canon_1d (u1 := p1.y.toInt) (u2 := p2.y.toInt)
    (v1 := p1.x.toInt) (v2 := p2.x.toInt) (ua := a.y.toInt) (ub := b.y.toInt)
    (va := a.x.toInt) (vb := b.x.toInt)
    (by rcases rc_canon_pair hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    hmin hmax (rc_ne_horz_y h1 h3 h4 hr1 hye)
    (rc_ne_horz_y h2 h3 h4 hr2 hye) with ⟨haby, ht0, ht1, hxeq⟩
  have hcr := rc_exactCrossingQ_horz p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
    hye hnxI hp12
  exact ⟨fun h => hp12 (congrArg Int64.toInt h), fun h => haby (congrArg Int64.toInt h),
    ht0, ht1, hxeq.symm ▸ hxlo, hxeq.symm ▸ hxhi, by rw [hcr]; exact hxeq⟩

private theorem rc_valid_of_natAbs_le_B {B : Nat} (hB52 : B ≤ 2^52) {p : PointI64}
    (hp : p.x.toInt.natAbs ≤ B ∧ p.y.toInt.natAbs ≤ B) : ValidI64 p := by
  have hmc : MAX_COORD = (2^61 : Int) - 1 := by decide
  have hmn : MIN_COORD = -((2^61 : Int) - 1) := by decide
  have hB : (B : Int) ≤ (2^61 : Int) - 1 := Int.le_trans (Int.ofNat_le.mpr hB52) (by decide)
  rcases rcf_i_bounds_of_natAbs hp.1 with ⟨hx1, hx2⟩
  rcases rcf_i_bounds_of_natAbs hp.2 with ⟨hy1, hy2⟩
  unfold ValidI64 ValidCoord; rw [hmn, hmc]
  exact ⟨⟨Int.le_trans (Int.neg_le_neg hB) hx1, Int.le_trans hx2 hB⟩,
    ⟨Int.le_trans (Int.neg_le_neg hB) hy1, Int.le_trans hy2 hB⟩⟩

private theorem rc_f64_finish_coord {B K : Nat} {au bu av bv cu lo hi : Int} {vFl : Rat}
    (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    (hau : au.natAbs ≤ B) (hbu : bu.natAbs ≤ B)
    (hloB : lo.natAbs ≤ B) (hhiB : hi.natAbs ≤ B) (hlo_le : lo ≤ hi) (hne : au ≠ bu)
    (hv_lo : (lo : Rat) ≤ (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat))
    (hv_hi : (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat) ≤ (hi : Rat))
    (hv_err : ratAbs (vFl - ((av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat))) ≤
      (K : Rat) * (B : Rat) * f64Eps) :
    let vEx := (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat)
    let iv := clampInt (roundEvenRat vFl) lo hi
    (Int64.ofInt iv).toInt = iv ∧ lo ≤ iv ∧ iv ≤ hi ∧
    ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
    (4 * K * B * B < 2^53 → ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2) := by
  dsimp only
  let vEx := (av : Rat) +
    ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat)
  let iv := clampInt (roundEvenRat vFl) lo hi
  have hcl_b : lo ≤ iv ∧ iv ≤ hi := rc_clampInt_bounds (roundEvenRat vFl) lo hi hlo_le
  have hB63 : (B : Int) ≤ (2^52 : Int) := Int.ofNat_le.mpr hB52
  have hof : (Int64.ofInt iv).toInt = iv := int64_ofInt_toInt_exact
    (Int.le_trans (by decide) (Int.le_trans (Int.neg_le_neg hB63)
      (Int.le_trans (rcf_i_bounds_of_natAbs hloB).1 hcl_b.1)))
    (Int.lt_of_le_of_lt (Int.le_trans hcl_b.2
      (Int.le_trans (rcf_i_bounds_of_natAbs hhiB).2 hB63)) (by decide))
  have hdist_cl : ratAbs ((iv : Rat) - vEx) ≤ ratAbs ((roundEvenRat vFl : Rat) - vEx) :=
    rc_clampInt_dist_le hv_lo hv_hi
  have hKB_eq : (K : Rat) * (B : Rat) * f64Eps = ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) := by
    unfold f64Eps; rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.one_mul]
  have herr_gen : ratAbs ((iv : Rat) - vEx) ≤
      (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) := by
    have htri := rc_ratAbs_sub_le (roundEvenRat vFl : Rat) vFl vEx
    have hr := ratAbs_le_iff.mpr (roundEvenRat_error_le_half vFl)
    rw [hKB_eq] at hv_err
    exact Rat.le_trans hdist_cl (Rat.le_trans htri (rat_add_le_add hr hv_err))
  refine ⟨hof, hcl_b.1, hcl_b.2, herr_gen, fun hsub => ?_⟩
  have hlt_gap : ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) <
      (1 : Rat) / ((4 * B : Nat) : Rat) := by
    have h4Bp : (0 : Rat) < ((4 * B : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.mul_pos (by decide) hB1)
    have h253p : (0 : Rat) < ((2^53 : Nat) : Rat) := rat_pow2_pos 53
    have hmul_eq : K * B * (4 * B) = 4 * K * B * B := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm K B 4, Nat.mul_comm K 4]
    have hprod_lt : ((K * B * (4 * B) : Nat) : Rat) < ((2^53 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (hmul_eq ▸ hsub)
    rw [Rat.natCast_mul] at hprod_lt
    have hm := Rat.mul_lt_mul_of_pos_right hprod_lt (Rat.inv_pos.mpr (Rat.mul_pos h4Bp h253p))
    rw [Rat.inv_mul_rev] at hm
    have hL : ((K * B : Nat) : Rat) * ((4 * B : Nat) : Rat) *
        (((2^53 : Nat) : Rat)⁻¹ * ((4 * B : Nat) : Rat)⁻¹) =
        ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.mul_comm ((2^53 : Nat) : Rat)⁻¹, ← Rat.mul_assoc ((K * B : Nat) * _),
        Rat.mul_assoc ((K * B : Nat) : Rat), Rat.mul_inv_cancel _ (Rat.ne_of_gt h4Bp), Rat.mul_one]
    have hR : ((2^53 : Nat) : Rat) * (((2^53 : Nat) : Rat)⁻¹ * ((4 * B : Nat) : Rat)⁻¹) =
        (1 : Rat) / ((4 * B : Nat) : Rat) := by
      rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt h253p)]
    rwa [hL, hR] at hm
  rw [hKB_eq] at hv_err
  have hv_lt : ratAbs (vFl - vEx) < (1 : Rat) / ((4 * B : Nat) : Rat) :=
    rat_lt_of_le_of_lt hv_err hlt_gap
  have hpos_frac : ∃ N D : Int, 0 < D ∧ D ≤ 2 * (B : Int) ∧
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) = (N : Rat) / (D : Rat) := by
    by_cases hdpos : 0 < bu - au
    · exact ⟨cu - au, bu - au, hdpos,
        Int.natCast_mul 2 B ▸ (rcf_i_bounds_of_natAbs (rcf_i_sub_natAbs_le hbu hau)).2, rfl⟩
    · have hdpos' : 0 < au - bu := by
        rw [← Int.neg_sub bu au]
        exact Int.neg_pos_of_neg (i_lt_of_le_ne (Int.not_lt.mp hdpos) (rcf_i_sub_ne hne.symm))
      refine ⟨au - cu, au - bu, hdpos',
        Int.natCast_mul 2 B ▸ (rcf_i_bounds_of_natAbs (rcf_i_sub_natAbs_le hau hbu)).2, ?_⟩
      have h0 := rc_rat_div_cancel_mul_left (a := cu - au) (b := bu - au) (c := -1) (by decide)
      rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.mul_one, Int.neg_sub, Int.neg_sub] at h0
      exact h0.symm
  rcases hpos_frac with ⟨N, D, hDpos, hDle, hND⟩
  have hv_frac : vEx = ((av * D + N * (bv - av) : Int) : Rat) / (D : Rat) := by
    have hDQ := rcf_rat_int_ne_zero (Int.ne_of_gt hDpos)
    dsimp only [vEx]
    rw [hND, Rat.div_def, Rat.div_def, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      Rat.add_mul, Rat.mul_assoc (av : Rat), Rat.mul_inv_cancel _ hDQ, Rat.mul_one,
      rcf_rat_mul_right_comm]
  rw [hv_frac] at hv_lt
  have hex := rc_round_sub_gap (B := B) (M := av * D + N * (bv - av)) (D := D) hDpos hDle hv_lt
  rw [← hv_frac] at hex; exact Rat.le_trans hdist_cl hex

private theorem rc_minmax_natAbs_le {x y : Int} {B : Nat}
    (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) :
    (min x y).natAbs ≤ B ∧ (max x y).natAbs ≤ B ∧ min x y ≤ max x y := by
  by_cases h : x ≤ y
  · rw [rcf_i_min_eq_l h, rcf_i_max_eq_r h]; exact ⟨hx, hy, h⟩
  · have hyx : y ≤ x := Int.le_of_lt (Int.not_le.mp h)
    rw [rcf_i_min_eq_r hyx, rcf_i_max_eq_l hyx]; exact ⟨hy, hx, hyx⟩

private theorem rc_between_natAbs_le {v lo hi : Int} {B : Nat}
    (hlo : lo.natAbs ≤ B) (hhi : hi.natAbs ≤ B) (h1 : lo ≤ v) (h2 : v ≤ hi) : v.natAbs ≤ B :=
  rcf_i_natAbs_le_of_bounds
    (Int.le_trans (rcf_i_bounds_of_natAbs hlo).1 h1)
    (Int.le_trans h2 (rcf_i_bounds_of_natAbs hhi).2)

private theorem rc_f64_from_exact {B K M : Nat} {p1 p2 p3 p4 : PointI64}
    (h1 : ValidI64 p1) (h2 : ValidI64 p2) (h3 : ValidI64 p3) (h4 : ValidI64 p4)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionI64_128 p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true
    | some ip => F64AxisPost B K M p1 p2 p3 p4 ip := by
  have hKB_nn : (0 : Rat) ≤ ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) :=
    rc_rat_div_nn Rat.natCast_nonneg (rat_pow2_pos 53)
  cases hres : getSegmentIntersectionI64_128 p1 p2 p3 p4 with
  | none =>
    have hex := getSegmentIntersectionI64_128_exact p1 p2 p3 p4 h1 h2 h3 h4 haxis
    rw [hres] at hex; exact hex
  | some ip =>
    have hex := getSegmentIntersectionI64_128_exact p1 p2 p3 p4 h1 h2 h3 h4 haxis
    rw [hres] at hex; rcases hex with ⟨hv, hseg, hon, hx, hy⟩
    refine ⟨hv, hseg, hon, ?_, ?_⟩
    · intro hpx; rcases hx hpx with ⟨h1', h2'⟩
      exact ⟨h1', by have := rat_add_le_add h2' hKB_nn; rwa [Rat.add_zero] at this, fun _ => h2'⟩
    · intro hpy; rcases hy hpy with ⟨h1', h2'⟩
      exact ⟨h1', by have := rat_add_le_add h2' hKB_nn; rwa [Rat.add_zero] at this, fun _ => h2'⟩

private theorem rc_ite6_vert {α : Type} {c1 c2 c3 c4 c5 c6 bx bpx : Bool}
    {e1 e2 e3 e4 e5 e6 epx f1 f2 : α}
    (h1 : c1 = false) (h2 : c2 = false) (h3 : c3 = false)
    (h4 : c4 = false) (h5 : c5 = false) (h6 : c6 = false)
    (hbx : bx = true) (hbpx : bpx = false) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else if bx then (if bpx then epx else f1) else f2) = f1 := by
  rw [h1, h2, h3, h4, h5, h6, hbx, hbpx]; rfl

private theorem rc_ite6_horz {α : Type} {c1 c2 c3 c4 c5 c6 bx by_ bpy : Bool}
    {e1 e2 e3 e4 e5 e6 epx epy f1 f2 : α}
    (h1 : c1 = false) (h2 : c2 = false) (h3 : c3 = false)
    (h4 : c4 = false) (h5 : c5 = false) (h6 : c6 = false)
    (hbx : bx = false) (hby : by_ = true) (hbpy : bpy = false) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else if bx then epx else if by_ then (if bpy then epy else f1) else f2) =
      f1 := by
  rw [h1, h2, h3, h4, h5, h6, hbx, hby, hbpy]; rfl

private theorem rc_ite6_eq {α : Type} (c1 c2 c3 c4 c5 c6 : Bool) (e1 e2 e3 e4 e5 e6 f1 f2 : α)
    (h : c1 = true ∨ c2 = true ∨ c3 = true ∨ c4 = true ∨ c5 = true ∨ c6 = true) :
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else f1) =
    (if c1 then e1 else if c2 then e2 else if c3 then e3 else if c4 then e4 else if c5 then e5
     else if c6 then e6 else f2) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem rc_pre_cases (p1 p2 p3 p4 : PointI64) :
    let r1 := crossProductSignI64 p1 p3 p4; let r2 := crossProductSignI64 p2 p3 p4
    let r3 := crossProductSignI64 p3 p1 p2; let r4 := crossProductSignI64 p4 p1 p2
    ((r1 == 0) = true ∨ (r2 == 0) = true ∨ (decide (r1 > 0) == decide (r2 > 0)) = true ∨
     (r3 == 0) = true ∨ (r4 == 0) = true ∨ (decide (r3 > 0) == decide (r4 > 0)) = true) ∨
    StrictCrossI64 p1 p2 p3 p4 := by
  dsimp only [StrictCrossI64]
  let r1 := crossProductSignI64 p1 p3 p4; let r2 := crossProductSignI64 p2 p3 p4
  let r3 := crossProductSignI64 p3 p1 p2; let r4 := crossProductSignI64 p4 p1 p2
  by_cases h1 : (r1 == 0) = true
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : (r2 == 0) = true
    · exact Or.inl (Or.inr (Or.inl h2))
    · by_cases hs1 : (decide (r1 > 0) == decide (r2 > 0)) = true
      · exact Or.inl (Or.inr (Or.inr (Or.inl hs1)))
      · by_cases h3 : (r3 == 0) = true
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        · by_cases h4 : (r4 == 0) = true
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
          · by_cases hs2 : (decide (r3 > 0) == decide (r4 > 0)) = true
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs2)))))
            · exact Or.inr ⟨fun h => h1 (beq_iff_eq.mpr h), fun h => h2 (beq_iff_eq.mpr h),
                Bool.eq_false_iff.mpr hs1, fun h => h3 (beq_iff_eq.mpr h),
                fun h => h4 (beq_iff_eq.mpr h), Bool.eq_false_iff.mpr hs2⟩

private theorem rc_f64_close_vert {B K M : Nat} {p1 p2 p3 p4 : PointI64} {iv : Int} {vEx : Rat}
    (hB52 : B ≤ 2^52)
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y)
    (hseg : SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true)
    (hy_eq : vEx = (exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64).2)
    (hstep : (Int64.ofInt iv).toInt = iv ∧
      min p3.y.toInt p4.y.toInt ≤ iv ∧ iv ≤ max p3.y.toInt p4.y.toInt ∧
      ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
      (M * B * B < 2^53 → ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2)) :
    F64AxisPost B K M p1 p2 p3 p4 { x := p3.x, y := Int64.ofInt iv, z := 0 } := by
  rcases hstep with ⟨hof, hlo_i, hhi_i, herr, hsub⟩
  rcases rc_minmax_natAbs_le hp3.2 hp4.2 with ⟨hloB, hhiB, _⟩
  refine ⟨?_, hseg, ?_, ?_, fun hy' => absurd hy' hny⟩
  · apply rc_valid_of_natAbs_le_B hB52; dsimp only; rw [hof]
    exact ⟨hp3.1, rc_between_natAbs_le hloB hhiB hlo_i hhi_i⟩
  · unfold onAxisAlignedEdge PointI64.toPoint64; dsimp only; rw [hof]
    exact Or.inl ⟨by rw [hx], rfl, hlo_i, hhi_i⟩
  · intro _; rw [hy_eq] at herr hsub; rw [hof]; exact ⟨rfl, herr, hsub⟩

private theorem rc_f64_close_horz {B K M : Nat} {p1 p2 p3 p4 : PointI64} {iv : Int} {vEx : Rat}
    (hB52 : B ≤ 2^52)
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x)
    (hseg : SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true)
    (hx_eq : vEx = (exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64).1)
    (hstep : (Int64.ofInt iv).toInt = iv ∧
      min p3.x.toInt p4.x.toInt ≤ iv ∧ iv ≤ max p3.x.toInt p4.x.toInt ∧
      ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2 + ((K * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
      (M * B * B < 2^53 → ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2)) :
    F64AxisPost B K M p1 p2 p3 p4 { x := Int64.ofInt iv, y := p3.y, z := 0 } := by
  rcases hstep with ⟨hof, hlo_i, hhi_i, herr, hsub⟩
  rcases rc_minmax_natAbs_le hp3.1 hp4.1 with ⟨hloB, hhiB, _⟩
  refine ⟨?_, hseg, ?_, fun hx' => absurd hx' hnx, ?_⟩
  · apply rc_valid_of_natAbs_le_B hB52; dsimp only; rw [hof]
    exact ⟨rc_between_natAbs_le hloB hhiB hlo_i hhi_i, hp3.2⟩
  · unfold onAxisAlignedEdge PointI64.toPoint64; dsimp only; rw [hof]
    exact Or.inr ⟨by rw [hy], rfl, hlo_i, hhi_i⟩
  · intro _; rw [hx_eq] at herr hsub; rw [hof]; exact ⟨rfl, herr, hsub⟩

/-! ## 3. Direct Axis-Aligned `Float64` Theorem (`rectClipAxisIntersectF64_tangential_bound`) -/

private theorem rc_f64_axis_eval_vert {rn : Rat → Rat} {p1 p2 p3 p4 a b : PointI64}
    (hs : StrictCrossI64 p1 p2 p3 p4) (hx : p3.x = p4.x) (hpx : p1.x ≠ p2.x)
    (hcab : canonicalizeSegI64 p1 p2 = (a, b)) :
    getSegmentIntersectionF64_axis rn p1 p2 p3 p4 =
      some { x := p3.x,
             y := Int64.ofInt (clampInt (roundEvenRat (fadd64 rn (a.y.toInt : Rat)
               (fmul64 rn (fdiv64 rn ((p3.x.toInt - a.x.toInt : Int) : Rat)
                 ((b.x.toInt - a.x.toInt : Int) : Rat))
                 ((b.y.toInt - a.y.toInt : Int) : Rat))))
               (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt)),
             z := 0 } := by
  unfold getSegmentIntersectionF64_axis
  rw [rc_ite6_vert (beq_false_of_ne hs.1) (beq_false_of_ne hs.2.1) hs.2.2.1
    (beq_false_of_ne hs.2.2.2.1) (beq_false_of_ne hs.2.2.2.2.1) hs.2.2.2.2.2
    (beq_iff_eq.mpr hx) (beq_false_of_ne hpx), hcab]

private theorem rc_f64_axis_eval_horz {rn : Rat → Rat} {p1 p2 p3 p4 a b : PointI64}
    (hs : StrictCrossI64 p1 p2 p3 p4) (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x)
    (hpy : p1.y ≠ p2.y) (hcab : canonicalizeSegI64 p1 p2 = (a, b)) :
    getSegmentIntersectionF64_axis rn p1 p2 p3 p4 =
      some { x := Int64.ofInt (clampInt (roundEvenRat (fadd64 rn (a.x.toInt : Rat)
               (fmul64 rn (fdiv64 rn ((p3.y.toInt - a.y.toInt : Int) : Rat)
                 ((b.y.toInt - a.y.toInt : Int) : Rat))
                 ((b.x.toInt - a.x.toInt : Int) : Rat))))
               (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt)),
             y := p3.y, z := 0 } := by
  unfold getSegmentIntersectionF64_axis
  rw [rc_ite6_horz (beq_false_of_ne hs.1) (beq_false_of_ne hs.2.1) hs.2.2.1
    (beq_false_of_ne hs.2.2.2.1) (beq_false_of_ne hs.2.2.2.2.1) hs.2.2.2.2.2
    (beq_false_of_ne hnx) (beq_iff_eq.mpr hy) (beq_false_of_ne hpy), hcab]

private theorem rc_f64_axis_step (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    {B : Nat} (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    {au bu av bv cu lo hi : Int}
    (hau : au.natAbs ≤ B) (hbu : bu.natAbs ≤ B) (hav : av.natAbs ≤ B) (hbv : bv.natAbs ≤ B)
    (hloB : lo.natAbs ≤ B) (hhiB : hi.natAbs ≤ B) (hlo_le : lo ≤ hi) (hne : au ≠ bu)
    (ht0 : (0 : Rat) < ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat))
    (ht1 : ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) < 1)
    (hv_lo : (lo : Rat) ≤ (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat))
    (hv_hi : (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat) ≤ (hi : Rat)) :
    let vEx := (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat)
    let iv := clampInt (roundEvenRat (fadd64 rn (av : Rat)
      (fmul64 rn (fdiv64 rn ((cu - au : Int) : Rat) ((bu - au : Int) : Rat))
        ((bv - av : Int) : Rat)))) lo hi
    (Int64.ofInt iv).toInt = iv ∧ lo ≤ iv ∧ iv ≤ hi ∧
    ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2 + ((7 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
    (28 * B * B < 2^53 → ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2) := by
  have h512_7 : (2 * ((101 : Rat) / 100) + (31 : Rat) / 10) ≤ (7 : Rat) := by
    have h31 : (31 : Rat) / 10 = (310 : Rat) / 100 :=
      (rc_rat_div_cancel_mul_left (a := 31) (b := 10) (c := 10) (by decide)).symm
    rw [rcf_rat_mul_div, h31, rcf_rat_add_div,
      show (2 : Rat) * 101 = 202 from (Rat.natCast_mul 2 101).symm,
      show (202 : Rat) + 310 = ((512 : Nat) : Rat) from (Rat.natCast_add 202 310).symm]
    exact rc_rat_div_le_nat (a := 512) (b := 100) (c := 7) (by decide) (by decide)
  have ht_err := rc_f64_t_axis_err rn hrn (cu - au) (bu - au) ht0 ht1
  have hv_err0 := rc_f64_interp_err rn hrn B hB1 hB52 av bv hav hbv _ _ ((101 : Rat) / 100)
    ht0 ht1 (rc_rat_div_nn (@Rat.natCast_nonneg 101) (Rat.natCast_pos (a := 100).mpr (by decide)))
    (rc_rat_div_le_nat (a := 101) (b := 100) (c := 4) (by decide) (by decide)) ht_err
  have hv_err7 := Rat.le_trans hv_err0 (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right h512_7 (@Rat.natCast_nonneg B))
    (Rat.le_of_lt rc_f64_const_bounds.1))
  exact rc_f64_finish_coord (B := B) (K := 7) hB1 hB52 hau hbu hloB hhiB hlo_le hne
    hv_lo hv_hi hv_err7

/--
  **TRACK B HEADLINE THEOREM (`rectClipAxisIntersectF64_tangential_bound`)**:
  Universal IEEE-754 binary64 (`double`, ANY `rn` with `IsIEEE64Rounding rn`) tangential error
  bound for direct axis-aligned `GetSegmentIntersection` (`getSegmentIntersectionF64_axis`):
  - For all coordinates bounded by `1 ≤ B ≤ 2^52`:
    1. Returns `none` iff `¬ SegsIntersectSpecQ ... true`;
    2. Returns `some ip` with `ValidI64 ip`, `SegsIntersectSpecQ ... true`, `onAxisAlignedEdge`,
       EXACT `0` normal error, and tangential error `≤ 1/2 + 7 * B / 2^53`;
    3. In the sub-threshold regime `28 * B^2 < 2^53`, tangential error is `≤ 1/2`!
  Explains why raw `double` drifts at `B ~ 10^15` while `RoundDivExact128By64` stays `≤ 1/2`
  across ALL `ValidI64` (`±MAX_COORD = ±2^61 - 1`).
-/
public theorem rectClipAxisIntersectF64_tangential_bound (rn : Rat → Rat)
    (hrn : IsIEEE64Rounding rn)
    (B : Nat) (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    (p1 p2 p3 p4 : PointI64)
    (hp1 : p1.x.toInt.natAbs ≤ B ∧ p1.y.toInt.natAbs ≤ B)
    (hp2 : p2.x.toInt.natAbs ≤ B ∧ p2.y.toInt.natAbs ≤ B)
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionF64_axis rn p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true
    | some ip =>
      ValidI64 ip ∧
      SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true ∧
      onAxisAlignedEdge ip.toPoint64 p3.toPoint64 p4.toPoint64 ∧
      let (qx, qy) := exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
      (p3.x = p4.x → ip.x = p3.x ∧
        ratAbs ((ip.y.toInt : Rat) - qy) ≤
          (1 : Rat) / 2 + ((7 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
        (28 * B * B < 2^53 → ratAbs ((ip.y.toInt : Rat) - qy) ≤ (1 : Rat) / 2)) ∧
      (p3.y = p4.y → ip.y = p3.y ∧
        ratAbs ((ip.x.toInt : Rat) - qx) ≤
          (1 : Rat) / 2 + ((7 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
        (28 * B * B < 2^53 → ratAbs ((ip.x.toInt : Rat) - qx) ≤ (1 : Rat) / 2)) := by
  have h1 := rc_valid_of_natAbs_le_B hB52 hp1; have h2 := rc_valid_of_natAbs_le_B hB52 hp2
  have h3 := rc_valid_of_natAbs_le_B hB52 hp3; have h4 := rc_valid_of_natAbs_le_B hB52 hp4
  rcases rc_pre_cases p1 p2 p3 p4 with hpre | hs
  · have heq : getSegmentIntersectionF64_axis rn p1 p2 p3 p4 =
        getSegmentIntersectionI64_128 p1 p2 p3 p4 := by
      unfold getSegmentIntersectionF64_axis getSegmentIntersectionI64_128
      exact rc_ite6_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpre
    rw [heq]; exact rc_f64_from_exact (B := B) (K := 7) (M := 28) h1 h2 h3 h4 haxis
  · have hseg := rc_strict_cross_seg_ex h1 h2 h3 h4 hs
    rcases hcab : canonicalizeSegI64 p1 p2 with ⟨a, b⟩
    have habB := rc_canon_bounds hcab hp1 hp2
    rcases haxis with hx | hy
    · have hv := rc_strict_cross_vert h1 h2 h3 h4 hs.1 hs.2.1 hseg hcab hx.1 hx.2
      have hm := rc_minmax_natAbs_le hp3.2 hp4.2
      have hst := rc_f64_axis_step rn hrn hB1 hB52 habB.1.1 habB.2.1 habB.1.2 habB.2.2
        hm.1 hm.2.1 hm.2.2 (fun h => hv.2.1 (Int64.toInt_inj.mp h))
        hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1
      have hev := rc_f64_axis_eval_vert (rn := rn) hs hx.1 hv.1 hcab
      generalize hiv : clampInt _ (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt) = iv
        at hst hev
      rw [hev]
      exact rc_f64_close_vert (K := 7) (M := 28) hB52 hp3 hp4 hx.1 hx.2 hseg hv.2.2.2.2.2.2 hst
    · have hh := rc_strict_cross_horz h1 h2 h3 h4 hs.1 hs.2.1 hseg hcab hy.1 hy.2
      have hm := rc_minmax_natAbs_le hp3.1 hp4.1
      have hst := rc_f64_axis_step rn hrn hB1 hB52 habB.1.2 habB.2.2 habB.1.1 habB.2.1
        hm.1 hm.2.1 hm.2.2 (fun h => hh.2.1 (Int64.toInt_inj.mp h))
        hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.1
      have hev := rc_f64_axis_eval_horz (rn := rn) hs hy.1 hy.2 hh.1 hcab
      generalize hiv : clampInt _ (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt) = iv
        at hst hev
      rw [hev]
      exact rc_f64_close_horz (K := 7) (M := 28) hB52 hp3 hp4 hy.1 hy.2 hseg hh.2.2.2.2.2.2 hst

/-! ## 4. `GetLineIntersectPt` No-Snap `Float64` Theorem (`rectClipGetLineF64_tangential_bound`) -/

private theorem rcg_neg_div (x y : Rat) : (-x) / (-y) = x / y := by
  rw [Rat.div_def, Rat.div_def]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hne_ny : -y ≠ 0 := fun h => hy0 (by have := congrArg (-·) h; rwa [Rat.neg_neg] at this)
    have hinv : (-y)⁻¹ = -(y⁻¹) := by
      have hm : (-y) * (-(y⁻¹)) = 1 := by
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel _ hy0]
      have h2 := congrArg ((-y)⁻¹ * ·) hm
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne_ny, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [hinv, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rcg_quot_err_id {nf df n d t : Rat} (hdf : df ≠ 0) (hn : n = t * d) :
    nf / df - t = ((nf - n) - t * (df - d)) / df := by
  rw [Rat.div_def, Rat.div_def, hn, rcf_rat_mul_sub, Rat.sub_eq_add_neg (nf - _),
    Rat.sub_eq_add_neg nf, Rat.neg_sub, Rat.sub_eq_add_neg (t * d), Rat.add_assoc nf,
    ← Rat.add_assoc (-(t * d)) (t * d), Rat.neg_add_cancel, Rat.zero_add,
    ← Rat.sub_eq_add_neg, rcf_rat_sub_mul, Rat.mul_assoc t, Rat.mul_inv_cancel _ hdf, Rat.mul_one]

private theorem rcg_cancel_rat {a b c d x y : Rat} (hb : b ≠ 0) (hx : x ≠ 0) :
    a / b * c * d * x * (y / b * x)⁻¹ = a / y * c * d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_mul_rev, Rat.inv_inv,
    ← Rat.mul_assoc (_ * x) x⁻¹, Rat.mul_assoc (_ * d) x, Rat.mul_inv_cancel _ hx, Rat.mul_one,
    ← Rat.mul_assoc (_ * d) b, rcf_rat_mul_right_comm (a * b⁻¹ * _),
    rcf_rat_mul_right_comm (a * b⁻¹) c b, Rat.mul_assoc a b⁻¹ b, Rat.inv_mul_cancel _ hb,
    Rat.mul_one, rcf_rat_mul_right_comm (a * c) d y⁻¹, rcf_rat_mul_right_comm a c y⁻¹]

private theorem rcg_mul_u_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * (b * 1000)) :
    (a : Rat) / (b : Rat) * f64Eps ≤ (c : Rat) / (d : Rat) := by
  have hm := Rat.mul_le_mul_of_nonneg_left rc_f64_const_bounds.2.1
    (rc_rat_div_nn (@Rat.natCast_nonneg a) (Rat.natCast_pos.mpr hb))
  have h1k : (b : Rat) * (1000 : Rat) = ((b * 1000 : Nat) : Rat) := (Rat.natCast_mul b 1000).symm
  rw [rcf_rat_div_mul_div, Rat.mul_one, h1k] at hm
  exact Rat.le_trans hm (rc_rat_div_le_div_nat (Nat.mul_pos hb (by decide)) hd h)

private theorem rc_f64_t_noSnap_err (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (B : Nat) (_hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    (numI denI wI : Int)
    (hnum_le : numI.natAbs ≤ 2 * B) (hden_le : denI.natAbs ≤ 2 * B)
    (hw_ne : wI ≠ 0) (hw_le : wI.natAbs ≤ 2 * B)
    (ht0 : (0 : Rat) < (numI : Rat) / (denI : Rat))
    (ht1 : (numI : Rat) / (denI : Rat) < 1) :
    let numFl := fmul64 rn (numI : Rat) (wI : Rat)
    let detFl := fmul64 rn (denI : Rat) (wI : Rat)
    let tFl := fdiv64 rn numFl detFl
    detFl ≠ 0 ∧ 0 < tFl ∧
    ratAbs (tFl - (numI : Rat) / (denI : Rat)) ≤ (31 : Rat) / 10 * f64Eps := by
  dsimp only
  rcases rc_f64_const_bounds with ⟨hu_pos, _, heta_le, _⟩
  have hu_nn := Rat.le_of_lt hu_pos
  have h100p : (0 : Rat) < (100 : Rat) := Rat.natCast_pos.mpr (by decide)
  have h99p : (0 : Rat) < (99 : Rat) := Rat.natCast_pos.mpr (by decide)
  have h10p : (0 : Rat) < (10 : Rat) := Rat.natCast_pos.mpr (by decide)
  have h100ne : (100 : Rat) ≠ 0 := Rat.ne_of_gt h100p
  have hden_ne : denI ≠ 0 := fun h => by subst h; simp [Rat.div_def] at ht0
  have hnum_ne : numI ≠ 0 := fun h => by subst h; simp [Rat.div_def] at ht0
  let tEx := (numI : Rat) / (denI : Rat)
  let N := (numI : Rat) * (wI : Rat)
  let D := (denI : Rat) * (wI : Rat)
  have hD_ge1 : (1 : Rat) ≤ ratAbs D := by
    dsimp only [D]; rw [← Rat.intCast_mul]; exact rc_int_abs_ge1 (Int.mul_ne_zero hden_ne hw_ne)
  have hN_ge1 : (1 : Rat) ≤ ratAbs N := by
    dsimp only [N]; rw [← Rat.intCast_mul]; exact rc_int_abs_ge1 (Int.mul_ne_zero hnum_ne hw_ne)
  have hD_pos : (0 : Rat) < ratAbs D := rat_lt_of_lt_of_le (Rat.natCast_pos.mpr (by decide)) hD_ge1
  have h2B53 : 2 * B ≤ 2^53 := Nat.le_trans (Nat.mul_le_mul_left 2 hB52) (by decide)
  have hprod_fin : ∀ x y : Int, x.natAbs ≤ 2 * B → y.natAbs ≤ 2 * B →
      ratAbs ((x : Rat) * (y : Rat)) ≤ f64MaxFinite := by
    intro x y hx hy
    apply rc_le_f64Max_of_pow2 (k := 106) (by decide)
    have hxy : (x * y).natAbs ≤ 2^106 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hx h2B53) (Nat.le_trans hy h2B53))
        (by rw [← Nat.pow_add]; exact Nat.le_refl _)
    rw [← Rat.intCast_mul]; exact rc_int_abs_le_rat hxy
  have h101_rel : ∀ q : Rat, ratAbs q ≤ f64MaxFinite → (1 : Rat) ≤ ratAbs q →
      ratAbs (rn q - q) ≤ (101 : Rat) / 100 * f64Eps * ratAbs q := by
    intro q hfin hge1
    have hb := hrn.err_bound q hfin
    have heta_q : f64SubnormalHalfUlp ≤ (1 : Rat) / 100 * f64Eps * ratAbs q := by
      have hm := Rat.mul_le_mul_of_nonneg_left hge1
        (Rat.mul_nonneg (rc_rat_div_nn (@Rat.natCast_nonneg 1) h100p) hu_nn)
      rw [Rat.mul_one] at hm; exact Rat.le_trans rc_f64_eta_100u hm
    have hre : f64Eps * ratAbs q + (1 : Rat) / 100 * f64Eps * ratAbs q =
        (101 : Rat) / 100 * f64Eps * ratAbs q := by
      rw [← Rat.add_mul]
      conv => lhs; arg 1; arg 1; rw [← Rat.one_mul f64Eps]
      rw [← Rat.add_mul, rcf_rat_one_add_div h100ne,
        show (100 : Rat) + 1 = 101 from (Rat.natCast_add 100 1).symm]
    exact Rat.le_trans hb (hre ▸ rat_add_le_add (Rat.le_refl (a := f64Eps * ratAbs q)) heta_q)
  let numFl := fmul64 rn (numI : Rat) (wI : Rat)
  let detFl := fmul64 rn (denI : Rat) (wI : Rat)
  have hN_err : ratAbs (numFl - N) ≤ (101 : Rat) / 100 * f64Eps * ratAbs N :=
    h101_rel N (hprod_fin numI wI hnum_le hw_le) hN_ge1
  have hD_err : ratAbs (detFl - D) ≤ (101 : Rat) / 100 * f64Eps * ratAbs D :=
    h101_rel D (hprod_fin denI wI hden_le hw_le) hD_ge1
  have h101u_le : (101 : Rat) / 100 * f64Eps ≤ (1 : Rat) / 100 :=
    rcg_mul_u_le (a := 101) (b := 100) (c := 1) (d := 100) (by decide) (by decide) (by decide)
  have hdetFl_lo : (99 : Rat) / 100 * ratAbs D ≤ ratAbs detFl := by
    have htri := ratAbs_add_le (D - detFl) detFl
    have hneg : ratAbs (D - detFl) = ratAbs (detFl - D) := by rw [← ratAbs_neg, Rat.neg_sub]
    rw [Rat.sub_add_cancel, hneg] at htri
    have h2 := Rat.le_trans hD_err (Rat.mul_le_mul_of_nonneg_right h101u_le (ratAbs_nonneg D))
    have hsub := Rat.le_add_iff_sub_le.mp
      (Rat.add_comm _ (ratAbs detFl) ▸ Rat.le_trans htri (Rat.add_le_add_right.mpr h2))
    have h99 : ratAbs D - (1 : Rat) / 100 * ratAbs D = (99 : Rat) / 100 * ratAbs D := by
      conv => lhs; arg 1; rw [← Rat.one_mul (ratAbs D)]
      rw [← rcf_rat_sub_mul, rcf_rat_one_sub_div h100ne,
        ← show (99 : Rat) + 1 = 100 from (Rat.natCast_add 99 1).symm, Rat.add_sub_cancel]
    rwa [h99] at hsub
  have h99_100p : (0 : Rat) < (99 : Rat) / 100 := by
    rw [Rat.div_def]; exact Rat.mul_pos h99p (Rat.inv_pos.mpr h100p)
  have hdetFl_pos : (0 : Rat) < ratAbs detFl :=
    rat_lt_of_lt_of_le (Rat.mul_pos h99_100p hD_pos) hdetFl_lo
  have hdetFl_ne : detFl ≠ 0 := fun h => by
    rw [h] at hdetFl_pos
    have : ratAbs 0 = 0 := by unfold ratAbs; decide
    rw [this] at hdetFl_pos; exact Rat.lt_irrefl hdetFl_pos
  have hND_eq : N = tEx * D := by
    dsimp only [N, D, tEx]; rw [Rat.div_def]
    rw [← Rat.mul_assoc ((numI : Rat) * _), Rat.mul_assoc (numI : Rat),
      Rat.inv_mul_cancel _ (rcf_rat_int_ne_zero hden_ne), Rat.mul_one]
  have hN_abs_eq : ratAbs N = tEx * ratAbs D := by
    rw [hND_eq, ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt ht0)]
  have hquot_err : ratAbs (numFl / detFl - tEx) ≤ (202 : Rat) / 99 * f64Eps * tEx := by
    rw [rcg_quot_err_id hdetFl_ne hND_eq, ratAbs_div]
    have hnum_b : ratAbs ((numFl - N) - tEx * (detFl - D)) ≤
        (202 : Rat) / 100 * f64Eps * tEx * ratAbs D := by
      rw [Rat.sub_eq_add_neg]
      have h1 := ratAbs_add_le (numFl - N) (-(tEx * (detFl - D)))
      rw [ratAbs_neg, ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt ht0)] at h1
      rw [hN_abs_eq] at hN_err
      have hsum := rat_add_le_add hN_err (Rat.mul_le_mul_of_nonneg_left hD_err (Rat.le_of_lt ht0))
      have hre : (101 : Rat) / 100 * f64Eps * (tEx * ratAbs D) +
          tEx * ((101 : Rat) / 100 * f64Eps * ratAbs D) =
          (202 : Rat) / 100 * f64Eps * tEx * ratAbs D := by
        rw [← Rat.mul_assoc ((101 : Rat) / 100 * f64Eps) tEx,
          ← Rat.mul_assoc tEx ((101 : Rat) / 100 * f64Eps),
          Rat.mul_comm tEx ((101 : Rat) / 100 * f64Eps), ← Rat.add_mul, ← Rat.add_mul,
          ← Rat.add_mul, rcf_rat_add_div,
          show (101 : Rat) + 101 = 202 from (Rat.natCast_add 101 101).symm]
      exact Rat.le_trans h1 (hre ▸ hsum)
    have hinv_b : (ratAbs detFl)⁻¹ ≤ ((99 : Rat) / 100 * ratAbs D)⁻¹ :=
      rat_inv_le_inv (Rat.mul_pos h99_100p hD_pos) hdetFl_lo
    have h202nn : (0 : Rat) ≤ (202 : Rat) / 100 := rc_rat_div_nn (@Rat.natCast_nonneg 202) h100p
    have hstep := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right hnum_b (Rat.le_of_lt (Rat.inv_pos.mpr hdetFl_pos)))
      (Rat.mul_le_mul_of_nonneg_left hinv_b
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h202nn hu_nn) (Rat.le_of_lt ht0))
          (ratAbs_nonneg D)))
    rw [Rat.div_def]
    exact rcg_cancel_rat h100ne (Rat.ne_of_gt hD_pos) ▸ hstep
  have hquot_abs : ratAbs (numFl / detFl) ≤ (101 : Rat) / 100 * tEx := by
    have h1 := ratAbs_add_le (numFl / detFl - tEx) tEx
    rw [Rat.sub_add_cancel, ratAbs_of_nonneg (Rat.le_of_lt ht0)] at h1
    have h202u : (202 : Rat) / 99 * f64Eps ≤ (1 : Rat) / 100 :=
      rcg_mul_u_le (a := 202) (b := 99) (c := 1) (d := 100) (by decide) (by decide) (by decide)
    have h2 := Rat.le_trans hquot_err (Rat.mul_le_mul_of_nonneg_right h202u (Rat.le_of_lt ht0))
    have h101 : (1 : Rat) / 100 * tEx + tEx = (101 : Rat) / 100 * tEx := by
      conv => lhs; arg 2; rw [← Rat.one_mul tEx]
      rw [← Rat.add_mul, Rat.add_comm ((1 : Rat) / 100), rcf_rat_one_add_div h100ne,
        show (100 : Rat) + 1 = 101 from (Rat.natCast_add 100 1).symm]
    exact Rat.le_trans h1 (h101 ▸ rat_add_le_add h2 Rat.le_refl)
  have hquot_fin : ratAbs (numFl / detFl) ≤ f64MaxFinite := by
    apply rc_le_f64Max_of_pow2 (k := 1) (by decide)
    have hle2 := rc_rat_div_le_nat (a := 101) (b := 100) (c := 2) (by decide) (by decide)
    have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt ht1) (@Rat.natCast_nonneg 2)
    rw [Rat.mul_one] at h2
    exact Rat.le_trans hquot_abs
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hle2 (Rat.le_of_lt ht0)) h2)
  have htEx_ge_u : f64Eps ≤ tEx := by
    have hden_pos : (0 : Rat) < ratAbs (denI : Rat) :=
      rat_lt_of_lt_of_le (Rat.natCast_pos (a := 1).mpr (by decide)) (rc_int_abs_ge1 hden_ne)
    have hden_le53 : ratAbs (denI : Rat) ≤ ((2^53 : Nat) : Rat) :=
      Rat.le_trans (rc_int_abs_le_rat hden_le) (rat_natCast_le h2B53)
    have ht_eq : tEx = ratAbs (numI : Rat) / ratAbs (denI : Rat) := by
      dsimp only [tEx]; rw [← ratAbs_of_nonneg (Rat.le_of_lt ht0)]; exact ratAbs_div _ _
    rw [ht_eq]; unfold f64Eps; rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    exact Rat.le_trans (rat_inv_le_inv hden_pos hden_le53)
      (by have := Rat.mul_le_mul_of_nonneg_right (rc_int_abs_ge1 hnum_ne)
            (Rat.le_of_lt (Rat.inv_pos.mpr hden_pos))
          rwa [Rat.one_mul] at this)
  have heta_tEx : f64SubnormalHalfUlp ≤ (1 : Rat) / 100 * f64Eps * tEx := by
    have h1k_nn : (0 : Rat) ≤ (1 : Rat) / 1000 :=
      rc_rat_div_nn (@Rat.natCast_nonneg 1) (Rat.natCast_pos (a := 1000).mpr (by decide))
    have h1 := Rat.mul_le_mul_of_nonneg_left htEx_ge_u (Rat.mul_nonneg h1k_nn hu_nn)
    have hsm := rc_rat_div_le_div_nat (a := 1) (b := 1000) (c := 1) (d := 100)
      (by decide) (by decide) (by decide)
    exact Rat.le_trans heta_le (Rat.le_trans h1
      (Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right hsm hu_nn) (Rat.le_of_lt ht0)))
  have htFl_rel : ratAbs (fdiv64 rn numFl detFl - tEx) ≤ (31 : Rat) / 10 * f64Eps * tEx := by
    have hb := hrn.err_bound (numFl / detFl) hquot_fin
    have h1 := Rat.le_trans hb
      (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left hquot_abs hu_nn) heta_tEx)
    have htri := rc_ratAbs_sub_le (fdiv64 rn numFl detFl) (numFl / detFl) tEx
    have hsum := rat_add_le_add h1 hquot_err
    have hcoef : (101 : Rat) / 100 + (1 : Rat) / 100 + (202 : Rat) / 99 ≤ (31 : Rat) / 10 := by
      rw [rcf_rat_add_div, show (101 : Rat) + 1 = 102 from (Rat.natCast_add 101 1).symm]
      have he1 : (102 : Rat) / 100 = (10098 : Rat) / 9900 :=
        (rc_rat_div_cancel_mul_left (a := 102) (b := 100) (c := 99) (by decide)).symm
      have he2 : (202 : Rat) / 99 = (20200 : Rat) / 9900 :=
        (rc_rat_div_cancel_mul_left (a := 202) (b := 99) (c := 100) (by decide)).symm
      rw [he1, he2, rcf_rat_add_div, show (10098 : Rat) + 20200 = ((30298 : Nat) : Rat) from
        (Rat.natCast_add 10098 20200).symm]
      exact rc_rat_div_le_div_nat (a := 30298) (b := 9900) (c := 31) (d := 10)
        (by decide) (by decide) (by decide)
    have hre : f64Eps * ((101 : Rat) / 100 * tEx) + (1 : Rat) / 100 * f64Eps * tEx +
        (202 : Rat) / 99 * f64Eps * tEx =
        ((101 : Rat) / 100 + (1 : Rat) / 100 + (202 : Rat) / 99) * f64Eps * tEx := by
      rw [← Rat.mul_assoc f64Eps, Rat.mul_comm f64Eps ((101 : Rat) / 100),
        ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
    rw [hre] at hsum
    exact Rat.le_trans htri (Rat.le_trans hsum (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right hcoef hu_nn) (Rat.le_of_lt ht0)))
  have htFl_pos : 0 < fdiv64 rn numFl detFl := by
    have hlo := (ratAbs_le_iff.mp htFl_rel).1
    have h31u := rcg_mul_u_le (a := 31) (b := 10) (c := 1) (d := 2)
      (by decide) (by decide) (by decide)
    have hhalf_t : (0 : Rat) < (1 : Rat) / 2 * tEx :=
      Rat.mul_pos (by rw [Rat.div_def, Rat.one_mul]
                      exact Rat.inv_pos.mpr (Rat.natCast_pos (a := 2).mpr (by decide))) ht0
    have h3 := Rat.add_le_add_right (c := tEx).mpr
      (Rat.le_trans (Rat.neg_le_neg (Rat.mul_le_mul_of_nonneg_right h31u (Rat.le_of_lt ht0))) hlo)
    rw [Rat.sub_add_cancel] at h3
    have hre : -((1 : Rat) / 2 * tEx) + tEx = (1 : Rat) / 2 * tEx := by
      rw [Rat.add_comm, ← Rat.sub_eq_add_neg]
      conv => lhs; arg 1; rw [← Rat.one_mul tEx]
      rw [← rcf_rat_sub_mul, rcf_rat_one_sub_div (by decide),
        ← show (1 : Rat) + 1 = 2 from (Rat.natCast_add 1 1).symm, Rat.add_sub_cancel]
    exact rat_lt_of_lt_of_le hhalf_t (hre ▸ h3)
  have htFl_abs_err : ratAbs (fdiv64 rn numFl detFl - tEx) ≤ (31 : Rat) / 10 * f64Eps := by
    have h31nn : (0 : Rat) ≤ (31 : Rat) / 10 := rc_rat_div_nn (@Rat.natCast_nonneg 31) h10p
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt ht1) (Rat.mul_nonneg h31nn hu_nn)
    rw [Rat.mul_one] at h1; exact Rat.le_trans htFl_rel h1
  exact ⟨hdetFl_ne, htFl_pos, htFl_abs_err⟩

private theorem rc_noSnap_1d_step (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    {B : Nat} (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    {au bu av bv cu lo hi : Int} {tFl : Rat}
    (hau : au.natAbs ≤ B) (hbu : bu.natAbs ≤ B) (hav : av.natAbs ≤ B) (hbv : bv.natAbs ≤ B)
    (hloB : lo.natAbs ≤ B) (hhiB : hi.natAbs ≤ B) (hlo_le : lo ≤ hi) (hne : au ≠ bu)
    (ht0 : (0 : Rat) < ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat))
    (ht1 : ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) < 1)
    (hv_lo : (lo : Rat) ≤ (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat))
    (hv_hi : (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat) ≤ (hi : Rat))
    (htFl_pos : 0 < tFl)
    (ht_err : ratAbs (tFl - ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat)) ≤
      (31 : Rat) / 10 * f64Eps) :
    let vEx := (av : Rat) +
      ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) * ((bv - av : Int) : Rat)
    let rawV : Int :=
      if tFl ≤ 0 then av
      else if tFl ≥ 1 then bv
      else roundEvenRat (fadd64 rn (av : Rat) (fmul64 rn tFl ((bv - av : Int) : Rat)))
    let iv := clampInt rawV lo hi
    (Int64.ofInt iv).toInt = iv ∧ lo ≤ iv ∧ iv ≤ hi ∧
    ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2 + ((10 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
    (40 * B * B < 2^53 → ratAbs ((iv : Rat) - vEx) ≤ (1 : Rat) / 2) := by
  dsimp only
  have hu_pos := rc_f64_const_bounds.1
  have h31nn : (0 : Rat) ≤ (31 : Rat) / 10 :=
    rc_rat_div_nn (@Rat.natCast_nonneg 31) (Rat.natCast_pos (a := 10).mpr (by decide))
  simp only [Rat.not_le.mpr htFl_pos, ↓reduceIte]
  by_cases hge1 : tFl ≥ 1
  · simp only [hge1, ↓reduceIte]
    let tEx := ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat)
    let vEx := (av : Rat) + tEx * ((bv - av : Int) : Rat)
    have h1mt : (1 : Rat) - tEx ≤ (31 : Rat) / 10 * f64Eps := by
      rw [Rat.sub_eq_add_neg]
      exact Rat.le_trans (Rat.add_le_add_right (c := -tEx).mpr hge1)
        (by rw [← Rat.sub_eq_add_neg]; exact (ratAbs_le_iff.mp ht_err).2)
    have h62_10 : (31 : Rat) / 10 * 2 ≤ (10 : Rat) := by
      rw [Rat.div_def, rcf_rat_mul_right_comm, show (31 : Rat) * 2 = ((62 : Nat) : Rat) from
        (Rat.natCast_mul 31 2).symm, ← Rat.div_def]
      exact rc_rat_div_le_nat (a := 62) (b := 10) (c := 10) (by decide) (by decide)
    have hbv_err : ratAbs ((bv : Rat) - vEx) ≤ ((10 : Nat) : Rat) * (B : Rat) * f64Eps := by
      have heq : (bv : Rat) - vEx = ((1 : Rat) - tEx) * ((bv - av : Int) : Rat) := by
        dsimp only [vEx]
        rw [rcf_rat_sub_mul, Rat.one_mul, Rat.intCast_sub, Rat.sub_eq_add_neg (bv : Rat),
          Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg (bv : Rat), ← Rat.sub_eq_add_neg]
      rw [heq, ratAbs_mul, ratAbs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (Rat.le_of_lt ht1))]
      have hdv : ratAbs ((bv - av : Int) : Rat) ≤ (2 : Rat) * (B : Rat) := by
        have h2 : ((2 : Nat) : Rat) = 2 := rfl
        simpa only [Rat.natCast_mul, h2] using rc_int_abs_le_rat (rcf_i_sub_natAbs_le hbv hav)
      have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1mt (ratAbs_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left hdv (Rat.mul_nonneg h31nn (Rat.le_of_lt hu_pos)))
      have hre : (31 : Rat) / 10 * f64Eps * ((2 : Rat) * (B : Rat)) =
          ((31 : Rat) / 10 * 2) * (B : Rat) * f64Eps := by
        rw [← Rat.mul_assoc, rcf_rat_mul_right_comm ((31 : Rat) / 10) f64Eps 2,
          rcf_rat_mul_right_comm ((31 : Rat) / 10 * 2) f64Eps]
      rw [hre] at h1
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right h62_10 (@Rat.natCast_nonneg B)) (Rat.le_of_lt hu_pos))
    have hfin := rc_f64_finish_coord (B := B) (K := 10) (vFl := (bv : Rat)) hB1 hB52
      hau hbu hloB hhiB hlo_le hne hv_lo hv_hi hbv_err
    rw [roundEvenRat_int bv] at hfin; exact hfin
  · simp only [hge1, ↓reduceIte]
    have h93_10 : (2 * ((31 : Rat) / 10) + (31 : Rat) / 10) ≤ (10 : Rat) := by
      rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.add_mul, ← Rat.div_def,
        show (2 : Rat) * 31 = 62 from (Rat.natCast_mul 2 31).symm,
        show (62 : Rat) + 31 = ((93 : Nat) : Rat) from (Rat.natCast_add 62 31).symm]
      exact rc_rat_div_le_nat (a := 93) (b := 10) (c := 10) (by decide) (by decide)
    have hv_err0 := rc_f64_interp_err rn hrn B hB1 hB52 av bv hav hbv _ _ ((31 : Rat) / 10) ht0 ht1
      h31nn (rc_rat_div_le_nat (a := 31) (b := 10) (c := 4) (by decide) (by decide)) ht_err
    have hv_err10 : ratAbs (fadd64 rn (av : Rat) (fmul64 rn tFl ((bv - av : Int) : Rat)) -
        ((av : Rat) + ((cu - au : Int) : Rat) / ((bu - au : Int) : Rat) *
          ((bv - av : Int) : Rat))) ≤
        ((10 : Nat) : Rat) * (B : Rat) * f64Eps :=
      Rat.le_trans hv_err0 (Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right h93_10 (@Rat.natCast_nonneg B)) (Rat.le_of_lt hu_pos))
    exact rc_f64_finish_coord (B := B) (K := 10) hB1 hB52 hau hbu hloB hhiB hlo_le hne
      hv_lo hv_hi hv_err10

private theorem rc_f64_noSnap_eval_vert {rn : Rat → Rat} {p1 p2 p3 p4 a b c d : PointI64}
    {tFl : Rat} (hs : StrictCrossI64 p1 p2 p3 p4) (hx : p3.x = p4.x) (hpx : p1.x ≠ p2.x)
    (hcab : canonicalizeSegI64 p1 p2 = (a, b)) (hccd : canonicalizeSegI64 p3 p4 = (c, d))
    (hdet_ne : -(fmul64 rn ((d.y.toInt - c.y.toInt : Int) : Rat)
      ((b.x.toInt - a.x.toInt : Int) : Rat)) ≠ 0)
    (htFl_eq : fdiv64 rn
      (fmul64 rn ((a.x.toInt - c.x.toInt : Int) : Rat) ((d.y.toInt - c.y.toInt : Int) : Rat))
      (-(fmul64 rn ((d.y.toInt - c.y.toInt : Int) : Rat)
        ((b.x.toInt - a.x.toInt : Int) : Rat))) = tFl) :
    getSegmentIntersectionF64_noSnap rn p1 p2 p3 p4 =
      some { x := p3.x,
             y := Int64.ofInt (clampInt
               (if tFl ≤ 0 then a.y.toInt else if tFl ≥ 1 then b.y.toInt
                else roundEvenRat (fadd64 rn (a.y.toInt : Rat)
                  (fmul64 rn tFl ((b.y.toInt - a.y.toInt : Int) : Rat))))
               (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt)),
             z := 0 } := by
  unfold getSegmentIntersectionF64_noSnap
  rw [rc_ite6_vert (beq_false_of_ne hs.1) (beq_false_of_ne hs.2.1) hs.2.2.1
    (beq_false_of_ne hs.2.2.2.1) (beq_false_of_ne hs.2.2.2.2.1) hs.2.2.2.2.2
    (beq_iff_eq.mpr hx) (beq_false_of_ne hpx), hcab, hccd]
  dsimp only; rw [beq_false_of_ne hdet_ne, ite_eq_right (by decide), htFl_eq]

private theorem rc_f64_noSnap_eval_horz {rn : Rat → Rat} {p1 p2 p3 p4 a b c d : PointI64}
    {tFl : Rat} (hs : StrictCrossI64 p1 p2 p3 p4) (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x)
    (hpy : p1.y ≠ p2.y) (hcab : canonicalizeSegI64 p1 p2 = (a, b))
    (hccd : canonicalizeSegI64 p3 p4 = (c, d))
    (hdet_ne : fmul64 rn ((b.y.toInt - a.y.toInt : Int) : Rat)
      ((d.x.toInt - c.x.toInt : Int) : Rat) ≠ 0)
    (htFl_eq : fdiv64 rn
      (-(fmul64 rn ((a.y.toInt - c.y.toInt : Int) : Rat) ((d.x.toInt - c.x.toInt : Int) : Rat)))
      (fmul64 rn ((b.y.toInt - a.y.toInt : Int) : Rat)
        ((d.x.toInt - c.x.toInt : Int) : Rat)) = tFl) :
    getSegmentIntersectionF64_noSnap rn p1 p2 p3 p4 =
      some { x := Int64.ofInt (clampInt
               (if tFl ≤ 0 then a.x.toInt else if tFl ≥ 1 then b.x.toInt
                else roundEvenRat (fadd64 rn (a.x.toInt : Rat)
                  (fmul64 rn tFl ((b.x.toInt - a.x.toInt : Int) : Rat))))
               (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt)),
             y := p3.y, z := 0 } := by
  unfold getSegmentIntersectionF64_noSnap
  rw [rc_ite6_horz (beq_false_of_ne hs.1) (beq_false_of_ne hs.2.1) hs.2.2.1
    (beq_false_of_ne hs.2.2.2.1) (beq_false_of_ne hs.2.2.2.2.1) hs.2.2.2.2.2
    (beq_false_of_ne hnx) (beq_iff_eq.mpr hy) (beq_false_of_ne hpy), hcab, hccd]
  dsimp only; rw [beq_false_of_ne hdet_ne, ite_eq_right (by decide), htFl_eq]

private theorem rc_f64_noSnap_vert_t (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    {B : Nat} (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52) {p3 p4 a b c d : PointI64}
    (hx : p3.x = p4.x) (hny : p3.y ≠ p4.y) (hccd : canonicalizeSegI64 p3 p4 = (c, d))
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (haB : a.x.toInt.natAbs ≤ B) (hbB : b.x.toInt.natAbs ≤ B)
    (ht0 : (0 : Rat) < ((p3.x.toInt - a.x.toInt : Int) : Rat) /
      ((b.x.toInt - a.x.toInt : Int) : Rat))
    (ht1 : ((p3.x.toInt - a.x.toInt : Int) : Rat) /
      ((b.x.toInt - a.x.toInt : Int) : Rat) < 1) :
    ∃ tFl : Rat,
      -(fmul64 rn ((d.y.toInt - c.y.toInt : Int) : Rat)
          ((b.x.toInt - a.x.toInt : Int) : Rat)) ≠ 0 ∧
      fdiv64 rn
        (fmul64 rn ((a.x.toInt - c.x.toInt : Int) : Rat) ((d.y.toInt - c.y.toInt : Int) : Rat))
        (-(fmul64 rn ((d.y.toInt - c.y.toInt : Int) : Rat)
          ((b.x.toInt - a.x.toInt : Int) : Rat))) = tFl ∧
      0 < tFl ∧
      ratAbs (tFl - ((p3.x.toInt - a.x.toInt : Int) : Rat) /
        ((b.x.toInt - a.x.toInt : Int) : Rat)) ≤ (31 : Rat) / 10 * f64Eps := by
  have hcdB := rc_canon_bounds hccd hp3 hp4; have hpair := rc_canon_pair hccd
  have hcx : c.x.toInt = p3.x.toInt :=
    hpair.elim (fun ⟨hc, _⟩ => by rw [hc]) (fun ⟨hc, _⟩ => by rw [hc, hx])
  have hcdy_ne : d.y.toInt - c.y.toInt ≠ 0 := by
    have hnyI : p3.y.toInt ≠ p4.y.toInt := fun h => hny (Int64.toInt_inj.mp h)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hnyI (Int.eq_of_sub_eq_zero h).symm
    · exact fun h => hnyI (Int.eq_of_sub_eq_zero h)
  have hnum_eq : fmul64 rn ((a.x.toInt - c.x.toInt : Int) : Rat)
      ((d.y.toInt - c.y.toInt : Int) : Rat) =
      -(fmul64 rn ((p3.x.toInt - a.x.toInt : Int) : Rat)
        ((d.y.toInt - c.y.toInt : Int) : Rat)) := by
    unfold fmul64; rw [← hrn.neg_sym]; congr 1
    rw [hcx, ← Int.neg_sub p3.x.toInt a.x.toInt, Rat.intCast_neg, Rat.neg_mul]
  have hdet_eq : -(fmul64 rn ((d.y.toInt - c.y.toInt : Int) : Rat)
      ((b.x.toInt - a.x.toInt : Int) : Rat)) =
      -(fmul64 rn ((b.x.toInt - a.x.toInt : Int) : Rat)
        ((d.y.toInt - c.y.toInt : Int) : Rat)) := by
    unfold fmul64; congr 2; exact Rat.mul_comm _ _
  rcases rc_f64_t_noSnap_err rn hrn B hB1 hB52
    (p3.x.toInt - a.x.toInt) (b.x.toInt - a.x.toInt) (d.y.toInt - c.y.toInt)
    (rcf_i_sub_natAbs_le hp3.1 haB) (rcf_i_sub_natAbs_le hbB haB)
    hcdy_ne (rcf_i_sub_natAbs_le hcdB.2.2 hcdB.1.2) ht0 ht1 with ⟨hdet0, htpos, hterr⟩
  refine ⟨_, ?_, ?_, htpos, hterr⟩
  · rw [hdet_eq]; intro h; exact hdet0 (by have := congrArg (-·) h; rwa [Rat.neg_neg] at this)
  · unfold fdiv64; rw [hnum_eq, hdet_eq, rcg_neg_div]

private theorem rc_f64_noSnap_horz_t (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    {B : Nat} (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52) {p3 p4 a b c d : PointI64}
    (hy : p3.y = p4.y) (hnx : p3.x ≠ p4.x) (hccd : canonicalizeSegI64 p3 p4 = (c, d))
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (haB : a.y.toInt.natAbs ≤ B) (hbB : b.y.toInt.natAbs ≤ B)
    (ht0 : (0 : Rat) < ((p3.y.toInt - a.y.toInt : Int) : Rat) /
      ((b.y.toInt - a.y.toInt : Int) : Rat))
    (ht1 : ((p3.y.toInt - a.y.toInt : Int) : Rat) /
      ((b.y.toInt - a.y.toInt : Int) : Rat) < 1) :
    ∃ tFl : Rat,
      fmul64 rn ((b.y.toInt - a.y.toInt : Int) : Rat)
        ((d.x.toInt - c.x.toInt : Int) : Rat) ≠ 0 ∧
      fdiv64 rn
        (-(fmul64 rn ((a.y.toInt - c.y.toInt : Int) : Rat) ((d.x.toInt - c.x.toInt : Int) : Rat)))
        (fmul64 rn ((b.y.toInt - a.y.toInt : Int) : Rat)
          ((d.x.toInt - c.x.toInt : Int) : Rat)) = tFl ∧
      0 < tFl ∧
      ratAbs (tFl - ((p3.y.toInt - a.y.toInt : Int) : Rat) /
        ((b.y.toInt - a.y.toInt : Int) : Rat)) ≤ (31 : Rat) / 10 * f64Eps := by
  have hcdB := rc_canon_bounds hccd hp3 hp4; have hpair := rc_canon_pair hccd
  have hcy : c.y.toInt = p3.y.toInt :=
    hpair.elim (fun ⟨hc, _⟩ => by rw [hc]) (fun ⟨hc, _⟩ => by rw [hc, hy])
  have hcdx_ne : d.x.toInt - c.x.toInt ≠ 0 := by
    have hnxI : p3.x.toInt ≠ p4.x.toInt := fun h => hnx (Int64.toInt_inj.mp h)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hnxI (Int.eq_of_sub_eq_zero h).symm
    · exact fun h => hnxI (Int.eq_of_sub_eq_zero h)
  have hnum_eq : -(fmul64 rn ((a.y.toInt - c.y.toInt : Int) : Rat)
      ((d.x.toInt - c.x.toInt : Int) : Rat)) =
      fmul64 rn ((p3.y.toInt - a.y.toInt : Int) : Rat)
        ((d.x.toInt - c.x.toInt : Int) : Rat) := by
    unfold fmul64; rw [← hrn.neg_sym]; congr 1
    rw [hcy, ← Rat.neg_mul, ← Rat.intCast_neg, Int.neg_sub]
  rcases rc_f64_t_noSnap_err rn hrn B hB1 hB52
    (p3.y.toInt - a.y.toInt) (b.y.toInt - a.y.toInt) (d.x.toInt - c.x.toInt)
    (rcf_i_sub_natAbs_le hp3.2 haB) (rcf_i_sub_natAbs_le hbB haB)
    hcdx_ne (rcf_i_sub_natAbs_le hcdB.2.1 hcdB.1.1) ht0 ht1 with ⟨hdet0, htpos, hterr⟩
  exact ⟨_, hdet0, by rw [hnum_eq], htpos, hterr⟩

/--
  **TRACK B HEADLINE THEOREM (`rectClipGetLineF64_tangential_bound`)**:
  Universal IEEE-754 binary64 (`double`, ANY `rn` with `IsIEEE64Rounding rn`) tangential error
  bound for unmodified C++ `GetSegmentIntersection` calling `double` `GetLineIntersectPt`
  (`getSegmentIntersectionF64_noSnap`, with intermediate `num` and `det` products):
  - For all coordinates bounded by `1 ≤ B ≤ 2^52`:
    1. Returns `none` iff `¬ SegsIntersectSpecQ ... true` (`det` never rounds to `0`!);
    2. Returns `some ip` with `ValidI64 ip`, `SegsIntersectSpecQ ... true`, `onAxisAlignedEdge`,
       EXACT `0` normal error, and tangential error `≤ 1/2 + 10 * B / 2^53`;
    3. In the sub-threshold regime `40 * B^2 < 2^53`, tangential error is `≤ 1/2`!
-/
public theorem rectClipGetLineF64_tangential_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (B : Nat) (hB1 : 1 ≤ B) (hB52 : B ≤ 2^52)
    (p1 p2 p3 p4 : PointI64)
    (hp1 : p1.x.toInt.natAbs ≤ B ∧ p1.y.toInt.natAbs ≤ B)
    (hp2 : p2.x.toInt.natAbs ≤ B ∧ p2.y.toInt.natAbs ≤ B)
    (hp3 : p3.x.toInt.natAbs ≤ B ∧ p3.y.toInt.natAbs ≤ B)
    (hp4 : p4.x.toInt.natAbs ≤ B ∧ p4.y.toInt.natAbs ≤ B)
    (haxis : (p3.x = p4.x ∧ p3.y ≠ p4.y) ∨ (p3.y = p4.y ∧ p3.x ≠ p4.x)) :
    match getSegmentIntersectionF64_noSnap rn p1 p2 p3 p4 with
    | none => ¬ SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true
    | some ip =>
      ValidI64 ip ∧
      SegsIntersectSpecQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64 true ∧
      onAxisAlignedEdge ip.toPoint64 p3.toPoint64 p4.toPoint64 ∧
      let (qx, qy) := exactCrossingQ p1.toPoint64 p2.toPoint64 p3.toPoint64 p4.toPoint64
      (p3.x = p4.x → ip.x = p3.x ∧
        ratAbs ((ip.y.toInt : Rat) - qy) ≤
          (1 : Rat) / 2 + ((10 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
        (40 * B * B < 2^53 → ratAbs ((ip.y.toInt : Rat) - qy) ≤ (1 : Rat) / 2)) ∧
      (p3.y = p4.y → ip.y = p3.y ∧
        ratAbs ((ip.x.toInt : Rat) - qx) ≤
          (1 : Rat) / 2 + ((10 * B : Nat) : Rat) / ((2^53 : Nat) : Rat) ∧
        (40 * B * B < 2^53 → ratAbs ((ip.x.toInt : Rat) - qx) ≤ (1 : Rat) / 2)) := by
  have h1 := rc_valid_of_natAbs_le_B hB52 hp1; have h2 := rc_valid_of_natAbs_le_B hB52 hp2
  have h3 := rc_valid_of_natAbs_le_B hB52 hp3; have h4 := rc_valid_of_natAbs_le_B hB52 hp4
  rcases rc_pre_cases p1 p2 p3 p4 with hpre | hs
  · have heq : getSegmentIntersectionF64_noSnap rn p1 p2 p3 p4 =
        getSegmentIntersectionI64_128 p1 p2 p3 p4 := by
      unfold getSegmentIntersectionF64_noSnap getSegmentIntersectionI64_128
      exact rc_ite6_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpre
    rw [heq]; exact rc_f64_from_exact (B := B) (K := 10) (M := 40) h1 h2 h3 h4 haxis
  · have hseg := rc_strict_cross_seg_ex h1 h2 h3 h4 hs
    rcases hcab : canonicalizeSegI64 p1 p2 with ⟨a, b⟩
    rcases hccd : canonicalizeSegI64 p3 p4 with ⟨c, d⟩
    have habB := rc_canon_bounds hcab hp1 hp2
    rcases haxis with hx | hy
    · have hv := rc_strict_cross_vert h1 h2 h3 h4 hs.1 hs.2.1 hseg hcab hx.1 hx.2
      rcases rc_f64_noSnap_vert_t rn hrn hB1 hB52 hx.1 hx.2 hccd hp3 hp4 habB.1.1 habB.2.1
        hv.2.2.1 hv.2.2.2.1 with ⟨tFl, ht⟩
      have hm := rc_minmax_natAbs_le hp3.2 hp4.2
      have hst := rc_noSnap_1d_step rn hrn hB1 hB52
        (lo := min p3.y.toInt p4.y.toInt) (hi := max p3.y.toInt p4.y.toInt)
        habB.1.1 habB.2.1 habB.1.2 habB.2.2 hm.1 hm.2.1 hm.2.2
        (fun h => hv.2.1 (Int64.toInt_inj.mp h)) hv.2.2.1 hv.2.2.2.1
        hv.2.2.2.2.1 hv.2.2.2.2.2.1 ht.2.2.1 ht.2.2.2
      have hev := rc_f64_noSnap_eval_vert (rn := rn) hs hx.1 hv.1 hcab hccd ht.1 ht.2.1
      dsimp only at hst
      generalize hiv : clampInt _ (min p3.y.toInt p4.y.toInt) (max p3.y.toInt p4.y.toInt) = iv
        at hst hev
      rw [hev]
      exact rc_f64_close_vert (K := 10) (M := 40) hB52 hp3 hp4 hx.1 hx.2 hseg hv.2.2.2.2.2.2 hst
    · have hh := rc_strict_cross_horz h1 h2 h3 h4 hs.1 hs.2.1 hseg hcab hy.1 hy.2
      rcases rc_f64_noSnap_horz_t rn hrn hB1 hB52 hy.1 hy.2 hccd hp3 hp4 habB.1.2 habB.2.2
        hh.2.2.1 hh.2.2.2.1 with ⟨tFl, ht⟩
      have hm := rc_minmax_natAbs_le hp3.1 hp4.1
      have hst := rc_noSnap_1d_step rn hrn hB1 hB52
        (lo := min p3.x.toInt p4.x.toInt) (hi := max p3.x.toInt p4.x.toInt)
        habB.1.2 habB.2.2 habB.1.1 habB.2.1 hm.1 hm.2.1 hm.2.2
        (fun h => hh.2.1 (Int64.toInt_inj.mp h)) hh.2.2.1 hh.2.2.2.1
        hh.2.2.2.2.1 hh.2.2.2.2.2.1 ht.2.2.1 ht.2.2.2
      have hev := rc_f64_noSnap_eval_horz (rn := rn) hs hy.1 hy.2 hh.1 hcab hccd ht.1 ht.2.1
      dsimp only at hst
      generalize hiv : clampInt _ (min p3.x.toInt p4.x.toInt) (max p3.x.toInt p4.x.toInt) = iv
        at hst hev
      rw [hev]
      exact rc_f64_close_horz (K := 10) (M := 40) hB52 hp3 hp4 hy.1 hy.2 hseg hh.2.2.2.2.2.2 hst

end LeanQbe.T.Examples.Clipper2.Proofs
