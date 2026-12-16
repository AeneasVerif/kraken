/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Triangulation
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.TriangulationArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.TriangulationArithMathAdaptive: Track B machine-checked
  IEEE-754 binary64 (`IsIEEE64Rounding`) relative-error calculus and adaptive predicate exactness
  proofs for Clipper2 Constrained Delaunay Triangulation (complementing `TriangulationArithMath`):
  1. IEEE-754 binary64 relative-error calculus (`IsIEEE64Rounding`).
  2. `inCircleSignAdaptive_exact_across_maxCoord`.
  3. `compareEdgeYAtXAdaptive_exact_across_maxCoord`.

  Pure Lean 4 `Init` only, `0` `sorry`, `0` `native_decide`, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Local `Nat` / `Int` / `Rat` Helpers (Building on `MicroKit`) -/

private theorem nat_le_pow_mono' {n e1 e2 : Nat} (h : n ≤ 2 ^ e1) (he : e1 ≤ e2) : n ≤ 2 ^ e2 :=
  Nat.le_trans h (Nat.pow_le_pow_right Nat.zero_lt_two he)

private theorem int_natAbs_sub_le (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
  rw [Int.sub_eq_add_neg]; simpa only [Int.natAbs_neg] using Int.natAbs_add_le a (-b)

private theorem r_intCast_lt_iff {a b : Int} : ((a : Rat) < (b : Rat)) ↔ a < b := by
  rw [Rat.lt_iff_sub_pos, ← Rat.intCast_sub, Rat.intCast_pos, Int.sub_pos]

private theorem r_natCast_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]; exact rat_intCast_lt (Int.ofNat_lt.mpr h)

private theorem r_intCast_eq_zero {a : Int} (h : (a : Rat) = 0) : a = 0 :=
  Rat.intCast_inj.mp h

private theorem r_mul_le_mul {a b c d : Rat}
    (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1 hc) (rat_mul_le_mul_of_nonneg_left h2 hb)

private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem r_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem r_natCast_add (m n : Nat) : ((m + n : Nat) : Rat) = (m : Rat) + (n : Rat) := by
  rw [← Rat.intCast_natCast, Int.natCast_add, Rat.intCast_add, Rat.intCast_natCast,
    Rat.intCast_natCast]

private theorem r_natCast_mul (m n : Nat) : ((m * n : Nat) : Rat) = (m : Rat) * (n : Rat) := by
  rw [← Rat.intCast_natCast, Int.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast,
    Rat.intCast_natCast]

private theorem r_add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  rw [Rat.add_comm a c, Rat.add_comm b d]
  exact rat_lt_of_le_of_lt (Rat.add_le_add_right.mpr h2) (Rat.add_lt_add_left.mpr h1)

private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1

private theorem r_eq_of_sub_zero {a b : Rat} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h; rwa [Rat.sub_add_cancel, Rat.zero_add] at h1

private theorem r_two_mul (x : Rat) : 2 * x = x + x := by
  have h2 : (2 : Rat) = 1 + 1 := by
    change ((1 + 1 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); exact r_natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]

private theorem r_le_add_of_nonneg_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := Rat.add_le_add_right (c := -b).mpr h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1

private theorem r_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have h1 := Rat.add_le_add_right (c := b).mpr h; rwa [Rat.sub_add_cancel] at h1

private theorem r_lt_add_of_sub_lt {a b c : Rat} (h : a - b < c) : a < c + b := by
  have h1 := Rat.add_lt_add_left (c := b).mpr h
  rwa [Rat.add_comm b (a - b), Rat.sub_add_cancel, Rat.add_comm b c] at h1

private theorem r_sub_neg_of_lt {a b : Rat} (h : a < b) : a - b < 0 := by
  have h1 := Rat.add_lt_add_left (c := -b).mpr h
  rwa [Rat.add_comm (-b) a, ← Rat.sub_eq_add_neg, Rat.neg_add_cancel] at h1

private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
    ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]

private theorem r_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := fun e => by
    have h1 := congrArg (a⁻¹ * ·) e
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have hp : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc a b, ← Rat.mul_assoc b b⁻¹, Rat.mul_inv_cancel _ hb, Rat.one_mul,
      Rat.mul_inv_cancel _ ha]
  have h1 := congrArg ((a * b)⁻¹ * ·) hp
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h1
  exact h1.symm

private theorem r_nat_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, ← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact rat_div_le_div (Int.natCast_pos.mpr hb) (Int.natCast_pos.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)

private theorem r_nat_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  have hpb := r_natCast_lt hb; have hpd := r_natCast_lt hd
  have h1 := Rat.mul_lt_mul_of_pos_right (r_natCast_lt h)
    (Rat.mul_pos (Rat.inv_pos.mpr hpb) (Rat.inv_pos.mpr hpd))
  rw [r_natCast_mul, r_natCast_mul] at h1
  have hL : (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (a : Rat) / (b : Rat) := by
    rw [Rat.mul_assoc (a : Rat), r_mul_left_comm (d : Rat) (b : Rat)⁻¹,
      Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hpd), Rat.mul_one, Rat.div_def]
  have hR : (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (c : Rat) / (d : Rat) := by
    rw [Rat.mul_assoc (c : Rat), ← Rat.mul_assoc (b : Rat),
      Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hpb), Rat.one_mul, Rat.div_def]
  rwa [hL, hR] at h1

private theorem r_nat_div_nonneg (a b : Nat) (hb : 0 < b) : (0 : Rat) ≤ (a : Rat) / (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact rat_div_nonneg (Int.natCast_nonneg a) (Int.natCast_pos.mpr hb)

private theorem r_nat_div_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact rat_div_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr hb)

private theorem r_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, r_mul_inv hb hd, Rat.mul_comm d⁻¹ b⁻¹,
    Rat.mul_assoc a b⁻¹, r_mul_left_comm b⁻¹ c, ← Rat.mul_assoc a c]

private theorem r_nat_div_le_one {a b : Nat} (hb : 0 < b) (h : a ≤ b) :
    (a : Rat) / (b : Rat) ≤ 1 := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact rat_div_le_int (c := 1) (Int.natCast_pos.mpr hb)
    (by rw [Int.one_mul]; exact Int.ofNat_le.mpr h)

/-! ## 1. IEEE-754 Binary64 Relative-Error Calculus (`IsIEEE64Rounding`) -/

private theorem ratAbs_sub_le (a b : Rat) : ratAbs (a - b) ≤ ratAbs a + ratAbs b := by
  rw [Rat.sub_eq_add_neg, ← ratAbs_neg b]; exact ratAbs_add_le a (-b)

private theorem ratAbs_abs_sub_le (a b : Rat) :
    ratAbs (ratAbs a - ratAbs b) ≤ ratAbs (a - b) := by
  have h1 : ratAbs a - ratAbs b ≤ ratAbs (a - b) := r_sub_le_of_le_add (by
    have ha : a = (a - b) + b := (Rat.sub_add_cancel (a := a) (b := b)).symm
    conv => lhs; rw [ha]
    exact ratAbs_add_le (a - b) b)
  have h2 : ratAbs b - ratAbs a ≤ ratAbs (a - b) := r_sub_le_of_le_add (by
    have hb : b = (b - a) + a := (Rat.sub_add_cancel (a := b) (b := a)).symm
    have hle : ratAbs b ≤ ratAbs (b - a) + ratAbs a := by
      conv => lhs; rw [hb]
      exact ratAbs_add_le (b - a) a
    rwa [← Rat.neg_sub a b, ratAbs_neg] at hle)
  refine ratAbs_le_iff.mpr ⟨?_, h1⟩
  have h3 := Rat.neg_le_neg h2; rwa [Rat.neg_sub] at h3

private theorem ratAbs_tri (a b c : Rat) : ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  rw [← r_sub_add_sub a b c]; exact ratAbs_add_le _ _

private theorem ratAbs_eq_zero_iff {q : Rat} : ratAbs q = 0 ↔ q = 0 :=
  ⟨fun h =>
    have hp := ratAbs_le_iff.mp (h ▸ Rat.le_refl (a := (0 : Rat)))
    Rat.le_antisymm hp.2 (Rat.neg_zero ▸ hp.1),
   fun h => by rw [h, ratAbs_of_nonneg Rat.le_refl]⟩

private theorem same_sign_of_err_lt_abs {x y : Rat} (h : ratAbs (x - y) < ratAbs x) :
    y ≠ 0 ∧ (x > 0 ↔ y > 0) ∧ (x < 0 ↔ y < 0) := by
  have hxne : x ≠ 0 := fun e => by
    rw [e, ratAbs_of_nonneg Rat.le_refl] at h; exact Rat.not_lt.mpr (ratAbs_nonneg _) h
  by_cases hx : x < 0
  · rw [ratAbs_of_neg hx] at h
    have hy_neg : y < 0 := by
      have hsym : ratAbs (y - x) < -x := by rw [← Rat.neg_sub x y, ratAbs_neg]; exact h
      have hsub := rat_lt_of_le_of_lt (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs (y - x)))).2 hsym
      have h2 := Rat.add_lt_add_left (c := x).mpr hsub
      rwa [Rat.add_comm x (y - x), Rat.sub_add_cancel, Rat.add_neg_cancel] at h2
    exact ⟨fun e => Rat.lt_irrefl (e ▸ hy_neg),
      ⟨fun hp => False.elim (Rat.lt_irrefl (rat_lt_trans hx hp)),
       fun hp => False.elim (Rat.lt_irrefl (rat_lt_trans hy_neg hp))⟩,
      ⟨fun _ => hy_neg, fun _ => hx⟩⟩
  · have hxpos : 0 < x := Rat.lt_of_le_of_ne (Rat.not_lt.mp hx) hxne.symm
    rw [ratAbs_of_nonneg (Rat.le_of_lt hxpos)] at h
    have hy_pos : 0 < y := by
      have hsub := rat_lt_of_le_of_lt (ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs (x - y)))).2 h
      have h2 := Rat.add_lt_add_left (c := -x).mpr (r_lt_add_of_sub_lt hsub)
      rwa [Rat.neg_add_cancel, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h2
    exact ⟨rat_ne_zero_of_pos hy_pos, ⟨fun _ => hy_pos, fun _ => hxpos⟩,
      ⟨fun hn => absurd hn hx, fun hn => False.elim (Rat.lt_irrefl (rat_lt_trans hn hy_pos))⟩⟩

private theorem f64Eps_pos : (0 : Rat) < f64Eps := by
  unfold f64Eps; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (rat_pow2_pos 53)

private theorem f64Eps_lt : f64Eps < (1 : Rat) / (1000000000000000 : Nat) := by
  unfold f64Eps
  change ((1 : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat) <
    ((1 : Nat) : Rat) / ((1000000000000000 : Nat) : Rat)
  exact r_nat_div_lt (d_true rfl) (d_true rfl) (d_true rfl)

private theorem f64SubnormalHalfUlp_le_eps : f64SubnormalHalfUlp ≤ f64Eps :=
  rat_inv_pow2_le (a := 53) (b := 1075) (d_true rfl)

private theorem f64MaxFinite_gt_2p255 : 2 * ((2 ^ 255 : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite
  exact r_mul_le_mul (rat_natCast_le (a := 2) (b := 2 ^ 53 - 1) (d_true rfl))
    (rat_pow2_le (a := 255) (b := 971) (d_true rfl))
    (rat_natCast_le (Nat.zero_le _)) (rat_natCast_le (Nat.zero_le _))

private theorem rat_le_maxFinite_of_255 {q : Rat} (h : q ≤ 2 * ((2 ^ 255 : Nat) : Rat)) :
    q ≤ f64MaxFinite := Rat.le_trans h f64MaxFinite_gt_2p255

private theorem rn_int_rel_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) (z : Int)
    (hz : z.natAbs ≤ 2 ^ 64) :
    ratAbs (rn (z : Rat) - (z : Rat)) ≤ 2 * f64Eps * ratAbs (z : Rat) := by
  by_cases h0 : z = 0
  · subst h0; change ratAbs (rn 0 - 0) ≤ 2 * f64Eps * ratAbs 0
    rw [hrn.zero_eq, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.mul_zero]; exact Rat.le_refl
  · have hleMax : ratAbs (z : Rat) ≤ f64MaxFinite := by
      rw [ratAbs_intCast]
      have h1 := rat_natCast_le (nat_le_pow_mono' hz (d_true rfl : 64 ≤ 255))
      exact rat_le_maxFinite_of_255 (Rat.le_trans h1
        (by rw [r_two_mul]; exact r_le_add_of_nonneg_r (rat_natCast_le (Nat.zero_le _))))
    have hge1 : (1 : Rat) ≤ ratAbs (z : Rat) := by
      rw [ratAbs_intCast]; change ((1 : Nat) : Rat) ≤ _
      exact rat_natCast_le (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h0))
    have heta : f64SubnormalHalfUlp ≤ f64Eps * ratAbs (z : Rat) :=
      Rat.le_trans f64SubnormalHalfUlp_le_eps (by
        have h := rat_mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt f64Eps_pos)
        rwa [Rat.mul_one] at h)
    have hsum := rat_add_le_add (Rat.le_refl (a := f64Eps * ratAbs (z : Rat))) heta
    rw [← r_two_mul, ← Rat.mul_assoc] at hsum
    exact Rat.le_trans (hrn.err_bound (z : Rat) hleMax) hsum

private theorem fadd64_err_of_sum_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {s : Rat} {S M : Int} {r rOut : Rat}
    (hM0 : 0 ≤ M) (hSM : ratAbs (S : Rat) ≤ (M : Rat))
    (hs : ratAbs (s - (S : Rat)) ≤ r * (M : Rat))
    (hr1 : r ≤ 1) (hM_max : M.natAbs ≤ 2 ^ 255) (hrout : r + 3 * f64Eps ≤ rOut) :
    ratAbs (rn s - (S : Rat)) ≤ rOut * (M : Rat) := by
  have hMQ : (0 : Rat) ≤ (M : Rat) := Rat.intCast_nonneg.mpr hM0
  by_cases hM : M = 0
  · subst hM; have h0r : ((0 : Int) : Rat) = 0 := rfl
    rw [h0r] at hSM hs; rw [Rat.mul_zero] at hs
    have hS0 := r_intCast_eq_zero (ratAbs_eq_zero_iff.mp (Rat.le_antisymm hSM (ratAbs_nonneg _)))
    subst hS0; rw [h0r, r_sub_zero] at hs
    have hs0 := ratAbs_eq_zero_iff.mp (Rat.le_antisymm hs (ratAbs_nonneg _))
    rw [h0r, hs0, hrn.zero_eq, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl, Rat.mul_zero]
    exact Rat.le_refl
  · have hge1 : (1 : Rat) ≤ (M : Rat) := by
      change ((1 : Int) : Rat) ≤ _
      exact rat_intCast_le (Int.add_one_le_iff.mpr (i_lt_of_le_ne hM0 (Ne.symm hM)))
    have hs_abs : ratAbs s ≤ 2 * (M : Rat) := by
      have h1 := ratAbs_tri s (S : Rat) 0; rw [r_sub_zero, r_sub_zero] at h1
      have h2 := Rat.le_trans hs (by
        have hm := rat_mul_le_mul_of_nonneg_right hr1 hMQ; rwa [Rat.one_mul] at hm)
      have h3 := rat_add_le_add h2 hSM; rw [← r_two_mul] at h3; exact Rat.le_trans h1 h3
    have hleMax : ratAbs s ≤ f64MaxFinite := by
      have h1 : (M : Rat) ≤ ((2 ^ 255 : Nat) : Rat) := by
        have hm := ratAbs_intCast M; rw [ratAbs_of_nonneg hMQ] at hm
        rw [hm]; exact rat_natCast_le hM_max
      exact rat_le_maxFinite_of_255
        (Rat.le_trans hs_abs (rat_mul_le_mul_of_nonneg_left h1 (d_true rfl)))
    have heta : f64SubnormalHalfUlp ≤ f64Eps * (M : Rat) :=
      Rat.le_trans f64SubnormalHalfUlp_le_eps (by
        have hm := rat_mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt f64Eps_pos)
        rwa [Rat.mul_one] at hm)
    have hmul_eps : f64Eps * ratAbs s ≤ 2 * f64Eps * (M : Rat) := by
      have h := rat_mul_le_mul_of_nonneg_left hs_abs (Rat.le_of_lt f64Eps_pos)
      rwa [← Rat.mul_assoc, Rat.mul_comm f64Eps 2] at h
    have h3e : 2 * f64Eps * (M : Rat) + f64Eps * (M : Rat) = 3 * f64Eps * (M : Rat) := by
      rw [← Rat.add_mul]
      have h3 : (2 : Rat) * f64Eps + f64Eps = (3 : Rat) * f64Eps := by
        conv => lhs; arg 2; rw [← Rat.one_mul f64Eps]
        rw [← Rat.add_mul]
        have h21 : (2 : Rat) + 1 = 3 := by
          change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 + 1 : Nat) : Rat)
          exact (r_natCast_add 2 1).symm
        rw [h21]
      rw [h3]
    have hrn_tot : ratAbs (rn s - s) ≤ 3 * f64Eps * (M : Rat) :=
      Rat.le_trans (hrn.err_bound s hleMax) (h3e ▸ rat_add_le_add hmul_eps heta)
    have htri := Rat.le_trans (ratAbs_tri (rn s) s (S : Rat)) (rat_add_le_add hrn_tot hs)
    rw [Rat.add_comm (3 * f64Eps * (M : Rat)), ← Rat.add_mul] at htri
    exact Rat.le_trans htri (rat_mul_le_mul_of_nonneg_right hrout hMQ)

private theorem f64Eps_mul_nonneg {c : Nat} : (0 : Rat) ≤ (c : Rat) * f64Eps :=
  Rat.mul_nonneg (rat_natCast_le (Nat.zero_le c)) (Rat.le_of_lt f64Eps_pos)

private theorem f64Eps_mul_le_quarter {c : Nat} (hc : c ≤ 1000) :
    (c : Rat) * f64Eps ≤ (1 : Rat) / 4 := by
  have h1 := rat_mul_le_mul_of_nonneg_right (rat_natCast_le hc) (Rat.le_of_lt f64Eps_pos)
  have h2 := Rat.mul_lt_mul_of_pos_left f64Eps_lt (r_natCast_lt (d_true rfl : 0 < 1000))
  have h3 : ((1000 : Nat) : Rat) * ((1 : Rat) / (1000000000000000 : Nat)) ≤
      ((1 : Nat) : Rat) / ((4 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]
    exact r_nat_div_le (d_true rfl) (d_true rfl) (d_true rfl)
  exact Rat.le_trans h1 (Rat.le_trans (Rat.le_of_lt h2) h3)

private theorem f64Eps_lin_bound {a d : Nat} (hd : a ≤ d) :
    (a : Rat) * f64Eps ≤ (d : Rat) * f64Eps :=
  rat_mul_le_mul_of_nonneg_right (rat_natCast_le hd) (Rat.le_of_lt f64Eps_pos)

private theorem f64Eps_quad_bound {a b d : Nat}
    (ha1 : a ≤ 100) (hb1 : b ≤ 100) (hd : a + b + 4 ≤ d) :
    (a : Rat) * f64Eps + (b : Rat) * f64Eps + ((a : Rat) * f64Eps) * ((b : Rat) * f64Eps) +
      3 * f64Eps ≤ (d : Rat) * f64Eps := by
  have heps0 := Rat.le_of_lt f64Eps_pos
  have hab : a * b ≤ 10000 := Nat.le_trans (Nat.mul_le_mul ha1 hb1) (d_true rfl)
  have h1 : ((a * b : Nat) : Rat) * f64Eps ≤ 1 := by
    have h2 := rat_mul_le_mul_of_nonneg_right (rat_natCast_le hab) heps0
    have h3 := Rat.mul_lt_mul_of_pos_left f64Eps_lt (r_natCast_lt (d_true rfl : 0 < 10000))
    have h4 : ((10000 : Nat) : Rat) * ((1 : Rat) / (1000000000000000 : Nat)) ≤ 1 := by
      rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]; exact r_nat_div_le_one (d_true rfl) (d_true rfl)
    exact Rat.le_trans h2 (Rat.le_trans (Rat.le_of_lt h3) h4)
  have hquad : ((a : Rat) * f64Eps) * ((b : Rat) * f64Eps) ≤ ((1 : Nat) : Rat) * f64Eps := by
    have hre : ((a : Rat) * f64Eps) * ((b : Rat) * f64Eps) =
        (((a * b : Nat) : Rat) * f64Eps) * f64Eps := by
      rw [r_natCast_mul, Rat.mul_assoc (a : Rat) f64Eps, r_mul_left_comm f64Eps (b : Rat),
        ← Rat.mul_assoc, ← Rat.mul_assoc]
    rw [hre]; exact rat_mul_le_mul_of_nonneg_right h1 heps0
  have hstep := rat_add_le_add (rat_add_le_add (Rat.le_refl (a := (a : Rat) * f64Eps +
    (b : Rat) * f64Eps)) hquad) (Rat.le_refl (a := 3 * f64Eps))
  have hlhs : (a : Rat) * f64Eps + (b : Rat) * f64Eps + ((1 : Nat) : Rat) * f64Eps +
      3 * f64Eps = ((a + b + 4 : Nat) : Rat) * f64Eps := by
    have h3 : (3 : Rat) = ((3 : Nat) : Rat) := rfl
    rw [h3, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul,
      Rat.add_assoc ((a : Rat) + (b : Rat)), ← r_natCast_add a b, ← r_natCast_add 1 3,
      ← r_natCast_add (a + b) 4]
  exact Rat.le_trans (hlhs ▸ hstep) (f64Eps_lin_bound hd)

private theorem rat_prod_diff_id (a b A B : Rat) :
    a * b - A * B = (a - A) * b + A * (b - B) := by
  rw [r_sub_mul, r_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.add_assoc, ← Rat.add_assoc (-(A * b)) (A * b), Rat.neg_add_cancel, Rat.zero_add]

private theorem rat_sum_diff_id (a b A B : Rat) : (a + b) - (A + B) = (a - A) + (b - B) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
    Rat.add_assoc a b, Rat.add_left_comm b (-A), ← Rat.add_assoc a (-A)]

private theorem r_quarter_quad_le_one :
    ((1 : Rat) / 4) + ((1 : Rat) / 4) + ((1 : Rat) / 4) * ((1 : Rat) / 4) ≤ 1 := by
  have h4ne : (4 : Rat) ≠ 0 := rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 4))
  have hq : ((1 : Rat) / 4) * ((1 : Rat) / 4) = ((1 : Nat) : Rat) / ((16 : Nat) : Rat) := by
    rw [r_div_mul_div h4ne h4ne, Rat.one_mul]
    have h44 : (4 : Rat) * 4 = ((16 : Nat) : Rat) := by
      change ((4 : Nat) : Rat) * ((4 : Nat) : Rat) = ((4 * 4 : Nat) : Rat)
      exact (r_natCast_mul 4 4).symm
    rw [h44]; rfl
  have h1 : ((1 : Nat) : Rat) / ((16 : Nat) : Rat) ≤ (1 : Rat) / 4 :=
    r_nat_div_le (a := 1) (b := 16) (c := 1) (d := 4) (d_true rfl) (d_true rfl) (d_true rfl)
  have h2 : ((1 : Rat) / 4) + ((1 : Rat) / 4) + ((1 : Rat) / 4) =
      ((3 : Nat) : Rat) / ((4 : Nat) : Rat) := by
    rw [Rat.div_def, ← Rat.add_mul, ← Rat.add_mul, Rat.div_def]
    have h111 : (1 : Rat) + 1 + 1 = ((3 : Nat) : Rat) := by
      change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((1 + 1 + 1 : Nat) : Rat)
      rw [r_natCast_add, r_natCast_add]
    rw [h111]; rfl
  rw [hq]
  exact Rat.le_trans (Rat.add_le_add_left.mpr h1)
    (h2.symm ▸ r_nat_div_le_one (a := 3) (b := 4) (d_true rfl) (d_true rfl))

private theorem r_two_mul_quarter_le_one : 2 * ((1 : Rat) / 4) ≤ 1 := by
  rw [r_two_mul, Rat.div_def, ← Rat.add_mul]
  have h11 : (1 : Rat) + 1 = ((2 : Nat) : Rat) := (r_natCast_add 1 1).symm
  rw [h11, ← Rat.div_def]; exact r_nat_div_le_one (a := 2) (b := 4) (d_true rfl) (d_true rfl)

private theorem fmul64_scale_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b : Rat} {A B MA MB : Int} {ra rb rOut : Nat}
    (hMA0 : 0 ≤ MA) (hMB0 : 0 ≤ MB) (hMAB : (MA * MB).natAbs ≤ 2 ^ 255)
    (hAle : ratAbs (A : Rat) ≤ (MA : Rat)) (hBle : ratAbs (B : Rat) ≤ (MB : Rat))
    (ha : ratAbs (a - (A : Rat)) ≤ (ra : Rat) * f64Eps * (MA : Rat))
    (hb : ratAbs (b - (B : Rat)) ≤ (rb : Rat) * f64Eps * (MB : Rat))
    (hra1 : ra ≤ 100) (hrb1 : rb ≤ 100) (hrout : ra + rb + 4 ≤ rOut) :
    ratAbs (fmul64 rn a b - ((A * B : Int) : Rat)) ≤
      (rOut : Rat) * f64Eps * ((MA * MB : Int) : Rat) := by
  have hMABnn : 0 ≤ MA * MB := Int.mul_nonneg hMA0 hMB0
  have hMAQ : (0 : Rat) ≤ (MA : Rat) := Rat.intCast_nonneg.mpr hMA0
  have hb_abs : ratAbs b ≤ (1 + (rb : Rat) * f64Eps) * (MB : Rat) := by
    have htri := ratAbs_tri b (B : Rat) 0; rw [r_sub_zero, r_sub_zero] at htri
    have hsum := rat_add_le_add hBle hb
    rw [Rat.add_comm (ratAbs (B : Rat))] at hsum
    rw [Rat.add_mul, Rat.one_mul]
    exact Rat.le_trans htri hsum
  have hprod_e : ratAbs (a * b - ((A * B : Int) : Rat)) ≤
      ((ra : Rat) * f64Eps + (rb : Rat) * f64Eps +
        ((ra : Rat) * f64Eps) * ((rb : Rat) * f64Eps)) * ((MA * MB : Int) : Rat) := by
    rw [Rat.intCast_mul, rat_prod_diff_id]
    have htri := ratAbs_add_le ((a - (A : Rat)) * b) ((A : Rat) * (b - (B : Rat)))
    rw [ratAbs_mul, ratAbs_mul] at htri
    have hsum := rat_add_le_add
      (r_mul_le_mul ha hb_abs (ratAbs_nonneg _) (Rat.mul_nonneg f64Eps_mul_nonneg hMAQ))
      (r_mul_le_mul hAle hb (ratAbs_nonneg _) hMAQ)
    have hrhs : (ra : Rat) * f64Eps * (MA : Rat) * ((1 + (rb : Rat) * f64Eps) * (MB : Rat)) +
        (MA : Rat) * ((rb : Rat) * f64Eps * (MB : Rat)) =
        ((ra : Rat) * f64Eps + (rb : Rat) * f64Eps +
          ((ra : Rat) * f64Eps) * ((rb : Rat) * f64Eps)) * ((MA : Rat) * (MB : Rat)) := by
      rw [Rat.add_mul 1 ((rb : Rat) * f64Eps), Rat.one_mul, Rat.mul_add, Rat.add_mul, Rat.add_mul]
      have hx1 : (ra : Rat) * f64Eps * (MA : Rat) * (MB : Rat) =
          ((ra : Rat) * f64Eps) * ((MA : Rat) * (MB : Rat)) := Rat.mul_assoc _ _ _
      have hx2 : (ra : Rat) * f64Eps * (MA : Rat) * ((rb : Rat) * f64Eps * (MB : Rat)) =
          (((ra : Rat) * f64Eps) * ((rb : Rat) * f64Eps)) * ((MA : Rat) * (MB : Rat)) := by
        rw [Rat.mul_assoc ((ra : Rat) * f64Eps), r_mul_left_comm (MA : Rat) ((rb : Rat) * f64Eps),
          ← Rat.mul_assoc ((ra : Rat) * f64Eps)]
      rw [hx1, hx2, r_mul_left_comm (MA : Rat), Rat.add_assoc ((ra : Rat) * f64Eps * _),
        Rat.add_comm ((((ra : Rat) * f64Eps) * ((rb : Rat) * f64Eps)) * _),
        ← Rat.add_assoc ((ra : Rat) * f64Eps * _), ← Rat.add_mul, ← Rat.add_mul]
    rw [hrhs, ← Rat.intCast_mul] at hsum; exact Rat.le_trans htri hsum
  have hSM : ratAbs ((A * B : Int) : Rat) ≤ ((MA * MB : Int) : Rat) := by
    rw [Rat.intCast_mul, ratAbs_mul, Rat.intCast_mul]
    exact r_mul_le_mul hAle hBle (ratAbs_nonneg _) hMAQ
  have hr1 : (ra : Rat) * f64Eps + (rb : Rat) * f64Eps +
      ((ra : Rat) * f64Eps) * ((rb : Rat) * f64Eps) ≤ 1 := by
    have ha_q := f64Eps_mul_le_quarter (Nat.le_trans hra1 (d_true rfl))
    have hb_q := f64Eps_mul_le_quarter (Nat.le_trans hrb1 (d_true rfl))
    have hmul := r_mul_le_mul ha_q hb_q f64Eps_mul_nonneg (r_nat_div_nonneg 1 4 (d_true rfl))
    exact Rat.le_trans (rat_add_le_add (rat_add_le_add ha_q hb_q) hmul) r_quarter_quad_le_one
  exact fadd64_err_of_sum_err hrn hMABnn hSM hprod_e hr1 hMAB (f64Eps_quad_bound hra1 hrb1 hrout)

private theorem fmul64_int_eps {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b : Rat} {A B : Int} {ca cb cOut : Nat}
    (ha : ratAbs (a - (A : Rat)) ≤ (ca : Rat) * f64Eps * ratAbs (A : Rat))
    (hb : ratAbs (b - (B : Rat)) ≤ (cb : Rat) * f64Eps * ratAbs (B : Rat))
    (hca1 : ca ≤ 100) (hcb1 : cb ≤ 100)
    (hAB_max : (A * B).natAbs ≤ 2 ^ 255) (hco : ca + cb + 4 ≤ cOut) :
    ratAbs (fmul64 rn a b - ((A * B : Int) : Rat)) ≤
      (cOut : Rat) * f64Eps * ratAbs ((A * B : Int) : Rat) := by
  have hAeq : ((A.natAbs : Int) : Rat) = ratAbs (A : Rat) := by
    rw [ratAbs_intCast, Rat.intCast_natCast]
  have hBeq : ((B.natAbs : Int) : Rat) = ratAbs (B : Rat) := by
    rw [ratAbs_intCast, Rat.intCast_natCast]
  have hABeq : (((A.natAbs : Int) * (B.natAbs : Int) : Int) : Rat) =
      ratAbs ((A * B : Int) : Rat) := by
    rw [Rat.intCast_mul, hAeq, hBeq, ← ratAbs_mul, ← Rat.intCast_mul]
  have hmax' : ((A.natAbs : Int) * (B.natAbs : Int)).natAbs ≤ 2 ^ 255 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, ← Int.natAbs_mul]; exact hAB_max
  have h := fmul64_scale_err hrn (Int.natCast_nonneg A.natAbs) (Int.natCast_nonneg B.natAbs)
    hmax' (hAeq.symm ▸ Rat.le_refl) (hBeq.symm ▸ Rat.le_refl) (hAeq.symm ▸ ha) (hBeq.symm ▸ hb)
    hca1 hcb1 hco
  rwa [hABeq] at h

private theorem fadd64_nonneg_eps {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b : Rat} {A B : Int} {c cOut : Nat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ratAbs (a - (A : Rat)) ≤ (c : Rat) * f64Eps * (A : Rat))
    (hb : ratAbs (b - (B : Rat)) ≤ (c : Rat) * f64Eps * (B : Rat))
    (hc : c ≤ 1000) (hAB_max : (A + B).natAbs ≤ 2 ^ 255) (hco : c + 3 ≤ cOut) :
    ratAbs (fadd64 rn a b - ((A + B : Int) : Rat)) ≤
      (cOut : Rat) * f64Eps * ((A + B : Int) : Rat) := by
  have hAB0 : 0 ≤ A + B := Int.add_nonneg hA hB
  have hsum : ratAbs ((a + b) - ((A + B : Int) : Rat)) ≤
      ((c : Rat) * f64Eps) * ((A + B : Int) : Rat) := by
    rw [Rat.intCast_add, rat_sum_diff_id, Rat.mul_add]
    exact Rat.le_trans (ratAbs_add_le _ _) (rat_add_le_add ha hb)
  have hrout : (c : Rat) * f64Eps + 3 * f64Eps ≤ (cOut : Rat) * f64Eps := by
    rw [← Rat.add_mul]; change ((c : Rat) + ((3 : Nat) : Rat)) * f64Eps ≤ _
    rw [← r_natCast_add]; exact f64Eps_lin_bound hco
  exact fadd64_err_of_sum_err hrn hAB0
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hAB0)]; exact Rat.le_refl) hsum
    (Rat.le_trans (f64Eps_mul_le_quarter hc)
      (r_nat_div_le_one (a := 1) (b := 4) (d_true rfl) (d_true rfl)))
    hAB_max hrout

private theorem fadd64_scale_eps {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b : Rat} {A B M : Int} {c cOut : Nat} (hM0 : 0 ≤ M)
    (ha : ratAbs (a - (A : Rat)) ≤ (c : Rat) * f64Eps * (M : Rat))
    (hb : ratAbs (b - (B : Rat)) ≤ (c : Rat) * f64Eps * (M : Rat))
    (hAB : ratAbs (A : Rat) + ratAbs (B : Rat) ≤ (M : Rat))
    (hc : c ≤ 1000) (hM_max : M.natAbs ≤ 2 ^ 255) (hco : 2 * c + 3 ≤ cOut) :
    ratAbs (fadd64 rn a b - ((A + B : Int) : Rat)) ≤ (cOut : Rat) * f64Eps * (M : Rat) := by
  have hSM : ratAbs ((A + B : Int) : Rat) ≤ (M : Rat) := by
    rw [Rat.intCast_add]; exact Rat.le_trans (ratAbs_add_le _ _) hAB
  have hsum : ratAbs ((a + b) - ((A + B : Int) : Rat)) ≤
      (2 * ((c : Rat) * f64Eps)) * (M : Rat) := by
    rw [Rat.intCast_add, rat_sum_diff_id, r_two_mul, Rat.add_mul]
    exact Rat.le_trans (ratAbs_add_le _ _) (rat_add_le_add ha hb)
  have h2r : 2 * ((c : Rat) * f64Eps) ≤ 1 :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_left (f64Eps_mul_le_quarter hc) (d_true rfl))
      r_two_mul_quarter_le_one
  have hrout : 2 * ((c : Rat) * f64Eps) + 3 * f64Eps ≤ (cOut : Rat) * f64Eps := by
    rw [← Rat.mul_assoc, ← Rat.add_mul]
    change (((2 : Nat) : Rat) * (c : Rat) + ((3 : Nat) : Rat)) * f64Eps ≤ _
    rw [← r_natCast_mul, ← r_natCast_add]; exact f64Eps_lin_bound hco
  exact fadd64_err_of_sum_err hrn hM0 hSM hsum h2r hM_max hrout

private theorem fsub64_scale_eps {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {a b : Rat} {A B M : Int} {c cOut : Nat} (hM0 : 0 ≤ M)
    (ha : ratAbs (a - (A : Rat)) ≤ (c : Rat) * f64Eps * (M : Rat))
    (hb : ratAbs (b - (B : Rat)) ≤ (c : Rat) * f64Eps * (M : Rat))
    (hAB : ratAbs (A : Rat) + ratAbs (B : Rat) ≤ (M : Rat))
    (hc : c ≤ 1000) (hM_max : M.natAbs ≤ 2 ^ 255) (hco : 2 * c + 3 ≤ cOut) :
    ratAbs (fsub64 rn a b - ((A - B : Int) : Rat)) ≤ (cOut : Rat) * f64Eps * (M : Rat) := by
  have hb' : ratAbs ((-b) - ((-B : Int) : Rat)) ≤ (c : Rat) * f64Eps * (M : Rat) := by
    have hid : (-b) - ((-B : Int) : Rat) = -(b - (B : Rat)) := by
      rw [Rat.intCast_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_sub, Rat.sub_eq_add_neg,
        Rat.add_comm]
    rw [hid, ratAbs_neg]; exact hb
  have hAB' : ratAbs (A : Rat) + ratAbs ((-B : Int) : Rat) ≤ (M : Rat) := by
    rw [Rat.intCast_neg, ratAbs_neg]; exact hAB
  have hadd := fadd64_scale_eps hrn hM0 ha hb' hAB' hc hM_max hco
  have hsub : fsub64 rn a b = fadd64 rn a (-b) := by unfold fsub64 fadd64; rw [Rat.sub_eq_add_neg]
  have hAB_eq : ((A - B : Int) : Rat) = ((A + (-B) : Int) : Rat) := by simp [Int.sub_eq_add_neg]
  rw [hsub, hAB_eq]; exact hadd

private theorem r_inv_double_add (n : Nat) (hn : 0 < n) :
    (1 : Rat) / (2 * n : Nat) + (1 : Rat) / (2 * n : Nat) = (1 : Rat) / (n : Nat) := by
  have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 2))
  have hnne : ((n : Nat) : Rat) ≠ 0 := rat_ne_zero_of_pos (r_natCast_lt hn)
  have h2m : ((2 * n : Nat) : Rat) = (2 : Rat) * ((n : Nat) : Rat) := r_natCast_mul 2 n
  rw [← r_two_mul, Rat.div_def, Rat.one_mul, h2m, r_mul_inv h2ne hnne,
    Rat.mul_comm ((n : Nat) : Rat)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel 2 h2ne, Rat.one_mul,
    Rat.div_def, Rat.one_mul]

private theorem tol1e11_bounds {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) :
    (1 : Rat) / (2 * 100000000000 : Nat) ≤ f64Tol1e11 rn ∧ f64Tol1e11 rn ≤ 1 := by
  unfold f64Tol1e11
  let c : Rat := (1 : Rat) / (100000000000 : Nat)
  have hc0 : 0 ≤ c := r_nat_div_nonneg 1 100000000000 (d_true rfl)
  have hc_le1 : c ≤ 1 := r_nat_div_le_one (a := 1) (b := 100000000000) (d_true rfl) (d_true rfl)
  have hle : ratAbs c ≤ f64MaxFinite := by
    rw [ratAbs_of_nonneg hc0]
    exact rat_le_maxFinite_of_255 (Rat.le_trans hc_le1 (Rat.le_trans
      (rat_natCast_le (Nat.one_le_pow 255 2 Nat.zero_lt_two))
      (by rw [r_two_mul]; exact r_le_add_of_nonneg_r (rat_natCast_le (Nat.zero_le _)))))
  have herr := hrn.err_bound c hle; rw [ratAbs_of_nonneg hc0] at herr
  have hlh := ratAbs_le_iff.mp herr
  have heps_q : f64Eps < (1 : Rat) / 4 :=
    rat_lt_trans f64Eps_lt (r_nat_div_lt (a := 1) (b := 1000000000000000) (c := 1) (d := 4)
      (d_true rfl) (d_true rfl) (d_true rfl))
  have hc_lt : f64Eps * c < (1 : Rat) / (4 * 100000000000 : Nat) := by
    have h := Rat.mul_lt_mul_of_pos_right heps_q
      (r_nat_div_pos 1 100000000000 (d_true rfl) (d_true rfl))
    have hrhs : ((1 : Rat) / 4) * c = (1 : Rat) / (4 * 100000000000 : Nat) := by
      dsimp only [c]
      have h4ne : (4 : Rat) ≠ 0 := rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 4))
      have h1e : ((100000000000 : Nat) : Rat) ≠ 0 :=
        rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 100000000000))
      rw [r_div_mul_div h4ne h1e, Rat.one_mul]
      exact congrArg (1 / ·) (r_natCast_mul 4 100000000000).symm
    exact hrhs ▸ h
  have heta_lt : f64SubnormalHalfUlp < (1 : Rat) / (4 * 100000000000 : Nat) :=
    rat_lt_of_le_of_lt f64SubnormalHalfUlp_le_eps (rat_lt_trans f64Eps_lt
      (r_nat_div_lt (a := 1) (b := 1000000000000000) (c := 1) (d := 4 * 100000000000)
        (d_true rfl) (d_true rfl) (d_true rfl)))
  have hsum_eq : (1 : Rat) / (4 * 100000000000 : Nat) + (1 : Rat) / (4 * 100000000000 : Nat) =
      (1 : Rat) / (2 * 100000000000 : Nat) := r_inv_double_add (2 * 100000000000) (d_true rfl)
  have herr_sum : f64Eps * c + f64SubnormalHalfUlp ≤ (1 : Rat) / (2 * 100000000000 : Nat) :=
    hsum_eq ▸ Rat.le_of_lt (r_add_lt_add_of_lt_of_le hc_lt (Rat.le_of_lt heta_lt))
  have hc_split : (1 : Rat) / (2 * 100000000000 : Nat) + (1 : Rat) / (2 * 100000000000 : Nat) =
      c := r_inv_double_add 100000000000 (d_true rfl)
  refine ⟨?_, ?_⟩
  · have h4 := Rat.add_le_add_right (c := c).mpr (Rat.le_trans (Rat.neg_le_neg herr_sum) hlh.1)
    rw [Rat.sub_add_cancel] at h4
    rwa [show -((1 : Rat) / (2 * 100000000000 : Nat)) + c = (1 : Rat) / (2 * 100000000000 : Nat) by
      rw [← hc_split, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]] at h4
  · exact Rat.le_trans (r_le_add_of_sub_le (Rat.le_trans hlh.2 herr_sum))
      (Rat.le_trans (rat_add_le_add
        (r_nat_div_le (a := 1) (b := 2 * 100000000000) (c := 1) (d := 4)
          (d_true rfl) (d_true rfl) (d_true rfl))
        (r_nat_div_le (a := 1) (b := 100000000000) (c := 1) (d := 4)
          (d_true rfl) (d_true rfl) (d_true rfl)))
        (r_two_mul ((1 : Rat) / 4) ▸ r_two_mul_quarter_le_one))

private theorem filter_thresh_gt_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {perm det : Rat} {Ptot Dexact : Int} {cErr : Nat}
    (hP0 : 0 ≤ Ptot) (hPmax : Ptot.natAbs ≤ 2 ^ 254)
    (hperm : ratAbs (perm - (Ptot : Rat)) ≤ 50 * f64Eps * (Ptot : Rat))
    (hdet : ratAbs (det - (Dexact : Rat)) ≤ (cErr : Rat) * f64Eps * (Ptot : Rat))
    (hcErr : cErr ≤ 1000) (hfilt : ratAbs det > fmul64 rn perm (f64Tol1e11 rn)) :
    Dexact ≠ 0 ∧ (det > 0 ↔ Dexact > 0) ∧ (det < 0 ↔ Dexact < 0) := by
  have hPQ : (0 : Rat) ≤ (Ptot : Rat) := Rat.intCast_nonneg.mpr hP0
  by_cases hPz : Ptot = 0
  · subst hPz; have h0r : ((0 : Int) : Rat) = 0 := rfl
    rw [h0r, Rat.mul_zero] at hperm hdet
    have hdet0 := r_eq_of_sub_zero (ratAbs_eq_zero_iff.mp (Rat.le_antisymm hdet (ratAbs_nonneg _)))
    have hperm0 :=
      r_eq_of_sub_zero (ratAbs_eq_zero_iff.mp (Rat.le_antisymm hperm (ratAbs_nonneg _)))
    rw [hperm0, show fmul64 rn 0 (f64Tol1e11 rn) = 0 by simp [fmul64, hrn.zero_eq]] at hfilt
    have hne : det ≠ 0 := fun e => by
      rw [e, ratAbs_of_nonneg Rat.le_refl] at hfilt; exact Rat.lt_irrefl hfilt
    rw [hdet0] at hne ⊢
    exact ⟨fun e => hne (by simp [e]),
      ⟨fun h => Rat.intCast_pos.mp h, fun h => Rat.intCast_pos.mpr h⟩,
      ⟨fun h => r_intCast_lt_iff.mp h, fun h => r_intCast_lt_iff.mpr h⟩⟩
  · have hPge1 : (1 : Rat) ≤ (Ptot : Rat) := by
      change ((1 : Int) : Rat) ≤ _
      exact rat_intCast_le (Int.add_one_le_iff.mpr (i_lt_of_le_ne hP0 (Ne.symm hPz)))
    have hPposQ := rat_lt_of_lt_of_le (r_natCast_lt (d_true rfl : 0 < 1)) hPge1
    have htol := tol1e11_bounds hrn
    have h50e : 50 * f64Eps ≤ (1 : Rat) / 2 := Rat.le_trans
      (f64Eps_mul_le_quarter (c := 50) (d_true rfl))
      (r_nat_div_le (a := 1) (b := 4) (c := 1) (d := 2) (d_true rfl) (d_true rfl) (d_true rfl))
    have hhalf_add : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
      have h := r_inv_double_add 1 (d_true rfl)
      have h1 : (1 : Rat) / ((1 : Nat) : Rat) = 1 := by
        rw [Rat.div_def, Rat.one_mul]
        exact (Rat.one_mul _).symm.trans
          (Rat.mul_inv_cancel 1 (rat_ne_zero_of_pos (rat_pow2_pos 0)))
      rwa [h1] at h
    have hperm_lo : ((1 : Rat) / 2) * (Ptot : Rat) ≤ perm := by
      have h2 := Rat.le_trans (Rat.neg_le_neg (rat_mul_le_mul_of_nonneg_right h50e hPQ))
        (ratAbs_le_iff.mp hperm).1
      have h3 := Rat.add_le_add_right (c := (Ptot : Rat)).mpr h2; rw [Rat.sub_add_cancel] at h3
      rwa [show -(((1 : Rat) / 2) * (Ptot : Rat)) + (Ptot : Rat) = ((1 : Rat) / 2) * (Ptot : Rat) by
        conv => lhs; arg 2; rw [← Rat.one_mul (Ptot : Rat), ← hhalf_add, Rat.add_mul]
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]] at h3
    have hperm_hi : perm ≤ 2 * (Ptot : Rat) := by
      have h3 := r_le_add_of_sub_le (Rat.le_trans (ratAbs_le_iff.mp hperm).2
        (rat_mul_le_mul_of_nonneg_right (Rat.le_trans h50e
          (r_nat_div_le_one (a := 1) (b := 2) (d_true rfl) (d_true rfl))) hPQ))
      rwa [Rat.one_mul, ← r_two_mul] at h3
    have hperm_nn := Rat.le_trans (Rat.mul_nonneg (r_nat_div_nonneg 1 2 (d_true rfl)) hPQ) hperm_lo
    have htol_nn := Rat.le_trans (r_nat_div_nonneg 1 (2 * 100000000000) (d_true rfl)) htol.1
    have hprod_leMax : ratAbs (perm * f64Tol1e11 rn) ≤ f64MaxFinite := by
      rw [ratAbs_of_nonneg (Rat.mul_nonneg hperm_nn htol_nn)]
      have h1 := r_mul_le_mul hperm_hi htol.2 htol_nn (Rat.mul_nonneg (d_true rfl) hPQ)
      rw [Rat.mul_one] at h1
      have hP255 : (Ptot : Rat) ≤ ((2 ^ 255 : Nat) : Rat) := by
        have hm := ratAbs_intCast Ptot; rw [ratAbs_of_nonneg hPQ] at hm; rw [hm]
        exact rat_natCast_le (nat_le_pow_mono' hPmax (d_true rfl : 254 ≤ 255))
      exact rat_le_maxFinite_of_255
        (Rat.le_trans h1 (rat_mul_le_mul_of_nonneg_left hP255 (d_true rfl)))
    have herr_th := hrn.err_bound (perm * f64Tol1e11 rn) hprod_leMax
    rw [ratAbs_of_nonneg (Rat.mul_nonneg hperm_nn htol_nn)] at herr_th
    have hth_lo1 : (1 - f64Eps) * (perm * f64Tol1e11 rn) - f64SubnormalHalfUlp ≤
        fmul64 rn perm (f64Tol1e11 rn) := by
      unfold fmul64
      have h1 := Rat.add_le_add_right (c := perm * f64Tol1e11 rn).mpr (ratAbs_le_iff.mp herr_th).1
      rw [Rat.sub_add_cancel] at h1
      rwa [show -(f64Eps * (perm * f64Tol1e11 rn) + f64SubnormalHalfUlp) + perm * f64Tol1e11 rn =
        (1 - f64Eps) * (perm * f64Tol1e11 rn) - f64SubnormalHalfUlp by
        rw [Rat.neg_add, r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc (-(f64Eps * _)), Rat.add_comm (-f64SubnormalHalfUlp),
          ← Rat.add_assoc (-(f64Eps * _)), Rat.add_comm (-(f64Eps * _))]] at h1
    have h2ne : (2 : Rat) ≠ 0 := rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 2))
    have hprod_lo : ((1 : Rat) / (4 * 100000000000 : Nat)) * (Ptot : Rat) ≤
        perm * f64Tol1e11 rn := by
      have h1 := r_mul_le_mul hperm_lo htol.1
        (r_nat_div_nonneg 1 (2 * 100000000000) (d_true rfl)) hperm_nn
      have h2e : ((2 * 100000000000 : Nat) : Rat) ≠ 0 :=
        rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 2 * 100000000000))
      have hre : ((1 : Rat) / 2) * (Ptot : Rat) * ((1 : Rat) / (2 * 100000000000 : Nat)) =
          ((1 : Rat) / (4 * 100000000000 : Nat)) * (Ptot : Rat) := by
        rw [Rat.mul_comm ((1 : Rat) / 2), Rat.mul_assoc, r_div_mul_div h2ne h2e, Rat.one_mul,
          show (2 : Rat) * ((2 * 100000000000 : Nat) : Rat) =
            ((4 * 100000000000 : Nat) : Rat) from (r_natCast_mul 2 (2 * 100000000000)).symm,
          Rat.mul_comm]
      rwa [hre] at h1
    have h1me : (1 : Rat) / 2 ≤ 1 - f64Eps := r_le_sub_of_add_le (by
      have he2 : f64Eps ≤ (1 : Rat) / 2 := Rat.le_of_lt (rat_lt_trans f64Eps_lt
        (r_nat_div_lt (a := 1) (b := 1000000000000000) (c := 1) (d := 2)
          (d_true rfl) (d_true rfl) (d_true rfl)))
      have h := Rat.add_le_add_left (c := (1 : Rat) / 2).mpr he2; rwa [hhalf_add] at h)
    have hth_lo2 : ((1 : Rat) / (8 * 100000000000 : Nat)) * (Ptot : Rat) - f64SubnormalHalfUlp ≤
        fmul64 rn perm (f64Tol1e11 rn) := by
      have h1 := r_mul_le_mul h1me hprod_lo
        (Rat.mul_nonneg (r_nat_div_nonneg 1 (4 * 100000000000) (d_true rfl)) hPQ)
        (Rat.le_trans (r_nat_div_nonneg 1 2 (d_true rfl)) h1me)
      have h4e : ((4 * 100000000000 : Nat) : Rat) ≠ 0 :=
        rat_ne_zero_of_pos (r_natCast_lt (d_true rfl : 0 < 4 * 100000000000))
      have hre : ((1 : Rat) / 2) * (((1 : Rat) / (4 * 100000000000 : Nat)) * (Ptot : Rat)) =
          ((1 : Rat) / (8 * 100000000000 : Nat)) * (Ptot : Rat) := by
        rw [← Rat.mul_assoc, r_div_mul_div h2ne h4e, Rat.one_mul,
          show (2 : Rat) * ((4 * 100000000000 : Nat) : Rat) =
            ((8 * 100000000000 : Nat) : Rat) from (r_natCast_mul 2 (4 * 100000000000)).symm]
      rw [hre] at h1
      have hsub := Rat.add_le_add_right (c := -f64SubnormalHalfUlp).mpr h1
      rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at hsub
      exact Rat.le_trans hsub hth_lo1
    have heta_p : f64SubnormalHalfUlp ≤ f64Eps * (Ptot : Rat) :=
      Rat.le_trans f64SubnormalHalfUlp_le_eps (by
        have h := rat_mul_le_mul_of_nonneg_left hPge1 (Rat.le_of_lt f64Eps_pos)
        rwa [Rat.mul_one] at h)
    have hgap : ((cErr + 1 : Nat) : Rat) * f64Eps < (1 : Rat) / (8 * 100000000000 : Nat) :=
      rat_lt_of_le_of_lt
        (rat_mul_le_mul_of_nonneg_right (rat_natCast_le (Nat.add_le_add_right hcErr 1))
          (Rat.le_of_lt f64Eps_pos))
        (rat_lt_of_lt_of_le
          (Rat.mul_lt_mul_of_pos_left f64Eps_lt (r_natCast_lt (d_true rfl : 0 < 1001)))
          (by rw [Rat.div_def, Rat.one_mul, ← Rat.div_def]
              exact r_nat_div_le (a := 1001) (b := 1000000000000000) (c := 1)
                (d := 8 * 100000000000) (d_true rfl) (d_true rfl) (d_true rfl)))
    have hlt_abs : ratAbs (det - (Dexact : Rat)) < ratAbs det := by
      have h1 : (cErr : Rat) * f64Eps * (Ptot : Rat) + f64SubnormalHalfUlp ≤
          ((cErr + 1 : Nat) : Rat) * f64Eps * (Ptot : Rat) := by
        have h := rat_add_le_add (Rat.le_refl (a := (cErr : Rat) * f64Eps * (Ptot : Rat))) heta_p
        rwa [show (cErr : Rat) * f64Eps * (Ptot : Rat) + f64Eps * (Ptot : Rat) =
          ((cErr + 1 : Nat) : Rat) * f64Eps * (Ptot : Rat) by
          rw [r_natCast_add cErr 1, Rat.add_mul, Rat.add_mul,
            show ((1 : Nat) : Rat) * f64Eps = f64Eps from Rat.one_mul f64Eps]] at h
      have h2 : (cErr : Rat) * f64Eps * (Ptot : Rat) <
          ((1 : Rat) / (8 * 100000000000 : Nat)) * (Ptot : Rat) - f64SubnormalHalfUlp :=
        rat_lt_of_le_of_lt (r_le_sub_of_add_le h1)
          (Rat.add_lt_add_left (c := -f64SubnormalHalfUlp).mpr
            (Rat.mul_lt_mul_of_pos_right hgap hPposQ) |> fun hx => by
            rwa [Rat.add_comm (-f64SubnormalHalfUlp), ← Rat.sub_eq_add_neg,
              Rat.add_comm (-f64SubnormalHalfUlp), ← Rat.sub_eq_add_neg] at hx)
      exact rat_lt_of_le_of_lt hdet (rat_lt_trans (rat_lt_of_lt_of_le h2 hth_lo2) hfilt)
    have hss := same_sign_of_err_lt_abs hlt_abs
    exact ⟨fun e => hss.1 (by rw [e]; rfl),
      ⟨fun h => Rat.intCast_pos.mp (hss.2.1.mp h), fun h => hss.2.1.mpr (Rat.intCast_pos.mpr h)⟩,
      ⟨fun h => r_intCast_lt_iff.mp (hss.2.2.mp h), fun h => hss.2.2.mpr (r_intCast_lt_iff.mpr h)⟩⟩

/-! ## 2. Track B Theorem 2: `inCircleSignAdaptive_exact_across_maxCoord` -/

private theorem inCircle_b256_minor (y1 y2 : Int64) (s1 s2 : BigInt256)
    (hy1 : y1.toInt.natAbs < 2 ^ 62) (hy2 : y2.toInt.natAbs < 2 ^ 62)
    (hs1 : s1.magNat < 2 ^ 125) (hs2 : s2.magNat < 2 ^ 125) :
    let m := BigInt256.sub (BigInt256.mul (BigInt256.fromInt64 y1) s2)
      (BigInt256.mul (BigInt256.fromInt64 y2) s1)
    m.toInt = y1.toInt * s2.toInt - y2.toInt * s1.toInt ∧ m.magNat < 2 ^ 188 := by
  dsimp only
  have hy1s := ta_bigInt256_fromInt64_spec y1; have hy2s := ta_bigInt256_fromInt64_spec y2
  have hp1 := ta_nat_mul_lt_pow hy1 hs2; have hp2 := ta_nat_mul_lt_pow hy2 hs1
  have hm1 := ta_bigInt256_mul_exact (BigInt256.fromInt64 y1) s2
    (by rw [hy1s.2]; exact ta_nat_lt_pow_mono hp1 (d_true rfl))
  have hm2 := ta_bigInt256_mul_exact (BigInt256.fromInt64 y2) s1
    (by rw [hy2s.2]; exact ta_nat_lt_pow_mono hp2 (d_true rfl))
  rw [hy1s.1] at hm1; rw [hy2s.1] at hm2
  have hdb : (y1.toInt * s2.toInt - y2.toInt * s1.toInt).natAbs < 2 ^ 188 :=
    ta_int_natAbs_sub_lt_pow (by rw [Int.natAbs_mul, ta_bigInt256_toInt_natAbs]; exact hp1)
      (by rw [Int.natAbs_mul, ta_bigInt256_toInt_natAbs]; exact hp2)
  have hsub := ta_bigInt256_sub_exact (BigInt256.mul (BigInt256.fromInt64 y1) s2)
    (BigInt256.mul (BigInt256.fromInt64 y2) s1)
    (by rw [hm1, hm2]; exact ta_nat_lt_pow_mono hdb (d_true rfl))
  rw [hm1, hm2] at hsub
  exact ⟨hsub, by rw [← ta_bigInt256_toInt_natAbs, hsub]; exact hdb⟩

private theorem inCircle_b256_term (x : Int64) (m : BigInt256)
    (hx : x.toInt.natAbs < 2 ^ 62) (hm : m.magNat < 2 ^ 188) :
    let t := BigInt256.mul (BigInt256.fromInt64 x) m
    t.toInt = x.toInt * m.toInt ∧ t.magNat < 2 ^ 250 := by
  dsimp only
  have hxs := ta_bigInt256_fromInt64_spec x; have hp := ta_nat_mul_lt_pow hx hm
  have hmul := ta_bigInt256_mul_exact (BigInt256.fromInt64 x) m
    (by rw [hxs.2]; exact ta_nat_lt_pow_mono hp (d_true rfl))
  rw [hxs.1] at hmul
  exact ⟨hmul, by
    rw [← ta_bigInt256_toInt_natAbs, hmul, Int.natAbs_mul, ta_bigInt256_toInt_natAbs]; exact hp⟩

private theorem inCircleSignBigInt256_exact (ptA ptB ptC ptD : PointI64)
    (hA : ValidI64 ptA) (hB : ValidI64 ptB) (hC : ValidI64 ptC) (hD : ValidI64 ptD) :
    inCircleSignBigInt256 ptA ptB ptC ptD =
      inCircleSign ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64 ∧
    (inCircleDet ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64).natAbs < 3 * 2 ^ 250 := by
  have hAx := ta_validCoord_int64_sub hA.1 hD.1; have hAy := ta_validCoord_int64_sub hA.2 hD.2
  have hBx := ta_validCoord_int64_sub hB.1 hD.1; have hBy := ta_validCoord_int64_sub hB.2 hD.2
  have hCx := ta_validCoord_int64_sub hC.1 hD.1; have hCy := ta_validCoord_int64_sub hC.2 hD.2
  let ax := BigInt256.fromInt64 (ptA.x - ptD.x); let ay := BigInt256.fromInt64 (ptA.y - ptD.y)
  let a2 := BigInt256.add (BigInt256.mul ax ax) (BigInt256.mul ay ay)
  let bx := BigInt256.fromInt64 (ptB.x - ptD.x); let by_ := BigInt256.fromInt64 (ptB.y - ptD.y)
  let b2 := BigInt256.add (BigInt256.mul bx bx) (BigInt256.mul by_ by_)
  let cx := BigInt256.fromInt64 (ptC.x - ptD.x); let cy := BigInt256.fromInt64 (ptC.y - ptD.y)
  let c2 := BigInt256.add (BigInt256.mul cx cx) (BigInt256.mul cy cy)
  let bc := BigInt256.sub (BigInt256.mul by_ c2) (BigInt256.mul cy b2)
  let ac := BigInt256.sub (BigInt256.mul ay c2) (BigInt256.mul cy a2)
  let ab := BigInt256.sub (BigInt256.mul ay b2) (BigInt256.mul by_ a2)
  let t0 := BigInt256.mul ax bc; let t1 := BigInt256.mul bx ac; let t2 := BigInt256.mul cx ab
  let res := BigInt256.add (BigInt256.sub t0 t1) t2
  have hmk : inCircleSignBigInt256 ptA ptB ptC ptD = res.sign := rfl; rw [hmk]
  have ha2 := ta_bigInt256_add_mul_i64 (ptA.x - ptD.x) (ptA.x - ptD.x)
    (ptA.y - ptD.y) (ptA.y - ptD.y) hAx.2.2.2.2 hAx.2.2.2.2 hAy.2.2.2.2 hAy.2.2.2.2
  have hb2 := ta_bigInt256_add_mul_i64 (ptB.x - ptD.x) (ptB.x - ptD.x)
    (ptB.y - ptD.y) (ptB.y - ptD.y) hBx.2.2.2.2 hBx.2.2.2.2 hBy.2.2.2.2 hBy.2.2.2.2
  have hc2 := ta_bigInt256_add_mul_i64 (ptC.x - ptD.x) (ptC.x - ptD.x)
    (ptC.y - ptD.y) (ptC.y - ptD.y) hCx.2.2.2.2 hCx.2.2.2.2 hCy.2.2.2.2 hCy.2.2.2.2
  have hbc := inCircle_b256_minor (ptB.y - ptD.y) (ptC.y - ptD.y) b2 c2
    hBy.2.2.2.2 hCy.2.2.2.2 hb2.2 hc2.2
  have hac := inCircle_b256_minor (ptA.y - ptD.y) (ptC.y - ptD.y) a2 c2
    hAy.2.2.2.2 hCy.2.2.2.2 ha2.2 hc2.2
  have hab := inCircle_b256_minor (ptA.y - ptD.y) (ptB.y - ptD.y) a2 b2
    hAy.2.2.2.2 hBy.2.2.2.2 ha2.2 hb2.2
  have ht0 := inCircle_b256_term (ptA.x - ptD.x) bc hAx.2.2.2.2 hbc.2
  have ht1 := inCircle_b256_term (ptB.x - ptD.x) ac hBx.2.2.2.2 hac.2
  have ht2 := inCircle_b256_term (ptC.x - ptD.x) ab hCx.2.2.2.2 hab.2
  have ht0n : t0.toInt.natAbs < 2 ^ 250 := ta_bigInt256_toInt_natAbs t0 ▸ ht0.2
  have ht1n : t1.toInt.natAbs < 2 ^ 250 := ta_bigInt256_toInt_natAbs t1 ▸ ht1.2
  have ht2n : t2.toInt.natAbs < 2 ^ 250 := ta_bigInt256_toInt_natAbs t2 ▸ ht2.2
  have h01 := ta_bigInt256_sub_exact t0 t1
    (ta_nat_lt_pow_mono (ta_int_natAbs_sub_lt_pow ht0n ht1n) (d_true rfl))
  have h01b : (BigInt256.sub t0 t1).toInt.natAbs < 2 * 2 ^ 250 := by
    rw [h01]; exact Nat.lt_of_le_of_lt (int_natAbs_sub_le _ _)
      (by rw [Nat.two_mul]; exact Nat.add_lt_add ht0n ht1n)
  have h012_lt : ((BigInt256.sub t0 t1).toInt + t2.toInt).natAbs < 3 * 2 ^ 250 := by
    rw [show 3 * 2 ^ 250 = 2 * 2 ^ 250 + 2 ^ 250 by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
    exact Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) (Nat.add_lt_add h01b ht2n)
  have h3_lt_252 : 3 * 2 ^ 250 ≤ 2 ^ 252 := by
    have h4 : 2 ^ 252 = 4 * 2 ^ 250 := by
      rw [show (252 : Nat) = 250 + 2 from rfl, Nat.pow_add, Nat.mul_comm]
    rw [h4]; exact Nat.mul_le_mul_right _ (d_true rfl)
  have hres := ta_bigInt256_add_exact (BigInt256.sub t0 t1) t2
    (ta_nat_lt_pow_mono (Nat.lt_of_lt_of_le h012_lt h3_lt_252) (d_true rfl))
  have hdet_eq : res.toInt =
      inCircleDet ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64 := by
    change (BigInt256.add (BigInt256.sub t0 t1) t2).toInt = _; rw [hres, h01]
    change t0.toInt - t1.toInt + t2.toInt = _; rw [ht0.1, ht1.1, ht2.1]
    change (ptA.x - ptD.x).toInt * bc.toInt - (ptB.x - ptD.x).toInt * ac.toInt +
      (ptC.x - ptD.x).toInt * ab.toInt = _; rw [hbc.1, hac.1, hab.1]
    change (ptA.x - ptD.x).toInt *
        ((ptB.y - ptD.y).toInt * c2.toInt - (ptC.y - ptD.y).toInt * b2.toInt) -
      (ptB.x - ptD.x).toInt *
        ((ptA.y - ptD.y).toInt * c2.toInt - (ptC.y - ptD.y).toInt * a2.toInt) +
      (ptC.x - ptD.x).toInt *
        ((ptA.y - ptD.y).toInt * b2.toInt - (ptB.y - ptD.y).toInt * a2.toInt) = _
    rw [ha2.1, hb2.1, hc2.1, hAx.2.1, hAy.2.1, hBx.2.1, hBy.2.1, hCx.2.1, hCy.2.1]; rfl
  refine ⟨?_, by rw [← hdet_eq]; exact hres ▸ h012_lt⟩
  rw [ta_bigInt256_sign_eq_triSign, hdet_eq]; rfl

private theorem inCircle_row_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {x : Int} {pa pb : Rat} {PA PB : Int}
    (hx : x.natAbs < 2 ^ 62) (hPAb : PA.natAbs < 2 ^ 187) (hPBb : PB.natAbs < 2 ^ 187)
    (epa : ratAbs (pa - (PA : Rat)) ≤ 20 * f64Eps * ratAbs (PA : Rat))
    (epb : ratAbs (pb - (PB : Rat)) ≤ 20 * f64Eps * ratAbs (PB : Rat)) :
    let Prow : Int := (x.natAbs * (PA.natAbs + PB.natAbs) : Nat)
    Prow.natAbs < 2 ^ 250 ∧
    ratAbs (fmul64 rn (rn (x : Rat)) (fsub64 rn pa pb) - ((x * (PA - PB) : Int) : Rat)) ≤
      60 * f64Eps * (Prow : Rat) ∧
    ratAbs (fmul64 rn (ratAbs (rn (x : Rat))) (fadd64 rn (ratAbs pa) (ratAbs pb)) - (Prow : Rat)) ≤
      35 * f64Eps * (Prow : Rat) := by
  dsimp only
  let Sabs : Int := (PA.natAbs + PB.natAbs : Nat)
  let Prow : Int := (x.natAbs * (PA.natAbs + PB.natAbs) : Nat)
  have hSabs_nn : 0 ≤ Sabs := Int.natCast_nonneg _
  have hSabs_b : Sabs.natAbs < 2 ^ 188 := by
    rw [Int.natAbs_natCast]; exact ta_nat_add_lt_pow hPAb hPBb
  have hProw_b : Prow.natAbs < 2 ^ 250 := by
    rw [Int.natAbs_natCast]; exact ta_nat_mul_lt_pow hx (ta_nat_add_lt_pow hPAb hPBb)
  have hSabs_eq : (Sabs : Rat) = ratAbs (PA : Rat) + ratAbs (PB : Rat) := by
    change (((PA.natAbs + PB.natAbs : Nat) : Int) : Rat) = _
    rw [Int.natCast_add, Rat.intCast_add, ratAbs_intCast, ratAbs_intCast,
      Rat.intCast_natCast, Rat.intCast_natCast]
  have hProw_int : ((x.natAbs : Int) * Sabs) = Prow := (Int.natCast_mul _ _).symm
  have hProw_nn : 0 ≤ Prow := Int.natCast_nonneg _
  have habs_rel : ∀ {q : Rat} {Z : Int},
      ratAbs (q - (Z : Rat)) ≤ ((20 : Nat) : Rat) * f64Eps * ratAbs (Z : Rat) →
      ratAbs (ratAbs q - ((Z.natAbs : Int) : Rat)) ≤
        ((20 : Nat) : Rat) * f64Eps * ((Z.natAbs : Int) : Rat) := fun hq => by
    have h := Rat.le_trans (ratAbs_abs_sub_le _ _) hq
    rwa [ratAbs_intCast, ← Rat.intCast_natCast] at h
  have hSabs_int : ((PA.natAbs : Int) + (PB.natAbs : Int)) = Sabs := (Int.natCast_add _ _).symm
  have hsum_rel := fadd64_nonneg_eps hrn (Int.natCast_nonneg PA.natAbs)
    (Int.natCast_nonneg PB.natAbs) (habs_rel epa) (habs_rel epb) (d_true rfl)
    (by rw [hSabs_int]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hSabs_b (d_true rfl)))
    (cOut := 23) (d_true rfl)
  rw [hSabs_int] at hsum_rel
  have ex := rn_int_rel_err hrn x (Nat.le_of_lt (ta_nat_lt_pow_mono hx (d_true rfl)))
  have ex_abs : ratAbs (ratAbs (rn (x : Rat)) - ((x.natAbs : Int) : Rat)) ≤
      ((2 : Nat) : Rat) * f64Eps * ratAbs ((x.natAbs : Int) : Rat) := by
    have h := Rat.le_trans (ratAbs_abs_sub_le (rn (x : Rat)) (x : Rat)) ex
    rw [ratAbs_intCast, ← Rat.intCast_natCast] at h
    rwa [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))]
  have hsum_rel' : ratAbs (fadd64 rn (ratAbs pa) (ratAbs pb) - (Sabs : Rat)) ≤
      ((23 : Nat) : Rat) * f64Eps * ratAbs (Sabs : Rat) := by
    rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hSabs_nn)]; exact hsum_rel
  have hperm_rel := fmul64_int_eps hrn ex_abs hsum_rel' (d_true rfl) (d_true rfl)
    (by rw [hProw_int]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hProw_b (d_true rfl)))
    (cOut := 35) (d_true rfl)
  rw [hProw_int, ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hProw_nn)] at hperm_rel
  have hsum_le : ∀ {q : Rat} {A B M : Int},
      ratAbs (q - (A : Rat)) ≤ ((20 : Nat) : Rat) * f64Eps * ratAbs (A : Rat) →
      (M : Rat) = ratAbs (A : Rat) + ratAbs (B : Rat) →
      ratAbs (q - (A : Rat)) ≤ ((20 : Nat) : Rat) * f64Eps * (M : Rat) := fun {q A B M} hq hM => by
    rw [hM]
    exact Rat.le_trans hq (rat_mul_le_mul_of_nonneg_left
      (r_le_add_of_nonneg_r (ratAbs_nonneg (B : Rat))) f64Eps_mul_nonneg)
  have esub := fsub64_scale_eps hrn hSabs_nn (hsum_le (B := PB) epa hSabs_eq)
    (hsum_le (B := PA) epb (by rw [hSabs_eq, Rat.add_comm])) (hSabs_eq.symm ▸ Rat.le_refl)
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hSabs_b (d_true rfl))) (cOut := 45) (d_true rfl)
  have ex_m : ratAbs (rn (x : Rat) - (x : Rat)) ≤
      ((2 : Nat) : Rat) * f64Eps * ((x.natAbs : Int) : Rat) := by
    rw [ratAbs_intCast, ← Rat.intCast_natCast] at ex; exact ex
  have ht_err := fmul64_scale_err hrn (Int.natCast_nonneg x.natAbs) hSabs_nn
    (by rw [hProw_int]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hProw_b (d_true rfl)))
    (by rw [ratAbs_intCast, ← Rat.intCast_natCast]; exact Rat.le_refl)
    (by rw [Rat.intCast_sub, hSabs_eq]; exact ratAbs_sub_le _ _)
    ex_m esub (d_true rfl) (d_true rfl) (rOut := 60) (d_true rfl)
  rw [hProw_int] at ht_err
  exact ⟨hProw_b, ht_err, hperm_rel⟩

private theorem inCircle_sq_rel {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (x y : Int) (hx : x.natAbs < 2 ^ 62) (hy : y.natAbs < 2 ^ 62) :
    ratAbs (fadd64 rn (fmul64 rn (rn (x : Rat)) (rn (x : Rat)))
              (fmul64 rn (rn (y : Rat)) (rn (y : Rat))) -
            ((x * x + y * y : Int) : Rat)) ≤
      ((12 : Nat) : Rat) * f64Eps * ((x * x + y * y : Int) : Rat) ∧
    (x * x + y * y).natAbs < 2 ^ 125 := by
  have ex := rn_int_rel_err hrn x (Nat.le_of_lt (ta_nat_lt_pow_mono hx (d_true rfl)))
  have ey := rn_int_rel_err hrn y (Nat.le_of_lt (ta_nat_lt_pow_mono hy (d_true rfl)))
  have hx2 := ta_int_natAbs_mul_lt_pow hx hx; have hy2 := ta_int_natAbs_mul_lt_pow hy hy
  have hxy125 := ta_int_natAbs_add_lt_pow hx2 hy2
  have hex2 := fmul64_int_eps hrn (ca := 2) (cb := 2) ex ex (d_true rfl) (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hx2 (d_true rfl))) (cOut := 8) (d_true rfl)
  have hey2 := fmul64_int_eps hrn (ca := 2) (cb := 2) ey ey (d_true rfl) (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hy2 (d_true rfl))) (cOut := 8) (d_true rfl)
  rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr (int_sq_nonneg x))] at hex2
  rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr (int_sq_nonneg y))] at hey2
  exact ⟨fadd64_nonneg_eps hrn (int_sq_nonneg x) (int_sq_nonneg y) hex2 hey2 (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hxy125 (d_true rfl))) (cOut := 12) (d_true rfl), hxy125⟩

private theorem inCircle_prod_rel {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (y : Int) (s : Rat) (S : Int) (hy : y.natAbs < 2 ^ 62) (hS0 : 0 ≤ S) (hSb : S.natAbs < 2 ^ 125)
    (hs : ratAbs (s - (S : Rat)) ≤ ((12 : Nat) : Rat) * f64Eps * (S : Rat)) :
    ratAbs (fmul64 rn (rn (y : Rat)) s - ((y * S : Int) : Rat)) ≤
      20 * f64Eps * ratAbs ((y * S : Int) : Rat) ∧
    (y * S).natAbs < 2 ^ 187 := by
  have ey := rn_int_rel_err hrn y (Nat.le_of_lt (ta_nat_lt_pow_mono hy (d_true rfl)))
  have hys := ta_int_natAbs_mul_lt_pow hy hSb
  exact ⟨fmul64_int_eps hrn (ca := 2) ey
    (by rwa [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hS0)]) (d_true rfl) (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hys (d_true rfl))) (cOut := 20) (d_true rfl), hys⟩

private theorem inCircle_scale_m {x : Rat} {Z M1 M2 : Int} {c1 c2 : Nat}
    (h12 : c1 ≤ c2) (hM1 : 0 ≤ M1) (hM12 : M1 ≤ M2)
    (hx : ratAbs (x - (Z : Rat)) ≤ (c1 : Rat) * f64Eps * (M1 : Rat)) :
    ratAbs (x - (Z : Rat)) ≤ (c2 : Rat) * f64Eps * (M2 : Rat) :=
  Rat.le_trans hx (Rat.le_trans
    (rat_mul_le_mul_of_nonneg_right (f64Eps_lin_bound h12) (Rat.intCast_nonneg.mpr hM1))
    (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hM12) f64Eps_mul_nonneg))

private theorem inCircle_T_le_P (x PA PB : Int) :
    ratAbs ((x * (PA - PB) : Int) : Rat) ≤
      ((x.natAbs * (PA.natAbs + PB.natAbs) : Nat) : Rat) := by
  rw [ratAbs_intCast, Int.natAbs_mul]
  exact rat_natCast_le (Nat.mul_le_mul_left x.natAbs (int_natAbs_sub_le PA PB))

private theorem inCircleSignAdaptive_filter_sound {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (d00 d01 d10 d11 d20 d21 : Int)
    (hAxB : d00.natAbs < 2 ^ 62) (hAyB : d01.natAbs < 2 ^ 62)
    (hBxB : d10.natAbs < 2 ^ 62) (hByB : d11.natAbs < 2 ^ 62)
    (hCxB : d20.natAbs < 2 ^ 62) (hCyB : d21.natAbs < 2 ^ 62) :
    let m00 := rn (d00 : Rat); let m01 := rn (d01 : Rat)
    let m02 := fadd64 rn (fmul64 rn m00 m00) (fmul64 rn m01 m01)
    let m10 := rn (d10 : Rat); let m11 := rn (d11 : Rat)
    let m12 := fadd64 rn (fmul64 rn m10 m10) (fmul64 rn m11 m11)
    let m20 := rn (d20 : Rat); let m21 := rn (d21 : Rat)
    let m22 := fadd64 rn (fmul64 rn m20 m20) (fmul64 rn m21 m21)
    let p1122 := fmul64 rn m11 m22; let p2112 := fmul64 rn m21 m12
    let p0122 := fmul64 rn m01 m22; let p2102 := fmul64 rn m21 m02
    let p0112 := fmul64 rn m01 m12; let p1102 := fmul64 rn m11 m02
    let t0 := fmul64 rn m00 (fsub64 rn p1122 p2112)
    let t1 := fmul64 rn m10 (fsub64 rn p0122 p2102)
    let t2 := fmul64 rn m20 (fsub64 rn p0112 p1102)
    let det := fadd64 rn (fsub64 rn t0 t1) t2
    let perm0 := fmul64 rn (ratAbs m00) (fadd64 rn (ratAbs p1122) (ratAbs p2112))
    let perm1 := fmul64 rn (ratAbs m10) (fadd64 rn (ratAbs p0122) (ratAbs p2102))
    let perm2 := fmul64 rn (ratAbs m20) (fadd64 rn (ratAbs p0112) (ratAbs p1102))
    let perm := fadd64 rn (fadd64 rn perm0 perm1) perm2
    let D02 := d00 * d00 + d01 * d01; let D12 := d10 * d10 + d11 * d11
    let D22 := d20 * d20 + d21 * d21
    let Dexact := d00 * (d11 * D22 - d21 * D12) - d10 * (d01 * D22 - d21 * D02) +
      d20 * (d01 * D12 - d11 * D02)
    ratAbs det > fmul64 rn perm (f64Tol1e11 rn) →
    (if det > 0 then (1 : Int) else -1) = triSign Dexact := by
  intro m00 m01 m02 m10 m11 m12 m20 m21 m22 p1122 p2112 p0122 p2102 p0112 p1102 t0 t1 t2 det
    perm0 perm1 perm2 perm D02 D12 D22 Dexact hfilt
  have hsq0 := inCircle_sq_rel hrn d00 d01 hAxB hAyB
  have hsq1 := inCircle_sq_rel hrn d10 d11 hBxB hByB
  have hsq2 := inCircle_sq_rel hrn d20 d21 hCxB hCyB
  have hD02nn : 0 ≤ D02 := Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have hD12nn : 0 ≤ D12 := Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have hD22nn : 0 ≤ D22 := Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have hp1122 := inCircle_prod_rel hrn d11 m22 D22 hByB hD22nn hsq2.2 hsq2.1
  have hp2112 := inCircle_prod_rel hrn d21 m12 D12 hCyB hD12nn hsq1.2 hsq1.1
  have hp0122 := inCircle_prod_rel hrn d01 m22 D22 hAyB hD22nn hsq2.2 hsq2.1
  have hp2102 := inCircle_prod_rel hrn d21 m02 D02 hCyB hD02nn hsq0.2 hsq0.1
  have hp0112 := inCircle_prod_rel hrn d01 m12 D12 hAyB hD12nn hsq1.2 hsq1.1
  have hp1102 := inCircle_prod_rel hrn d11 m02 D02 hByB hD02nn hsq0.2 hsq0.1
  have hr0 := inCircle_row_err hrn hAxB hp1122.2 hp2112.2 hp1122.1 hp2112.1
  have hr1 := inCircle_row_err hrn hBxB hp0122.2 hp2102.2 hp0122.1 hp2102.1
  have hr2 := inCircle_row_err hrn hCxB hp0112.2 hp1102.2 hp0112.1 hp1102.1
  let P0 : Int := (d00.natAbs * ((d11 * D22).natAbs + (d21 * D12).natAbs) : Nat)
  let P1 : Int := (d10.natAbs * ((d01 * D22).natAbs + (d21 * D02).natAbs) : Nat)
  let P2 : Int := (d20.natAbs * ((d01 * D12).natAbs + (d11 * D02).natAbs) : Nat)
  let P01 : Int := P0 + P1; let Ptot : Int := P01 + P2
  have hP0nn : 0 ≤ P0 := Int.natCast_nonneg _; have hP1nn : 0 ≤ P1 := Int.natCast_nonneg _
  have hP2nn : 0 ≤ P2 := Int.natCast_nonneg _
  have hP01nn : 0 ≤ P01 := Int.add_nonneg hP0nn hP1nn
  have hPtotnn : 0 ≤ Ptot := Int.add_nonneg hP01nn hP2nn
  have hP01b := ta_int_natAbs_add_lt_pow hr0.1 hr1.1
  have hPtotb := ta_int_natAbs_add_lt_pow hP01b (ta_nat_lt_pow_mono hr2.1 (d_true rfl))
  have eperm01 := fadd64_nonneg_eps hrn (c := 35) hP0nn hP1nn hr0.2.2 hr1.2.2 (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hP01b (d_true rfl))) (cOut := 38) (d_true rfl)
  have epermTot := fadd64_nonneg_eps hrn hP01nn hP2nn eperm01
    (Rat.le_trans hr2.2.2 (rat_mul_le_mul_of_nonneg_right
      (f64Eps_lin_bound (a := 35) (d := 38) (d_true rfl)) (Rat.intCast_nonneg.mpr hP2nn)))
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) (cOut := 50) (d_true rfl)
  have hP0_le : P0 ≤ P01 := by simpa only [Int.add_zero] using Int.add_le_add_left hP1nn P0
  have hP1_le : P1 ≤ P01 := by simpa only [Int.zero_add] using Int.add_le_add_right hP0nn P1
  have hP01_le : P01 ≤ Ptot := by simpa only [Int.add_zero] using Int.add_le_add_left hP2nn P01
  have hP2_le : P2 ≤ Ptot := by simpa only [Int.zero_add] using Int.add_le_add_right hP01nn P2
  have edet01 := fsub64_scale_eps hrn hP01nn
    (inCircle_scale_m (c1 := 60) (c2 := 60) (Nat.le_refl _) hP0nn hP0_le hr0.2.1)
    (inCircle_scale_m (c1 := 60) (c2 := 60) (Nat.le_refl _) hP1nn hP1_le hr1.2.1)
    (by rw [show (P01 : Rat) = (P0 : Rat) + (P1 : Rat) from Rat.intCast_add P0 P1]
        exact rat_add_le_add (inCircle_T_le_P d00 (d11 * D22) (d21 * D12))
          (inCircle_T_le_P d10 (d01 * D22) (d21 * D02)))
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hP01b (d_true rfl))) (cOut := 125) (d_true rfl)
  have edetTot := fadd64_scale_eps hrn hPtotnn
    (inCircle_scale_m (c1 := 125) (c2 := 125) (Nat.le_refl _) hP01nn hP01_le edet01)
    (inCircle_scale_m (c1 := 60) (c2 := 125) (d_true rfl) hP2nn hP2_le hr2.2.1)
    (by
      have htri := ratAbs_sub_le ((d00 * (d11 * D22 - d21 * D12) : Int) : Rat)
        ((d10 * (d01 * D22 - d21 * D02) : Int) : Rat)
      rw [← Rat.intCast_sub] at htri
      rw [show (Ptot : Rat) = (P0 : Rat) + (P1 : Rat) + (P2 : Rat) by
        change ((P0 + P1 + P2 : Int) : Rat) = _; rw [Rat.intCast_add, Rat.intCast_add]]
      exact rat_add_le_add (Rat.le_trans htri (rat_add_le_add
        (inCircle_T_le_P d00 (d11 * D22) (d21 * D12))
        (inCircle_T_le_P d10 (d01 * D22) (d21 * D02))))
        (inCircle_T_le_P d20 (d01 * D12) (d11 * D02)))
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) (cOut := 300) (d_true rfl)
  have hft := filter_thresh_gt_err hrn hPtotnn
    (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) epermTot edetTot (d_true rfl) hfilt
  by_cases hdetPos : det > 0
  · rw [ite_eq_left hdetPos]; exact (ta_triSign_pos_iff.mpr (hft.2.1.mp hdetPos)).symm
  · rw [ite_eq_right hdetPos]
    have hneg : Dexact < 0 := by
      cases Int.lt_trichotomy Dexact 0 with
      | inl h => exact h
      | inr h =>
        exact h.elim (fun hz => absurd hz hft.1) (fun hp => absurd (hft.2.1.mpr hp) hdetPos)
    exact (ta_triSign_neg_iff.mpr hneg).symm

public section

/--
  **TRACK B THEOREM 2 (`inCircleSignAdaptive` Exactness Across `±MAX_COORD`)**:
  For ANY binary64 rounding `rn` satisfying `IsIEEE64Rounding rn` and ALL `ValidI64` points
  `ptA, ptB, ptC, ptD`:
  (i) Zero `Int64` subtraction overflow (`|diff| < 2^62`),
  (ii) Zero `BigInt256` overflow (`|inCircleDet| < 3 * 2^250 < 2^256`),
  (iii) Whenever the IEEE-754 binary64 `perm * 1e-11` fast-filter fires, its sign is IDENTICAL
        to `inCircleSign ptA.toPoint64 ...`, and
  (iv) `inCircleSignAdaptive rn ptA ptB ptC ptD = inCircleSign ptA.toPoint64 ...` unconditionally.
-/
theorem inCircleSignAdaptive_exact_across_maxCoord
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (ptA ptB ptC ptD : PointI64)
    (hA : ValidI64 ptA) (hB : ValidI64 ptB) (hC : ValidI64 ptC) (hD : ValidI64 ptD) :
    noInt64SubOverflow ptA.x ptD.x ∧ noInt64SubOverflow ptA.y ptD.y ∧
    noInt64SubOverflow ptB.x ptD.x ∧ noInt64SubOverflow ptB.y ptD.y ∧
    noInt64SubOverflow ptC.x ptD.x ∧ noInt64SubOverflow ptC.y ptD.y ∧
    (inCircleDet ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64).natAbs < 3 * 2 ^ 250 ∧
    inCircleSignAdaptive rn ptA ptB ptC ptD =
      inCircleSign ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64 := by
  have hAx := ta_validCoord_int64_sub hA.1 hD.1; have hAy := ta_validCoord_int64_sub hA.2 hD.2
  have hBx := ta_validCoord_int64_sub hB.1 hD.1; have hBy := ta_validCoord_int64_sub hB.2 hD.2
  have hCx := ta_validCoord_int64_sub hC.1 hD.1; have hCy := ta_validCoord_int64_sub hC.2 hD.2
  have hfb := inCircleSignBigInt256_exact ptA ptB ptC ptD hA hB hC hD
  refine ⟨hAx.1, hAy.1, hBx.1, hBy.1, hCx.1, hCy.1, hfb.2, ?_⟩
  let d00 := (ptA.x - ptD.x).toInt; let d01 := (ptA.y - ptD.y).toInt
  let d10 := (ptB.x - ptD.x).toInt; let d11 := (ptB.y - ptD.y).toInt
  let d20 := (ptC.x - ptD.x).toInt; let d21 := (ptC.y - ptD.y).toInt
  let m00 := rn (d00 : Rat); let m01 := rn (d01 : Rat)
  let m02 := fadd64 rn (fmul64 rn m00 m00) (fmul64 rn m01 m01)
  let m10 := rn (d10 : Rat); let m11 := rn (d11 : Rat)
  let m12 := fadd64 rn (fmul64 rn m10 m10) (fmul64 rn m11 m11)
  let m20 := rn (d20 : Rat); let m21 := rn (d21 : Rat)
  let m22 := fadd64 rn (fmul64 rn m20 m20) (fmul64 rn m21 m21)
  let p1122 := fmul64 rn m11 m22; let p2112 := fmul64 rn m21 m12
  let p0122 := fmul64 rn m01 m22; let p2102 := fmul64 rn m21 m02
  let p0112 := fmul64 rn m01 m12; let p1102 := fmul64 rn m11 m02
  let t0 := fmul64 rn m00 (fsub64 rn p1122 p2112)
  let t1 := fmul64 rn m10 (fsub64 rn p0122 p2102)
  let t2 := fmul64 rn m20 (fsub64 rn p0112 p1102)
  let det := fadd64 rn (fsub64 rn t0 t1) t2
  let perm0 := fmul64 rn (ratAbs m00) (fadd64 rn (ratAbs p1122) (ratAbs p2112))
  let perm1 := fmul64 rn (ratAbs m10) (fadd64 rn (ratAbs p0122) (ratAbs p2102))
  let perm2 := fmul64 rn (ratAbs m20) (fadd64 rn (ratAbs p0112) (ratAbs p1102))
  let perm := fadd64 rn (fadd64 rn perm0 perm1) perm2
  have hmk : inCircleSignAdaptive rn ptA ptB ptC ptD =
      if ratAbs det > fmul64 rn perm (f64Tol1e11 rn) then
        if det > 0 then 1 else -1
      else inCircleSignBigInt256 ptA ptB ptC ptD := rfl
  rw [hmk]
  by_cases hfilt : ratAbs det > fmul64 rn perm (f64Tol1e11 rn)
  · rw [ite_eq_left hfilt]
    have hs := inCircleSignAdaptive_filter_sound hrn d00 d01 d10 d11 d20 d21
      hAx.2.2.2.2 hAy.2.2.2.2 hBx.2.2.2.2 hBy.2.2.2.2 hCx.2.2.2.2 hCy.2.2.2.2 hfilt
    have hD : (d00 * (d11 * (d20 * d20 + d21 * d21) - d21 * (d10 * d10 + d11 * d11)) -
        d10 * (d01 * (d20 * d20 + d21 * d21) - d21 * (d00 * d00 + d01 * d01)) +
        d20 * (d01 * (d10 * d10 + d11 * d11) - d11 * (d00 * d00 + d01 * d01))) =
        inCircleDet ptA.toPoint64 ptB.toPoint64 ptC.toPoint64 ptD.toPoint64 := by
      unfold inCircleDet PointI64.toPoint64; dsimp only [d00, d01, d10, d11, d20, d21]
      rw [hAx.2.1, hAy.2.1, hBx.2.1, hBy.2.1, hCx.2.1, hCy.2.1]
    exact hs.trans (congrArg triSign hD)
  · rw [ite_eq_right hfilt]; exact hfb.1

end

/-! ## 3. Track B Theorem 3: `compareEdgeYAtXAdaptive_exact_across_maxCoord` -/

private def edgeYNum (e : TriEdgeI64) (x yAbove : Int64) : Int :=
  let dx := e.vR.x.toInt - e.vL.x.toInt
  if dx == 0 then
    (if e.vT.y.toInt ≥ yAbove.toInt then e.vT.y.toInt else yAbove.toInt) - yAbove.toInt
  else (e.vL.y.toInt - yAbove.toInt) * dx +
       (e.vR.y.toInt - e.vL.y.toInt) * (x.toInt - e.vL.x.toInt)

private def edgeYDen (e : TriEdgeI64) : Int :=
  let dx := e.vR.x.toInt - e.vL.x.toInt
  if dx == 0 then 1 else dx

private def edgeYErr (e : TriEdgeI64) (x yAbove : Int64) : Int :=
  let dx := e.vR.x.toInt - e.vL.x.toInt
  if dx == 0 then (edgeYNum e x yAbove).natAbs
  else ((e.vL.y.toInt - yAbove.toInt) * dx).natAbs +
       ((e.vR.y.toInt - e.vL.y.toInt) * (x.toInt - e.vL.x.toInt)).natAbs

private theorem edge_dx_beq_zero (e : TriEdgeI64) (hL : ValidI64 e.vL) (hR : ValidI64 e.vR) :
    (e.vR.x - e.vL.x == 0) = (e.vR.x.toInt - e.vL.x.toInt == 0) := by
  have hdxE := (ta_validCoord_int64_sub hR.1 hL.1).2.1
  exact Bool.eq_iff_iff.mpr (by
    rw [beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by rw [← hdxE, h]; rfl, fun h => ta_int64_eq_of_toInt_eq (hdxE.trans h)⟩)

private theorem edgeY_vert_yI_spec (e : TriEdgeI64) (yAbove : Int64)
    (hT : ValidI64 e.vT) (hy : ValidCoord yAbove.toInt) :
    let yI : Int64 := if e.vT.y ≥ yAbove then e.vT.y else yAbove
    ValidCoord yI.toInt ∧
    (yI - yAbove).toInt =
      (if e.vT.y.toInt ≥ yAbove.toInt then e.vT.y.toInt else yAbove.toInt) - yAbove.toInt ∧
    (yI - yAbove).toInt.natAbs < 2 ^ 62 := by
  intro yI
  have hge_iff : (e.vT.y ≥ yAbove) ↔ (e.vT.y.toInt ≥ yAbove.toInt) :=
    Int64.le_iff_toInt_le (x := yAbove) (y := e.vT.y)
  have hyI_valid : ValidCoord yI.toInt := by
    change ValidCoord (if e.vT.y ≥ yAbove then e.vT.y else yAbove).toInt
    by_cases h : e.vT.y ≥ yAbove
    · rw [ite_eq_left h]; exact hT.2
    · rw [ite_eq_right h]; exact hy
  have hyI_eq : yI.toInt =
      if e.vT.y.toInt ≥ yAbove.toInt then e.vT.y.toInt else yAbove.toInt := by
    change (if e.vT.y ≥ yAbove then e.vT.y else yAbove).toInt = _
    by_cases h : e.vT.y ≥ yAbove
    · rw [ite_eq_left h, ite_eq_left (hge_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hge_iff.mpr h)]
  have hsub := ta_validCoord_int64_sub hyI_valid hy
  exact ⟨hyI_valid, hsub.2.1.trans (congrArg (· - yAbove.toInt) hyI_eq), hsub.2.2.2.2⟩

private theorem evalEdgeY_b256_spec (e : TriEdgeI64) (x yAbove : Int64)
    (hL : ValidI64 e.vL) (hR : ValidI64 e.vR) (hT : ValidI64 e.vT)
    (hx : ValidCoord x.toInt) (hy : ValidCoord yAbove.toInt) :
    let r := evalEdgeYBigInt256 e x yAbove
    r.1.toInt = edgeYNum e x yAbove ∧ r.2.toInt = edgeYDen e ∧
    r.1.magNat < 2 ^ 125 ∧ r.2.magNat < 2 ^ 62 := by
  dsimp only
  have hdx := ta_validCoord_int64_sub hR.1 hL.1; have hdy := ta_validCoord_int64_sub hR.2 hL.2
  have hly := ta_validCoord_int64_sub hL.2 hy; have hxl := ta_validCoord_int64_sub hx hL.1
  unfold evalEdgeYBigInt256 edgeYNum edgeYDen; dsimp only; rw [edge_dx_beq_zero e hL hR]
  by_cases hz : (e.vR.x.toInt - e.vL.x.toInt == 0) = true
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz]
    let yI : Int64 := if e.vT.y ≥ yAbove then e.vT.y else yAbove
    have hyI := edgeY_vert_yI_spec e yAbove hT hy
    have hbn := ta_bigInt256_fromInt64_spec (yI - yAbove)
    have hbd := ta_bigInt256_fromInt64_spec (1 : Int64)
    have h1I : (1 : Int64).toInt = 1 := rfl
    refine ⟨hbn.1.trans hyI.2.1, hbd.1.trans h1I,
      by change (BigInt256.fromInt64 (yI - yAbove)).magNat < 2 ^ 125
         rw [hbn.2]; exact ta_nat_lt_pow_mono hyI.2.2 (d_true rfl),
      by change (BigInt256.fromInt64 1).magNat < 2 ^ 62; rw [hbd.2, h1I]
         exact Nat.lt_of_lt_of_le Nat.one_lt_two
           (Nat.pow_le_pow_right Nat.zero_lt_two (d_true rfl : 1 ≤ 62))⟩
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]
    have haddN := ta_bigInt256_add_mul_i64 (e.vL.y - yAbove) (e.vR.x - e.vL.x)
      (e.vR.y - e.vL.y) (x - e.vL.x) hly.2.2.2.2 hdx.2.2.2.2 hdy.2.2.2.2 hxl.2.2.2.2
    have hbd := ta_bigInt256_fromInt64_spec (e.vR.x - e.vL.x)
    refine ⟨?_, hbd.1.trans hdx.2.1, haddN.2, by rw [hbd.2]; exact hdx.2.2.2.2⟩
    change (BigInt256.add _ _).toInt = _; rw [haddN.1, hly.2.1, hdx.2.1, hdy.2.1, hxl.2.1]

private theorem evalEdgeY_f64_vert {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (e : TriEdgeI64) (yAbove : Int64) (hT : ValidI64 e.vT) (hy : ValidCoord yAbove.toInt) :
    let yI : Int64 := if e.vT.y ≥ yAbove then e.vT.y else yAbove
    let N0 : Int :=
      (if e.vT.y.toInt ≥ yAbove.toInt then e.vT.y.toInt else yAbove.toInt) - yAbove.toInt
    let E0 : Int := N0.natAbs; let num := rn ((yI - yAbove).toInt : Rat)
    (0 : Int) ≤ 1 ∧ (1 : Int) < 2 ^ 62 ∧ 0 ≤ E0 ∧ E0.natAbs < 2 ^ 125 ∧
    ratAbs (N0 : Rat) ≤ (E0 : Rat) ∧
    ratAbs (num - (N0 : Rat)) ≤ 25 * f64Eps * (E0 : Rat) ∧
    ratAbs ((1 : Rat) - ((1 : Int) : Rat)) ≤ 2 * f64Eps * ((1 : Int) : Rat) ∧
    ratAbs (ratAbs num - (E0 : Rat)) ≤ 12 * f64Eps * (E0 : Rat) := by
  intro yI N0 E0 num
  have hyI := edgeY_vert_yI_spec e yAbove hT hy; have hDiffE : (yI - yAbove).toInt = N0 := hyI.2.1
  have hrn0 := rn_int_rel_err hrn (yI - yAbove).toInt
    (Nat.le_of_lt (ta_nat_lt_pow_mono hyI.2.2 (d_true rfl)))
  rw [hDiffE] at hrn0
  have hrn_abs := Rat.le_trans (ratAbs_abs_sub_le _ _) hrn0
  rw [ratAbs_intCast, ← Rat.intCast_natCast] at hrn0 hrn_abs
  have hN0nn : (0 : Rat) ≤ (E0 : Rat) := Rat.intCast_nonneg.mpr (Int.natCast_nonneg _)
  refine ⟨d_true rfl, Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two
      (Nat.pow_le_pow_right Nat.zero_lt_two (d_true rfl : 1 ≤ 62))),
    Int.natCast_nonneg _,
    by rw [Int.natAbs_natCast]; exact ta_nat_lt_pow_mono (hDiffE ▸ hyI.2.2) (d_true rfl),
    by rw [ratAbs_intCast, ← Rat.intCast_natCast]; exact Rat.le_refl, ?_, ?_, ?_⟩
  · change ratAbs (rn ((yI - yAbove).toInt : Rat) - (N0 : Rat)) ≤ _; rw [hDiffE]
    exact Rat.le_trans hrn0
      (rat_mul_le_mul_of_nonneg_right (f64Eps_lin_bound (a := 2) (d := 25) (d_true rfl)) hN0nn)
  · rw [show (1 : Rat) - ((1 : Int) : Rat) = 0 from Rat.sub_self, ratAbs_of_nonneg Rat.le_refl]
    exact Rat.mul_nonneg (f64Eps_mul_nonneg (c := 2)) (d_true rfl)
  · change ratAbs (ratAbs (rn ((yI - yAbove).toInt : Rat)) - (E0 : Rat)) ≤ _; rw [hDiffE]
    exact Rat.le_trans hrn_abs
      (rat_mul_le_mul_of_nonneg_right (f64Eps_lin_bound (a := 2) (d := 12) (d_true rfl)) hN0nn)

private theorem evalEdgeY_f64_nonvert {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (e : TriEdgeI64) (x yAbove : Int64)
    (hL : ValidI64 e.vL) (hR : ValidI64 e.vR) (hle : e.vL.x.toInt ≤ e.vR.x.toInt)
    (hx : ValidCoord x.toInt) (hy : ValidCoord yAbove.toInt) :
    let dx := e.vR.x - e.vL.x; let dxd := rn (dx.toInt : Rat)
    let a := fmul64 rn (rn ((e.vL.y - yAbove).toInt : Rat)) dxd
    let b := fmul64 rn (rn ((e.vR.y - e.vL.y).toInt : Rat)) (rn ((x - e.vL.x).toInt : Rat))
    let dxI := e.vR.x.toInt - e.vL.x.toInt
    let A := (e.vL.y.toInt - yAbove.toInt) * dxI
    let B := (e.vR.y.toInt - e.vL.y.toInt) * (x.toInt - e.vL.x.toInt)
    let E : Int := (A.natAbs + B.natAbs : Nat)
    0 ≤ dxI ∧ dxI < 2 ^ 62 ∧ 0 ≤ E ∧ E.natAbs < 2 ^ 125 ∧
    ratAbs ((A + B : Int) : Rat) ≤ (E : Rat) ∧
    ratAbs (fadd64 rn a b - ((A + B : Int) : Rat)) ≤ 25 * f64Eps * (E : Rat) ∧
    ratAbs (dxd - (dxI : Rat)) ≤ 2 * f64Eps * (dxI : Rat) ∧
    ratAbs (fadd64 rn (ratAbs a) (ratAbs b) - (E : Rat)) ≤ 12 * f64Eps * (E : Rat) := by
  intro dx dxd a b dxI A B E
  have hdx := ta_validCoord_int64_sub hR.1 hL.1; have hdy := ta_validCoord_int64_sub hR.2 hL.2
  have hly := ta_validCoord_int64_sub hL.2 hy; have hxl := ta_validCoord_int64_sub hx hL.1
  have hAb := ta_int_natAbs_mul_lt_pow (hly.2.1 ▸ hly.2.2.2.2) (hdx.2.1 ▸ hdx.2.2.2.2)
  have hBb := ta_int_natAbs_mul_lt_pow (hdy.2.1 ▸ hdy.2.2.2.2) (hxl.2.1 ▸ hxl.2.2.2.2)
  have hEb : E.natAbs < 2 ^ 125 := by rw [Int.natAbs_natCast]; exact ta_nat_add_lt_pow hAb hBb
  have hEnn : 0 ≤ E := Int.natCast_nonneg _
  have hE_eq : (E : Rat) = ratAbs (A : Rat) + ratAbs (B : Rat) := by
    change (((A.natAbs + B.natAbs : Nat) : Int) : Rat) = _
    rw [Int.natCast_add, Rat.intCast_add, ratAbs_intCast, ratAbs_intCast,
      Rat.intCast_natCast, Rat.intCast_natCast]
  have hA_eq : (e.vL.y - yAbove).toInt * dx.toInt = A := by rw [hly.2.1, hdx.2.1]
  have hB_eq : (e.vR.y - e.vL.y).toInt * (x - e.vL.x).toInt = B := by rw [hdy.2.1, hxl.2.1]
  have eA := fmul64_int_eps hrn (ca := 2) (cb := 2)
    (rn_int_rel_err hrn (e.vL.y - yAbove).toInt
      (Nat.le_of_lt (ta_nat_lt_pow_mono hly.2.2.2.2 (d_true rfl))))
    (rn_int_rel_err hrn dx.toInt (Nat.le_of_lt (ta_nat_lt_pow_mono hdx.2.2.2.2 (d_true rfl))))
    (d_true rfl) (d_true rfl)
    (by rw [hA_eq]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hAb (d_true rfl)))
    (cOut := 8) (d_true rfl)
  have eB := fmul64_int_eps hrn (ca := 2) (cb := 2)
    (rn_int_rel_err hrn (e.vR.y - e.vL.y).toInt
      (Nat.le_of_lt (ta_nat_lt_pow_mono hdy.2.2.2.2 (d_true rfl))))
    (rn_int_rel_err hrn (x - e.vL.x).toInt
      (Nat.le_of_lt (ta_nat_lt_pow_mono hxl.2.2.2.2 (d_true rfl))))
    (d_true rfl) (d_true rfl)
    (by rw [hB_eq]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hBb (d_true rfl)))
    (cOut := 8) (d_true rfl)
  rw [hA_eq] at eA; rw [hB_eq] at eB
  have hle_sum : ∀ {q : Rat} {X Y M : Int},
      ratAbs (q - (X : Rat)) ≤ ((8 : Nat) : Rat) * f64Eps * ratAbs (X : Rat) →
      (M : Rat) = ratAbs (X : Rat) + ratAbs (Y : Rat) →
      ratAbs (q - (X : Rat)) ≤ ((8 : Nat) : Rat) * f64Eps * (M : Rat) := fun {q X Y M} hq hM => by
    rw [hM]; exact Rat.le_trans hq (rat_mul_le_mul_of_nonneg_left
      (r_le_add_of_nonneg_r (ratAbs_nonneg (Y : Rat))) f64Eps_mul_nonneg)
  have eNum := fadd64_scale_eps hrn hEnn (hle_sum (Y := B) eA hE_eq)
    (hle_sum (Y := A) eB (by rw [hE_eq, Rat.add_comm])) (hE_eq.symm ▸ Rat.le_refl)
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hEb (d_true rfl))) (cOut := 25) (d_true rfl)
  have habs_rel : ∀ {q : Rat} {Z : Int},
      ratAbs (q - (Z : Rat)) ≤ ((8 : Nat) : Rat) * f64Eps * ratAbs (Z : Rat) →
      ratAbs (ratAbs q - ((Z.natAbs : Int) : Rat)) ≤
        ((8 : Nat) : Rat) * f64Eps * ((Z.natAbs : Int) : Rat) := fun hq => by
    have h := Rat.le_trans (ratAbs_abs_sub_le _ _) hq
    rwa [ratAbs_intCast, ← Rat.intCast_natCast] at h
  have hE_sum : ((A.natAbs : Int) + (B.natAbs : Int)) = E := (Int.natCast_add _ _).symm
  have eErr := fadd64_nonneg_eps hrn (Int.natCast_nonneg A.natAbs)
    (Int.natCast_nonneg B.natAbs) (habs_rel eA) (habs_rel eB) (d_true rfl)
    (by rw [hE_sum]; exact Nat.le_of_lt (ta_nat_lt_pow_mono hEb (d_true rfl)))
    (cOut := 12) (d_true rfl)
  rw [hE_sum] at eErr
  have ed0 := rn_int_rel_err hrn dx.toInt
    (Nat.le_of_lt (ta_nat_lt_pow_mono hdx.2.2.2.2 (d_true rfl)))
  have hdx_nn : 0 ≤ dxI := Int.sub_nonneg.mpr hle
  have ed : ratAbs (dxd - (dxI : Rat)) ≤ 2 * f64Eps * (dxI : Rat) := by
    have hdxEq : dx.toInt = dxI := hdx.2.1
    rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr (hdxEq.symm ▸ hdx_nn))] at ed0
    change ratAbs (rn (dx.toInt : Rat) - (dxI : Rat)) ≤ 2 * f64Eps * (dxI : Rat)
    rwa [← hdxEq]
  refine ⟨hdx_nn, by change e.vR.x.toInt - e.vL.x.toInt < 2 ^ 62; rw [← hdx.2.1]; exact hdx.2.2.2.1,
    hEnn, hEb, ?_, eNum, ed, eErr⟩
  rw [Rat.intCast_add, hE_eq]; exact ratAbs_add_le _ _

private theorem evalEdgeY_f64_spec {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (e : TriEdgeI64) (x yAbove : Int64)
    (hL : ValidI64 e.vL) (hR : ValidI64 e.vR) (hT : ValidI64 e.vT)
    (hle : e.vL.x.toInt ≤ e.vR.x.toInt) (hx : ValidCoord x.toInt) (hy : ValidCoord yAbove.toInt) :
    let f := evalEdgeYF64 rn e x yAbove; let N := edgeYNum e x yAbove
    let D := edgeYDen e; let E := edgeYErr e x yAbove
    0 ≤ D ∧ D < 2 ^ 62 ∧ 0 ≤ E ∧ E.natAbs < 2 ^ 125 ∧ ratAbs (N : Rat) ≤ (E : Rat) ∧
    ratAbs (f.1 - (N : Rat)) ≤ 25 * f64Eps * (E : Rat) ∧
    ratAbs (f.2.1 - (D : Rat)) ≤ 2 * f64Eps * (D : Rat) ∧
    ratAbs (f.2.2 - (E : Rat)) ≤ 12 * f64Eps * (E : Rat) := by
  dsimp only; unfold evalEdgeYF64 edgeYNum edgeYDen edgeYErr; dsimp only
  rw [edge_dx_beq_zero e hL hR]
  by_cases hz : (e.vR.x.toInt - e.vL.x.toInt == 0) = true
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz, ite_eq_left hz]
    unfold edgeYNum; dsimp only; rw [ite_eq_left hz]; exact evalEdgeY_f64_vert hrn e yAbove hT hy
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]
    exact evalEdgeY_f64_nonvert hrn e x yAbove hL hR hle hx hy

private theorem compareEdgeY_f64_filter_sound {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    {n1d d1d e1m n2d d2d e2m : Rat} {N1 D1 E1 N2 D2 E2 : Int}
    (h1 : 0 ≤ D1 ∧ D1 < 2 ^ 62 ∧ 0 ≤ E1 ∧ E1.natAbs < 2 ^ 125 ∧ ratAbs (N1 : Rat) ≤ (E1 : Rat) ∧
      ratAbs (n1d - (N1 : Rat)) ≤ 25 * f64Eps * (E1 : Rat) ∧
      ratAbs (d1d - (D1 : Rat)) ≤ 2 * f64Eps * (D1 : Rat) ∧
      ratAbs (e1m - (E1 : Rat)) ≤ 12 * f64Eps * (E1 : Rat))
    (h2 : 0 ≤ D2 ∧ D2 < 2 ^ 62 ∧ 0 ≤ E2 ∧ E2.natAbs < 2 ^ 125 ∧ ratAbs (N2 : Rat) ≤ (E2 : Rat) ∧
      ratAbs (n2d - (N2 : Rat)) ≤ 25 * f64Eps * (E2 : Rat) ∧
      ratAbs (d2d - (D2 : Rat)) ≤ 2 * f64Eps * (D2 : Rat) ∧
      ratAbs (e2m - (E2 : Rat)) ≤ 12 * f64Eps * (E2 : Rat))
    (hfilt : ratAbs (fsub64 rn (fmul64 rn n1d d2d) (fmul64 rn n2d d1d)) >
      fmul64 rn (fadd64 rn (fmul64 rn e1m d2d) (fmul64 rn e2m d1d)) (f64Tol1e11 rn)) :
    (if fmul64 rn n1d d2d < fmul64 rn n2d d1d then (-1 : Int) else 1) =
      triSign (N1 * D2 - N2 * D1) := by
  have hD1nn := h1.1; have hD1B := h1.2.1; have hE1nn := h1.2.2.1; have hE1B := h1.2.2.2.1
  have hN1le := h1.2.2.2.2.1; have en1 := h1.2.2.2.2.2.1
  have ed1 := h1.2.2.2.2.2.2.1; have ee1 := h1.2.2.2.2.2.2.2
  have hD2nn := h2.1; have hD2B := h2.2.1; have hE2nn := h2.2.2.1; have hE2B := h2.2.2.2.1
  have hN2le := h2.2.2.2.2.1; have en2 := h2.2.2.2.2.2.1
  have ed2 := h2.2.2.2.2.2.2.1; have ee2 := h2.2.2.2.2.2.2.2
  let P1 : Int := E1 * D2; let P2 : Int := E2 * D1; let Ptot : Int := P1 + P2
  have hP1nn : 0 ≤ P1 := Int.mul_nonneg hE1nn hD2nn
  have hP2nn : 0 ≤ P2 := Int.mul_nonneg hE2nn hD1nn
  have hPtotnn : 0 ≤ Ptot := Int.add_nonneg hP1nn hP2nn
  have hP1b := ta_int_natAbs_mul_lt_pow hE1B
    (Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hD2nn]; exact hD2B))
  have hP2b := ta_int_natAbs_mul_lt_pow hE2B
    (Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hD1nn]; exact hD1B))
  have hPtotb := ta_int_natAbs_add_lt_pow hP1b hP2b
  have eP1 := fmul64_int_eps hrn (ca := 12) (cb := 2)
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hE1nn)]; exact ee1)
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD2nn)]; exact ed2)
    (d_true rfl) (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hP1b (d_true rfl)))
    (cOut := 20) (d_true rfl)
  have eP2 := fmul64_int_eps hrn (ca := 12) (cb := 2)
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hE2nn)]; exact ee2)
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD1nn)]; exact ed1)
    (d_true rfl) (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hP2b (d_true rfl)))
    (cOut := 20) (d_true rfl)
  rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hP1nn)] at eP1
  rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hP2nn)] at eP2
  have ePerm := fadd64_nonneg_eps hrn hP1nn hP2nn eP1 eP2 (d_true rfl)
    (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) (cOut := 50) (d_true rfl)
  have ef1 := fmul64_scale_err hrn (ra := 25) (rb := 2) hE1nn hD2nn
    (Nat.le_of_lt (ta_nat_lt_pow_mono hP1b (d_true rfl))) hN1le
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD2nn)]; exact Rat.le_refl)
    en1 ed2 (d_true rfl) (d_true rfl) (rOut := 40) (d_true rfl)
  have ef2 := fmul64_scale_err hrn (ra := 25) (rb := 2) hE2nn hD1nn
    (Nat.le_of_lt (ta_nat_lt_pow_mono hP2b (d_true rfl))) hN2le
    (by rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD1nn)]; exact Rat.le_refl)
    en2 ed1 (d_true rfl) (d_true rfl) (rOut := 40) (d_true rfl)
  have hP1_le : P1 ≤ Ptot := by simpa only [Int.add_zero] using Int.add_le_add_left hP2nn P1
  have hP2_le : P2 ≤ Ptot := by simpa only [Int.zero_add] using Int.add_le_add_right hP1nn P2
  have ediff := fsub64_scale_eps hrn hPtotnn
    (Rat.le_trans ef1 (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hP1_le) f64Eps_mul_nonneg))
    (Rat.le_trans ef2 (rat_mul_le_mul_of_nonneg_left (rat_intCast_le hP2_le) f64Eps_mul_nonneg))
    (by
      have hA : ratAbs ((N1 * D2 : Int) : Rat) ≤ (P1 : Rat) := by
        rw [Rat.intCast_mul, ratAbs_mul, ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD2nn)]
        have h := rat_mul_le_mul_of_nonneg_right hN1le (Rat.intCast_nonneg.mpr hD2nn)
        rwa [← Rat.intCast_mul] at h
      have hB : ratAbs ((N2 * D1 : Int) : Rat) ≤ (P2 : Rat) := by
        rw [Rat.intCast_mul, ratAbs_mul, ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hD1nn)]
        have h := rat_mul_le_mul_of_nonneg_right hN2le (Rat.intCast_nonneg.mpr hD1nn)
        rwa [← Rat.intCast_mul] at h
      rw [show (Ptot : Rat) = (P1 : Rat) + (P2 : Rat) from Rat.intCast_add P1 P2]
      exact rat_add_le_add hA hB)
    (d_true rfl) (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) (cOut := 100) (d_true rfl)
  have hft := filter_thresh_gt_err hrn hPtotnn
    (Nat.le_of_lt (ta_nat_lt_pow_mono hPtotb (d_true rfl))) ePerm ediff (d_true rfl) hfilt
  have hne := hft.1; have hpos := hft.2.1; have hneg := hft.2.2
  have hf_lt_iff : fmul64 rn n1d d2d < fmul64 rn n2d d1d ↔
      fsub64 rn (fmul64 rn n1d d2d) (fmul64 rn n2d d1d) < 0 := by
    unfold fsub64 at hpos hneg ⊢; constructor
    · intro hlt
      have hle : rn (fmul64 rn n1d d2d - fmul64 rn n2d d1d) ≤ 0 := by
        have h := hrn.mono _ 0 (Rat.le_of_lt (r_sub_neg_of_lt hlt)); rwa [hrn.zero_eq] at h
      have hnz : rn (fmul64 rn n1d d2d - fmul64 rn n2d d1d) ≠ 0 := fun e => by
        rw [e] at hpos hneg
        cases Int.lt_trichotomy (N1 * D2 - N2 * D1) 0 with
        | inl hn => exact Rat.lt_irrefl (hneg.mpr hn)
        | inr h => exact h.elim hne (fun hp => Rat.lt_irrefl (hpos.mpr hp))
      exact Rat.lt_of_le_of_ne hle hnz
    · intro hlt
      by_cases hge : fmul64 rn n2d d1d ≤ fmul64 rn n1d d2d
      · have h := hrn.mono 0 _ ((Rat.le_iff_sub_nonneg _ _).mp hge)
        rw [hrn.zero_eq] at h; exact absurd hlt (Rat.not_lt.mpr h)
      · exact Rat.not_le.mp hge
  by_cases hlt : fmul64 rn n1d d2d < fmul64 rn n2d d1d
  · rw [ite_eq_left hlt]; exact (ta_triSign_neg_iff.mpr (hneg.mp (hf_lt_iff.mp hlt))).symm
  · rw [ite_eq_right hlt]
    have hgt : fsub64 rn (fmul64 rn n1d d2d) (fmul64 rn n2d d1d) > 0 := by
      cases Int.lt_trichotomy (N1 * D2 - N2 * D1) 0 with
      | inl hn => exact absurd (hneg.mpr hn) (mt hf_lt_iff.mpr hlt)
      | inr h => exact h.elim (fun hz => absurd hz hne) hpos.mpr
    exact (ta_triSign_pos_iff.mpr (hpos.mp hgt)).symm

private theorem compareEdgeYAtX_eq_triSign (e1 e2 : TriEdgeI64) (x yAbove : Int64) :
    compareEdgeYAtX e1.toTriEdge e2.toTriEdge x.toInt yAbove.toInt =
      triSign (edgeYNum e1 x yAbove * edgeYDen e2 - edgeYNum e2 x yAbove * edgeYDen e1) := by
  unfold compareEdgeYAtX edgeYNum edgeYDen TriEdgeI64.toTriEdge PointI64.toPoint64; dsimp only
  by_cases c1 : (e1.vR.x.toInt - e1.vL.x.toInt == 0) = true <;>
  by_cases c2 : (e2.vR.x.toInt - e2.vL.x.toInt == 0) = true
  · rw [ite_eq_left c1, ite_eq_left c1, ite_eq_left c1,
      ite_eq_left c2, ite_eq_left c2, ite_eq_left c2]
  · rw [ite_eq_left c1, ite_eq_left c1, ite_eq_left c1,
      ite_eq_right c2, ite_eq_right c2, ite_eq_right c2]
  · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right c1,
      ite_eq_left c2, ite_eq_left c2, ite_eq_left c2]
  · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right c1,
      ite_eq_right c2, ite_eq_right c2, ite_eq_right c2]

private theorem compareEdgeYAtXBigInt256_exact (e1 e2 : TriEdgeI64) (x yAbove : Int64)
    (h1L : ValidI64 e1.vL) (h1R : ValidI64 e1.vR) (h1T : ValidI64 e1.vT)
    (h2L : ValidI64 e2.vL) (h2R : ValidI64 e2.vR) (h2T : ValidI64 e2.vT)
    (hx : ValidCoord x.toInt) (hy : ValidCoord yAbove.toInt) :
    compareEdgeYAtXBigInt256 e1 e2 x yAbove =
      triSign (edgeYNum e1 x yAbove * edgeYDen e2 - edgeYNum e2 x yAbove * edgeYDen e1) := by
  have h1 := evalEdgeY_b256_spec e1 x yAbove h1L h1R h1T hx hy
  have h2 := evalEdgeY_b256_spec e2 x yAbove h2L h2R h2T hx hy
  let bn1 := (evalEdgeYBigInt256 e1 x yAbove).1; let bd1 := (evalEdgeYBigInt256 e1 x yAbove).2
  let bn2 := (evalEdgeYBigInt256 e2 x yAbove).1; let bd2 := (evalEdgeYBigInt256 e2 x yAbove).2
  have hmk : compareEdgeYAtXBigInt256 e1 e2 x yAbove =
      (BigInt256.sub (BigInt256.mul bn1 bd2) (BigInt256.mul bn2 bd1)).sign := rfl; rw [hmk]
  have hp1 := ta_nat_mul_lt_pow h1.2.2.1 h2.2.2.2; have hp2 := ta_nat_mul_lt_pow h2.2.2.1 h1.2.2.2
  have hm1 := ta_bigInt256_mul_exact bn1 bd2 (ta_nat_lt_pow_mono hp1 (d_true rfl))
  have hm2 := ta_bigInt256_mul_exact bn2 bd1 (ta_nat_lt_pow_mono hp2 (d_true rfl))
  have hsub := ta_bigInt256_sub_exact (BigInt256.mul bn1 bd2) (BigInt256.mul bn2 bd1)
    (ta_nat_lt_pow_mono (ta_int_natAbs_sub_lt_pow
      (by rw [hm1, Int.natAbs_mul, ta_bigInt256_toInt_natAbs, ta_bigInt256_toInt_natAbs]; exact hp1)
      (by
        rw [hm2, Int.natAbs_mul, ta_bigInt256_toInt_natAbs, ta_bigInt256_toInt_natAbs]; exact hp2))
      (d_true rfl))
  rw [ta_bigInt256_sign_eq_triSign, hsub, hm1, hm2, h1.1, h1.2.1, h2.1, h2.2.1]

public section

/--
  **TRACK B THEOREM 3 (`compareEdgeYAtXAdaptive` Exactness Across `±MAX_COORD`)**:
  For ANY binary64 rounding `rn` satisfying `IsIEEE64Rounding rn`, ALL `ValidI64` edges `e1, e2`
  with `e1.vL.x ≤ e1.vR.x` and `e2.vL.x ≤ e2.vR.x`, and ALL `ValidCoord x, yAbove`:
  (i) Zero `Int64` subtraction overflow occurs,
  (ii) Zero `BigInt256` overflow occurs (`|n1*d2 - n2*d1| < 2^188 < 2^256`), and
  (iii) `compareEdgeYAtXAdaptive rn e1 e2 x yAbove =`
        `compareEdgeYAtX e1.toTriEdge e2.toTriEdge x.toInt yAbove.toInt` UNCONDITIONALLY.
-/
theorem compareEdgeYAtXAdaptive_exact_across_maxCoord
    (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (e1 e2 : TriEdgeI64) (x yAbove : Int64)
    (h1L : ValidI64 e1.vL) (h1R : ValidI64 e1.vR) (h1T : ValidI64 e1.vT)
    (h2L : ValidI64 e2.vL) (h2R : ValidI64 e2.vR) (h2T : ValidI64 e2.vT)
    (hle1 : e1.vL.x.toInt ≤ e1.vR.x.toInt) (hle2 : e2.vL.x.toInt ≤ e2.vR.x.toInt)
    (hx : ValidCoord x.toInt) (hy : ValidCoord yAbove.toInt) :
    noInt64SubOverflow e1.vR.x e1.vL.x ∧ noInt64SubOverflow e2.vR.x e2.vL.x ∧
    compareEdgeYAtXAdaptive rn e1 e2 x yAbove =
      compareEdgeYAtX e1.toTriEdge e2.toTriEdge x.toInt yAbove.toInt := by
  refine ⟨(ta_validCoord_int64_sub h1R.1 h1L.1).1, (ta_validCoord_int64_sub h2R.1 h2L.1).1, ?_⟩
  rw [compareEdgeYAtX_eq_triSign]
  let f1r := evalEdgeYF64 rn e1 x yAbove; let f2r := evalEdgeYF64 rn e2 x yAbove
  let f1 := fmul64 rn f1r.1 f2r.2.1; let f2 := fmul64 rn f2r.1 f1r.2.1
  let errSum := fadd64 rn (fmul64 rn f1r.2.2 f2r.2.1) (fmul64 rn f2r.2.2 f1r.2.1)
  have hmk : compareEdgeYAtXAdaptive rn e1 e2 x yAbove =
      if ratAbs (fsub64 rn f1 f2) > fmul64 rn errSum (f64Tol1e11 rn) then
        if f1 < f2 then -1 else 1
      else compareEdgeYAtXBigInt256 e1 e2 x yAbove := rfl
  rw [hmk]
  by_cases hfilt : ratAbs (fsub64 rn f1 f2) > fmul64 rn errSum (f64Tol1e11 rn)
  · rw [ite_eq_left hfilt]
    exact compareEdgeY_f64_filter_sound hrn
      (evalEdgeY_f64_spec hrn e1 x yAbove h1L h1R h1T hle1 hx hy)
      (evalEdgeY_f64_spec hrn e2 x yAbove h2L h2R h2T hle2 hx hy) hfilt
  · rw [ite_eq_right hfilt]
    exact compareEdgeYAtXBigInt256_exact e1 e2 x yAbove h1L h1R h1T h2L h2R h2T hx hy

end

end LeanQbe.T.Examples.Clipper2.Proofs
