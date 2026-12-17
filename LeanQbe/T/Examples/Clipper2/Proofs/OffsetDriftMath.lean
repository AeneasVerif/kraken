/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Offset
public import LeanQbe.T.Examples.Clipper2.Ref.OffsetDrift
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.OffsetArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetDriftMath: Machine-checked multi-step
  IEEE-754 binary64 rotation drift and full-arc `Point64` radius envelope proofs for
  `ClipperOffset::DoRound` (`LeanQbe.T.Examples.Clipper2.Ref.OffsetDrift`).

  Closes the cumulative `DoRound` iterative rotation drift gap by exploiting exact
  orthogonality of `R(c_ex, s_ex)` so per-step rounding and trigonometric errors
  accumulate linearly in `k` (not exponentially `2^k`), covering the entire legal C++
  `DoRound` step range (`0 ≤ steps ≤ INT_MAX`) and up to `k = 10^13` arc steps.

  Pure Lean 4 (`Init` only), complete machine-checked proofs, `<= std3` axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat`, `VecQ`, & IEEE-754 Binary64 Micro-Kit -/

private theorem od_int_add {a b c : Int} (h : a + b = c) : (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.intCast_add, h]

private theorem od_int_mul {a b c : Int} (h : a * b = c) : (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.intCast_mul, h]

private theorem od_sub_add (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem od_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

private theorem od_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem od_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]

private theorem od_mul4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b, Rat.mul_comm b (c * d), Rat.mul_assoc c d b, Rat.mul_comm d b,
    ← Rat.mul_assoc a c]

private theorem od_two_mul (a : Rat) : 2 * a = a + a := by
  rw [show (2 : Rat) = 1 + 1 from (od_int_add (a := 1) (b := 1) (c := 2) rfl).symm,
    Rat.add_mul, Rat.one_mul]

private theorem od_div_one (a : Rat) : a / 1 = a := by
  have hm := Rat.mul_inv_cancel (1 : Rat) (by decide)
  rw [Rat.one_mul] at hm
  rw [Rat.div_def, hm, Rat.mul_one]

private theorem od_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

private theorem od_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, od_div_cancel hb]

private theorem od_mul_div_cancel_r {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]

private theorem od_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem od_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, od_mul4, Rat.mul_comm b⁻¹ d⁻¹]

private theorem od_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem od_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Rat.div_def a b ▸ Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem od_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.div_def a b ▸ Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem od_div_le_right {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))

private theorem od_div_le_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc := rat_lt_of_lt_of_le hb hbc
  have h1 := rat_mul_le_mul_of_nonneg_right hbc (od_div_nonneg ha hc)
  rw [od_mul_div_cancel (rat_ne_zero_of_pos hc)] at h1
  have h2 := od_div_le_right h1 hb
  rwa [Rat.mul_comm b (a / c), od_mul_div_cancel_r (rat_ne_zero_of_pos hb)] at h2

private theorem od_frac_mul {a b c d p q : Int} (hp : a * c = p) (hq : b * d = q) :
    (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (p : Rat) / (q : Rat) := by
  rw [od_div_mul_div, od_int_mul hp, od_int_mul hq]

private theorem od_int_add_frac {n a b s : Int} (hb : b ≠ 0) (hs : n * b + a = s) :
    (n : Rat) + (a : Rat) / (b : Rat) = (s : Rat) / (b : Rat) := by
  have hbQ : (b : Rat) ≠ 0 := fun h => hb (Rat.intCast_inj.mp h)
  rw [← od_mul_div_cancel_r (a := (n : Rat)) hbQ, ← od_add_div, ← Rat.intCast_mul,
    ← Rat.intCast_add, hs]

private theorem od_sq_add (a b : Rat) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, Rat.add_assoc (a * a),
    ← Rat.add_assoc (a * b) (a * b), ← od_two_mul (a * b), ← Rat.add_assoc]

private theorem od_sq_sub (a b : Rat) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Rat.sub_eq_add_neg, od_sq_add, Rat.mul_neg a b, Rat.mul_neg 2, Rat.neg_mul b (-b),
    Rat.mul_neg b b, Rat.neg_neg, ← Rat.sub_eq_add_neg]

private theorem od_sq_diff (a b : Rat) : a * a - b * b = (a - b) * (a + b) := by
  rw [od_sub_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    Rat.sub_eq_add_neg (a * a + a * b), Rat.neg_add, od_add4,
    Rat.add_assoc (a * a), ← Rat.add_assoc (-(a * b)) (a * b), Rat.neg_add_cancel,
    Rat.zero_add, ← Rat.sub_eq_add_neg]

private theorem od_sq_le_sq {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab ha)
    (rat_mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))

private theorem od_sq_lt_sq {a b : Rat} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hsub : 0 < b - a := (Rat.lt_iff_sub_pos a b).mp hab
  have hadd : 0 < b + a := by
    have hb : 0 < b := rat_lt_of_le_of_lt ha hab
    have hle := rat_add_le_add (Rat.le_refl (a := b)) ha
    rw [Rat.add_zero] at hle
    exact rat_lt_of_lt_of_le hb hle
  rw [Rat.lt_iff_sub_pos, od_sq_diff]
  exact Rat.mul_pos hsub hadd

private theorem od_le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hgt : b < a
  · exact absurd h (Rat.not_le.mpr (od_sq_lt_sq hb hgt))
  · exact Rat.not_lt.mp hgt

private theorem od_abs_sq (q : Rat) : ratAbs q * ratAbs q = q * q := by
  unfold ratAbs
  by_cases h : q < 0
  · rw [ite_eq_left h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · rw [ite_eq_right h]

private theorem od_abs_le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    ratAbs a ≤ b :=
  od_le_of_sq_le hb (od_abs_sq a ▸ h)

private theorem od_abs_sub_le (a b : Rat) : ratAbs (a - b) ≤ ratAbs a + ratAbs b := by
  rw [Rat.sub_eq_add_neg]
  exact Rat.le_trans (ratAbs_add_le a (-b)) (by rw [ratAbs_neg]; exact Rat.le_refl)

private theorem od_abs_tri (a b c : Rat) :
    ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have he : a - c = (a - b) + (b - c) := by
    simp only [Rat.sub_eq_add_neg]
    rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]
  rw [he]
  exact ratAbs_add_le (a - b) (b - c)

private theorem od_le_max_l (a b : Rat) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

private theorem od_le_max_r (a b : Rat) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Rat.le_refl
  · rw [ite_eq_right h]; exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem od_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact hb
  · rw [ite_eq_right h]; exact ha

private theorem od_add_le_eq {a b c d s : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hs : b + d = s) :
    a + c ≤ s :=
  hs ▸ rat_add_le_add h1 h2

private theorem od_add_lt_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  have h1' : a + c < b + c := by
    rw [Rat.lt_iff_sub_pos] at h1 ⊢
    have he : b + c - (a + c) = b - a := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [od_add4, Rat.add_neg_cancel, Rat.add_zero]
    rwa [he]
  exact rat_lt_of_lt_of_le h1' (rat_add_le_add Rat.le_refl h2)

private theorem od_two_mul_pow2 (n : Nat) :
    2 * ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  have h : 2 * 2^n = 2^(n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul, h]

private theorem od_pow2_add_same (n : Nat) :
    ((2^n : Nat) : Rat) + ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  rw [← od_two_mul, od_two_mul_pow2]

private theorem od_two_mul_inv_pow2 (m n : Nat) (hmn : n = m + 1) :
    2 * ((1 : Rat) / ((2^n : Nat) : Rat)) = (1 : Rat) / ((2^m : Nat) : Rat) := by
  subst hmn
  rw [← od_two_mul_pow2 m, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.one_mul,
    Rat.mul_comm ((2^m : Nat) : Rat)⁻¹ (2 : Rat)⁻¹, ← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (by decide), Rat.one_mul]

private theorem od_f64Eps_nn : 0 ≤ f64Eps :=
  Rat.le_of_lt (od_div_pos (by decide) (rat_pow2_pos 53))

private theorem od_f64Sub_nn : 0 ≤ f64SubnormalHalfUlp :=
  od_div_nonneg (by decide) (rat_pow2_pos 1075)

private theorem od_f64Eps_le_inv1000 : f64Eps ≤ (1 : Rat) / 1000 := by
  unfold f64Eps
  have h1000 : (1000 : Rat) ≤ ((2^53 : Nat) : Rat) :=
    Rat.le_trans (rat_natCast_le (by decide : 1000 ≤ 2^10)) (rat_pow2_le (by decide))
  exact od_div_le_left (by decide) (by decide) h1000

private theorem od_f64Eps_le_one : f64Eps ≤ 1 := by
  have h := rat_inv_pow2_le (show 0 ≤ 53 by decide)
  rwa [show ((2^0 : Nat) : Rat) = 1 from rfl, od_div_one] at h

private theorem od_f64Sub_le_eps : f64SubnormalHalfUlp ≤ f64Eps :=
  rat_inv_pow2_le (a := 53) (b := 1075) (by decide)

private theorem od_four_f64Sub_le_eps : 4 * f64SubnormalHalfUlp ≤ f64Eps := by
  have h1 : 4 * f64SubnormalHalfUlp = 2 * (2 * f64SubnormalHalfUlp) := by
    rw [← Rat.mul_assoc, show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm]
  rw [h1]
  unfold f64SubnormalHalfUlp f64Eps
  rw [od_two_mul_inv_pow2 1074 1075 rfl, od_two_mul_inv_pow2 1073 1074 rfl]
  exact rat_inv_pow2_le (a := 53) (b := 1073) (by decide)

private theorem od_pow2_120_le_f64Max : ((2^120 : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite
  have h1 : (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) := rat_natCast_le (by decide)
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rat_pow2_pos 971))
  rw [Rat.one_mul] at h2
  exact Rat.le_trans (rat_pow2_le (by decide)) h2

private theorem od_rn_abs_le {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {q : Rat}
    (hb : ratAbs q ≤ f64MaxFinite) :
    ratAbs (rn q) ≤ (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
  have h1 := Rat.le_trans (od_sub_add (rn q) q ▸ ratAbs_add_le (rn q - q) q)
    (rat_add_le_add (hrn.err_bound q hb) (Rat.le_refl : ratAbs q ≤ ratAbs q))
  have hR : f64Eps * ratAbs q + f64SubnormalHalfUlp + ratAbs q =
      (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
    rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc,
      Rat.add_comm (f64Eps * _), Rat.add_mul, Rat.one_mul]
  rwa [hR] at h1

/-! ## 1. Pure `Rat` Euclidean `VecQ` Identities & Zero-`sqrt` Triangle Inequalities -/

private theorem od_rot_normSq_id (x y c s : Rat) :
    (x * c - y * s) * (x * c - y * s) + (x * s + y * c) * (x * s + y * c) =
      (x * x + y * y) * (c * c + s * s) := by
  rw [od_sq_sub, od_sq_add, od_mul4 x c x c, od_mul4 y s y s, od_mul4 x s x s, od_mul4 y c y c]
  have hmid : (x * c) * (y * s) = (x * s) * (y * c) := by
    rw [od_mul4 x c y s, od_mul4 x s y c, Rat.mul_comm c s]
  rw [hmid]
  have hcancel : (x * x * (c * c) - 2 * (x * s * (y * c)) + y * y * (s * s)) +
      (x * x * (s * s) + 2 * (x * s * (y * c)) + y * y * (c * c)) =
      (x * x * (c * c) + x * x * (s * s)) + (y * y * (c * c) + y * y * (s * s)) := by
    rw [od_add4 (x * x * (c * c) - 2 * (x * s * (y * c))) (y * y * (s * s)),
      Rat.sub_eq_add_neg (x * x * (c * c)),
      od_add4 (x * x * (c * c)) (-(2 * (x * s * (y * c)))) (x * x * (s * s)),
      Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm (y * y * (s * s))]
  rw [hcancel, ← Rat.mul_add, ← Rat.mul_add, ← Rat.add_mul]

private theorem od_cauchy_schwarz_id (ax ay bx by_ : Rat) :
    (ax * bx + ay * by_) * (ax * bx + ay * by_) +
      (ax * by_ - ay * bx) * (ax * by_ - ay * bx) =
      (ax * ax + ay * ay) * (bx * bx + by_ * by_) := by
  have h := od_rot_normSq_id ax ay by_ bx
  rw [Rat.add_comm, Rat.add_comm (by_ * by_)] at h
  exact h

private theorem vecQ_normSq_nonneg (a : VecQ) : 0 ≤ a.normSq :=
  Rat.add_nonneg (rat_sq_nonneg a.x) (rat_sq_nonneg a.y)

private theorem vecQ_normSq_add (a b : VecQ) :
    (a.add b).normSq = a.normSq + 2 * a.dot b + b.normSq := by
  unfold VecQ.add VecQ.normSq VecQ.dot
  dsimp only
  rw [od_sq_add, od_sq_add, od_add4 (a.x * a.x + 2 * (a.x * b.x)) (b.x * b.x),
    od_add4 (a.x * a.x) (2 * (a.x * b.x)) (a.y * a.y) (2 * (a.y * b.y)), ← Rat.mul_add]

private theorem vecQ_sub_normSq_symm (a b : VecQ) : (a.sub b).normSq = (b.sub a).normSq := by
  unfold VecQ.sub VecQ.normSq
  dsimp only
  have h : ∀ p q : Rat, (p - q) * (p - q) = (q - p) * (q - p) := fun p q => by
    rw [← Rat.neg_sub q p, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [h a.x b.x, h a.y b.y]

private theorem vecQ_add_sub_cancel (a b : VecQ) : (a.add (b.sub a)) = b := by
  cases a; cases b
  unfold VecQ.add VecQ.sub
  dsimp only
  rw [Rat.add_comm, od_sub_add, Rat.add_comm, od_sub_add]

private theorem vecQ_dot_le_of_normSq {a b : VecQ} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) :
    a.dot b ≤ A * B := by
  apply od_le_of_sq_le (Rat.mul_nonneg hA hB)
  have hcs : a.dot b * a.dot b ≤ a.normSq * b.normSq := by
    have hid := od_cauchy_schwarz_id a.x a.y b.x b.y
    have hnn := rat_sq_nonneg (a.x * b.y - a.y * b.x)
    have h := rat_add_le_add (Rat.le_refl (a := a.dot b * a.dot b)) hnn
    rw [Rat.add_zero] at h
    exact hid ▸ h
  have hmul := Rat.le_trans (rat_mul_le_mul_of_nonneg_right ha (vecQ_normSq_nonneg b))
    (rat_mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hA hA))
  rw [od_mul4 A A B B] at hmul
  exact Rat.le_trans hcs hmul

private theorem vecQ_add_normSq_le {a b : VecQ} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) :
    (a.add b).normSq ≤ (A + B) * (A + B) := by
  rw [vecQ_normSq_add, od_sq_add]
  have hdot := vecQ_dot_le_of_normSq hA hB ha hb
  exact rat_add_le_add (rat_add_le_add ha
    (rat_mul_le_mul_of_nonneg_left hdot (by decide : (0 : Rat) ≤ 2))) hb

private theorem vecQ_reverse_triangle {v p : VecQ} {Rlo E : Rat}
    (hE0 : 0 ≤ E) (hER : E ≤ Rlo)
    (hv : Rlo * Rlo ≤ v.normSq) (hd : (p.sub v).normSq ≤ E * E) :
    (Rlo - E) * (Rlo - E) ≤ p.normSq := by
  by_cases hlt : p.normSq < (Rlo - E) * (Rlo - E)
  · exfalso
    have hA : 0 ≤ Rlo - E := (Rat.le_iff_sub_nonneg E Rlo).mp hER
    let q := v.sub p
    have hq : q.normSq ≤ E * E := vecQ_sub_normSq_symm v p ▸ hd
    have hdot : p.dot q ≤ (Rlo - E) * E :=
      vecQ_dot_le_of_normSq hA hE0 (Rat.le_of_lt hlt) hq
    have hv_eq : v = p.add q := (vecQ_add_sub_cancel p v).symm
    have hstrict : v.normSq < (Rlo - E + E) * (Rlo - E + E) := by
      rw [hv_eq, vecQ_normSq_add, od_sq_add]
      exact od_add_lt_of_lt_of_le
        (od_add_lt_of_lt_of_le hlt
          (rat_mul_le_mul_of_nonneg_left hdot (by decide : (0 : Rat) ≤ 2))) hq
    rw [od_sub_add] at hstrict
    exact (Rat.not_le.mpr hstrict) hv
  · exact Rat.not_lt.mp hlt

private theorem vecQ_abs_x_le_of_normSq {v : VecQ} {B : Rat}
    (hB : 0 ≤ B) (h : v.normSq ≤ B * B) : ratAbs v.x ≤ B := by
  apply od_abs_le_of_sq_le hB
  have hx : v.x * v.x ≤ v.normSq := by
    unfold VecQ.normSq
    have := rat_add_le_add (Rat.le_refl (a := v.x * v.x)) (rat_sq_nonneg v.y)
    rwa [Rat.add_zero] at this
  exact Rat.le_trans hx h

private theorem vecQ_abs_y_le_of_normSq {v : VecQ} {B : Rat}
    (hB : 0 ≤ B) (h : v.normSq ≤ B * B) : ratAbs v.y ≤ B := by
  apply od_abs_le_of_sq_le hB
  have hy : v.y * v.y ≤ v.normSq := by
    unfold VecQ.normSq
    have := rat_add_le_add (rat_sq_nonneg v.x) (Rat.le_refl (a := v.y * v.y))
    rwa [Rat.zero_add] at this
  exact Rat.le_trans hy h

/-! ## 2. Exact Rotation Algebra & Single-Step IEEE-754 Error Core -/

private theorem rotExactVec_normSq (c s : Rat) (hunit : c * c + s * s = 1) (v : VecQ) :
    (rotExactVec c s v).normSq = v.normSq := by
  unfold rotExactVec VecQ.normSq
  dsimp only
  rw [od_rot_normSq_id, hunit, Rat.mul_one]

private theorem rotExactVec_sub (c s : Rat) (u v : VecQ) :
    (rotExactVec c s u).sub (rotExactVec c s v) = rotExactVec c s (u.sub v) := by
  unfold rotExactVec VecQ.sub
  dsimp only
  congr 1
  · rw [od_sub_mul, od_sub_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    exact od_add4 ..
  · rw [od_sub_mul, od_sub_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    exact od_add4 ..

private theorem rotExactIter_sub (c s : Rat) (k : Nat) (u v : VecQ) :
    (rotExactIter c s k u).sub (rotExactIter c s k v) = rotExactIter c s k (u.sub v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rotExactIter
    rw [rotExactVec_sub, ih]

private theorem unit_comp_abs_le_one {c s : Rat} (hunit : c * c + s * s = 1) :
    ratAbs c ≤ 1 ∧ ratAbs s ≤ 1 := by
  have hc2 : c * c ≤ 1 * 1 := by
    rw [Rat.one_mul, ← hunit]
    have := rat_add_le_add (Rat.le_refl (a := c * c)) (rat_sq_nonneg s)
    rwa [Rat.add_zero] at this
  have hs2 : s * s ≤ 1 * 1 := by
    rw [Rat.one_mul, ← hunit]
    have := rat_add_le_add (rat_sq_nonneg c) (Rat.le_refl (a := s * s))
    rwa [Rat.zero_add] at this
  exact ⟨od_abs_le_of_sq_le (by decide) hc2, od_abs_le_of_sq_le (by decide) hs2⟩

private theorem od_dot2_comb_id (u M s : Rat) :
    u * (2 * ((1 + u) * M + s)) + s + (2 * u * M + 2 * s) =
      (4 + 2 * u) * u * M + (3 + 2 * u) * s := by
  rw [Rat.mul_add 2, Rat.mul_add u, Rat.add_assoc (u * (2 * ((1 + u) * M))),
    od_add4 (u * (2 * ((1 + u) * M))) (u * (2 * s) + s) (2 * u * M) (2 * s)]
  congr 1
  · rw [← Rat.mul_assoc u 2, Rat.mul_comm u 2, ← Rat.mul_assoc (2 * u) (1 + u) M,
      Rat.mul_add (2 * u) 1 u, Rat.mul_one, Rat.add_mul (2 * u) (2 * u * u) M,
      Rat.add_assoc (2 * u * M), Rat.add_comm (2 * u * u * M), ← Rat.add_assoc,
      ← Rat.add_mul (2 * u) (2 * u) M, ← Rat.add_mul (2 : Rat) 2 u,
      show (2 : Rat) + 2 = 4 from (Rat.intCast_add 2 2).symm,
      ← Rat.add_mul (4 * u) (2 * u * u) M, ← Rat.add_mul 4 (2 * u) u]
  · rw [Rat.add_assoc (u * (2 * s)) s (2 * s), ← Rat.mul_assoc u 2 s, Rat.mul_comm u 2,
      Rat.add_comm (2 * u * s)]
    have h3 : s + 2 * s = 3 * s := by
      conv => lhs; arg 1; rw [← Rat.one_mul s]
      rw [← Rat.add_mul, show (1 : Rat) + 2 = 3 from (Rat.intCast_add 1 2).symm]
    rw [h3, ← Rat.add_mul]

private theorem od_dot2_f64_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (a b d e B : Rat) (sgn : Bool)
    (hB0 : 0 ≤ B) (hBhi : B ≤ ((2^52 : Nat) : Rat))
    (ha : ratAbs a ≤ B) (hb : ratAbs b ≤ (17 : Rat) / 16)
    (hd : ratAbs d ≤ B) (he : ratAbs e ≤ (17 : Rat) / 16) :
    ratAbs ((if sgn then fadd64 rn (fmul64 rn a b) (fmul64 rn d e)
             else fsub64 rn (fmul64 rn a b) (fmul64 rn d e)) -
            (if sgn then a * b + d * e else a * b - d * e)) ≤
      5 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
  let M : Rat := (17 : Rat) / 16 * B
  have h17_nn : (0 : Rat) ≤ (17 : Rat) / 16 := rat_div_nonneg (by decide) (by decide)
  have h17_le2 : (17 : Rat) / 16 ≤ 2 :=
    rat_div_le_int (a := 17) (b := 16) (c := 2) (by decide) (by decide)
  have hM_nn : 0 ≤ M := Rat.mul_nonneg h17_nn hB0
  have hM_le53 : M ≤ ((2^53 : Nat) : Rat) := by
    have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h17_le2 hB0)
      (rat_mul_le_mul_of_nonneg_left hBhi (by decide : (0 : Rat) ≤ 2))
    exact od_two_mul_pow2 52 ▸ h1
  have hM_max : M ≤ f64MaxFinite :=
    Rat.le_trans hM_le53 (Rat.le_trans (rat_pow2_le (by decide)) od_pow2_120_le_f64Max)
  have hab : ratAbs (a * b) ≤ M := by
    rw [ratAbs_mul]
    have h := Rat.le_trans (rat_mul_le_mul_of_nonneg_right ha (ratAbs_nonneg b))
      (rat_mul_le_mul_of_nonneg_left hb hB0)
    rwa [Rat.mul_comm B] at h
  have hde : ratAbs (d * e) ≤ M := by
    rw [ratAbs_mul]
    have h := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hd (ratAbs_nonneg e))
      (rat_mul_le_mul_of_nonneg_left he hB0)
    rwa [Rat.mul_comm B] at h
  let p1 := fmul64 rn a b
  let p2 := fmul64 rn d e
  have hp1_err : ratAbs (p1 - a * b) ≤ f64Eps * M + f64SubnormalHalfUlp :=
    Rat.le_trans (hrn.err_bound (a * b) (Rat.le_trans hab hM_max))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hab od_f64Eps_nn) Rat.le_refl)
  have hp2_err : ratAbs (p2 - d * e) ≤ f64Eps * M + f64SubnormalHalfUlp :=
    Rat.le_trans (hrn.err_bound (d * e) (Rat.le_trans hde hM_max))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hde od_f64Eps_nn) Rat.le_refl)
  have hp1_abs : ratAbs p1 ≤ (1 + f64Eps) * M + f64SubnormalHalfUlp :=
    Rat.le_trans (od_rn_abs_le hrn (Rat.le_trans hab hM_max))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hab
        (Rat.add_nonneg (by decide) od_f64Eps_nn)) Rat.le_refl)
  have hp2_abs : ratAbs p2 ≤ (1 + f64Eps) * M + f64SubnormalHalfUlp :=
    Rat.le_trans (od_rn_abs_le hrn (Rat.le_trans hde hM_max))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hde
        (Rat.add_nonneg (by decide) od_f64Eps_nn)) Rat.le_refl)
  have hsum_le : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤
      2 * ((1 + f64Eps) * M + f64SubnormalHalfUlp) := by
    have h1 : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤ ratAbs p1 + ratAbs p2 := by
      cases sgn
      · exact od_abs_sub_le p1 p2
      · exact ratAbs_add_le p1 p2
    exact od_two_mul _ ▸ Rat.le_trans h1 (rat_add_le_add hp1_abs hp2_abs)
  have hsum_max : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤ f64MaxFinite := by
    have h1u : 1 + f64Eps ≤ 2 :=
      od_add_le_eq Rat.le_refl od_f64Eps_le_one (od_int_add (a := 1) (b := 1) (c := 2) rfl)
    have h1 := Rat.le_trans hsum_le (rat_mul_le_mul_of_nonneg_left
      (rat_add_le_add (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1u hM_nn)
        (rat_mul_le_mul_of_nonneg_left hM_le53 (by decide : (0 : Rat) ≤ 2)))
        (Rat.le_trans od_f64Sub_le_eps od_f64Eps_le_one)) (by decide : (0 : Rat) ≤ 2))
    have hc : 2 * (2 * ((2^53 : Nat) : Rat) + 1) ≤ ((2^120 : Nat) : Rat) := by
      rw [od_two_mul_pow2 53, Rat.mul_add, od_two_mul_pow2 54, Rat.mul_one]
      exact Rat.le_trans
        (rat_add_le_add (show ((2^(54 + 1) : Nat) : Rat) ≤ ((2^55 : Nat) : Rat) from Rat.le_refl)
          (Rat.natCast_le_natCast.mpr
            (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 1 ≤ 55))))
        (od_pow2_add_same 55 ▸ rat_pow2_le (a := 56) (b := 120) (by decide))
    exact Rat.le_trans h1 (Rat.le_trans hc od_pow2_120_le_f64Max)
  have hdiff : ratAbs ((if sgn then p1 + p2 else p1 - p2) -
      (if sgn then a * b + d * e else a * b - d * e)) ≤
      2 * f64Eps * M + 2 * f64SubnormalHalfUlp := by
    have h1 : ratAbs ((if sgn then p1 + p2 else p1 - p2) -
        (if sgn then a * b + d * e else a * b - d * e)) ≤
        ratAbs (p1 - a * b) + ratAbs (p2 - d * e) := by
      cases sgn
      · have hEq : (p1 - p2) - (a * b - d * e) = (p1 - a * b) - (p2 - d * e) := by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          exact od_add4 p1 (-p2) (-(a * b)) (d * e)
        exact hEq ▸ od_abs_sub_le _ _
      · have hEq : (p1 + p2) - (a * b + d * e) = (p1 - a * b) + (p2 - d * e) := by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]
          exact od_add4 p1 p2 (-(a * b)) (-(d * e))
        exact hEq ▸ ratAbs_add_le _ _
    have hR : f64Eps * M + f64SubnormalHalfUlp + (f64Eps * M + f64SubnormalHalfUlp) =
        2 * f64Eps * M + 2 * f64SubnormalHalfUlp := by
      rw [od_add4, ← od_two_mul (f64Eps * M), ← od_two_mul f64SubnormalHalfUlp, ← Rat.mul_assoc]
    exact hR ▸ Rat.le_trans h1 (rat_add_le_add hp1_err hp2_err)
  have hfn_eq : (if sgn then fadd64 rn p1 p2 else fsub64 rn p1 p2) =
      rn (if sgn then p1 + p2 else p1 - p2) := by cases sgn <;> rfl
  rw [hfn_eq]
  have htot := Rat.le_trans (od_abs_tri _ (if sgn then p1 + p2 else p1 - p2) _)
    (rat_add_le_add (Rat.le_trans (hrn.err_bound _ hsum_max)
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsum_le od_f64Eps_nn) Rat.le_refl)) hdiff)
  rw [od_dot2_comb_id f64Eps M f64SubnormalHalfUlp] at htot
  have h2u_half : 2 * f64Eps ≤ (1 : Rat) / 2 := by
    have h1 := rat_mul_le_mul_of_nonneg_left od_f64Eps_le_inv1000 (by decide : (0 : Rat) ≤ 2)
    have h2 : 2 * ((1 : Rat) / 1000) ≤ (1 : Rat) / 2 := by
      rw [od_mul_div_assoc, Rat.mul_one]
      exact rat_div_le_div (by decide) (by decide) (by decide)
    exact Rat.le_trans h1 h2
  have h2u_one : 2 * f64Eps ≤ 1 :=
    Rat.le_trans h2u_half (rat_div_le_int (a := 1) (b := 2) (c := 1) (by decide) (by decide))
  have h42_le : 4 + 2 * f64Eps ≤ (9 : Rat) / 2 :=
    od_add_le_eq Rat.le_refl h2u_half (od_int_add_frac (n := 4) (a := 1) (b := 2) (s := 9)
      (by decide) rfl)
  have h32_le : 3 + 2 * f64Eps ≤ 4 :=
    od_add_le_eq Rat.le_refl h2u_one (od_int_add (a := 3) (b := 1) (c := 4) rfl)
  have hcoef : (4 + 2 * f64Eps) * ((17 : Rat) / 16) ≤ 5 := by
    have h1 := rat_mul_le_mul_of_nonneg_right h42_le h17_nn
    have hm : (9 : Rat) / 2 * ((17 : Rat) / 16) = (153 : Rat) / 32 :=
      od_frac_mul (a := 9) (b := 2) (c := 17) (d := 16) (p := 153) (q := 32) rfl rfl
    rw [hm] at h1
    exact Rat.le_trans h1 (rat_div_le_int (a := 153) (b := 32) (c := 5) (by decide) (by decide))
  have hterm1 : (4 + 2 * f64Eps) * f64Eps * M ≤ 5 * f64Eps * B := by
    have hEq : (4 + 2 * f64Eps) * f64Eps * M =
        ((4 + 2 * f64Eps) * ((17 : Rat) / 16)) * (f64Eps * B) := by
      dsimp only [M]
      rw [od_mul4 (4 + 2 * f64Eps) f64Eps ((17 : Rat) / 16) B]
    rw [hEq, Rat.mul_assoc 5 f64Eps B]
    exact rat_mul_le_mul_of_nonneg_right hcoef (Rat.mul_nonneg od_f64Eps_nn hB0)
  exact Rat.le_trans htot (rat_add_le_add hterm1
    (rat_mul_le_mul_of_nonneg_right h32_le od_f64Sub_nn))

private theorem rotF64Step_err_core {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (c_ex s_ex c s ε_cs : Rat) (v : VecQ) (B : Rat)
    (hunit : c_ex * c_ex + s_ex * s_ex = 1)
    (hc_err : ratAbs (c - c_ex) ≤ ε_cs)
    (hs_err : ratAbs (s - s_ex) ≤ ε_cs)
    (hε_hi : ε_cs ≤ (1 : Rat) / 16)
    (hB0 : 0 ≤ B) (hBhi : B ≤ ((2^52 : Nat) : Rat))
    (hvx : ratAbs v.x ≤ B) (hvy : ratAbs v.y ≤ B) :
    let d := (rotF64Step rn c s v).sub (rotExactVec c_ex s_ex v)
    ratAbs d.x ≤ (5 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp ∧
    ratAbs d.y ≤ (5 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp := by
  rcases unit_comp_abs_le_one hunit with ⟨hcex_le, hsex_le⟩
  have h17 : (1 : Rat) + (1 : Rat) / 16 = (17 : Rat) / 16 :=
    od_int_add_frac (n := 1) (a := 1) (b := 16) (s := 17) (by decide) rfl
  have hc_abs : ratAbs c ≤ (17 : Rat) / 16 := by
    have h := Rat.le_trans (od_sub_add c c_ex ▸ ratAbs_add_le (c - c_ex) c_ex)
      (rat_add_le_add hc_err hcex_le)
    rw [Rat.add_comm] at h
    exact Rat.le_trans h (h17 ▸ rat_add_le_add Rat.le_refl hε_hi)
  have hs_abs : ratAbs s ≤ (17 : Rat) / 16 := by
    have h := Rat.le_trans (od_sub_add s s_ex ▸ ratAbs_add_le (s - s_ex) s_ex)
      (rat_add_le_add hs_err hsex_le)
    rw [Rat.add_comm] at h
    exact Rat.le_trans h (h17 ▸ rat_add_le_add Rat.le_refl hε_hi)
  have hfpX := od_dot2_f64_err hrn v.x c v.y s B false hB0 hBhi hvx hc_abs hvy hs_abs
  have hfpY := od_dot2_f64_err hrn v.x s v.y c B true hB0 hBhi hvx hs_abs hvy hc_abs
  simp only [Bool.false_eq_true, ↓reduceIte] at hfpX hfpY
  have htrigX : ratAbs ((v.x * c - v.y * s) - (v.x * c_ex - v.y * s_ex)) ≤ 2 * ε_cs * B := by
    have hEq : (v.x * c - v.y * s) - (v.x * c_ex - v.y * s_ex) =
        v.x * (c - c_ex) - v.y * (s - s_ex) := by
      rw [od_mul_sub, od_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      exact od_add4 ..
    rw [hEq]
    have h1 := Rat.le_trans (od_abs_sub_le _ _)
      (rat_add_le_add
        (by rw [ratAbs_mul]
            exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hvx (ratAbs_nonneg _))
              (rat_mul_le_mul_of_nonneg_left hc_err hB0))
        (by rw [ratAbs_mul]
            exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hvy (ratAbs_nonneg _))
              (rat_mul_le_mul_of_nonneg_left hs_err hB0)))
    rwa [← od_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2 B, Rat.mul_assoc B 2,
      Rat.mul_comm B (2 * ε_cs)] at h1
  have htrigY : ratAbs ((v.x * s + v.y * c) - (v.x * s_ex + v.y * c_ex)) ≤ 2 * ε_cs * B := by
    have hEq : (v.x * s + v.y * c) - (v.x * s_ex + v.y * c_ex) =
        v.x * (s - s_ex) + v.y * (c - c_ex) := by
      rw [od_mul_sub, od_mul_sub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      exact od_add4 ..
    rw [hEq]
    have h1 := Rat.le_trans (ratAbs_add_le _ _)
      (rat_add_le_add
        (by rw [ratAbs_mul]
            exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hvx (ratAbs_nonneg _))
              (rat_mul_le_mul_of_nonneg_left hs_err hB0))
        (by rw [ratAbs_mul]
            exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hvy (ratAbs_nonneg _))
              (rat_mul_le_mul_of_nonneg_left hc_err hB0)))
    rwa [← od_two_mul, ← Rat.mul_assoc, Rat.mul_comm 2 B, Rat.mul_assoc B 2,
      Rat.mul_comm B (2 * ε_cs)] at h1
  have hre : 5 * f64Eps * B + 4 * f64SubnormalHalfUlp + 2 * ε_cs * B =
      (5 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp := by
    rw [Rat.add_assoc, Rat.add_comm (4 * f64SubnormalHalfUlp), ← Rat.add_assoc, ← Rat.add_mul]
  dsimp only [rotF64Step, rotExactVec, VecQ.sub]
  refine ⟨hre ▸ Rat.le_trans (od_abs_tri _ (v.x * c - v.y * s) _) (rat_add_le_add hfpX htrigX),
          hre ▸ Rat.le_trans (od_abs_tri _ (v.x * s + v.y * c) _) (rat_add_le_add hfpY htrigY)⟩

private theorem rotF64Step_err_absorbed {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn)
    (c_ex s_ex c s ε_cs : Rat) (v : VecQ) (B : Rat)
    (hunit : c_ex * c_ex + s_ex * s_ex = 1)
    (hc_err : ratAbs (c - c_ex) ≤ ε_cs)
    (hs_err : ratAbs (s - s_ex) ≤ ε_cs)
    (hε_hi : ε_cs ≤ (1 : Rat) / 16)
    (hB_lo : 1 ≤ B) (hBhi : B ≤ ((2^52 : Nat) : Rat))
    (hvx : ratAbs v.x ≤ B) (hvy : ratAbs v.y ≤ B) :
    let d := (rotF64Step rn c s v).sub (rotExactVec c_ex s_ex v)
    ratAbs d.x ≤ (6 * f64Eps + 2 * ε_cs) * B ∧
    ratAbs d.y ≤ (6 * f64Eps + 2 * ε_cs) * B ∧
    d.normSq ≤ 2 * (((6 * f64Eps + 2 * ε_cs) * B) * ((6 * f64Eps + 2 * ε_cs) * B)) := by
  have hB0 : 0 ≤ B := Rat.le_trans (by decide) hB_lo
  have hcore := rotF64Step_err_core hrn c_ex s_ex c s ε_cs v B hunit hc_err hs_err hε_hi
    hB0 hBhi hvx hvy
  have hsub : 4 * f64SubnormalHalfUlp ≤ f64Eps * B := by
    have h1 := rat_mul_le_mul_of_nonneg_left hB_lo od_f64Eps_nn
    rw [Rat.mul_one] at h1
    exact Rat.le_trans od_four_f64Sub_le_eps h1
  have habs_eq : (5 * f64Eps + 2 * ε_cs) * B + f64Eps * B = (6 * f64Eps + 2 * ε_cs) * B := by
    rw [← Rat.add_mul, Rat.add_assoc, Rat.add_comm (2 * ε_cs), ← Rat.add_assoc]
    congr 1; congr 1
    conv => lhs; arg 2; rw [← Rat.one_mul f64Eps]
    rw [← Rat.add_mul, show (5 : Rat) + 1 = 6 from (Rat.intCast_add 5 1).symm]
  let d := (rotF64Step rn c s v).sub (rotExactVec c_ex s_ex v)
  have hdx : ratAbs d.x ≤ (6 * f64Eps + 2 * ε_cs) * B :=
    habs_eq ▸ Rat.le_trans hcore.1 (rat_add_le_add Rat.le_refl hsub)
  have hdy : ratAbs d.y ≤ (6 * f64Eps + 2 * ε_cs) * B :=
    habs_eq ▸ Rat.le_trans hcore.2 (rat_add_le_add Rat.le_refl hsub)
  refine ⟨hdx, hdy, ?_⟩
  change d.x * d.x + d.y * d.y ≤ _
  rw [← od_abs_sq d.x, ← od_abs_sq d.y, od_two_mul]
  exact rat_add_le_add (od_sq_le_sq (ratAbs_nonneg d.x) hdx)
    (od_sq_le_sq (ratAbs_nonneg d.y) hdy)

private theorem rotF64Iter_step_comm (rn : Rat → Rat) (c s : Rat) (k : Nat) (v : VecQ) :
    rotF64Iter rn c s k (rotF64Step rn c s v) = rotF64Iter rn c s (k + 1) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rotF64Iter
    rw [ih]

private theorem doRoundArcPtsF64Aux_length (rn : Rat → Rat) (center : PointI64) (c s : Rat) :
    ∀ (k : Nat) (v : VecQ), (doRoundArcPtsF64Aux rn center c s k v).length = k + 1
  | 0, _ => rfl
  | k + 1, v => by
    unfold doRoundArcPtsF64Aux
    simp only [List.length_cons, doRoundArcPtsF64Aux_length rn center c s k]

private theorem doRoundArcPtsF64Aux_mem (rn : Rat → Rat) (center : PointI64) (c s : Rat) :
    ∀ (k : Nat) (v : VecQ) (pt : Point64),
      pt ∈ doRoundArcPtsF64Aux rn center c s k v →
      ∃ i : Nat, i ≤ k ∧ pt = doRoundStepPtF64 rn center (rotF64Iter rn c s i v)
  | 0, v, pt, hmem => by
    unfold doRoundArcPtsF64Aux at hmem
    simp only [List.mem_singleton] at hmem
    exact ⟨0, Nat.le_refl 0, hmem⟩
  | k + 1, v, pt, hmem => by
    unfold doRoundArcPtsF64Aux at hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨0, Nat.zero_le (k + 1), rfl⟩
    · rcases doRoundArcPtsF64Aux_mem rn center c s k (rotF64Step rn c s v) pt htail with
        ⟨j, hj, hpt⟩
      rw [rotF64Iter_step_comm] at hpt
      exact ⟨j + 1, Nat.succ_le_succ hj, hpt⟩

private theorem od_arc_decomp_1d (p q c v u : Rat) :
    p - (c + u) = (v - u) + (q - (c + v)) + (p - q) := by
  have h1 : (v - u) + (q - (c + v)) = q - (c + u) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_comm (-c) (-v), Rat.add_assoc v (-u), Rat.add_left_comm (-u) q,
      ← Rat.add_assoc v q, Rat.add_comm (-u) (-v + -c), Rat.add_assoc (-v) (-c) (-u),
      od_add4 v q (-v) (-c + -u), Rat.add_neg_cancel, Rat.zero_add]
  rw [h1]
  simp only [Rat.sub_eq_add_neg]
  rw [Rat.add_comm (q + -(c + u)), Rat.add_assoc p (-q), ← Rat.add_assoc (-q) q,
    Rat.neg_add_cancel, Rat.zero_add]

private theorem od_rad_decomp_1d (p c u : Rat) : p - c = u + (p - (c + u)) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [Rat.add_comm (-c) (-u), ← Rat.add_assoc p (-u), Rat.add_comm p (-u),
    ← Rat.add_assoc u (-u + p), ← Rat.add_assoc u (-u), Rat.add_neg_cancel, Rat.zero_add]

public section

/-! ## 3. Public Headline Theorems: Exact Orthogonality, Linear Drift, & Full-Arc Envelopes -/

/--
  **Headline Theorem 1 (`rotExactIter_normSq_preserved`)**:
  For any unit rotation `(c, s)` (`c^2 + s^2 = 1`), the exact `k`-step iterated rotation
  `rotExactIter c s k v0` preserves the squared Euclidean norm `‖R^k v0‖² = ‖v0‖²`
  for ALL `k : Nat`.
-/
theorem rotExactIter_normSq_preserved (c s : Rat) (hunit : c * c + s * s = 1)
    (k : Nat) (v0 : VecQ) :
    (rotExactIter c s k v0).normSq = v0.normSq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold rotExactIter
    rw [rotExactVec_normSq c s hunit, ih]

/--
  **Headline Theorem 2 (`rotExactIter_isometry`)**:
  For any unit rotation `(c, s)` (`c^2 + s^2 = 1`), `rotExactIter c s k` is an exact
  Euclidean isometry `‖R^k u - R^k v‖² = ‖u - v‖²` for ALL `k : Nat`, ensuring that
  per-step rounding errors accumulate linearly rather than exponentially.
-/
theorem rotExactIter_isometry (c s : Rat) (hunit : c * c + s * s = 1)
    (k : Nat) (u v : VecQ) :
    ((rotExactIter c s k u).sub (rotExactIter c s k v)).normSq = (u.sub v).normSq := by
  rw [rotExactIter_sub, rotExactIter_normSq_preserved c s hunit k]

/--
  **Headline Theorem 3 (`rotF64Step_err_bound`)**:
  For ANY compliant IEEE-754 binary64 rounding `rn`, exact unit `(c_ex, s_ex)`,
  approximate `(c, s)` within `ε_cs ≤ 1/100`, and vector `v` with `max(|v.x|, |v.y|) ≤ B`
  (`1 ≤ B ≤ 2^52`), bounds the per-step `L_∞`, `L_1`, and squared `L_2` error between
  `rotF64Step rn c s v` and `rotExactVec c_ex s_ex v`.
-/
theorem rotF64Step_err_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (c_ex s_ex c s ε_cs : Rat) (v : VecQ) (B : Rat)
    (hunit : c_ex * c_ex + s_ex * s_ex = 1)
    (hc_err : ratAbs (c - c_ex) ≤ ε_cs)
    (hs_err : ratAbs (s - s_ex) ≤ ε_cs)
    (hε_hi : ε_cs ≤ (1 : Rat) / 100)
    (hB_lo : 1 ≤ B) (hB_hi : B ≤ ((2^52 : Nat) : Rat))
    (hv_bound : max (ratAbs v.x) (ratAbs v.y) ≤ B) :
    let d := (rotF64Step rn c s v).sub (rotExactVec c_ex s_ex v)
    let linf := (6 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp
    max (ratAbs d.x) (ratAbs d.y) ≤ linf ∧
    ratAbs d.x + ratAbs d.y ≤ 2 * linf ∧
    d.normSq ≤ 2 * (((6 * f64Eps + 2 * ε_cs) * B) * ((6 * f64Eps + 2 * ε_cs) * B)) := by
  have hε16 : ε_cs ≤ (1 : Rat) / 16 :=
    Rat.le_trans hε_hi (rat_div_le_div (by decide) (by decide) (by decide))
  have hB0 : 0 ≤ B := Rat.le_trans (by decide) hB_lo
  have hvx : ratAbs v.x ≤ B := Rat.le_trans (od_le_max_l _ _) hv_bound
  have hvy : ratAbs v.y ≤ B := Rat.le_trans (od_le_max_r _ _) hv_bound
  have hcore := rotF64Step_err_core hrn c_ex s_ex c s ε_cs v B hunit hc_err hs_err hε16
    hB0 hB_hi hvx hvy
  have habs := rotF64Step_err_absorbed hrn c_ex s_ex c s ε_cs v B hunit hc_err hs_err hε16
    hB_lo hB_hi hvx hvy
  have h56 : (5 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp ≤
      (6 * f64Eps + 2 * ε_cs) * B + 4 * f64SubnormalHalfUlp := by
    apply rat_add_le_add _ Rat.le_refl
    apply rat_mul_le_mul_of_nonneg_right _ hB0
    exact rat_add_le_add
      (rat_mul_le_mul_of_nonneg_right (by decide : (5 : Rat) ≤ 6) od_f64Eps_nn) Rat.le_refl
  have hdx := Rat.le_trans hcore.1 h56
  have hdy := Rat.le_trans hcore.2 h56
  refine ⟨od_max_le hdx hdy, od_two_mul _ ▸ rat_add_le_add hdx hdy, habs.2.2⟩

/--
  **Headline Theorem 4 (`doRoundRotLoopF64_drift_bound`)**:
  Main multi-step inductive drift bound for `ClipperOffset::DoRound`:
  For ANY compliant IEEE-754 binary64 rounding `rn`, initial offset `v0` with `‖v0‖² ≤ R²`
  (`1 ≤ R ≤ 2^50`), exact unit `(c_ex, s_ex)`, approximate `(c, s)` within `ε_cs`, and ANY
  step count `k : Nat` in the linear-drift regime `k * (16 * f64Eps + 4 * ε_cs) ≤ 1/4`
  (covering ALL legal C++ `DoRound` arcs up to `INT_MAX` and even `k = 10^13` steps when
  `ε_cs = 2 * f64Eps`), proves:
  1. Linear-in-`k` Euclidean position drift `‖v_k - R^k v0‖² ≤ (k * η * R)²`;
  2. Zero spiral blowup `‖v_k‖² ≤ (1 + k * η)² * R²`.
-/
theorem doRoundRotLoopF64_drift_bound (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (c_ex s_ex c s ε_cs : Rat) (v0 : VecQ) (R : Rat) (k : Nat)
    (hunit : c_ex * c_ex + s_ex * s_ex = 1)
    (hc_err : ratAbs (c - c_ex) ≤ ε_cs)
    (hs_err : ratAbs (s - s_ex) ≤ ε_cs)
    (hR_lo : 1 ≤ R) (hR_hi : R ≤ ((2^50 : Nat) : Rat))
    (hv0 : v0.normSq ≤ R * R)
    (hregime : (k : Rat) * (16 * f64Eps + 4 * ε_cs) ≤ (1 : Rat) / 4) :
    let η := 16 * f64Eps + 4 * ε_cs
    let drift := (k : Rat) * η * R
    ((rotF64Iter rn c s k v0).sub (rotExactIter c_ex s_ex k v0)).normSq ≤ drift * drift ∧
    (rotF64Iter rn c s k v0).normSq ≤
      (1 + (k : Rat) * η) * (1 + (k : Rat) * η) * (R * R) := by
  have hε_nn : 0 ≤ ε_cs := Rat.le_trans (ratAbs_nonneg _) hc_err
  have hR0 : 0 ≤ R := Rat.le_trans (by decide) hR_lo
  have hη_nn : 0 ≤ 16 * f64Eps + 4 * ε_cs :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) od_f64Eps_nn) (Rat.mul_nonneg (by decide) hε_nn)
  induction k with
  | zero =>
    dsimp only [rotF64Iter, rotExactIter]
    have hzero : (v0.sub v0).normSq = 0 := by
      unfold VecQ.sub VecQ.normSq; dsimp only
      rw [Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.add_zero]
    rw [hzero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul,
      Rat.add_zero, Rat.one_mul, Rat.one_mul]
    exact ⟨Rat.le_refl, hv0⟩
  | succ j ih =>
    let η : Rat := 16 * f64Eps + 4 * ε_cs
    have hj_le : (j : Rat) ≤ ((j + 1 : Nat) : Rat) := rat_natCast_le (Nat.le_succ j)
    have hreg_j : (j : Rat) * η ≤ (1 : Rat) / 4 :=
      Rat.le_trans (rat_mul_le_mul_of_nonneg_right hj_le hη_nn) hregime
    rcases ih hreg_j with ⟨hdrift_j, hnorm_j⟩
    have h1_le_succ : (1 : Rat) ≤ ((j + 1 : Nat) : Rat) :=
      rat_natCast_le (Nat.succ_le_succ (Nat.zero_le j))
    have hη_le_q : η ≤ (1 : Rat) / 4 := by
      have h1 := rat_mul_le_mul_of_nonneg_right h1_le_succ hη_nn
      rw [Rat.one_mul] at h1
      exact Rat.le_trans h1 hregime
    have hε16 : ε_cs ≤ (1 : Rat) / 16 := by
      have h4ε : 4 * ε_cs ≤ (1 : Rat) / 4 := by
        have hle := rat_add_le_add (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) od_f64Eps_nn)
          (Rat.le_refl (a := 4 * ε_cs))
        rw [Rat.zero_add] at hle
        exact Rat.le_trans hle hη_le_q
      have hdiv := od_div_le_right h4ε (by decide : (0 : Rat) < 4)
      rw [Rat.mul_comm 4 ε_cs, od_mul_div_cancel_r (by decide)] at hdiv
      have h16 : (1 : Rat) / 4 / 4 = (1 : Rat) / 16 := by
        have hm : (1 : Rat) / 4 * ((1 : Rat) / 4) = (1 : Rat) / 16 :=
          od_frac_mul (a := 1) (b := 4) (c := 1) (d := 4) (p := 1) (q := 16) rfl rfl
        rw [Rat.div_def ((1 : Rat) / 4) 4, ← Rat.one_mul (4 : Rat)⁻¹, ← Rat.div_def 1 4, hm]
      rwa [h16] at hdiv
    let vj := rotF64Iter rn c s j v0
    let uj := rotExactIter c_ex s_ex j v0
    let Bj : Rat := (5 : Rat) / 4 * R
    have h54_ge1 : (1 : Rat) ≤ (5 : Rat) / 4 := by
      have h : (1 : Rat) / 1 ≤ (5 : Rat) / 4 :=
        rat_div_le_div (a := 1) (b := 1) (c := 5) (d := 4) (by decide) (by decide) (by decide)
      rwa [od_div_one] at h
    have h54_nn : (0 : Rat) ≤ (5 : Rat) / 4 := rat_div_nonneg (by decide) (by decide)
    have hBj_lo : 1 ≤ Bj := by
      have h1 := rat_mul_le_mul_of_nonneg_left hR_lo h54_nn
      rw [Rat.mul_one] at h1
      exact Rat.le_trans h54_ge1 h1
    have hBj_hi : Bj ≤ ((2^52 : Nat) : Rat) := by
      have h54_le2 : (5 : Rat) / 4 ≤ 2 :=
        rat_div_le_int (a := 5) (b := 4) (c := 2) (by decide) (by decide)
      have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h54_le2 hR0)
        (rat_mul_le_mul_of_nonneg_left hR_hi (by decide : (0 : Rat) ≤ 2))
      rw [od_two_mul_pow2 50] at h1
      exact Rat.le_trans h1 (rat_pow2_le (a := 51) (b := 52) (by decide))
    have h1p_le54 : 1 + (j : Rat) * η ≤ (5 : Rat) / 4 :=
      od_add_le_eq Rat.le_refl hreg_j
        (od_int_add_frac (n := 1) (a := 1) (b := 4) (s := 5) (by decide) rfl)
    have hvj_sq : vj.normSq ≤ Bj * Bj := by
      have h1 := od_sq_le_sq
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg hη_nn)) h1p_le54
      have h2 := Rat.le_trans hnorm_j
        (rat_mul_le_mul_of_nonneg_right h1 (rat_sq_nonneg R))
      rwa [od_mul4 ((5 : Rat) / 4) ((5 : Rat) / 4) R R] at h2
    have hBj0 : 0 ≤ Bj := Rat.le_trans (by decide) hBj_lo
    have hstep := rotF64Step_err_absorbed hrn c_ex s_ex c s ε_cs vj Bj hunit hc_err hs_err hε16
      hBj_lo hBj_hi (vecQ_abs_x_le_of_normSq hBj0 hvj_sq) (vecQ_abs_y_le_of_normSq hBj0 hvj_sq)
    let eStep := (rotF64Step rn c s vj).sub (rotExactVec c_ex s_ex vj)
    have hlin_le : (6 * f64Eps + 2 * ε_cs) * ((5 : Rat) / 4) ≤ ((2 : Rat) / 3) * η := by
      rw [Rat.add_mul, Rat.mul_add ((2 : Rat) / 3), Rat.mul_assoc 6, Rat.mul_assoc 2,
        Rat.mul_comm f64Eps, Rat.mul_comm ε_cs, ← Rat.mul_assoc 6, ← Rat.mul_assoc 2,
        ← Rat.mul_assoc ((2 : Rat) / 3) 16, ← Rat.mul_assoc ((2 : Rat) / 3) 4]
      have hc1 : 6 * ((5 : Rat) / 4) ≤ (2 : Rat) / 3 * 16 := by
        rw [od_mul_div_assoc, Rat.mul_comm ((2 : Rat) / 3), od_mul_div_assoc,
          show (6 : Rat) * 5 = 30 from (Rat.intCast_mul 6 5).symm,
          show (16 : Rat) * 2 = 32 from (Rat.intCast_mul 16 2).symm]
        exact rat_div_le_div (by decide) (by decide) (by decide)
      have hc2 : 2 * ((5 : Rat) / 4) ≤ (2 : Rat) / 3 * 4 := by
        rw [od_mul_div_assoc, Rat.mul_comm ((2 : Rat) / 3), od_mul_div_assoc,
          show (2 : Rat) * 5 = 10 from (Rat.intCast_mul 2 5).symm,
          show (4 : Rat) * 2 = 8 from (Rat.intCast_mul 4 2).symm]
        exact rat_div_le_div (by decide) (by decide) (by decide)
      exact rat_add_le_add
        (rat_mul_le_mul_of_nonneg_right hc1 od_f64Eps_nn)
        (rat_mul_le_mul_of_nonneg_right hc2 hε_nn)
    have heStep_sq : eStep.normSq ≤ (η * R) * (η * R) := by
      have hmulR : (6 * f64Eps + 2 * ε_cs) * Bj ≤ ((2 : Rat) / 3) * (η * R) := by
        dsimp only [Bj]
        rw [← Rat.mul_assoc (6 * f64Eps + 2 * ε_cs), ← Rat.mul_assoc ((2 : Rat) / 3)]
        exact rat_mul_le_mul_of_nonneg_right hlin_le hR0
      have hnnL : 0 ≤ (6 * f64Eps + 2 * ε_cs) * Bj :=
        Rat.mul_nonneg
          (Rat.add_nonneg (Rat.mul_nonneg (by decide) od_f64Eps_nn)
            (Rat.mul_nonneg (by decide) hε_nn)) hBj0
      have hsq := rat_mul_le_mul_of_nonneg_left (od_sq_le_sq hnnL hmulR)
        (by decide : (0 : Rat) ≤ 2)
      have h89 : 2 * (((2 : Rat) / 3 * (η * R)) * ((2 : Rat) / 3 * (η * R))) ≤
          (η * R) * (η * R) := by
        rw [od_mul4 ((2 : Rat) / 3) (η * R), ← Rat.mul_assoc 2]
        have hcoef : 2 * ((2 : Rat) / 3 * ((2 : Rat) / 3)) ≤ 1 := by
          have hm : (2 : Rat) / 3 * ((2 : Rat) / 3) = (4 : Rat) / 9 :=
            od_frac_mul (a := 2) (b := 3) (c := 2) (d := 3) (p := 4) (q := 9) rfl rfl
          rw [hm, od_mul_div_assoc, show (2 : Rat) * 4 = 8 from (Rat.intCast_mul 2 4).symm]
          exact rat_div_le_int (a := 8) (b := 9) (c := 1) (by decide) (by decide)
        have h := rat_mul_le_mul_of_nonneg_right hcoef (rat_sq_nonneg (η * R))
        rwa [Rat.one_mul] at h
      exact Rat.le_trans hstep.2.2 (Rat.le_trans hsq h89)
    have hsplit : (rotF64Iter rn c s (j + 1) v0).sub (rotExactIter c_ex s_ex (j + 1) v0) =
        eStep.add (rotExactVec c_ex s_ex (vj.sub uj)) := by
      unfold rotF64Iter rotExactIter
      dsimp only [eStep, vj, uj]
      rw [← rotExactVec_sub]
      unfold VecQ.add VecQ.sub
      dsimp only
      congr 1 <;>
        (simp only [Rat.sub_eq_add_neg]
         rw [Rat.add_assoc, ← Rat.add_assoc (-_), Rat.neg_add_cancel, Rat.zero_add])
    have hrot_err : (rotExactVec c_ex s_ex (vj.sub uj)).normSq ≤
        ((j : Rat) * η * R) * ((j : Rat) * η * R) := by
      rw [rotExactVec_normSq c_ex s_ex hunit]
      exact hdrift_j
    have htri := vecQ_add_normSq_le (Rat.mul_nonneg hη_nn hR0)
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hη_nn) hR0) heStep_sq hrot_err
    have hsum_eq : η * R + (j : Rat) * η * R = ((j + 1 : Nat) : Rat) * η * R := by
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        Rat.add_mul (j : Rat) 1 η, Rat.one_mul, Rat.add_mul ((j : Rat) * η) η R, Rat.add_comm]
    have hdrift_succ :
        ((rotF64Iter rn c s (j + 1) v0).sub (rotExactIter c_ex s_ex (j + 1) v0)).normSq ≤
        (((j + 1 : Nat) : Rat) * η * R) * (((j + 1 : Nat) : Rat) * η * R) := by
      rw [hsplit, ← hsum_eq]
      exact htri
    refine ⟨hdrift_succ, ?_⟩
    have hv_decomp : rotF64Iter rn c s (j + 1) v0 =
        (rotExactIter c_ex s_ex (j + 1) v0).add
          ((rotF64Iter rn c s (j + 1) v0).sub (rotExactIter c_ex s_ex (j + 1) v0)) :=
      (vecQ_add_sub_cancel _ _).symm
    have hex_sq : (rotExactIter c_ex s_ex (j + 1) v0).normSq ≤ R * R := by
      rw [rotExactIter_normSq_preserved c_ex s_ex hunit]
      exact hv0
    have hnorm_tri := vecQ_add_normSq_le hR0
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hη_nn) hR0)
      hex_sq hdrift_succ
    rw [← hv_decomp] at hnorm_tri
    have hfac : R + ((j + 1 : Nat) : Rat) * η * R = (1 + ((j + 1 : Nat) : Rat) * η) * R := by
      rw [Rat.add_mul, Rat.one_mul]
    rw [hfac, od_mul4 (1 + ((j + 1 : Nat) : Rat) * η) R] at hnorm_tri
    exact hnorm_tri

/--
  **Headline Theorem 5 (`doRoundArcPtsF64_radius_envelope`)**:
  End-to-end full-arc `Point64` position and radius envelope for `doRoundArcPtsF64`:
  combines `doRoundRotLoopF64_drift_bound` with IEEE-754 `fadd64` center translation and
  `roundPtToPoint64` integer grid rounding (`≤ 1/2` per axis, `L_2 ≤ √2/2`), proving that
  EVERY emitted `Point64` vertex `pt ∈ doRoundArcPtsF64 rn center c s v0 steps` lies within
  explicit coordinate and Euclidean distance bounds of `center + R^i v0` and within the
  squared radial annulus `[Rlo - errFP - sGrid, R + errFP + sGrid]` around `center` for
  every rational upper bound `sGrid ≥ √2/2` (e.g., `sGrid = 71/100`), ruling out cumulative
  `DoRound` rotation drift across the entire arc.
-/
theorem doRoundArcPtsF64_radius_envelope (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (center : PointI64) (c_ex s_ex c s ε_cs : Rat) (v0 : VecQ) (Rlo R : Rat) (steps : Nat)
    (hcx : center.x.toInt.natAbs ≤ 2^52)
    (hcy : center.y.toInt.natAbs ≤ 2^52)
    (hunit : c_ex * c_ex + s_ex * s_ex = 1)
    (hc_err : ratAbs (c - c_ex) ≤ ε_cs)
    (hs_err : ratAbs (s - s_ex) ≤ ε_cs)
    (hR_lo : 1 ≤ R) (hR_hi : R ≤ ((2^50 : Nat) : Rat))
    (hv0_lo : Rlo * Rlo ≤ v0.normSq) (hv0_hi : v0.normSq ≤ R * R)
    (hregime : (steps : Rat) * (16 * f64Eps + 4 * ε_cs) ≤ (1 : Rat) / 4) :
    let cVec := center.toVecQ
    let errFP := (steps : Rat) * (16 * f64Eps + 4 * ε_cs) * R +
      f64Eps * (2 * max (ratAbs cVec.x) (ratAbs cVec.y) + 3 * R)
    (doRoundArcPtsF64 rn center c s v0 steps).length = steps + 1 ∧
    ∀ pt ∈ doRoundArcPtsF64 rn center c s v0 steps,
      ∃ i : Nat, i ≤ steps ∧
        let u_i := rotExactIter c_ex s_ex i v0
        pt = doRoundStepPtF64 rn center (rotF64Iter rn c s i v0) ∧
        ratAbs ((pt.x : Rat) - (cVec.x + u_i.x)) ≤ errFP + (1 : Rat) / 2 ∧
        ratAbs ((pt.y : Rat) - (cVec.y + u_i.y)) ≤ errFP + (1 : Rat) / 2 ∧
        (∀ sGrid : Rat, 0 ≤ sGrid → (1 : Rat) / 2 ≤ sGrid * sGrid →
          (pt.toVecQ.sub (cVec.add u_i)).normSq ≤ (errFP + sGrid) * (errFP + sGrid) ∧
          (pt.toVecQ.sub cVec).normSq ≤ (R + errFP + sGrid) * (R + errFP + sGrid) ∧
          (errFP + sGrid ≤ Rlo →
            (Rlo - errFP - sGrid) * (Rlo - errFP - sGrid) ≤ (pt.toVecQ.sub cVec).normSq)) := by
  let cVec := center.toVecQ
  let η : Rat := 16 * f64Eps + 4 * ε_cs
  let Mc : Rat := max (ratAbs cVec.x) (ratAbs cVec.y)
  let Eadd : Rat := f64Eps * (2 * Mc + 3 * R)
  let errFP : Rat := (steps : Rat) * η * R + Eadd
  have hε_nn : 0 ≤ ε_cs := Rat.le_trans (ratAbs_nonneg _) hc_err
  have hR0 : 0 ≤ R := Rat.le_trans (by decide) hR_lo
  have hη_nn : 0 ≤ η :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) od_f64Eps_nn) (Rat.mul_nonneg (by decide) hε_nn)
  have hMc_nn : 0 ≤ Mc := Rat.le_trans (ratAbs_nonneg cVec.x) (od_le_max_l _ _)
  have hMc_le52 : Mc ≤ ((2^52 : Nat) : Rat) := by
    apply od_max_le
    · rw [show cVec.x = (center.x.toInt : Rat) from rfl, ratAbs_intCast]
      exact rat_natCast_le hcx
    · rw [show cVec.y = (center.y.toInt : Rat) from rfl, ratAbs_intCast]
      exact rat_natCast_le hcy
  have hEadd_nn : 0 ≤ Eadd :=
    Rat.mul_nonneg od_f64Eps_nn
      (Rat.add_nonneg (Rat.mul_nonneg (by decide) hMc_nn) (Rat.mul_nonneg (by decide) hR0))
  have herrFP_nn : 0 ≤ errFP :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hη_nn) hR0) hEadd_nn
  refine ⟨doRoundArcPtsF64Aux_length rn center c s steps v0, ?_⟩
  intro pt hmem
  rcases doRoundArcPtsF64Aux_mem rn center c s steps v0 pt hmem with ⟨i, hi_le, hpt_eq⟩
  refine ⟨i, hi_le, hpt_eq, ?_⟩
  let vi := rotF64Iter rn c s i v0
  let ui := rotExactIter c_ex s_ex i v0
  have hreg_i : (i : Rat) * η ≤ (1 : Rat) / 4 :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_right (rat_natCast_le hi_le) hη_nn) hregime
  rcases doRoundRotLoopF64_drift_bound rn hrn c_ex s_ex c s ε_cs v0 R i
      hunit hc_err hs_err hR_lo hR_hi hv0_hi hreg_i with ⟨hdrift_i, hnorm_i⟩
  have hdrift_steps : (vi.sub ui).normSq ≤ ((steps : Rat) * η * R) * ((steps : Rat) * η * R) := by
    have hle := rat_mul_le_mul_of_nonneg_right
      (rat_mul_le_mul_of_nonneg_right (rat_natCast_le hi_le) hη_nn) hR0
    exact Rat.le_trans hdrift_i
      (od_sq_le_sq (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hη_nn) hR0) hle)
  have hvi_54 : vi.normSq ≤ ((5 : Rat) / 4 * R) * ((5 : Rat) / 4 * R) := by
    have h1p : 1 + (i : Rat) * η ≤ (5 : Rat) / 4 :=
      od_add_le_eq Rat.le_refl hreg_i
        (od_int_add_frac (n := 1) (a := 1) (b := 4) (s := 5) (by decide) rfl)
    have hsq := od_sq_le_sq
      (Rat.add_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg hη_nn)) h1p
    have h2 := Rat.le_trans hnorm_i (rat_mul_le_mul_of_nonneg_right hsq (rat_sq_nonneg R))
    rwa [od_mul4 ((5 : Rat) / 4) ((5 : Rat) / 4) R R] at h2
  have h54R_nn : 0 ≤ (5 : Rat) / 4 * R :=
    Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) hR0
  have hvix : ratAbs vi.x ≤ (5 : Rat) / 4 * R := vecQ_abs_x_le_of_normSq h54R_nn hvi_54
  have hviy : ratAbs vi.y ≤ (5 : Rat) / 4 * R := vecQ_abs_y_le_of_normSq h54R_nn hvi_54
  have hadd_axis : ∀ (vc o : Rat), ratAbs vc ≤ Mc → ratAbs o ≤ (5 : Rat) / 4 * R →
      ratAbs (fadd64 rn vc o - (vc + o)) ≤ f64Eps * (Mc + (3 : Rat) / 2 * R) := by
    intro vc o hvc ho
    have h54R_le51 : (5 : Rat) / 4 * R ≤ ((2^51 : Nat) : Rat) := by
      have h54_le2 : (5 : Rat) / 4 ≤ 2 :=
        rat_div_le_int (a := 5) (b := 4) (c := 2) (by decide) (by decide)
      have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h54_le2 hR0)
        (rat_mul_le_mul_of_nonneg_left hR_hi (by decide : (0 : Rat) ≤ 2))
      exact od_two_mul_pow2 50 ▸ h1
    have hsum_le : ratAbs (vc + o) ≤ Mc + (5 : Rat) / 4 * R :=
      Rat.le_trans (ratAbs_add_le vc o) (rat_add_le_add hvc ho)
    have hsum_max : ratAbs (vc + o) ≤ f64MaxFinite := by
      have h1 := Rat.le_trans hsum_le (rat_add_le_add hMc_le52 h54R_le51)
      have h2 : ((2^52 : Nat) : Rat) + ((2^51 : Nat) : Rat) ≤ ((2^53 : Nat) : Rat) :=
        od_pow2_add_same 52 ▸ rat_add_le_add Rat.le_refl (rat_pow2_le (a := 51) (b := 52)
          (by decide))
      exact Rat.le_trans h1 (Rat.le_trans h2
        (Rat.le_trans (rat_pow2_le (a := 53) (b := 120) (by decide)) od_pow2_120_le_f64Max))
    have hsub_q : f64SubnormalHalfUlp ≤ f64Eps * ((1 : Rat) / 4 * R) := by
      have h1 := od_div_le_right od_four_f64Sub_le_eps (by decide : (0 : Rat) < 4)
      rw [Rat.mul_comm 4 f64SubnormalHalfUlp, od_mul_div_cancel_r (by decide)] at h1
      have h2 := rat_mul_le_mul_of_nonneg_left hR_lo
        (Rat.mul_nonneg od_f64Eps_nn (rat_div_nonneg (a := 1) (b := 4) (by decide) (by decide)))
      rw [Rat.mul_one, Rat.mul_assoc f64Eps] at h2
      have hEq : f64Eps / 4 = f64Eps * ((1 : Rat) / 4) := by
        rw [od_mul_div_assoc, Rat.mul_one]
      exact Rat.le_trans h1 (hEq ▸ h2)
    have h1 := Rat.le_trans (hrn.err_bound (vc + o) hsum_max)
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsum_le od_f64Eps_nn) hsub_q)
    have hEq : f64Eps * (Mc + (5 : Rat) / 4 * R) + f64Eps * ((1 : Rat) / 4 * R) =
        f64Eps * (Mc + (3 : Rat) / 2 * R) := by
      rw [← Rat.mul_add, Rat.add_assoc, ← Rat.add_mul]
      congr 1; congr 1; congr 1
      rw [← od_add_div, show (5 : Rat) + 1 = 6 from (Rat.intCast_add 5 1).symm,
        show (6 : Rat) = 3 * 2 from (Rat.intCast_mul 3 2),
        show (4 : Rat) = 2 * 2 from (Rat.intCast_mul 2 2),
        Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_assoc 3 2,
        ← Rat.mul_assoc 2 (2 : Rat)⁻¹, Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
    rwa [hEq] at h1
  let ox := fadd64 rn cVec.x vi.x
  let oy := fadd64 rn cVec.y vi.y
  have hpt_rn : pt = roundPtToPoint64 ox oy center.z.toInt := by
    rw [hpt_eq]
    unfold doRoundStepPtF64
    rw [hrn.exact_int center.x.toInt (Nat.le_trans hcx (by decide : 2^52 ≤ 2^53)),
        hrn.exact_int center.y.toInt (Nat.le_trans hcy (by decide : 2^52 ≤ 2^53))]
    rfl
  let addErr : VecQ := ⟨ox - (cVec.x + vi.x), oy - (cVec.y + vi.y)⟩
  have hax : ratAbs addErr.x ≤ f64Eps * (Mc + (3 : Rat) / 2 * R) :=
    hadd_axis cVec.x vi.x (od_le_max_l _ _) hvix
  have hay : ratAbs addErr.y ≤ f64Eps * (Mc + (3 : Rat) / 2 * R) :=
    hadd_axis cVec.y vi.y (od_le_max_r _ _) hviy
  have hadd_sq : addErr.normSq ≤ Eadd * Eadd := by
    let A : Rat := f64Eps * (Mc + (3 : Rat) / 2 * R)
    have h2A : 2 * A = Eadd := by
      dsimp only [A, Eadd]
      rw [← Rat.mul_assoc, Rat.mul_comm 2 f64Eps, Rat.mul_assoc, Rat.mul_add 2,
        ← Rat.mul_assoc 2 ((3 : Rat) / 2), od_mul_div_cancel (by decide)]
    have h1 : addErr.normSq ≤ 2 * (A * A) := by
      change addErr.x * addErr.x + addErr.y * addErr.y ≤ 2 * (A * A)
      rw [← od_abs_sq addErr.x, ← od_abs_sq addErr.y, od_two_mul]
      exact rat_add_le_add (od_sq_le_sq (ratAbs_nonneg addErr.x) hax)
        (od_sq_le_sq (ratAbs_nonneg addErr.y) hay)
    have h2 : 2 * (A * A) ≤ (2 * A) * (2 * A) := by
      rw [od_mul4 2 A 2 A, show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm]
      exact rat_mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) (rat_sq_nonneg A)
    exact Rat.le_trans h1 (h2A ▸ h2)
  let fpErr : VecQ := (vi.sub ui).add addErr
  have hfp_sq : fpErr.normSq ≤ errFP * errFP :=
    vecQ_add_normSq_le (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hη_nn) hR0)
      hEadd_nn hdrift_steps hadd_sq
  let gridErr : VecQ := ⟨(pt.x : Rat) - ox, (pt.y : Rat) - oy⟩
  have hgrid := roundPtToPoint64_bounds ox oy center.z.toInt
  rw [← hpt_rn] at hgrid
  have htot_eq_clean : pt.toVecQ.sub (cVec.add ui) = fpErr.add gridErr := by
    unfold Point64.toVecQ VecQ.add VecQ.sub
    dsimp only [fpErr, addErr, gridErr]
    congr 1
    · exact od_arc_decomp_1d (pt.x : Rat) ox cVec.x vi.x ui.x
    · exact od_arc_decomp_1d (pt.y : Rat) oy cVec.y vi.y ui.y
  have hfp_x := vecQ_abs_x_le_of_normSq herrFP_nn hfp_sq
  have hfp_y := vecQ_abs_y_le_of_normSq herrFP_nn hfp_sq
  have haxisX : ratAbs ((pt.x : Rat) - (cVec.x + ui.x)) ≤ errFP + (1 : Rat) / 2 := by
    have h := congrArg VecQ.x htot_eq_clean
    dsimp only [Point64.toVecQ, VecQ.sub, VecQ.add] at h
    rw [h]
    exact Rat.le_trans (ratAbs_add_le fpErr.x gridErr.x) (rat_add_le_add hfp_x hgrid.1)
  have haxisY : ratAbs ((pt.y : Rat) - (cVec.y + ui.y)) ≤ errFP + (1 : Rat) / 2 := by
    have h := congrArg VecQ.y htot_eq_clean
    dsimp only [Point64.toVecQ, VecQ.sub, VecQ.add] at h
    rw [h]
    exact Rat.le_trans (ratAbs_add_le fpErr.y gridErr.y) (rat_add_le_add hfp_y hgrid.2.1)
  refine ⟨haxisX, haxisY, ?_⟩
  intro sGrid hs0 hs_sq
  have hgrid_sq : gridErr.normSq ≤ sGrid * sGrid := Rat.le_trans hgrid.2.2 hs_sq
  have htot_sq : (pt.toVecQ.sub (cVec.add ui)).normSq ≤ (errFP + sGrid) * (errFP + sGrid) := by
    rw [htot_eq_clean]
    exact vecQ_add_normSq_le herrFP_nn hs0 hfp_sq hgrid_sq
  have hui_hi : ui.normSq ≤ R * R := by
    rw [rotExactIter_normSq_preserved c_ex s_ex hunit]
    exact hv0_hi
  have hui_lo : Rlo * Rlo ≤ ui.normSq := by
    rw [rotExactIter_normSq_preserved c_ex s_ex hunit]
    exact hv0_lo
  have hrad_decomp : pt.toVecQ.sub cVec = ui.add (pt.toVecQ.sub (cVec.add ui)) := by
    unfold Point64.toVecQ VecQ.add VecQ.sub
    dsimp only
    congr 1
    · exact od_rad_decomp_1d (pt.x : Rat) cVec.x ui.x
    · exact od_rad_decomp_1d (pt.y : Rat) cVec.y ui.y
  have hrad_hi : (pt.toVecQ.sub cVec).normSq ≤ (R + errFP + sGrid) * (R + errFP + sGrid) := by
    rw [hrad_decomp, Rat.add_assoc R errFP sGrid]
    exact vecQ_add_normSq_le hR0 (Rat.add_nonneg herrFP_nn hs0) hui_hi htot_sq
  refine ⟨htot_sq, hrad_hi, ?_⟩
  intro hlo_le
  have hsub_eq : (pt.toVecQ.sub cVec).sub ui = pt.toVecQ.sub (cVec.add ui) := by
    unfold Point64.toVecQ VecQ.add VecQ.sub
    dsimp only
    congr 1 <;> (simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc])
  have hrev := vecQ_reverse_triangle (Rat.add_nonneg herrFP_nn hs0) hlo_le hui_lo
    (hsub_eq.symm ▸ htot_sq)
  have hR_sub : Rlo - (errFP + sGrid) = Rlo - errFP - sGrid := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  rwa [hR_sub] at hrev

/--
  Equivalence linking `Ref.OffsetDrift.rotF64Iter` directly to `Ref.Offset.doRoundIterVecF64`
  for all compliant or arbitrary rounding functions `rn`.
-/
theorem rotF64Iter_eq_doRoundIterVecF64 (rn : Rat → Rat) (c s : Rat) (k : Nat) (v : VecQ) :
    rotF64Iter rn c s k v = doRoundIterVecF64 rn c s k v := by
  have hstep : ∀ w : VecQ, rotF64Step rn c s w = doRoundRotStepF64 rn w c s := fun w => by
    unfold rotF64Step doRoundRotStepF64 fmul64
    rw [Rat.mul_comm w.y s]
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [← rotF64Iter_step_comm, ih, hstep]
    rfl

/--
  **Non-Vacuity & Quantitative Regime Witness (`doRoundDriftRegime_nonvacuous`)**:
  Verifies that for standard IEEE-754 trig error `ε_cs = 2 * f64Eps`, BOTH the C++ `DoRound`
  hard limit `INT_MAX = 2^31 - 1` (`clipper.offset.cpp:700`) AND `k = 10^13` arc steps lie
  strictly inside the linear-drift regime `k * (16 * f64Eps + 4 * ε_cs) ≤ 1/4`, and that
  `sGrid = 71/100` satisfies `1/2 ≤ sGrid^2` (concrete rational `√2/2` upper bound).
-/
theorem doRoundDriftRegime_nonvacuous :
    let ε_cs := 2 * f64Eps
    let η := 16 * f64Eps + 4 * ε_cs
    (((2^31 - 1 : Nat) : Rat) * η ≤ (1 : Rat) / 4) ∧
    (((10^13 : Nat) : Rat) * η ≤ (1 : Rat) / 4) ∧
    (0 : Rat) ≤ (71 : Rat) / 100 ∧
    (1 : Rat) / 2 ≤ ((71 : Rat) / 100) * ((71 : Rat) / 100) := by
  dsimp only
  have hη_eq : 16 * f64Eps + 4 * (2 * f64Eps) = 24 * f64Eps := by
    rw [← Rat.mul_assoc 4 2, show (4 : Rat) * 2 = 8 from (Rat.intCast_mul 4 2).symm,
      ← Rat.add_mul, show (16 : Rat) + 8 = 24 from (Rat.intCast_add 16 8).symm]
  have h1e13 : ((10^13 : Nat) : Rat) * (16 * f64Eps + 4 * (2 * f64Eps)) ≤ (1 : Rat) / 4 := by
    rw [hη_eq]
    unfold f64Eps
    rw [← Rat.mul_assoc, od_mul_div_assoc, Rat.mul_one,
      show (24 : Rat) = ((24 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
    rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
    exact rat_div_le_div (Int.ofNat_lt.mpr (Nat.two_pow_pos 53)) (by decide) (by decide)
  have hintMax : ((2^31 - 1 : Nat) : Rat) * (16 * f64Eps + 4 * (2 * f64Eps)) ≤ (1 : Rat) / 4 := by
    have hle : ((2^31 - 1 : Nat) : Rat) ≤ ((10^13 : Nat) : Rat) := rat_natCast_le (by decide)
    have hη_nn : 0 ≤ 16 * f64Eps + 4 * (2 * f64Eps) := by
      rw [hη_eq]; exact Rat.mul_nonneg (by decide) od_f64Eps_nn
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hle hη_nn) h1e13
  have h71_sq : (1 : Rat) / 2 ≤ ((71 : Rat) / 100) * ((71 : Rat) / 100) := by
    have hm : (71 : Rat) / 100 * ((71 : Rat) / 100) = (5041 : Rat) / 10000 :=
      od_frac_mul (a := 71) (b := 100) (c := 71) (d := 100) (p := 5041) (q := 10000) rfl rfl
    rw [hm]
    exact rat_div_le_div (by decide) (by decide) (by decide)
  exact ⟨hintMax, h1e13, rat_div_nonneg (by decide) (by decide), h71_sq⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
