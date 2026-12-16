/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.Offset
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.OffsetMath
import LeanQbe.T.Examples.Clipper2.Proofs.OffsetArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetJoinArithMath: Machine-checked Track B (Part 2)
  IEEE-754 binary64 (`IsIEEE64Rounding`, `IsIEEE64Sqrt`) + `Point64` integer grid rounding
  envelopes for `DoBevel`, `DoMiter`, `DoSquare`, `DoRound`, and the combined headline theorem
  `unitNormal_and_offsetPt_ieee754_bounds` (complementing
  `LeanQbe.T.Examples.Clipper2.Proofs.OffsetArithMath`).

  Pure Lean 4 (`Init` only), `0` sorry, `<= std3` axioms (no `native_decide`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat` & IEEE-754 Binary64 Micro-Kit -/

private theorem oj_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem oj_sub_add (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem oj_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
private theorem oj_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
private theorem oj_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
private theorem oj_mul4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b, Rat.mul_comm b (c * d), Rat.mul_assoc c d b, Rat.mul_comm d b,
    ← Rat.mul_assoc a c]
private theorem oj_two_mul (a : Rat) : 2 * a = a + a := by
  rw [show (2 : Rat) = 1 + 1 from Rat.intCast_add 1 1, Rat.add_mul, Rat.one_mul]
private theorem oj_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]
private theorem oj_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, oj_div_cancel hb]
private theorem oj_mul_div_cancel_r {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
private theorem oj_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem oj_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem oj_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, oj_mul4, Rat.mul_comm b⁻¹ d⁻¹]
private theorem oj_div_one (a : Rat) : a / 1 = a := by
  have hm := Rat.mul_inv_cancel (1 : Rat) (by decide); rw [Rat.one_mul] at hm
  rw [Rat.div_def, hm, Rat.mul_one]
private theorem oj_add_le_eq {a b c d s : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hs : b + d = s) :
    a + c ≤ s := hs ▸ rat_add_le_add h1 h2
private theorem oj_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Rat.div_def a b ▸ Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
private theorem oj_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.div_def a b ▸ Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem oj_div_le_right {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
private theorem oj_div_le_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc := rat_lt_of_lt_of_le hb hbc
  have h1 := rat_mul_le_mul_of_nonneg_right hbc (oj_div_nonneg ha hc)
  rw [oj_mul_div_cancel (rat_ne_zero_of_pos hc)] at h1
  have h2 := oj_div_le_right h1 hb
  rwa [Rat.mul_comm b (a / c), oj_mul_div_cancel_r (rat_ne_zero_of_pos hb)] at h2
private theorem oj_sq_le_sq {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab ha)
    (rat_mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))
private theorem oj_abs_sub_le (a b : Rat) : ratAbs (a - b) ≤ ratAbs a + ratAbs b := by
  rw [Rat.sub_eq_add_neg]
  exact Rat.le_trans (ratAbs_add_le a (-b)) (by rw [ratAbs_neg]; exact Rat.le_refl)
private theorem oj_abs_tri (a b c : Rat) : ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have he : a - c = (a - b) + (b - c) := by
    simp only [Rat.sub_eq_add_neg]; rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b (-c),
      Rat.neg_add_cancel, Rat.zero_add]
  rw [he]; exact ratAbs_add_le (a - b) (b - c)
private theorem oj_abs_div_pos {a b : Rat} (hb : 0 < b) : ratAbs (a / b) = ratAbs a / b := by
  rw [ratAbs_div, ratAbs_of_nonneg (Rat.le_of_lt hb)]
private theorem oj_abs_int_le {n : Int} {k : Nat} (h : n.natAbs ≤ k) :
    ratAbs (n : Rat) ≤ (k : Rat) := by
  rw [ratAbs_intCast]; exact rat_natCast_le h
private theorem oj_abs_sub_bounds {x c e : Rat} (h : ratAbs (x - c) ≤ e) :
    c - e ≤ x ∧ x ≤ c + e := by
  have hb := ratAbs_le_iff.mp h
  refine ⟨?_, ?_⟩
  · have h1 := rat_add_le_add (Rat.le_refl (a := c)) hb.1
    rwa [Rat.add_comm c (x - c), oj_sub_add, ← Rat.sub_eq_add_neg] at h1
  · have h2 := rat_add_le_add hb.2 (Rat.le_refl (a := c))
    rwa [oj_sub_add, Rat.add_comm] at h2
private theorem oj_two_mul_pow2 (n : Nat) :
    2 * ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  have h : 2 * 2^n = 2^(n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul, h]
private theorem oj_pow2_add_same (n : Nat) :
    ((2^n : Nat) : Rat) + ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  rw [← oj_two_mul, oj_two_mul_pow2]
private theorem oj_f64Eps_nn : 0 ≤ f64Eps :=
  Rat.le_of_lt (oj_div_pos (by decide) (rat_pow2_pos 53))
private theorem oj_f64Sub_nn : 0 ≤ f64SubnormalHalfUlp :=
  oj_div_nonneg (by decide) (rat_pow2_pos 1075)
private theorem oj_f64Eps_le_one : f64Eps ≤ 1 := by
  have h := rat_inv_pow2_le (show 0 ≤ 53 by decide)
  rwa [show ((2^0 : Nat) : Rat) = 1 from rfl, oj_div_one] at h
private theorem oj_f64Sub_le_eps : f64SubnormalHalfUlp ≤ f64Eps :=
  rat_inv_pow2_le (a := 53) (b := 1075) (by decide)
private theorem oj_pow2_120_le_f64Max : ((2^120 : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite
  have h1 : (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) := rat_natCast_le (by decide)
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rat_pow2_pos 971))
  rw [Rat.one_mul] at h2
  exact Rat.le_trans (rat_pow2_le (by decide)) h2
private theorem oj_f64Eps_mul_le {k m : Rat} (hk0 : 0 ≤ k) (hkm : k ≤ 1000 * m) :
    k * f64Eps ≤ m := by
  have heps : f64Eps ≤ (1 : Rat) / 1000 := by
    unfold f64Eps
    have h1000 : (1000 : Rat) ≤ ((2^53 : Nat) : Rat) :=
      Rat.le_trans (rat_natCast_le (by decide : 1000 ≤ 2^10)) (rat_pow2_le (by decide))
    exact oj_div_le_left (by decide) (by decide) h1000
  have h1 := rat_mul_le_mul_of_nonneg_left heps hk0
  have h2 := rat_mul_le_mul_of_nonneg_right hkm
    (oj_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 1000))
  have hR : 1000 * m * ((1 : Rat) / 1000) = m := by
    rw [oj_mul_div_assoc, Rat.mul_one, Rat.mul_comm 1000 m, oj_mul_div_cancel_r (by decide)]
  exact Rat.le_trans h1 (hR ▸ h2)
private theorem oj_ring_miter_q (e d M : Rat) :
    e * 9 + e + 10 * e = 20 * e ∧
    e * 10 + e + 20 * e = 31 * e ∧
    d * (31 * e) * (M / 2) = (31 : Rat) / 2 * e * d * M ∧
    (17 : Rat) - (1 + (31 : Rat) / 2) = (1 : Rat) / 2 ∧
    (d - 31 * e) - d / 2 = d / 2 - 31 * e := by
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩
private theorem oj_ring_miter_s (s q qx a : Rat) :
    s * q - qx * a = s * (q - qx) + (s - a) * qx := by grind
private theorem oj_ring_miter_aux (D u : Rat) :
    D / 2 * 4 = 2 * D ∧
    10 * D + 10 * u + 2 * D = 12 * D + 10 * u ∧
    1 * D + 4 * u + 2 * D = 3 * D + 4 * u ∧
    2 * D + u + (3 * D + 4 * u) = 5 * D + 5 * u := by
  exact ⟨by grind, by grind, by grind, by grind⟩
private theorem oj_ring_div2 (e B u : Rat) :
    (1 + 12 * e * B + 8 * u) / 2 = (1 : Rat) / 2 + 6 * e * B + 4 * u := by grind
private theorem oj_fadd_fmul_alg (A P e u : Rat) :
    e * (A + (1 + e) * P + u) + u + (e * P + u) = e * (A + (2 + e) * P) + (2 + e) * u := by grind
private theorem oj_ring_miter_sqdiff (e D u : Rat) :
    5 * (17 * e * D + u) + (4 * e + u) * (D / 2) =
      87 * e * D + 5 * u + u * (D / 2) := by grind
private theorem oj_ring_miter_sqdiff2 (e D u : Rat) :
    87 * e * D + 6 * u + e * D = 88 * e * D + 6 * u := by grind
private theorem oj_ring_miter_rnsq (e D u : Rat) :
    e * (10 * D + 5 * u) + u = 10 * e * D + (5 * e * u + u) := by grind
private theorem oj_ring_miter_prod (e D u : Rat) :
    10 * e * D + 4 * u + (88 * e * D + 6 * u) = 98 * e * D + 10 * u := by grind
private theorem oj_ring_miter_fin (V D e u : Rat) :
    e * (V + 12 * D + 11 * u) + u + (98 * e * D + 10 * u) =
      e * V + 110 * e * D + (11 * e * u + 11 * u) := by grind
private theorem oj_ring_sq_d (B e u : Rat) :
    e * (2 * ((1 + e) * B + u)) + u + (e * B + u + (e * B + u)) =
      (4 + 2 * e) * e * B + (3 + 2 * e) * u := by grind
private theorem oj_ring_sq_fin (B e u : Rat) :
    e * (5 * B + 5 * u) + u + (e * B + u + ((4 + 2 * e) * e * B + (3 + 2 * e) * u)) =
      (10 + 2 * e) * e * B + (5 + 7 * e) * u := by grind
private theorem oj_ring_sq_mid (B e u : Rat) :
    (1 : Rat) / 2 + (e * B + u) + ((1 : Rat) / 2 + (11 * e * B + 6 * u)) =
      1 + 12 * e * B + 7 * u := by grind
private theorem oj_ring_sq_mid_num (x1 x2 a b : Rat) :
    (x1 - a) + (x2 - (b + (b - a))) = (x1 + x2) - 2 * b := by grind
private theorem oj_ring_rd_comb (B e u : Rat) :
    e * (2 * ((1 + e) * B + u)) + u + (2 * e * B + 2 * u) =
      (4 + 2 * e) * e * B + (3 + 2 * e) * u := by grind
private theorem oj_rn_abs_le {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {q : Rat}
    (hb : ratAbs q ≤ f64MaxFinite) :
    ratAbs (rn q) ≤ (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
  have h1 := Rat.le_trans (oj_sub_add (rn q) q ▸ ratAbs_add_le (rn q - q) q)
    (rat_add_le_add (hrn.err_bound q hb) (Rat.le_refl : ratAbs q ≤ ratAbs q))
  have hR : f64Eps * ratAbs q + f64SubnormalHalfUlp + ratAbs q =
      (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
    rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc,
      Rat.add_comm (f64Eps * _), Rat.add_mul, Rat.one_mul]
  rwa [hR] at h1
private theorem oj_fadd_fmul_err {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) (a b c : Rat)
    (hbc : ratAbs (b * c) ≤ f64MaxFinite)
    (hsum : ratAbs (a + fmul64 rn b c) ≤ f64MaxFinite) :
    ratAbs (fadd64 rn a (fmul64 rn b c) - (a + b * c)) ≤
      f64Eps * (ratAbs a + (2 + f64Eps) * ratAbs (b * c)) +
        (2 + f64Eps) * f64SubnormalHalfUlp := by
  unfold fmul64 at hsum; unfold fadd64 fmul64
  have hp := hrn.err_bound (b * c) hbc
  have hp_abs := oj_rn_abs_le hrn hbc
  have hs_err := hrn.err_bound (a + rn (b * c)) hsum
  have hs_abs : ratAbs (a + rn (b * c)) ≤
      ratAbs a + (1 + f64Eps) * ratAbs (b * c) + f64SubnormalHalfUlp := by
    have h1 := Rat.le_trans (ratAbs_add_le a (rn (b * c))) (rat_add_le_add Rat.le_refl hp_abs)
    rwa [← Rat.add_assoc] at h1
  have htri : ratAbs (rn (a + rn (b * c)) - (a + b * c)) ≤
      ratAbs (rn (a + rn (b * c)) - (a + rn (b * c))) + ratAbs (rn (b * c) - b * c) := by
    have he : (a + rn (b * c)) - (a + b * c) = rn (b * c) - b * c := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc a, Rat.add_left_comm (rn (b * c)) (-a), ← Rat.add_assoc a (-a),
        Rat.add_neg_cancel, Rat.zero_add]
    rw [← he]; exact oj_abs_tri _ _ _
  have h1 := Rat.le_trans hs_err
    (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hs_abs oj_f64Eps_nn) Rat.le_refl)
  have htot := Rat.le_trans htri (rat_add_le_add h1 hp)
  exact oj_fadd_fmul_alg (ratAbs a) (ratAbs (b * c)) f64Eps f64SubnormalHalfUlp ▸ htot
private theorem oj_abs_sub_zero_tri {a b x y : Rat} (h1 : ratAbs (a - b) ≤ x) (h2 : ratAbs b ≤ y) :
    ratAbs a ≤ x + y := by
  have ht := oj_abs_tri a b 0; rw [oj_sub_zero, oj_sub_zero] at ht
  exact Rat.le_trans ht (rat_add_le_add h1 h2)

public section

/-! ## 1. IEEE-754 + `Point64` Rounding Bounds for `DoBevel`, `DoMiter`, `DoSquare`, `DoRound` -/

/-- IEEE-754 + `Point64` rounding envelope for `GetPerpendic` and `DoBevel`. -/
theorem getPerpendicF64_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : PointI64) (n : VecQ) (delta : Rat)
    (hvx : v.x.toInt.natAbs ≤ 2^52) (hvy : v.y.toInt.natAbs ≤ 2^52)
    (hnx : ratAbs n.x ≤ 2) (hny : ratAbs n.y ≤ 2) (hd : ratAbs delta ≤ ((2^50 : Nat) : Rat)) :
    let p := getPerpendicF64 rn v n delta
    let ex := (v.x.toInt : Rat) + n.x * delta
    let ey := (v.y.toInt : Rat) + n.y * delta
    let εx := f64Eps * (ratAbs (v.x.toInt : Rat) + (2 + f64Eps) * ratAbs (n.x * delta)) +
              (2 + f64Eps) * f64SubnormalHalfUlp
    let εy := f64Eps * (ratAbs (v.y.toInt : Rat) + (2 + f64Eps) * ratAbs (n.y * delta)) +
              (2 + f64Eps) * f64SubnormalHalfUlp
    ratAbs ((p.x : Rat) - ex) ≤ (1 : Rat) / 2 + εx ∧
    ratAbs ((p.y : Rat) - ey) ≤ (1 : Rat) / 2 + εy ∧
    ((p.x : Rat) - ex) * ((p.x : Rat) - ex) + ((p.y : Rat) - ey) * ((p.y : Rat) - ey) ≤
      ((1 : Rat) / 2 + εx) * ((1 : Rat) / 2 + εx) +
      ((1 : Rat) / 2 + εy) * ((1 : Rat) / 2 + εy) := by
  have hterm_max : ∀ (a c : Rat), ratAbs a ≤ ((2^52 : Nat) : Rat) → ratAbs c ≤ 2 →
      ratAbs (c * delta) ≤ f64MaxFinite ∧ ratAbs (a + fmul64 rn c delta) ≤ f64MaxFinite := by
    intro a c ha hc
    have hcd : ratAbs (c * delta) ≤ ((2^51 : Nat) : Rat) := by
      rw [ratAbs_mul]
      have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hc (ratAbs_nonneg delta))
        (rat_mul_le_mul_of_nonneg_left hd (by decide : (0 : Rat) ≤ 2))
      exact oj_two_mul_pow2 50 ▸ h1
    have hcd_max := Rat.le_trans hcd (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
    refine ⟨hcd_max, ?_⟩
    unfold fmul64
    have hp := Rat.le_trans (oj_rn_abs_le hrn hcd_max)
      (rat_add_le_add
        (rat_mul_le_mul_of_nonneg_right (rat_add_le_add Rat.le_refl oj_f64Eps_le_one)
          (ratAbs_nonneg _))
        (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one))
    have hp2 : ratAbs (rn (c * delta)) ≤ ((2^52 : Nat) : Rat) + 1 := by
      have h11 : (1 : Rat) + 1 = 2 := (Rat.intCast_add 1 1).symm
      exact Rat.le_trans hp (rat_add_le_add (h11 ▸ oj_two_mul_pow2 51 ▸
        rat_mul_le_mul_of_nonneg_left hcd (by decide : (0 : Rat) ≤ 2)) Rat.le_refl)
    have hsum := Rat.le_trans (ratAbs_add_le a (rn (c * delta))) (rat_add_le_add ha hp2)
    have h54 : ((2^52 : Nat) : Rat) + (((2^52 : Nat) : Rat) + 1) ≤ ((2^54 : Nat) : Rat) := by
      rw [← Rat.add_assoc, oj_pow2_add_same 52, ← oj_pow2_add_same 53]
      exact rat_add_le_add Rat.le_refl (Rat.natCast_le_natCast.mpr (Nat.two_pow_pos 53))
    exact Rat.le_trans hsum (Rat.le_trans h54
      (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max))
  have hbx := hterm_max (v.x.toInt : Rat) n.x (oj_abs_int_le hvx) hnx
  have hby := hterm_max (v.y.toInt : Rat) n.y (oj_abs_int_le hvy) hny
  unfold getPerpendicF64
  rw [hrn.exact_int v.x.toInt (Nat.le_trans hvx (by decide : 2^52 ≤ 2^53)),
      hrn.exact_int v.y.toInt (Nat.le_trans hvy (by decide : 2^52 ≤ 2^53))]
  exact roundPtToPoint64_tri _ _ _ _ _ _ v.z.toInt
    (oj_fadd_fmul_err hrn _ _ _ hbx.1 hbx.2) (oj_fadd_fmul_err hrn _ _ _ hby.1 hby.2)

private theorem f64_miter_q_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (nk nj : VecQ) (delta miterLimit : Rat)
    (hnkx : ratAbs nk.x ≤ 2) (hnky : ratAbs nk.y ≤ 2)
    (hnjx : ratAbs nj.x ≤ 2) (hnjy : ratAbs nj.y ≤ 2)
    (hd : ratAbs delta ≤ ((2^40 : Nat) : Rat))
    (hML1 : 1 ≤ miterLimit) (hMLhi : miterLimit ≤ ((2^12 : Nat) : Rat))
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj) :
    let cosA := fadd64 rn (fmul64 rn nk.x nj.x) (fmul64 rn nk.y nj.y)
    let denom := fadd64 rn cosA 1
    let q := fdiv64 rn delta denom
    let denEx := 1 + nk.dot nj
    let qEx := delta / denEx
    let ML4 := miterLimit * miterLimit * miterLimit * miterLimit
    0 < denEx ∧ 1 / denEx ≤ miterLimit * miterLimit / 2 ∧
    ratAbs (q - qEx) ≤ 17 * f64Eps * ratAbs delta * ML4 + f64SubnormalHalfUlp := by
  have hML_pos : 0 < miterLimit := rat_lt_of_lt_of_le (by decide) hML1
  have hML2_ge1 : 1 ≤ miterLimit * miterLimit := by
    have h := oj_sq_le_sq (by decide : (0 : Rat) ≤ 1) hML1; rwa [Rat.one_mul] at h
  have hML2_le : miterLimit * miterLimit ≤ ((2^24 : Nat) : Rat) := by
    have h := oj_sq_le_sq (Rat.le_of_lt hML_pos) hMLhi; rwa [← rat_pow2_mul] at h
  have hML2_le_ML4 : miterLimit * miterLimit ≤
    miterLimit * miterLimit * miterLimit * miterLimit := by
    have h := rat_mul_le_mul_of_nonneg_left hML2_ge1 (Rat.le_trans (by decide) hML2_ge1)
    rwa [Rat.mul_one, ← Rat.mul_assoc] at h
  have h10_max : (10 : Rat) ≤ f64MaxFinite :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (by decide : 10 ≤ 2^4))
      (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
  have hprod_le4 : ∀ a b : Rat, ratAbs a ≤ 2 → ratAbs b ≤ 2 → ratAbs (a * b) ≤ 4 := by
    intro a b ha hb; rw [ratAbs_mul]
    have h := Rat.le_trans (rat_mul_le_mul_of_nonneg_right ha (ratAbs_nonneg b))
      (rat_mul_le_mul_of_nonneg_left hb (by decide : (0 : Rat) ≤ 2))
    rwa [show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm] at h
  have hp1_le := hprod_le4 nk.x nj.x hnkx hnjx
  have hp2_le := hprod_le4 nk.y nj.y hnky hnjy
  let p1 := fmul64 rn nk.x nj.x; let p2 := fmul64 rn nk.y nj.y
  have hprod_err : ∀ a b : Rat, ratAbs a ≤ 2 → ratAbs b ≤ 2 →
      ratAbs (fmul64 rn a b - a * b) ≤ 5 * f64Eps := fun a b ha hb => by
    have hp := hprod_le4 a b ha hb
    have h1 := Rat.le_trans (hrn.err_bound (a * b)
      (Rat.le_trans hp (Rat.le_trans (by decide : (4 : Rat) ≤ 10) h10_max)))
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hp oj_f64Eps_nn) oj_f64Sub_le_eps)
    rwa [show f64Eps * 4 + f64Eps = 5 * f64Eps by grind] at h1
  have hp1_err := hprod_err nk.x nj.x hnkx hnjx
  have hp2_err := hprod_err nk.y nj.y hnky hnjy
  have hp12_diff : ratAbs ((p1 + p2) - nk.dot nj) ≤ 10 * f64Eps := by
    have he : (p1 + p2) - nk.dot nj = (p1 - nk.x * nj.x) + (p2 - nk.y * nj.y) := by
      unfold VecQ.dot; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; exact oj_add4 ..
    have h := Rat.le_trans (he ▸ ratAbs_add_le _ _) (rat_add_le_add hp1_err hp2_err)
    rwa [← Rat.add_mul, show (5 : Rat) + 5 = 10 from (Rat.intCast_add 5 5).symm] at h
  have hdot_le8 : ratAbs (nk.dot nj) ≤ 8 := by
    unfold VecQ.dot
    have he : (4 : Rat) + 4 = 8 := (Rat.intCast_add 4 4).symm
    exact he ▸ Rat.le_trans (ratAbs_add_le _ _) (rat_add_le_add hp1_le hp2_le)
  have hp12_le9 : ratAbs (p1 + p2) ≤ 9 := by
    have h1 := oj_abs_sub_zero_tri hp12_diff hdot_le8
    have h10u : 10 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
    have h9 : (1 : Rat) + 8 = 9 := (Rat.intCast_add 1 8).symm
    exact Rat.le_trans h1 (h9 ▸ rat_add_le_add h10u Rat.le_refl)
  let cosA := fadd64 rn p1 p2
  have hcos_err : ratAbs (cosA - nk.dot nj) ≤ 20 * f64Eps := by
    have h1 := Rat.le_trans (oj_abs_tri cosA (p1 + p2) (nk.dot nj))
      (rat_add_le_add (hrn.err_bound (p1 + p2)
        (Rat.le_trans hp12_le9 (Rat.le_trans (by decide : (9 : Rat) ≤ 10) h10_max))) hp12_diff)
    have h2 := Rat.le_trans h1
      (rat_add_le_add
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hp12_le9 oj_f64Eps_nn) oj_f64Sub_le_eps)
        Rat.le_refl)
    rwa [(oj_ring_miter_q f64Eps 0 0).1] at h2
  have hcos_p1_le10 : ratAbs (cosA + 1) ≤ 10 := by
    have h0 := oj_abs_sub_zero_tri hcos_err hdot_le8
    have ha1 : ratAbs (1 : Rat) = 1 := ratAbs_of_nonneg (by decide)
    have h1 := Rat.le_trans (ratAbs_add_le cosA 1) (rat_add_le_add h0 Rat.le_refl)
    rw [ha1] at h1
    have h20 : 20 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
    have h10 : (1 : Rat) + 8 + 1 = 10 := by
      rw [show (1 : Rat) + 8 = 9 from (Rat.intCast_add 1 8).symm]
      exact (Rat.intCast_add 9 1).symm
    exact Rat.le_trans h1 (h10 ▸ rat_add_le_add (rat_add_le_add h20 Rat.le_refl) Rat.le_refl)
  let denom := fadd64 rn cosA 1; let denEx := 1 + nk.dot nj
  have hden_err : ratAbs (denom - denEx) ≤ 31 * f64Eps := by
    have he : (cosA + 1) - denEx = cosA - nk.dot nj := by
      dsimp only [denEx]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc cosA 1 (-1 + -nk.dot nj), ← Rat.add_assoc 1 (-1),
        Rat.add_neg_cancel, Rat.zero_add]
    have h1 := Rat.le_trans (oj_abs_tri denom (cosA + 1) denEx)
      (rat_add_le_add (hrn.err_bound (cosA + 1) (Rat.le_trans hcos_p1_le10 h10_max))
        (he ▸ hcos_err))
    have h2 := Rat.le_trans h1
      (rat_add_le_add
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hcos_p1_le10 oj_f64Eps_nn) oj_f64Sub_le_eps)
        Rat.le_refl)
    rwa [(oj_ring_miter_q f64Eps 0 0).2.1] at h2
  have hdenEx_ge : (1 : Rat) / ((2^23 : Nat) : Rat) ≤ denEx := by
    have h1 := oj_div_le_left (by decide : (0 : Rat) ≤ 2) (Rat.mul_pos hML_pos hML_pos) hML2_le
    have hL : 2 / ((2^24 : Nat) : Rat) = (1 : Rat) / ((2^23 : Nat) : Rat) := by
      rw [← oj_two_mul_pow2 23, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul,
        Rat.mul_comm ((2^23 : Nat) : Rat)⁻¹ (2 : Rat)⁻¹, ← Rat.mul_assoc,
        Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
    exact Rat.le_trans (hL ▸ h1) hgate
  have hdenEx_pos : 0 < denEx :=
    rat_lt_of_lt_of_le (oj_div_pos (by decide) (rat_pow2_pos 23)) hdenEx_ge
  have hden_ge : denEx / 2 ≤ denom := by
    have h31 : 31 * f64Eps ≤ (1 : Rat) / ((2^24 : Nat) : Rat) := by
      have h1 : 31 * f64Eps ≤ ((2^5 : Nat) : Rat) / ((2^53 : Nat) : Rat) := by
        unfold f64Eps; rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        exact rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide : 31 ≤ 2^5))
          (Rat.le_of_lt (Rat.inv_pos.mpr (rat_pow2_pos 53)))
      have h2 : ((2^5 : Nat) : Rat) / ((2^53 : Nat) : Rat) = (1 : Rat) / ((2^48 : Nat) : Rat) := by
        rw [show ((2^53 : Nat) : Rat) = ((2^5 : Nat) : Rat) * ((2^48 : Nat) : Rat) from
              rat_pow2_mul 5 48,
            Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul,
            Rat.mul_comm ((2^48 : Nat) : Rat)⁻¹ _, ← Rat.mul_assoc,
            Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (rat_pow2_pos 5)), Rat.one_mul]
      exact Rat.le_trans h1 (h2 ▸ rat_inv_pow2_le (by decide))
    have h2 := oj_div_le_right hdenEx_ge (by decide : (0 : Rat) < 2)
    have hL2 : (1 : Rat) / ((2^23 : Nat) : Rat) / 2 = (1 : Rat) / ((2^24 : Nat) : Rat) := by
      rw [← oj_two_mul_pow2 23, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
        Rat.inv_mul_rev]
    have h31' := Rat.le_trans h31 (hL2 ▸ h2)
    have hstep2 : denEx / 2 ≤ denEx - 31 * f64Eps := (Rat.le_iff_sub_nonneg _ _).mpr
      ((oj_ring_miter_q f64Eps denEx 0).2.2.2.2.symm ▸ (Rat.le_iff_sub_nonneg _ _).mp h31')
    exact Rat.le_trans hstep2 (oj_abs_sub_bounds hden_err).1
  have hden_pos : 0 < denom := rat_lt_of_lt_of_le (oj_div_pos hdenEx_pos (by decide)) hden_ge
  have hinv_denEx : 1 / denEx ≤ miterLimit * miterLimit / 2 := by
    have h1 := oj_div_le_left (by decide : (0 : Rat) ≤ 1)
      (oj_div_pos (by decide) (Rat.mul_pos hML_pos hML_pos)) hgate
    have hR : 1 / (2 / (miterLimit * miterLimit)) = miterLimit * miterLimit / 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.one_mul, Rat.div_def]
    rwa [hR] at h1
  have hinv_den : 1 / denom ≤ miterLimit * miterLimit := by
    have h1 := oj_div_le_left (by decide : (0 : Rat) ≤ 1)
      (oj_div_pos hdenEx_pos (by decide)) hden_ge
    have hR : 1 / (denEx / 2) = 2 * (1 / denEx) := by
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.one_mul, Rat.div_def,
        Rat.one_mul]
    have h2 := rat_mul_le_mul_of_nonneg_left hinv_denEx (by decide : (0 : Rat) ≤ 2)
    rw [oj_mul_div_cancel (by decide : (2 : Rat) ≠ 0)] at h2
    exact Rat.le_trans (hR ▸ h1) h2
  have hdd_max : ratAbs (delta / denom) ≤ f64MaxFinite := by
    rw [oj_abs_div_pos hden_pos, Rat.div_def]
    have hinv_d' : denom⁻¹ ≤ miterLimit * miterLimit := by
      rwa [Rat.div_def, Rat.one_mul] at hinv_den
    have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_left hinv_d' (ratAbs_nonneg delta))
      (Rat.le_trans (rat_mul_le_mul_of_nonneg_right hd (Rat.le_trans (by decide) hML2_ge1))
        (rat_mul_le_mul_of_nonneg_left hML2_le (Rat.le_of_lt (rat_pow2_pos 40))))
    rw [← rat_pow2_mul] at h1
    exact Rat.le_trans h1 (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
  refine ⟨hdenEx_pos, hinv_denEx, ?_⟩
  let q := fdiv64 rn delta denom; let qEx := delta / denEx
  have hdiv_diff : ratAbs (delta / denom - qEx) ≤
      (31 : Rat) / 2 * f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit *
        miterLimit) := by
    have he : delta / denom - delta / denEx = delta * (denEx - denom) / (denom * denEx) := by
      have hm : (delta / denom - delta / denEx) * (denom * denEx) = delta * (denEx - denom) := by
        rw [oj_sub_mul, ← Rat.mul_assoc (delta / denom) denom denEx,
          oj_div_cancel (rat_ne_zero_of_pos hden_pos), Rat.mul_comm denom denEx,
          ← Rat.mul_assoc (delta / denEx) denEx denom,
          oj_div_cancel (rat_ne_zero_of_pos hdenEx_pos), ← oj_mul_sub]
      rw [← oj_mul_div_cancel_r (a := delta / denom - delta / denEx)
        (rat_ne_zero_of_pos (Rat.mul_pos hden_pos hdenEx_pos)), hm]
    rw [show qEx = delta / denEx from rfl, he, oj_abs_div_pos (Rat.mul_pos hden_pos hdenEx_pos),
      ratAbs_mul, show ratAbs (denEx - denom) = ratAbs (denom - denEx) by
        rw [← Rat.neg_sub denom denEx, ratAbs_neg]]
    have h1 := oj_div_le_right (rat_mul_le_mul_of_nonneg_left hden_err (ratAbs_nonneg delta))
      (Rat.mul_pos hden_pos hdenEx_pos)
    have hinv2 : 1 / (denom * denEx) ≤ miterLimit * miterLimit * miterLimit * miterLimit / 2 := by
      have hmul := Rat.le_trans
        (rat_mul_le_mul_of_nonneg_right hinv_den (oj_div_nonneg (by decide) hdenEx_pos))
        (rat_mul_le_mul_of_nonneg_left hinv_denEx (Rat.le_trans (by decide) hML2_ge1))
      rwa [oj_div_mul_div, Rat.one_mul, oj_mul_div_assoc, ← Rat.mul_assoc] at hmul
    have h2 := rat_mul_le_mul_of_nonneg_left hinv2
      (Rat.mul_nonneg (ratAbs_nonneg delta)
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 31) oj_f64Eps_nn))
    have hL2 : ratAbs delta * (31 * f64Eps) * (1 / (denom * denEx)) =
        ratAbs delta * (31 * f64Eps) / (denom * denEx) := by rw [oj_mul_div_assoc, Rat.mul_one]
    exact Rat.le_trans h1
      (hL2 ▸ (oj_ring_miter_q f64Eps (ratAbs delta)
        (miterLimit * miterLimit * miterLimit * miterLimit)).2.2.1 ▸ h2)
  have hq_rn : ratAbs (q - delta / denom) ≤
      f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) +
        f64SubnormalHalfUlp := by
    have h1 := hrn.err_bound (delta / denom) hdd_max
    rw [oj_abs_div_pos hden_pos] at h1
    have h2 : ratAbs delta / denom ≤
        ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) := by
      have hm := rat_mul_le_mul_of_nonneg_left
        (Rat.le_trans hinv_den hML2_le_ML4) (ratAbs_nonneg delta)
      rwa [oj_mul_div_assoc, Rat.mul_one] at hm
    have h3 := rat_add_le_add (rat_mul_le_mul_of_nonneg_left h2 oj_f64Eps_nn)
      (Rat.le_refl (a := f64SubnormalHalfUlp))
    rw [← Rat.mul_assoc] at h3
    exact Rat.le_trans h1 h3
  have htri := Rat.le_trans (oj_abs_tri q (delta / denom) qEx) (rat_add_le_add hq_rn hdiv_diff)
  have h17 : (1 : Rat) + (31 : Rat) / 2 ≤ 17 := (Rat.le_iff_sub_nonneg _ _).mpr
    ((oj_ring_miter_q 0 0 0).2.2.2.1.symm ▸ oj_div_nonneg (by decide) (by decide))
  have hml4_nn : 0 ≤ f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) :=
    Rat.mul_nonneg (Rat.mul_nonneg oj_f64Eps_nn (ratAbs_nonneg delta))
      (Rat.le_trans (by decide) (Rat.le_trans hML2_ge1 hML2_le_ML4))
  have hstep := rat_mul_le_mul_of_nonneg_right h17 hml4_nn
  rw [Rat.add_mul, Rat.one_mul, ← Rat.mul_assoc ((31 : Rat) / 2), ← Rat.mul_assoc ((31 : Rat) / 2),
    ← Rat.mul_assoc 17, ← Rat.mul_assoc 17] at hstep
  have hre : f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) +
      f64SubnormalHalfUlp +
      (31 : Rat) / 2 * f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) =
      (f64Eps * ratAbs delta * (miterLimit * miterLimit * miterLimit * miterLimit) +
       (31 : Rat) / 2 * f64Eps * ratAbs delta *
         (miterLimit * miterLimit * miterLimit * miterLimit)) + f64SubnormalHalfUlp := by
    rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc]
  rw [hre] at htri
  exact Rat.le_trans htri (rat_add_le_add hstep Rat.le_refl)

/-- IEEE-754 + `Point64` rounding envelope for `DoMiter`. -/
theorem doMiterF64_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : PointI64) (nk nj : VecQ) (delta miterLimit : Rat)
    (hvx : v.x.toInt.natAbs ≤ 2^52) (hvy : v.y.toInt.natAbs ≤ 2^52)
    (hnkx : ratAbs nk.x ≤ 2) (hnky : ratAbs nk.y ≤ 2)
    (hnjx : ratAbs nj.x ≤ 2) (hnjy : ratAbs nj.y ≤ 2)
    (hd : ratAbs delta ≤ ((2^40 : Nat) : Rat))
    (hML1 : 1 ≤ miterLimit) (hMLhi : miterLimit ≤ ((2^12 : Nat) : Rat))
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj) :
    let p := doMiterF64 rn v nk nj delta
    let M := doMiterQ v.toVecQ nk nj delta
    let ML4 := miterLimit * miterLimit * miterLimit * miterLimit
    let εx := f64Eps * ratAbs (v.x.toInt : Rat) + 120 * f64Eps * ratAbs delta * ML4 +
              16 * f64SubnormalHalfUlp
    let εy := f64Eps * ratAbs (v.y.toInt : Rat) + 120 * f64Eps * ratAbs delta * ML4 +
              16 * f64SubnormalHalfUlp
    ratAbs ((p.x : Rat) - M.x) ≤ (1 : Rat) / 2 + εx ∧
    ratAbs ((p.y : Rat) - M.y) ≤ (1 : Rat) / 2 + εy ∧
    ((p.x : Rat) - M.x) * ((p.x : Rat) - M.x) + ((p.y : Rat) - M.y) * ((p.y : Rat) - M.y) ≤
      ((1 : Rat) / 2 + εx) * ((1 : Rat) / 2 + εx) +
      ((1 : Rat) / 2 + εy) * ((1 : Rat) / 2 + εy) := by
  rcases f64_miter_q_bounds rn hrn nk nj delta miterLimit hnkx hnky hnjx hnjy hd hML1 hMLhi hgate
    with ⟨hdenEx_pos, hinv_denEx, hq_err⟩
  let cosA := fadd64 rn (fmul64 rn nk.x nj.x) (fmul64 rn nk.y nj.y)
  let denom := fadd64 rn cosA 1
  let q := fdiv64 rn delta denom
  let denEx := 1 + nk.dot nj
  let qEx := delta / denEx
  let ML4 := miterLimit * miterLimit * miterLimit * miterLimit
  have hML_pos : 0 < miterLimit := rat_lt_of_lt_of_le (by decide) hML1
  have hML2_ge1 : 1 ≤ miterLimit * miterLimit := by
    have h := oj_sq_le_sq (by decide : (0 : Rat) ≤ 1) hML1; rwa [Rat.one_mul] at h
  have hML2_le : miterLimit * miterLimit ≤ ((2^24 : Nat) : Rat) := by
    have h := oj_sq_le_sq (Rat.le_of_lt hML_pos) hMLhi; rwa [← rat_pow2_mul] at h
  have hML4_le : ML4 ≤ ((2^48 : Nat) : Rat) := by
    have h := oj_sq_le_sq (Rat.le_trans (by decide) hML2_ge1) hML2_le
    rwa [← Rat.mul_assoc, ← rat_pow2_mul] at h
  have hML2_le_ML4 : miterLimit * miterLimit ≤ ML4 := by
    have h := rat_mul_le_mul_of_nonneg_left hML2_ge1 (Rat.le_trans (by decide) hML2_ge1)
    rwa [Rat.mul_one, ← Rat.mul_assoc] at h
  have hML4_nn : 0 ≤ ML4 := Rat.le_trans (by decide) (Rat.le_trans hML2_ge1 hML2_le_ML4)
  have hdML4_nn : 0 ≤ ratAbs delta * ML4 := Rat.mul_nonneg (ratAbs_nonneg delta) hML4_nn
  have hdML4_le : ratAbs delta * ML4 ≤ ((2^88 : Nat) : Rat) := by
    have h := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hd hML4_nn)
      (rat_mul_le_mul_of_nonneg_left hML4_le (Rat.le_of_lt (rat_pow2_pos 40)))
    rwa [← rat_pow2_mul] at h
  have h10_max : (10 : Rat) ≤ f64MaxFinite :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (by decide : 10 ≤ 2^4))
      (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
  have haxis : ∀ (vc : Int) (ak aj : Rat),
      vc.natAbs ≤ 2^52 → ratAbs ak ≤ 2 → ratAbs aj ≤ 2 →
      ratAbs (fadd64 rn (vc : Rat) (fmul64 rn (fadd64 rn ak aj) q) - ((vc : Rat) + qEx * (ak +
        aj))) ≤
        f64Eps * ratAbs (vc : Rat) + 120 * f64Eps * ratAbs delta * ML4 + 16 *
          f64SubnormalHalfUlp := by
    intro vc ak aj hvc hak haj
    have hsum_le4 : ratAbs (ak + aj) ≤ 4 :=
      Rat.le_trans (ratAbs_add_le ak aj) (oj_add_le_eq hak haj (Rat.intCast_add 2 2).symm)
    let s := fadd64 rn ak aj
    have hs_err : ratAbs (s - (ak + aj)) ≤ 4 * f64Eps + f64SubnormalHalfUlp := by
      have h := hrn.err_bound (ak + aj)
        (Rat.le_trans hsum_le4 (Rat.le_trans (by decide : (4 : Rat) ≤ 10) h10_max))
      have h1 := Rat.le_trans h
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsum_le4 oj_f64Eps_nn) Rat.le_refl)
      rwa [Rat.mul_comm f64Eps 4] at h1
    have hs_le5 : ratAbs s ≤ 5 := by
      have h1 := oj_abs_sub_zero_tri hs_err hsum_le4
      have h5u : 4 * f64Eps + f64SubnormalHalfUlp ≤ 1 := by
        have h5 : 5 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
        have he : 4 * f64Eps + f64Eps = 5 * f64Eps := by
          conv => lhs; arg 2; rw [← Rat.one_mul f64Eps]
          rw [← Rat.add_mul, show (4 : Rat) + 1 = 5 from (Rat.intCast_add 4 1).symm]
        exact Rat.le_trans (rat_add_le_add Rat.le_refl oj_f64Sub_le_eps) (he ▸ h5)
      exact Rat.le_trans h1 (oj_add_le_eq h5u Rat.le_refl (Rat.intCast_add 1 4).symm)
    have hqEx_le : ratAbs qEx ≤ ratAbs delta * ML4 / 2 := by
      rw [show qEx = delta / denEx from rfl, oj_abs_div_pos hdenEx_pos]
      have h := rat_mul_le_mul_of_nonneg_left
        (Rat.le_trans hinv_denEx (oj_div_le_right hML2_le_ML4 (by decide)))
        (ratAbs_nonneg delta)
      rwa [oj_mul_div_assoc (ratAbs delta) 1, Rat.mul_one, oj_mul_div_assoc] at h
    have hq_le : ratAbs q ≤ 2 * ratAbs delta * ML4 + f64SubnormalHalfUlp := by
      have h1 := oj_abs_sub_zero_tri hq_err hqEx_le
      have h17d : 17 * f64Eps * ratAbs delta * ML4 ≤ ratAbs delta * ML4 := by
        have h := rat_mul_le_mul_of_nonneg_right
          (oj_f64Eps_mul_le (k := 17) (m := 1) (by decide) (by rw [Rat.mul_one]; decide))
          hdML4_nn
        rwa [Rat.one_mul, ← Rat.mul_assoc] at h
      have h2 := Rat.le_trans h1 (rat_add_le_add (rat_add_le_add h17d Rat.le_refl) Rat.le_refl)
      have hhalf_le : ratAbs delta * ML4 / 2 ≤ ratAbs delta * ML4 := by
        have h := oj_div_le_left hdML4_nn (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) ≤ 2)
        rwa [oj_div_one] at h
      have h3 := rat_add_le_add
        (Rat.le_refl (a := ratAbs delta * ML4 + f64SubnormalHalfUlp)) hhalf_le
      rw [Rat.add_assoc (ratAbs delta * ML4) f64SubnormalHalfUlp (ratAbs delta * ML4),
        Rat.add_comm f64SubnormalHalfUlp (ratAbs delta * ML4), ← Rat.add_assoc,
        ← oj_two_mul (ratAbs delta * ML4), ← Rat.mul_assoc 2] at h3
      exact Rat.le_trans h2 h3
    have hsq_le : ratAbs (s * q) ≤ 10 * ratAbs delta * ML4 + 5 * f64SubnormalHalfUlp := by
      rw [ratAbs_mul]
      have h := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hs_le5 (ratAbs_nonneg q))
        (rat_mul_le_mul_of_nonneg_left hq_le (by decide : (0 : Rat) ≤ 5))
      rwa [Rat.mul_add 5, ← Rat.mul_assoc 5 (2 * ratAbs delta) ML4, ← Rat.mul_assoc 5 2,
        show (5 : Rat) * 2 = 10 from (Rat.intCast_mul 5 2).symm] at h
    have hsq_max : ratAbs (s * q) ≤ f64MaxFinite := by
      have h10d : 10 * ratAbs delta * ML4 ≤ 10 * ((2^88 : Nat) : Rat) := by
        rw [Rat.mul_assoc 10]
        exact rat_mul_le_mul_of_nonneg_left hdML4_le (by decide : (0 : Rat) ≤ 10)
      have h1 := Rat.le_trans hsq_le (rat_add_le_add h10d
        (rat_mul_le_mul_of_nonneg_left (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one)
          (by decide : (0 : Rat) ≤ 5)))
      have hc : 10 * ((2^88 : Nat) : Rat) + 5 * 1 ≤ ((2^120 : Nat) : Rat) := by
        rw [Rat.mul_one, show (10 : Rat) = ((10 : Nat) : Rat) from rfl,
          show (5 : Rat) = ((5 : Nat) : Rat) from rfl, ← Rat.natCast_mul, ← Rat.natCast_add]
        have h92 : 10 * 2^88 + 5 ≤ 2^92 := by
          have h5 : 5 ≤ 6 * 2^88 := Nat.le_trans (by decide : 5 ≤ 6 * 1)
            (Nat.mul_le_mul_left 6 (Nat.two_pow_pos 88))
          have h16 : 16 * 2^88 = 2^92 := (Nat.pow_add 2 4 88).symm
          exact h16 ▸ (by rw [show (16 : Nat) = 10 + 6 from rfl, Nat.add_mul]
                          exact Nat.add_le_add_left h5 (10 * 2^88))
        exact Rat.natCast_le_natCast.mpr
          (Nat.le_trans h92 (Nat.pow_le_pow_right (by decide) (by decide)))
      exact Rat.le_trans h1 (Rat.le_trans hc oj_pow2_120_le_f64Max)
    have hprod_err : ratAbs (fmul64 rn s q - qEx * (ak + aj)) ≤
        98 * f64Eps * ratAbs delta * ML4 + 10 * f64SubnormalHalfUlp := by
      have hsq_diff : ratAbs (s * q - qEx * (ak + aj)) ≤
          88 * f64Eps * ratAbs delta * ML4 + 6 * f64SubnormalHalfUlp := by
        have h1 := Rat.le_trans (oj_ring_miter_s s q qEx (ak + aj) ▸ ratAbs_add_le _ _)
          (rat_add_le_add
          (by rw [ratAbs_mul]
              exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hs_le5 (ratAbs_nonneg _))
                (rat_mul_le_mul_of_nonneg_left hq_err (by decide)))
          (by rw [ratAbs_mul]
              exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hs_err (ratAbs_nonneg qEx))
                (rat_mul_le_mul_of_nonneg_left hqEx_le (Rat.add_nonneg (Rat.mul_nonneg
                  (by decide) oj_f64Eps_nn) oj_f64Sub_nn))))
        have hsub_u : f64SubnormalHalfUlp * (ratAbs delta * ML4 / 2) ≤
            f64Eps * ratAbs delta * ML4 := by
          have hm := rat_mul_le_mul_of_nonneg_right oj_f64Sub_le_eps
            (oj_div_nonneg hdML4_nn (by decide : (0 : Rat) < 2))
          have hhalf : ratAbs delta * ML4 / 2 ≤ ratAbs delta * ML4 := by
            have h := oj_div_le_left hdML4_nn (by decide : (0 : Rat) < 1)
              (by decide : (1 : Rat) ≤ 2)
            rwa [oj_div_one] at h
          exact Rat.le_trans hm
            (by rw [Rat.mul_assoc f64Eps]; exact rat_mul_le_mul_of_nonneg_left hhalf oj_f64Eps_nn)
        have hL : 5 * (17 * f64Eps * ratAbs delta * ML4 + f64SubnormalHalfUlp) +
            (4 * f64Eps + f64SubnormalHalfUlp) * (ratAbs delta * ML4 / 2) =
            87 * f64Eps * ratAbs delta * ML4 + 5 * f64SubnormalHalfUlp +
            f64SubnormalHalfUlp * (ratAbs delta * ML4 / 2) := by
          rw [Rat.mul_assoc (17 * f64Eps), Rat.mul_assoc (87 * f64Eps)]
          exact oj_ring_miter_sqdiff f64Eps (ratAbs delta * ML4) f64SubnormalHalfUlp
        have h56 : 5 * f64SubnormalHalfUlp ≤ 6 * f64SubnormalHalfUlp :=
          rat_mul_le_mul_of_nonneg_right (by decide) oj_f64Sub_nn
        have h2 := Rat.le_trans (hL ▸ h1) (rat_add_le_add (rat_add_le_add Rat.le_refl h56) hsub_u)
        have hR : 87 * f64Eps * ratAbs delta * ML4 + 6 * f64SubnormalHalfUlp +
            f64Eps * ratAbs delta * ML4 =
            88 * f64Eps * ratAbs delta * ML4 + 6 * f64SubnormalHalfUlp := by
          rw [Rat.mul_assoc (87 * f64Eps), Rat.mul_assoc f64Eps, Rat.mul_assoc (88 * f64Eps)]
          exact oj_ring_miter_sqdiff2 f64Eps (ratAbs delta * ML4) f64SubnormalHalfUlp
        rwa [hR] at h2
      have hrn_sq : ratAbs (fmul64 rn s q - s * q) ≤
          10 * f64Eps * ratAbs delta * ML4 + 4 * f64SubnormalHalfUlp := by
        have h1 := Rat.le_trans (hrn.err_bound (s * q) hsq_max)
          (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsq_le oj_f64Eps_nn) Rat.le_refl)
        have h5u : 5 * f64Eps * f64SubnormalHalfUlp ≤ 3 * f64SubnormalHalfUlp :=
          rat_mul_le_mul_of_nonneg_right (oj_f64Eps_mul_le (by decide)
            (by rw [show (1000 : Rat) * 3 = 3000 from (Rat.intCast_mul 1000 3).symm]; decide))
            oj_f64Sub_nn
        have hL : f64Eps * (10 * ratAbs delta * ML4 + 5 * f64SubnormalHalfUlp) +
            f64SubnormalHalfUlp =
            10 * f64Eps * ratAbs delta * ML4 + (5 * f64Eps * f64SubnormalHalfUlp +
              f64SubnormalHalfUlp) := by
          rw [Rat.mul_assoc 10, Rat.mul_assoc (10 * f64Eps)]
          exact oj_ring_miter_rnsq f64Eps (ratAbs delta * ML4) f64SubnormalHalfUlp
        have hR : 10 * f64Eps * ratAbs delta * ML4 + (3 * f64SubnormalHalfUlp +
            f64SubnormalHalfUlp) =
            10 * f64Eps * ratAbs delta * ML4 + 4 * f64SubnormalHalfUlp := by
          congr 1; conv => lhs; arg 2; rw [← Rat.one_mul f64SubnormalHalfUlp]
          rw [← Rat.add_mul, show (3 : Rat) + 1 = 4 from (Rat.intCast_add 3 1).symm]
        exact hR ▸ Rat.le_trans (hL ▸ h1)
          (rat_add_le_add Rat.le_refl (rat_add_le_add h5u Rat.le_refl))
      have hR : 10 * f64Eps * ratAbs delta * ML4 + 4 * f64SubnormalHalfUlp +
          (88 * f64Eps * ratAbs delta * ML4 + 6 * f64SubnormalHalfUlp) =
          98 * f64Eps * ratAbs delta * ML4 + 10 * f64SubnormalHalfUlp := by
        rw [Rat.mul_assoc (10 * f64Eps), Rat.mul_assoc (88 * f64Eps), Rat.mul_assoc (98 * f64Eps)]
        exact oj_ring_miter_prod f64Eps (ratAbs delta * ML4) f64SubnormalHalfUlp
      exact hR ▸ Rat.le_trans (oj_abs_tri (fmul64 rn s q) (s * q) (qEx * (ak + aj)))
        (rat_add_le_add hrn_sq hsq_diff)
    let pf := fmul64 rn s q
    have hpf_le : ratAbs pf ≤ 12 * ratAbs delta * ML4 + 11 * f64SubnormalHalfUlp := by
      have hqak : ratAbs (qEx * (ak + aj)) ≤ 2 * ratAbs delta * ML4 := by
        rw [ratAbs_mul]
        have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hqEx_le (ratAbs_nonneg _))
          (rat_mul_le_mul_of_nonneg_left hsum_le4
            (oj_div_nonneg hdML4_nn (by decide : (0 : Rat) < 2)))
        rwa [(oj_ring_miter_aux (ratAbs delta * ML4) 0).1, ← Rat.mul_assoc 2] at h1
      have h1 := oj_abs_sub_zero_tri hprod_err hqak
      have h98d : 98 * f64Eps * ratAbs delta * ML4 ≤ 10 * (ratAbs delta * ML4) := by
        have h := rat_mul_le_mul_of_nonneg_right
          (oj_f64Eps_mul_le (k := 98) (m := 10) (by decide)
            (by rw [show (1000 : Rat) * 10 = 10000 from (Rat.intCast_mul 1000 10).symm]; decide))
          hdML4_nn
        rwa [← Rat.mul_assoc (98 * f64Eps)] at h
      have h2 := Rat.le_trans h1 (rat_add_le_add (rat_add_le_add h98d Rat.le_refl) Rat.le_refl)
      rw [Rat.mul_assoc 2 (ratAbs delta) ML4,
        (oj_ring_miter_aux (ratAbs delta * ML4) f64SubnormalHalfUlp).2.1,
        ← Rat.mul_assoc 12] at h2
      exact Rat.le_trans h2
        (rat_add_le_add Rat.le_refl (rat_mul_le_mul_of_nonneg_right (by decide) oj_f64Sub_nn))
    have hvpf_max : ratAbs ((vc : Rat) + pf) ≤ f64MaxFinite := by
      have h12d : 12 * ratAbs delta * ML4 ≤ 12 * ((2^88 : Nat) : Rat) := by
        rw [Rat.mul_assoc 12]
        exact rat_mul_le_mul_of_nonneg_left hdML4_le (by decide : (0 : Rat) ≤ 12)
      have h1 := Rat.le_trans (ratAbs_add_le (vc : Rat) pf)
        (rat_add_le_add (oj_abs_int_le hvc) hpf_le)
      have h2 := Rat.le_trans h1 (rat_add_le_add Rat.le_refl (rat_add_le_add h12d
        (rat_mul_le_mul_of_nonneg_left (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one)
          (by decide : (0 : Rat) ≤ 11))))
      have hc : ((2^52 : Nat) : Rat) + (12 * ((2^88 : Nat) : Rat) + 11 * 1) ≤
          ((2^120 : Nat) : Rat) := by
        rw [Rat.mul_one, show (12 : Rat) = ((12 : Nat) : Rat) from rfl,
          show (11 : Rat) = ((11 : Nat) : Rat) from rfl, ← Rat.natCast_mul, ← Rat.natCast_add,
          ← Rat.natCast_add]
        have h92 : 2^52 + (12 * 2^88 + 11) ≤ 2^92 := by
          have h52 : 2^52 ≤ 2^88 := Nat.pow_le_pow_right (by decide) (by decide)
          have h11 : 11 ≤ 3 * 2^88 := Nat.le_trans (by decide : 11 ≤ 3 * 4)
            (Nat.mul_le_mul_left 3
              (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 2 ≤ 88)))
          have h16 : 16 * 2^88 = 2^92 := (Nat.pow_add 2 4 88).symm
          have hs : 2^52 + (12 * 2^88 + 11) ≤ 2^88 + (12 * 2^88 + 3 * 2^88) :=
            Nat.add_le_add h52 (Nat.add_le_add_left h11 _)
          refine Nat.le_trans hs (h16 ▸ ?_)
          rw [show (16 : Nat) = 1 + (12 + 3) from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          exact Nat.le_refl _
        exact Rat.natCast_le_natCast.mpr
          (Nat.le_trans h92 (Nat.pow_le_pow_right (by decide) (by decide)))
      exact Rat.le_trans h2 (Rat.le_trans hc oj_pow2_120_le_f64Max)
    have hadd_b : ratAbs ((vc : Rat) + pf) ≤
        ratAbs (vc : Rat) + 12 * ratAbs delta * ML4 + 11 * f64SubnormalHalfUlp := by
      have h := Rat.le_trans (ratAbs_add_le (vc : Rat) pf) (rat_add_le_add Rat.le_refl hpf_le)
      rwa [← Rat.add_assoc] at h
    have hfin := Rat.le_trans
      (oj_abs_tri (fadd64 rn (vc : Rat) pf) ((vc : Rat) + pf) ((vc : Rat) + qEx * (ak + aj)))
      (rat_add_le_add (hrn.err_bound ((vc : Rat) + pf) hvpf_max)
        (by have he : ((vc : Rat) + pf) - ((vc : Rat) + qEx * (ak + aj)) =
              pf - qEx * (ak + aj) := by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]
              rw [Rat.add_assoc (vc : Rat) pf, Rat.add_left_comm pf (-(vc : Rat)),
                ← Rat.add_assoc (vc : Rat) (-(vc : Rat)), Rat.add_neg_cancel, Rat.zero_add]
            exact he ▸ hprod_err))
    have htot := Rat.le_trans hfin
      (rat_add_le_add (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hadd_b oj_f64Eps_nn)
        Rat.le_refl) Rat.le_refl)
    have h11u : 11 * f64Eps * f64SubnormalHalfUlp ≤ 5 * f64SubnormalHalfUlp :=
      rat_mul_le_mul_of_nonneg_right (oj_f64Eps_mul_le (by decide)
        (by rw [show (1000 : Rat) * 5 = 5000 from (Rat.intCast_mul 1000 5).symm]; decide))
        oj_f64Sub_nn
    have hL : f64Eps * (ratAbs (vc : Rat) + 12 * ratAbs delta * ML4 + 11 * f64SubnormalHalfUlp) +
        f64SubnormalHalfUlp + (98 * f64Eps * ratAbs delta * ML4 + 10 * f64SubnormalHalfUlp) =
        f64Eps * ratAbs (vc : Rat) + 110 * f64Eps * ratAbs delta * ML4 +
        (11 * f64Eps * f64SubnormalHalfUlp + 11 * f64SubnormalHalfUlp) := by
      rw [Rat.mul_assoc 12, Rat.mul_assoc (98 * f64Eps), Rat.mul_assoc (110 * f64Eps)]
      exact oj_ring_miter_fin (ratAbs (vc : Rat)) (ratAbs delta * ML4) f64Eps f64SubnormalHalfUlp
    have htot2 := Rat.le_trans (hL ▸ htot)
      (rat_add_le_add Rat.le_refl (rat_add_le_add h11u Rat.le_refl))
    rw [← Rat.add_mul 5 11 f64SubnormalHalfUlp,
      show (5 : Rat) + 11 = 16 from (Rat.intCast_add 5 11).symm] at htot2
    have h110 : 110 * f64Eps * ratAbs delta * ML4 ≤ 120 * f64Eps * ratAbs delta * ML4 := by
      rw [Rat.mul_assoc (110 * f64Eps), Rat.mul_assoc (120 * f64Eps)]
      exact rat_mul_le_mul_of_nonneg_right
        (rat_mul_le_mul_of_nonneg_right (by decide : (110 : Rat) ≤ 120) oj_f64Eps_nn) hdML4_nn
    exact Rat.le_trans htot2 (rat_add_le_add (rat_add_le_add Rat.le_refl h110) Rat.le_refl)
  unfold doMiterF64 doMiterQ PointI64.toVecQ VecQ.add VecQ.scale; dsimp only
  rw [hrn.exact_int v.x.toInt (Nat.le_trans hvx (by decide : 2^52 ≤ 2^53)),
      hrn.exact_int v.y.toInt (Nat.le_trans hvy (by decide : 2^52 ≤ 2^53)),
      Rat.add_comm (nk.dot nj) 1]
  exact roundPtToPoint64_tri _ _ _ _ _ _ v.z.toInt
    (haxis v.x.toInt nk.x nj.x hvx hnkx hnjx) (haxis v.y.toInt nk.y nj.y hvy hnky hnjy)

/-- IEEE-754 + `Point64` rounding envelope for `DoSquare` endpoints and tangent midpoint. -/
theorem doSquareF64_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : PointI64) (ptExact ptQExact : VecQ) (B : Rat)
    (hB0 : 0 ≤ B) (hBhi : B ≤ ((2^52 : Nat) : Rat))
    (hpx : ratAbs ptExact.x ≤ B) (hpy : ratAbs ptExact.y ≤ B)
    (hqx : ratAbs ptQExact.x ≤ B) (hqy : ratAbs ptQExact.y ≤ B) :
    let (p1, p2) := doSquareF64 rn v ptExact ptQExact
    let reflExact := ptExact.reflect ptQExact
    let ε1 := f64Eps * B + f64SubnormalHalfUlp
    let ε2 := 11 * f64Eps * B + 6 * f64SubnormalHalfUlp
    ratAbs ((p1.x : Rat) - ptExact.x) ≤ (1 : Rat) / 2 + ε1 ∧
    ratAbs ((p1.y : Rat) - ptExact.y) ≤ (1 : Rat) / 2 + ε1 ∧
    ratAbs ((p2.x : Rat) - reflExact.x) ≤ (1 : Rat) / 2 + ε2 ∧
    ratAbs ((p2.y : Rat) - reflExact.y) ≤ (1 : Rat) / 2 + ε2 ∧
    ratAbs (((p1.x : Rat) + (p2.x : Rat)) / 2 - ptQExact.x) ≤
      (1 : Rat) / 2 + 6 * f64Eps * B + 4 * f64SubnormalHalfUlp ∧
    ratAbs (((p1.y : Rat) + (p2.y : Rat)) / 2 - ptQExact.y) ≤
      (1 : Rat) / 2 + 6 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
  have hB_max : B ≤ f64MaxFinite :=
    Rat.le_trans hBhi (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
  have h2u : 2 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
  have h7u : 7 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
  have h1u : 1 + f64Eps ≤ 2 :=
    oj_add_le_eq Rat.le_refl oj_f64Eps_le_one (Rat.intCast_add 1 1).symm
  have hrefl1D : ∀ (a b : Rat), ratAbs a ≤ B → ratAbs b ≤ B →
      ratAbs (rn a - a) ≤ f64Eps * B + f64SubnormalHalfUlp ∧
      ratAbs (fadd64 rn (rn b) (fsub64 rn (rn b) (rn a)) - (b + (b - a))) ≤
        11 * f64Eps * B + 6 * f64SubnormalHalfUlp := by
    intro a b ha hb
    have ha_err : ratAbs (rn a - a) ≤ f64Eps * B + f64SubnormalHalfUlp :=
      Rat.le_trans (hrn.err_bound a (Rat.le_trans ha hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left ha oj_f64Eps_nn) Rat.le_refl)
    have hb_err : ratAbs (rn b - b) ≤ f64Eps * B + f64SubnormalHalfUlp :=
      Rat.le_trans (hrn.err_bound b (Rat.le_trans hb hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hb oj_f64Eps_nn) Rat.le_refl)
    have hrn_le : ∀ x : Rat, ratAbs x ≤ B →
        ratAbs (rn x) ≤ (1 + f64Eps) * B + f64SubnormalHalfUlp := fun x hx =>
      Rat.le_trans (oj_rn_abs_le hrn (Rat.le_trans hx hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hx
          (Rat.add_nonneg (by decide) oj_f64Eps_nn)) Rat.le_refl)
    have hsub_le : ratAbs (rn b - rn a) ≤ 2 * ((1 + f64Eps) * B + f64SubnormalHalfUlp) :=
      oj_two_mul _ ▸
        Rat.le_trans (oj_abs_sub_le (rn b) (rn a)) (rat_add_le_add (hrn_le b hb) (hrn_le a ha))
    have hsub_max : ratAbs (rn b - rn a) ≤ f64MaxFinite := by
      have h1 := Rat.le_trans hsub_le (rat_mul_le_mul_of_nonneg_left
        (rat_add_le_add (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1u hB0)
          (rat_mul_le_mul_of_nonneg_left hBhi (by decide : (0 : Rat) ≤ 2)))
          (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one)) (by decide : (0 : Rat) ≤ 2))
      have hc : 2 * (2 * ((2^52 : Nat) : Rat) + 1) ≤ ((2^120 : Nat) : Rat) := by
        rw [oj_two_mul_pow2 52, Rat.mul_add, oj_two_mul_pow2 53, Rat.mul_one]
        exact Rat.le_trans
          (rat_add_le_add (show ((2^(53+1) : Nat) : Rat) ≤ ((2^54 : Nat) : Rat) from Rat.le_refl)
            (Rat.natCast_le_natCast.mpr
              (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 1 ≤ 54))))
          (oj_pow2_add_same 54 ▸ rat_pow2_le (a := 55) (b := 120) (by decide))
      exact Rat.le_trans h1 (Rat.le_trans hc oj_pow2_120_le_f64Max)
    let d := fsub64 rn (rn b) (rn a)
    have hd_err : ratAbs (d - (b - a)) ≤
        (4 + 2 * f64Eps) * f64Eps * B + (3 + 2 * f64Eps) * f64SubnormalHalfUlp := by
      have h1 := Rat.le_trans (oj_abs_tri d (rn b - rn a) (b - a))
        (rat_add_le_add (Rat.le_trans (hrn.err_bound (rn b - rn a) hsub_max)
          (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsub_le oj_f64Eps_nn) Rat.le_refl))
          (by have he : (rn b - rn a) - (b - a) = (rn b - b) - (rn a - a) := by
                simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
                exact oj_add4 (rn b) (-rn a) (-b) a
              exact Rat.le_trans (he ▸ oj_abs_sub_le _ _) (rat_add_le_add hb_err ha_err)))
      exact oj_ring_sq_d B f64Eps f64SubnormalHalfUlp ▸ h1
    have hd_le : ratAbs d ≤ 3 * B + 4 * f64SubnormalHalfUlp := by
      have hba : ratAbs (b - a) ≤ 2 * B :=
        oj_two_mul B ▸ Rat.le_trans (oj_abs_sub_le b a) (rat_add_le_add hb ha)
      have h1 := oj_abs_sub_zero_tri hd_err hba
      have h42u : (4 + 2 * f64Eps) * f64Eps ≤ 1 := by
        have h45 : 4 + 2 * f64Eps ≤ 5 :=
          oj_add_le_eq Rat.le_refl h2u (Rat.intCast_add 4 1).symm
        exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right h45 oj_f64Eps_nn)
          (oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide))
      have h32 : 3 + 2 * f64Eps ≤ 4 :=
        oj_add_le_eq Rat.le_refl h2u (Rat.intCast_add 3 1).symm
      have h2 := Rat.le_trans h1
        (rat_add_le_add (rat_add_le_add (rat_mul_le_mul_of_nonneg_right h42u hB0)
          (rat_mul_le_mul_of_nonneg_right h32 oj_f64Sub_nn))
          Rat.le_refl)
      exact (oj_ring_miter_aux B f64SubnormalHalfUlp).2.2.1 ▸ h2
    have hbd_le : ratAbs (rn b + d) ≤ 5 * B + 5 * f64SubnormalHalfUlp := by
      have h1 := Rat.le_trans (ratAbs_add_le (rn b) d) (rat_add_le_add (hrn_le b hb) hd_le)
      have h2 := Rat.le_trans h1
        (rat_add_le_add
          (rat_add_le_add (rat_mul_le_mul_of_nonneg_right h1u hB0) Rat.le_refl) Rat.le_refl)
      exact (oj_ring_miter_aux B f64SubnormalHalfUlp).2.2.2 ▸ h2
    have hbd_max : ratAbs (rn b + d) ≤ f64MaxFinite := by
      have h1 := Rat.le_trans hbd_le
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hBhi (by decide : (0 : Rat) ≤ 5))
        (rat_mul_le_mul_of_nonneg_left (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one)
          (by decide : (0 : Rat) ≤ 5)))
      have hc : 5 * ((2^52 : Nat) : Rat) + 5 * 1 ≤ ((2^120 : Nat) : Rat) := by
        rw [Rat.mul_one, show (5 : Rat) = ((5 : Nat) : Rat) from rfl,
          ← Rat.natCast_mul, ← Rat.natCast_add]
        have h55 : 5 * 2^52 + 5 ≤ 2^55 := by
          have h5 : 5 ≤ 3 * 2^52 := Nat.le_trans (by decide : 5 ≤ 3 * 2)
            (Nat.mul_le_mul_left 3
              (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 1 ≤ 52)))
          have h8 : 8 * 2^52 = 2^55 := (Nat.pow_add 2 3 52).symm
          exact h8 ▸ (by rw [show (8 : Nat) = 5 + 3 from rfl, Nat.add_mul]
                         exact Nat.add_le_add_left h5 (5 * 2^52))
        exact Rat.natCast_le_natCast.mpr
          (Nat.le_trans h55 (Nat.pow_le_pow_right (by decide) (by decide)))
      exact Rat.le_trans h1 (Rat.le_trans hc oj_pow2_120_le_f64Max)
    refine ⟨ha_err, ?_⟩
    have hfin := Rat.le_trans (oj_abs_tri (fadd64 rn (rn b) d) (rn b + d) (b + (b - a)))
      (rat_add_le_add (Rat.le_trans (hrn.err_bound (rn b + d) hbd_max)
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hbd_le oj_f64Eps_nn) Rat.le_refl))
        (by have he : (rn b + d) - (b + (b - a)) = (rn b - b) + (d - (b - a)) := by
              rw [Rat.sub_eq_add_neg (rn b + d), Rat.neg_add (a := b) (b := b - a),
                Rat.sub_eq_add_neg (rn b), Rat.sub_eq_add_neg d]
              exact oj_add4 (rn b) d (-b) (-(b - a))
            exact Rat.le_trans (he ▸ ratAbs_add_le _ _) (rat_add_le_add hb_err hd_err)))
    have h1011 : 10 + 2 * f64Eps ≤ 11 :=
      oj_add_le_eq Rat.le_refl h2u (Rat.intCast_add 10 1).symm
    have h56 : 5 + 7 * f64Eps ≤ 6 :=
      oj_add_le_eq Rat.le_refl h7u (Rat.intCast_add 5 1).symm
    exact Rat.le_trans (oj_ring_sq_fin B f64Eps f64SubnormalHalfUlp ▸ hfin)
      (rat_add_le_add
        (rat_mul_le_mul_of_nonneg_right (rat_mul_le_mul_of_nonneg_right h1011 oj_f64Eps_nn) hB0)
        (rat_mul_le_mul_of_nonneg_right h56 oj_f64Sub_nn))
  have hx := hrefl1D ptExact.x ptQExact.x hpx hqx
  have hy := hrefl1D ptExact.y ptQExact.y hpy hqy
  unfold doSquareF64 VecQ.reflect; dsimp only
  have hp1 := roundPtToPoint64_tri _ _ _ _ _ _ v.z.toInt hx.1 hy.1
  have hp2 := roundPtToPoint64_tri _ _ _ _ _ _ v.z.toInt hx.2 hy.2
  have hmid : ∀ (x1 x2 a b : Rat),
      ratAbs (x1 - a) ≤ (1 : Rat) / 2 + (f64Eps * B + f64SubnormalHalfUlp) →
      ratAbs (x2 - (b + (b - a))) ≤ (1 : Rat) / 2 + (11 * f64Eps * B + 6 * f64SubnormalHalfUlp) →
      ratAbs ((x1 + x2) / 2 - b) ≤ (1 : Rat) / 2 + 6 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
    intro x1 x2 a b h1 h2
    have he : (x1 + x2) / 2 - b = ((x1 - a) + (x2 - (b + (b - a)))) / 2 := by
      rw [oj_ring_sq_mid_num x1 x2 a b, Rat.sub_eq_add_neg (x1 + x2),
        oj_add_div (x1 + x2) (-(2 * b)) 2, Rat.div_def (-(2 * b)) 2, Rat.neg_mul,
        ← Rat.div_def (2 * b) 2, Rat.mul_comm 2 b, oj_mul_div_cancel_r (by decide),
        ← Rat.sub_eq_add_neg]
    rw [he, oj_abs_div_pos (by decide : (0 : Rat) < 2)]
    have hd := oj_div_le_right (Rat.le_trans (ratAbs_add_le _ _) (rat_add_le_add h1 h2))
      (by decide : (0 : Rat) < 2)
    have hdiv_le : (1 + 12 * f64Eps * B + 7 * f64SubnormalHalfUlp) / 2 ≤
        (1 : Rat) / 2 + 6 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
      have h1 := oj_div_le_right
        (rat_add_le_add (Rat.le_refl (a := 1 + 12 * f64Eps * B))
          (rat_mul_le_mul_of_nonneg_right (by decide : (7 : Rat) ≤ 8) oj_f64Sub_nn))
        (by decide : (0 : Rat) < 2)
      rwa [oj_ring_div2] at h1
    rw [oj_ring_sq_mid B f64Eps f64SubnormalHalfUlp] at hd; exact Rat.le_trans hd hdiv_le
  exact ⟨hp1.1, hp1.2.1, hp2.1, hp2.2.1, hmid _ _ _ _ hp1.1 hp2.1, hmid _ _ _ _ hp1.2.1 hp2.2.1⟩

/--
  IEEE-754 + `Point64` rounding + `SetArcSteps` sagitta envelope for inscribed `DoRound`.
-/
theorem doRoundF64_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (v : PointI64) (off : VecQ) (stepCos stepSin B R arcTol cosCap cosClamp : Rat)
    (clampToRange : Bool)
    (hvx : v.x.toInt.natAbs ≤ 2^52) (hvy : v.y.toInt.natAbs ≤ 2^52)
    (hB0 : 0 ≤ B) (hBhi : B ≤ ((2^50 : Nat) : Rat))
    (hox : ratAbs off.x ≤ B) (hoy : ratAbs off.y ≤ B)
    (hc : ratAbs stepCos ≤ 1) (hs : ratAbs stepSin ≤ 1)
    (hR : 0 < R) :
    let offFP := doRoundRotStepF64 rn off stepCos stepSin
    let pt := doRoundStepPtF64 rn v off
    let ex := (v.x.toInt : Rat) + off.x
    let ey := (v.y.toInt : Rat) + off.y
    let εx := f64Eps * (ratAbs (v.x.toInt : Rat) + B) + f64SubnormalHalfUlp
    let εy := f64Eps * (ratAbs (v.y.toInt : Rat) + B) + f64SubnormalHalfUlp
    ratAbs (offFP.x - (off.x * stepCos - stepSin * off.y)) ≤
      5 * f64Eps * B + 4 * f64SubnormalHalfUlp ∧
    ratAbs (offFP.y - (off.x * stepSin + off.y * stepCos)) ≤
      5 * f64Eps * B + 4 * f64SubnormalHalfUlp ∧
    ratAbs ((pt.x : Rat) - ex) ≤ (1 : Rat) / 2 + εx ∧
    ratAbs ((pt.y : Rat) - ey) ≤ (1 : Rat) / 2 + εy ∧
    ((pt.x : Rat) - ex) * ((pt.x : Rat) - ex) + ((pt.y : Rat) - ey) * ((pt.y : Rat) - ey) ≤
      ((1 : Rat) / 2 + εx) * ((1 : Rat) / 2 + εx) +
      ((1 : Rat) / 2 + εy) * ((1 : Rat) / 2 + εy) ∧
    R * (1 - setArcStepsHalfCos R arcTol clampToRange cosCap cosClamp) =
      effectiveArcTol R arcTol clampToRange (R * (1 - cosCap)) (R * (1 - cosClamp)) := by
  have hB_max : B ≤ f64MaxFinite :=
    Rat.le_trans hBhi (Rat.le_trans (rat_pow2_le (by decide)) oj_pow2_120_le_f64Max)
  have h2u : 2 * f64Eps ≤ 1 := oj_f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
  have hcomb : ∀ (a b c d : Rat) (sgn : Bool),
      ratAbs a ≤ B → ratAbs b ≤ 1 → ratAbs c ≤ B → ratAbs d ≤ 1 →
      ratAbs ((if sgn then fadd64 rn (fmul64 rn a b) (fmul64 rn c d)
               else fsub64 rn (fmul64 rn a b) (fmul64 rn c d)) -
              (if sgn then a * b + c * d else a * b - c * d)) ≤
        5 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
    intro a b c d sgn ha hb hc' hd'
    have hab : ratAbs (a * b) ≤ B := by
      rw [ratAbs_mul]; exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hb (ratAbs_nonneg a))
        (by rw [Rat.mul_one]; exact ha)
    have hcd : ratAbs (c * d) ≤ B := by
      rw [ratAbs_mul]; exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hd' (ratAbs_nonneg c))
        (by rw [Rat.mul_one]; exact hc')
    let p1 := fmul64 rn a b; let p2 := fmul64 rn c d
    have hp1_err : ratAbs (p1 - a * b) ≤ f64Eps * B + f64SubnormalHalfUlp :=
      Rat.le_trans (hrn.err_bound (a * b) (Rat.le_trans hab hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hab oj_f64Eps_nn) Rat.le_refl)
    have hp2_err : ratAbs (p2 - c * d) ≤ f64Eps * B + f64SubnormalHalfUlp :=
      Rat.le_trans (hrn.err_bound (c * d) (Rat.le_trans hcd hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hcd oj_f64Eps_nn) Rat.le_refl)
    have hp1_abs : ratAbs p1 ≤ (1 + f64Eps) * B + f64SubnormalHalfUlp :=
      Rat.le_trans (oj_rn_abs_le hrn (Rat.le_trans hab hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hab
          (Rat.add_nonneg (by decide) oj_f64Eps_nn)) Rat.le_refl)
    have hp2_abs : ratAbs p2 ≤ (1 + f64Eps) * B + f64SubnormalHalfUlp :=
      Rat.le_trans (oj_rn_abs_le hrn (Rat.le_trans hcd hB_max))
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hcd
          (Rat.add_nonneg (by decide) oj_f64Eps_nn)) Rat.le_refl)
    have hsum_le : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤
        2 * ((1 + f64Eps) * B + f64SubnormalHalfUlp) := by
      have h1 : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤ ratAbs p1 + ratAbs p2 := by
        cases sgn
        · exact oj_abs_sub_le p1 p2
        · exact ratAbs_add_le p1 p2
      exact oj_two_mul _ ▸ Rat.le_trans h1 (rat_add_le_add hp1_abs hp2_abs)
    have hsum_max : ratAbs (if sgn then p1 + p2 else p1 - p2) ≤ f64MaxFinite := by
      have h1u : 1 + f64Eps ≤ 2 :=
        oj_add_le_eq Rat.le_refl oj_f64Eps_le_one (Rat.intCast_add 1 1).symm
      have h1 := Rat.le_trans hsum_le (rat_mul_le_mul_of_nonneg_left
        (rat_add_le_add (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1u hB0)
          (rat_mul_le_mul_of_nonneg_left hBhi (by decide : (0 : Rat) ≤ 2)))
          (Rat.le_trans oj_f64Sub_le_eps oj_f64Eps_le_one)) (by decide : (0 : Rat) ≤ 2))
      have hc2 : 2 * (2 * ((2^50 : Nat) : Rat) + 1) ≤ ((2^120 : Nat) : Rat) := by
        rw [oj_two_mul_pow2 50, Rat.mul_add, oj_two_mul_pow2 51, Rat.mul_one]
        exact Rat.le_trans
          (rat_add_le_add (show ((2^(51+1) : Nat) : Rat) ≤ ((2^52 : Nat) : Rat) from Rat.le_refl)
            (Rat.natCast_le_natCast.mpr
              (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 1 ≤ 52))))
          (oj_pow2_add_same 52 ▸ rat_pow2_le (a := 53) (b := 120) (by decide))
      exact Rat.le_trans h1 (Rat.le_trans hc2 oj_pow2_120_le_f64Max)
    have hdiff : ratAbs ((if sgn then p1 + p2 else p1 - p2) - (if sgn then a * b + c * d else a *
        b - c * d)) ≤ 2 * f64Eps * B + 2 * f64SubnormalHalfUlp := by
      have h1 : ratAbs ((if sgn then p1 + p2 else p1 - p2) -
          (if sgn then a * b + c * d else a * b - c * d)) ≤
          ratAbs (p1 - a * b) + ratAbs (p2 - c * d) := by
        cases sgn
        · have he : (p1 - p2) - (a * b - c * d) = (p1 - a * b) - (p2 - c * d) := by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            exact oj_add4 p1 (-p2) (-(a * b)) (c * d)
          exact he ▸ oj_abs_sub_le _ _
        · have he : (p1 + p2) - (a * b + c * d) = (p1 - a * b) + (p2 - c * d) := by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add]; exact oj_add4 p1 p2 (-(a * b)) (-(c * d))
          exact he ▸ ratAbs_add_le _ _
      have he : f64Eps * B + f64SubnormalHalfUlp + (f64Eps * B + f64SubnormalHalfUlp) =
          2 * f64Eps * B + 2 * f64SubnormalHalfUlp := by
        rw [oj_add4, ← oj_two_mul (f64Eps * B), ← oj_two_mul f64SubnormalHalfUlp, ← Rat.mul_assoc]
      exact he ▸ Rat.le_trans h1 (rat_add_le_add hp1_err hp2_err)
    have hfn_eq : (if sgn then fadd64 rn p1 p2 else fsub64 rn p1 p2) =
        rn (if sgn then p1 + p2 else p1 - p2) := by cases sgn <;> rfl
    rw [hfn_eq]
    have htot := Rat.le_trans (oj_abs_tri _ (if sgn then p1 + p2 else p1 - p2) _)
      (rat_add_le_add (Rat.le_trans (hrn.err_bound _ hsum_max)
        (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsum_le oj_f64Eps_nn) Rat.le_refl)) hdiff)
    have h45 : 4 + 2 * f64Eps ≤ 5 :=
      oj_add_le_eq Rat.le_refl h2u (Rat.intCast_add 4 1).symm
    have h34 : 3 + 2 * f64Eps ≤ 4 :=
      oj_add_le_eq Rat.le_refl h2u (Rat.intCast_add 3 1).symm
    exact Rat.le_trans (oj_ring_rd_comb B f64Eps f64SubnormalHalfUlp ▸ htot)
      (rat_add_le_add
        (rat_mul_le_mul_of_nonneg_right (rat_mul_le_mul_of_nonneg_right h45 oj_f64Eps_nn) hB0)
        (rat_mul_le_mul_of_nonneg_right h34 oj_f64Sub_nn))
  have hrotX : ratAbs ((doRoundRotStepF64 rn off stepCos stepSin).x - (off.x * stepCos - stepSin *
      off.y)) ≤ 5 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
    have h := hcomb off.x stepCos off.y stepSin false hox hc hoy hs
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold doRoundRotStepF64; dsimp only; unfold fmul64 at h ⊢
    rw [Rat.mul_comm stepSin off.y]; exact h
  have hrotY : ratAbs ((doRoundRotStepF64 rn off stepCos stepSin).y - (off.x * stepSin + off.y *
      stepCos)) ≤ 5 * f64Eps * B + 4 * f64SubnormalHalfUlp := by
    have h := hcomb off.x stepSin off.y stepCos true hox hs hoy hc
    simp only [↓reduceIte] at h; exact h
  have hadd_pt : ∀ (vc : Int) (o : Rat), vc.natAbs ≤ 2^52 → ratAbs o ≤ B →
      ratAbs (fadd64 rn (vc : Rat) o - ((vc : Rat) + o)) ≤
        f64Eps * (ratAbs (vc : Rat) + B) + f64SubnormalHalfUlp := by
    intro vc o hvc ho
    have hsum_le := Rat.le_trans (ratAbs_add_le (vc : Rat) o) (rat_add_le_add Rat.le_refl ho)
    have hsum_max : ratAbs ((vc : Rat) + o) ≤ f64MaxFinite := by
      have h1 := Rat.le_trans hsum_le (rat_add_le_add (oj_abs_int_le hvc) hBhi)
      have h2 : ((2^52 : Nat) : Rat) + ((2^50 : Nat) : Rat) ≤ ((2^120 : Nat) : Rat) :=
        Rat.le_trans (rat_add_le_add Rat.le_refl (rat_pow2_le (a := 50) (b := 52) (by decide)))
          (oj_pow2_add_same 52 ▸ rat_pow2_le (a := 53) (b := 120) (by decide))
      exact Rat.le_trans h1 (Rat.le_trans h2 oj_pow2_120_le_f64Max)
    exact Rat.le_trans (hrn.err_bound _ hsum_max)
      (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hsum_le oj_f64Eps_nn) Rat.le_refl)
  have hpt := roundPtToPoint64_tri (fadd64 rn (v.x.toInt : Rat) off.x)
    (fadd64 rn (v.y.toInt : Rat) off.y) ((v.x.toInt : Rat) + off.x) ((v.y.toInt : Rat) + off.y)
    _ _ v.z.toInt (hadd_pt v.x.toInt off.x hvx hox) (hadd_pt v.y.toInt off.y hvy hoy)
  unfold doRoundStepPtF64
  rw [hrn.exact_int v.x.toInt (Nat.le_trans hvx (by decide : 2^52 ≤ 2^53)),
      hrn.exact_int v.y.toInt (Nat.le_trans hvy (by decide : 2^52 ≤ 2^53))]
  exact ⟨hrotX, hrotY, hpt.1, hpt.2.1, hpt.2.2,
    setArcSteps_sagitta_eq_effectiveArcTol R arcTol cosCap cosClamp clampToRange hR⟩

/-! ## 2. Headline Track B Theorem: Complete IEEE-754 + `Point64` Rounding Envelopes -/

/--
  **HEADLINE TRACK B THEOREM (`unitNormal_and_offsetPt_ieee754_bounds`)**:
  For ANY compliant IEEE-754 binary64 rounding `rn` (`IsIEEE64Rounding rn`) and ANY compliant
  square root `fsqrt` (`IsIEEE64Sqrt fsqrt`), proves explicit IEEE-754 `double` + `Point64`
  integer grid rounding (`≤ 1/2` per axis, `L_2 ≤ √2/2`) envelopes across `GetUnitNormal`,
  `DoBevel`, `DoMiter`, `DoSquare`, and inscribed `DoRound` (including `SetArcSteps`'s
  `|delta| * π` and `ClampToRange` caps via `effectiveArcTol`).
-/
theorem unitNormal_and_offsetPt_ieee754_bounds
    (rn fsqrt : Rat → Rat) (hrn : IsIEEE64Rounding rn) (hsqrt : IsIEEE64Sqrt fsqrt)
    (p1 p2 v : PointI64) (nk nj ptSq ptQSq off : VecQ)
    (delta miterLimit Bsq Brd R arcTol stepCos stepSin cosCap cosClamp : Rat)
    (clampToRange : Bool)
    (hne : p1.x ≠ p2.x ∨ p1.y ≠ p2.y)
    (hdx : (p2.x.toInt - p1.x.toInt).natAbs ≤ 2^52)
    (hdy : (p2.y.toInt - p1.y.toInt).natAbs ≤ 2^52)
    (hvx : v.x.toInt.natAbs ≤ 2^52) (hvy : v.y.toInt.natAbs ≤ 2^52)
    (hnkx : ratAbs nk.x ≤ 2) (hnky : ratAbs nk.y ≤ 2)
    (hnjx : ratAbs nj.x ≤ 2) (hnjy : ratAbs nj.y ≤ 2)
    (hd : ratAbs delta ≤ ((2^40 : Nat) : Rat))
    (hML1 : 1 ≤ miterLimit) (hMLhi : miterLimit ≤ ((2^12 : Nat) : Rat))
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj)
    (hBsq0 : 0 ≤ Bsq) (hBsqHi : Bsq ≤ ((2^52 : Nat) : Rat))
    (hptSqX : ratAbs ptSq.x ≤ Bsq) (hptSqY : ratAbs ptSq.y ≤ Bsq)
    (hptQX : ratAbs ptQSq.x ≤ Bsq) (hptQY : ratAbs ptQSq.y ≤ Bsq)
    (hBrd0 : 0 ≤ Brd) (hBrdHi : Brd ≤ ((2^50 : Nat) : Rat))
    (hox : ratAbs off.x ≤ Brd) (hoy : ratAbs off.y ≤ Brd)
    (hcs : ratAbs stepCos ≤ 1) (hss : ratAbs stepSin ≤ 1)
    (hR : 0 < R) :
    (let n := getUnitNormalF64 rn fsqrt p1 p2
     let dx : Rat := ((p2.x.toInt - p1.x.toInt : Int) : Rat)
     let dy : Rat := ((p2.y.toInt - p1.y.toInt : Int) : Rat)
     ratAbs (n.normSq - 1) ≤ 16 * f64Eps ∧
     (n.x * dx + n.y * dy) * (n.x * dx + n.y * dy) ≤
       (4 * f64Eps) * (4 * f64Eps) * (dx * dx + dy * dy)) ∧
    (let (b1, b2) := doBevelF64 rn v nk nj delta
     ratAbs ((b1.x : Rat) - ((v.x.toInt : Rat) + nk.x * delta)) ≤
       (1 : Rat) / 2 +
       f64Eps * (ratAbs (v.x.toInt : Rat) + (2 + f64Eps) * ratAbs (nk.x * delta)) +
       (2 + f64Eps) * f64SubnormalHalfUlp ∧
     ratAbs ((b2.x : Rat) - ((v.x.toInt : Rat) + nj.x * delta)) ≤
       (1 : Rat) / 2 +
       f64Eps * (ratAbs (v.x.toInt : Rat) + (2 + f64Eps) * ratAbs (nj.x * delta)) +
       (2 + f64Eps) * f64SubnormalHalfUlp) ∧
    (let pm := doMiterF64 rn v nk nj delta
     let M := doMiterQ v.toVecQ nk nj delta
     let ML4 := miterLimit * miterLimit * miterLimit * miterLimit
     ratAbs ((pm.x : Rat) - M.x) ≤
       (1 : Rat) / 2 + f64Eps * ratAbs (v.x.toInt : Rat) +
       120 * f64Eps * ratAbs delta * ML4 + 16 * f64SubnormalHalfUlp ∧
     ratAbs ((pm.y : Rat) - M.y) ≤
       (1 : Rat) / 2 + f64Eps * ratAbs (v.y.toInt : Rat) +
       120 * f64Eps * ratAbs delta * ML4 + 16 * f64SubnormalHalfUlp) ∧
    (let (s1, s2) := doSquareF64 rn v ptSq ptQSq
     ratAbs ((s1.x : Rat) - ptSq.x) ≤ (1 : Rat) / 2 + f64Eps * Bsq + f64SubnormalHalfUlp ∧
     ratAbs ((s2.x : Rat) - (ptSq.reflect ptQSq).x) ≤
       (1 : Rat) / 2 + 11 * f64Eps * Bsq + 6 * f64SubnormalHalfUlp ∧
     ratAbs (((s1.x : Rat) + (s2.x : Rat)) / 2 - ptQSq.x) ≤
       (1 : Rat) / 2 + 6 * f64Eps * Bsq + 4 * f64SubnormalHalfUlp) ∧
    (let offFP := doRoundRotStepF64 rn off stepCos stepSin
     let pr := doRoundStepPtF64 rn v off
     ratAbs (offFP.x - (off.x * stepCos - stepSin * off.y)) ≤
       5 * f64Eps * Brd + 4 * f64SubnormalHalfUlp ∧
     ratAbs ((pr.x : Rat) - ((v.x.toInt : Rat) + off.x)) ≤
       (1 : Rat) / 2 + f64Eps * (ratAbs (v.x.toInt : Rat) + Brd) + f64SubnormalHalfUlp ∧
     R * (1 - setArcStepsHalfCos R arcTol clampToRange cosCap cosClamp) =
       effectiveArcTol R arcTol clampToRange (R * (1 - cosCap)) (R * (1 - cosClamp))) := by
  have hd50 : ratAbs delta ≤ ((2^50 : Nat) : Rat) := Rat.le_trans hd (rat_pow2_le (by decide))
  have hun := getUnitNormalF64_bounds rn fsqrt hrn hsqrt p1 p2 hne hdx hdy
  have hbk := getPerpendicF64_bounds rn hrn v nk delta hvx hvy hnkx hnky hd50
  have hbj := getPerpendicF64_bounds rn hrn v nj delta hvx hvy hnjx hnjy hd50
  have hm := doMiterF64_bounds rn hrn v nk nj delta miterLimit hvx hvy hnkx hnky hnjx hnjy hd
    hML1 hMLhi hgate
  have hsq := doSquareF64_bounds rn hrn v ptSq ptQSq Bsq hBsq0 hBsqHi hptSqX hptSqY hptQX hptQY
  have hrd := doRoundF64_bounds rn hrn v off stepCos stepSin Brd R arcTol cosCap cosClamp
    clampToRange hvx hvy hBrd0 hBrdHi hox hoy hcs hss hR
  dsimp only [doBevelF64] at hun hbk hbj hm hsq hrd ⊢
  refine ⟨⟨hun.1, hun.2.1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, hsq.2.2.2.2.1⟩,
    ⟨hrd.1, ?_, hrd.2.2.2.2.2⟩⟩
  · have h := hbk.1; rwa [← Rat.add_assoc] at h
  · have h := hbj.1; rwa [← Rat.add_assoc] at h
  · have h := hm.1; rwa [← Rat.add_assoc, ← Rat.add_assoc] at h
  · have h := hm.2.1; rwa [← Rat.add_assoc, ← Rat.add_assoc] at h
  · have h := hsq.1; rwa [← Rat.add_assoc] at h
  · have h := hsq.2.2.1; rwa [← Rat.add_assoc] at h
  · have h := hrd.2.2.1; rwa [← Rat.add_assoc] at h

end

end LeanQbe.T.Examples.Clipper2.Proofs
