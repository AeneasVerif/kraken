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
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetArithMath: Machine-checked Track B (Part 1)
  `Point64` integer grid rounding (`√2/2`), IEEE-754 binary64 `GetUnitNormal` norm &
  orthogonality bounds, and constructive inhabitation of `IsIEEE64Sqrt` for
  `LeanQbe.T.Examples.Clipper2.Ref.Offset` (Track B Part 2 join-type envelopes for
  `DoBevel`, `DoMiter`, `DoSquare`, `DoRound` and the combined headline theorem live in
  `LeanQbe.T.Examples.Clipper2.Proofs.OffsetJoinArithMath`).

  Pure Lean 4 (`Init` only), `0` sorry, `<= std3` axioms (no `native_decide`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat` & IEEE-754 Binary64 Micro-Kit -/

private theorem oa_sub_add (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem oa_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
private theorem oa_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
private theorem oa_mul4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b, Rat.mul_comm b (c * d), Rat.mul_assoc c d b, Rat.mul_comm d b,
    ← Rat.mul_assoc a c]
private theorem oa_mul_rcomm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
private theorem oa_two_mul (a : Rat) : 2 * a = a + a := by
  rw [show (2 : Rat) = 1 + 1 from Rat.intCast_add 1 1, Rat.add_mul, Rat.one_mul]
private theorem oa_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]
private theorem oa_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, oa_div_cancel hb]
private theorem oa_mul_div_cancel_r {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
private theorem oa_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem oa_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem oa_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, oa_sub_mul]
private theorem oa_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, oa_mul4, Rat.mul_comm b⁻¹ d⁻¹]
private theorem oa_div_one (a : Rat) : a / 1 = a := by
  have hm := Rat.mul_inv_cancel (1 : Rat) (by decide); rw [Rat.one_mul] at hm
  rw [Rat.div_def, hm, Rat.mul_one]
private theorem oa_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Rat.div_def a b ▸ Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
private theorem oa_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.div_def a b ▸ Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem oa_div_le_right {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
private theorem oa_div_le_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc := rat_lt_of_lt_of_le hb hbc
  have h1 := rat_mul_le_mul_of_nonneg_right hbc (oa_div_nonneg ha hc)
  rw [oa_mul_div_cancel (rat_ne_zero_of_pos hc)] at h1
  have h2 := oa_div_le_right h1 hb
  rwa [Rat.mul_comm b (a / c), oa_mul_div_cancel_r (rat_ne_zero_of_pos hb)] at h2
private theorem oa_sq_le_sq {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab ha)
    (rat_mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))
private theorem oa_nat_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have h1 := rat_div_le_div (a := (a : Int)) (b := (b : Int)) (c := (c : Int)) (d := (d : Int))
    (Int.ofNat_lt.mpr hb) (Int.ofNat_lt.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
  simpa only [Rat.intCast_natCast] using h1
private theorem oa_abs_sq (q : Rat) : ratAbs q * ratAbs q = q * q := by
  unfold ratAbs; by_cases h : q < 0
  · rw [ite_eq_left h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · rw [ite_eq_right h]
private theorem oa_abs_sub_le (a b : Rat) : ratAbs (a - b) ≤ ratAbs a + ratAbs b := by
  rw [Rat.sub_eq_add_neg]
  exact Rat.le_trans (ratAbs_add_le a (-b)) (by rw [ratAbs_neg]; exact Rat.le_refl)
private theorem oa_abs_tri (a b c : Rat) : ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  have he : a - c = (a - b) + (b - c) := by
    simp only [Rat.sub_eq_add_neg]; rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b (-c),
      Rat.neg_add_cancel, Rat.zero_add]
  rw [he]; exact ratAbs_add_le (a - b) (b - c)
private theorem oa_abs_int_le {n : Int} {k : Nat} (h : n.natAbs ≤ k) :
    ratAbs (n : Rat) ≤ (k : Rat) := by
  rw [ratAbs_intCast]; exact rat_natCast_le h
private theorem oa_abs_sub_bounds {x c e : Rat} (h : ratAbs (x - c) ≤ e) :
    c - e ≤ x ∧ x ≤ c + e := by
  have hb := ratAbs_le_iff.mp h
  refine ⟨?_, ?_⟩
  · have h1 := rat_add_le_add (Rat.le_refl (a := c)) hb.1
    rwa [Rat.add_comm c (x - c), oa_sub_add, ← Rat.sub_eq_add_neg] at h1
  · have h2 := rat_add_le_add hb.2 (Rat.le_refl (a := c))
    rwa [oa_sub_add, Rat.add_comm] at h2

/-! ### Power-of-2 & IEEE-754 Constant Lemmas -/

private theorem f64Eps_nn : 0 ≤ f64Eps :=
  Rat.le_of_lt (oa_div_pos (by decide) (rat_pow2_pos 53))
private theorem f64Sub_nn : 0 ≤ f64SubnormalHalfUlp :=
  oa_div_nonneg (by decide) (rat_pow2_pos 1075)
private theorem f64Sub_le_eps2 : f64SubnormalHalfUlp ≤ f64Eps * f64Eps := by
  have hsq : f64Eps * f64Eps = (1 : Rat) / ((2^106 : Nat) : Rat) := by
    unfold f64Eps; rw [oa_div_mul_div, Rat.one_mul, ← rat_pow2_mul]
  rw [hsq]; exact rat_inv_pow2_le (a := 106) (b := 1075) (by decide)
private theorem f64Eps_le_inv1000 : f64Eps ≤ (1 : Rat) / 1000 := by
  unfold f64Eps
  have h1000 : (1000 : Rat) ≤ ((2^53 : Nat) : Rat) :=
    Rat.le_trans (rat_natCast_le (by decide : 1000 ≤ 2^10)) (rat_pow2_le (by decide))
  exact oa_div_le_left (by decide) (by decide) h1000
private theorem f64Eps_le_one : f64Eps ≤ 1 := by
  have h := rat_inv_pow2_le (show 0 ≤ 53 by decide)
  rwa [show ((2^0 : Nat) : Rat) = 1 from rfl, oa_div_one] at h
private theorem f64Sub_le_inv1000 : f64SubnormalHalfUlp ≤ (1 : Rat) / 1000 :=
  Rat.le_trans (rat_inv_pow2_le (a := 53) (b := 1075) (by decide)) f64Eps_le_inv1000
private theorem f64MinNormal_le_half : f64MinNormal ≤ (1 : Rat) / 2 := by
  unfold f64MinNormal
  have h := rat_inv_pow2_le (show 1 ≤ 1022 by decide)
  rwa [show ((2^1 : Nat) : Rat) = 2 from rfl] at h
private theorem oa_two_mul_pow2 (n : Nat) :
    2 * ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  have h : 2 * 2^n = 2^(n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl, ← Rat.natCast_mul, h]
private theorem oa_pow2_add_same (n : Nat) :
    ((2^n : Nat) : Rat) + ((2^n : Nat) : Rat) = ((2^(n + 1) : Nat) : Rat) := by
  rw [← oa_two_mul, oa_two_mul_pow2]
private theorem pow2_120_le_f64Max : ((2^120 : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite
  have h1 : (1 : Rat) ≤ ((2^53 - 1 : Nat) : Rat) := rat_natCast_le (by decide)
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rat_pow2_pos 971))
  rw [Rat.one_mul] at h2
  exact Rat.le_trans (rat_pow2_le (by decide)) h2
private theorem f64Eps_mul_le {k m : Rat} (hk0 : 0 ≤ k) (hkm : k ≤ 1000 * m) :
    k * f64Eps ≤ m := by
  have h1 := rat_mul_le_mul_of_nonneg_left f64Eps_le_inv1000 hk0
  have h2 := rat_mul_le_mul_of_nonneg_right hkm
    (oa_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 1000))
  have hR : 1000 * m * ((1 : Rat) / 1000) = m := by
    rw [oa_mul_div_assoc, Rat.mul_one, Rat.mul_comm 1000 m, oa_mul_div_cancel_r (by decide)]
  exact Rat.le_trans h1 (hR ▸ h2)
private theorem oa_two_mul_inv_pow2 (m n : Nat) (hmn : n = m + 1) :
    2 * ((1 : Rat) / ((2^n : Nat) : Rat)) = (1 : Rat) / ((2^m : Nat) : Rat) := by
  subst hmn
  rw [← oa_two_mul_pow2 m, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.one_mul,
    Rat.mul_comm ((2^m : Nat) : Rat)⁻¹ (2 : Rat)⁻¹, ← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
private theorem f64Sub_two_le_eps_inv54 :
    2 * f64SubnormalHalfUlp ≤ f64Eps * ((1 : Rat) / (2 * ((2^53 : Nat) : Rat))) := by
  have hL : 2 * f64SubnormalHalfUlp = (1 : Rat) / ((2^1074 : Nat) : Rat) :=
    oa_two_mul_inv_pow2 1074 1075 rfl
  have hR : f64Eps * ((1 : Rat) / (2 * ((2^53 : Nat) : Rat))) =
      (1 : Rat) / ((2^107 : Nat) : Rat) := by
    unfold f64Eps; rw [oa_two_mul_pow2 53, oa_div_mul_div, Rat.one_mul, ← rat_pow2_mul]
  rw [hL, hR]; exact rat_inv_pow2_le (a := 107) (b := 1074) (by decide)
private theorem rn_nonneg {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {q : Rat} (hq : 0 ≤ q) :
    0 ≤ rn q := by rw [← hrn.zero_eq]; exact hrn.mono 0 q hq
private theorem rn_abs_le {rn : Rat → Rat} (hrn : IsIEEE64Rounding rn) {q : Rat}
    (hb : ratAbs q ≤ f64MaxFinite) :
    ratAbs (rn q) ≤ (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
  have h1 := Rat.le_trans (oa_sub_add (rn q) q ▸ ratAbs_add_le (rn q - q) q)
    (rat_add_le_add (hrn.err_bound q hb) (Rat.le_refl : ratAbs q ≤ ratAbs q))
  have hR : f64Eps * ratAbs q + f64SubnormalHalfUlp + ratAbs q =
      (1 + f64Eps) * ratAbs q + f64SubnormalHalfUlp := by
    rw [Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc,
      Rat.add_comm (f64Eps * _), Rat.add_mul, Rat.one_mul]
  rwa [hR] at h1

public section

/-! ## 1. `Point64` Integer Grid Rounding (`≤ 1/2` per Axis, `L_2 ≤ √2/2`) -/

/--
  Every `Point64` rounded from `(x, y)` via `roundEvenRat` lies within `1/2` in both `x` and `y`,
  and within squared Euclidean distance `1/2` (`(√2/2)² = 1/2`).
-/
theorem roundPtToPoint64_bounds (x y : Rat) (z : Int) :
    let p := roundPtToPoint64 x y z
    ratAbs ((p.x : Rat) - x) ≤ (1 : Rat) / 2 ∧
    ratAbs ((p.y : Rat) - y) ≤ (1 : Rat) / 2 ∧
    ((p.x : Rat) - x) * ((p.x : Rat) - x) + ((p.y : Rat) - y) * ((p.y : Rat) - y) ≤
      (1 : Rat) / 2 := by
  unfold roundPtToPoint64; dsimp only
  have hx := ratAbs_le_iff.mpr (roundEvenRat_error_le_half x)
  have hy := ratAbs_le_iff.mpr (roundEvenRat_error_le_half y)
  have hq : ((1 : Rat) / 2) * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
    rw [oa_div_mul_div, Rat.one_mul, show (2 : Rat) * 2 = 4 from (Rat.intCast_mul 2 2).symm]
  have hsqx : ((roundEvenRat x : Rat) - x) * ((roundEvenRat x : Rat) - x) ≤ (1 : Rat) / 4 := by
    rw [← oa_abs_sq]; exact hq ▸ oa_sq_le_sq (ratAbs_nonneg _) hx
  have hsqy : ((roundEvenRat y : Rat) - y) * ((roundEvenRat y : Rat) - y) ≤ (1 : Rat) / 4 := by
    rw [← oa_abs_sq]; exact hq ▸ oa_sq_le_sq (ratAbs_nonneg _) hy
  refine ⟨hx, hy, ?_⟩
  have hs := rat_add_le_add hsqx hsqy
  have he : (1 : Rat) / 4 + (1 : Rat) / 4 = (1 : Rat) / 2 := by
    rw [← oa_add_div, ← oa_two_mul, show (4 : Rat) = 2 * 2 from Rat.intCast_mul 2 2,
      Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_one, ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
  rwa [he] at hs

/-- Triangle composition of floating-point error `(εx, εy)` with `roundPtToPoint64`. -/
theorem roundPtToPoint64_tri (xfp yfp xex yex εx εy : Rat) (z : Int)
    (hx : ratAbs (xfp - xex) ≤ εx) (hy : ratAbs (yfp - yex) ≤ εy) :
    let p := roundPtToPoint64 xfp yfp z
    ratAbs ((p.x : Rat) - xex) ≤ (1 : Rat) / 2 + εx ∧
    ratAbs ((p.y : Rat) - yex) ≤ (1 : Rat) / 2 + εy ∧
    ((p.x : Rat) - xex) * ((p.x : Rat) - xex) + ((p.y : Rat) - yex) * ((p.y : Rat) - yex) ≤
      ((1 : Rat) / 2 + εx) * ((1 : Rat) / 2 + εx) +
      ((1 : Rat) / 2 + εy) * ((1 : Rat) / 2 + εy) := by
  have hb := roundPtToPoint64_bounds xfp yfp z; dsimp only at hb ⊢
  have hrx : ratAbs (((roundPtToPoint64 xfp yfp z).x : Rat) - xex) ≤ (1 : Rat) / 2 + εx :=
    Rat.le_trans (oa_abs_tri _ xfp _) (rat_add_le_add hb.1 hx)
  have hry : ratAbs (((roundPtToPoint64 xfp yfp z).y : Rat) - yex) ≤ (1 : Rat) / 2 + εy :=
    Rat.le_trans (oa_abs_tri _ yfp _) (rat_add_le_add hb.2.1 hy)
  refine ⟨hrx, hry, rat_add_le_add ?_ ?_⟩
  · rw [← oa_abs_sq]; exact oa_sq_le_sq (ratAbs_nonneg _) hrx
  · rw [← oa_abs_sq]; exact oa_sq_le_sq (ratAbs_nonneg _) hry

/-! ## 2. IEEE-754 `GetUnitNormal` Norm & Orthogonality Bounds -/

private theorem oa_ring_half_q (q : Rat) : q + (1 : Rat) / 2 * q + (1 : Rat) / 2 * q = 2 * q := by
  grind
private theorem oa_ring_1m5_ge (e : Rat) : (1 - 5 * e) - (1 : Rat) / 2 = (1 - 10 * e) / 2 := by
  grind
private theorem oa_ring_2m6 (e : Rat) : 2 - (1 + 6 * e) = (1 : Rat) / 2 + (1 - 12 * e) / 2 := by
  grind
private theorem oa_ring_consts :
    (1 : Rat) / 2 - ((1 : Rat) / 2) * ((1 : Rat) / 2) = (1 : Rat) / 4 ∧
    ((3 : Rat) / 2) * ((3 : Rat) / 2) - 2 = (1 : Rat) / 4 ∧
    2 - ((1 + (1 : Rat) / 1000) * ((3 : Rat) / 2) + (1 : Rat) / 1000) = (995 : Rat) / 2000 ∧
    (21 : Rat) / 10 - (2 + 2 * ((1 : Rat) / 1000)) = (98 : Rat) / 1000 ∧
    4 - ((21 : Rat) / 10 * ((3 : Rat) / 2) + (1 : Rat) / 1000) = (849 : Rat) / 1000 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩
private theorem oa_ring_nsq5 (e : Rat) :
    5 * e - ((21 : Rat) / 10 * e * 2 + (1 : Rat) / 10 * e) = (7 : Rat) / 10 * e := by grind
private theorem oa_ring_sq_diff (a b : Rat) :
    (a - b) * (a - b) = a * a + b * b - 2 * a * b ∧ a * a - b * b = (a - b) * (a + b) := by
  exact ⟨by grind, by grind⟩
private theorem oa_ring_hsq (e q u : Rat) :
    e * ((1 + e) * q + 2 * u) + u + (e * q + 2 * u) =
      2 * e * q + e * e * q + (3 + 2 * e) * u := by grind
private theorem oa_ring_hsq2 (e q : Rat) :
    2 * e * q + e * e * q + 4 * (e * e) * q = 2 * e * q + 5 * (e * e) * q := by grind
private theorem oa_ring_1m5 (u : Rat) :
    (1 - u) * (1 - u) * (1 - 3 * u) - (1 - 5 * u) = u * u * (7 - 3 * u) := by grind
private theorem oa_ring_1p6 (u : Rat) :
    (1 + 6 * u) - (1 + u) * (1 + u) * (1 + 3 * u) = u * (1 - (7 * u + 3 * (u * u))) := by grind
private theorem oa_ring_1m11 (u : Rat) :
    (1 - 2 * u) * (1 - 2 * u) - (1 - 11 * u) * (1 + 6 * u) = u * (1 + 70 * u) := by grind
private theorem oa_ring_1p11 (u : Rat) :
    (1 + 11 * u) * (1 - 5 * u) - (1 + 2 * u) * (1 + 2 * u) = u * (2 - 59 * u) := by grind
private theorem oa_ring_hexp (u e x : Rat) :
    (u * x + e) * ((2 + u) * x + e) = (2 + u) * u * (x * x) + ((2 + 2 * u) * x + e) * e := by grind
private theorem oa_ring_ortho (ux uy dx dy h : Rat) :
    uy * dx + (-ux) * dy = (uy - dy * h) * dx - (ux - dx * h) * dy := by grind
private theorem oa_ring_ortho_abs (e u a b h : Rat) :
    (e * (b * h) + u) * a + (e * (a * h) + u) * b = 2 * e * a * b * h + u * (a + b) := by grind
private theorem oa_ring_sq4 (e q h : Rat) :
    (2 * e * q * h) * (2 * e * q * h) = (4 * (e * e) * q) * (q * (h * h)) := by grind

private theorem f64_hypot_inv_bounds (rn fsqrt : Rat → Rat)
    (hrn : IsIEEE64Rounding rn) (hsqrt : IsIEEE64Sqrt fsqrt)
    (dx dy : Rat)
    (hq_ge1 : 1 ≤ dx * dx + dy * dy)
    (hdx_abs : ratAbs dx ≤ ((2^52 : Nat) : Rat))
    (hdy_abs : ratAbs dy ≤ ((2^52 : Nat) : Rat)) :
    let q := dx * dx + dy * dy
    let h := fsqrt (fadd64 rn (fmul64 rn dx dx) (fmul64 rn dy dy))
    let invH := fdiv64 rn 1 h
    0 < invH ∧
    (1 : Rat) / (2 * ((2^53 : Nat) : Rat)) ≤ invH ∧
    (1 - 11 * f64Eps) ≤ q * (invH * invH) ∧
    q * (invH * invH) ≤ (1 + 11 * f64Eps) := by
  let q : Rat := dx * dx + dy * dy
  have hq_pos : 0 < q := rat_lt_of_lt_of_le (by decide) hq_ge1
  have hsq_le : ∀ a : Rat, ratAbs a ≤ ((2^52 : Nat) : Rat) → a * a ≤ ((2^104 : Nat) : Rat) := by
    intro a ha; rw [← oa_abs_sq]
    have h := oa_sq_le_sq (ratAbs_nonneg a) ha; rwa [← rat_pow2_mul] at h
  have hdx2_le := hsq_le dx hdx_abs; have hdy2_le := hsq_le dy hdy_abs
  have hq_le : q ≤ ((2^105 : Nat) : Rat) := oa_pow2_add_same 104 ▸ rat_add_le_add hdx2_le hdy2_le
  have hpow104_max : ((2^104 : Nat) : Rat) ≤ f64MaxFinite :=
    Rat.le_trans (rat_pow2_le (by decide)) pow2_120_le_f64Max
  let x2 := fmul64 rn dx dx; let y2 := fmul64 rn dy dy
  have hx2_err : ratAbs (x2 - dx * dx) ≤ f64Eps * (dx * dx) + f64SubnormalHalfUlp := by
    have h := hrn.err_bound (dx * dx)
      (by rw [ratAbs_of_nonneg (rat_sq_nonneg dx)]; exact Rat.le_trans hdx2_le hpow104_max)
    rwa [ratAbs_of_nonneg (rat_sq_nonneg dx)] at h
  have hy2_err : ratAbs (y2 - dy * dy) ≤ f64Eps * (dy * dy) + f64SubnormalHalfUlp := by
    have h := hrn.err_bound (dy * dy)
      (by rw [ratAbs_of_nonneg (rat_sq_nonneg dy)]; exact Rat.le_trans hdy2_le hpow104_max)
    rwa [ratAbs_of_nonneg (rat_sq_nonneg dy)] at h
  have hs_nn : 0 ≤ x2 + y2 :=
    Rat.add_nonneg (rn_nonneg hrn (rat_sq_nonneg dx)) (rn_nonneg hrn (rat_sq_nonneg dy))
  have hs_err : ratAbs ((x2 + y2) - q) ≤ f64Eps * q + 2 * f64SubnormalHalfUlp := by
    have he : (x2 + y2) - q = (x2 - dx * dx) + (y2 - dy * dy) := by
      dsimp only [q]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; exact oa_add4 ..
    have h := Rat.le_trans (he ▸ ratAbs_add_le _ _) (rat_add_le_add hx2_err hy2_err)
    rw [oa_add4, ← Rat.mul_add, ← oa_two_mul] at h; exact h
  have hs_le : x2 + y2 ≤ (1 + f64Eps) * q + 2 * f64SubnormalHalfUlp := by
    have h := (oa_abs_sub_bounds hs_err).2
    rwa [← Rat.add_assoc, show q + f64Eps * q = (1 + f64Eps) * q by
      rw [Rat.add_mul, Rat.one_mul]] at h
  have hs_max : ratAbs (x2 + y2) ≤ f64MaxFinite := by
    rw [ratAbs_of_nonneg hs_nn]
    have h1 : (1 + f64Eps) * q + 2 * f64SubnormalHalfUlp ≤ 2 * q := by
      have hsub : 2 * f64SubnormalHalfUlp ≤ (1 : Rat) / 2 * q := by
        have hq' := rat_mul_le_mul_of_nonneg_left hq_ge1
          (oa_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
        rw [Rat.mul_one] at hq'
        have hm := rat_mul_le_mul_of_nonneg_left f64Sub_le_inv1000 (by decide : (0 : Rat) ≤ 2)
        have h2 : 2 * ((1 : Rat) / 1000) ≤ (1 : Rat) / 2 := by
          rw [oa_mul_div_assoc, Rat.mul_one]
          exact oa_nat_div_le (a := 2) (b := 1000) (c := 1) (d := 2)
            (by decide) (by decide) (by decide)
        exact Rat.le_trans (Rat.le_trans hm h2) hq'
      have hu : f64Eps * q ≤ (1 : Rat) / 2 * q :=
        rat_mul_le_mul_of_nonneg_right (Rat.le_trans f64Eps_le_inv1000
          (oa_nat_div_le (a := 1) (b := 1000) (c := 1) (d := 2)
            (by decide) (by decide) (by decide))) (Rat.le_of_lt hq_pos)
      rw [Rat.add_mul, Rat.one_mul]
      exact oa_ring_half_q q ▸ rat_add_le_add (rat_add_le_add (Rat.le_refl : q ≤ q) hu) hsub
    have h2 : 2 * q ≤ ((2^106 : Nat) : Rat) :=
      oa_two_mul_pow2 105 ▸ rat_mul_le_mul_of_nonneg_left hq_le (by decide : (0 : Rat) ≤ 2)
    exact Rat.le_trans (Rat.le_trans hs_le h1) (Rat.le_trans h2 (Rat.le_trans (rat_pow2_le
      (by decide)) pow2_120_le_f64Max))
  let hSq := fadd64 rn x2 y2
  have hhSq_err : ratAbs (hSq - q) ≤ 3 * f64Eps * q := by
    have htri := Rat.le_trans (oa_abs_tri hSq (x2 + y2) q)
      (rat_add_le_add (hrn.err_bound (x2 + y2) hs_max) hs_err)
    rw [ratAbs_of_nonneg hs_nn] at htri
    have hcomb := Rat.le_trans htri
      (rat_add_le_add (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hs_le f64Eps_nn) Rat.le_refl)
        Rat.le_refl)
    rw [oa_ring_hsq] at hcomb
    have h32 : 3 + 2 * f64Eps ≤ 4 := by
      have h : 2 * f64Eps ≤ 1 := f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
      have h4 : (3 : Rat) + 1 = 4 := (Rat.intCast_add 3 1).symm
      exact h4 ▸ rat_add_le_add Rat.le_refl h
    have hsub_t : (3 + 2 * f64Eps) * f64SubnormalHalfUlp ≤ 4 * (f64Eps * f64Eps) * q := by
      have h1 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h32 f64Sub_nn)
        (rat_mul_le_mul_of_nonneg_left f64Sub_le_eps2 (by decide : (0 : Rat) ≤ 4))
      have h2 := rat_mul_le_mul_of_nonneg_left hq_ge1
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (rat_sq_nonneg f64Eps))
      rw [Rat.mul_one] at h2; exact Rat.le_trans h1 h2
    have h5u : 5 * (f64Eps * f64Eps) * q ≤ f64Eps * q := by
      have h5' : 5 * f64Eps ≤ 1 := f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
      have hm := rat_mul_le_mul_of_nonneg_right
        (rat_mul_le_mul_of_nonneg_right h5' f64Eps_nn) (Rat.le_of_lt hq_pos)
      rwa [Rat.mul_assoc 5 f64Eps f64Eps, Rat.one_mul] at hm
    have hstep := Rat.le_trans hcomb (rat_add_le_add Rat.le_refl hsub_t)
    rw [oa_ring_hsq2] at hstep
    have hfin := Rat.le_trans hstep (rat_add_le_add Rat.le_refl h5u)
    have hR : 2 * f64Eps * q + f64Eps * q = 3 * f64Eps * q := by
      rw [← Rat.add_mul (2 * f64Eps) f64Eps q]
      conv => lhs; arg 1; arg 2; rw [← Rat.one_mul f64Eps]
      rw [← Rat.add_mul (2 : Rat) 1 f64Eps, show (2 : Rat) + 1 = 3 from (Rat.intCast_add 2 1).symm]
    rwa [hR] at hfin
  rcases oa_abs_sub_bounds hhSq_err with ⟨hhSq_lo0, hhSq_hi0⟩
  have hhSq_lo : (1 - 3 * f64Eps) * q ≤ hSq := by
    rwa [oa_sub_mul, Rat.one_mul]
  have hhSq_hi : hSq ≤ (1 + 3 * f64Eps) * q := by
    rwa [Rat.add_mul, Rat.one_mul]
  have h1m5_ge : (1 : Rat) / 2 ≤ 1 - 5 * f64Eps :=
    (Rat.le_iff_sub_nonneg _ _).mpr (oa_ring_1m5_ge f64Eps ▸
      oa_div_nonneg ((Rat.le_iff_sub_nonneg _ _).mp
        (f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide))) (by decide))
  have h1m3_ge : (1 : Rat) / 2 ≤ 1 - 3 * f64Eps := by
    have hle : 3 * f64Eps ≤ 5 * f64Eps := rat_mul_le_mul_of_nonneg_right (by decide) f64Eps_nn
    exact Rat.le_trans h1m5_ge (by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      exact rat_add_le_add Rat.le_refl (Rat.neg_le_neg hle))
  have hhSq_ge_half : (1 : Rat) / 2 ≤ hSq := by
    have hq2 := rat_mul_le_mul_of_nonneg_left hq_ge1
      (oa_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    rw [Rat.mul_one] at hq2
    exact Rat.le_trans hq2
      (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1m3_ge (Rat.le_of_lt hq_pos)) hhSq_lo)
  have hhSq_max : hSq ≤ f64MaxFinite := by
    have h1p3 : 1 + 3 * f64Eps ≤ 2 := by
      have h2 : (1 : Rat) + 1 = 2 := (Rat.intCast_add 1 1).symm
      exact h2 ▸ rat_add_le_add Rat.le_refl
        (f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide))
    have h1 := Rat.le_trans hhSq_hi (rat_mul_le_mul_of_nonneg_right h1p3 (Rat.le_of_lt hq_pos))
    have h2 : 2 * q ≤ ((2^106 : Nat) : Rat) :=
      oa_two_mul_pow2 105 ▸ rat_mul_le_mul_of_nonneg_left hq_le (by decide : (0 : Rat) ≤ 2)
    exact Rat.le_trans (Rat.le_trans h1 h2) (Rat.le_trans (rat_pow2_le
      (by decide)) pow2_120_le_f64Max)
  have hhSq_pos : 0 < hSq := rat_lt_of_lt_of_le (oa_div_pos (by decide) (by decide)) hhSq_ge_half
  let h := fsqrt hSq
  have hh_pos : 0 < h := hsqrt.pos hSq hhSq_pos hhSq_max
  rcases hsqrt.bound hSq (Rat.le_trans f64MinNormal_le_half hhSq_ge_half) hhSq_max with
    ⟨hh2_lo0, hh2_hi0⟩
  have hh2_lo : (1 - 5 * f64Eps) * q ≤ h * h := by
    have h1m5u : 1 - 5 * f64Eps ≤ (1 - f64Eps) * (1 - f64Eps) * (1 - 3 * f64Eps) := by
      have h7m3 : 0 ≤ 7 - 3 * f64Eps := by
        have h6 : 0 ≤ 6 + (1 - 3 * f64Eps) :=
          Rat.add_nonneg (by decide) (Rat.le_trans (oa_div_nonneg (by decide) (by decide)) h1m3_ge)
        rwa [Rat.sub_eq_add_neg 1, ← Rat.add_assoc,
          show (6 : Rat) + 1 = 7 from (Rat.intCast_add 6 1).symm, ← Rat.sub_eq_add_neg] at h6
      exact (Rat.le_iff_sub_nonneg _ _).mpr
        (oa_ring_1m5 f64Eps ▸ Rat.mul_nonneg (rat_sq_nonneg f64Eps) h7m3)
    have h1 := Rat.le_trans
      (rat_mul_le_mul_of_nonneg_left hhSq_lo (rat_sq_nonneg (1 - f64Eps))) hh2_lo0
    rw [← Rat.mul_assoc] at h1
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1m5u (Rat.le_of_lt hq_pos)) h1
  have hh2_hi : h * h ≤ (1 + 6 * f64Eps) * q := by
    have h1p6u : (1 + f64Eps) * (1 + f64Eps) * (1 + 3 * f64Eps) ≤ 1 + 6 * f64Eps := by
      have h10 : 10 * f64Eps ≤ 1 := f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
      have hu2 : f64Eps * f64Eps ≤ f64Eps := by
        have hm := rat_mul_le_mul_of_nonneg_right f64Eps_le_one f64Eps_nn; rwa [Rat.one_mul] at hm
      have hsum : 7 * f64Eps + 3 * (f64Eps * f64Eps) ≤ 10 * f64Eps := by
        have h3 := rat_mul_le_mul_of_nonneg_left hu2 (by decide : (0 : Rat) ≤ 3)
        have he : 7 * f64Eps + 3 * f64Eps = 10 * f64Eps := by
          rw [← Rat.add_mul, show (7 : Rat) + 3 = 10 from (Rat.intCast_add 7 3).symm]
        exact he ▸ rat_add_le_add Rat.le_refl h3
      exact (Rat.le_iff_sub_nonneg _ _).mpr
        (oa_ring_1p6 f64Eps ▸
          Rat.mul_nonneg f64Eps_nn ((Rat.le_iff_sub_nonneg _ _).mp (Rat.le_trans hsum h10)))
    have h1 := Rat.le_trans hh2_hi0
      (rat_mul_le_mul_of_nonneg_left hhSq_hi (rat_sq_nonneg (1 + f64Eps)))
    rw [← Rat.mul_assoc] at h1
    exact Rat.le_trans h1 (rat_mul_le_mul_of_nonneg_right h1p6u (Rat.le_of_lt hq_pos))
  have hh_ge_half : (1 : Rat) / 2 ≤ h := by
    by_cases hlt : h < (1 : Rat) / 2
    · exfalso
      have hsq := oa_sq_le_sq (Rat.le_of_lt hh_pos) (Rat.le_of_lt hlt)
      have hh2_half : (1 : Rat) / 2 ≤ h * h := by
        have hq2 := rat_mul_le_mul_of_nonneg_left hq_ge1
          (oa_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
        rw [Rat.mul_one] at hq2
        exact Rat.le_trans hq2
          (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h1m5_ge (Rat.le_of_lt hq_pos)) hh2_lo)
      have hc : ((1 : Rat) / 2) * ((1 : Rat) / 2) < (1 : Rat) / 2 :=
        (Rat.lt_iff_sub_pos _ _).mpr (oa_ring_consts.1 ▸ oa_div_pos (by decide) (by decide))
      exact (Rat.not_le.mpr hc) (Rat.le_trans hh2_half hsq)
    · exact Rat.not_lt.mp hlt
  have hh_le_2p53 : h ≤ ((2^53 : Nat) : Rat) := by
    by_cases hgt : ((2^53 : Nat) : Rat) < h
    · exfalso
      have hsq := oa_sq_le_sq (Rat.le_of_lt (rat_pow2_pos 53)) (Rat.le_of_lt hgt)
      rw [← rat_pow2_mul] at hsq
      have h1p6 : 1 + 6 * f64Eps < 2 := (Rat.lt_iff_sub_pos _ _).mpr (oa_ring_2m6 f64Eps ▸ by
        have h12 : 0 ≤ (1 - 12 * f64Eps) / 2 :=
          oa_div_nonneg ((Rat.le_iff_sub_nonneg _ _).mp
            (f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide))) (by decide)
        have := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / 2)) h12
        rw [Rat.add_zero] at this
        exact rat_lt_of_lt_of_le (oa_div_pos (by decide) (by decide)) this)
      have hlt2 : h * h < ((2^106 : Nat) : Rat) := by
        have h1 : (1 + 6 * f64Eps) * q < 2 * q := (Rat.lt_iff_sub_pos _ _).mpr (by
          rw [← oa_sub_mul]; exact Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp h1p6) hq_pos)
        have h2 : 2 * q ≤ ((2^106 : Nat) : Rat) :=
          oa_two_mul_pow2 105 ▸ rat_mul_le_mul_of_nonneg_left hq_le (by decide : (0 : Rat) ≤ 2)
        exact rat_lt_of_lt_of_le (Rat.not_le.mp fun hle =>
          (Rat.not_le.mpr h1) (Rat.le_trans hle hh2_hi)) h2
      exact (Rat.not_le.mpr hlt2) hsq
    · exact Rat.not_lt.mp hgt
  have h1h_max : ratAbs (1 / h) ≤ f64MaxFinite := by
    rw [ratAbs_of_nonneg (oa_div_nonneg (by decide) hh_pos)]
    have h1 := oa_div_le_left (by decide : (0 : Rat) ≤ 1)
      (oa_div_pos (by decide) (by decide)) hh_ge_half
    have he : (1 : Rat) / ((1 : Rat) / 2) = 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv]
    rw [he] at h1
    have h2 : (2 : Rat) ≤ ((2^120 : Nat) : Rat) := by
      have h := rat_pow2_le (show 1 ≤ 120 by decide)
      rwa [show ((2^1 : Nat) : Rat) = 2 from rfl] at h
    exact Rat.le_trans h1 (Rat.le_trans h2 pow2_120_le_f64Max)
  let invH := fdiv64 rn 1 h
  have hsub_uh : f64SubnormalHalfUlp ≤ f64Eps / h := by
    have h1 := oa_div_le_left f64Eps_nn hh_pos hh_le_2p53
    have he : f64Eps / ((2^53 : Nat) : Rat) = f64Eps * f64Eps := by
      rw [Rat.div_def f64Eps]; unfold f64Eps; rw [Rat.div_def 1, Rat.one_mul]
    exact Rat.le_trans f64Sub_le_eps2 (he ▸ h1)
  have hinv_err : ratAbs (invH - 1 / h) ≤ 2 * f64Eps / h := by
    have h1 := hrn.err_bound (1 / h) h1h_max
    rw [ratAbs_of_nonneg (oa_div_nonneg (by decide) hh_pos)] at h1
    have h2 := Rat.le_trans h1 (rat_add_le_add Rat.le_refl hsub_uh)
    rwa [oa_mul_div_assoc, Rat.mul_one, ← oa_add_div, ← oa_two_mul] at h2
  rcases oa_abs_sub_bounds hinv_err with ⟨hinv_lo0, hinv_hi0⟩
  have hinv_lo : (1 - 2 * f64Eps) / h ≤ invH := by rwa [oa_sub_div]
  have hinv_hi : invH ≤ (1 + 2 * f64Eps) / h := by rwa [oa_add_div]
  have h1m2_ge : (1 : Rat) / 2 ≤ 1 - 2 * f64Eps := by
    have hle : 2 * f64Eps ≤ 5 * f64Eps := rat_mul_le_mul_of_nonneg_right (by decide) f64Eps_nn
    exact Rat.le_trans h1m5_ge (by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      exact rat_add_le_add Rat.le_refl (Rat.neg_le_neg hle))
  have h1m2_pos : 0 < 1 - 2 * f64Eps :=
    rat_lt_of_lt_of_le (oa_div_pos (by decide) (by decide)) h1m2_ge
  have hinv_ge : (1 : Rat) / (2 * ((2^53 : Nat) : Rat)) ≤ invH := by
    have h1 := oa_div_le_right h1m2_ge hh_pos
    have h2 := oa_div_le_left
      (oa_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2)) hh_pos hh_le_2p53
    have he : (1 : Rat) / 2 / ((2^53 : Nat) : Rat) = (1 : Rat) / (2 * ((2^53 : Nat) : Rat)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_mul_rev,
        Rat.mul_comm]
    exact Rat.le_trans (he ▸ h2) (Rat.le_trans h1 hinv_lo)
  have hinv_pos : 0 < invH := rat_lt_of_lt_of_le (oa_div_pos h1m2_pos hh_pos) hinv_lo
  have h1m5_pos : 0 < 1 - 5 * f64Eps :=
    rat_lt_of_lt_of_le (oa_div_pos (by decide) (by decide)) h1m5_ge
  have hq_cancel : ∀ c : Rat, q / (c * q) = 1 / c := fun c => by
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, ← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hq_pos), Rat.one_mul]
  have hq_h2_lo : 1 / (1 + 6 * f64Eps) ≤ q / (h * h) := by
    have h1 := oa_div_le_left (Rat.le_of_lt hq_pos) (Rat.mul_pos hh_pos hh_pos) hh2_hi
    rwa [hq_cancel] at h1
  have hq_h2_hi : q / (h * h) ≤ 1 / (1 - 5 * f64Eps) := by
    have h1 := oa_div_le_left (Rat.le_of_lt hq_pos) (Rat.mul_pos h1m5_pos hq_pos) hh2_lo
    rwa [hq_cancel] at h1
  have hq_sq_div : ∀ a : Rat, q * (a / h * (a / h)) = a * a * (q / (h * h)) := fun a => by
    rw [oa_div_mul_div, oa_mul_div_assoc, oa_mul_div_assoc, Rat.mul_comm q]
  refine ⟨hinv_pos, hinv_ge, ?_, ?_⟩
  · have hmul := rat_mul_le_mul_of_nonneg_left
      (oa_sq_le_sq (Rat.le_of_lt (oa_div_pos h1m2_pos hh_pos)) hinv_lo) (Rat.le_of_lt hq_pos)
    have h2 := Rat.le_trans
      (rat_mul_le_mul_of_nonneg_left hq_h2_lo (rat_sq_nonneg (1 - 2 * f64Eps)))
      (hq_sq_div _ ▸ hmul)
    have h1p6_pos : 0 < 1 + 6 * f64Eps :=
      rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (by
        have := rat_add_le_add (Rat.le_refl (a := (1 : Rat)))
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) f64Eps_nn)
        rwa [Rat.add_zero] at this)
    have h3 : (1 - 11 * f64Eps) * (1 + 6 * f64Eps) ≤ (1 - 2 * f64Eps) * (1 - 2 * f64Eps) :=
      (Rat.le_iff_sub_nonneg _ _).mpr (oa_ring_1m11 f64Eps ▸ Rat.mul_nonneg f64Eps_nn
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) f64Eps_nn)))
    have h4 := oa_div_le_right h3 h1p6_pos
    rw [oa_mul_div_cancel_r (rat_ne_zero_of_pos h1p6_pos),
      show (1 - 2 * f64Eps) * (1 - 2 * f64Eps) / (1 + 6 * f64Eps) =
        (1 - 2 * f64Eps) * (1 - 2 * f64Eps) * (1 / (1 + 6 * f64Eps)) by
        rw [oa_mul_div_assoc, Rat.mul_one]] at h4
    exact Rat.le_trans h4 h2
  · have hmul := rat_mul_le_mul_of_nonneg_left
      (oa_sq_le_sq (Rat.le_of_lt hinv_pos) hinv_hi) (Rat.le_of_lt hq_pos)
    have h2 := Rat.le_trans (hq_sq_div _ ▸ hmul)
      (rat_mul_le_mul_of_nonneg_left hq_h2_hi (rat_sq_nonneg (1 + 2 * f64Eps)))
    have h3 : (1 + 2 * f64Eps) * (1 + 2 * f64Eps) ≤ (1 + 11 * f64Eps) * (1 - 5 * f64Eps) := by
      have h59 : 59 * f64Eps ≤ 2 := f64Eps_mul_le (by decide)
        (by rw [show (1000 : Rat) * 2 = 2000 from (Rat.intCast_mul 1000 2).symm]; decide)
      exact (Rat.le_iff_sub_nonneg _ _).mpr
        (oa_ring_1p11 f64Eps ▸ Rat.mul_nonneg f64Eps_nn ((Rat.le_iff_sub_nonneg _ _).mp h59))
    have h4 := oa_div_le_right h3 h1m5_pos
    rw [oa_mul_div_cancel_r (rat_ne_zero_of_pos h1m5_pos),
      show (1 + 2 * f64Eps) * (1 + 2 * f64Eps) / (1 - 5 * f64Eps) =
        (1 + 2 * f64Eps) * (1 + 2 * f64Eps) * (1 / (1 - 5 * f64Eps)) by
        rw [oa_mul_div_assoc, Rat.mul_one]] at h4
    exact Rat.le_trans h2 h4

private theorem f64_unitNormal_post_bounds (rn : Rat → Rat) (hrn : IsIEEE64Rounding rn)
    (dxI dyI : Int) (invH : Rat)
    (hqI_ge1 : 1 ≤ dxI * dxI + dyI * dyI)
    (hinv_pos : 0 < invH)
    (hinv_ge : (1 : Rat) / (2 * ((2^53 : Nat) : Rat)) ≤ invH)
    (hq_lo : 1 - 11 * f64Eps ≤
      ((dxI : Rat) * (dxI : Rat) + (dyI : Rat) * (dyI : Rat)) * (invH * invH))
    (hq_hi : ((dxI : Rat) * (dxI : Rat) + (dyI : Rat) * (dyI : Rat)) * (invH * invH) ≤
      1 + 11 * f64Eps) :
    let dx : Rat := (dxI : Rat)
    let dy : Rat := (dyI : Rat)
    let ux := fmul64 rn dx invH
    let uy := fmul64 rn dy invH
    ratAbs ((uy * uy + (-ux) * (-ux)) - 1) ≤ 16 * f64Eps ∧
    (uy * dx + (-ux) * dy) * (uy * dx + (-ux) * dy) ≤
      (4 * f64Eps) * (4 * f64Eps) * (dx * dx + dy * dy) ∧
    ratAbs uy ≤ 2 ∧ ratAbs (-ux) ≤ 2 := by
  let dx : Rat := (dxI : Rat); let dy : Rat := (dyI : Rat)
  let q : Rat := dx * dx + dy * dy
  have hq_ge1 : 1 ≤ q := by
    have h := Rat.intCast_le_intCast.mpr hqI_ge1
    simpa only [q, dx, dy, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] using h
  have hq_pos : 0 < q := rat_lt_of_lt_of_le (by decide) hq_ge1
  have hq_inv2_le2 : q * (invH * invH) ≤ 2 := by
    have h11 : 11 * f64Eps ≤ 1 := f64Eps_mul_le (by decide) (by rw [Rat.mul_one]; decide)
    have h2 : (1 : Rat) + 1 = 2 := (Rat.intCast_add 1 1).symm
    exact Rat.le_trans hq_hi (h2 ▸ rat_add_le_add Rat.le_refl h11)
  have hcomp_le : ∀ a : Rat, (a * invH) * (a * invH) ≤ q * (invH * invH) →
    ratAbs (a * invH) ≤ 3 / 2 := by
    intro a hsq
    by_cases hgt : (3 : Rat) / 2 < ratAbs (a * invH)
    · exfalso
      have h1 := oa_sq_le_sq (oa_div_nonneg (by decide) (by decide)) (Rat.le_of_lt hgt)
      rw [oa_abs_sq] at h1
      have hc : (2 : Rat) < ((3 : Rat) / 2) * ((3 : Rat) / 2) :=
        (Rat.lt_iff_sub_pos _ _).mpr (oa_ring_consts.2.1 ▸ oa_div_pos (by decide) (by decide))
      exact (Rat.not_le.mpr hc) (Rat.le_trans h1 (Rat.le_trans hsq hq_inv2_le2))
    · exact Rat.not_lt.mp hgt
  have hq_split : q * (invH * invH) = (dx * invH) * (dx * invH) + (dy * invH) * (dy * invH) := by
    dsimp only [q]; rw [Rat.add_mul, oa_mul4 dx invH dx invH, oa_mul4 dy invH dy invH]
  have hdxinv_le : ratAbs (dx * invH) ≤ 3 / 2 := hcomp_le dx (by
    rw [hq_split]
    have := rat_add_le_add (Rat.le_refl (a := (dx * invH) * (dx * invH)))
      (rat_sq_nonneg (dy * invH))
    rwa [Rat.add_zero] at this)
  have hdyinv_le : ratAbs (dy * invH) ≤ 3 / 2 := hcomp_le dy (by
    rw [hq_split, Rat.add_comm]
    have := rat_add_le_add (Rat.le_refl (a := (dy * invH) * (dy * invH)))
      (rat_sq_nonneg (dx * invH)); rwa [Rat.add_zero] at this)
  have h32_max : (3 : Rat) / 2 ≤ f64MaxFinite := by
    have h1 : (3 : Rat) / 2 ≤ 2 := by
      have h := oa_nat_div_le (a := 3) (b := 2) (c := 2) (d := 1)
        (by decide) (by decide) (by decide)
      rwa [show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 from oa_div_one 2] at h
    have h2 : (2 : Rat) ≤ ((2^120 : Nat) : Rat) := by
      have h := rat_pow2_le (show 1 ≤ 120 by decide)
      rwa [show ((2^1 : Nat) : Rat) = 2 from rfl] at h
    exact Rat.le_trans h1 (Rat.le_trans h2 pow2_120_le_f64Max)
  let ux := fmul64 rn dx invH; let uy := fmul64 rn dy invH
  have hux_err := hrn.err_bound (dx * invH) (Rat.le_trans hdxinv_le h32_max)
  have huy_err := hrn.err_bound (dy * invH) (Rat.le_trans hdyinv_le h32_max)
  have hcomp_abs : ∀ a : Rat, ratAbs a ≤ 3 / 2 → ratAbs (rn a) ≤ 2 := by
    intro a ha
    have h1 := Rat.le_trans (rn_abs_le hrn (Rat.le_trans ha h32_max))
      (rat_add_le_add
        (rat_mul_le_mul_of_nonneg_left ha (Rat.add_nonneg (by decide) f64Eps_nn)) Rat.le_refl)
    have h3 : (1 + (1 : Rat) / 1000) * ((3 : Rat) / 2) + (1 : Rat) / 1000 ≤ 2 :=
      (Rat.le_iff_sub_nonneg _ _).mpr (oa_ring_consts.2.2.1 ▸ oa_div_nonneg (by decide) (by decide))
    have h2 := rat_add_le_add
      (rat_mul_le_mul_of_nonneg_right
        (rat_add_le_add (Rat.le_refl : (1 : Rat) ≤ 1) f64Eps_le_inv1000)
        (oa_div_nonneg (by decide : (0 : Rat) ≤ 3) (by decide : (0 : Rat) < 2))) f64Sub_le_inv1000
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  have hux_abs : ratAbs ux ≤ 2 := hcomp_abs (dx * invH) hdxinv_le
  have huy_abs : ratAbs uy ≤ 2 := hcomp_abs (dy * invH) hdyinv_le
  have htight : ∀ a b : Rat, ratAbs b ≤ 3 / 2 →
      ratAbs (a - b) ≤ f64Eps * ratAbs b + f64SubnormalHalfUlp →
      ratAbs (a * a - b * b) ≤ (21 : Rat) / 10 * f64Eps * (b * b) + 4 * f64SubnormalHalfUlp := by
    intro a b hb herr
    rw [(oa_ring_sq_diff a b).2, ratAbs_mul]
    have hab_le : ratAbs (a + b) ≤ (2 + f64Eps) * ratAbs b + f64SubnormalHalfUlp := by
      have he3 : (a - b) + (b + b) = a + b := by
        rw [← Rat.add_assoc, oa_sub_add]
      have h3 := Rat.le_trans (he3 ▸ ratAbs_add_le (a - b) (b + b))
        (rat_add_le_add herr (ratAbs_add_le b b))
      have hR : f64Eps * ratAbs b + f64SubnormalHalfUlp + (ratAbs b + ratAbs b) =
          (2 + f64Eps) * ratAbs b + f64SubnormalHalfUlp := by
        rw [← oa_two_mul, Rat.add_assoc, Rat.add_comm f64SubnormalHalfUlp, ← Rat.add_assoc,
          Rat.add_comm (f64Eps * _), Rat.add_mul]
      rwa [hR] at h3
    have hm := Rat.le_trans (rat_mul_le_mul_of_nonneg_right herr (ratAbs_nonneg (a + b)))
      (rat_mul_le_mul_of_nonneg_left hab_le
        (Rat.add_nonneg (Rat.mul_nonneg f64Eps_nn (ratAbs_nonneg b)) f64Sub_nn))
    rw [oa_ring_hexp, oa_abs_sq] at hm
    have h22 : 2 + 2 * f64Eps ≤ (21 : Rat) / 10 :=
      Rat.le_trans (rat_add_le_add (Rat.le_refl : (2 : Rat) ≤ 2)
          (rat_mul_le_mul_of_nonneg_left f64Eps_le_inv1000 (by decide : (0 : Rat) ≤ 2)))
        ((Rat.le_iff_sub_nonneg _ _).mpr
          (oa_ring_consts.2.2.2.1 ▸ oa_div_nonneg (by decide) (by decide)))
    have h2u : 2 + f64Eps ≤ (21 : Rat) / 10 :=
      Rat.le_trans (rat_add_le_add Rat.le_refl (by
        rw [oa_two_mul]; have := rat_add_le_add (Rat.le_refl (a := f64Eps)) f64Eps_nn
        rwa [Rat.add_zero] at this)) h22
    have hcoef : (2 + 2 * f64Eps) * ratAbs b + f64SubnormalHalfUlp ≤ 4 :=
      Rat.le_trans (rat_add_le_add
          (Rat.le_trans (rat_mul_le_mul_of_nonneg_right h22 (ratAbs_nonneg b))
            (rat_mul_le_mul_of_nonneg_left hb (oa_div_nonneg (by decide) (by decide))))
          f64Sub_le_inv1000)
        ((Rat.le_iff_sub_nonneg _ _).mpr
          (oa_ring_consts.2.2.2.2 ▸ oa_div_nonneg (by decide) (by decide)))
    exact Rat.le_trans hm (rat_add_le_add
      (rat_mul_le_mul_of_nonneg_right
        (rat_mul_le_mul_of_nonneg_right h2u f64Eps_nn) (rat_sq_nonneg b))
      (rat_mul_le_mul_of_nonneg_right hcoef f64Sub_nn))
  have hnsq_step : ratAbs ((ux * ux + uy * uy) - q * (invH * invH)) ≤ 5 * f64Eps := by
    have he : (ux * ux + uy * uy) - q * (invH * invH) =
        (ux * ux - (dx * invH) * (dx * invH)) + (uy * uy - (dy * invH) * (dy * invH)) := by
      rw [hq_split]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; exact oa_add4 ..
    have hsum := Rat.le_trans (he ▸ ratAbs_add_le _ _)
      (rat_add_le_add (htight ux (dx * invH) hdxinv_le hux_err)
        (htight uy (dy * invH) hdyinv_le huy_err))
    have hL : (21 : Rat) / 10 * f64Eps * ((dx * invH) * (dx * invH)) + 4 * f64SubnormalHalfUlp +
        ((21 : Rat) / 10 * f64Eps * ((dy * invH) * (dy * invH)) + 4 * f64SubnormalHalfUlp) =
        (21 : Rat) / 10 * f64Eps * (q * (invH * invH)) + 8 * f64SubnormalHalfUlp := by
      rw [oa_add4, ← Rat.mul_add, ← hq_split, ← Rat.add_mul,
        show (4 : Rat) + 4 = 8 from (Rat.intCast_add 4 4).symm]
    rw [hL] at hsum
    have hsub8 : 8 * f64SubnormalHalfUlp ≤ (1 : Rat) / 10 * f64Eps := by
      have h1 := rat_mul_le_mul_of_nonneg_left f64Sub_le_eps2 (by decide : (0 : Rat) ≤ 8)
      have h2 := rat_mul_le_mul_of_nonneg_right
        (rat_mul_le_mul_of_nonneg_left f64Eps_le_inv1000 (by decide : (0 : Rat) ≤ 8)) f64Eps_nn
      have hc : 8 * ((1 : Rat) / 1000) ≤ (1 : Rat) / 10 := by
        rw [oa_mul_div_assoc, Rat.mul_one]
        exact oa_nat_div_le (a := 8) (b := 1000) (c := 1) (d := 10)
          (by decide) (by decide) (by decide)
      rw [← Rat.mul_assoc 8 f64Eps f64Eps] at h1
      exact Rat.le_trans h1 (Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_right hc f64Eps_nn))
    have htot := Rat.le_trans hsum (rat_add_le_add
      (rat_mul_le_mul_of_nonneg_left hq_inv2_le2
        (Rat.mul_nonneg (oa_div_nonneg (by decide) (by decide)) f64Eps_nn)) hsub8)
    have hc : (21 : Rat) / 10 * f64Eps * 2 + (1 : Rat) / 10 * f64Eps ≤ 5 * f64Eps :=
      (Rat.le_iff_sub_nonneg _ _).mpr (oa_ring_nsq5 f64Eps ▸
        Rat.mul_nonneg (oa_div_nonneg (by decide) (by decide)) f64Eps_nn)
    exact Rat.le_trans htot hc
  have hnorm_bound : ratAbs ((uy * uy + (-ux) * (-ux)) - 1) ≤ 16 * f64Eps := by
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm (uy * uy)]
    have hq_err : ratAbs (q * (invH * invH) - 1) ≤ 11 * f64Eps := by
      apply ratAbs_le_iff.mpr; constructor
      · have h1 := rat_add_le_add hq_lo (Rat.le_refl (a := (-1 : Rat)))
        rwa [Rat.sub_eq_add_neg 1, Rat.add_comm 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
          ← Rat.sub_eq_add_neg] at h1
      · have h2 := rat_add_le_add hq_hi (Rat.le_refl (a := (-1 : Rat)))
        rwa [Rat.add_comm 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
          ← Rat.sub_eq_add_neg] at h2
    have htot := Rat.le_trans (oa_abs_tri (ux * ux + uy * uy) (q * (invH * invH)) 1)
      (rat_add_le_add hnsq_step hq_err)
    rwa [← Rat.add_mul, show (5 : Rat) + 11 = 16 from (Rat.intCast_add 5 11).symm] at htot
  have hortho : (uy * dx + (-ux) * dy) * (uy * dx + (-ux) * dy) ≤
    (4 * f64Eps) * (4 * f64Eps) * q := by
    have habs : ratAbs (uy * dx + (-ux) * dy) ≤
        2 * f64Eps * ratAbs dx * ratAbs dy * invH + f64SubnormalHalfUlp * (ratAbs dx +
          ratAbs dy) := by
      rw [oa_ring_ortho ux uy dx dy invH]
      have h1 := Rat.le_trans (oa_abs_sub_le _ _)
        (rat_add_le_add
          (by rw [ratAbs_mul]; exact rat_mul_le_mul_of_nonneg_right huy_err (ratAbs_nonneg dx))
          (by rw [ratAbs_mul]; exact rat_mul_le_mul_of_nonneg_right hux_err (ratAbs_nonneg dy)))
      rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hinv_pos),
        oa_ring_ortho_abs] at h1
      exact h1
    have h2ab : 2 * ratAbs dx * ratAbs dy ≤ q := by
      have he2 := (oa_ring_sq_diff (ratAbs dx) (ratAbs dy)).1
      rw [oa_abs_sq, oa_abs_sq] at he2
      exact (Rat.le_iff_sub_nonneg _ _).mpr (he2 ▸ rat_sq_nonneg _)
    have hint_le_sq : ∀ k : Int, (k.natAbs : Int) ≤ k * k := fun k => by
      have h1 : (k.natAbs : Int) * (k.natAbs : Int) = k * k := Int.natAbs_mul_self
      by_cases hz : k.natAbs = 0
      · rw [hz, Int.natAbs_eq_zero.mp hz]; decide
      · have hge1 : (1 : Int) ≤ (k.natAbs : Int) := Int.ofNat_le.mpr (Nat.pos_of_ne_zero hz)
        have hm := Int.mul_le_mul_of_nonneg_left hge1 (Int.natCast_nonneg k.natAbs)
        rwa [Int.mul_one, h1] at hm
    have hsum_q : ratAbs dx + ratAbs dy ≤ 2 * q := by
      have hdx_q : ratAbs dx ≤ q := Rat.le_trans (oa_abs_int_le (Nat.le_refl dxI.natAbs)) (by
        have h2 := Rat.intCast_le_intCast.mpr (hint_le_sq dxI)
        simp only [Rat.intCast_natCast, Rat.intCast_mul] at h2
        have hle := rat_add_le_add (Rat.le_refl (a := dx * dx)) (rat_sq_nonneg dy)
        rw [Rat.add_zero] at hle; exact Rat.le_trans h2 hle)
      have hdy_q : ratAbs dy ≤ q := Rat.le_trans (oa_abs_int_le (Nat.le_refl dyI.natAbs)) (by
        have h2 := Rat.intCast_le_intCast.mpr (hint_le_sq dyI)
        simp only [Rat.intCast_natCast, Rat.intCast_mul] at h2
        have hle := rat_add_le_add (rat_sq_nonneg dx) (Rat.le_refl (a := dy * dy))
        rw [Rat.zero_add] at hle; exact Rat.le_trans h2 hle)
      exact oa_two_mul q ▸ rat_add_le_add hdx_q hdy_q
    have h2sub : 2 * f64SubnormalHalfUlp ≤ f64Eps * invH :=
      Rat.le_trans f64Sub_two_le_eps_inv54 (rat_mul_le_mul_of_nonneg_left hinv_ge f64Eps_nn)
    have hterm1 : 2 * f64Eps * ratAbs dx * ratAbs dy * invH ≤ f64Eps * q * invH := by
      have hm := rat_mul_le_mul_of_nonneg_right h2ab
        (Rat.mul_nonneg f64Eps_nn (Rat.le_of_lt hinv_pos))
      have hL : 2 * ratAbs dx * ratAbs dy * (f64Eps * invH) =
          2 * f64Eps * ratAbs dx * ratAbs dy * invH := by
        rw [← Rat.mul_assoc (2 * ratAbs dx * ratAbs dy),
          oa_mul_rcomm (2 * ratAbs dx) (ratAbs dy) f64Eps,
          oa_mul_rcomm 2 (ratAbs dx) f64Eps]
      have hR : q * (f64Eps * invH) = f64Eps * q * invH := by
        rw [← Rat.mul_assoc, Rat.mul_comm q f64Eps]
      rwa [hL, hR] at hm
    have hterm2 : f64SubnormalHalfUlp * (ratAbs dx + ratAbs dy) ≤ f64Eps * q * invH := by
      have h1 := rat_mul_le_mul_of_nonneg_left hsum_q f64Sub_nn
      have h2 := rat_mul_le_mul_of_nonneg_right h2sub (Rat.le_of_lt hq_pos)
      rw [Rat.mul_comm 2 f64SubnormalHalfUlp, Rat.mul_assoc f64SubnormalHalfUlp 2 q,
        oa_mul_rcomm f64Eps invH q] at h2
      exact Rat.le_trans h1 h2
    have habs2 : ratAbs (uy * dx + (-ux) * dy) ≤ 2 * f64Eps * q * invH := by
      have h := Rat.le_trans habs (rat_add_le_add hterm1 hterm2)
      rwa [← oa_two_mul, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2] at h
    rw [← oa_abs_sq]
    have hsq := oa_sq_le_sq (ratAbs_nonneg _) habs2
    rw [oa_ring_sq4] at hsq
    have h2 := Rat.le_trans hsq (rat_mul_le_mul_of_nonneg_left hq_inv2_le2
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (rat_sq_nonneg f64Eps))
        (Rat.le_of_lt hq_pos)))
    have hR : (4 * f64Eps) * (4 * f64Eps) * q = (4 * (f64Eps * f64Eps) * q) * 4 := by
      rw [oa_mul4 4 f64Eps 4 f64Eps, Rat.mul_assoc 4 4 (f64Eps * f64Eps),
        Rat.mul_comm 4 (4 * (f64Eps * f64Eps)), oa_mul_rcomm (4 * (f64Eps * f64Eps)) 4 q]
    rw [hR]
    exact Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_left (by decide : (2 : Rat) ≤ 4)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (rat_sq_nonneg f64Eps))
        (Rat.le_of_lt hq_pos)))
  exact ⟨hnorm_bound, hortho, huy_abs, ratAbs_neg ux ▸ hux_abs⟩

/--
  **IEEE-754 `GetUnitNormal` Unit-Norm & Orthogonality Theorem**:
  For ANY compliant binary64 rounding `rn` (`IsIEEE64Rounding rn`), ANY compliant `fsqrt`
  (`IsIEEE64Sqrt fsqrt`), and ANY non-degenerate `PointI64` edge `(p1, p2)` with `|dx|, |dy| ≤
    2^52`:
  1. `ratAbs (n.normSq - 1) ≤
    16 * f64Eps` (`2^(-49)`, non-vacuously discharging Track A on EVERY edge);
  2. `(n.x * dx + n.y * dy)² ≤ (4 * f64Eps)² * (dx² + dy²)`;
  3. `ratAbs n.x ≤ 2 ∧ ratAbs n.y ≤ 2`.
-/
theorem getUnitNormalF64_bounds (rn fsqrt : Rat → Rat)
    (hrn : IsIEEE64Rounding rn) (hsqrt : IsIEEE64Sqrt fsqrt)
    (p1 p2 : PointI64)
    (hne : p1.x ≠ p2.x ∨ p1.y ≠ p2.y)
    (hdx : (p2.x.toInt - p1.x.toInt).natAbs ≤ 2^52)
    (hdy : (p2.y.toInt - p1.y.toInt).natAbs ≤ 2^52) :
    let n := getUnitNormalF64 rn fsqrt p1 p2
    let dx : Rat := ((p2.x.toInt - p1.x.toInt : Int) : Rat)
    let dy : Rat := ((p2.y.toInt - p1.y.toInt : Int) : Rat)
    ratAbs (n.normSq - 1) ≤ 16 * f64Eps ∧
    (n.x * dx + n.y * dy) * (n.x * dx + n.y * dy) ≤
      (4 * f64Eps) * (4 * f64Eps) * (dx * dx + dy * dy) ∧
    ratAbs n.x ≤ 2 ∧ ratAbs n.y ≤ 2 := by
  have hneqB : (p1.x == p2.x && p1.y == p2.y) = false := by
    rcases hne with hx | hy
    · simp [beq_false_of_ne hx]
    · simp [beq_false_of_ne hy]
  let dxI : Int := p2.x.toInt - p1.x.toInt
  let dyI : Int := p2.y.toInt - p1.y.toInt
  have hneI : dxI ≠ 0 ∨ dyI ≠ 0 := by
    rcases hne with hx | hy
    · left; intro h; apply hx; exact Int64.toInt_inj.mp (Int.sub_eq_zero.mp h).symm
    · right; intro h; apply hy; exact Int64.toInt_inj.mp (Int.sub_eq_zero.mp h).symm
  have hsq_pos : ∀ k : Int, k ≠ 0 → 1 ≤ k * k := fun k hk => by
    have hp := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hk)
    have hm := Int.mul_pos hp hp
    have he : (k.natAbs : Int) * (k.natAbs : Int) = k * k := Int.natAbs_mul_self
    rwa [he] at hm
  have hqI_ge1 : 1 ≤ dxI * dxI + dyI * dyI := by
    rcases hneI with hx | hy
    · have := Int.add_le_add (hsq_pos dxI hx) (int_sq_nonneg dyI); rwa [Int.add_zero] at this
    · have := Int.add_le_add (int_sq_nonneg dxI) (hsq_pos dyI hy); rwa [Int.zero_add] at this
  have hq_ge1 : 1 ≤ (dxI : Rat) * (dxI : Rat) + (dyI : Rat) * (dyI : Rat) := by
    have h := Rat.intCast_le_intCast.mpr hqI_ge1
    simpa only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one] using h
  rcases f64_hypot_inv_bounds rn fsqrt hrn hsqrt (dxI : Rat) (dyI : Rat) hq_ge1
    (oa_abs_int_le hdx) (oa_abs_int_le hdy) with ⟨hinv_pos, hinv_ge, hq_lo, hq_hi⟩
  have hpost := f64_unitNormal_post_bounds rn hrn dxI dyI _ hqI_ge1 hinv_pos hinv_ge hq_lo hq_hi
  unfold getUnitNormalF64
  simp only [hneqB, Bool.false_eq_true, ↓reduceIte]
  rw [hrn.exact_int (p2.x.toInt - p1.x.toInt) (Nat.le_trans hdx (by decide : 2^52 ≤ 2^53)),
      hrn.exact_int (p2.y.toInt - p1.y.toInt) (Nat.le_trans hdy (by decide : 2^52 ≤ 2^53))]
  unfold VecQ.normSq
  exact hpost

/-! ## 3. Constructive Non-Vacuous Inhabitation of `IsIEEE64Sqrt` -/

private def sqrtWitness (q : Rat) : Rat :=
  if q ≤ 0 then 0
  else
    let p : Nat := q.num.toNat
    let d : Nat := q.den
    let k : Nat := 2^53
    let s : Nat := Nat.sqrt (p * d * k * k)
    (s : Rat) / ((d * k : Nat) : Rat)

private theorem sqrtWitness_spec (q : Rat) (hq : 0 < q) :
    0 < sqrtWitness q ∧
    (1 - f64Eps) * (1 - f64Eps) * q ≤ sqrtWitness q * sqrtWitness q ∧
    sqrtWitness q * sqrtWitness q ≤ (1 + f64Eps) * (1 + f64Eps) * q := by
  have hnotle : ¬ (q ≤ 0) := Rat.not_le.mpr hq
  have hd_pos : 0 < q.den := q.den_pos
  have hdQ_pos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr hd_pos
  have hq_eq : q = (q.num : Rat) / (q.den : Rat) := by
    have hs := Rat.mkRat_self q
    rw [Rat.mkRat_eq_div, ← Rat.intCast_natCast] at hs; exact hs.symm
  have hnum_pos : 0 < q.num := by
    by_cases h : 0 < q.num
    · exact h
    · exfalso
      have hle : (q.num : Rat) ≤ 0 :=
        Rat.intCast_le_intCast.mpr (Int.not_lt.mp h)
      have hqle : q ≤ 0 := by
        rw [hq_eq]
        have h1 := oa_div_le_right hle hdQ_pos
        rwa [Rat.div_def 0, Rat.zero_mul] at h1
      exact hnotle hqle
  let p : Nat := q.num.toNat
  let d : Nat := q.den
  let k : Nat := 2^53
  let M : Nat := p * d * k * k
  let s : Nat := Nat.sqrt M
  have hp_pos : 0 < p := Int.ofNat_lt.mp (by
    rw [Int.toNat_of_nonneg (Int.le_of_lt hnum_pos)]; exact hnum_pos)
  have hp_cast : (p : Rat) = (q.num : Rat) := by
    rw [← Rat.intCast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.le_of_lt hnum_pos)
  have hk_pos : 0 < k := Nat.two_pow_pos 53
  have hkQ_pos : (0 : Rat) < (k : Rat) := Rat.natCast_pos.mpr hk_pos
  have hdk_pos : 0 < d * k := Nat.mul_pos hd_pos hk_pos
  have hdkQ_pos : (0 : Rat) < ((d * k : Nat) : Rat) := Rat.natCast_pos.mpr hdk_pos
  have hdk2_pos : (0 : Rat) < ((d * k : Nat) : Rat) * ((d * k : Nat) : Rat) :=
    Rat.mul_pos hdkQ_pos hdkQ_pos
  have hM_ge : k * k ≤ M := by
    have h1 := Nat.mul_le_mul_right (k * k) (Nat.mul_pos hp_pos hd_pos)
    simpa [M, Nat.one_mul, Nat.mul_assoc] using h1
  have hs_ge_k : k ≤ s := by
    by_cases hlt : s < k
    · exfalso
      have hsq : (s + 1) * (s + 1) ≤ k * k := Nat.mul_le_mul hlt hlt
      exact Nat.not_lt_of_ge (Nat.le_trans hsq hM_ge) (Nat.lt_succ_sqrt M)
    · exact Nat.not_lt.mp hlt
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le hk_pos hs_ge_k
  have hr_eq : sqrtWitness q = (s : Rat) / ((d * k : Nat) : Rat) := by
    unfold sqrtWitness; rw [ite_eq_right hnotle]
  have hr_pos : 0 < sqrtWitness q := by
    rw [hr_eq]; exact oa_div_pos (Rat.natCast_pos.mpr hs_pos) hdkQ_pos
  have hr_sq : sqrtWitness q * sqrtWitness q =
      ((s * s : Nat) : Rat) / (((d * k : Nat) : Rat) * ((d * k : Nat) : Rat)) := by
    rw [hr_eq, oa_div_mul_div, ← Rat.natCast_mul s s]
  have hq_M : q = (M : Rat) / (((d * k : Nat) : Rat) * ((d * k : Nat) : Rat)) := by
    have hdne : (d : Rat) ≠ 0 := rat_ne_zero_of_pos hdQ_pos
    have hkne : (k : Rat) ≠ 0 := rat_ne_zero_of_pos hkQ_pos
    rw [hq_eq, ← hp_cast]
    simp only [M, Rat.natCast_mul]
    rw [oa_mul4 (d : Rat) (k : Rat) (d : Rat) (k : Rat),
      Rat.mul_assoc (p : Rat) (d : Rat) (k : Rat),
      Rat.mul_assoc (p : Rat) ((d : Rat) * (k : Rat)) (k : Rat),
      Rat.mul_assoc (d : Rat) (k : Rat) (k : Rat),
      ← Rat.mul_assoc (p : Rat) (d : Rat) ((k : Rat) * (k : Rat)),
      ← oa_div_mul_div ((p : Rat) * (d : Rat)) ((d : Rat) * (d : Rat)) ((k : Rat) * (k : Rat))
        ((k : Rat) * (k : Rat)),
      Rat.div_def ((k : Rat) * (k : Rat)), Rat.mul_inv_cancel _
        (rat_ne_zero_of_pos (Rat.mul_pos hkQ_pos hkQ_pos)), Rat.mul_one,
      ← oa_div_mul_div (p : Rat) (d : Rat) (d : Rat) (d : Rat),
      Rat.div_def (d : Rat) (d : Rat), Rat.mul_inv_cancel _ hdne, Rat.mul_one]
  refine ⟨hr_pos, ?_, ?_⟩
  · have hnat_step : (k - 1) * (s + 1) ≤ k * s := by
      have h1 : (k - 1) * (s + 1) + (s + 1) = k * (s + 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
      have h2 : k * (s + 1) = k * s + k := Nat.mul_succ k s
      have h3 : (k - 1) * (s + 1) + (s + 1) ≤ k * s + (s + 1) := by
        rw [h1, h2]; exact Nat.add_le_add_left (Nat.le_trans hs_ge_k (Nat.le_succ s)) (k * s)
      exact Nat.le_of_add_le_add_right h3
    have h1mu_eq : 1 - f64Eps = ((k - 1 : Nat) : Rat) / (k : Rat) := by
      unfold f64Eps
      have hk1 : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
        rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add,
            Nat.sub_add_cancel hk_pos]
      have hsub : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
        rw [← hk1, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rw [hsub, oa_sub_div, Rat.div_def (k : Rat) (k : Rat),
        Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hkQ_pos)]
    have hlin : (1 - f64Eps) * ((s + 1 : Nat) : Rat) ≤ (s : Rat) := by
      rw [h1mu_eq]
      have hdiv := oa_div_le_right (Rat.natCast_le_natCast.mpr hnat_step) hkQ_pos
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.mul_comm (k : Rat) (s : Rat),
        oa_mul_div_cancel_r (rat_ne_zero_of_pos hkQ_pos), Rat.mul_comm ((k - 1 : Nat) : Rat),
        ← oa_mul_div_assoc ((s + 1 : Nat) : Rat) ((k - 1 : Nat) : Rat) (k : Rat),
        Rat.mul_comm] at hdiv
      exact hdiv
    have h1mu_nn : 0 ≤ 1 - f64Eps := (Rat.le_iff_sub_nonneg f64Eps 1).mp f64Eps_le_one
    have hsq_step := oa_sq_le_sq (Rat.mul_nonneg h1mu_nn Rat.natCast_nonneg) hlin
    rw [oa_mul4 (1 - f64Eps) _ (1 - f64Eps) _, ← Rat.natCast_mul, ← Rat.natCast_mul] at hsq_step
    have hM_le : (M : Rat) ≤ (((s + 1) * (s + 1) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_succ_sqrt M))
    have hM_bound := Rat.le_trans
      (rat_mul_le_mul_of_nonneg_left hM_le (rat_sq_nonneg (1 - f64Eps))) hsq_step
    have hdiv := oa_div_le_right hM_bound hdk2_pos
    rw [hr_sq, hq_M]; rwa [← oa_mul_div_assoc] at hdiv
  · have hle_M : ((s * s : Nat) : Rat) ≤ (M : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.sqrt_le M)
    have hr2_le_q : sqrtWitness q * sqrtWitness q ≤ q := by
      rw [hr_sq, hq_M]; exact oa_div_le_right hle_M hdk2_pos
    have h1le : (1 : Rat) ≤ (1 + f64Eps) * (1 + f64Eps) := by
      have h1 : (1 : Rat) ≤ 1 + f64Eps := by
        have := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) f64Eps_nn; rwa [Rat.add_zero] at this
      have h := oa_sq_le_sq (by decide : (0 : Rat) ≤ 1) h1; rwa [Rat.one_mul] at h
    have hq_le := rat_mul_le_mul_of_nonneg_right h1le (Rat.le_of_lt hq)
    rw [Rat.one_mul] at hq_le
    exact Rat.le_trans hr2_le_q hq_le

/--
  Constructive non-vacuous inhabitation of `IsIEEE64Sqrt` in pure Lean 4 `Init`:
  witnessed by exact integer-scaled `Nat.sqrt` at `2^53` precision (`sqrtWitness`), which
  satisfies `pos` and `bound` for EVERY positive rational `q > 0`.
-/
theorem isIEEE64Sqrt_nonempty : ∃ f, IsIEEE64Sqrt f :=
  ⟨sqrtWitness,
    ⟨fun q hq _ => (sqrtWitness_spec q hq).1,
     fun q hmin _ =>
       have hq : 0 < q := rat_lt_of_lt_of_le (oa_div_pos (by decide) (rat_pow2_pos 1022)) hmin
       (sqrtWitness_spec q hq).2⟩⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
