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

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.OffsetMath: Machine-checked Track A (exact rational)
  non-vacuous geometric envelopes for ALL 4 `JoinType`s in
  `LeanQbe.T.Examples.Clipper2.Ref.Offset` (Seth Hillbrand's `USINGZ` contract and
  Track A / Track B unconditional hole monotonicity live in
  `LeanQbe.T.Examples.Clipper2.Proofs.OffsetHoleMath`; IEEE-754 binary64 rounding bounds
  live in `OffsetArithMath` / `OffsetJoinArithMath`).

  Headline theorems:
  1. `approxUnitNormal_exists_diagonal45` (non-vacuous 45° rational diagonal normal witness)
  2. `doBevel_inscribed_chord` & `doBevel_inscribed_chord_exact`
  3. `doMiter_intersection_and_limit` & `doMiter_intersection_and_limit_exact`
  4. `setArcSteps_sagitta_eq_effectiveArcTol`, `doRound_inscribed_chord_sagitta`,
     `doRound_inscribed_chord_sagitta_exact`, `setArcSteps_absDeltaPi_cap_witness`,
     `inscribedChord_midpoint_below_R`, `concaveStripCorner_inside_next_disk`
  5. `doSquare_tangent_and_acute_clamp` & `doSquare_clamped_segment_envelope`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

/-! ## 0. Pure `Rat` & `VecQ` Algebraic Micro-Kit -/

private theorem om_zero_sub (a : Rat) : 0 - a = -a := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem om_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem om_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem om_add_sub_cancel_l (a b : Rat) : a + b - a = b := by
  rw [Rat.add_comm, om_add_sub_cancel]
private theorem om_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem om_sub_self_sub (a b : Rat) : a - (a - b) = b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
    Rat.add_neg_cancel, Rat.zero_add]
private theorem om_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
private theorem om_mul4 (a b c d : Rat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Rat.mul_assoc a b, Rat.mul_comm b (c * d), Rat.mul_assoc c d b, Rat.mul_comm d b,
    ← Rat.mul_assoc a c]
private theorem om_mul_rcomm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]
private theorem om_mul_lcomm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
private theorem om_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
private theorem om_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
private theorem om_two_mul (a : Rat) : 2 * a = a + a := by
  rw [show (2 : Rat) = 1 + 1 from Rat.intCast_add 1 1, Rat.add_mul, Rat.one_mul]
private theorem om_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  have hge := rat_sq_nonneg a
  by_cases h0 : a * a = 0
  · exfalso; rcases Rat.mul_eq_zero.mp h0 with h | h <;> exact ha h
  · exact Rat.not_le.mp fun hle => h0 (Rat.le_antisymm hle hge)
private theorem om_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]
private theorem om_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, om_div_cancel hb]
private theorem om_mul_div_cancel_r {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one]
private theorem om_mul_div_cancel_l {a b : Rat} (hb : b ≠ 0) : (b * a) / b = a := by
  rw [Rat.mul_comm, om_mul_div_cancel_r hb]
private theorem om_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
private theorem om_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem om_sub_div (a b c : Rat) : (a - b) / c = a / c - b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, om_sub_mul]
private theorem om_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, om_mul4, Rat.mul_comm b⁻¹ d⁻¹]
private theorem om_div_one (a : Rat) : a / 1 = a := by
  have hm := Rat.mul_inv_cancel (1 : Rat) (by decide); rw [Rat.one_mul] at hm
  rw [Rat.div_def, hm, Rat.mul_one]
private theorem om_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel _ ha]
private theorem om_add_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have hle := rat_add_le_add (Rat.le_refl : a ≤ a) (Rat.le_of_lt hb)
  rw [Rat.add_zero] at hle; exact rat_lt_of_lt_of_le ha hle
private theorem om_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Rat.div_def a b ▸ Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
private theorem om_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Rat.div_def a b ▸ Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem om_div_le_right {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
private theorem om_div_le_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc := rat_lt_of_lt_of_le hb hbc
  have h1 := rat_mul_le_mul_of_nonneg_right hbc (om_div_nonneg ha hc)
  rw [om_mul_div_cancel (rat_ne_zero_of_pos hc)] at h1
  have h2 := om_div_le_right h1 hb
  rwa [om_mul_div_cancel_l (rat_ne_zero_of_pos hb)] at h2
private theorem om_sq_le_sq {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab ha)
    (rat_mul_le_mul_of_nonneg_left hab (Rat.le_trans ha hab))
private theorem om_nat_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have h1 := rat_div_le_div (a := (a : Int)) (b := (b : Int)) (c := (c : Int)) (d := (d : Int))
    (Int.ofNat_lt.mpr hb) (Int.ofNat_lt.mpr hd)
    (by rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr h)
  simpa only [Rat.intCast_natCast] using h1
private theorem om_nat_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) :=
  Rat.not_le.mp fun hle => by
    have hbQ : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
    have hdQ : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
    have hm := rat_mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.mul_pos hbQ hdQ))
    rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc,
      om_div_cancel (rat_ne_zero_of_pos hdQ), Rat.mul_comm (d : Rat) (b : Rat),
      ← Rat.mul_assoc, om_div_cancel (rat_ne_zero_of_pos hbQ),
      ← Rat.natCast_mul, ← Rat.natCast_mul] at hm
    exact Nat.not_lt.mpr (Rat.natCast_le_natCast.mp hm) h
private theorem om_ratAbs_of_nonpos {q : Rat} (hq : q ≤ 0) : ratAbs q = -q := by
  unfold ratAbs; by_cases h : q < 0
  · rw [ite_eq_left h]
  · have h0 : q = 0 := Rat.le_antisymm hq (Rat.not_lt.mp h); subst h0; decide
private theorem om_ratAbs_sq (q : Rat) : ratAbs q * ratAbs q = q * q := by
  unfold ratAbs; by_cases h : q < 0
  · rw [ite_eq_left h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · rw [ite_eq_right h]
private theorem om_ratAbs_zero : ratAbs 0 = 0 := by decide
private theorem om_ratAbs_div_pos {a b : Rat} (hb : 0 < b) : ratAbs (a / b) = ratAbs a / b := by
  rw [ratAbs_div, ratAbs_of_nonneg (Rat.le_of_lt hb)]
private theorem om_ratAbs_sub_bounds {x c e : Rat} (h : ratAbs (x - c) ≤ e) :
    c - e ≤ x ∧ x ≤ c + e := by
  rcases ratAbs_le_iff.mp h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have h3 := rat_add_le_add (Rat.le_refl (a := c)) h1
    rw [Rat.add_comm c (x - c), om_sub_add_cancel, ← Rat.sub_eq_add_neg] at h3; exact h3
  · have h3 := rat_add_le_add h2 (Rat.le_refl (a := c))
    rw [om_sub_add_cancel, Rat.add_comm] at h3; exact h3
private theorem om_vec_sub_add_cancel (v w : VecQ) : (v.add w).sub v = w := by
  cases v; cases w; unfold VecQ.add VecQ.sub; dsimp only
  rw [om_add_sub_cancel_l, om_add_sub_cancel_l]
private theorem om_vec_scale_scale (a : VecQ) (s1 s2 : Rat) :
    (a.scale s1).scale s2 = a.scale (s2 * s1) := by
  unfold VecQ.scale; dsimp only; rw [Rat.mul_assoc, Rat.mul_assoc]
private theorem om_vec_add_assoc (a b c : VecQ) : (a.add b).add c = a.add (b.add c) := by
  unfold VecQ.add; dsimp only; rw [Rat.add_assoc, Rat.add_assoc]
private theorem om_vec_add_sub_assoc (a b c : VecQ) : (a.add b).sub c = a.add (b.sub c) := by
  unfold VecQ.add VecQ.sub; dsimp only; simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
private theorem om_vec_dot_symm (a b : VecQ) : a.dot b = b.dot a := by
  unfold VecQ.dot; rw [Rat.mul_comm a.x, Rat.mul_comm a.y]
private theorem om_vec_dot_add_l (a b c : VecQ) : (a.add b).dot c = a.dot c + b.dot c := by
  unfold VecQ.add VecQ.dot; dsimp only; rw [Rat.add_mul, Rat.add_mul]; exact om_add4 ..
private theorem om_vec_dot_scale_l (s : Rat) (a b : VecQ) : (a.scale s).dot b = s * a.dot b := by
  unfold VecQ.scale VecQ.dot; dsimp only; rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
private theorem om_vec_dot_self (a : VecQ) : a.dot a = a.normSq := rfl
private theorem om_vec_normSq_scale (s : Rat) (a : VecQ) :
    (a.scale s).normSq = s * s * a.normSq := by
  rw [← om_vec_dot_self, om_vec_dot_scale_l, om_vec_dot_symm, om_vec_dot_scale_l,
    om_vec_dot_self, ← Rat.mul_assoc]
private theorem om_vec_normSq_add (a b : VecQ) :
    (a.add b).normSq = a.normSq + 2 * a.dot b + b.normSq := by
  unfold VecQ.add VecQ.normSq VecQ.dot; dsimp only; grind
private theorem om_vec_normSq_sub (a b : VecQ) :
    (a.sub b).normSq = a.normSq - 2 * a.dot b + b.normSq := by
  unfold VecQ.sub VecQ.normSq VecQ.dot; dsimp only; grind
private theorem om_vec_normSq_lincomb (c d : Rat) (a b : VecQ) :
    ((a.scale c).add (b.scale d)).normSq =
      c * c * a.normSq + 2 * c * d * a.dot b + d * d * b.normSq := by
  unfold VecQ.add VecQ.scale VecQ.normSq VecQ.dot; dsimp only; grind
private theorem om_vec_perpCW_normSq (u : VecQ) : u.perpCW.normSq = u.normSq := by
  unfold VecQ.perpCW VecQ.normSq; dsimp only
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]
private theorem om_vec_perpCCW_normSq (u : VecQ) : u.perpCCW.normSq = u.normSq := by
  unfold VecQ.perpCCW VecQ.normSq; dsimp only
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]
private theorem om_vec_dot_perpCW (u : VecQ) : u.dot u.perpCW = 0 := by
  unfold VecQ.perpCW VecQ.dot; dsimp only
  rw [Rat.mul_neg, Rat.mul_comm u.y u.x, Rat.add_neg_cancel]
private theorem om_vec_dot_perpCCW (u : VecQ) : u.dot u.perpCCW = 0 := by
  unfold VecQ.perpCCW VecQ.dot; dsimp only
  rw [Rat.mul_neg, Rat.mul_comm u.y u.x, Rat.neg_add_cancel]
private theorem om_vec_two_dot_le (u v : VecQ) : 2 * u.dot v ≤ u.normSq + v.normSq := by
  have hnn : 0 ≤ (u.sub v).normSq := Rat.add_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)
  rw [om_vec_normSq_sub, Rat.sub_eq_add_neg, Rat.add_assoc u.normSq, Rat.add_comm (-(2 * u.dot v)),
    ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at hnn
  exact (Rat.le_iff_sub_nonneg _ _).mpr hnn
private theorem om_lerp_zero (p q : VecQ) : lerpQ p q 0 = p := by
  cases p; cases q; unfold lerpQ VecQ.add VecQ.scale; dsimp only
  rw [om_sub_zero, Rat.one_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_mul,
    Rat.add_zero, Rat.add_zero]
private theorem om_lerp_one (p q : VecQ) : lerpQ p q 1 = q := by
  cases p; cases q; unfold lerpQ VecQ.add VecQ.scale; dsimp only
  rw [Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.one_mul, Rat.one_mul,
    Rat.zero_add, Rat.zero_add]
private theorem om_lerp_sub_base (v a b : VecQ) (t : Rat) :
    (lerpQ (v.add a) (v.add b) t).sub v = (a.scale (1 - t)).add (b.scale t) := by
  unfold lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only; congr 1 <;> grind
private theorem om_lerp_symm (v a b : VecQ) (t : Rat) :
    (lerpQ (v.add (a.add b)) (v.add (a.sub b)) t).sub v = a.add (b.scale (1 - 2 * t)) := by
  unfold lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only; congr 1 <;> grind
private theorem om_lerp_symm_zero (a b : VecQ) (t : Rat) :
    lerpQ (a.sub b) (a.add b) t = a.add (b.scale (2 * t - 1)) := by
  unfold lerpQ VecQ.add VecQ.sub VecQ.scale; dsimp only; congr 1 <;> grind
private theorem om_one_sub_sq_two (t : Rat) :
    1 - (1 - 2 * t) * (1 - 2 * t) = 4 * t * (1 - t) := by grind
private theorem om_ring_sq_consts :
    (1 : Rat) / 2 - ((7 : Rat) / 10) * ((7 : Rat) / 10) = (1 : Rat) / 100 ∧
    ((71 : Rat) / 100) * ((71 : Rat) / 100) - (1 : Rat) / 2 = (41 : Rat) / 10000 := by
  exact ⟨by grind, by grind⟩
private theorem om_bevel_case1 (a d e : Rat) :
    (1 - a) * (1 - e) + a * d - ((1 + d) / 2 - (3 : Rat) / 2 * e) =
      ((1 : Rat) / 2 * ((1 - e) - d) - a * ((1 - e) - d)) + e := by grind
private theorem om_bevel_case2 (d e : Rat) :
    (1 - e) - ((1 + d) / 2 - (3 : Rat) / 2 * e) = ((1 + e) - d) / 2 := by grind
private theorem om_bevel_lerp_alg (d t nk dot nj : Rat) :
    (1 - t) * d * ((1 - t) * d) * nk + 2 * ((1 - t) * d) * (t * d) * dot + t * d * (t * d) * nj =
      d * d * ((1 - t) * (1 - t) * nk + 2 * t * (1 - t) * dot + t * t * nj) := by grind
private theorem om_bevel_mid_alg (nk dot nj : Rat) :
    (1 - (1 : Rat) / 2) * (1 - (1 : Rat) / 2) * nk +
      2 * ((1 : Rat) / 2) * (1 - (1 : Rat) / 2) * dot +
      ((1 : Rat) / 2) * ((1 : Rat) / 2) * nj = (nk + 2 * dot + nj) / 4 := by grind
private theorem om_part_t (t : Rat) : (1 - t) * (1 - t) + t * t = 1 - 2 * t * (1 - t) := by grind
private theorem om_half_sub_2t (t : Rat) :
    (1 : Rat) / 2 - 2 * t * (1 - t) = (1 - 2 * t) * (1 - 2 * t) / 2 := by grind
private theorem om_round_sq_alg (R c s t : Rat) :
    R * c * (R * c) + (2 * t - 1) * (R * s) * ((2 * t - 1) * (R * s)) =
      R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) := by grind
private theorem om_sq_det_alg (d L px py nx ny : Rat) :
    -(2 * d) * py * (L * -ny) - L * nx * (-(2 * d) * px) = 2 * d * L * (nx * px + ny * py) := by
  grind
private theorem om_sq_lin_alg (a b d t : Rat) :
    a + d * b + t * (a - d * b - (a + d * b)) = a + d * (1 - 2 * t) * b := by grind
private theorem om_sq_obtuse_alg (d2 c : Rat) :
    20 * d2 * (1 + c) - 34 * d2 = 20 * d2 * (c - (7 : Rat) / 10) := by grind
private theorem om_sq_acute_alg (d2 c : Rat) :
    342 * d2 - 200 * d2 * (1 + c) = 200 * d2 * ((71 : Rat) / 100 - c) := by grind

private theorem om_ring_diag45 :
    (408 : Rat) / 577 * ((408 : Rat) / 577) + (408 : Rat) / 577 * ((408 : Rat) / 577) - 1 =
      -((1 : Rat) / ((332929 : Nat) : Rat)) := by grind
private theorem om_ring_miter_split (a b : Rat) : a + b = (a - 1) + (1 + b) := by grind
private theorem om_ring_miter_lo (a d b e : Rat) :
    (1 - e) + (1 - e) + 2 * d = 2 * (1 + d) - 2 * e ∧ a + b + 2 * d = a + 2 * d + b := by grind
private theorem om_ring_miter_hi (a d b e : Rat) :
    (1 + e) + (1 + e) + 2 * d = 2 * (1 + d) + 2 * e ∧ a + b + 2 * d = a + 2 * d + b := by grind
private theorem om_ring_round_sag (R c t : Rat) :
    R * c - (R - t) = t - R * (1 - c) := by grind
private theorem om_ring_round_diff (c s t : Rat) :
    (c * c + s * s) - (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) =
      (4 * t * (1 - t)) * (s * s) := by grind
private theorem om_ring_concave (R L d : Rat) :
    R * R - (R * R - 2 * (R * (L * d)) + L * L) = L * (2 * R * d - L) := by grind
private theorem om_ring_sq_cs (c s : Rat) (h : c * c + s * s = 1) :
    (c + s) * (c + s) - 1 = 2 * c * s ∧ s * s = (1 - c) * (1 + c) := by grind
private theorem om_ring_sq_num (ux uy vx vy d ad L c s σ : Rat)
    (hu : ux * ux + uy * uy = 1) (hσR : ad * σ = d) (hσ2 : σ * σ = 1) (hcs : c * c + s * s = 1) :
    let nkx := σ * c * ux + s * uy
    let nky := σ * c * uy + s * (-ux)
    let px1 := vx + ad * ux + d * uy
    let py1 := vy + ad * uy + d * (-ux)
    let px3 := vx - L * (-nky) + d * nkx
    let py3 := vy - L * nkx + d * nky
    (px1 - px3) * (L * nkx) - (py1 - py3) * (L * -nky) = d * L * (c + s - 1) := by grind
private theorem om_ring_sq_half (c s : Rat) (h : c * c + s * s = 1) :
    c * c - (1 : Rat) / 2 = (c * c - s * s) / 2 ∧
    (1 : Rat) / 2 - c * c = (0 - (c * c - s * s)) / 2 := by grind
private theorem om_ring_sq_lerp_norm (d u t x : Rat) :
    d * d * u + (1 - 2 * t) * (d * x) * ((1 - 2 * t) * (d * x)) * u =
      d * d * u * (1 + (1 - 2 * t) * (1 - 2 * t) * (x * x)) := by grind

public section

/-! ## 1. Track A — Honest Non-Vacuous Geometric Envelopes for ALL 4 `JoinType`s -/

/--
  **Non-Vacuity Witness (45° Diagonal Normal)**:
  Over `ℚ`, `normSq = 1` has NO solution along the 45° diagonal `(1, 1)` since `1/√2 ∉ ℚ`.
  Our perturbation-tolerant envelopes (`ratAbs (n.normSq - 1) ≤ ε`) are inhabited on EVERY
  angle in the plane — here explicitly on `(1, 1)` with `ε = 1/100000` (and in Track B by
  every IEEE-754 `double` unit normal with `ε = 16 * 2^(-53) = 2^(-49)`).
-/
theorem approxUnitNormal_exists_diagonal45 :
    let n : VecQ := ⟨(408 : Rat) / 577, (408 : Rat) / 577⟩
    n.x = n.y ∧ 0 < n.x ∧ ratAbs (n.normSq - 1) ≤ (1 : Rat) / 100000 := by
  dsimp only; refine ⟨rfl, om_div_pos (by decide) (by decide), ?_⟩
  unfold VecQ.normSq; dsimp only; rw [om_ring_diag45]
  have hneg : -((1 : Rat) / ((332929 : Nat) : Rat)) ≤ 0 := by
    have := Rat.neg_le_neg (Rat.le_of_lt (om_div_pos (a := 1) (b := ((332929 : Nat) : Rat))
      (by decide) (by decide))); rwa [Rat.neg_zero] at this
  rw [om_ratAbs_of_nonpos hneg, Rat.neg_neg]
  exact om_nat_div_le (a := 1) (b := 332929) (c := 1) (d := 100000)
    (by decide) (by decide) (by decide)

/--
  **1a. `JoinType::Bevel` Inscribed Chord Envelope (Non-Vacuous Perturbation Form)**:
  For ANY approximate unit normals `nk, nj` (`ratAbs (nk.normSq - 1) ≤ ε`,
  `ratAbs (nj.normSq - 1) ≤ ε`, `0 ≤ ε`) and ANY offset `delta : Rat`, let
  `(p1, p2) := doBevelQ v nk nj delta` and `Q(t) := lerpQ p1 p2 t`:
  - Both endpoints sit at `delta² * normSq`;
  - Midpoint `Q(1/2)` satisfies the exact identity
    `|(Q(1/2) - v)|² = delta² * (nk.normSq + 2*(nk·nj) + nj.normSq) / 4`,
    lying within `±(ε/2) * delta²` of `delta² * (1 + nk·nj) / 2 = (|delta| * cos(θ/2))²`;
  - Every point `Q(t)` for `t ∈ [0, 1]` stays within the inscribed bevel envelope
    `delta² * ((1 + nk·nj)/2 - (3/2)*ε) ≤ |(Q(t) - v)|² ≤ delta² * (1 + ε)`.
-/
theorem doBevel_inscribed_chord (v nk nj : VecQ) (delta ε : Rat)
    (hε : 0 ≤ ε)
    (hnk : ratAbs (nk.normSq - 1) ≤ ε)
    (hnj : ratAbs (nj.normSq - 1) ≤ ε) :
    let (p1, p2) := doBevelQ v nk nj delta
    let dot := nk.dot nj
    (p1.sub v).normSq = delta * delta * nk.normSq ∧
    (p2.sub v).normSq = delta * delta * nj.normSq ∧
    ((lerpQ p1 p2 (1 / 2)).sub v).normSq =
      delta * delta * (nk.normSq + 2 * dot + nj.normSq) / 4 ∧
    delta * delta * ((1 + dot) / 2 - ε / 2) ≤ ((lerpQ p1 p2 (1 / 2)).sub v).normSq ∧
    ((lerpQ p1 p2 (1 / 2)).sub v).normSq ≤ delta * delta * ((1 + dot) / 2 + ε / 2) ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 →
      delta * delta * ((1 + dot) / 2 - (3 : Rat) / 2 * ε) ≤ ((lerpQ p1 p2 t).sub v).normSq ∧
      ((lerpQ p1 p2 t).sub v).normSq ≤ delta * delta * (1 + ε)) := by
  rcases om_ratAbs_sub_bounds hnk with ⟨hnk_lo, hnk_hi⟩
  rcases om_ratAbs_sub_bounds hnj with ⟨hnj_lo, hnj_hi⟩
  have h4 : (4 : Rat) = 2 * 2 := Rat.intCast_mul 2 2
  have hdot_hi : nk.dot nj ≤ 1 + ε := by
    have hcs := om_vec_two_dot_le nk nj
    have hsum := rat_add_le_add hnk_hi hnj_hi
    rw [← om_two_mul (1 + ε)] at hsum
    have hdiv := om_div_le_right (Rat.le_trans hcs hsum) (by decide : (0 : Rat) < 2)
    rwa [om_mul_div_cancel_l (by decide), om_mul_div_cancel_l (by decide)] at hdiv
  have hlerp : ∀ t : Rat,
      (((lerpQ (v.add (nk.scale delta)) (v.add (nj.scale delta)) t).sub v).normSq) =
      delta * delta *
        ((1 - t) * (1 - t) * nk.normSq + 2 * t * (1 - t) * nk.dot nj + t * t * nj.normSq) := by
    intro t
    rw [om_lerp_sub_base, om_vec_scale_scale, om_vec_scale_scale, om_vec_normSq_lincomb]
    exact om_bevel_lerp_alg delta t nk.normSq (nk.dot nj) nj.normSq
  have hmid :
      (((lerpQ (v.add (nk.scale delta)) (v.add (nj.scale delta)) (1 / 2)).sub v).normSq) =
      delta * delta * (nk.normSq + 2 * nk.dot nj + nj.normSq) / 4 := by
    rw [hlerp (1 / 2), om_bevel_mid_alg, om_mul_div_assoc]
  have hd2 : 0 ≤ delta * delta := rat_sq_nonneg delta
  have h2_div4 : ∀ x : Rat, (2 * x) / 4 = x / 2 := fun x => by
    rw [h4, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, om_mul4 2 x (2 : Rat)⁻¹,
      Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
  dsimp only [doBevelQ]
  refine ⟨by rw [om_vec_sub_add_cancel, om_vec_normSq_scale],
          by rw [om_vec_sub_add_cancel, om_vec_normSq_scale], hmid, ?_, ?_, ?_⟩
  · rw [hmid]
    have h1 : 2 * (1 + nk.dot nj - ε) ≤ nk.normSq + 2 * nk.dot nj + nj.normSq := by
      have hs := rat_add_le_add (rat_add_le_add hnk_lo hnj_lo)
        (Rat.le_refl : 2 * nk.dot nj ≤ 2 * nk.dot nj)
      rw [← om_two_mul (1 - ε), ← Rat.mul_add, Rat.sub_eq_add_neg 1 ε, Rat.add_assoc 1 (-ε),
        Rat.add_comm (-ε), ← Rat.add_assoc 1, ← Rat.sub_eq_add_neg,
        Rat.add_assoc nk.normSq nj.normSq, Rat.add_comm nj.normSq, ← Rat.add_assoc] at hs
      exact hs
    have h2 := om_div_le_right (rat_mul_le_mul_of_nonneg_left h1 hd2) (by decide : (0 : Rat) < 4)
    rwa [← om_mul_div_assoc, h2_div4, om_sub_div] at h2
  · rw [hmid]
    have h1 : nk.normSq + 2 * nk.dot nj + nj.normSq ≤ 2 * (1 + nk.dot nj + ε) := by
      have hs := rat_add_le_add (rat_add_le_add hnk_hi hnj_hi)
        (Rat.le_refl : 2 * nk.dot nj ≤ 2 * nk.dot nj)
      rw [← om_two_mul (1 + ε), ← Rat.mul_add, Rat.add_assoc 1 ε, Rat.add_comm ε,
        ← Rat.add_assoc 1, Rat.add_assoc nk.normSq nj.normSq, Rat.add_comm nj.normSq,
        ← Rat.add_assoc] at hs
      exact hs
    have h2 := om_div_le_right (rat_mul_le_mul_of_nonneg_left h1 hd2) (by decide : (0 : Rat) < 4)
    rw [← om_mul_div_assoc (delta * delta) (2 * (1 + nk.dot nj + ε)) 4, h2_div4, om_add_div] at h2
    exact h2
  · intro t ht0 ht1
    rw [hlerp t]
    have h1mt : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
    have hα_nn : 0 ≤ 2 * t * (1 - t) := Rat.mul_nonneg (Rat.mul_nonneg (by decide) ht0) h1mt
    have hα_hi : 2 * t * (1 - t) ≤ (1 : Rat) / 2 :=
      (Rat.le_iff_sub_nonneg _ _).mpr
        (om_half_sub_2t t ▸ om_div_nonneg (rat_sq_nonneg (1 - 2 * t)) (by decide))
    have hsq_nn1 : 0 ≤ (1 - t) * (1 - t) := rat_sq_nonneg (1 - t)
    have hsq_nn2 : 0 ≤ t * t := rat_sq_nonneg t
    constructor
    · have hcomb :
          (1 - 2 * t * (1 - t)) * (1 - ε) + 2 * t * (1 - t) * nk.dot nj ≤
          (1 - t) * (1 - t) * nk.normSq + 2 * t * (1 - t) * nk.dot nj + t * t * nj.normSq := by
        have hs := rat_add_le_add
          (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hnk_lo hsq_nn1)
            (rat_mul_le_mul_of_nonneg_left hnj_lo hsq_nn2))
          (Rat.le_refl : 2 * t * (1 - t) * nk.dot nj ≤ 2 * t * (1 - t) * nk.dot nj)
        rw [← Rat.add_mul, om_part_t, Rat.add_assoc ((1 - t) * (1 - t) * nk.normSq),
          Rat.add_comm (t * t * nj.normSq), ← Rat.add_assoc] at hs
        exact hs
      have hbase :
          (1 + nk.dot nj) / 2 - (3 : Rat) / 2 * ε ≤
          (1 - 2 * t * (1 - t)) * (1 - ε) + 2 * t * (1 - t) * nk.dot nj := by
        by_cases hcase : nk.dot nj ≤ 1 - ε
        · have hdiff_nn : 0 ≤ (1 - ε) - nk.dot nj := (Rat.le_iff_sub_nonneg _ _).mp hcase
          have hstep := rat_mul_le_mul_of_nonneg_right hα_hi hdiff_nn
          exact (Rat.le_iff_sub_nonneg _ _).mpr
            (om_bevel_case1 (2 * t * (1 - t)) (nk.dot nj) ε ▸
              Rat.add_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hstep) hε)
        · have hgt : 1 - ε ≤ nk.dot nj := Rat.le_of_lt (Rat.not_le.mp hcase)
          have h1 : 1 - ε ≤ (1 - 2 * t * (1 - t)) * (1 - ε) + 2 * t * (1 - t) * nk.dot nj := by
            have hadd := rat_add_le_add
              (Rat.le_refl : (1 - 2 * t * (1 - t)) * (1 - ε) ≤ (1 - 2 * t * (1 - t)) * (1 - ε))
              (rat_mul_le_mul_of_nonneg_left hgt hα_nn)
            rw [← Rat.add_mul, om_sub_add_cancel, Rat.one_mul] at hadd; exact hadd
          have h2 : (1 + nk.dot nj) / 2 - (3 : Rat) / 2 * ε ≤ 1 - ε :=
            (Rat.le_iff_sub_nonneg _ _).mpr
              (om_bevel_case2 (nk.dot nj) ε ▸
                om_div_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hdot_hi) (by decide))
          exact Rat.le_trans h2 h1
      exact rat_mul_le_mul_of_nonneg_left (Rat.le_trans hbase hcomb) hd2
    · have hsum := rat_add_le_add (rat_add_le_add (rat_mul_le_mul_of_nonneg_left hnk_hi hsq_nn1)
        (rat_mul_le_mul_of_nonneg_left hdot_hi hα_nn))
        (rat_mul_le_mul_of_nonneg_left hnj_hi hsq_nn2)
      rw [← Rat.add_mul, ← Rat.add_mul, Rat.add_assoc ((1 - t) * (1 - t)),
        Rat.add_comm (2 * t * (1 - t)), ← Rat.add_assoc, om_part_t, om_sub_add_cancel,
        Rat.one_mul] at hsum
      exact rat_mul_le_mul_of_nonneg_left hsum hd2

/-- Exact (`ε = 0`) specialization of `doBevel_inscribed_chord`: exact `|d|*cos(θ/2) ≤ |d|`. -/
theorem doBevel_inscribed_chord_exact (v nk nj : VecQ) (delta : Rat)
    (hnk : nk.normSq = 1) (hnj : nj.normSq = 1) :
    let (p1, p2) := doBevelQ v nk nj delta
    let dot := nk.dot nj
    ((lerpQ p1 p2 (1 / 2)).sub v).normSq = delta * delta * (1 + dot) / 2 ∧
    ((lerpQ p1 p2 (1 / 2)).sub v).normSq ≤ delta * delta ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 →
      delta * delta * (1 + dot) / 2 ≤ ((lerpQ p1 p2 t).sub v).normSq ∧
      ((lerpQ p1 p2 t).sub v).normSq ≤ delta * delta) := by
  have h0k : ratAbs (nk.normSq - 1) ≤ 0 := by
    rw [hnk, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  have h0j : ratAbs (nj.normSq - 1) ≤ 0 := by
    rw [hnj, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  rcases doBevel_inscribed_chord v nk nj delta 0 Rat.le_refl h0k h0j with
    ⟨_, _, hmid, _, _, hseg⟩
  dsimp only [doBevelQ] at hmid hseg ⊢
  have hmid' : ((lerpQ (v.add (nk.scale delta)) (v.add (nj.scale delta)) (1 / 2)).sub v).normSq =
      delta * delta * (1 + nk.dot nj) / 2 := by
    rw [hmid, hnk, hnj]; exact show delta * delta * (1 + 2 * nk.dot nj + 1) / 4 =
      delta * delta * (1 + nk.dot nj) / 2 by grind
  refine ⟨hmid', ?_, ?_⟩
  · have hm := (hseg (1 / 2) (om_div_nonneg (by decide) (by decide))
      (by have := om_nat_div_le (a := 1) (b := 2) (c := 1) (d := 1) (by decide) (by decide)
            (by decide); rwa [show ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 from om_div_one 1]
            at this)).2
    rwa [Rat.add_zero, Rat.mul_one] at hm
  · intro t ht0 ht1
    have ht := hseg t ht0 ht1
    rwa [Rat.mul_zero, om_sub_zero, om_mul_div_assoc, Rat.add_zero, Rat.mul_one] at ht

/--
  **1b. `JoinType::Miter` Intersection & Miter-Limit Theorem (Non-Vacuous Perturbation Form)**:
  For ANY approximate unit normals `nk, nj` (`ratAbs (nk.normSq - 1) ≤ ε`,
  `ratAbs (nj.normSq - 1) ≤ ε`, `0 ≤ ε`), ANY `delta : Rat`, and ANY `miterLimit > 0`
  satisfying Clipper2's miter-limit gate `1 + nk·nj ≥ 2 / miterLimit²`:
  1. `1 + nk·nj > 0` (miter denominator strictly positive);
  2. `M = doMiterQ v nk nj delta` satisfies perturbed equidistance to BOTH incident offset lines:
     `|(M - v)·nk - delta| ≤ |delta| * ε / (1 + nk·nj)` and same for `nj`;
  3. Exact distance-squared formula:
     `|M - v|² = delta² * (nk.normSq + 2*(nk·nj) + nj.normSq) / (1 + nk·nj)²`;
  4. Miter-limit envelope:
     `2*delta² / (1 + nk·nj) - 2*delta²*ε / (1 + nk·nj)² ≤ |M - v|² ≤ delta² * (ML² + ε*ML⁴/2)`.
-/
theorem doMiter_intersection_and_limit (v nk nj : VecQ) (delta miterLimit ε : Rat)
    (hε : 0 ≤ ε) (hML : 0 < miterLimit)
    (hnk : ratAbs (nk.normSq - 1) ≤ ε)
    (hnj : ratAbs (nj.normSq - 1) ≤ ε)
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj) :
    let M := doMiterQ v nk nj delta
    let dot := nk.dot nj
    0 < 1 + dot ∧
    ratAbs ((M.sub v).dot nk - delta) ≤ ratAbs delta * ε / (1 + dot) ∧
    ratAbs ((M.sub v).dot nj - delta) ≤ ratAbs delta * ε / (1 + dot) ∧
    (M.sub v).normSq = delta * delta * (nk.normSq + 2 * dot + nj.normSq) / ((1 + dot) * (1 + dot)) ∧
    2 * delta * delta / (1 + dot) - 2 * delta * delta * ε / ((1 + dot) * (1 + dot)) ≤
      (M.sub v).normSq ∧
    (M.sub v).normSq ≤
      delta * delta * (miterLimit * miterLimit +
        ε * (miterLimit * miterLimit) * (miterLimit * miterLimit) / 2) := by
  have hML2 : 0 < miterLimit * miterLimit := Rat.mul_pos hML hML
  have h2ML2 : 0 < 2 / (miterLimit * miterLimit) := om_div_pos (by decide) hML2
  have hden_pos : 0 < 1 + nk.dot nj := rat_lt_of_lt_of_le h2ML2 hgate
  have hden_ne : 1 + nk.dot nj ≠ 0 := rat_ne_zero_of_pos hden_pos
  have hden2_pos : 0 < (1 + nk.dot nj) * (1 + nk.dot nj) := Rat.mul_pos hden_pos hden_pos
  rcases om_ratAbs_sub_bounds hnk with ⟨hnk_lo, hnk_hi⟩
  rcases om_ratAbs_sub_bounds hnj with ⟨hnj_lo, hnj_hi⟩
  have hm_sub : (doMiterQ v nk nj delta).sub v = (nk.add nj).scale (delta / (1 + nk.dot nj)) := by
    unfold doMiterQ; rw [om_vec_sub_add_cancel, Rat.add_comm (nk.dot nj) 1]
  have hdot_k :
      ((doMiterQ v nk nj delta).sub v).dot nk - delta =
      delta * (nk.normSq - 1) / (1 + nk.dot nj) := by
    rw [hm_sub, om_vec_dot_scale_l, om_vec_dot_add_l, om_vec_dot_self, om_vec_dot_symm nj nk,
      om_ring_miter_split nk.normSq (nk.dot nj), Rat.mul_add, om_div_cancel hden_ne,
      om_add_sub_cancel, Rat.div_def, Rat.div_def, om_mul_rcomm]
  have hdot_j :
      ((doMiterQ v nk nj delta).sub v).dot nj - delta =
      delta * (nj.normSq - 1) / (1 + nk.dot nj) := by
    rw [hm_sub, om_vec_dot_scale_l, om_vec_dot_add_l, om_vec_dot_self,
      Rat.add_comm (nk.dot nj), om_ring_miter_split nj.normSq (nk.dot nj), Rat.mul_add,
      om_div_cancel hden_ne, om_add_sub_cancel, Rat.div_def, Rat.div_def, om_mul_rcomm]
  have hnorm :
      ((doMiterQ v nk nj delta).sub v).normSq =
      delta * delta * (nk.normSq + 2 * nk.dot nj + nj.normSq) /
        ((1 + nk.dot nj) * (1 + nk.dot nj)) := by
    rw [hm_sub, om_vec_normSq_scale, om_vec_normSq_add, om_div_mul_div, Rat.div_def, Rat.div_def,
      om_mul_rcomm]
  have hd2 : 0 ≤ delta * delta := rat_sq_nonneg delta
  have hinv_le : 2 / (1 + nk.dot nj) ≤ miterLimit * miterLimit := by
    have h1 := om_div_le_left (by decide : (0 : Rat) ≤ 2) h2ML2 hgate
    have hR : 2 / (2 / (miterLimit * miterLimit)) = miterLimit * miterLimit := by
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv,
        Rat.mul_comm (miterLimit * miterLimit), ← Rat.mul_assoc,
        Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
    rwa [hR] at h1
  have hinv2_le :
      2 / ((1 + nk.dot nj) * (1 + nk.dot nj)) ≤
      (miterLimit * miterLimit) * (miterLimit * miterLimit) / 2 := by
    have hsq := om_sq_le_sq (om_div_nonneg (by decide) hden_pos) hinv_le
    have hdiv := om_div_le_right hsq (by decide : (0 : Rat) < 2)
    have hL : (2 / (1 + nk.dot nj)) * (2 / (1 + nk.dot nj)) / 2 =
        2 / ((1 + nk.dot nj) * (1 + nk.dot nj)) := by
      rw [om_div_mul_div, Rat.div_def _ 2, Rat.div_def (2 * 2), Rat.div_def 2,
        om_mul_rcomm (2 * 2) _ (2 : Rat)⁻¹, Rat.mul_assoc 2 2 (2 : Rat)⁻¹,
        Rat.mul_inv_cancel _ (by decide), Rat.mul_one]
    rwa [hL] at hdiv
  have hcancel_d : (2 * delta * delta * (1 + nk.dot nj)) / ((1 + nk.dot nj) * (1 + nk.dot nj)) =
      2 * delta * delta / (1 + nk.dot nj) := by
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, om_mul4 _ (1 + nk.dot nj),
      Rat.mul_inv_cancel _ hden_ne, Rat.mul_one]
  dsimp only
  refine ⟨hden_pos, ?_, ?_, hnorm, ?_, ?_⟩
  · rw [hdot_k, om_ratAbs_div_pos hden_pos, ratAbs_mul]
    exact om_div_le_right (rat_mul_le_mul_of_nonneg_left hnk (ratAbs_nonneg delta)) hden_pos
  · rw [hdot_j, om_ratAbs_div_pos hden_pos, ratAbs_mul]
    exact om_div_le_right (rat_mul_le_mul_of_nonneg_left hnj (ratAbs_nonneg delta)) hden_pos
  · rw [hnorm]
    have hs : 2 * (1 + nk.dot nj) - 2 * ε ≤ nk.normSq + 2 * nk.dot nj + nj.normSq := by
      have h1 := rat_add_le_add (rat_add_le_add hnk_lo hnj_lo)
        (Rat.le_refl : 2 * nk.dot nj ≤ 2 * nk.dot nj)
      rcases om_ring_miter_lo nk.normSq (nk.dot nj) nj.normSq ε with ⟨hL, hR⟩
      rwa [hL, hR] at h1
    have h2 := om_div_le_right (rat_mul_le_mul_of_nonneg_left hs hd2) hden2_pos
    have hL : delta * delta * (2 * (1 + nk.dot nj) - 2 * ε) / ((1 + nk.dot nj) * (1 + nk.dot nj)) =
        2 * delta * delta / (1 + nk.dot nj) -
        2 * delta * delta * ε / ((1 + nk.dot nj) * (1 + nk.dot nj)) := by
      rw [om_mul_sub, om_sub_div, om_mul_lcomm (delta * delta) 2 (1 + nk.dot nj),
        ← Rat.mul_assoc 2 (delta * delta), ← Rat.mul_assoc 2 delta delta, hcancel_d,
        om_mul_lcomm (delta * delta) 2 ε, ← Rat.mul_assoc 2 (delta * delta),
        ← Rat.mul_assoc 2 delta delta]
    rwa [hL] at h2
  · rw [hnorm]
    have hs : nk.normSq + 2 * nk.dot nj + nj.normSq ≤ 2 * (1 + nk.dot nj) + 2 * ε := by
      have h1 := rat_add_le_add (rat_add_le_add hnk_hi hnj_hi)
        (Rat.le_refl : 2 * nk.dot nj ≤ 2 * nk.dot nj)
      rcases om_ring_miter_hi nk.normSq (nk.dot nj) nj.normSq ε with ⟨hR, hL⟩
      rwa [hL, hR] at h1
    have h2 := om_div_le_right (rat_mul_le_mul_of_nonneg_left hs hd2) hden2_pos
    have hR1 : delta * delta * (2 * (1 + nk.dot nj) + 2 * ε) / ((1 + nk.dot nj) * (1 + nk.dot nj)) =
        delta * delta * (2 / (1 + nk.dot nj) + ε * (2 / ((1 + nk.dot nj) * (1 + nk.dot nj)))) := by
      rw [Rat.mul_add (delta * delta), om_add_div,
        om_mul_lcomm (delta * delta) 2 (1 + nk.dot nj), ← Rat.mul_assoc 2 (delta * delta),
        ← Rat.mul_assoc 2 delta delta, hcancel_d, Rat.mul_add (delta * delta),
        om_mul_div_assoc (delta * delta) 2, om_mul_div_assoc ε 2, om_mul_div_assoc (delta * delta),
        Rat.mul_comm (delta * delta) 2, ← Rat.mul_assoc 2 delta delta, Rat.mul_comm ε 2]
    rw [hR1] at h2
    have hbound := rat_add_le_add hinv_le (rat_mul_le_mul_of_nonneg_left hinv2_le hε)
    rw [om_mul_div_assoc ε (miterLimit * miterLimit * (miterLimit * miterLimit)) 2,
      ← Rat.mul_assoc ε (miterLimit * miterLimit) (miterLimit * miterLimit)] at hbound
    exact Rat.le_trans h2 (rat_mul_le_mul_of_nonneg_left hbound hd2)

/-- Exact (`ε = 0`) specialization of `doMiter_intersection_and_limit`. -/
theorem doMiter_intersection_and_limit_exact (v nk nj : VecQ) (delta miterLimit : Rat)
    (hML : 0 < miterLimit) (hnk : nk.normSq = 1) (hnj : nj.normSq = 1)
    (hgate : 2 / (miterLimit * miterLimit) ≤ 1 + nk.dot nj) :
    let M := doMiterQ v nk nj delta
    let dot := nk.dot nj
    (M.sub v).dot nk = delta ∧ (M.sub v).dot nj = delta ∧
    (M.sub v).normSq = 2 * delta * delta / (1 + dot) ∧
    delta * delta ≤ (M.sub v).normSq ∧
    (M.sub v).normSq ≤ delta * delta * (miterLimit * miterLimit) := by
  have h0k : ratAbs (nk.normSq - 1) ≤ 0 := by
    rw [hnk, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  have h0j : ratAbs (nj.normSq - 1) ≤ 0 := by
    rw [hnj, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  rcases doMiter_intersection_and_limit v nk nj delta miterLimit 0 Rat.le_refl hML h0k h0j hgate
    with ⟨hpos, hek, hej, hnorm, _, hhi⟩
  dsimp only at hpos hek hej hnorm hhi ⊢
  have hzero_abs : ∀ q : Rat, ratAbs q ≤ 0 → q = 0 := fun q hq => by
    rcases ratAbs_le_iff.mp hq with ⟨h1, h2⟩
    rw [Rat.neg_zero] at h1; exact Rat.le_antisymm h2 h1
  have hsub0 : ∀ a b : Rat, a - b = 0 → a = b := fun a b h => by
    have := congrArg (· + b) h; rwa [om_sub_add_cancel, Rat.zero_add] at this
  have h0d : ratAbs delta * 0 / (1 + nk.dot nj) = 0 := by
    rw [Rat.mul_zero, Rat.div_def, Rat.zero_mul]
  have hek' := hsub0 _ _ (hzero_abs _ (h0d ▸ hek))
  have hej' := hsub0 _ _ (hzero_abs _ (h0d ▸ hej))
  have hnorm' : ((doMiterQ v nk nj delta).sub v).normSq = 2 * delta * delta / (1 + nk.dot nj) := by
    rw [hnorm, hnk, hnj, Rat.add_assoc 1 (2 * nk.dot nj) 1, Rat.add_comm (2 * nk.dot nj) 1,
      ← Rat.add_assoc 1 1, ← om_two_mul 1, Rat.mul_one,
      show 2 + 2 * nk.dot nj = 2 * (1 + nk.dot nj) by rw [Rat.mul_add, Rat.mul_one],
      om_mul_lcomm (delta * delta) 2 (1 + nk.dot nj), ← Rat.mul_assoc 2 (delta * delta),
      ← Rat.mul_assoc 2 delta delta, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
      om_mul4 _ (1 + nk.dot nj), Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hpos), Rat.mul_one]
  have hdot_le1 : nk.dot nj ≤ 1 := by
    have hcs := om_vec_two_dot_le nk nj
    rw [hnk, hnj, ← om_two_mul 1, Rat.mul_one] at hcs
    have hdiv := om_div_le_right hcs (by decide : (0 : Rat) < 2)
    rwa [om_mul_div_cancel_l (by decide), om_div_self (by decide)] at hdiv
  have hlo : delta * delta ≤ 2 * delta * delta / (1 + nk.dot nj) := by
    have hden_le2 : 1 + nk.dot nj ≤ 2 := by
      have h := rat_add_le_add (Rat.le_refl : (1 : Rat) ≤ 1) hdot_le1
      rwa [show (1 : Rat) + 1 = 2 from (Rat.intCast_add 1 1).symm] at h
    have h1 := om_div_le_left
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_sq_nonneg delta)) hpos hden_le2
    rwa [om_mul_div_cancel_l (by decide), ← Rat.mul_assoc] at h1
  refine ⟨hek', hej', hnorm', by rwa [hnorm'], ?_⟩
  rw [Rat.zero_mul, Rat.zero_mul, Rat.div_def, Rat.zero_mul, Rat.add_zero] at hhi
  exact hhi

/-- Exact sagitta identity connecting `SetArcSteps` half-step cosine to `effectiveArcTol`. -/
theorem setArcSteps_sagitta_eq_effectiveArcTol (R arcTol cosCap cosClamp : Rat)
    (clampToRange : Bool) (hR : 0 < R) :
    R * (1 - setArcStepsHalfCos R arcTol clampToRange cosCap cosClamp) =
      effectiveArcTol R arcTol clampToRange (R * (1 - cosCap)) (R * (1 - cosClamp)) := by
  have hRne : R ≠ 0 := rat_ne_zero_of_pos hR
  have hRnn : 0 ≤ R := Rat.le_of_lt hR
  have hsub_anti : ∀ {a b : Rat}, a ≤ b → 1 - b ≤ 1 - a := fun h => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_add Rat.le_refl (Rat.neg_le_neg h)
  have hmin_sub : ∀ a b : Rat, 1 - min a b = max (1 - a) (1 - b) := by
    intro a b; simp only [min, max]
    by_cases h : a ≤ b
    · by_cases h2 : 1 - a ≤ 1 - b
      · have hba : b ≤ a := by
          have := hsub_anti h2; rwa [om_sub_self_sub, om_sub_self_sub] at this
        have heq : a = b := Rat.le_antisymm h hba; subst heq; simp
      · rw [ite_eq_left h, ite_eq_right h2]
    · rw [ite_eq_right h, ite_eq_left (hsub_anti (Rat.le_of_lt (Rat.not_le.mp h)))]
  have hmul_max : ∀ a b : Rat, R * max a b = max (R * a) (R * b) := by
    intro a b; simp only [max]
    by_cases h : a ≤ b
    · rw [ite_eq_left h, ite_eq_left (rat_mul_le_mul_of_nonneg_left h hRnn)]
    · have hm : ¬ (R * a ≤ R * b) := fun hle => by
        have hdiv := om_div_le_right hle hR
        rw [om_mul_div_cancel_l hRne, om_mul_div_cancel_l hRne] at hdiv; exact h hdiv
      rw [ite_eq_right h, ite_eq_right hm]
  have hnom : R * (1 - (1 - nominalArcTol R arcTol / R)) = nominalArcTol R arcTol := by
    rw [om_sub_self_sub, om_mul_div_cancel hRne]
  unfold setArcStepsHalfCos effectiveArcTol
  cases clampToRange
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hmin_sub, hmul_max, hnom]
  · simp only [↓reduceIte]; rw [hmin_sub, hmin_sub, hmul_max, hmul_max, hnom]

/--
  **1c. `JoinType::Round` Inscribed Chord & `SetArcSteps` Sagitta Theorem (Non-Vacuous)**:
  Clipper2's `DoRound` is ALWAYS **inscribed** (never circumscribed tangent chords).
  For ANY rational approximate unit bisector `u0` (`|u0.normSq - 1| ≤ εu`), ANY half-step
  `(c, s)` (`|c² + s² - 1| ≤ εcs`), ANY radius `R > 0`, and ANY `SetArcSteps` effective
  tolerance `effTol = effectiveArcTol R arcTol clampToRange capSag clampSag ≤ R` with
  `1 - effTol / R ≤ c`:
  1. Exact norm-squared formula holds with ZERO unit-vector assumptions;
  2. Endpoints lie on circle `C(0, R)` up to `(εu, εcs)`;
  3. Sagitta satisfies `R * (1 - c) ≤ effTol`;
  4. Every point `Q(t)` (`t ∈ [0, 1]`) stays in the inscribed radial envelope
     `(1 - εu) * (R - effTol)² ≤ |Q(t)|² ≤ R² * (1 + εu) * (1 + εcs)`.
-/
theorem doRound_inscribed_chord_sagitta (u0 : VecQ)
    (R arcTol c s εu εcs capSag clampSag : Rat) (clampToRange : Bool)
    (hR : 0 < R) (hεu0 : 0 ≤ εu) (hεu1 : εu ≤ 1) (hεcs0 : 0 ≤ εcs) (hεcs1 : εcs ≤ 1)
    (hu : ratAbs (u0.normSq - 1) ≤ εu)
    (hcs : ratAbs (c * c + s * s - 1) ≤ εcs)
    (heffR : effectiveArcTol R arcTol clampToRange capSag clampSag ≤ R)
    (hstep : 1 - effectiveArcTol R arcTol clampToRange capSag clampSag / R ≤ c) :
    let effTol := effectiveArcTol R arcTol clampToRange capSag clampSag
    let pL := inscribedChordLeft u0 R c s
    let pR := inscribedChordRight u0 R c s
    R * (1 - c) ≤ effTol ∧
    (∀ t : Rat,
      (lerpQ pL pR t).normSq =
        u0.normSq * (R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)))) ∧
    (R * R * (1 - εu) * (1 - εcs) ≤ pL.normSq ∧
     pL.normSq ≤ R * R * (1 + εu) * (1 + εcs) ∧
     pR.normSq = pL.normSq) ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 →
      (1 - εu) * (R - effTol) * (R - effTol) ≤ (lerpQ pL pR t).normSq ∧
      (lerpQ pL pR t).normSq ≤ R * R * (1 + εu) * (1 + εcs)) := by
  have hRne : R ≠ 0 := rat_ne_zero_of_pos hR
  have hRnn : 0 ≤ R := Rat.le_of_lt hR
  have hR2 : 0 ≤ R * R := rat_sq_nonneg R
  rcases om_ratAbs_sub_bounds hu with ⟨hu_lo, hu_hi⟩
  rcases om_ratAbs_sub_bounds hcs with ⟨hcs_lo, hcs_hi⟩
  have h1mεu : 0 ≤ 1 - εu := (Rat.le_iff_sub_nonneg εu 1).mp hεu1
  have h1pεu : 0 ≤ 1 + εu := Rat.add_nonneg (by decide) hεu0
  have h1mεcs : 0 ≤ 1 - εcs := (Rat.le_iff_sub_nonneg εcs 1).mp hεcs1
  have h1pεcs : 0 ≤ 1 + εcs := Rat.add_nonneg (by decide) hεcs0
  have hu_nn : 0 ≤ u0.normSq := Rat.le_trans h1mεu hu_lo
  have hformula : ∀ t : Rat,
      (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) t).normSq =
      u0.normSq * (R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s))) := by
    intro t
    have hL : inscribedChordLeft u0 R c s = (u0.scale (R * c)).sub (u0.perpCCW.scale (R * s)) := by
      unfold inscribedChordLeft VecQ.scale VecQ.sub; dsimp only
      rw [om_mul_sub, om_mul_sub, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    have hR' : inscribedChordRight u0 R c s =
        (u0.scale (R * c)).add (u0.perpCCW.scale (R * s)) := by
      unfold inscribedChordRight VecQ.scale VecQ.add; dsimp only
      rw [Rat.mul_add, Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    rw [hL, hR', om_lerp_symm_zero, om_vec_scale_scale, om_vec_normSq_lincomb, om_vec_dot_perpCCW,
      Rat.mul_zero, Rat.add_zero, om_vec_perpCCW_normSq, ← Rat.add_mul, Rat.mul_comm _ u0.normSq]
    congr 1; exact om_round_sq_alg R c s t
  let effTol := effectiveArcTol R arcTol clampToRange capSag clampSag
  have hRc_ge : R - effTol ≤ R * c := by
    have hmul := rat_mul_le_mul_of_nonneg_left hstep hRnn
    rw [om_mul_sub, Rat.mul_one, om_mul_div_cancel hRne] at hmul; exact hmul
  have hsag : R * (1 - c) ≤ effTol :=
    (Rat.le_iff_sub_nonneg _ _).mpr
      (om_ring_round_sag R c effTol ▸ (Rat.le_iff_sub_nonneg (R - effTol) (R * c)).mp hRc_ge)
  have hL_eq : (inscribedChordLeft u0 R c s).normSq = u0.normSq * (R * R * (c * c + s * s)) := by
    have h0 := hformula 0
    rw [om_lerp_zero, Rat.mul_zero, om_zero_sub, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
      Rat.one_mul, Rat.one_mul] at h0
    exact h0
  have hR_eq : (inscribedChordRight u0 R c s).normSq = (inscribedChordLeft u0 R c s).normSq := by
    have h1 := hformula 1
    rw [om_lerp_one, Rat.mul_one, show (2 : Rat) - 1 = 1 from (Rat.intCast_sub 2 1).symm,
      Rat.one_mul, Rat.one_mul] at h1
    exact h1.trans hL_eq.symm
  dsimp only
  refine ⟨hsag, hformula, ?_, ?_⟩
  · refine ⟨?_, ?_, hR_eq⟩
    · rw [hL_eq]
      have h2 := rat_mul_le_mul_of_nonneg_left (rat_mul_le_mul_of_nonneg_left hcs_lo hR2) hu_nn
      have h3 := rat_mul_le_mul_of_nonneg_right hu_lo (Rat.mul_nonneg hR2 h1mεcs)
      rw [om_mul_lcomm (1 - εu) (R * R) (1 - εcs), ← Rat.mul_assoc (R * R)] at h3
      exact Rat.le_trans h3 h2
    · rw [hL_eq]
      have h2 := rat_mul_le_mul_of_nonneg_left (rat_mul_le_mul_of_nonneg_left hcs_hi hR2) hu_nn
      have h3 := rat_mul_le_mul_of_nonneg_right hu_hi (Rat.mul_nonneg hR2 h1pεcs)
      rw [om_mul_lcomm (1 + εu) (R * R) (1 + εcs), ← Rat.mul_assoc (R * R)] at h3
      exact Rat.le_trans h2 h3
  · intro t ht0 ht1
    rw [hformula t]
    constructor
    · have hRmt : 0 ≤ R - effTol := (Rat.le_iff_sub_nonneg effTol R).mp heffR
      have hsq : (R - effTol) * (R - effTol) ≤ R * R * (c * c) := by
        have h1 := om_sq_le_sq hRmt hRc_ge; rwa [om_mul4 R c R c] at h1
      have hchord : R * R * (c * c) ≤
          R * R * (c * c + (2 * t - 1) * (2 * t - 1) * (s * s)) := by
        rw [Rat.mul_add]
        have hnn := Rat.mul_nonneg hR2
          (Rat.mul_nonneg (rat_sq_nonneg (2 * t - 1)) (rat_sq_nonneg s))
        have h := rat_add_le_add (Rat.le_refl (a := R * R * (c * c))) hnn
        rwa [Rat.add_zero] at h
      have h2 := rat_mul_le_mul_of_nonneg_left (Rat.le_trans hsq hchord) hu_nn
      have h3 := rat_mul_le_mul_of_nonneg_right hu_lo (rat_sq_nonneg (R - effTol))
      rw [← Rat.mul_assoc] at h3; exact Rat.le_trans h3 h2
    · have h1mt : 0 ≤ 1 - t := (Rat.le_iff_sub_nonneg t 1).mp ht1
      have h4t : 0 ≤ 4 * t * (1 - t) := Rat.mul_nonneg (Rat.mul_nonneg (by decide) ht0) h1mt
      have hle_cs : c * c + (2 * t - 1) * (2 * t - 1) * (s * s) ≤ c * c + s * s :=
        (Rat.le_iff_sub_nonneg _ _).mpr
          (om_ring_round_diff c s t ▸ Rat.mul_nonneg h4t (rat_sq_nonneg s))
      have h2 := rat_mul_le_mul_of_nonneg_left
        (rat_mul_le_mul_of_nonneg_left (Rat.le_trans hle_cs hcs_hi) hR2) hu_nn
      have h3 := rat_mul_le_mul_of_nonneg_right hu_hi (Rat.mul_nonneg hR2 h1pεcs)
      rw [om_mul_lcomm (1 + εu) (R * R) (1 + εcs), ← Rat.mul_assoc (R * R)] at h3
      exact Rat.le_trans h2 h3

/-- Exact (`εu = εcs = 0`) specialization of `doRound_inscribed_chord_sagitta`. -/
theorem doRound_inscribed_chord_sagitta_exact (u0 : VecQ)
    (R arcTol c s capSag clampSag : Rat) (clampToRange : Bool)
    (hR : 0 < R) (hu : u0.normSq = 1) (hcs : c * c + s * s = 1)
    (heffR : effectiveArcTol R arcTol clampToRange capSag clampSag ≤ R)
    (hstep : 1 - effectiveArcTol R arcTol clampToRange capSag clampSag / R ≤ c) :
    let effTol := effectiveArcTol R arcTol clampToRange capSag clampSag
    let pL := inscribedChordLeft u0 R c s
    let pR := inscribedChordRight u0 R c s
    pL.normSq = R * R ∧ pR.normSq = R * R ∧ R * (1 - c) ≤ effTol ∧
    (∀ t : Rat, 0 ≤ t → t ≤ 1 →
      (R - effTol) * (R - effTol) ≤ (lerpQ pL pR t).normSq ∧
      (lerpQ pL pR t).normSq ≤ R * R) := by
  have hu0 : ratAbs (u0.normSq - 1) ≤ 0 := by
    rw [hu, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  have hcs0 : ratAbs (c * c + s * s - 1) ≤ 0 := by
    rw [hcs, Rat.sub_self, om_ratAbs_zero]; exact Rat.le_refl
  rcases doRound_inscribed_chord_sagitta u0 R arcTol c s 0 0 capSag clampSag clampToRange
      hR Rat.le_refl (by decide) Rat.le_refl (by decide) hu0 hcs0 heffR hstep with
    ⟨hsag, _, ⟨hLlo, hLhi, hReq⟩, hseg⟩
  dsimp only at hsag hLlo hLhi hReq hseg ⊢
  rw [om_sub_zero, Rat.mul_one, Rat.mul_one] at hLlo
  rw [Rat.add_zero, Rat.mul_one, Rat.mul_one] at hLhi
  have hL : (inscribedChordLeft u0 R c s).normSq = R * R := Rat.le_antisymm hLhi hLlo
  refine ⟨hL, by rw [hReq, hL], hsag, fun t ht0 ht1 => ?_⟩
  have ht := hseg t ht0 ht1
  rwa [om_sub_zero, Rat.one_mul, Rat.add_zero, Rat.mul_one, Rat.mul_one] at ht

/-- CX-11 witness: `SetArcSteps`'s `|delta| * π` cap overrides `arcTol = 0.01` at `R = 2`. -/
theorem setArcSteps_absDeltaPi_cap_witness :
    effectiveArcTol 2 ((1 : Rat) / 100) false ((24 : Rat) / 100) 0 = (24 : Rat) / 100 ∧
    (24 : Rat) * ((1 : Rat) / 100) ≤
      effectiveArcTol 2 ((1 : Rat) / 100) false ((24 : Rat) / 100) 0 := by
  have hgt : offsetFpTol < (1 : Rat) / 100 :=
    om_nat_div_lt (a := 1) (b := 1000000000000) (c := 1) (d := 100)
      (by decide) (by decide) (by decide)
  have hlt2 : (1 : Rat) / 100 < 2 := by
    have h := om_nat_div_lt (a := 1) (b := 100) (c := 2) (d := 1) (by decide) (by decide)
      (by decide)
    rwa [show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 from om_div_one 2] at h
  have hnom : nominalArcTol 2 ((1 : Rat) / 100) = (1 : Rat) / 100 := by
    unfold nominalArcTol; rw [ite_eq_left hgt]; simp only [min, ite_eq_right (Rat.not_le.mpr hlt2)]
  have hle24 : (1 : Rat) / 100 ≤ (24 : Rat) / 100 :=
    om_nat_div_le (a := 1) (b := 100) (c := 24) (d := 100) (by decide) (by decide) (by decide)
  have heff : effectiveArcTol 2 ((1 : Rat) / 100) false ((24 : Rat) / 100) 0 =
      (24 : Rat) / 100 := by
    unfold effectiveArcTol; simp only [hnom, Bool.false_eq_true, ↓reduceIte, max, ite_eq_left hle24]
  refine ⟨heff, ?_⟩
  rw [heff, om_mul_div_assoc, Rat.mul_one]; exact Rat.le_refl

/--
  Issue #1105 Analysis: Inscribed midpoint sagitta `< R` and concave strip corner containment
  (`r² = R² - 2*R*L*(n0·t1) + L² < R²`).
-/
theorem inscribedChord_midpoint_below_R (u0 : VecQ) (R c s : Rat)
    (hu : u0.normSq = 1) (hcs : c * c + s * s = 1) (hR : R ≠ 0) (hs : s ≠ 0) :
    (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) (1 / 2)).normSq <
      R * R := by
  have hL : inscribedChordLeft u0 R c s = (u0.scale (R * c)).sub (u0.perpCCW.scale (R * s)) := by
    unfold inscribedChordLeft VecQ.scale VecQ.sub; dsimp only
    rw [om_mul_sub, om_mul_sub, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
  have hR' : inscribedChordRight u0 R c s = (u0.scale (R * c)).add (u0.perpCCW.scale (R * s)) := by
    unfold inscribedChordRight VecQ.scale VecQ.add; dsimp only
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
  have h2h : 2 * ((1 : Rat) / 2) - 1 = 0 := by
    rw [om_mul_div_cancel (by decide : (2 : Rat) ≠ 0), Rat.sub_self]
  have hform :
      (lerpQ (inscribedChordLeft u0 R c s) (inscribedChordRight u0 R c s) (1 / 2)).normSq =
      R * R * (c * c) := by
    rw [hL, hR', om_lerp_symm_zero, h2h]
    have hz : ((u0.perpCCW.scale (R * s)).scale 0) = ⟨0, 0⟩ := by
      unfold VecQ.scale; simp [Rat.zero_mul]
    have ha0 : (u0.scale (R * c)).add ⟨0, 0⟩ = u0.scale (R * c) := by
      unfold VecQ.add; simp [Rat.add_zero]
    rw [hz, ha0, om_vec_normSq_scale, hu, Rat.mul_one, om_mul4 R c R c]
  rw [hform]
  have hsub : R * R - R * R * (c * c) = (R * R) * (s * s) := by
    have h1mc : 1 - c * c = s * s := by rw [← hcs, Rat.add_comm, om_add_sub_cancel]
    conv => lhs; arg 1; rw [← Rat.mul_one (R * R)]
    rw [← om_mul_sub, h1mc]
  exact (Rat.lt_iff_sub_pos _ _).mpr (hsub ▸ Rat.mul_pos (om_sq_pos hR) (om_sq_pos hs))

theorem concaveStripCorner_inside_next_disk (v1 n0 t1 : VecQ) (R L : Rat)
    (hn0 : n0.normSq = 1) (ht1 : t1.normSq = 1)
    (hLpos : 0 < L) (hshort : L < 2 * R * n0.dot t1) :
    let v2 := v1.add (t1.scale L)
    let pk := v1.add (n0.scale R)
    (pk.sub v2).normSq < R * R := by
  dsimp only
  have hdiff : (v1.add (n0.scale R)).sub (v1.add (t1.scale L)) =
      (n0.scale R).sub (t1.scale L) := by
    unfold VecQ.add VecQ.sub; dsimp only
    have h1 : ∀ a b c : Rat, a + b - (a + c) = b - c := fun a b c => by
      rw [Rat.sub_eq_add_neg (a + b), Rat.neg_add, om_add4, Rat.add_neg_cancel, Rat.zero_add,
        ← Rat.sub_eq_add_neg]
    congr 1 <;> exact h1 _ _ _
  rw [hdiff, om_vec_normSq_sub, om_vec_normSq_scale, om_vec_normSq_scale, hn0, ht1,
    Rat.mul_one, Rat.mul_one, om_vec_dot_scale_l, om_vec_dot_symm, om_vec_dot_scale_l,
    om_vec_dot_symm]
  exact (Rat.lt_iff_sub_pos _ _).mpr
    (om_ring_concave R L (n0.dot t1) ▸ Rat.mul_pos hLpos ((Rat.lt_iff_sub_pos L _).mp hshort))

private theorem doSquareQ_convex_eval (v u : VecQ) (delta L c s : Rat)
    (hu : u.normSq = 1) (hd : delta ≠ 0) (hL : 0 < L)
    (hc : 0 < c) (hs : 0 < s) (hcs : c * c + s * s = 1) :
    let σ : Rat := if 0 < delta then 1 else -1
    let nk : VecQ := (u.scale (σ * c)).add (u.perpCW.scale s)
    let pk : VecQ := v.sub (nk.perpCCW.scale L)
    let ptQ := v.add (u.scale (ratAbs delta))
    let t := (c + s - 1) / (2 * s)
    (0 < t ∧ t < (1 : Rat) / 2) ∧
    (doSquareQ v pk nk u delta).1 = ptQ.add (u.perpCW.scale (delta * ((1 - c) / s))) ∧
    (doSquareQ v pk nk u delta).2 = ptQ.sub (u.perpCW.scale (delta * ((1 - c) / s))) := by
  let σ : Rat := if 0 < delta then 1 else -1
  have hσR : ratAbs delta * σ = delta := by
    by_cases hdp : 0 < delta
    · dsimp only [σ]; rw [ite_eq_left hdp, ratAbs_of_nonneg (Rat.le_of_lt hdp), Rat.mul_one]
    · have hdn : delta < 0 :=
        Rat.not_le.mp (fun hge => hd (Rat.le_antisymm (Rat.not_lt.mp hdp) hge))
      dsimp only [σ]
      rw [ite_eq_right hdp, om_ratAbs_of_nonpos (Rat.le_of_lt hdn),
        Rat.mul_neg, Rat.mul_one, Rat.neg_neg]
  have hσ2 : σ * σ = 1 := by
    by_cases hdp : 0 < delta
    · dsimp only [σ]; rw [ite_eq_left hdp, Rat.one_mul]
    · dsimp only [σ]; rw [ite_eq_right hdp, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  have hc_lt1 : c < 1 := by
    have heq : 1 - c * c = s * s := by rw [← hcs, Rat.add_comm, om_add_sub_cancel]
    have hc2 : c * c < 1 := (Rat.lt_iff_sub_pos _ _).mpr (heq ▸ Rat.mul_pos hs hs)
    by_cases hge : 1 ≤ c
    · exfalso; have h2 := om_sq_le_sq (by decide : (0 : Rat) ≤ 1) hge
      rw [Rat.one_mul] at h2; exact (Rat.not_le.mpr hc2) h2
    · exact Rat.not_le.mp hge
  have hcs_gt1 : 1 < c + s := by
    have hsq : 1 < (c + s) * (c + s) :=
      (Rat.lt_iff_sub_pos _ _).mpr
        ((om_ring_sq_cs c s hcs).1 ▸ Rat.mul_pos (Rat.mul_pos (by decide) hc) hs)
    by_cases hle : c + s ≤ 1
    · exfalso
      have h2 := om_sq_le_sq (Rat.add_nonneg (Rat.le_of_lt hc) (Rat.le_of_lt hs)) hle
      rw [Rat.one_mul] at h2; exact (Rat.not_le.mpr hsq) h2
    · exact Rat.not_le.mp hle
  have ht_pos : 0 < (c + s - 1) / (2 * s) :=
    om_div_pos ((Rat.lt_iff_sub_pos 1 (c + s)).mp hcs_gt1) (Rat.mul_pos (by decide) hs)
  have hsne : s ≠ 0 := rat_ne_zero_of_pos hs
  have hs_sub : s - (c + s - 1) = 1 - c := by grind
  have ht_half : (c + s - 1) / (2 * s) < (1 : Rat) / 2 := by
    have hsub : (1 : Rat) / 2 - (c + s - 1) / (2 * s) = (1 - c) / (2 * s) := by
      have h1 : (1 : Rat) / 2 = s / (2 * s) := by
        rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, ← Rat.mul_assoc,
          Rat.mul_inv_cancel _ hsne, Rat.one_mul]
      rw [h1, ← om_sub_div, hs_sub]
    exact (Rat.lt_iff_sub_pos _ _).mpr
      (hsub ▸ om_div_pos ((Rat.lt_iff_sub_pos c 1).mp hc_lt1) (Rat.mul_pos (by decide) hs))
  have ht_lt1 : (c + s - 1) / (2 * s) < 1 :=
    rat_lt_trans ht_half (by
      have h := om_nat_div_lt (a := 1) (b := 2) (c := 1) (d := 1) (by decide) (by decide)
        (by decide)
      rwa [show ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 from om_div_one 1] at h)
  have hclamp : clamp01Q ((c + s - 1) / (2 * s)) = (c + s - 1) / (2 * s) := by
    unfold clamp01Q; rw [ite_eq_right (Rat.not_le.mpr ht_pos), ite_eq_right (Rat.not_le.mpr ht_lt1)]
  let nk : VecQ := (u.scale (σ * c)).add (u.perpCW.scale s)
  let pk : VecQ := v.sub (nk.perpCCW.scale L)
  have hnk_dot_pcw : nk.dot u.perpCW = s := by
    dsimp only [nk]; rw [om_vec_dot_add_l, om_vec_dot_scale_l, om_vec_dot_scale_l,
      om_vec_dot_perpCW, om_vec_dot_self, om_vec_perpCW_normSq, hu, Rat.mul_zero,
      Rat.zero_add, Rat.mul_one]
  have hpt21 :
      let ptQ := v.add (u.scale (ratAbs delta))
      let pt1 := ptQ.add (u.perpCW.scale delta)
      let pt2 := ptQ.sub (u.perpCW.scale delta)
      (pt2.x - pt1.x = -(2 * delta) * u.perpCW.x) ∧
      (pt2.y - pt1.y = -(2 * delta) * u.perpCW.y) := by
    dsimp only [VecQ.add, VecQ.sub, VecQ.scale]
    exact ⟨by grind, by grind⟩
  have hpt43 :
      let pt3 := pk.add (nk.scale delta)
      let pt4 := v.add (nk.scale delta)
      (pt4.x - pt3.x = L * nk.perpCCW.x) ∧ (pt4.y - pt3.y = L * nk.perpCCW.y) := by
    dsimp only [pk, VecQ.add, VecQ.sub, VecQ.scale]
    exact ⟨by grind, by grind⟩
  have hdet_eq :
      let ptQ := v.add (u.scale (ratAbs delta))
      let pt1 := ptQ.add (u.perpCW.scale delta)
      let pt2 := ptQ.sub (u.perpCW.scale delta)
      let pt3 := pk.add (nk.scale delta)
      let pt4 := v.add (nk.scale delta)
      (pt2.y - pt1.y) * (pt4.x - pt3.x) - (pt4.y - pt3.y) * (pt2.x - pt1.x) =
      2 * delta * L * s := by
    dsimp only; rw [hpt21.1, hpt21.2, hpt43.1, hpt43.2]; dsimp only [VecQ.perpCCW]
    rw [om_sq_det_alg delta L u.perpCW.x u.perpCW.y nk.x nk.y]; exact congrArg _ hnk_dot_pcw
  have hdet_ne : 2 * delta * L * s ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | hs0
    · rcases Rat.mul_eq_zero.mp h1 with h2 | hL0
      · rcases Rat.mul_eq_zero.mp h2 with h20 | hd0
        · exact (by decide : (2 : Rat) ≠ 0) h20
        · exact hd hd0
      · exact rat_ne_zero_of_pos hL hL0
    · exact hsne hs0
  have hnum_eq :
      let ptQ := v.add (u.scale (ratAbs delta))
      let pt1 := ptQ.add (u.perpCW.scale delta)
      let pt3 := pk.add (nk.scale delta)
      let pt4 := v.add (nk.scale delta)
      (pt1.x - pt3.x) * (pt4.y - pt3.y) - (pt1.y - pt3.y) * (pt4.x - pt3.x) =
      delta * L * (c + s - 1) := by
    dsimp only; rw [hpt43.1, hpt43.2]
    dsimp only [pk, nk, VecQ.add, VecQ.sub, VecQ.scale, VecQ.perpCW, VecQ.perpCCW]
    exact om_ring_sq_num u.x u.y v.x v.y delta (ratAbs delta) L c s σ hu hσR hσ2 hcs
  have ht_ratio : (delta * L * (c + s - 1)) / (2 * delta * L * s) = (c + s - 1) / (2 * s) := by
    have hdL : delta * L ≠ 0 := fun h =>
      (Rat.mul_eq_zero.mp h).elim hd (rat_ne_zero_of_pos hL)
    rw [Rat.mul_assoc 2 delta L, om_mul_rcomm 2 (delta * L) s, Rat.mul_comm (2 * s) (delta * L),
      Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm (delta * L) (c + s - 1),
      om_mul4 (c + s - 1) (delta * L) (2 * s)⁻¹, Rat.mul_inv_cancel _ hdL, Rat.mul_one]
  have hpt_val :
      (doSquareQ v pk nk u delta).1 =
      (v.add (u.scale (ratAbs delta))).add (u.perpCW.scale (delta * ((1 - c) / s))) := by
    unfold doSquareQ lineIntersectClampedQ; dsimp only
    rw [hdet_eq, hnum_eq, ht_ratio, hclamp,
      ite_eq_right (by rw [beq_false_of_ne hdet_ne]; decide)]
    unfold VecQ.add VecQ.sub VecQ.scale VecQ.perpCW; dsimp only
    have h1m2t : 1 - 2 * ((c + s - 1) / (2 * s)) = (1 - c) / s := by
      have h2s : 2 * ((c + s - 1) / (2 * s)) = (c + s - 1) / s := by
        rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm 2,
          ← Rat.mul_assoc (c + s - 1) s⁻¹ (2 : Rat)⁻¹, Rat.mul_assoc _ (2 : Rat)⁻¹ 2,
          Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
      rw [h2s]; conv => lhs; arg 1; rw [← om_div_self hsne]
      rw [← om_sub_div, hs_sub]
    congr 1 <;> rw [om_sq_lin_alg, h1m2t]
  have hrefl_val :
      (doSquareQ v pk nk u delta).2 =
      (v.add (u.scale (ratAbs delta))).sub (u.perpCW.scale (delta * ((1 - c) / s))) := by
    have h2 : (doSquareQ v pk nk u delta).2 =
        ((doSquareQ v pk nk u delta).1).reflect (v.add (u.scale (ratAbs delta))) := rfl
    rw [h2, hpt_val]; unfold VecQ.reflect VecQ.add VecQ.sub VecQ.scale VecQ.perpCW; dsimp only
    congr 1 <;> grind
  exact ⟨⟨ht_pos, ht_half⟩, hpt_val, hrefl_val⟩

/--
  **1d. `JoinType::Square` Tangent, Clamping, and Acute Overshoot Theorem**:
  Exact analysis of `ClipperOffset::DoSquare` (`clipper.offset.cpp:623-663`, modeled faithfully
  by `doSquareQ` INCLUDING `GetLineIntersectPt`'s `[0, 1]` clamping on `[pt1, pt2]`):
  1. `0 < t < 1/2` for ALL convex turns `θ ∈ (0, π)`, so `[pt1, pt2]` clamping NEVER triggers;
  2. Cap `[pt, refl]` is tangent to `C(v, |d|)` at midpoint `ptQ` (`|ptQ - v|² = d²`), with
     `d² ≤ |X(λ) - v|² ≤ 2*d²/(1+c) ≤ 2*d²` for all `λ ∈ [0, 1]`;
  3. On obtuse/right turns (`dot ≥ 0`), `|pt - v|² < (20/17)*d²`; on acute turns (`dot < 0`),
     `|pt - v|² > (200/171)*d²` approaching `2*d²` (`√2*|d|`), breaking `hCover` in CX-10!
-/
theorem doSquare_tangent_and_acute_clamp (v u : VecQ) (delta L c s : Rat)
    (hu : u.normSq = 1) (hd : delta ≠ 0) (hL : 0 < L)
    (hc : 0 < c) (hs : 0 < s) (hcs : c * c + s * s = 1) :
    let σ : Rat := if 0 < delta then 1 else -1
    let nk : VecQ := (u.scale (σ * c)).add (u.perpCW.scale s)
    let pk : VecQ := v.sub (nk.perpCCW.scale L)
    let (pt, refl) := doSquareQ v pk nk u delta
    let ptQ := v.add (u.scale (ratAbs delta))
    let t := (c + s - 1) / (2 * s)
    let dot := c * c - s * s
    (0 < t ∧ t < (1 : Rat) / 2) ∧
    lerpQ pt refl (1 / 2) = ptQ ∧
    (ptQ.sub v).normSq = delta * delta ∧
    (pt.sub v).normSq = 2 * delta * delta / (1 + c) ∧
    (refl.sub v).normSq = 2 * delta * delta / (1 + c) ∧
    (∀ lam : Rat, 0 ≤ lam → lam ≤ 1 →
      ((lerpQ pt refl lam).sub v).dot u = ratAbs delta ∧
      delta * delta ≤ ((lerpQ pt refl lam).sub v).normSq ∧
      ((lerpQ pt refl lam).sub v).normSq ≤ 2 * delta * delta / (1 + c) ∧
      2 * delta * delta / (1 + c) ≤ 2 * delta * delta) ∧
    (0 ≤ dot → (pt.sub v).normSq < ((20 : Rat) / 17) * (delta * delta)) ∧
    (dot < 0 → ((200 : Rat) / 171) * (delta * delta) < (pt.sub v).normSq) := by
  rcases doSquareQ_convex_eval v u delta L c s hu hd hL hc hs hcs with ⟨htB, hpt_val, hrefl_val⟩
  let σ : Rat := if 0 < delta then 1 else -1
  let nk : VecQ := (u.scale (σ * c)).add (u.perpCW.scale s)
  let pk : VecQ := v.sub (nk.perpCCW.scale L)
  have h1pc_pos : 0 < 1 + c := om_add_pos (by decide) hc
  have h1pc_ne : 1 + c ≠ 0 := rat_ne_zero_of_pos h1pc_pos
  have hsne : s ≠ 0 := rat_ne_zero_of_pos hs
  have hs2_fact : s * s = (1 - c) * (1 + c) := (om_ring_sq_cs c s hcs).2
  have htan2 : 1 + ((1 - c) / s) * ((1 - c) / s) = 2 / (1 + c) := by
    have hs2ne : s * s ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos hs hs)
    have hmul : (1 + ((1 - c) / s) * ((1 - c) / s)) * (s * s) = 2 * (1 - c) := by
      rw [Rat.add_mul, Rat.one_mul, om_mul4 ((1 - c) / s) ((1 - c) / s) s s,
        om_div_cancel hsne, hs2_fact]; grind
    have hmul2 : (2 / (1 + c)) * (s * s) = 2 * (1 - c) := by
      rw [hs2_fact, Rat.mul_comm (1 - c) (1 + c), ← Rat.mul_assoc, om_div_cancel h1pc_ne]
    have hinv := congrArg (· * (s * s)⁻¹) (hmul.trans hmul2.symm)
    simp only [Rat.mul_assoc, Rat.mul_inv_cancel _ hs2ne, Rat.mul_one] at hinv
    exact hinv
  have hlerp_sub : ∀ lam : Rat,
      (lerpQ (doSquareQ v pk nk u delta).1 (doSquareQ v pk nk u delta).2 lam).sub v =
      (u.scale (ratAbs delta)).add (u.perpCW.scale ((1 - 2 * lam) * (delta * ((1 - c) / s)))) := by
    intro lam
    rw [hpt_val, hrefl_val, om_vec_add_assoc, om_vec_add_sub_assoc, om_lerp_symm,
      om_vec_scale_scale]
  have hlerp_norm : ∀ lam : Rat,
      ((lerpQ (doSquareQ v pk nk u delta).1 (doSquareQ v pk nk u delta).2 lam).sub v).normSq =
      delta * delta * (1 + (1 - 2 * lam) * (1 - 2 * lam) * (((1 - c) / s) * ((1 - c) / s))) := by
    intro lam
    rw [hlerp_sub lam, om_vec_normSq_lincomb, om_vec_dot_perpCW, om_vec_perpCW_normSq, hu,
      Rat.mul_zero, Rat.add_zero, om_ratAbs_sq, om_ring_sq_lerp_norm, Rat.mul_one]
  have hpt_norm : ((doSquareQ v pk nk u delta).1.sub v).normSq = 2 * delta * delta / (1 + c) := by
    have h0 := hlerp_norm 0
    rw [om_lerp_zero, Rat.mul_zero, om_sub_zero, Rat.one_mul, Rat.one_mul, htan2,
      om_mul_div_assoc, Rat.mul_comm (delta * delta) 2, ← Rat.mul_assoc] at h0
    exact h0
  have hrefl_norm : ((doSquareQ v pk nk u delta).2.sub v).normSq = 2 * delta * delta / (1 + c) := by
    have h1 := hlerp_norm 1
    rw [om_lerp_one, Rat.mul_one, show (1 : Rat) - 2 = -1 from (Rat.intCast_sub 1 2).symm,
      Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul, Rat.one_mul, htan2,
      om_mul_div_assoc, Rat.mul_comm (delta * delta) 2, ← Rat.mul_assoc] at h1
    exact h1
  have hd2_pos : 0 < delta * delta := om_sq_pos hd
  have hd2_nn : 0 ≤ delta * delta := Rat.le_of_lt hd2_pos
  dsimp only
  refine ⟨htB, ?_, ?_, hpt_norm, hrefl_norm, ?_, ?_, ?_⟩
  · have h1 : (lerpQ (doSquareQ v pk nk u delta).1 (doSquareQ v pk nk u delta).2 (1 / 2)).sub v =
        u.scale (ratAbs delta) := by
      rw [hlerp_sub (1 / 2), om_mul_div_cancel (by decide : (2 : Rat) ≠ 0), Rat.sub_self,
        Rat.zero_mul]
      unfold VecQ.scale VecQ.add; simp [Rat.zero_mul, Rat.add_zero]
    have h2 : ∀ a b : VecQ, a.sub v = b → a = v.add b := fun a b h => by
      cases a; cases b; cases v
      unfold VecQ.sub at h; unfold VecQ.add; dsimp only at h ⊢
      injection h with hx hy; congr 1
      · rw [← hx, Rat.add_comm, om_sub_add_cancel]
      · rw [← hy, Rat.add_comm, om_sub_add_cancel]
    exact h2 _ _ h1
  · rw [om_vec_sub_add_cancel, om_vec_normSq_scale, hu, Rat.mul_one, om_ratAbs_sq]
  · intro lam hlam0 hlam1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlerp_sub lam, om_vec_dot_add_l, om_vec_dot_scale_l, om_vec_dot_scale_l,
        om_vec_dot_self, om_vec_dot_symm u.perpCW u, om_vec_dot_perpCW, hu, Rat.mul_one,
        Rat.mul_zero, Rat.add_zero]
    · rw [hlerp_norm lam, Rat.mul_add, Rat.mul_one]
      have hnn := Rat.mul_nonneg hd2_nn
        (Rat.mul_nonneg (rat_sq_nonneg (1 - 2 * lam)) (rat_sq_nonneg ((1 - c) / s)))
      have h := rat_add_le_add (Rat.le_refl (a := delta * delta)) hnn
      rwa [Rat.add_zero] at h
    · rw [hlerp_norm lam]
      have hle1 : (1 - 2 * lam) * (1 - 2 * lam) ≤ 1 := (Rat.le_iff_sub_nonneg _ _).mpr
        (om_one_sub_sq_two lam ▸ Rat.mul_nonneg (Rat.mul_nonneg (by decide) hlam0)
          ((Rat.le_iff_sub_nonneg lam 1).mp hlam1))
      have h1 : 1 + (1 - 2 * lam) * (1 - 2 * lam) * (((1 - c) / s) * ((1 - c) / s)) ≤
          2 / (1 + c) := by
        rw [← htan2]; have hm := rat_mul_le_mul_of_nonneg_right hle1 (rat_sq_nonneg ((1 - c) / s))
        rw [Rat.one_mul] at hm; exact rat_add_le_add Rat.le_refl hm
      have h2 := rat_mul_le_mul_of_nonneg_left h1 hd2_nn
      rwa [om_mul_div_assoc (delta * delta) 2 (1 + c), Rat.mul_comm (delta * delta) 2,
        ← Rat.mul_assoc 2 delta delta] at h2
    · have h1le : 1 ≤ 1 + c := by
        have := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) (Rat.le_of_lt hc)
        rwa [Rat.add_zero] at this
      have hdiv := om_div_le_left
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hd2_nn) (by decide : (0 : Rat) < 1) h1le
      rwa [← Rat.mul_assoc, om_div_one] at hdiv
  · intro hdot; rw [hpt_norm]
    have hc2_ge : (1 : Rat) / 2 ≤ c * c :=
      (Rat.le_iff_sub_nonneg _ _).mpr ((om_ring_sq_half c s hcs).1 ▸ om_div_nonneg hdot (by decide))
    have hc_gt : (7 : Rat) / 10 < c := by
      by_cases hle : c ≤ (7 : Rat) / 10
      · exfalso
        have h3 : ((7 : Rat) / 10) * ((7 : Rat) / 10) < (1 : Rat) / 2 :=
          (Rat.lt_iff_sub_pos _ _).mpr (om_ring_sq_consts.1 ▸ om_div_pos (by decide) (by decide))
        exact (Rat.not_le.mpr h3) (Rat.le_trans hc2_ge (om_sq_le_sq (Rat.le_of_lt hc) hle))
      · exact Rat.not_le.mp hle
    have h17 : (17 : Rat) * (1 + c) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) h1pc_pos)
    have hsub : ((20 : Rat) / 17) * (delta * delta) - 2 * delta * delta / (1 + c) =
        (20 * (delta * delta) * (c - (7 : Rat) / 10)) / (17 * (1 + c)) := by
      have heq : (((20 : Rat) / 17) * (delta * delta) - 2 * delta * delta / (1 + c)) *
          (17 * (1 + c)) = 20 * (delta * delta) * (c - (7 : Rat) / 10) := by
        have ht1 : (20 : Rat) / 17 * (delta * delta) * (17 * (1 + c)) =
            20 * (delta * delta) * (1 + c) := by
          rw [om_mul4 ((20 : Rat) / 17) (delta * delta) 17 (1 + c),
            om_div_cancel (by decide : (17 : Rat) ≠ 0), ← Rat.mul_assoc]
        have ht2 : 2 * delta * delta / (1 + c) * (17 * (1 + c)) = 34 * (delta * delta) := by
          rw [Rat.mul_comm 17 (1 + c), ← Rat.mul_assoc, om_div_cancel h1pc_ne,
            Rat.mul_assoc 2 delta delta, Rat.mul_comm (2 * (delta * delta)) 17, ← Rat.mul_assoc 17,
            show (17 : Rat) * 2 = 34 from (Rat.intCast_mul 17 2).symm]
        rw [om_sub_mul, ht1, ht2]
        exact om_sq_obtuse_alg (delta * delta) c
      rw [← om_mul_div_cancel_r (a :=
        ((20 : Rat) / 17) * (delta * delta) - 2 * delta * delta / (1 + c)) h17, heq]
    exact (Rat.lt_iff_sub_pos _ _).mpr (by
      rw [hsub]; exact om_div_pos
        (Rat.mul_pos (Rat.mul_pos (by decide) hd2_pos) ((Rat.lt_iff_sub_pos _ _).mp hc_gt))
        (Rat.mul_pos (by decide) h1pc_pos))
  · intro hdot; rw [hpt_norm]
    have hc2_lt : c * c < (1 : Rat) / 2 :=
      (Rat.lt_iff_sub_pos _ _).mpr
        ((om_ring_sq_half c s hcs).2 ▸ om_div_pos ((Rat.lt_iff_sub_pos _ _).mp hdot) (by decide))
    have hc_lt : c < (71 : Rat) / 100 := by
      by_cases hge : (71 : Rat) / 100 ≤ c
      · exfalso
        have h3 : (1 : Rat) / 2 < ((71 : Rat) / 100) * ((71 : Rat) / 100) :=
          (Rat.lt_iff_sub_pos _ _).mpr (om_ring_sq_consts.2 ▸ om_div_pos (by decide) (by decide))
        exact (Rat.not_lt.mpr (om_sq_le_sq (om_div_nonneg (by decide) (by decide)) hge))
          (rat_lt_trans hc2_lt h3)
      · exact Rat.not_le.mp hge
    have h171 : (171 : Rat) * (1 + c) ≠ 0 := rat_ne_zero_of_pos (Rat.mul_pos (by decide) h1pc_pos)
    have hsub : 2 * delta * delta / (1 + c) - ((200 : Rat) / 171) * (delta * delta) =
        (200 * (delta * delta) * ((71 : Rat) / 100 - c)) / (171 * (1 + c)) := by
      have heq : (2 * delta * delta / (1 + c) - ((200 : Rat) / 171) * (delta * delta)) *
          (171 * (1 + c)) = 200 * (delta * delta) * ((71 : Rat) / 100 - c) := by
        have ht1 : 2 * delta * delta / (1 + c) * (171 * (1 + c)) = 342 * (delta * delta) := by
          rw [Rat.mul_comm 171 (1 + c), ← Rat.mul_assoc, om_div_cancel h1pc_ne,
            Rat.mul_assoc 2 delta delta, Rat.mul_comm (2 * (delta * delta)) 171,
            ← Rat.mul_assoc 171, show (171 : Rat) * 2 = 342 from (Rat.intCast_mul 171 2).symm]
        have ht2 : (200 : Rat) / 171 * (delta * delta) * (171 * (1 + c)) =
            200 * (delta * delta) * (1 + c) := by
          rw [om_mul4 ((200 : Rat) / 171) (delta * delta) 171 (1 + c),
            om_div_cancel (by decide : (171 : Rat) ≠ 0), ← Rat.mul_assoc]
        rw [om_sub_mul, ht1, ht2]
        exact om_sq_acute_alg (delta * delta) c
      rw [← om_mul_div_cancel_r (a :=
        2 * delta * delta / (1 + c) - ((200 : Rat) / 171) * (delta * delta)) h171, heq]
    exact (Rat.lt_iff_sub_pos _ _).mpr (by
      rw [hsub]; exact om_div_pos
        (Rat.mul_pos (Rat.mul_pos (by decide) hd2_pos) ((Rat.lt_iff_sub_pos _ _).mp hc_lt))
        (Rat.mul_pos (by decide) h1pc_pos))

/--
  Non-vacuous perturbation bound for `DoSquare`'s clamped tangent segment `[pt1, pt2]`:
  for ANY approximate unit bisector `u` (`|u.normSq - 1| ≤ ε`, including 45° diagonals!)
  and ANY parameter `t : Rat` (whether clamped or unclamped by `clamp01Q`), every point on
  `[pt1, pt2]` stays in `d² * (1 - ε) ≤ |P - v|² ≤ 2 * d² * (1 + ε)` (never dipping inside `|d|`).
-/
theorem doSquare_clamped_segment_envelope (v u : VecQ) (delta ε t : Rat)
    (hu : ratAbs (u.normSq - 1) ≤ ε) :
    let ptQ := v.add (u.scale (ratAbs delta))
    let pt1 := ptQ.add (u.perpCW.scale delta)
    let pt2 := ptQ.sub (u.perpCW.scale delta)
    let pt := lerpQ pt1 pt2 (clamp01Q t)
    delta * delta * (1 - ε) ≤ (pt.sub v).normSq ∧
    (pt.sub v).normSq ≤ 2 * delta * delta * (1 + ε) := by
  rcases om_ratAbs_sub_bounds hu with ⟨hu_lo, hu_hi⟩
  let tc := clamp01Q t
  have htc : 0 ≤ tc ∧ tc ≤ 1 := by
    unfold tc clamp01Q
    by_cases h1 : t ≤ 0
    · rw [ite_eq_left h1]; exact ⟨Rat.le_refl, by decide⟩
    · rw [ite_eq_right h1]
      by_cases h2 : t ≥ 1
      · rw [ite_eq_left h2]; exact ⟨by decide, Rat.le_refl⟩
      · rw [ite_eq_right h2]
        exact ⟨Rat.le_of_lt (Rat.not_le.mp h1), Rat.le_of_lt (Rat.not_le.mp h2)⟩
  have hnorm :
      ((lerpQ ((v.add (u.scale (ratAbs delta))).add (u.perpCW.scale delta))
              ((v.add (u.scale (ratAbs delta))).sub (u.perpCW.scale delta)) tc).sub v).normSq =
      delta * delta * u.normSq * (1 + (1 - 2 * tc) * (1 - 2 * tc)) := by
    rw [om_vec_add_assoc, om_vec_add_sub_assoc, om_lerp_symm, om_vec_scale_scale,
      om_vec_normSq_lincomb, om_vec_dot_perpCW, om_vec_perpCW_normSq, Rat.mul_zero, Rat.add_zero,
      om_ratAbs_sq, Rat.mul_add, Rat.mul_one]
    congr 1
    rw [om_mul4 (1 - 2 * tc) delta (1 - 2 * tc) delta,
      Rat.mul_comm ((1 - 2 * tc) * (1 - 2 * tc)) (delta * delta),
      om_mul_rcomm (delta * delta) ((1 - 2 * tc) * (1 - 2 * tc)) u.normSq]
  have hd2 : 0 ≤ delta * delta := rat_sq_nonneg delta
  have hu_nn : 0 ≤ u.normSq := Rat.add_nonneg (rat_sq_nonneg u.x) (rat_sq_nonneg u.y)
  dsimp only
  change delta * delta * (1 - ε) ≤ _ ∧ _ ≤ 2 * delta * delta * (1 + ε)
  rw [hnorm]
  constructor
  · have h1 : 1 ≤ 1 + (1 - 2 * tc) * (1 - 2 * tc) := by
      have := rat_add_le_add (Rat.le_refl (a := (1 : Rat))) (rat_sq_nonneg (1 - 2 * tc))
      rwa [Rat.add_zero] at this
    have h2 := rat_mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hd2 hu_nn)
    rw [Rat.mul_one] at h2
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_left hu_lo hd2) h2
  · have h1mtc : 0 ≤ 1 - tc := (Rat.le_iff_sub_nonneg tc 1).mp htc.2
    have hle1 : (1 - 2 * tc) * (1 - 2 * tc) ≤ 1 := (Rat.le_iff_sub_nonneg _ _).mpr
      (om_one_sub_sq_two tc ▸ Rat.mul_nonneg (Rat.mul_nonneg (by decide) htc.1) h1mtc)
    have hle2 : 1 + (1 - 2 * tc) * (1 - 2 * tc) ≤ 2 := by
      have := rat_add_le_add (Rat.le_refl : (1 : Rat) ≤ 1) hle1
      rwa [show (1 : Rat) + 1 = 2 from (Rat.intCast_add 1 1).symm] at this
    have h1 := rat_mul_le_mul_of_nonneg_left hle2 (Rat.mul_nonneg hd2 hu_nn)
    have h3 := rat_mul_le_mul_of_nonneg_right
      (rat_mul_le_mul_of_nonneg_left hu_hi hd2) (by decide : (0 : Rat) ≤ 2)
    rw [Rat.mul_comm (delta * delta * (1 + ε)) 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2] at h3
    exact Rat.le_trans h1 h3

end

end LeanQbe.T.Examples.Clipper2.Proofs
