/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2Math`: Pure Tier-2 Dual-Gap Algebra & FP Bounds (`<= std3`)

Zero-FrameCalc pure math kit imported by `Tier2PrimalComp`, `Tier2GroupElitComp`,
`Tier2GroupSglComp`, `Tier2DualCertComp`, and `Tier2InactiveIdent`:
1. Tight IEEE-754 shrink lemmas (`f64_lt_one_le_one_sub_u64`, `ivNextDn_normal_shrink`,
   `f64Mul_ivNextDn_shrink`, `ivNextUp_sqrt_5u`) for active-SGL 6-try projection.
2. Uniform `pow2Z` no-overflow & nonnegativity bounds on `Tier2DualGapRegime`.
3. Active-SGL 6-try norm-projection closure (`sgl_active_unorm_le_gw_after_6`, `shrink5_le_149_10`).
4. Exact inactive-SGL zero-block monotone descent (`t2_sgl_inactive_zero_descent`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open Float.Model

/-! ## 0. Pure Rat/Int/Nat Micro-Lemmas -/

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem rat_add_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_l {a b : Rat} (c : Rat) (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_r c h1) (rat_add_le_l b h2)

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact rat_add_le_add h1 (Rat.neg_le_neg h2)

private theorem rat_sub_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a - c ≤ b - c :=
  rat_sub_le_sub h Rat.le_refl

private theorem rat_sub_le_l {a b : Rat} (c : Rat) (h : b ≤ a) : c - a ≤ c - b :=
  rat_sub_le_sub Rat.le_refl h

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_neg_nonpos {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem rat_le_of_sub_le_zero {a b : Rat} (h : a - b ≤ 0) : a ≤ b := by
  have h1 := rat_add_le_r b h
  rwa [Rat.sub_add_cancel, Rat.zero_add] at h1

private theorem rat_sub_nonneg {a b : Rat} (h : b ≤ a) : 0 ≤ a - b :=
  (Rat.le_iff_sub_nonneg b a).mp h

private theorem rat_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  (Rat.lt_iff_sub_pos b a).mp h

private theorem rat_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ c + b := by
  have h1 := rat_add_le_r b h; rwa [Rat.sub_add_cancel] at h1

private theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - c ≤ b := by
  have h1 := rat_sub_le_r c h; rwa [Rat.add_sub_cancel] at h1

private theorem rat_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b :=
  fun he => Rat.not_le.mpr h (he ▸ Rat.le_refl)

private theorem rat_half_mul (x : Rat) : (1 / 2 : Rat) * x = x / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]

private theorem rat_mul_div_cancel_l {a : Rat} (ha : a ≠ 0) (b : Rat) : a * b / a = b := by
  rw [Rat.div_def, Rat.mul_comm a b, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]

private theorem rat_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]

private theorem rat_two_pow_mul_pow2Z (k : Nat) (e : Int) :
    ((2 ^ k : Nat) : Rat) * pow2Z e = pow2Z ((k : Int) + e) := by
  rw [← pow2Z_nat_eq k, ← pow2Z_add]

private theorem rat_pow2Z_neg_pow (k : Nat) (hk : 0 < k) :
    (1 : Rat) / ((2 ^ k : Nat) : Rat) = pow2Z (-(k : Int)) :=
  (pow2Z_neg_nat_eq k hk).symm

private theorem rat_le_add_nonneg {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  have h1 := rat_add_le_l a h; rwa [Rat.add_zero] at h1

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_add_right_comm (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]

private theorem rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_sq_zero : ratSq 0 = 0 := Rat.mul_zero 0

private theorem rat_le_sub_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  have h1 := rat_add_le_r b h
  rw [Rat.sub_add_cancel] at h1
  have h2 := rat_sub_le_r c h1
  rwa [Rat.add_comm c b, Rat.add_sub_cancel] at h2

private theorem rat_sub_le_self {a b : Rat} (h : 0 ≤ b) : a - b ≤ a := by
  have h1 := rat_sub_le_l a h; rwa [rat_sub_zero] at h1

private theorem rat_nadd (a b c : Nat) (h : a + b = c) :
    (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]

private theorem rat_nmul (a b c : Nat) (h : a * b = c) :
    (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]

private theorem rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_sub_mul_self (c x : Rat) : x - c * x = (1 - c) * x := by
  rw [rat_sub_mul, Rat.one_mul]

private theorem rat_add_mul_self (c x : Rat) : c * x + x = (c + 1) * x := by
  rw [Rat.add_mul, Rat.one_mul]

private theorem rat_self_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have h1 := congrArg (· * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at h1
  exact ha h1

private theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab := rat_mul_ne_zero ha hb
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc a b, ← Rat.mul_assoc b b⁻¹, Rat.mul_inv_cancel b hb, Rat.one_mul,
      Rat.mul_inv_cancel a ha]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_div_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  rw [Rat.div_def, Rat.div_def]
  have h1 := congrArg (· * b⁻¹ * d⁻¹) h
  rw [rat_mul_right_comm a d b⁻¹, Rat.mul_assoc (a * b⁻¹), Rat.mul_inv_cancel d hd, Rat.mul_one,
    Rat.mul_assoc c b b⁻¹, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
  exact h1

private theorem rat_div_add {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd := rat_mul_ne_zero hb hd
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have h1 : (a * b⁻¹ + c * d⁻¹) * (b * d) = a * d + c * b := by
    rw [Rat.add_mul, Rat.mul_assoc a b⁻¹, ← Rat.mul_assoc b⁻¹ b d, Rat.inv_mul_cancel b hb,
      Rat.one_mul, Rat.mul_comm b d, Rat.mul_assoc c d⁻¹, ← Rat.mul_assoc d⁻¹ d b,
      Rat.inv_mul_cancel d hd, Rat.one_mul]
  rw [← h1, Rat.mul_assoc, Rat.mul_inv_cancel (b * d) hbd, Rat.mul_one]

private theorem rat_div_sub {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  rw [Rat.sub_eq_add_neg, show -(c / d) = (-c) / d by rw [Rat.div_def, Rat.div_def, Rat.neg_mul],
    rat_div_add hb hd, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv hb hd, Rat.mul_assoc,
    rat_mul_left_comm b⁻¹ c d⁻¹, ← Rat.mul_assoc, Rat.mul_comm d⁻¹ b⁻¹]

private theorem rat_int_ne_zero {n : Int} (h : n ≠ 0) : (n : Rat) ≠ 0 :=
  fun he => h (Rat.intCast_inj.mp (he.trans Rat.intCast_zero.symm))

private theorem rat_int_pos {n : Int} (h : (0 : Int) < n) : (0 : Rat) < (n : Rat) := by
  have := Rat.intCast_lt_intCast.mpr h; rwa [Rat.intCast_zero] at this

private theorem rat_fadd (a b c d p q : Int)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0)
    (h : (a * d + c * b) * q = p * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (p : Rat) / (q : Rat) := by
  have hb' := rat_int_ne_zero hb; have hd' := rat_int_ne_zero hd; have hq' := rat_int_ne_zero hq
  rw [rat_div_add hb' hd']
  refine rat_div_eq (rat_mul_ne_zero hb' hd') hq' ?_
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add, ← Rat.intCast_mul,
    ← Rat.intCast_mul, ← Rat.intCast_mul, h]

private theorem rat_fsub (a b c d p q : Int)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0)
    (h : (a * d - c * b) * q = p * (b * d)) :
    (a : Rat) / (b : Rat) - (c : Rat) / (d : Rat) = (p : Rat) / (q : Rat) := by
  have hb' := rat_int_ne_zero hb; have hd' := rat_int_ne_zero hd; have hq' := rat_int_ne_zero hq
  rw [rat_div_sub hb' hd']
  refine rat_div_eq (rat_mul_ne_zero hb' hd') hq' ?_
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_sub, ← Rat.intCast_mul,
    ← Rat.intCast_mul, ← Rat.intCast_mul, h]

private theorem rat_fmul (a b c d p q : Int)
    (hb : b ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0)
    (h : (a * c) * q = p * (b * d)) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) = (p : Rat) / (q : Rat) := by
  have hb' := rat_int_ne_zero hb; have hd' := rat_int_ne_zero hd; have hq' := rat_int_ne_zero hq
  rw [rat_div_mul_div hb' hd']
  refine rat_div_eq (rat_mul_ne_zero hb' hd') hq' ?_
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, h]

private theorem rat_fle (a b c d : Int)
    (hb : (0 : Int) < b) (hd : (0 : Int) < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hb' := rat_int_pos hb; have hd' := rat_int_pos hd
  have h' : ((a * d : Int) : Rat) ≤ ((c * b : Int) : Rat) := Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at h'
  have hbd : (0 : Rat) < (b : Rat) * (d : Rat) := rat_mul_pos hb' hd'
  have h1 := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt (Rat.inv_pos.mpr hbd))
  have hl : (a : Rat) * (d : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (a : Rat) / (b : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      rat_mul_left_comm (d : Rat) (d : Rat)⁻¹ (b : Rat)⁻¹, ← Rat.mul_assoc (d : Rat)⁻¹,
      Rat.inv_mul_cancel (d : Rat) (rat_ne_of_gt hd'), Rat.one_mul]
  have hr : (c : Rat) * (b : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (c : Rat) / (d : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      Rat.mul_comm (d : Rat)⁻¹ (b : Rat)⁻¹, ← Rat.mul_assoc (b : Rat),
      Rat.mul_inv_cancel (b : Rat) (rat_ne_of_gt hb'), Rat.one_mul]
  rwa [hl, hr] at h1

private theorem rat_flt (a b c d : Int)
    (hb : (0 : Int) < b) (hd : (0 : Int) < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  have hb' := rat_int_pos hb; have hd' := rat_int_pos hd
  have h' : ((a * d : Int) : Rat) < ((c * b : Int) : Rat) := Rat.intCast_lt_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at h'
  have hbd : (0 : Rat) < (b : Rat) * (d : Rat) := rat_mul_pos hb' hd'
  have h1 := Rat.mul_lt_mul_of_pos_right h' (Rat.inv_pos.mpr hbd)
  have hl : (a : Rat) * (d : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (a : Rat) / (b : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      rat_mul_left_comm (d : Rat) (d : Rat)⁻¹ (b : Rat)⁻¹, ← Rat.mul_assoc (d : Rat)⁻¹,
      Rat.inv_mul_cancel (d : Rat) (rat_ne_of_gt hd'), Rat.one_mul]
  have hr : (c : Rat) * (b : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (c : Rat) / (d : Rat) := by
    rw [Rat.div_def, rat_mul_inv (rat_ne_of_gt hb') (rat_ne_of_gt hd'), Rat.mul_assoc,
      Rat.mul_comm (d : Rat)⁻¹ (b : Rat)⁻¹, ← Rat.mul_assoc (b : Rat),
      Rat.mul_inv_cancel (b : Rat) (rat_ne_of_gt hb'), Rat.one_mul]
  rwa [hl, hr] at h1

private theorem rat_div_one_eq (a : Rat) : a / 1 = a := by
  rw [Rat.div_def,
    show (1 : Rat)⁻¹ = 1 by rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 (by decide)],
    Rat.mul_one]

private theorem rat_i_sub_f (a c d p q : Int)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : (a * d - c) * q = p * d) :
    (a : Rat) - (c : Rat) / (d : Rat) = (p : Rat) / (q : Rat) := by
  have h1 := rat_fsub a 1 c d p q (by decide) hd hq (by rw [Int.mul_one, Int.one_mul]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_i_add_f (a c d p q : Int)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : (a * d + c) * q = p * d) :
    (a : Rat) + (c : Rat) / (d : Rat) = (p : Rat) / (q : Rat) := by
  have h1 := rat_fadd a 1 c d p q (by decide) hd hq (by rw [Int.mul_one, Int.one_mul]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_f_add_i (a b c p q : Int)
    (hb : b ≠ 0) (hq : q ≠ 0) (h : (a + c * b) * q = p * b) :
    (a : Rat) / (b : Rat) + (c : Rat) = (p : Rat) / (q : Rat) := by
  have h1 := rat_fadd a b c 1 p q hb (by decide) hq (by rw [Int.mul_one, Int.mul_one]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_f_add_f_i (a b c d p : Int)
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d + c * b = p * (b * d)) :
    (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (p : Rat) := by
  have h1 := rat_fadd a b c d p 1 hb hd (by decide) (by rw [Int.mul_one]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_f_mul_i (a b c p q : Int)
    (hb : b ≠ 0) (hq : q ≠ 0) (h : a * c * q = p * b) :
    ((a : Rat) / (b : Rat)) * (c : Rat) = (p : Rat) / (q : Rat) := by
  have h1 := rat_fmul a b c 1 p q hb (by decide) hq (by rw [Int.mul_one]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_f_mul_i_i (a b c p : Int)
    (hb : b ≠ 0) (h : a * c = p * b) :
    ((a : Rat) / (b : Rat)) * (c : Rat) = (p : Rat) := by
  have h1 := rat_f_mul_i a b c p 1 hb (by decide) (by rw [Int.mul_one]; exact h)
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_i_mul_f (a c d p q : Int)
    (hd : d ≠ 0) (hq : q ≠ 0) (h : a * c * q = p * d) :
    (a : Rat) * ((c : Rat) / (d : Rat)) = (p : Rat) / (q : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i c d a p q hd hq (by rw [Int.mul_comm c a]; exact h)

private theorem rat_i_mul_f_i (a c d p : Int)
    (hd : d ≠ 0) (h : a * c = p * d) :
    (a : Rat) * ((c : Rat) / (d : Rat)) = (p : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i_i c d a p hd (by rw [Int.mul_comm c a]; exact h)

private theorem rat_neg_div (a b : Rat) : -(a / b) = (-a) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]

private theorem rat_frac_nn (a b : Int) (ha : (0 : Int) ≤ a) (hb : (0 : Int) < b) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) := by
  have h0 : (0 : Rat) = (0 : Int) / (1 : Int) := by
    rw [Rat.intCast_zero, Rat.intCast_one, rat_div_one_eq]
  rw [h0]; exact rat_fle 0 1 a b (by decide) hb (by rw [Int.zero_mul, Int.mul_one]; exact ha)

private theorem rat_frac_pos (a b : Int) (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) := by
  have h0 : (0 : Rat) = (0 : Int) / (1 : Int) := by
    rw [Rat.intCast_zero, Rat.intCast_one, rat_div_one_eq]
  rw [h0]; exact rat_flt 0 1 a b (by decide) hb (by rw [Int.zero_mul, Int.mul_one]; exact ha)

private theorem rat_frac_le_int (a b c : Int) (hb : (0 : Int) < b) (h : a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  have h1 := rat_fle a b c 1 hb (by decide) (by rwa [Int.mul_one])
  rwa [Rat.intCast_one, rat_div_one_eq] at h1

private theorem rat_two_x (x : Rat) : (2 : Rat) * x = x + x := by
  have h11 : (1 : Rat) + 1 = 2 := rat_nadd 1 1 2 rfl
  rw [← h11, Rat.add_mul, Rat.one_mul]

private theorem rat_half_add_half : (1 / 2 : Rat) + 1 / 2 = 1 :=
  rat_f_add_f_i 1 2 1 2 1 (by decide) (by decide) rfl

private theorem rat_two_mul_half : (2 : Rat) * (1 / 2) = 1 :=
  rat_i_mul_f_i 2 1 2 1 (by decide) rfl

private theorem rat_div_two_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a / 2 :=
  rat_div_nonneg h (by decide : (0 : Rat) < 2)

private theorem rat_div_two_le_self {a : Rat} (h : 0 ≤ a) : a / 2 ≤ a := by
  rw [rat_div_le_iff (by decide : (0 : Rat) < 2)]
  have h1 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) h
  rwa [Rat.one_mul, Rat.mul_comm] at h1

private theorem u64_le_quarter : u64 ≤ 1 / 4 := by
  unfold u64
  rw [show (1 : Rat) / 4 = pow2Z (-2) from by
    rw [show (4 : Rat) = ((2 ^ 2 : Nat) : Rat) by decide]; exact rat_pow2Z_neg_pow 2 (by decide)]
  exact pow2Z_le_of_le (by decide)

private theorem two_u64_le_quarter : 2 * u64 ≤ 1 / 4 := by
  unfold u64; rw [← pow2Z_add_one (-53)]
  rw [show (1 : Rat) / 4 = pow2Z (-2) from by
    rw [show (4 : Rat) = ((2 ^ 2 : Nat) : Rat) by decide]; exact rat_pow2Z_neg_pow 2 (by decide)]
  exact pow2Z_le_of_le (by decide)

/-! ## 1. Tight IEEE-754 Shrink & Sqrt Lemmas (`<= std3`) -/

private theorem f64_nonneg_lt_2p63 {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) : b.toNat < 2 ^ 63 := by
  have hdec := f64_toNat_decomp b
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
  have he : f64Exp b ≤ 2046 := Nat.le_of_lt_succ ((f64IsFinite_iff_exp_lt b).mp hfin)
  have hm := f64Mant_lt b
  have h1 : f64Exp b * 2 ^ 52 ≤ 2046 * 2 ^ 52 := Nat.mul_le_mul_right _ he
  have h2 : f64Exp b * 2 ^ 52 + f64Mant b < 2046 * 2 ^ 52 + 2 ^ 52 :=
    Nat.add_lt_add_of_le_of_lt h1 hm
  have h3 : 2046 * 2 ^ 52 + 2 ^ 52 < 2 ^ 63 := by decide
  rw [hdec]; exact Nat.lt_trans h2 h3

private theorem f64ValRat_strictMono_nonneg {a b : BitVec 64}
    (hsa : f64Sign a = false) (hsb : f64Sign b = false)
    (_hfa : f64IsFinite a = true) (_hfb : f64IsFinite b = true)
    (hlt : a.toNat < b.toNat) : f64ValRat a < f64ValRat b := by
  have hda := f64_toNat_decomp a
  simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hda
  have hdb := f64_toNat_decomp b
  simp only [hsb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdb
  have hma := f64Mant_lt a; have hmb := f64Mant_lt b
  have hva : f64ValRat a = f64MagRat a := by unfold f64ValRat; simp [hsa]
  have hvb : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hsb]
  rw [hva, hvb]; unfold f64MagRat
  by_cases heq : f64Exp a = f64Exp b
  · rw [hda, hdb, heq] at hlt
    have hmlt : f64Mant a < f64Mant b := Nat.lt_of_add_lt_add_left hlt
    rw [heq]
    by_cases h0 : f64Exp b = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hmlt) (pow2Z_pos (-1074))
    · have hne : (f64Exp b == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact Rat.mul_lt_mul_of_pos_right
        (Rat.natCast_lt_natCast.mpr (Nat.add_lt_add_left hmlt _))
        (pow2Z_pos ((f64Exp b : Int) - 1075))
  · have helt : f64Exp a < f64Exp b := by
      cases Nat.lt_or_gt_of_ne heq with
      | inl h1 => exact h1
      | inr h1 =>
        exfalso
        have hmul := Nat.mul_le_mul_right (2 ^ 52) (Nat.succ_le_of_lt h1)
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
        have hblt : b.toNat < f64Exp b * 2 ^ 52 + 2 ^ 52 := hdb ▸ Nat.add_lt_add_left hmb _
        have hale : f64Exp b * 2 ^ 52 + 2 ^ 52 ≤ a.toNat :=
          hda.symm ▸ Nat.le_trans hmul (Nat.le_add_right _ _)
        exact Nat.lt_irrefl _ (Nat.lt_trans hlt (Nat.lt_of_lt_of_le hblt hale))
    have hneb : (f64Exp b == 0) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.zero_lt_of_lt helt))
    simp only [hneb, Bool.false_eq_true, ↓reduceIte]
    have hlowB : ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075) ≤
        ((2 ^ 52 + f64Mant b : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075) :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _))
        (Rat.le_of_lt (pow2Z_pos _))
    by_cases ha0 : f64Exp a = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte]
      have h1 : (f64Mant a : Rat) * pow2Z (-1074) <
          ((2 ^ 52 : Nat) : Rat) * pow2Z (-1074) :=
        Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hma) (pow2Z_pos (-1074))
      have hb1 : (1 : Int) ≤ (f64Exp b : Int) :=
        Int.ofNat_le.mpr (Nat.succ_le_of_lt (Nat.zero_lt_of_lt helt))
      have h2 : pow2Z (-1074) ≤ pow2Z ((f64Exp b : Int) - 1075) :=
        pow2Z_le_of_le (Int.sub_le_sub_right hb1 1075)
      have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := 2 ^ 52))
      exact rat_lt_of_lt_of_le h1 (Rat.le_trans h3 hlowB)
    · have hnea : (f64Exp a == 0) = false := beq_false_of_ne ha0
      simp only [hnea, Bool.false_eq_true, ↓reduceIte]
      have h53 : 2 ^ 52 + f64Mant a < 2 ^ 53 := by
        have h := Nat.add_lt_add_left hma (2 ^ 52)
        rwa [show 2 ^ 52 + 2 ^ 52 = 2 ^ 53 by decide] at h
      have h1 : ((2 ^ 52 + f64Mant a : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) <
          ((2 ^ 53 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) :=
        Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h53) (pow2Z_pos _)
      have h2 : ((2 ^ 53 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1075) =
          ((2 ^ 52 : Nat) : Rat) * pow2Z ((f64Exp a : Int) - 1074) := by
        have hcast : ((2 ^ 53 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) * 2 := by
          rw [Nat.pow_succ, Rat.natCast_mul]; rfl
        have hstep : 2 * pow2Z ((f64Exp a : Int) - 1075) = pow2Z ((f64Exp a : Int) - 1074) := by
          rw [← pow2Z_add_one]; congr 1
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]; rfl
        rw [hcast, Rat.mul_assoc, hstep]
      have hleE : (f64Exp a : Int) - 1074 ≤ (f64Exp b : Int) - 1075 := by
        have h : (f64Exp a : Int) + 1 ≤ (f64Exp b : Int) := by
          have h0 := Int.ofNat_le.mpr (Nat.succ_le_of_lt helt)
          rwa [Nat.succ_eq_add_one, Int.natCast_add] at h0
        have h' := Int.sub_le_sub_right h 1075
        have he : (f64Exp a : Int) + 1 - 1075 = (f64Exp a : Int) - 1074 := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]; rfl
        rwa [he] at h'
      have h3 : pow2Z ((f64Exp a : Int) - 1074) ≤ pow2Z ((f64Exp b : Int) - 1075) :=
        pow2Z_le_of_le hleE
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := 2 ^ 52))
      exact rat_lt_of_lt_of_le (h2 ▸ h1) (Rat.le_trans h4 hlowB)

private theorem f64ValRat_mono_nonneg {a b : BitVec 64}
    (hsa : f64Sign a = false) (hsb : f64Sign b = false)
    (hfa : f64IsFinite a = true) (hfb : f64IsFinite b = true)
    (hle : a.toNat ≤ b.toNat) : f64ValRat a ≤ f64ValRat b := by
  by_cases heq : a.toNat = b.toNat
  · rw [BitVec.eq_of_toNat_eq heq]; exact Rat.le_refl
  · exact Rat.le_of_lt
      (f64ValRat_strictMono_nonneg hsa hsb hfa hfb (Nat.lt_of_le_of_ne hle heq))

private theorem f64UlpRat_ge_of_normal {b : BitVec 64} (_hfin : f64IsFinite b = true)
    (hs : f64Sign b = false) (hexp : 1 ≤ f64Exp b) :
    (f64Mant b = 0 → f64UlpRat b / 2 = u64 * f64ValRat b) ∧
    (f64Mant b ≠ 0 → f64UlpRat b / 2 < u64 * f64ValRat b ∧ u64 * f64ValRat b < f64UlpRat b) := by
  have hval : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hs]
  have hne0 : (f64Exp b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hexp)
  have hmag : f64MagRat b =
      (((2 ^ 52 + f64Mant b : Nat) : Rat) * pow2Z ((f64Exp b : Int) - 1075)) := by
    unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have hulp : f64UlpRat b = pow2Z ((f64Exp b : Int) - 1075) := by
    unfold f64UlpRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  have huEq : u64 * ((2 ^ 52 : Nat) : Rat) = 1 / 2 := by
    unfold u64; rw [← pow2Z_nat_eq 52, ← pow2Z_add]
    exact pow2Z_neg_one
  have hpos := pow2Z_pos ((f64Exp b : Int) - 1075)
  constructor
  · intro hm0
    rw [hval, hmag, hulp, hm0, Nat.add_zero, ← Rat.mul_assoc, huEq, rat_half_mul]
  · intro hmne
    rw [hval, hmag, hulp]
    have hmlt := f64Mant_lt b
    have hgt52 : ((2 ^ 52 : Nat) : Rat) < ((2 ^ 52 + f64Mant b : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hmne))
    have h53 : 2 ^ 52 + f64Mant b < 2 ^ 53 := by
      have h := Nat.add_lt_add_left hmlt (2 ^ 52)
      rwa [show 2 ^ 52 + 2 ^ 52 = 2 ^ 53 by decide] at h
    have hlt53 : ((2 ^ 52 + f64Mant b : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr h53
    have hu53 : u64 * ((2 ^ 53 : Nat) : Rat) = 1 := by
      unfold u64; rw [← pow2Z_nat_eq 53, ← pow2Z_add]; exact pow2Z_zero
    have hlo1 := Rat.mul_lt_mul_of_pos_left hgt52 u64_pos; rw [huEq] at hlo1
    have hlo2 := Rat.mul_lt_mul_of_pos_right hlo1 hpos
    have hhi1 := Rat.mul_lt_mul_of_pos_left hlt53 u64_pos; rw [hu53] at hhi1
    have hhi2 := Rat.mul_lt_mul_of_pos_right hhi1 hpos
    rw [rat_half_mul, Rat.mul_assoc] at hlo2
    rw [Rat.one_mul, Rat.mul_assoc] at hhi2
    exact ⟨hlo2, hhi2⟩

private theorem f64Exp_gt_one_of_ge {b : BitVec 64} {e : Int} (he : -1000 ≤ e)
    (hge : pow2Z e ≤ f64ValRat b) : f64Sign b = false ∧ 1 < f64Exp b := by
  have hpos : 0 < f64ValRat b := rat_lt_of_lt_of_le (pow2Z_pos e) hge
  have hs : f64Sign b = false := by
    by_cases h : f64Sign b = true
    · exfalso; unfold f64ValRat at hpos; simp only [h, ↓reduceIte] at hpos
      exact Rat.not_le.mpr hpos (rat_neg_nonpos (f64MagRat_nonneg b))
    · exact Bool.eq_false_iff.mpr h
  refine ⟨hs, ?_⟩
  by_cases hgt : 1 < f64Exp b
  · exact hgt
  · exfalso
    have hexpLe : f64Exp b ≤ 1 := Nat.le_of_not_lt hgt
    have hmag : f64MagRat b ≤ pow2Z (-1021) := by
      unfold f64MagRat
      have hmlt := f64Mant_lt b
      by_cases h0 : f64Exp b = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        have h1 : (f64Mant b : Rat) ≤ pow2Z ((52 : Nat) : Int) := by
          rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hmlt)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-1074)))
        rw [← pow2Z_add] at h2
        exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
      · have he1 : f64Exp b = 1 := Nat.le_antisymm hexpLe (Nat.pos_of_ne_zero h0)
        have hne0 : (f64Exp b == 0) = false := beq_false_of_ne h0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        have h53 : 2 ^ 52 + f64Mant b ≤ 2 ^ 53 := by
          have h := Nat.add_le_add_left (Nat.le_of_lt hmlt) (2 ^ 52)
          rwa [show 2 ^ 52 + 2 ^ 52 = 2 ^ 53 by decide] at h
        have h1 : ((2 ^ 52 + f64Mant b : Nat) : Rat) ≤ pow2Z ((53 : Nat) : Int) := by
          rw [pow2Z_nat_eq 53]; exact Rat.natCast_le_natCast.mpr h53
        have h2 := Rat.mul_le_mul_of_nonneg_right h1
          (Rat.le_of_lt (pow2Z_pos ((f64Exp b : Int) - 1075)))
        rw [← pow2Z_add] at h2
        exact Rat.le_trans h2 (pow2Z_le_of_le (by rw [he1]; decide))
    have hval : f64ValRat b = f64MagRat b := by unfold f64ValRat; simp [hs]
    have hlt : pow2Z (-1021) < pow2Z e :=
      pow2Z_lt_of_lt_z (Int.lt_of_lt_of_le (by decide : (-1021 : Int) < -1000) he)
    exact Rat.not_le.mpr (rat_lt_of_le_of_lt (hval ▸ hmag) hlt) hge

private theorem f64NextDn_eq_sub1 {b : BitVec 64} (hs : f64Sign b = false)
    (hfin : f64IsFinite b = true) (hne0 : b ≠ 0#64) : f64NextDn b = b - 1#64 := by
  have hnan := isFloatNaN_of_f64IsFinite_true hfin
  rw [← ivNextDn_eq_f64NextDn b hnan]
  have hnotNan : ¬(0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64)) :=
    fun hl => by have := (f64IsNaN_iff b).mpr hl; rw [hnan] at this; cases this
  have hnotNinf : (b == 0xFFF0000000000000#64) = false :=
    beq_false_of_ne fun heq => by rw [heq] at hs; cases hs
  have hnotZ : ((b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false :=
    beq_false_of_ne fun heq => by
      have h1 := congrArg BitVec.toNat heq; rw [f64AbsBits_toNat] at h1
      have hlt63 := f64_nonneg_lt_2p63 hs hfin
      rw [Nat.mod_eq_of_lt hlt63] at h1; exact hne0 (BitVec.eq_of_toNat_eq h1)
  have hs0 : ((b &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
    by_cases hne : (b &&& 0x8000000000000000#64) ≠ 0#64
    · have := (f64Sign_iff_mask b).mpr hne; rw [this] at hs; cases hs
    · exact Classical.not_not.mp hne)
  unfold ivNextDn; simp [hnotNan, hnotNinf, hnotZ, hs0]

/-- Every finite binary64 `b` with `val(b) ≥ 2^-900` shrinks by at least `(1 - u64)` under
`ivNextDn`! -/
public theorem ivNextDn_normal_shrink {b : BitVec 64} (hfin : f64IsFinite b = true)
    (hge : pow2Z (-900) ≤ f64ValRat b) :
    f64ValRat (ivNextDn b) ≤ (1 - u64) * f64ValRat b := by
  have ⟨hs, hexp⟩ := f64Exp_gt_one_of_ge (by decide) hge
  have hne0 : b ≠ 0#64 := fun h => by
    subst h; rw [f64ValRat_zero] at hge
    exact Rat.not_le.mpr (pow2Z_pos (-900)) hge
  have hnan : isFloatNaN .d b = false := isFloatNaN_of_f64IsFinite_true hfin
  rw [ivNextDn_valRat_eq_f64NextDn b hnan, f64ValRat_nextDn_pos hs hfin hne0]
  have ⟨h0, h1⟩ := f64UlpRat_ge_of_normal hfin hs (Nat.le_of_lt hexp)
  rw [rat_sub_mul, Rat.one_mul]
  by_cases hm : f64Mant b = 0
  · simp only [hexp, hm, and_self, ↓reduceIte]; rw [h0 hm]; exact Rat.le_refl
  · simp only [hm, and_false, ↓reduceIte]
    exact rat_sub_le_l (f64ValRat b) (Rat.le_of_lt (h1 hm).2)

/-- Any finite binary64 `d` with `f64ValRat d < 1` satisfies `f64ValRat d ≤ 1 - u64`. -/
public theorem f64_lt_one_le_one_sub_u64 {d : BitVec 64} (_hfin : f64IsFinite d = true)
    (hlt : f64ValRat d < 1) : f64ValRat d ≤ 1 - u64 := by
  have hhalf : (1 / 2 : Rat) ≤ 1 - u64 := by
    have h := rat_sub_le_l (1 : Rat) u64_le_half_z
    have h12 : (1 : Rat) - 1 / 2 = 1 / 2 := rat_i_sub_f 1 1 2 1 2 (by decide) (by decide) rfl
    rwa [h12] at h
  by_cases hs : f64Sign d = true
  · have hle0 : f64ValRat d ≤ 0 := by
      unfold f64ValRat; simp only [hs, ↓reduceIte]; exact rat_neg_nonpos (f64MagRat_nonneg d)
    exact Rat.le_trans hle0 (Rat.le_trans (rat_div_nonneg (by decide) (by decide)) hhalf)
  · have hsf : f64Sign d = false := Bool.eq_false_iff.mpr hs
    have hval : f64ValRat d = f64MagRat d := by unfold f64ValRat; simp [hsf]
    have hexp : f64Exp d < 1023 := by
      by_cases hltE : f64Exp d < 1023
      · exact hltE
      · exfalso
        have hgeE : 1023 ≤ f64Exp d := Nat.le_of_not_lt hltE
        have hne0 : (f64Exp d == 0) = false :=
          beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hgeE))
        have h1 : 1 ≤ f64MagRat d := by
          unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          have hm1 : pow2Z ((52 : Nat) : Int) ≤ ((2 ^ 52 + f64Mant d : Nat) : Rat) := by
            rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
          have hp1 : pow2Z (-52) ≤ pow2Z ((f64Exp d : Int) - 1075) :=
            pow2Z_le_of_le (Int.sub_le_sub_right (Int.ofNat_le.mpr hgeE) 1075)
          have hmul := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos ((52 : Nat) : Int)))
            (Rat.le_of_lt (pow2Z_pos (-52))) hm1 hp1
          rw [← pow2Z_add] at hmul; exact pow2Z_zero ▸ hmul
        exact Rat.not_le.mpr (hval ▸ hlt) h1
    have hmlt := f64Mant_lt d
    rw [hval]
    by_cases h0 : f64Exp d = 0
    · have hle : f64MagRat d ≤ pow2Z (-1022) := by
        unfold f64MagRat; simp only [h0, beq_self_eq_true, ↓reduceIte]
        have h1 : (f64Mant d : Rat) ≤ pow2Z ((52 : Nat) : Int) := by
          rw [pow2Z_nat_eq 52]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hmlt)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-1074)))
        rw [← pow2Z_add] at h2; exact h2
      have h2 : pow2Z (-1022) ≤ 1 / 2 := by
        rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
      exact Rat.le_trans hle (Rat.le_trans h2 hhalf)
    · have hne0 : (f64Exp d == 0) = false := beq_false_of_ne h0
      unfold f64MagRat; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      have h53 : 2 ^ 52 + f64Mant d ≤ 2 ^ 53 - 1 := by
        have h := Nat.add_le_add_left (Nat.le_sub_one_of_lt hmlt) (2 ^ 52)
        exact Nat.le_trans h (by decide)
      have hmLe : ((2 ^ 52 + f64Mant d : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr h53
      have hp : pow2Z ((f64Exp d : Int) - 1075) ≤ pow2Z (-53) :=
        pow2Z_le_of_le (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.le_of_lt_succ hexp)) 1075)
      have h2 := rat_mul_le_mul_nn Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos _)) hmLe hp
      have hsub : ((2 ^ 53 - 1 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) - 1 := by
        have h1 := Rat.natCast_add (2 ^ 53 - 1) 1
        rw [Nat.sub_add_cancel (Nat.one_le_two_pow)] at h1
        exact (Rat.add_sub_cancel (a := ((2 ^ 53 - 1 : Nat) : Rat)) (b := 1)).symm.trans
          (congrArg (· - 1) h1.symm)
      have h53Eq : ((2 ^ 53 : Nat) : Rat) * pow2Z (-53) = 1 := by
        rw [← pow2Z_nat_eq 53, ← pow2Z_add]; exact pow2Z_zero
      unfold u64; rw [hsub, rat_sub_mul, h53Eq, Rat.one_mul] at h2; exact h2

private theorem bv64_sub1_toNat {b : BitVec 64} (hne0 : b ≠ 0#64) :
    (b - 1#64).toNat = b.toNat - 1 := by
  have hpos : 0 < b.toNat := Nat.pos_of_ne_zero fun h => hne0 (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toNat_sub]
  have h1 : (2 ^ 64 - 1 + b.toNat) = 2 ^ 64 + (b.toNat - 1) := by
    have hge : 1 ≤ b.toNat := hpos
    rw [← Nat.sub_add_comm (by decide : 1 ≤ 2 ^ 64), Nat.add_sub_assoc hge]
  change (2 ^ 64 - 1 + b.toNat) % 2 ^ 64 = b.toNat - 1
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)]

private theorem rat_mul_pos_of_pos_le {a b : Rat} (h1 : 0 < a) (h2 : a ≤ b) : 0 < b :=
  rat_lt_of_lt_of_le h1 h2

/-- Multiplying normal positive `a ≥ 2^-900` by `b ∈ [2^-10, 1 - u64]` via `f64_mul_lo`
(`ivNextDn (f64Mul a b)`) drops `a` by at least `(1 - 2 * u64)`! -/
public theorem f64Mul_ivNextDn_shrink {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (haLo : pow2Z (-900) ≤ f64ValRat a) (haHi : f64ValRat a ≤ pow2Z 900)
    (hbLo : pow2Z (-10) ≤ f64ValRat b) (hbHi : f64ValRat b ≤ 1 - u64) :
    let r := ivNextDn (f64Mul a b)
    f64IsFinite r = true ∧
    f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
      f64ValRat r ∧
    f64ValRat r ≤ f64ValRat a * f64ValRat b ∧
    f64ValRat r ≤ (1 - 2 * u64) * f64ValRat a := by
  have haPos : 0 < f64ValRat a := rat_mul_pos_of_pos_le (pow2Z_pos (-900)) haLo
  have hbPos : 0 < f64ValRat b := rat_mul_pos_of_pos_le (pow2Z_pos (-10)) hbLo
  have hbLe1 : f64ValRat b ≤ 1 :=
    Rat.le_trans hbHi (rat_sub_le_self (Rat.le_of_lt u64_pos))
  have habNN : 0 ≤ f64ValRat a * f64ValRat b :=
    Rat.mul_nonneg (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos)
  have habAbs900 : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 900 := by
    rw [rat_abs_of_nn habNN]
    have h1 := rat_mul_le_mul_nn (Rat.le_of_lt haPos) (Rat.le_of_lt hbPos) haHi hbLe1
    rwa [Rat.mul_one] at h1
  have habAbs : (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 :=
    Rat.le_trans habAbs900 (pow2Z_le_of_le (by decide))
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow ha hb
  have hpFin : f64IsFinite (f64Mul a b) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_z habAbs900 (by decide))
  have hdn := ivNextDn_of_nearest_bound (fmul_isNearestF64 ha hb hpFin)
    (fmul_mixedRnErr ha hb hpFin) habAbs
  refine ⟨hdn.1, hdn.2.1, hdn.2.2, ?_⟩
  have ⟨hsa, hexpa⟩ := f64Exp_gt_one_of_ge (by decide) haLo
  have hne0a : a ≠ 0#64 := fun h => by
    subst h; rw [f64ValRat_zero] at haLo
    exact Rat.not_le.mpr (pow2Z_pos (-900)) haLo
  have hdnA_err := ivNextDn_finite_and_err ha (by
    rw [rat_abs_of_nn (Rat.le_of_lt haPos)]
    exact Rat.le_trans haHi (pow2Z_le_of_le (by decide)))
  have hnanA := isFloatNaN_of_f64IsFinite_true ha
  have haDnFin : f64IsFinite (f64NextDn a) = true := by
    have := hdnA_err.1; rwa [f64IsFinite_ivNextDn a hnanA] at this
  have hdnGe901 : pow2Z (-901) ≤ f64ValRat (f64NextDn a) := by
    have h := hdnA_err.2.2
    rw [ivNextDn_valRat_eq_f64NextDn a hnanA, rat_abs_of_nn (Rat.le_of_lt haPos)] at h
    have heta : 2 * eta64 ≤ pow2Z (-902) := by
      unfold eta64; rw [← pow2Z_add_one (-1075)]; exact pow2Z_le_of_le (by decide)
    have h1 := Rat.mul_le_mul_of_nonneg_right two_u64_le_quarter (Rat.le_of_lt haPos)
    have h2 : (3 / 4 : Rat) * f64ValRat a ≤ f64ValRat a - 2 * u64 * f64ValRat a := by
      have hs := rat_sub_le_l (f64ValRat a) h1
      have h14 : (1 : Rat) - 1 / 4 = 3 / 4 := rat_i_sub_f 1 1 4 3 4 (by decide) (by decide) rfl
      rw [rat_sub_mul_self, h14] at hs; exact hs
    have h3 : (3 / 4 : Rat) * pow2Z (-900) ≤ (3 / 4 : Rat) * f64ValRat a :=
      Rat.mul_le_mul_of_nonneg_left haLo (rat_frac_nn 3 4 (by decide) (by decide))
    have h4 : pow2Z (-901) + pow2Z (-902) = (3 / 4 : Rat) * pow2Z (-900) := by
      have h34_2 : (3 / 4 : Rat) * 2 = 3 / 2 := rat_f_mul_i 3 4 2 3 2 (by decide) (by decide) rfl
      have h32_2 : (3 / 2 : Rat) * 2 = 3 := rat_f_mul_i_i 3 2 2 3 (by decide) rfl
      have h21 : (2 : Rat) + 1 = 3 := rat_nadd 2 1 3 rfl
      rw [show (-900 : Int) = (-901) + 1 by decide, pow2Z_add_one (-901),
        show (-901 : Int) = (-902) + 1 by decide, pow2Z_add_one (-902),
        ← Rat.mul_assoc, h34_2, ← Rat.mul_assoc, h32_2, rat_add_mul_self, h21]
    have h5 : pow2Z (-901) ≤ f64ValRat a - 2 * u64 * f64ValRat a - 2 * eta64 := by
      have hs := rat_sub_le_sub (Rat.le_trans h3 h2) heta
      rwa [← h4, Rat.add_sub_cancel] at hs
    have h6 : f64ValRat a - 2 * u64 * f64ValRat a - 2 * eta64 ≤ f64ValRat (f64NextDn a) := by
      have h' := rat_le_sub_of_sub_le h
      rwa [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
        ← Rat.sub_eq_add_neg] at h'
    exact Rat.le_trans h5 h6
  have ⟨hsDn, hexpDn⟩ := f64Exp_gt_one_of_ge (by decide) hdnGe901
  have hdnNe0 : f64NextDn a ≠ 0#64 := fun h => by
    rw [h, f64ValRat_zero] at hdnGe901
    exact Rat.not_le.mpr (pow2Z_pos (-901)) hdnGe901
  have hpLo : pow2Z (-911) ≤ f64ValRat (f64Mul a b) := by
    have hprod : pow2Z (-910) ≤ f64ValRat a * f64ValRat b := by
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-900)))
        (Rat.le_of_lt (pow2Z_pos (-10))) haLo hbLo
      rwa [← pow2Z_add] at hm
    have h1 := (rat_abs_le_iff.mp (fmul_mixedRnErr ha hb hpFin)).1
    rw [rat_abs_of_nn habNN] at h1
    have hmul := Rat.mul_le_mul_of_nonneg_right u64_le_quarter habNN
    have heta : eta64 ≤ pow2Z (-912) := by unfold eta64; exact pow2Z_le_of_le (by decide)
    have h2 : (3 / 4 : Rat) * (f64ValRat a * f64ValRat b) ≤
        f64ValRat a * f64ValRat b - u64 * (f64ValRat a * f64ValRat b) := by
      have hs := rat_sub_le_l (f64ValRat a * f64ValRat b) hmul
      have h14 : (1 : Rat) - 1 / 4 = 3 / 4 := rat_i_sub_f 1 1 4 3 4 (by decide) (by decide) rfl
      rw [rat_sub_mul_self, h14] at hs; exact hs
    have h3 : (3 / 4 : Rat) * pow2Z (-910) ≤ (3 / 4 : Rat) * (f64ValRat a * f64ValRat b) :=
      Rat.mul_le_mul_of_nonneg_left hprod (rat_frac_nn 3 4 (by decide) (by decide))
    have h4 : pow2Z (-911) + pow2Z (-912) = (3 / 4 : Rat) * pow2Z (-910) := by
      have h34_2 : (3 / 4 : Rat) * 2 = 3 / 2 := rat_f_mul_i 3 4 2 3 2 (by decide) (by decide) rfl
      have h32_2 : (3 / 2 : Rat) * 2 = 3 := rat_f_mul_i_i 3 2 2 3 (by decide) rfl
      have h21 : (2 : Rat) + 1 = 3 := rat_nadd 2 1 3 rfl
      rw [show (-910 : Int) = (-911) + 1 by decide, pow2Z_add_one (-911),
        show (-911 : Int) = (-912) + 1 by decide, pow2Z_add_one (-912),
        ← Rat.mul_assoc, h34_2, ← Rat.mul_assoc, h32_2, rat_add_mul_self, h21]
    have h5 : pow2Z (-911) ≤
        f64ValRat a * f64ValRat b - u64 * (f64ValRat a * f64ValRat b) - eta64 := by
      have hs := rat_sub_le_sub (Rat.le_trans h3 h2) heta
      rwa [← h4, Rat.add_sub_cancel] at hs
    have h6 : f64ValRat a * f64ValRat b - u64 * (f64ValRat a * f64ValRat b) - eta64 ≤
        f64ValRat (f64Mul a b) := by
      have h' := rat_add_le_r (f64ValRat a * f64ValRat b) h1
      rw [Rat.sub_add_cancel] at h'
      have he : -(u64 * (f64ValRat a * f64ValRat b) + eta64) + f64ValRat a * f64ValRat b =
          f64ValRat a * f64ValRat b - u64 * (f64ValRat a * f64ValRat b) - eta64 := by
        rw [Rat.add_comm, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
      rwa [he] at h'
    exact Rat.le_trans h5 h6
  have ⟨hsP, _⟩ := f64Exp_gt_one_of_ge (by decide) hpLo
  have hdnEqA : f64NextDn a = a - 1#64 := f64NextDn_eq_sub1 hsa ha hne0a
  have hmid : f64ValRat a * f64ValRat b ≤ (1 - u64) * f64ValRat a := by
    rw [Rat.mul_comm (1 - u64) (f64ValRat a)]
    exact Rat.mul_le_mul_of_nonneg_left hbHi (Rat.le_of_lt haPos)
  have hsubA : (f64NextDn a).toNat = a.toNat - 1 := hdnEqA ▸ bv64_sub1_toNat hne0a
  have hpLeDn : f64ValRat (f64Mul a b) ≤ f64ValRat (f64NextDn a) := by
    by_cases hle : f64ValRat (f64Mul a b) ≤ f64ValRat (f64NextDn a)
    · exact hle
    · exfalso
      have hpGtDn : f64ValRat (f64NextDn a) < f64ValRat (f64Mul a b) := Rat.not_le.mp hle
      have hpGeA : f64ValRat a ≤ f64ValRat (f64Mul a b) := by
        by_cases hge : f64ValRat a ≤ f64ValRat (f64Mul a b)
        · exact hge
        · exfalso
          have hltNat : (f64Mul a b).toNat < a.toNat := by
            by_cases h1 : (f64Mul a b).toNat < a.toNat
            · exact h1
            · exfalso
              exact hge (f64ValRat_mono_nonneg hsa hsP ha hpFin (Nat.le_of_not_lt h1))
          have hgtNat : (f64NextDn a).toNat < (f64Mul a b).toNat := by
            by_cases h1 : (f64NextDn a).toNat < (f64Mul a b).toNat
            · exact h1
            · exfalso
              exact hle (f64ValRat_mono_nonneg hsP hsDn hpFin haDnFin (Nat.le_of_not_lt h1))
          rw [hsubA] at hgtNat
          exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt hltNat) hgtNat)
      have hnear := (fmul_isNearestF64 ha hb hpFin).2 (f64NextDn a) haDnFin
      have hdn1 := f64ValRat_nextDn_pos hsa ha hne0a
      have ⟨h0a, h1a⟩ := f64UlpRat_ge_of_normal ha hsa (Nat.le_of_lt hexpa)
      have hmidLeA : f64ValRat a * f64ValRat b ≤ f64ValRat a := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hbLe1 (Rat.le_of_lt haPos)
        rwa [Rat.mul_one] at h1
      have hdiffP : 0 ≤ f64ValRat (f64Mul a b) - f64ValRat a * f64ValRat b :=
        rat_sub_nonneg (Rat.le_trans hmidLeA hpGeA)
      rw [rat_abs_of_nn hdiffP] at hnear
      by_cases hm : f64Mant a = 0
      · simp only [hexpa, hm, and_self, ↓reduceIte] at hdn1; rw [h0a hm] at hdn1
        have hmidLeDn : f64ValRat a * f64ValRat b ≤ f64ValRat (f64NextDn a) := by
          rw [hdn1]; rwa [rat_sub_mul, Rat.one_mul] at hmid
        have hdnDiffNN : 0 ≤ f64ValRat (f64NextDn a) - f64ValRat a * f64ValRat b :=
          rat_sub_nonneg hmidLeDn
        rw [rat_abs_of_nn hdnDiffNN] at hnear
        have h1 := rat_add_le_r (f64ValRat a * f64ValRat b) hnear
        rw [Rat.sub_add_cancel, Rat.sub_add_cancel] at h1
        exact hle h1
      · simp only [hm, and_false, ↓reduceIte] at hdn1
        have ⟨hgtHalf, _⟩ := h1a hm
        have hmidSub : f64ValRat a * f64ValRat b ≤ f64ValRat a - u64 * f64ValRat a := by
          rwa [rat_sub_mul, Rat.one_mul] at hmid
        have hltMid : f64ValRat a * f64ValRat b < f64ValRat a - f64UlpRat a / 2 := by
          have h1 := Rat.neg_lt_neg hgtHalf
          have h2 := Rat.add_lt_add_left (c := f64ValRat a).mpr h1
          rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h2
          exact rat_lt_of_le_of_lt hmidSub h2
        have huPos : 0 < f64UlpRat a := f64UlpRat_pos a
        have hdnDist : (f64ValRat (f64NextDn a) - f64ValRat a * f64ValRat b).abs <
            f64ValRat a - f64ValRat a * f64ValRat b := by
          rw [hdn1]
          by_cases hnn : 0 ≤ (f64ValRat a - f64UlpRat a) - f64ValRat a * f64ValRat b
          · rw [rat_abs_of_nn hnn]
            have h1 := Rat.add_lt_add_left (c := f64ValRat a - f64ValRat a * f64ValRat b).mpr
              (Rat.neg_lt_neg huPos)
            rw [Rat.neg_zero, Rat.add_zero] at h1
            have he : (f64ValRat a - f64UlpRat a) - f64ValRat a * f64ValRat b =
                (f64ValRat a - f64ValRat a * f64ValRat b) + -f64UlpRat a := by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, rat_add_right_comm]
            rwa [he]
          · rw [rat_abs_eq, ite_eq_right hnn, Rat.neg_sub, Rat.lt_iff_sub_pos]
            have he : (f64ValRat a - f64ValRat a * f64ValRat b) -
                (f64ValRat a * f64ValRat b - (f64ValRat a - f64UlpRat a)) =
                2 * (f64ValRat a - f64UlpRat a / 2 - f64ValRat a * f64ValRat b) := by
              rw [rat_mul_sub, rat_mul_sub,
                show (2 : Rat) * (f64UlpRat a / 2) = f64UlpRat a by
                  rw [← rat_half_mul, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul],
                rat_two_x (f64ValRat a), rat_two_x (f64ValRat a * f64ValRat b)]
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc,
                Rat.add_left_comm, Rat.add_comm]
            rw [he]
            exact rat_mul_pos (by decide) (rat_sub_pos hltMid)
        have hpDist : f64ValRat a - f64ValRat a * f64ValRat b ≤
            f64ValRat (f64Mul a b) - f64ValRat a * f64ValRat b :=
          rat_sub_le_r (f64ValRat a * f64ValRat b) hpGeA
        exact Rat.not_le.mpr (rat_lt_of_lt_of_le hdnDist hpDist) hnear
  have hdn2Fin : f64IsFinite (f64NextDn (f64NextDn a)) = true := by
    have h := (ivNextDn_finite_and_err haDnFin (by
      rw [rat_abs_of_nn (Rat.le_of_lt (rat_mul_pos_of_pos_le (pow2Z_pos (-901)) hdnGe901))]
      exact Rat.le_trans (Rat.le_of_lt (f64NextDn_lt_valRat ha haDnFin))
        (Rat.le_trans haHi (pow2Z_le_of_le (by decide))))).1
    rwa [f64IsFinite_ivNextDn _ (isFloatNaN_of_f64IsFinite_true haDnFin)] at h
  have hdn2Le : f64ValRat (ivNextDn (f64Mul a b)) ≤ f64ValRat (f64NextDn (f64NextDn a)) := by
    have hnanP := isFloatNaN_of_f64IsFinite_true hpFin
    rw [ivNextDn_valRat_eq_f64NextDn _ hnanP]
    have hleNat : (f64Mul a b).toNat ≤ (f64NextDn a).toNat := by
      by_cases h1 : (f64Mul a b).toNat ≤ (f64NextDn a).toNat
      · exact h1
      · exfalso
        exact Rat.not_le.mpr
          (f64ValRat_strictMono_nonneg hsDn hsP haDnFin hpFin (Nat.lt_of_not_le h1)) hpLeDn
    have hpNe0 : f64Mul a b ≠ 0#64 := fun h => by
      rw [h, f64ValRat_zero] at hpLo
      exact Rat.not_le.mpr (pow2Z_pos (-911)) hpLo
    have hdnPEq : f64NextDn (f64Mul a b) = f64Mul a b - 1#64 :=
      f64NextDn_eq_sub1 hsP hpFin hpNe0
    have hdn2Eq : f64NextDn (f64NextDn a) = f64NextDn a - 1#64 :=
      f64NextDn_eq_sub1 hsDn haDnFin hdnNe0
    have hsubP : (f64NextDn (f64Mul a b)).toNat = (f64Mul a b).toNat - 1 :=
      hdnPEq ▸ bv64_sub1_toNat hpNe0
    have hsubD : (f64NextDn (f64NextDn a)).toNat = (f64NextDn a).toNat - 1 :=
      hdn2Eq ▸ bv64_sub1_toNat hdnNe0
    have hsDnP : f64Sign (f64NextDn (f64Mul a b)) = false := by
      have hlt63 := f64_nonneg_lt_2p63 hsP hpFin
      exact Bool.eq_false_iff.mpr fun h => by
        rw [f64Sign_iff_ge, hsubP] at h
        exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt63)
    have hsDn2 : f64Sign (f64NextDn (f64NextDn a)) = false := by
      have hlt63 := f64_nonneg_lt_2p63 hsDn haDnFin
      exact Bool.eq_false_iff.mpr fun h => by
        rw [f64Sign_iff_ge, hsubD] at h
        exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt63)
    have hfinDnP : f64IsFinite (f64NextDn (f64Mul a b)) = true := by
      have := hdn.1; rwa [f64IsFinite_ivNextDn _ hnanP] at this
    exact f64ValRat_mono_nonneg hsDnP hsDn2 hfinDnP hdn2Fin
      (hsubP ▸ hsubD ▸ Nat.sub_le_sub_right hleNat 1)
  have hdn1 := f64ValRat_nextDn_pos hsa ha hne0a
  have hdn2 := f64ValRat_nextDn_pos hsDn haDnFin hdnNe0
  have ⟨h0a, h1a⟩ := f64UlpRat_ge_of_normal ha hsa (Nat.le_of_lt hexpa)
  have hdecA := f64_toNat_decomp a
  simp only [hsa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecA
  have hdecD := f64_toNat_decomp (f64NextDn a)
  simp only [hsDn, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecD
  have hmltD := f64Mant_lt (f64NextDn a); have hmltA := f64Mant_lt a
  have hdivMod : ∀ {x y : Nat}, y < 2 ^ 52 → (x * 2 ^ 52 + y) / 2 ^ 52 = x ∧
      (x * 2 ^ 52 + y) % 2 ^ 52 = y := fun {x y} hy => by
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos 52), Nat.div_eq_of_lt hy, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  refine Rat.le_trans hdn2Le ?_
  rw [rat_sub_mul, Rat.one_mul]
  by_cases hm0 : f64Mant a = 0
  · have hsumD : (f64NextDn a).toNat = (f64Exp a - 1) * 2 ^ 52 + (2 ^ 52 - 1) := by
      rw [hsubA, hdecA, hm0, Nat.add_zero]
      have he1 : f64Exp a = (f64Exp a - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hexpa)).symm
      conv => lhs; rw [he1]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc (by decide : 1 ≤ 2 ^ 52)]
    have hdmD := hdivMod (x := f64Exp (f64NextDn a)) hmltD
    have hdmR := hdivMod (x := f64Exp a - 1) (y := 2 ^ 52 - 1) (by decide)
    have hEqExp : f64Exp (f64NextDn a) = f64Exp a - 1 := by
      rw [← hdmD.1, ← hdecD, hsumD, hdmR.1]
    have hEqMant : f64Mant (f64NextDn a) = 2 ^ 52 - 1 := by
      rw [← hdmD.2, ← hdecD, hsumD, hdmR.2]
    have hmDne : f64Mant (f64NextDn a) ≠ 0 := by rw [hEqMant]; decide
    have hulpD : f64UlpRat (f64NextDn a) = f64UlpRat a / 2 := by
      unfold f64UlpRat
      have h1 : (f64Exp (f64NextDn a) == 0) = false :=
        beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_lt hexpDn)))
      have h2 : (f64Exp a == 0) = false :=
        beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_lt hexpa)))
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [hEqExp]
      have he : ((f64Exp a : Int) - 1075) = ((f64Exp a - 1 : Nat) : Int) - 1075 + 1 := by
        have hc : (f64Exp a : Int) = ((f64Exp a - 1 : Nat) : Int) + 1 := by
          have h0 := congrArg (fun n : Nat => (n : Int)) (Nat.sub_add_cancel (Nat.le_of_lt hexpa))
          rw [Int.natCast_add] at h0; exact h0.symm
        rw [hc, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
          Int.add_comm (1 : Int) (-1075), ← Int.add_assoc]
      rw [he, pow2Z_add_one, rat_mul_div_cancel_l (by decide : (2 : Rat) ≠ 0)]
    simp only [hexpa, hm0, and_self, ↓reduceIte] at hdn1
    simp only [hmDne, and_false, ↓reduceIte] at hdn2
    rw [hdn2, hdn1, hulpD, h0a hm0]
    have hl : f64ValRat a - u64 * f64ValRat a - u64 * f64ValRat a =
        f64ValRat a - 2 * u64 * f64ValRat a := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        ← Rat.neg_add, ← rat_two_x, Rat.mul_assoc]
    rw [hl]; exact Rat.le_refl
  · have hsumD : (f64NextDn a).toNat = f64Exp a * 2 ^ 52 + (f64Mant a - 1) := by
      rw [hsubA, hdecA, Nat.add_sub_assoc (Nat.pos_of_ne_zero hm0)]
    have hdmD := hdivMod (x := f64Exp (f64NextDn a)) hmltD
    have hdmR := hdivMod (x := f64Exp a) (y := f64Mant a - 1)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmltA)
    have hEqExp : f64Exp (f64NextDn a) = f64Exp a := by
      rw [← hdmD.1, ← hdecD, hsumD, hdmR.1]
    have hEqMant : f64Mant (f64NextDn a) = f64Mant a - 1 := by
      rw [← hdmD.2, ← hdecD, hsumD, hdmR.2]
    have hulpD : f64UlpRat (f64NextDn a) = f64UlpRat a := by unfold f64UlpRat; rw [hEqExp]
    simp only [hm0, and_false, ↓reduceIte] at hdn1
    have hltU := (h1a hm0).2; have hposU := f64UlpRat_pos a
    by_cases hmD0 : f64Mant (f64NextDn a) = 0
    · simp only [hexpDn, hmD0, and_self, ↓reduceIte] at hdn2
      rw [hdn2, hdn1, hulpD]
      have h132 : (1 : Rat) + 1 / 2 = 3 / 2 := rat_i_add_f 1 1 2 3 2 (by decide) (by decide) rfl
      have hdn2Sub : f64ValRat a - f64UlpRat a - f64UlpRat a / 2 =
          f64ValRat a - (3 / 2) * f64UlpRat a := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
          ← Rat.neg_add, ← rat_half_mul, rat_self_add_mul, h132]
      rw [hdn2Sub]
      have hma1 : f64Mant a = 1 := by
        have h1 : f64Mant a - 1 = 0 := hEqMant ▸ hmD0
        have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        rw [h1, Nat.zero_add] at this; exact this.symm
      have hvalA : f64ValRat a = (((2 ^ 52 + 1 : Nat) : Rat) * f64UlpRat a) := by
        have hval : f64ValRat a = f64MagRat a := by unfold f64ValRat; simp [hsa]
        rw [hval]; unfold f64MagRat f64UlpRat
        have hne : (f64Exp a == 0) = false :=
          beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_lt hexpa)))
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hma1]
      have h2u : 2 * u64 * ((2 ^ 52 + 1 : Nat) : Rat) ≤ 3 / 2 := by
        have h1 : ((2 ^ 52 + 1 : Nat) : Rat) = ((2 ^ 52 : Nat) : Rat) + 1 := Rat.natCast_add _ _
        have h52 : u64 * ((2 ^ 52 : Nat) : Rat) = 1 / 2 := by
          unfold u64; rw [← pow2Z_nat_eq 52, ← pow2Z_add]; exact pow2Z_neg_one
        rw [h1, Rat.mul_add, Rat.mul_one, Rat.mul_assoc, h52, rat_two_mul_half]
        have h14 : (1 : Rat) + 1 / 4 = 5 / 4 := rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl
        exact Rat.le_trans (rat_add_le_l 1 two_u64_le_quarter)
          (h14 ▸ rat_fle 5 4 3 2 (by decide) (by decide) (by decide))
      have hm := Rat.mul_le_mul_of_nonneg_right h2u (Rat.le_of_lt hposU)
      have h2ua : 2 * u64 * f64ValRat a ≤ (3 / 2) * f64UlpRat a := by
        rwa [hvalA, ← Rat.mul_assoc]
      exact rat_sub_le_l (f64ValRat a) h2ua
    · simp only [hmD0, and_false, ↓reduceIte] at hdn2
      rw [hdn2, hdn1, hulpD]
      have h2u : 2 * u64 * f64ValRat a ≤ f64UlpRat a + f64UlpRat a := by
        rw [Rat.mul_assoc, rat_two_x]
        exact rat_add_le_add (Rat.le_of_lt hltU) (Rat.le_of_lt hltU)
      have hl : f64ValRat a - f64UlpRat a - f64UlpRat a =
          f64ValRat a - (f64UlpRat a + f64UlpRat a) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.neg_add]
      rw [hl]; exact rat_sub_le_l (f64ValRat a) h2u

/-- Tighter `ivNextUp (f64Sqrt x)` bound: `(1 + 5 * u64) * B + 8 * eta64`! -/
public theorem ivNextUp_sqrt_5u {x : BitVec 64}
    (hx : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x) (hxBd : f64ValRat x ≤ pow2Z 900)
    (hsFin : f64IsFinite (f64Sqrt x) = true) :
    let r := ivNextUp (f64Sqrt x)
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
    (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64) := by
  have hbase := ivNextUp_sqrt_bound hx hxNN hxBd hsFin
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun B hB hBsq => ?_⟩
  obtain ⟨hsNN, hdnSq, _⟩ := sqrt_bracket_rat hx hxNN hsFin
  have hsNotNan : isFloatNaN .d (f64Sqrt x) = false := isFloatNaN_of_f64IsFinite_true hsFin
  have hsAbs1000 : (f64ValRat (f64Sqrt x)).abs ≤ pow2Z 1000 := by
    rw [rat_abs_of_nn hsNN]
    have hB450 : f64ValRat x ≤ ratSq (pow2Z 450) := by unfold ratSq; rw [← pow2Z_add]; exact hxBd
    have hb := hbase.2.2.2 (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB450
    have hlt := f64ValRat_lt_nextUp hsFin (by
      have h1 := hbase.1; rwa [f64IsFinite_ivNextUp _ hsNotNan] at h1)
    rw [← ivNextUp_valRat_eq_f64NextUp _ hsNotNan] at hlt
    have hu8 : 1 + 8 * u64 ≤ 2 := by
      have h1 : 8 * u64 = pow2Z (-50) := by
        unfold u64
        rw [show (8 : Rat) = ((2 ^ 3 : Nat) : Rat) by decide, rat_two_pow_mul_pow2Z]; rfl
      have h2 : 8 * u64 ≤ 1 := by
        rw [h1, ← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
      have h12 : (1 : Rat) + 1 = 2 := rat_nadd 1 1 2 rfl
      exact h12 ▸ rat_add_le_l 1 h2
    have h1 := Rat.mul_le_mul_of_nonneg_right hu8 (Rat.le_of_lt (pow2Z_pos 450))
    have h2 : 8 * eta64 ≤ pow2Z 450 := by
      unfold eta64; rw [show (8 : Rat) = ((2 ^ 3 : Nat) : Rat) by decide, rat_two_pow_mul_pow2Z]
      exact pow2Z_le_of_le (by decide)
    have h3 : 2 * pow2Z 450 + pow2Z 450 ≤ pow2Z 1000 := by
      have h21 : (2 : Rat) + 1 = 3 := rat_nadd 2 1 3 rfl
      have hsum : 2 * pow2Z 450 + pow2Z 450 = 3 * pow2Z 450 := by
        rw [rat_add_mul_self, h21]
      rw [hsum]
      refine Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (by decide : (3 : Rat) ≤ 4) (Rat.le_of_lt (pow2Z_pos 450)))
        ?_
      rw [show (4 : Rat) = ((2 ^ 2 : Nat) : Rat) by decide, rat_two_pow_mul_pow2Z]
      exact pow2Z_le_of_le (by decide)
    exact Rat.le_trans (Rat.le_of_lt hlt) (Rat.le_trans hb (Rat.le_trans (rat_add_le_add h1 h2) h3))
  have hdnFin : f64IsFinite (f64NextDn (f64Sqrt x)) = true := by
    have h := (ivNextDn_finite_and_err hsFin hsAbs1000).1
    rwa [f64IsFinite_ivNextDn _ hsNotNan] at h
  have hdnStep := f64ValRat_sub_nextDn_le hsFin hdnFin
  rw [rat_abs_of_nn hsNN] at hdnStep
  have hdnLeB : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B := by
    by_cases hdnNN : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x))
    · have hsq := hdnSq hdnFin hdnNN
      by_cases hle : f64ValRat (f64NextDn (f64Sqrt x)) ≤ B
      · exact hle
      · exfalso
        have hgt : B < f64ValRat (f64NextDn (f64Sqrt x)) := Rat.not_le.mp hle
        have hsqLt : ratSq B < ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
          unfold ratSq
          have hpos := rat_mul_pos (rat_sub_pos hgt)
            (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt hB hgt) (rat_le_add_nonneg hB))
          have he : f64ValRat (f64NextDn (f64Sqrt x)) * f64ValRat (f64NextDn (f64Sqrt x)) -
              B * B = (f64ValRat (f64NextDn (f64Sqrt x)) - B) *
                (f64ValRat (f64NextDn (f64Sqrt x)) + B) := by
            rw [rat_sub_mul, Rat.mul_add, Rat.mul_add,
              Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc,
              Rat.add_assoc (f64ValRat (f64NextDn (f64Sqrt x)) * _),
              Rat.mul_comm B (f64ValRat (f64NextDn (f64Sqrt x))),
              Rat.add_neg_cancel, Rat.add_zero]
          exact (Rat.lt_iff_sub_pos _ _).mpr (he ▸ hpos)
        exact Rat.not_le.mpr (rat_lt_of_le_of_lt hBsq hsqLt) hsq
    · exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp hdnNN)) hB
  have h1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ B + 2 * eta64 := by
    rw [rat_sub_mul, Rat.one_mul]
    have ha := rat_add_le_add hdnStep hdnLeB
    have hsub : f64ValRat (f64Sqrt x) - f64ValRat (f64NextDn (f64Sqrt x)) +
        f64ValRat (f64NextDn (f64Sqrt x)) = f64ValRat (f64Sqrt x) := Rat.sub_add_cancel
    rw [hsub] at ha
    have hr := rat_sub_le_r (2 * u64 * f64ValRat (f64Sqrt x)) ha
    have he : 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 + B -
        2 * u64 * f64ValRat (f64Sqrt x) = B + 2 * eta64 := by
      rw [Rat.add_comm (2 * u64 * f64ValRat (f64Sqrt x)), Rat.add_assoc,
        Rat.add_comm (2 * u64 * f64ValRat (f64Sqrt x)), ← Rat.add_assoc, Rat.add_sub_cancel,
        Rat.add_comm]
    rwa [he] at hr
  have huSmall : 16 * u64 ≤ (1 : Rat) / 8 := by
    unfold u64; rw [show (16 : Rat) = ((2 ^ 4 : Nat) : Rat) by decide, rat_two_pow_mul_pow2Z]
    rw [show (1 : Rat) / 8 = pow2Z (-3) from by
      rw [show (8 : Rat) = ((2 ^ 3 : Nat) : Rat) by decide]; exact rat_pow2Z_neg_pow 3 (by decide)]
    exact pow2Z_le_of_le (by decide)
  have h5uLeHalf : 5 * u64 ≤ 1 / 2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by decide : (5 : Rat) ≤ 16) (Rat.le_of_lt u64_pos)
    exact Rat.le_trans h1
      (Rat.le_trans huSmall (rat_fle 1 8 1 2 (by decide) (by decide) (by decide)))
  have hdenPos : 0 < 1 - 2 * u64 :=
    rat_lt_of_lt_of_le (rat_frac_pos 3 4 (by decide) (by decide))
      (by have h := rat_sub_le_l (1 : Rat) two_u64_le_quarter
          have h14 : (1 : Rat) - 1 / 4 = 3 / 4 := rat_i_sub_f 1 1 4 3 4 (by decide) (by decide) rfl
          rwa [h14] at h)
  have hinv : 1 / (1 - 2 * u64) ≤ 1 + (5 / 2) * u64 := by
    rw [rat_div_le_iff hdenPos]
    have hsq := Rat.mul_le_mul_of_nonneg_right h5uLeHalf (Rat.le_of_lt u64_pos)
    have h52_2 : (5 / 2 : Rat) * 2 = 5 := rat_f_mul_i_i 5 2 2 5 (by decide) rfl
    have hm2_52 : (-2 : Rat) + 5 / 2 = 1 / 2 :=
      rat_i_add_f (-2) 5 2 1 2 (by decide) (by decide) rfl
    have hexp : (1 + (5 / 2) * u64) * (1 - 2 * u64) =
        1 + ((1 / 2 : Rat) * u64 - 5 * u64 * u64) := by
      have h52u : (5 / 2 : Rat) * u64 * (2 * u64) = 5 * u64 * u64 := by
        rw [Rat.mul_assoc (5 / 2 : Rat) u64, Rat.mul_comm u64 (2 * u64),
          ← Rat.mul_assoc (5 / 2 : Rat), ← Rat.mul_assoc (5 / 2 : Rat), h52_2]
      rw [Rat.add_mul, rat_mul_sub, rat_mul_sub, Rat.one_mul, Rat.one_mul, Rat.mul_one, h52u]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
        ← Rat.add_assoc (-(2 * u64))]
      have hc : -(2 * u64) + (5 / 2 : Rat) * u64 = (1 / 2 : Rat) * u64 := by
        rw [← Rat.neg_mul, ← Rat.add_mul, hm2_52]
      rw [hc]
    rw [hexp]; exact rat_le_add_nonneg (rat_sub_nonneg hsq)
  have hsLe : f64ValRat (f64Sqrt x) ≤ (1 + (5 / 2) * u64) * B + 3 * eta64 := by
    have hdiv := rat_div_le_div_of_nonneg_right h1 hdenPos
    rw [rat_mul_div_cancel_l (rat_ne_of_gt hdenPos)] at hdiv
    have hB2eNN : 0 ≤ B + 2 * eta64 :=
      Rat.add_nonneg hB (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
    have hmul := Rat.mul_le_mul_of_nonneg_left hinv hB2eNN
    rw [rat_mul_one_div, Rat.mul_comm (B + 2 * eta64), Rat.mul_add] at hmul
    have h52Le : 1 + (5 / 2) * u64 ≤ 3 / 2 := by
      have h := Rat.mul_le_mul_of_nonneg_right
        (rat_frac_le_int 5 2 5 (by decide) (by decide)) (Rat.le_of_lt u64_pos)
      have h132 : (1 : Rat) + 1 / 2 = 3 / 2 := rat_i_add_f 1 1 2 3 2 (by decide) (by decide) rfl
      exact h132 ▸ rat_add_le_l 1 (Rat.le_trans h h5uLeHalf)
    have h32_2 : (3 / 2 : Rat) * 2 = 3 := rat_f_mul_i_i 3 2 2 3 (by decide) rfl
    have he : (1 + (5 / 2) * u64) * (2 * eta64) ≤ 3 * eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right h52Le
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt eta64_pos))
      have h' : (3 / 2 : Rat) * (2 * eta64) = 3 * eta64 := by rw [← Rat.mul_assoc, h32_2]
      rwa [h'] at h
    exact Rat.le_trans hdiv (Rat.le_trans hmul (rat_add_le_l _ he))
  have hup := ivNextUp_finite_and_err hsFin hsAbs1000
  rw [rat_abs_of_nn hsNN] at hup
  have h12uNN : 0 ≤ 1 + 2 * u64 :=
    Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
  have h12uLe2 : 1 + 2 * u64 ≤ 2 := by
    have h12 : (1 : Rat) + 1 = 2 := rat_nadd 1 1 2 rfl
    have h141 : (1 / 4 : Rat) ≤ 1 := rat_frac_le_int 1 4 1 (by decide) (by decide)
    have h := rat_add_le_l 1 (Rat.le_trans two_u64_le_quarter h141)
    rwa [h12] at h
  have hprod : (1 + 2 * u64) * (1 + (5 / 2) * u64) ≤ 1 + 5 * u64 := by
    have hsq := Rat.mul_le_mul_of_nonneg_right h5uLeHalf (Rat.le_of_lt u64_pos)
    have h2_52 : (2 : Rat) * (5 / 2) = 5 := rat_i_mul_f_i 2 5 2 5 (by decide) rfl
    have h52_2 : (5 / 2 : Rat) + 2 = 9 / 2 := rat_f_add_i 5 2 2 9 2 (by decide) (by decide) rfl
    have h92_12 : (9 / 2 : Rat) + 1 / 2 = 5 := rat_f_add_f_i 9 2 1 2 5 (by decide) (by decide) rfl
    have h25u : (2 * u64) * ((5 / 2 : Rat) * u64) = 5 * u64 * u64 := by
      rw [Rat.mul_assoc 2 u64, rat_mul_left_comm u64 (5 / 2 : Rat) u64,
        ← Rat.mul_assoc 2 (5 / 2 : Rat), h2_52, ← Rat.mul_assoc 5 u64 u64]
    have hexp : (1 + 2 * u64) * (1 + (5 / 2) * u64) =
        1 + ((9 / 2 : Rat) * u64 + 5 * u64 * u64) := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.one_mul, Rat.mul_one, h25u,
        Rat.add_assoc, ← Rat.add_assoc ((5 / 2 : Rat) * u64), ← Rat.add_mul, h52_2]
    rw [hexp]
    have h9 : (9 / 2 : Rat) * u64 + 5 * u64 * u64 ≤ 5 * u64 := by
      have h := rat_add_le_l ((9 / 2 : Rat) * u64) hsq
      have hr : (9 / 2 : Rat) * u64 + (1 / 2 : Rat) * u64 = 5 * u64 := by
        rw [← Rat.add_mul, h92_12]
      rwa [hr] at h
    exact rat_add_le_l 1 h9
  have hmB := Rat.mul_le_mul_of_nonneg_right hprod hB
  have hmE : (1 + 2 * u64) * (3 * eta64) + 2 * eta64 ≤ 8 * eta64 := by
    have h := Rat.mul_le_mul_of_nonneg_right h12uLe2
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 3) (Rat.le_of_lt eta64_pos))
    have h23 : (2 : Rat) * 3 = 6 := rat_nmul 2 3 6 rfl
    have h62 : (6 : Rat) + 2 = 8 := rat_nadd 6 2 8 rfl
    have hr : (2 : Rat) * (3 * eta64) = 6 * eta64 := by rw [← Rat.mul_assoc, h23]
    rw [hr] at h
    have h2 := rat_add_le_r (2 * eta64) h
    rwa [← Rat.add_mul, h62] at h2
  have hmS := Rat.mul_le_mul_of_nonneg_left hsLe h12uNN
  rw [Rat.mul_add, ← Rat.mul_assoc] at hmS
  have hupLe : f64ValRat (ivNextUp (f64Sqrt x)) ≤
      (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
    have h' := rat_le_add_of_sub_le hup.2.2
    have hr : 2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64 + f64ValRat (f64Sqrt x) =
        (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
      rw [rat_add_right_comm, Rat.add_comm (2 * u64 * f64ValRat (f64Sqrt x)), rat_self_add_mul]
    rwa [hr] at h'
  exact Rat.le_trans hupLe (Rat.le_trans (rat_add_le_r (2 * eta64) hmS)
    (by rw [Rat.add_assoc]; exact rat_add_le_add hmB hmE))

/-! ## 2. Uniform `Tier2DualGapRegime` Nonnegativity & `pow2Z` No-Overflow Kit (`<= std3`) -/

private theorem pow2Z_cmul_le {c x : Rat} {k : Nat} {a b : Int}
    (hc : 0 ≤ c) (hck : c ≤ ((2 ^ k : Nat) : Rat)) (hx : x ≤ pow2Z a)
    (hab : (k : Int) + a ≤ b) : c * x ≤ pow2Z b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hx hc
  have h2 := Rat.mul_le_mul_of_nonneg_right hck (Rat.le_of_lt (pow2Z_pos a))
  rw [rat_two_pow_mul_pow2Z] at h2
  exact Rat.le_trans h1 (Rat.le_trans h2 (pow2Z_le_of_le hab))

public theorem t2_pow2_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.boxReg.M_r ≤ pow2Z 221 ∧
    T2.boxReg.M_rHat ≤ pow2Z 222 ∧
    T2.boxReg.M_dual_v ≤ pow2Z 342 ∧
    T2.boxReg.δ_dual_v ≤ pow2Z 316 ∧
    0 ≤ T2.M_u ∧ T2.M_u ≤ pow2Z 345 ∧
    0 ≤ T2.M_w_v ∧ T2.M_w_v ≤ pow2Z 347 ∧
    0 ≤ T2.δ_w_v ∧ T2.δ_w_v ≤ pow2Z 317 ∧
    0 ≤ T2.M_blk_reg ∧ T2.M_blk_reg ≤ pow2Z 362 ∧
    0 ≤ T2.M_reg_t2 ∧ T2.M_reg_t2 ≤ pow2Z 363 ∧
    0 ≤ T2.M_h1 ∧ T2.M_h1 ≤ pow2Z 740 ∧
    0 ≤ T2.M_conj_t2 ∧ T2.M_conj_t2 ≤ pow2Z 762 := by
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hMX := T2.R.hNoOverflow.1; have hMy := T2.R.hNoOverflow.2.1
  have hMβ := T2.R.hNoOverflow.2.2.1; have hMlam := T2.R.hNoOverflow.2.2.2.1
  have hMρ := T2.R.hNoOverflow.2.2.2.2.1; have hMw := T2.R.hNoOverflow.2.2.2.2.2.1
  have hwMin := T2.R.hNoOverflow.2.2.2.2.2.2.2.1
  have hMX0 := T2.R.hMX; have hMy0 := T2.R.hMy; have hMβ0 := T2.R.hMβ
  have hMlam0 := T2.R.hMlam; have hMρ0 := T2.R.hMρ; have hMw0 := T2.R.hMw
  have hMr221 : T2.boxReg.M_r ≤ pow2Z 221 := by
    unfold BwenBoxRegime.M_r
    have h1 := pow2Z_mul_le_z hMX0 hMβ0 hMX hMβ (by decide : (100 : Int) + 100 ≤ 200)
    have h2 := pow2Z_mul_le_z Rat.natCast_nonneg (Rat.mul_nonneg hMX0 hMβ0) hp20 h1
      (by decide : (20 : Int) + 200 ≤ 220)
    change T2.R.M_y + (P.p : Rat) * T2.R.M_X * T2.R.M_β ≤ pow2Z 221
    rw [Rat.mul_assoc]
    exact pow2Z_sum_le_z (k := 220) hMy h2 (by decide) (by decide) (by decide)
  have hMrHat222 : T2.boxReg.M_rHat ≤ pow2Z 222 := by
    unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax
    have hp12 : 12 * (P.p : Rat) ≤ pow2Z 24 :=
      pow2Z_cmul_le (k := 4) (by decide) (by decide) hp20 (by decide)
    have h1 : 12 * (P.p : Rat) * u64 * T2.boxReg.M_r ≤ pow2Z 220 := by
      have hp12nn : 0 ≤ 12 * (P.p : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
      have hu := pow2Z_mul_le_z (c := -29) hp12nn (Rat.le_of_lt u64_pos) hp12 u64_le_pow2Z_z
        (by decide)
      exact pow2Z_mul_le_z (Rat.mul_nonneg hp12nn (Rat.le_of_lt u64_pos))
        T2.boxReg.M_r_nonneg hu hMr221 (by decide)
    have h2 : 6 * (P.p : Rat) * eta64 ≤ pow2Z 220 := by
      have hp6 : 6 * (P.p : Rat) ≤ pow2Z 24 :=
        pow2Z_cmul_le (k := 4) (by decide) (by decide) hp20 (by decide)
      exact pow2Z_mul_le_z (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (Rat.le_of_lt eta64_pos) hp6 eta64_le_pow2Z_z (by decide)
    have h12 := pow2Z_sum_le_z (k := 220) (c := 221) h1 h2 (by decide) (by decide) (by decide)
    exact pow2Z_sum_le_z (k := 221) (c := 222) hMr221 h12 (by decide) (by decide) (by decide)
  have hMdv342 : T2.boxReg.M_dual_v ≤ pow2Z 342 := by
    unfold BwenBoxRegime.M_dual_v
    have h1 := pow2Z_mul_le_z (c := 120) Rat.natCast_nonneg hMX0 hn20 hMX (by decide)
    exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg hMX0) T2.boxReg.M_rHat_nonneg
      h1 hMrHat222 (by decide)
  have hδdv316 : T2.boxReg.δ_dual_v ≤ pow2Z 316 := by
    unfold BwenBoxRegime.δ_dual_v
    have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
      pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (by decide)
    have h64n2 : 64 * (P.n : Rat) * (P.n : Rat) ≤ pow2Z 46 := by
      rw [Rat.mul_assoc]; exact pow2Z_cmul_le (k := 6) (by decide) (by decide) hn2 (by decide)
    have h64n2nn : 0 ≤ 64 * (P.n : Rat) * (P.n : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg
    have h64n2u : 64 * (P.n : Rat) * (P.n : Rat) * u64 ≤ pow2Z (-7) :=
      pow2Z_mul_le_z h64n2nn (Rat.le_of_lt u64_pos) h64n2 u64_le_pow2Z_z (by decide)
    have h64n2unn : 0 ≤ 64 * (P.n : Rat) * (P.n : Rat) * u64 :=
      Rat.mul_nonneg h64n2nn (Rat.le_of_lt u64_pos)
    have ht1 : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.boxReg.M_X * T2.boxReg.M_rHat ≤
        pow2Z 315 := by
      have hXr := pow2Z_mul_le_z (c := 322) hMX0 T2.boxReg.M_rHat_nonneg hMX hMrHat222 (by decide)
      have h := pow2Z_mul_le_z (c := 315) h64n2unn (Rat.mul_nonneg hMX0 T2.boxReg.M_rHat_nonneg)
        h64n2u hXr (by decide)
      change 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤ pow2Z 315
      rwa [Rat.mul_assoc (64 * (P.n : Rat) * (P.n : Rat) * u64)]
    have ht2 : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.boxReg.M_X + T2.boxReg.M_rHat + 1) *
        pow2Z (-537) ≤ pow2Z 314 := by
      have h128 : 128 * (P.n : Rat) * (P.n : Rat) * u64 ≤ pow2Z (-6) := by
        have h := pow2Z_two_mul_le_z h64n2u (by decide : (-7 : Int) + 1 ≤ -6)
        have he : 2 * (64 * (P.n : Rat) * (P.n : Rat) * u64) =
            128 * (P.n : Rat) * (P.n : Rat) * u64 := by
          have h264 : (2 : Rat) * 64 = 128 := rat_nmul 2 64 128 rfl
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, h264]
        rwa [he] at h
      have h128nn : 0 ≤ 128 * (P.n : Rat) * (P.n : Rat) * u64 :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
          Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
      have hs : T2.boxReg.M_X + T2.boxReg.M_rHat + 1 ≤ pow2Z 224 := by
        have h1 : (1 : Rat) ≤ pow2Z 223 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
        have hs0 := pow2Z_sum_le_z (k := 222) (c := 223) hMX hMrHat222
          (by decide) (by decide) (by decide)
        exact pow2Z_sum_le_z (k := 223) (c := 224) hs0 h1 (by decide) (by decide) (by decide)
      have hsnn : 0 ≤ T2.boxReg.M_X + T2.boxReg.M_rHat + 1 :=
        Rat.add_nonneg (Rat.add_nonneg hMX0 T2.boxReg.M_rHat_nonneg) (by decide)
      have hm1 := pow2Z_mul_le_z (c := 218) h128nn hsnn h128 hs (by decide)
      exact pow2Z_mul_le_z (Rat.mul_nonneg h128nn hsnn) (Rat.le_of_lt (pow2Z_pos (-537)))
        hm1 Rat.le_refl (by decide)
    have ht3 : 64 * (P.n : Rat) * eta64 ≤ pow2Z 314 := by
      have h1 : 64 * (P.n : Rat) ≤ pow2Z 26 :=
        pow2Z_cmul_le (k := 6) (by decide) (by decide) hn20 (by decide)
      exact pow2Z_mul_le_z (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (Rat.le_of_lt eta64_pos) h1 eta64_le_pow2Z_z (by decide)
    have ht23 := pow2Z_sum_le_z (k := 314) (c := 315) ht2 ht3 (by decide) (by decide) (by decide)
    have hsum := pow2Z_sum_le_z (k := 315) (c := 316) ht1 ht23 (by decide) (by decide) (by decide)
    rwa [← Rat.add_assoc] at hsum
  have hMu0 : 0 ≤ T2.M_u := by
    unfold Tier2DualGapRegime.M_u
    exact Rat.mul_nonneg (by decide)
      (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hMw0) hMβ0) hMw0)
        T2.boxReg.M_dual_v_nonneg) (by decide))
  have hMu345 : T2.M_u ≤ pow2Z 345 := by
    unfold Tier2DualGapRegime.M_u
    have hpw : (P.p : Rat) * T2.R.M_w * T2.R.M_β ≤ pow2Z 220 := by
      have h1 := pow2Z_mul_le_z (c := 120) Rat.natCast_nonneg hMw0 hp20 hMw (by decide)
      exact pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg hMw0) hMβ0 h1 hMβ (by decide)
    have h1 : (1 : Rat) ≤ pow2Z 343 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
    have hs1 := pow2Z_sum_le_z (k := 220) (c := 221) hpw hMw (by decide) (by decide) (by decide)
    have hs2 := pow2Z_sum_le_z (k := 342) (c := 343) hs1 hMdv342 (by decide) (by decide) (by decide)
    have hs3 := pow2Z_sum_le_z (k := 343) (c := 344) hs2 h1 (by decide) (by decide) (by decide)
    exact pow2Z_two_mul_le_z hs3 (by decide)
  have hMwv0 : 0 ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v
    exact Rat.add_nonneg (Rat.add_nonneg T2.boxReg.M_dual_v_nonneg hMu0) (by decide)
  have hMwv347 : T2.M_w_v ≤ pow2Z 347 := by
    unfold Tier2DualGapRegime.M_w_v
    have h1 : (1 : Rat) ≤ pow2Z 346 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
    have h0 := pow2Z_sum_le_z (k := 345) (c := 346) hMdv342 hMu345
      (by decide) (by decide) (by decide)
    exact pow2Z_sum_le_z (k := 346) (c := 347) h0 h1 (by decide) (by decide) (by decide)
  have hδwv0 : 0 ≤ T2.δ_w_v := by
    unfold Tier2DualGapRegime.δ_w_v
    exact Rat.add_nonneg (Rat.add_nonneg T2.boxReg.δ_dual_v_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)) hMwv0))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  have hδwv317 : T2.δ_w_v ≤ pow2Z 317 := by
    unfold Tier2DualGapRegime.δ_w_v
    have h8u : 8 * u64 ≤ pow2Z (-50) :=
      pow2Z_cmul_le (k := 3) (by decide) (by decide) u64_le_pow2Z_z (by decide)
    have ht2 := pow2Z_mul_le_z (c := 297) (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
      hMwv0 h8u hMwv347 (by decide)
    have ht3 : 8 * eta64 ≤ pow2Z 297 :=
      pow2Z_cmul_le (k := 3) (by decide) (by decide) eta64_le_pow2Z_z (by decide)
    have ht23 := pow2Z_sum_le_z (k := 297) (c := 298) ht2 ht3 (by decide) (by decide) (by decide)
    have hsum := pow2Z_sum_le_z (k := 316) (c := 317) hδdv316 ht23
      (by decide) (by decide) (by decide)
    rwa [← Rat.add_assoc] at hsum
  have hpβNN : 0 ≤ (P.p : Rat) * T2.R.M_β := Rat.mul_nonneg Rat.natCast_nonneg hMβ0
  have hMwHalf0 : 0 ≤ T2.R.M_w / 2 := rat_div_two_nonneg hMw0
  have ht12nn : 0 ≤ (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) +
      T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) :=
    Rat.add_nonneg (Rat.mul_nonneg hMwHalf0 (ratSq_nonneg _))
      (Rat.mul_nonneg hMw0 (Rat.add_nonneg hpβNN (by decide)))
  have hMblk0 : 0 ≤ T2.M_blk_reg := Rat.mul_nonneg Rat.natCast_nonneg ht12nn
  have hMblk362 : T2.M_blk_reg ≤ pow2Z 362 := by
    unfold Tier2DualGapRegime.M_blk_reg
    have hpβ : (P.p : Rat) * T2.R.M_β ≤ pow2Z 120 :=
      pow2Z_mul_le_z Rat.natCast_nonneg hMβ0 hp20 hMβ (by decide)
    have hpβ2 : ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 240 := by
      unfold ratSq; exact pow2Z_mul_le_z hpβNN hpβNN hpβ hpβ (by decide)
    have ht1 : (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 340 :=
      pow2Z_mul_le_z hMwHalf0 (ratSq_nonneg _)
        (Rat.le_trans (rat_div_two_le_self hMw0) hMw) hpβ2 (by decide)
    have h1 : (1 : Rat) ≤ pow2Z 120 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
    have hpβ1 := pow2Z_sum_le_z (k := 120) (c := 121) hpβ h1 (by decide) (by decide) (by decide)
    have ht2 : T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) ≤ pow2Z 340 :=
      pow2Z_mul_le_z hMw0 (Rat.add_nonneg hpβNN (by decide)) hMw hpβ1 (by decide)
    have ht12 := pow2Z_sum_le_z (k := 340) (c := 341) ht1 ht2 (by decide) (by decide) (by decide)
    exact pow2Z_mul_le_z Rat.natCast_nonneg ht12nn hp20 ht12 (by decide)
  have hMreg0 : 0 ≤ T2.M_reg_t2 := Rat.add_nonneg T2.boxReg.M_reg_nonneg hMblk0
  have hMreg363 : T2.M_reg_t2 ≤ pow2Z 363 := by
    unfold Tier2DualGapRegime.M_reg_t2
    have hbr : T2.boxReg.M_reg ≤ pow2Z 362 := by
      unfold BwenBoxRegime.M_reg
      have h1 := pow2Z_mul_le_z (c := 200) hMlam0 hMβ0 hMlam hMβ (by decide)
      have hb2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
        unfold ratSq; exact pow2Z_mul_le_z hMβ0 hMβ0 hMβ hMβ (by decide)
      have h2 := pow2Z_mul_le_z (c := 300) hMρ0 (ratSq_nonneg _) hMρ hb2 (by decide)
      have h12 := pow2Z_sum_le_z (k := 300) (c := 301) h1 h2 (by decide) (by decide) (by decide)
      have h12nn := Rat.add_nonneg (Rat.mul_nonneg hMlam0 hMβ0)
        (Rat.mul_nonneg hMρ0 (ratSq_nonneg T2.R.M_β))
      exact pow2Z_mul_le_z Rat.natCast_nonneg h12nn hp20 h12 (by decide)
    exact pow2Z_sum_le_z (k := 362) (c := 363) hbr hMblk362 (by decide) (by decide) (by decide)
  have h2wPos : 0 < 2 * T2.R.wMin := rat_mul_pos (by decide) T2.R.hwMinPos
  have hMh10 : 0 ≤ T2.M_h1 := rat_div_nonneg (ratSq_nonneg _) h2wPos
  have hMh1_740 : T2.M_h1 ≤ pow2Z 740 := by
    unfold Tier2DualGapRegime.M_h1
    have hu2 : ratSq T2.M_u ≤ pow2Z 690 := by
      unfold ratSq; exact pow2Z_mul_le_z hMu0 hMu0 hMu345 hMu345 (by decide)
    have hden : pow2Z (-50) ≤ 2 * T2.R.wMin := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2)
        (Rat.le_of_lt T2.R.hwMinPos)
      rw [Rat.one_mul] at h1; exact Rat.le_trans hwMin h1
    rw [rat_div_le_iff h2wPos]
    have hmul := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt (pow2Z_pos 740))
    rw [← pow2Z_add] at hmul; exact Rat.le_trans hu2 hmul
  have hTermNN : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hMβ0 (Rat.add_nonneg hMwv0 hMlam0))
      (Rat.mul_nonneg hMρ0 (ratSq_nonneg T2.R.M_β))) hMh10
  have hMconj0 : 0 ≤ T2.M_conj_t2 :=
    Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hTermNN) (by decide)
  have hMconj762 : T2.M_conj_t2 ≤ pow2Z 762 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have h1 := pow2Z_mul_le_z (c := 448) hMβ0 (Rat.add_nonneg hMwv0 hMlam0) hMβ
      (pow2Z_sum_le_z (k := 347) (c := 348) hMwv347 hMlam (by decide) (by decide) (by decide))
      (by decide)
    have hb2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
      unfold ratSq; exact pow2Z_mul_le_z hMβ0 hMβ0 hMβ hMβ (by decide)
    have h2 := pow2Z_mul_le_z (c := 300) hMρ0 (ratSq_nonneg _) hMρ hb2 (by decide)
    have h12 := pow2Z_sum_le_z (k := 448) (c := 449) h1 h2 (by decide) (by decide) (by decide)
    have hsum := pow2Z_sum_le_z (k := 740) (c := 741) h12 hMh1_740
      (by decide) (by decide) (by decide)
    have hpSum := pow2Z_mul_le_z (c := 761) Rat.natCast_nonneg hTermNN hp20 hsum (by decide)
    have h1p : (1 : Rat) ≤ pow2Z 761 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
    exact pow2Z_sum_le_z (k := 761) hpSum h1p (by decide) (by decide) (by decide)
  exact ⟨hMr221, hMrHat222, hMdv342, hδdv316, hMu0, hMu345, hMwv0, hMwv347,
    hδwv0, hδwv317, hMblk0, hMblk362, hMreg0, hMreg363, hMh10, hMh1_740, hMconj0, hMconj762⟩

/-! ## 3. Active-SGL 6-Try Projection Arithmetic (`g1 - g0 ≤ 4`, `<= std3`) -/

private theorem rat_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; rw [Rat.mul_assoc, rat_mul_left_comm b a b, ← Rat.mul_assoc]

private theorem rat_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; exact rat_neg_mul_neg a a

private theorem rat_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, ← Rat.add_assoc,
    Rat.add_assoc (a * a), Rat.mul_assoc 2 a b, rat_two_x]

/-- For an active `GROUP_SGL` block of size `m ≤ 4` (`usq_hi ≤ (1 + 19*u64) * s^2 * b2 + 64*eta64`),
if `scale * ‖β_g‖₂ ≤ (1 - 14.9*u64) * gw` (which holds after 6 tries!), then `f64_sqrt_hi(usq_hi) ≤
gw`! -/
public theorem sgl_active_unorm_le_gw_after_6 {gw sc b2 usq unorm : Rat}
    (hgwLo : pow2Z (-50) ≤ gw) (_hsc0 : 0 ≤ sc) (_hb20 : 0 ≤ b2)
    (hscUb : ratSq sc * b2 ≤ ratSq ((1 - (149 / 10) * u64) * gw))
    (husqUb : usq ≤ (1 + 19 * u64) * (ratSq sc * b2) + 64 * eta64)
    (hunormUb : ∀ B : Rat, 0 ≤ B → usq ≤ ratSq B → unorm ≤ (1 + 5 * u64) * B + 8 * eta64) :
    unorm ≤ gw := by
  have hgwPos : 0 < gw := rat_mul_pos_of_pos_le (pow2Z_pos (-50)) hgwLo
  have h64u : 64 * u64 ≤ (1 : Rat) / 100 := by
    have h1 : 64 * u64 ≤ pow2Z (-7) :=
      pow2Z_cmul_le (k := 6) (by decide) (by decide) u64_le_pow2Z_z (by decide)
    have h2 : pow2Z (-7) ≤ 1 / 100 := by
      rw [show (-7 : Int) = -((7 : Nat) : Int) by decide, ← rat_pow2Z_neg_pow 7 (by decide)]
      exact rat_fle 1 128 1 100 (by decide) (by decide) (by decide)
    exact Rat.le_trans h1 h2
  have huGwDiv8 : pow2Z (-106) ≤ u64 * gw / 8 := by
    have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53))) (Rat.le_of_lt (pow2Z_pos (-50)))
      (Rat.le_refl : pow2Z (-53) ≤ u64) hgwLo
    rw [← pow2Z_add] at hm
    have hm' : pow2Z (-103) ≤ u64 * gw := hm
    have hdiv : pow2Z (-103) / 8 = pow2Z (-106) := by
      rw [show (-103 : Int) = ((3 : Nat) : Int) + (-106) by decide, ← rat_two_pow_mul_pow2Z,
        show ((2 ^ 3 : Nat) : Rat) = 8 by decide, rat_mul_div_cancel_l (by decide : (8 : Rat) ≠ 0)]
    have h8 := rat_div_le_div_of_nonneg_right hm' (by decide : (0 : Rat) < 8)
    rwa [hdiv] at h8
  have hetaSmall : 64 * eta64 ≤ ratSq (u64 * gw / 8) := by
    have hsq : pow2Z (-212) ≤ ratSq (u64 * gw / 8) := by
      unfold ratSq
      have hm := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-106)))
        (Rat.le_of_lt (pow2Z_pos (-106))) huGwDiv8 huGwDiv8
      rwa [← pow2Z_add] at hm
    have h64e : 64 * eta64 ≤ pow2Z (-212) :=
      pow2Z_cmul_le (k := 6) (by decide) (by decide) eta64_le_pow2Z_z (by decide)
    exact Rat.le_trans h64e hsq
  let B0 : Rat := (1 - (149 / 10) * u64) * gw
  have h149 : (149 / 10 : Rat) * u64 ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right
      (rat_frac_le_int 149 10 64 (by decide) (by decide)) (Rat.le_of_lt u64_pos)
    exact Rat.le_trans h (Rat.le_trans h64u (rat_frac_le_int 1 100 1 (by decide) (by decide)))
  have hB0nn : 0 ≤ B0 := Rat.mul_nonneg (rat_sub_nonneg h149) (Rat.le_of_lt hgwPos)
  let B : Rat := (1 + (19 / 2) * u64) * B0 + u64 * gw / 8
  have h192nn : 0 ≤ 1 + (19 / 2) * u64 :=
    Rat.add_nonneg (by decide)
      (Rat.mul_nonneg (rat_frac_nn 19 2 (by decide) (by decide)) (Rat.le_of_lt u64_pos))
  have hgw8nn : 0 ≤ u64 * gw / 8 :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt hgwPos)) (by decide)
  have hBnn : 0 ≤ B := Rat.add_nonneg (Rat.mul_nonneg h192nn hB0nn) hgw8nn
  have husqB : usq ≤ ratSq B := by
    have h19nn : 0 ≤ 1 + 19 * u64 :=
      Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))
    have h1 := Rat.mul_le_mul_of_nonneg_left hscUb h19nn
    have h2 : 1 + 19 * u64 ≤ ratSq (1 + (19 / 2) * u64) := by
      have h2_19 : (2 : Rat) * (19 / 2) = 19 := rat_i_mul_f_i 2 19 2 19 (by decide) rfl
      rw [rat_sq_add, show ratSq 1 = 1 from Rat.mul_one 1, Rat.mul_one, ← Rat.mul_assoc, h2_19]
      exact rat_le_add_nonneg (ratSq_nonneg _)
    have h3 : (1 + 19 * u64) * ratSq B0 ≤ ratSq ((1 + (19 / 2) * u64) * B0) := by
      rw [rat_sq_mul (1 + (19 / 2) * u64) B0]
      exact Rat.mul_le_mul_of_nonneg_right h2 (ratSq_nonneg B0)
    have h4 : ratSq ((1 + (19 / 2) * u64) * B0) + ratSq (u64 * gw / 8) ≤ ratSq B := by
      dsimp only [B]; rw [rat_sq_add]
      have hcross : 0 ≤ 2 * ((1 + (19 / 2) * u64) * B0) * (u64 * gw / 8) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h192nn hB0nn)) hgw8nn
      exact rat_add_le_r _ (rat_le_add_nonneg hcross)
    exact Rat.le_trans husqUb
      (Rat.le_trans (rat_add_le_add (Rat.le_trans h1 h3) hetaSmall) h4)
  have hun := hunormUb B hBnn husqB
  have h8e : 8 * eta64 ≤ u64 * gw / 8 :=
    Rat.le_trans (pow2Z_cmul_le (k := 3) (by decide) (by decide) eta64_le_pow2Z_z (by decide))
      huGwDiv8
  have hcoeff : (1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
      u64 / 8 ≤ 1 := by
    have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
    have hu2NN : 0 ≤ u64 * u64 := Rat.mul_nonneg huNN huNN
    have hu3NN : 0 ≤ u64 * u64 * u64 := Rat.mul_nonneg hu2NN huNN
    have hmul : (1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
        u64 / 8 =
        1 - ((3 / 20) * u64 + (6717 / 40) * (u64 * u64) + (2831 / 4) * (u64 * u64 * u64)) := by
      have ha : (1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8 =
          1 + ((-211 : Rat) / 40) * u64 + ((-2831 : Rat) / 20) * (u64 * u64) := by
        have h19_149 : (19 / 2 : Rat) * (149 / 10) = 2831 / 20 :=
          rat_fmul 19 2 149 10 2831 20 (by decide) (by decide) (by decide) rfl
        have hsum1 : -(149 / 10 : Rat) + 19 / 2 + 1 / 8 = (-211 : Rat) / 40 := by
          rw [rat_neg_div]
          have hs1 : ((-149 : Rat) / 10) + 19 / 2 = (-54 : Rat) / 10 :=
            rat_fadd (-149) 10 19 2 (-54) 10 (by decide) (by decide) (by decide) rfl
          rw [hs1]
          exact rat_fadd (-54) 10 1 8 (-211) 40 (by decide) (by decide) (by decide) rfl
        have hprod19 : (19 / 2 : Rat) * u64 * ((149 / 10 : Rat) * u64) =
            (2831 / 20 : Rat) * (u64 * u64) := by
          rw [Rat.mul_assoc (19 / 2 : Rat) u64, rat_mul_left_comm u64 (149 / 10 : Rat) u64,
            ← Rat.mul_assoc (19 / 2 : Rat) (149 / 10 : Rat), h19_149]
        have hu8 : u64 / 8 = (1 / 8 : Rat) * u64 := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
        rw [Rat.add_mul, rat_mul_sub, rat_mul_sub, Rat.one_mul, Rat.one_mul, Rat.mul_one, hprod19,
          hu8, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.neg_mul, ← Rat.neg_mul]
        simp only [Rat.add_assoc]
        rw [Rat.add_comm (-(2831 / 20 : Rat) * (u64 * u64)) ((1 / 8 : Rat) * u64),
          ← Rat.add_assoc ((19 / 2 : Rat) * u64), ← Rat.add_assoc (-(149 / 10 : Rat) * u64),
          ← Rat.add_assoc (-(149 / 10 : Rat) * u64),
          ← Rat.add_mul, ← Rat.add_mul, hsum1, rat_neg_div]
      have h5_211 : (5 : Rat) * ((-211 : Rat) / 40) = (-211 : Rat) / 8 :=
        rat_i_mul_f 5 (-211) 40 (-211) 8 (by decide) (by decide) rfl
      have h5_2831 : (5 : Rat) * ((-2831 : Rat) / 20) = (-2831 : Rat) / 4 :=
        rat_i_mul_f 5 (-2831) 20 (-2831) 4 (by decide) (by decide) rfl
      have hsumA : ((-211 : Rat) / 40) + 5 + 1 / 8 = -(3 / 20 : Rat) := by
        have hs1 : ((-211 : Rat) / 40) + 5 = (-11 : Rat) / 40 :=
          rat_f_add_i (-211) 40 5 (-11) 40 (by decide) (by decide) rfl
        rw [hs1, rat_neg_div]
        exact rat_fadd (-11) 40 1 8 (-3) 20 (by decide) (by decide) (by decide) rfl
      have hsumB : ((-2831 : Rat) / 20) + ((-211 : Rat) / 8) = -(6717 / 40 : Rat) := by
        rw [rat_neg_div]
        exact rat_fadd (-2831) 20 (-211) 8 (-6717) 40 (by decide) (by decide) (by decide) rfl
      have hre : ∀ a1 a2 a3 b1 b2 c1 : Rat,
          ((1 + a1 + b1) + (a2 + b2 + c1)) + a3 =
            1 + ((a1 + a2 + a3) + ((b1 + b2) + c1)) := fun a1 a2 a3 b1 b2 c1 => by
        rw [Rat.add_assoc 1 a1 b1, Rat.add_assoc (1 + (a1 + b1)), Rat.add_assoc 1 (a1 + b1)]
        congr 1
        rw [Rat.add_assoc a1 b1, Rat.add_assoc a2 b2 c1, Rat.add_assoc a2 (b2 + c1) a3,
          Rat.add_left_comm b1 a2 ((b2 + c1) + a3), ← Rat.add_assoc a1 a2,
          Rat.add_comm (b2 + c1) a3, Rat.add_left_comm b1 a3 (b2 + c1),
          ← Rat.add_assoc (a1 + a2) a3, ← Rat.add_assoc b1 b2 c1]
      have hu8 : u64 / 8 = (1 / 8 : Rat) * u64 := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rw [ha, Rat.add_mul, Rat.one_mul, Rat.mul_add, Rat.mul_add, Rat.mul_one,
        show (5 * u64) * (((-211 : Rat) / 40) * u64) = ((-211 : Rat) / 8) * (u64 * u64) by
          rw [Rat.mul_assoc 5 u64, rat_mul_left_comm u64 ((-211 : Rat) / 40) u64,
            ← Rat.mul_assoc 5 ((-211 : Rat) / 40), h5_211],
        show (5 * u64) * (((-2831 : Rat) / 20) * (u64 * u64)) =
            ((-2831 : Rat) / 4) * (u64 * u64 * u64) by
          rw [Rat.mul_assoc 5 u64, rat_mul_left_comm u64 ((-2831 : Rat) / 20) (u64 * u64),
            ← Rat.mul_assoc 5 ((-2831 : Rat) / 20), h5_2831, ← Rat.mul_assoc u64 u64 u64],
        hu8]
      rw [hre, ← Rat.add_mul, ← Rat.add_mul, hsumA, ← Rat.add_mul, hsumB, ← rat_neg_div,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.add_assoc, Rat.neg_mul, Rat.neg_mul,
        Rat.neg_mul]
    rw [hmul]
    exact rat_sub_le_self (Rat.add_nonneg
      (Rat.add_nonneg (Rat.mul_nonneg (rat_frac_nn 3 20 (by decide) (by decide)) huNN)
        (Rat.mul_nonneg (rat_frac_nn 6717 40 (by decide) (by decide)) hu2NN))
      (Rat.mul_nonneg (rat_frac_nn 2831 4 (by decide) (by decide)) hu3NN))
  have hlin : (1 + 5 * u64) * B + u64 * gw / 8 =
      ((1 + 5 * u64) * ((1 + (19 / 2) * u64) * (1 - (149 / 10) * u64) + u64 / 8) +
        u64 / 8) * gw := by
    dsimp only [B, B0]
    have hdiv8 : u64 * gw / 8 = (u64 / 8) * gw := by
      rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]
    rw [hdiv8, ← Rat.mul_assoc (1 + (19 / 2) * u64), ← Rat.add_mul, ← Rat.mul_assoc (1 + 5 * u64),
      ← Rat.add_mul]
  have hfin := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt hgwPos)
  rw [Rat.one_mul, ← hlin] at hfin
  exact Rat.le_trans hun (Rat.le_trans (rat_add_le_l _ h8e) hfin)

/-- 5 consecutive `(1 - 3 * u64)` shrinks satisfy `(1 - 3 * u64)^5 ≤ 1 - (149 / 10) * u64`! -/
public theorem shrink5_le_149_10 :
    ratPow (1 - 3 * u64) 5 ≤ 1 - (149 / 10) * u64 := by
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu2NN : 0 ≤ u64 * u64 := Rat.mul_nonneg huNN huNN
  have h3NN : 0 ≤ u64 * u64 * u64 := Rat.mul_nonneg hu2NN huNN
  have hu2 : 1000 * (u64 * u64) ≤ (1 / 10 : Rat) * u64 := by
    have h1 : 10000 * u64 ≤ 1 := by
      have h : (10000 : Rat) * u64 ≤ pow2Z 0 :=
        pow2Z_cmul_le (c := 10000) (k := 14) (by decide) (by decide) u64_le_pow2Z_z (by decide)
      rwa [pow2Z_zero] at h
    have hm := Rat.mul_le_mul_of_nonneg_right h1 huNN
    have h010 : (0 : Rat) ≤ 1 / 10 := rat_frac_nn 1 10 (by decide) (by decide)
    have hm' := Rat.mul_le_mul_of_nonneg_left hm h010
    have h10 : (1 / 10 : Rat) * 10000 = 1000 := rat_f_mul_i_i 1 10 10000 1000 (by decide) rfl
    rw [Rat.one_mul, ← Rat.mul_assoc, ← Rat.mul_assoc, h10, Rat.mul_assoc 1000] at hm'
    exact hm'
  have huLe1 : u64 ≤ 1 :=
    Rat.le_trans u64_le_half_z (rat_frac_le_int 1 2 1 (by decide) (by decide))
  have hu3Le : u64 * u64 * u64 ≤ u64 * u64 := by
    have h := Rat.mul_le_mul_of_nonneg_left huLe1 hu2NN; rwa [Rat.mul_one] at h
  have hu4Le : u64 * u64 * u64 * u64 ≤ u64 * u64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hu3Le huNN
    exact Rat.le_trans h1 hu3Le
  have hu5NN : 0 ≤ u64 * u64 * u64 * u64 * u64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hu2NN huNN) huNN) huNN
  have hexp : ratPow (1 - 3 * u64) 5 =
      1 - 15 * u64 + 90 * (u64 * u64) + 405 * (u64 * u64 * u64 * u64) -
        (270 * (u64 * u64 * u64) + 243 * (u64 * u64 * u64 * u64 * u64)) := by
    have hmul : ∀ c : Rat, ∀ x : Rat, (1 - 3 * u64) * (c * x) = c * x - (3 * c) * (x * u64) := by
      intro c x
      rw [rat_sub_mul, Rat.one_mul, Rat.mul_assoc 3 u64, rat_mul_left_comm u64 c x,
        ← Rat.mul_assoc 3 c, Rat.mul_comm u64 x]
    have h2 : ratPow (1 - 3 * u64) 2 = 1 - 6 * u64 + 9 * (u64 * u64) := by
      simp only [ratPow, Rat.mul_one]
      have hm33 : (3 : Rat) * 3 = 9 := rat_nmul 3 3 9 rfl
      have ha33 : (3 : Rat) + 3 = 6 := rat_nadd 3 3 6 rfl
      rw [rat_sub_mul, Rat.one_mul, rat_mul_sub, Rat.mul_one, Rat.mul_assoc 3 u64,
        rat_mul_left_comm u64 3 u64, ← Rat.mul_assoc 3 3, hm33,
        Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_assoc 1, ← Rat.neg_add, ← Rat.add_mul,
        ha33, ← Rat.sub_eq_add_neg]
    have h3 : ratPow (1 - 3 * u64) 3 =
        1 - 9 * u64 + 27 * (u64 * u64) - 27 * (u64 * u64 * u64) := by
      change (1 - 3 * u64) * ratPow (1 - 3 * u64) 2 = _
      have hm36 : (3 : Rat) * 6 = 18 := rat_nmul 3 6 18 rfl
      have hm39 : (3 : Rat) * 9 = 27 := rat_nmul 3 9 27 rfl
      have ha36 : (3 : Rat) + 6 = 9 := rat_nadd 3 6 9 rfl
      have ha189 : (18 : Rat) + 9 = 27 := rat_nadd 18 9 27 rfl
      rw [h2, Rat.mul_add, rat_mul_sub, Rat.mul_one, hmul 6 u64, hmul 9 (u64 * u64), hm36, hm39]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
      rw [← Rat.add_assoc (-(3 * u64)), ← Rat.neg_add, ← Rat.add_mul, ha36,
        ← Rat.add_assoc (18 * (u64 * u64)), ← Rat.add_mul, ha189]
    have h4 : ratPow (1 - 3 * u64) 4 =
        1 - 12 * u64 + 54 * (u64 * u64) - 108 * (u64 * u64 * u64) +
          81 * (u64 * u64 * u64 * u64) := by
      change (1 - 3 * u64) * ratPow (1 - 3 * u64) 3 = _
      have hm39 : (3 : Rat) * 9 = 27 := rat_nmul 3 9 27 rfl
      have hm327 : (3 : Rat) * 27 = 81 := rat_nmul 3 27 81 rfl
      have ha39 : (3 : Rat) + 9 = 12 := rat_nadd 3 9 12 rfl
      have ha27 : (27 : Rat) + 27 = 54 := rat_nadd 27 27 54 rfl
      have ha81 : (81 : Rat) + 27 = 108 := rat_nadd 81 27 108 rfl
      rw [h3, rat_mul_sub, Rat.mul_add, rat_mul_sub, Rat.mul_one,
        hmul 9 u64, hmul 27 (u64 * u64), hmul 27 (u64 * u64 * u64), hm39, hm327]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
      rw [← Rat.add_assoc (-(3 * u64)), ← Rat.neg_add, ← Rat.add_mul, ha39,
        ← Rat.add_assoc (27 * (u64 * u64)), ← Rat.add_mul, ha27,
        ← Rat.add_assoc (-(81 * (u64 * u64 * u64))), ← Rat.neg_add, ← Rat.add_mul, ha81]
    change (1 - 3 * u64) * ratPow (1 - 3 * u64) 4 = _
    have hm312 : (3 : Rat) * 12 = 36 := rat_nmul 3 12 36 rfl
    have hm354 : (3 : Rat) * 54 = 162 := rat_nmul 3 54 162 rfl
    have hm3108 : (3 : Rat) * 108 = 324 := rat_nmul 3 108 324 rfl
    have hm381 : (3 : Rat) * 81 = 243 := rat_nmul 3 81 243 rfl
    have ha312 : (3 : Rat) + 12 = 15 := rat_nadd 3 12 15 rfl
    have ha3654 : (36 : Rat) + 54 = 90 := rat_nadd 36 54 90 rfl
    have ha162 : (162 : Rat) + 108 = 270 := rat_nadd 162 108 270 rfl
    have ha324 : (324 : Rat) + 81 = 405 := rat_nadd 324 81 405 rfl
    rw [h4, Rat.mul_add, rat_mul_sub, Rat.mul_add, rat_mul_sub, Rat.mul_one,
      hmul 12 u64, hmul 54 (u64 * u64), hmul 108 (u64 * u64 * u64),
      hmul 81 (u64 * u64 * u64 * u64), hm312, hm354, hm3108, hm381]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
    rw [← Rat.add_assoc (-(3 * u64)), ← Rat.neg_add, ← Rat.add_mul, ha312,
      ← Rat.add_assoc (36 * (u64 * u64)), ← Rat.add_mul, ha3654,
      ← Rat.add_assoc (-(162 * (u64 * u64 * u64))), ← Rat.neg_add, ← Rat.add_mul, ha162,
      Rat.add_left_comm (-(270 * (u64 * u64 * u64))) (324 * (u64 * u64 * u64 * u64)),
      Rat.add_left_comm (-(270 * (u64 * u64 * u64))) (81 * (u64 * u64 * u64 * u64)),
      ← Rat.add_assoc (324 * (u64 * u64 * u64 * u64)), ← Rat.add_mul, ha324]
  rw [hexp]
  have hdrop := rat_sub_le_self (a := 1 - 15 * u64 + 90 * (u64 * u64) +
    405 * (u64 * u64 * u64 * u64))
    (Rat.add_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 270) h3NN)
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 243) hu5NN))
  have hposTerms : 90 * (u64 * u64) + 405 * (u64 * u64 * u64 * u64) ≤ (1 / 10 : Rat) * u64 := by
    have h4 := Rat.mul_le_mul_of_nonneg_left hu4Le (by decide : (0 : Rat) ≤ 405)
    have hsum := rat_add_le_l (90 * (u64 * u64)) h4
    have ha90 : (90 : Rat) + 405 = 495 := rat_nadd 90 405 495 rfl
    rw [← Rat.add_mul, ha90] at hsum
    have h495 := Rat.mul_le_mul_of_nonneg_right (by decide : (495 : Rat) ≤ 1000) hu2NN
    exact Rat.le_trans hsum (Rat.le_trans h495 hu2)
  have hstep := rat_add_le_l (1 - 15 * u64) hposTerms
  have h15_10 : (-15 : Rat) + 1 / 10 = -(149 / 10 : Rat) := by
    rw [rat_neg_div]; exact rat_i_add_f (-15) 1 10 (-149) 10 (by decide) (by decide) rfl
  have hgoal : 1 - 15 * u64 + (1 / 10 : Rat) * u64 = 1 - (149 / 10) * u64 := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.neg_mul, ← Rat.add_mul,
      h15_10, Rat.neg_mul]
  rw [← Rat.add_assoc] at hstep
  exact Rat.le_trans hdrop (hgoal ▸ hstep)

/-! ## 4. Exact Inactive-SGL Zero-Block Monotone Descent (`<= std3`) -/

private theorem gPtr_mono_fin (P : UnifiedProb) {a b : Fin (P.effNg + 1)}
    (hab : a.val ≤ b.val) : P.gPtr a ≤ P.gPtr b := by
  have aux : ∀ d i : Nat, (hi : i + d < P.effNg + 1) →
      P.gPtr ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ ≤ P.gPtr ⟨i + d, hi⟩ := by
    intro d; induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      exact Nat.le_trans (ih i (Nat.lt_of_succ_lt hi))
        (Nat.le_of_lt (P.hgPtrMono ⟨i + d, Nat.lt_of_succ_lt_succ hi⟩))
  have h1 := aux (b.val - a.val) a.val (by rw [Nat.add_sub_of_le hab]; exact b.isLt)
  have he : (⟨a.val + (b.val - a.val), by rw [Nat.add_sub_of_le hab]; exact b.isLt⟩ :
      Fin (P.effNg + 1)) = b := Fin.ext (Nat.add_sub_of_le hab)
  rwa [he] at h1

private theorem gBlock_disj (P : UnifiedProb) {g g' : Fin P.effNg} (hne : g' ≠ g)
    {j : Fin P.p} (h0 : P.g0 g' ≤ j.val) (h1 : j.val < P.g1 g') :
    ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) := by
  intro ⟨hg0, hg1⟩
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hm := gPtr_mono_fin P (a := g'.succ) (b := g.castSucc) (Nat.succ_le_of_lt hlt)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans hm hg0))
  · have hm := gPtr_mono_fin P (a := g.succ) (b := g'.castSucc) (Nat.succ_le_of_lt hgt)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hg1 (Nat.le_trans hm h0))

/-- Setting a strictly inactive `GROUP_SGL` block `g` (`‖soft(z_g)‖₂ ≤ gw`) to zero gives
EXACT zero-error monotone descent `P.unifiedObj β' s' ≤ P.unifiedObj β s`! -/
public theorem t2_sgl_inactive_zero_descent (P : UnifiedProb) (g : Fin P.effNg)
    {Lg : Rat} (hLg : rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) ≤ Lg)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hkind : P.gKind g = .groupSgl) (hgw : 0 < P.gWeight g)
    (hNorm : P.NormBounds β s)
    (hSoftLe : rangeSum (P.g0 g) (P.g1 g)
      (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) ≤
      ratSq (P.gWeight g)) :
    let β' : RVec P.p := P.setBlock g β (fun _ => 0)
    let s' : Fin P.effNg → Rat := P.setNorm s g 0
    P.NormBounds β' s' ∧
    (∀ g', g' ≠ g → s' g' = s g') ∧
    P.unifiedObj β' s' ≤ P.unifiedObj β s := by
  intro β' s'
  have hOut : ∀ j : Fin P.p, ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) → β' j = β j := fun j hn => by
    dsimp only [β']; unfold UnifiedProb.setBlock; simp [hn]
  have hIn : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → β' j = 0 := fun j h0 h1 => by
    dsimp only [β']; unfold UnifiedProb.setBlock; simp [h0, h1]
  have hNB' : P.NormBounds β' s' := by
    intro g'
    by_cases heq : g' = g
    · subst heq; dsimp only [s']; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
      refine ⟨Rat.le_refl, ?_⟩
      have h0 : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) = 0 := by
        rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
          rw [hIn j h0 h1, rat_sq_zero])]
        unfold rangeSum
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
      rw [h0, rat_sq_zero]; exact Rat.le_refl
    · dsimp only [s']; unfold UnifiedProb.setNorm; simp only [heq, ↓reduceIte]
      have hdisj : ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → β' j = β j :=
        fun j h0 h1 => hOut j (gBlock_disj P heq h0 h1)
      have heqSum : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hdisj j h0 h1]
      rw [heqSum]; exact hNorm g'
  refine ⟨hNB', fun g' hne => by dsimp only [s']; unfold UnifiedProb.setNorm; simp [hne], ?_⟩
  have hexp := P.unifiedObj_sub_expansion β' β s' s
  have hfitQuad : normSq (vecSub (P.matVec β') (P.matVec β)) ≤
      Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
    have hrow : ∀ i : Fin P.n,
        ratSq (P.matVec β' i - P.matVec β i) ≤
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) *
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := fun i => by
      have hd : P.matVec β' i - P.matVec β i =
          -rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j) := by
        unfold UnifiedProb.matVec rangeSum
        rw [← finSum_sub]
        have h1 : finSum (fun j => P.X i j * β' j - P.X i j * β j) =
            finSum (fun j =>
              (-1 : Rat) * (if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j * β j else 0)) :=
          finSum_congr fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr, and_self, ↓reduceIte]
              rw [hIn j hr.1 hr.2, Rat.mul_zero, rat_zero_sub, Rat.neg_mul, Rat.one_mul]
            · simp only [hr, ↓reduceIte]; rw [hOut j hr, Rat.sub_self, Rat.mul_zero]
        rw [h1, finSum_mul_left, Rat.neg_mul, Rat.one_mul]
      rw [hd, rat_sq_neg]
      have hcs := cauchy_schwarz_sq
        (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0)
        (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0)
      have hdot : dot (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0)
          (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => P.X i j * β j) := by
        unfold dot rangeSum
        exact finSum_congr fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte, Rat.mul_zero]
      have h1 : normSq (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then P.X i j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j)) := by
        unfold normSq rangeSum
        exact finSum_congr fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte, rat_sq_zero]
      have h2 : normSq (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then β j else 0) =
          rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
        unfold normSq rangeSum
        exact finSum_congr fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte, rat_sq_zero]
      rw [hdot, h1, h2] at hcs; exact hcs
    have hsum : normSq (vecSub (P.matVec β') (P.matVec β)) ≤
        finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) *
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
      unfold normSq vecSub
      rw [Rat.mul_comm, ← finSum_mul_left]
      exact finSum_le fun i => by rw [Rat.mul_comm]; exact hrow i
    have hswap : finSum (fun i : Fin P.n => rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (P.X i j))) =
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.colSq j) := by
      unfold rangeSum UnifiedProb.colSq normSq UnifiedProb.col
      rw [finSum_swap]
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp [hr]
      · simp [hr, finSum_zero]
    rw [hswap] at hsum
    have hmul := Rat.mul_le_mul_of_nonneg_right hLg
      (rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g) (f := fun j => ratSq (β j))
        fun _ _ _ => ratSq_nonneg _)
    exact Rat.le_trans hsum hmul
  have hother : finSum (fun g' : Fin P.effNg =>
      P.blockPen g' β' (s' g') - P.blockPen g' β (s g') -
        rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j))) =
      P.blockPen g β' (s' g) - P.blockPen g β (s g) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j)) := by
    have hc : finSum (fun g' : Fin P.effNg =>
        P.blockPen g' β' (s' g') - P.blockPen g' β (s g') -
          rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j))) =
        finSum (fun g' : Fin P.effNg =>
          if g' = g then P.blockPen g β' (s' g) - P.blockPen g β (s g) -
            rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j))
          else 0) := by
      refine finSum_congr fun g' => ?_
      by_cases heq : g' = g
      · subst heq; simp
      · simp only [heq, ↓reduceIte]
        have hdisj : ∀ j : Fin P.p, P.g0 g' ≤ j.val → j.val < P.g1 g' → β' j = β j :=
          fun j h0 h1 => hOut j (gBlock_disj P heq h0 h1)
        have hs'eq : s' g' = s g' := by dsimp only [s']; unfold UnifiedProb.setNorm; simp [heq]
        have hbp : P.blockPen g' β' (s' g') = P.blockPen g' β (s g') := by
          unfold UnifiedProb.blockPen; rw [hs'eq]
          have h1 := rangeSum_congr (g0 := P.g0 g') (g1 := P.g1 g')
            (f := fun j => P.penCoord j (β' j)) (h := fun j => P.penCoord j (β j))
            fun j h0 h1 => by rw [hdisj j h0 h1]
          have h2 := rangeSum_congr (g0 := P.g0 g') (g1 := P.g1 g')
            (f := fun j => (β' j).abs) (h := fun j => (β j).abs)
            fun j h0 h1 => by rw [hdisj j h0 h1]
          rw [h1, h2]
        have hcorr0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (β' j - β j)) = 0 := by
          rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
            rw [hdisj j h0 h1, Rat.sub_self, Rat.mul_zero])]
          unfold rangeSum
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
        rw [hbp, hcorr0, Rat.sub_self, rat_sub_zero]
    rw [hc, finSum_ite_eq]
  have hbp0 : P.blockPen g β' (s' g) = 0 := by
    unfold UnifiedProb.blockPen; rw [hkind]
    dsimp only [s']; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
    have h0 : rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β' j)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun j h0 h1 => by
        rw [hIn j h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero])]
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
    rw [h0, Rat.mul_zero, Rat.add_zero]
  have hbpβ : P.blockPen g β (s g) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + P.gWeight g * s g := by
    unfold UnifiedProb.blockPen; rw [hkind]
  have hcorrEq : -rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * (β' j - β j)) =
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) := by
    have h1 := rangeSum_congr (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => P.corr β j * (β' j - β j)) (h := fun j => (-1 : Rat) * (P.corr β j * β j))
      fun j h0 h1 => by
        rw [hIn j h0 h1, rat_zero_sub, Rat.mul_neg, Rat.neg_mul, Rat.one_mul]
    rw [h1]; unfold rangeSum
    have h2 : finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
        (-1 : Rat) * (P.corr β j * β j) else 0) =
        (-1 : Rat) * finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          P.corr β j * β j else 0) := by
      rw [← finSum_mul_left]
      exact finSum_congr fun j => by
        by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]
        · simp only [hr, ↓reduceIte, Rat.mul_zero]
    rw [h2, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
  have hcoordLe : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j) ≤
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs := by
    intro j _ _
    have hLg0 : 0 ≤ Lg := Rat.le_trans (rangeSum_nonneg fun _ _ _ => normSq_nonneg _) hLg
    have hq1 : 0 ≤ (Lg / 2) * ratSq (β j) :=
      Rat.mul_nonneg (rat_div_two_nonneg hLg0) (ratSq_nonneg _)
    have hq2 : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
      Rat.mul_nonneg (rat_div_two_nonneg (P.hrho j)) (ratSq_nonneg _)
    have hlp := P.hlamPos j; have hln := P.hlamNeg j
    let z := Lg * β j + P.corr β j
    have hzb : (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j) ≤
        z * β j - (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) := by
      unfold UnifiedProb.penCoord; dsimp only [z]
      have hhalf : (Lg / 2) * ratSq (β j) + (Lg / 2) * ratSq (β j) = Lg * β j * β j := by
        rw [← Rat.add_mul, ← rat_half_mul, ← Rat.add_mul, rat_half_add_half,
          Rat.one_mul, ratSq, ← Rat.mul_assoc]
      have h1 : (Lg / 2) * ratSq (β j) + P.corr β j * β j ≤ z * β j := by
        dsimp only [z]; rw [Rat.add_mul, ← hhalf, rat_add_right_comm]
        exact rat_le_add_nonneg hq1
      have h2 : P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) ≤
          P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
            (P.rho j / 2) * ratSq (β j) := rat_le_add_nonneg hq2
      exact rat_sub_le_sub h1 h2
    have hsoft : z * β j - (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j)) ≤
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) z).abs * (β j).abs := by
      unfold ratSoftAsym ratPosPart ratNegPart
      by_cases hb0 : 0 ≤ β j
      · rw [rat_abs_of_nn hb0]
        by_cases hbz : β j ≤ 0
        · have hz0 : β j = 0 := Rat.le_antisymm hbz hb0
          rw [hz0]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero,
            Rat.add_zero, Rat.sub_self, Rat.le_refl]
        · simp only [hb0, hbz, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
          have heq : z * β j - P.lamPos j * β j = (z - P.lamPos j) * β j := (rat_sub_mul _ _ _).symm
          rw [heq]
          by_cases h1 : P.lamPos j < z
          · simp only [h1, ↓reduceIte, rat_abs_of_nn (rat_sub_nonneg (Rat.le_of_lt h1))]
            exact Rat.le_refl
          · have h2 := Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j
              else if z < -P.lamNeg j then z + P.lamNeg j else 0)) hb0
            have h3 := Rat.mul_le_mul_of_nonneg_right
              (rat_le_of_sub_le_zero (by
                have := Rat.not_lt.mp h1; exact rat_sub_le_of_le_add (by rwa [Rat.zero_add]))
                |> fun _ =>
                by have hle := Rat.not_lt.mp h1
                   have := rat_sub_le_r (P.lamPos j) hle
                   rwa [Rat.sub_self] at this) hb0
            rw [Rat.zero_mul] at h3; exact Rat.le_trans h3 h2
      · have hbn : β j ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb0)
        have hnb0 : 0 ≤ -β j := by
          have := Rat.neg_le_neg hbn; rwa [Rat.neg_zero] at this
        rw [rat_abs_eq (β j), ite_eq_right hb0]
        simp only [hb0, hbn, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
        have heq : z * β j - P.lamNeg j * -β j = (-z - P.lamNeg j) * -β j := by
          rw [rat_sub_mul, rat_neg_mul_neg]
        rw [heq]
        by_cases h1 : P.lamPos j < z
        · have h2 := Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j
            else if z < -P.lamNeg j then z + P.lamNeg j else 0)) hnb0
          have hzNonneg : 0 ≤ z := Rat.le_trans hlp (Rat.le_of_lt h1)
          have hneg : -z - P.lamNeg j ≤ 0 := by
            rw [Rat.sub_eq_add_neg]
            have h := rat_add_le_add (rat_neg_nonpos hzNonneg) (rat_neg_nonpos hln)
            rwa [Rat.add_zero] at h
          have h3 := Rat.mul_le_mul_of_nonneg_right hneg hnb0
          rw [Rat.zero_mul] at h3; exact Rat.le_trans h3 h2
        · by_cases h2 : z < -P.lamNeg j
          · simp only [h1, h2, ↓reduceIte]
            have hlt0 : z + P.lamNeg j < 0 := by
              have h := Rat.add_lt_add_right (c := P.lamNeg j).mpr h2
              rwa [Rat.neg_add_cancel] at h
            rw [rat_abs_eq (z + P.lamNeg j), ite_eq_right (Rat.not_le.mpr hlt0),
              Rat.neg_add (a := z) (b := P.lamNeg j), Rat.sub_eq_add_neg]
            exact Rat.le_refl
          · have hge : -P.lamNeg j ≤ z := Rat.not_lt.mp h2
            have hneg : -z - P.lamNeg j ≤ 0 := by
              have h := Rat.neg_le_neg hge; rw [Rat.neg_neg] at h
              have h' := rat_sub_le_r (P.lamNeg j) h; rwa [Rat.sub_self] at h'
            have h3 := Rat.mul_nonneg (rat_abs_nonneg (if P.lamPos j < z then z - P.lamPos j
              else if z < -P.lamNeg j then z + P.lamNeg j else 0)) hnb0
            have h4 := Rat.mul_le_mul_of_nonneg_right hneg hnb0
            rw [Rat.zero_mul] at h4; exact Rat.le_trans h4 h3
    exact Rat.le_trans hzb hsoft
  have hsumLe : (1 / 2) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) ≤
      rangeSum (P.g0 g) (P.g1 g)
        (fun j =>
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) := by
    have hl : (1 / 2) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) =
        rangeSum (P.g0 g) (P.g1 g)
          (fun j => (Lg / 2) * ratSq (β j) + P.corr β j * β j - P.penCoord j (β j)) := by
      unfold rangeSum
      have h1 : (1 / 2) * (Lg * finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
          ratSq (β j) else 0)) =
          finSum (fun j : Fin P.p => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
            (Lg / 2) * ratSq (β j) else 0) := by
        rw [← Rat.mul_assoc, rat_half_mul, ← finSum_mul_left]
        exact finSum_congr fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte, Rat.mul_zero]
      rw [h1, ← finSum_add, ← finSum_sub]
      exact finSum_congr fun j => by
        by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]
        · simp only [hr, ↓reduceIte, Rat.add_zero, rat_sub_zero]
    rw [hl]; exact rangeSum_le hcoordLe
  have hcs : rangeSum (P.g0 g) (P.g1 g)
      (fun j => (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) ≤
      P.gWeight g * s g := by
    have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j =>
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs)
      fun _ _ _ => Rat.mul_nonneg (rat_abs_nonneg _) (rat_abs_nonneg _)
    let uV : RVec P.p := fun j =>
      if P.g0 g ≤ j.val ∧ j.val < P.g1 g then
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs else 0
    let vV : RVec P.p := fun j => if P.g0 g ≤ j.val ∧ j.val < P.g1 g then (β j).abs else 0
    have hsq := cauchy_schwarz_sq uV vV
    have hdot : dot uV vV = rangeSum (P.g0 g) (P.g1 g)
        (fun j =>
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs * (β j).abs) := by
      dsimp only [uV, vV]; unfold dot rangeSum
      exact finSum_congr fun j => by
        by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
        · simp only [hr, and_self, ↓reduceIte]
        · simp only [hr, ↓reduceIte, Rat.mul_zero]
    have h1 : normSq uV =
        rangeSum (P.g0 g) (P.g1 g)
          (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) := by
      dsimp only [uV]; unfold normSq rangeSum
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sq _
      · simp only [hr, ↓reduceIte, rat_sq_zero]
    have h2 : normSq vV =
        rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) := by
      dsimp only [vV]; unfold normSq rangeSum
      refine finSum_congr fun j => ?_
      by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
      · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sq _
      · simp only [hr, ↓reduceIte, rat_sq_zero]
    rw [hdot, h1, h2] at hsq
    have hmul := rat_mul_le_mul_nn
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      hSoftLe (hNorm g).2
    exact rat_le_of_sq_le hnn (Rat.mul_nonneg (Rat.le_of_lt hgw) (hNorm g).1)
      (Rat.le_trans hsq ((rat_sq_mul _ _).symm ▸ hmul))
  rw [hother, hbp0, hbpβ, rat_zero_sub, Rat.sub_eq_add_neg _ (rangeSum _ _ _), hcorrEq] at hexp
  have h012 : (0 : Rat) ≤ 1 / 2 := rat_frac_nn 1 2 (by decide) (by decide)
  have hstep1 := Rat.mul_le_mul_of_nonneg_left hfitQuad h012
  have hstep2 := rat_add_le_r (-(rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) +
    P.gWeight g * s g) + rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j)) hstep1
  rw [← hexp] at hstep2
  have hre : (1 / 2 : Rat) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
      (-(rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j)) + P.gWeight g * s g) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j)) =
      ((1 / 2 : Rat) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
        rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j))) - P.gWeight g * s g := by
    have aux : ∀ a b c d : Rat, a + (-(b + c) + d) = (a + d - b) - c := fun a b c d => by
      rw [Rat.neg_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm (-b + -c) d,
        ← Rat.add_assoc a d, Rat.add_assoc (a + d) (-b) (-c)]
    exact aux _ _ _ _
  rw [hre] at hstep2
  have hsub0 : ((1 / 2 : Rat) * (Lg * rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j))) +
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.corr β j * β j) -
      rangeSum (P.g0 g) (P.g1 g) (fun j => P.penCoord j (β j))) - P.gWeight g * s g ≤ 0 := by
    have h := rat_sub_le_r (P.gWeight g * s g) (Rat.le_trans hsumLe hcs)
    rwa [Rat.sub_self] at h
  exact rat_le_of_sub_le_zero (Rat.le_trans hstep2 hsub0)

#assert_std3 ivNextDn_normal_shrink
#assert_std3 f64_lt_one_le_one_sub_u64
#assert_std3 f64Mul_ivNextDn_shrink
#assert_std3 ivNextUp_sqrt_5u
#assert_std3 t2_pow2_bounds
#assert_std3 sgl_active_unorm_le_gw_after_6
#assert_std3 shrink5_le_149_10
#assert_std3 t2_sgl_inactive_zero_descent

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
