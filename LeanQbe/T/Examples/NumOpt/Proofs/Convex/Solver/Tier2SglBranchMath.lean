/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBisectMath

/-!
# `NumOpt.Proofs.Solver.Tier2SglBranchMath`: Bisection Invariants & All-Branch Loop-2 Accuracy

Pure zero-FrameCalc math lemmas (`<= std3`) completing the SGL accuracy chain:
1. `SglBisectInv`, `SglBisectRes`, `sgl_bisect_init_pure`, `sgl_bisect_step_pure`, and
   `sgl_bisect_exit_pure` (52-step / early-break bisection invariant & exit accuracy).
2. `sgl_unb_coord_err_pure`: closed-form `uniform_unb` accuracy (`≤ R.ε_sgl`).
3. `sgl_zeroBox_coord_err_pure`: `zero_in_box ∧ s_norm ≤ gw` accuracy (`≤ R.ε_sgl`).
4. `sgl_tStar_coord_err_pure`: general `t_star > 0` / `t_star = 0` accuracy (`≤ R.ε_sgl`),
   covering normal mode, tiny-radius mode (finite or `+∞` `gw / t_star`), and `1 ≤ R.γ_sgl_rel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open Float.Model

/-! ## 0. Pure Kernel `Rat` Micro-Kit -/

local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Rat.add_le_add_left (c := a) |>.mpr hb; rw [Rat.add_zero] at h; exact r_tr ha h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h' := r_ar (c := -b) h; rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h'
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h' := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h')
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  rw [Rat.add_comm]; exact r_le_add_r ha
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := r_sub_le (Rat.le_refl (a := a)) hb
  rwa [Rat.sub_eq_add_neg a 0, Rat.neg_zero, Rat.add_zero] at h
private theorem r_le_add_comm_of_sub {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h' := r_ar (c := b) h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm c b] at h'
private theorem r_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  have h' := r_ar (c := -b) h
  rw [Rat.add_comm b c, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h'
  rwa [Rat.sub_eq_add_neg]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_le_one_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_one_le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_e_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (h : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg (r_nle 0 a rfl) (r_nat_pos h)
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos h1), Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((d : Rat)⁻¹),
    ← Rat.mul_assoc, ← Rat.div_def, rat_le_div_iff (r_nat_pos h2),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (r_nat_ne hb)]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_qeq_q (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && (a * d == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  have h12 := beq_iff_eq.mp heq
  exact Rat.le_antisymm
    (r_qle a b c d (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hb, hd⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
    (r_qle c d a b (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hd, hb⟩, Nat.ble_eq.mpr (h12 ▸ Nat.le_refl _)⟩))
private theorem r_qlt_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble (a + 1) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c := by
  have ⟨hb, hlt⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) < (c : Rat)
  refine Rat.not_le.mp fun hle => ?_
  have h1 := r_mr hle (Rat.le_of_lt (r_nat_pos hb))
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (r_nat_ne hb), Rat.mul_one,
    ← Rat.natCast_mul] at h1
  exact Nat.not_lt.mpr (Rat.natCast_le_natCast.mp h1) (Nat.le_of_ble_eq_true hlt)
private theorem r_two_pos : (0 : Rat) < 2 := r_nat_pos (n := 2) rfl
private theorem r_two_ne : (2 : Rat) ≠ 0 := r_nat_ne (n := 2) rfl
private theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  have hprod : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) =
      ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) := by
    have hmul : (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) * ((b * d : Nat) : Rat) =
        ((a * c : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul,
        show (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) =
          ((a : Rat) / (b : Rat) * (b : Rat)) * ((c : Rat) / (d : Rat) * (d : Rat)) by ac_rfl,
        show (a : Rat) / (b : Rat) * (b : Rat) = (a : Rat) by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (r_nat_ne hb), Rat.mul_one],
        show (c : Rat) / (d : Rat) * (d : Rat) = (c : Rat) by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (r_nat_ne hd), Rat.mul_one]]
    rw [← hmul, Rat.mul_div_cancel (r_nat_ne hbd)]
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [hprod]
  exact r_qeq_q (a * c) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_add_div (a b d : Rat) : a / d + b / d = (a + b) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
private theorem r_sub_div (a b d : Rat) : a / d - b / d = (a - b) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← r_sub_mul]
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_abs_div_pos {a d : Rat} (hd : 0 < d) : (a / d).abs = a.abs / d := by
  have hm := rat_abs_mul (a / d) d
  rw [rat_abs_of_nn (Rat.le_of_lt hd), r_div_mul_cancel (Rat.ne_of_gt hd)] at hm
  rw [hm, Rat.mul_div_cancel (Rat.ne_of_gt hd)]
private theorem r_div_div_eq {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 := congrArg (· * c⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] at h1
    exact hb h1
  have hm : a / b / c * (b * c) = a := by
    rw [show a / b / c * (b * c) = (a / b / c * c) * b by ac_rfl,
      r_div_mul_cancel hc, r_div_mul_cancel hb]
  have h := congrArg (· / (b * c)) hm
  rwa [Rat.mul_div_cancel hbc] at h
private theorem r_mul_div_mul_r {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * c / (b * c) = a / b := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 := congrArg (· * c⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] at h1
    exact hb h1
  have hm : a / b * (b * c) = a * c := by
    rw [← Rat.mul_assoc, r_div_mul_cancel hb]
  rw [← hm, Rat.mul_div_cancel hbc]
private theorem r_div_inv_div {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * (1 / (b / c)) = c * (a / b) := by
  have hbc : b / c ≠ 0 := fun h => by
    have h1 := congrArg (· * c) h
    rw [Rat.zero_mul, r_div_mul_cancel hc] at h1; exact hb h1
  have hm : c / b * (b / c) = 1 := by
    rw [show c / b * (b / c) = (c / c) * (b / b) by simp only [Rat.div_def]; ac_rfl,
      show c / c = 1 by rw [Rat.div_def, Rat.mul_inv_cancel c hc],
      show b / b = 1 by rw [Rat.div_def, Rat.mul_inv_cancel b hb], Rat.mul_one]
  have hinv : 1 / (b / c) = c / b := by rw [← hm, Rat.mul_div_cancel hbc]
  rw [hinv, Rat.div_def, Rat.div_def]; ac_rfl
private theorem r_div_le_div_inv {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [← r_mul_one_div a c, ← r_mul_one_div a b]; exact r_ml (rat_one_div_le_one_div hb hbc) ha
private theorem r_tri_sub (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c)
  rwa [show a - b + (b - c) = a - c by
    simp only [Rat.sub_eq_add_neg]
    rw [show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl,
      Rat.neg_add_cancel, Rat.add_zero]] at h
private theorem r_tri_abs (a b : Rat) : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b
  rwa [show a - b + b = a by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]] at h
private theorem r_u_mul_le (a c d : Nat)
    (h : (Nat.ble 1 d && Nat.ble (a * d) (c * 2 ^ 10)) = true) :
    OfNat.ofNat (α := Rat) a * u64 ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp h
  have hu10 : u64 ≤ 1 / ((2 ^ 10 : Nat) : Rat) := by
    unfold u64; rw [← pow2Z_neg_nat_eq 10 (by decide)]; exact pow2Z_le_of_le (by decide)
  have hm := r_ml hu10 (r_nle 0 a rfl)
  rw [r_mul_one_div] at hm
  exact r_tr hm (r_qle a (2 ^ 10) c d (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by decide, hd⟩, hle⟩))
private theorem r_p2_mul4_eq (k : Int) : 4 * pow2Z k = pow2Z (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, pow2Z_add_one,
    ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
private theorem r_mz_dz_nn {P : UnifiedProb} (R : Tier2BlockRegime P) : 0 ≤ R.M_z + R.δ_z :=
  r_an R.M_z_nonneg R.δ_z_nonneg
private theorem r_1mu_nn : (0 : Rat) ≤ 1 - u64 :=
  r_sub_nn (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_1pu_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u_nn
private theorem r_1pu_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_half_add_half (x : Rat) : (1 / 2) * x + (1 / 2) * x = x := by
  rw [← r_two_mul, ← Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.one_mul]
private theorem r_mid_hi (lo hi : Rat) : hi - (lo + hi) / 2 = (hi - lo) / 2 := by
  have h : (lo + hi) / 2 + (hi - lo) / 2 = hi := by
    rw [r_add_div, show lo + hi + (hi - lo) = hi * 2 by
      rw [Rat.mul_comm, r_two_mul, Rat.sub_eq_add_neg,
        show lo + hi + (hi + -lo) = (lo + -lo) + (hi + hi) by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add], Rat.mul_div_cancel r_two_ne]
  have h1 := congrArg (· + -((lo + hi) / 2)) h
  rw [Rat.add_comm ((lo + hi) / 2), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h1
  exact h1.symm
private theorem r_mid_lo (lo hi : Rat) : (lo + hi) / 2 - lo = (hi - lo) / 2 := by
  have h : lo + (hi - lo) / 2 = (lo + hi) / 2 := by
    have h2 : lo = (lo + lo) / 2 := by
      rw [← r_two_mul, Rat.mul_comm 2, Rat.mul_div_cancel r_two_ne]
    rw [show lo + (hi - lo) / 2 = (lo + lo) / 2 + (hi - lo) / 2 by rw [← h2], r_add_div]
    congr 1; rw [Rat.sub_eq_add_neg,
      show lo + lo + (hi + -lo) = (lo + -lo) + (lo + hi) by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  have h1 := congrArg (· + -lo) h
  rw [Rat.add_comm lo, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
    ← Rat.sub_eq_add_neg] at h1
  exact h1.symm
private theorem r_inv_one_sub_le {x : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 / (1 - x) ≤ 1 + 2 * x := by
  have h1mx : 0 < 1 - x := r_sub_pos (r_le_lt hx (r_qlt_n 1 2 1 rfl))
  rw [rat_div_le_iff h1mx]
  have hsq : 0 ≤ x * (1 - 2 * x) := r_mn hx0 (r_sub_nn (by
    have h := r_ml hx (r_nle 0 2 rfl); rwa [r_nmul_q 2 1 2 1 rfl] at h))
  have hid : (1 + 2 * x) * (1 - x) = 1 + x * (1 - 2 * x) := by
    rw [r_mul_sub, r_mul_sub, Rat.add_mul, Rat.add_mul]
    simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [show 1 + 2 * x + (-x + -(2 * x * x)) = 1 + (2 * x + -x) + -(2 * x * x) by ac_rfl,
      show 2 * x + -x = x by
        rw [r_two_mul, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
    ac_rfl
  rw [hid]; exact r_le_add_r hsq
private theorem r_one_div_mul_one_div {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / a * (1 / b) = 1 / (a * b) := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (· * b⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
    exact ha h1
  have hm : 1 / a * (1 / b) * (a * b) = 1 := by
    rw [show 1 / a * (1 / b) * (a * b) = (1 / a * a) * (1 / b * b) by ac_rfl,
      r_div_mul_cancel ha, r_div_mul_cancel hb, Rat.mul_one]
  have h := congrArg (· / (a * b)) hm
  rwa [Rat.mul_div_cancel hab] at h
private theorem r_abs_eq_zero {x : Rat} (h : x.abs ≤ 0) : x = 0 := by
  have h0 := Rat.le_antisymm h (rat_abs_nonneg x)
  rw [rat_abs_eq] at h0; split at h0
  · exact h0
  · have h1 := congrArg (- ·) h0; rwa [Rat.neg_neg, Rat.neg_zero] at h1

/-! ## 1. Deterministic Word Evaluators & Bisection Loop Invariant (`SglBisectInv`) -/

private theorem ratSq_div (a b : Rat) (hb : b ≠ 0) : ratSq a / ratSq b = ratSq (a / b) := by
  have hsq : ratSq b ≠ 0 := fun h => by
    unfold ratSq at h
    have h1 := congrArg (· * b⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
    exact hb h1
  have hm : ratSq (a / b) * ratSq b = ratSq a := by
    rw [← r_sq_mul, r_div_mul_cancel hb]
  rw [← hm, Rat.mul_div_cancel hsq]

private theorem pow2Z_div_pow2Nat_le (a : Int) (k : Nat) (b : Int) (h : a - (k : Int) ≤ b) :
    pow2Z a / pow2Nat k ≤ pow2Z b := by
  rw [← pow2Z_ofNat k, rat_div_le_iff (pow2Z_pos (k : Int)), ← pow2Z_add]
  have h1 := Int.add_le_add_right h (k : Int)
  rw [Int.sub_add_cancel] at h1
  exact pow2Z_le_of_le h1

@[expose] public def sglZjWord (LgW : BitVec 64) (betaWs gradWs : List (BitVec 64)) (j : Nat) :
    BitVec 64 :=
  f64Add (f64Mul LgW (betaWs.getD j 0#64)) (gradWs.getD j 0#64)

@[expose] public def sglXInfWord (pb : ProbBufs) (LgW : BitVec 64)
    (betaWs gradWs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  vsolvScalarProxStep (sglZjWord LgW betaWs gradWs j)
    (f64Add LgW (pb.rhoWs.getD j 0#64))
    (pb.lpWs.getD j 0#64) (pb.lnWs.getD j 0#64) (pb.loWs.getD j 0#64) (pb.hiWs.getD j 0#64)

@[expose] public def sglXFlWord (pb : ProbBufs) (LgW gwW tmW : BitVec 64)
    (betaWs gradWs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  vsolvScalarProxStep (sglZjWord LgW betaWs gradWs j)
    (f64Add (f64Add LgW (pb.rhoWs.getD j 0#64)) (f64Div gwW tmW))
    (pb.lpWs.getD j 0#64) (pb.lnWs.getD j 0#64) (pb.loWs.getD j 0#64) (pb.hiWs.getD j 0#64)

/-- Tiny-radius certificate when `hi_t` drops below `pow2Z (-398)` (either initially via `t_hi`,
or at a verified evaluation `tmHit ∈ [pow2Z (-400), pow2Z (-398))`). -/
@[expose] public def SglTinyWitness {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx hiVal : Rat) : Prop :=
  hiVal < pow2Z (-398) ∧
  ((f64ValRat tHi < pow2Z (-398) ∧ hiVal ≤ f64ValRat tHi) ∨
   ∃ tmHit : BitVec 64,
     f64IsFinite tmHit = true ∧
     pow2Z (-400) ≤ f64ValRat tmHit ∧ f64ValRat tmHit < pow2Z (-398) ∧
     hiVal ≤ f64ValRat tmHit ∧
     (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
       (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)).abs ≤ pow2Z (-397)) ∧
     (R.γ_sgl_rel < 1 →
       aEx ≤ f64ValRat tmHit + (f64ValRat tmHit + P.gWeight gF / R.ρMin) * (R.γ_sgl_rel / 2)))

/-- Outer 52-step loop invariant for `bwen_vsolv_sgl_bisect_t`. -/
@[expose] public def SglBisectInv {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx bEx : Rat) (loT hiT : BitVec 64) (bi : Nat) : Prop :=
  let δm := (2 + u64) * u64 * f64ValRat tHi + eta64
  f64IsFinite loT = true ∧ f64IsFinite hiT = true ∧
  0 ≤ f64ValRat loT ∧ f64ValRat loT ≤ f64ValRat hiT ∧ f64ValRat hiT ≤ f64ValRat tHi ∧
  ((pow2Z (-398) ≤ f64ValRat hiT ∧
    f64ValRat hiT - f64ValRat loT ≤ f64ValRat tHi / pow2Nat bi + 2 * δm ∧
    (R.γ_sgl_rel < 1 →
      f64ValRat loT ≤ bEx + (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ∧
      aEx ≤ f64ValRat hiT + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel)) ∨
   SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx (f64ValRat hiT))

/-- Exit guarantee of `bwen_vsolv_sgl_bisect_t` for `tStar = 0.5 * (loT + hiT)`. -/
@[expose] public def SglBisectRes {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) (LgW gwW tHi : BitVec 64) (betaWs gradWs : List (BitVec 64))
    (aEx bEx : Rat) (tStar : BitVec 64) : Prop :=
  f64IsFinite tStar = true ∧ 0 ≤ f64ValRat tStar ∧ f64ValRat tStar ≤ pow2Z 481 ∧
  (1 ≤ R.γ_sgl_rel ∨
   (pow2Z (-400) ≤ f64ValRat tStar ∧ f64ValRat tStar ≤ pow2Z 480 ∧
    (f64ValRat tStar - bEx).abs ≤
      (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) ∨
   (∃ hiVal : Rat, f64ValRat tStar ≤ (1 + 4 * u64) * hiVal + eta64 ∧
     SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal))

public theorem sgl_bisect_init_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {aEx bEx : Rat} (hbPos : 0 < bEx)
    (htHiF : f64IsFinite tHi = true) (htHiNN : 0 ≤ f64ValRat tHi)
    (htHiA : R.γ_sgl_rel < 1 →
      aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) :
    SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx 0#64 tHi 0 := by
  refine ⟨f64IsFinite_zero, htHiF, by rw [f64ValRat_zero]; exact Rat.le_refl,
    by rw [f64ValRat_zero]; exact htHiNN, Rat.le_refl, ?_⟩
  by_cases hge : pow2Z (-398) ≤ f64ValRat tHi
  · left
    have hδnn : 0 ≤ (2 + u64) * u64 * f64ValRat tHi + eta64 :=
      r_an (r_mn (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn) htHiNN) r_e_nn
    refine ⟨hge, ?_, fun hγ => ⟨?_, htHiA hγ⟩⟩
    · rw [f64ValRat_zero, show pow2Nat 0 = 1 from rfl,
        show f64ValRat tHi - 0 = f64ValRat tHi by
          rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero],
        show f64ValRat tHi / 1 = f64ValRat tHi by
          rw [Rat.div_def, show (1 : Rat)⁻¹ = 1 by
            have h := Rat.mul_inv_cancel (1 : Rat) (r_nat_ne (n := 1) rfl); rwa [Rat.one_mul] at h,
            Rat.mul_one]]
      exact r_le_add_r (r_mn (r_nle 0 2 rfl) hδnn)
    · rw [f64ValRat_zero]
      exact r_an (Rat.le_of_lt hbPos) (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos)
        (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))) R.γ_sgl_rel_nonneg)
  · right
    have hlt := Rat.not_le.mp hge
    exact ⟨hlt, Or.inl ⟨hlt, Rat.le_refl⟩⟩

public theorem sgl_bisect_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi loT hiT tmW x2 : BitVec 64}
    {betaWs gradWs : List (BitVec 64)} {Lg aEx bEx : Rat} {bi : Nat}
    (_hLgV : f64ValRat LgW = Lg) (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hbT0 : bEx ≤ R.T0_sgl)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    (htHiBd : f64ValRat tHi ≤ pow2Z 480)
    (hInv : SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT hiT bi)
    (htmEq : tmW = f64Mul 0x3FE0000000000000#64 (f64Add loT hiT))
    (hloLt : f64ValRat loT < f64ValRat tmW) (htmLt : f64ValRat tmW < f64ValRat hiT)
    (hEval : pow2Z (-398) ≤ f64ValRat hiT →
      f64IsFinite x2 = true ∧ 0 ≤ f64ValRat x2 ∧ f64ValRat x2 ≤ pow2Z 1020 ∧
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
        (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val) -
          P.sglProxCoord gF Lg β j (f64ValRat tmW)).abs ≤
          f64ValRat tmW * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64) ∧
      ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF)
          (fun j : Fin P.p => ratSq (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat x2 ∧
      f64ValRat x2 ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF)
          (fun j : Fin P.p => ratSq (f64ValRat (sglXFlWord pb LgW gwW tmW betaWs gradWs j.val))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let rt := f64Sqrt x2
    let loT' := if fcmpLeaf .gt .d rt tmW then tmW else loT
    let hiT' := if fcmpLeaf .gt .d rt tmW then hiT else tmW
    SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT' hiT' (bi + 1) := by
  intro rt loT' hiT'
  rcases hInv with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (r_tr hhiThi htHiBd)
  rcases hmid with ⟨_, _, _, htmF, htmNN, htmErr, htm400⟩
  rw [← htmEq] at htmF htmNN htmErr htm400
  have hδm : (f64ValRat tmW - (f64ValRat loT + f64ValRat hiT) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat tHi + eta64 :=
    r_tr htmErr (r_ar (r_ml hhiThi (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn)))
  have hBasic : f64IsFinite loT' = true ∧ f64IsFinite hiT' = true ∧
      0 ≤ f64ValRat loT' ∧ f64ValRat loT' ≤ f64ValRat hiT' ∧ f64ValRat hiT' ≤ f64ValRat tHi := by
    dsimp only [loT', hiT']; by_cases hgt : fcmpLeaf .gt .d rt tmW = true
    · simp only [hgt, ↓reduceIte]; exact ⟨htmF, hhiF, htmNN, Rat.le_of_lt htmLt, hhiThi⟩
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hloF, htmF, hloNN, Rat.le_of_lt hloLt, r_tr (Rat.le_of_lt htmLt) hhiThi⟩
  refine ⟨hBasic.1, hBasic.2.1, hBasic.2.2.1, hBasic.2.2.2.1, hBasic.2.2.2.2, ?_⟩
  rcases hMode with ⟨hhiGe, hwidth, hγBds⟩ | ⟨hhiSmall, hTiny⟩
  · have htmLo : pow2Z (-400) ≤ f64ValRat tmW := htm400 hhiGe
    obtain ⟨hx2F, hx2NN, hx2Le, hxErr, hxLo, hxHi⟩ := hEval hhiGe
    have hsub := sgl_bisect_sublinear_invert R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd
      ha0 hab hbT0 hbOk haOk htmLo hx2F hx2NN hx2Le hxErr hxLo hxHi
    rcases hsub with ⟨hrtF, hrtNN, hxCoord, hSubγ⟩
    have hwidthNext : ∀ (l' h' : BitVec 64),
        (l' = tmW ∧ h' = hiT ∨ l' = loT ∧ h' = tmW) →
        f64ValRat h' - f64ValRat l' ≤
          f64ValRat tHi / pow2Nat (bi + 1) + 2 * ((2 + u64) * u64 * f64ValRat tHi + eta64) := by
      intro l' h' hcases
      let δm := (2 + u64) * u64 * f64ValRat tHi + eta64
      have hpowS : pow2Nat (bi + 1) = 2 * pow2Nat bi := rfl
      have hhalf : (f64ValRat tHi / pow2Nat bi) / 2 = f64ValRat tHi / pow2Nat (bi + 1) := by
        rw [hpowS, Rat.mul_comm 2, r_div_div_eq (Rat.ne_of_gt (pow2Nat_pos bi)) r_two_ne]
      have hw2 : (f64ValRat hiT - f64ValRat loT) / 2 ≤ f64ValRat tHi / pow2Nat (bi + 1) + δm := by
        have h1 := rat_div_le_div_of_nonneg_right hwidth r_two_pos
        rwa [← r_add_div, hhalf, Rat.mul_comm 2, Rat.mul_div_cancel r_two_ne] at h1
      have ⟨hδ1, hδ2⟩ := rat_abs_le_iff.mp hδm
      rcases hcases with ⟨hl, hh⟩ | ⟨hl, hh⟩
      · rw [hl, hh]
        have htmLo2 : (f64ValRat loT + f64ValRat hiT) / 2 - δm ≤ f64ValRat tmW := by
          have h := r_ar (c := (f64ValRat loT + f64ValRat hiT) / 2) hδ1
          rwa [Rat.sub_eq_add_neg (f64ValRat tmW), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
            Rat.add_comm (-δm), ← Rat.sub_eq_add_neg] at h
        have hstep := r_sub_le (Rat.le_refl (a := f64ValRat hiT)) htmLo2
        rw [show f64ValRat hiT - ((f64ValRat loT + f64ValRat hiT) / 2 - δm) =
            (f64ValRat hiT - (f64ValRat loT + f64ValRat hiT) / 2) + δm by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl, r_mid_hi] at hstep
        refine r_tr hstep (r_tr (r_ar hw2) ?_)
        rw [Rat.add_assoc, ← r_two_mul]; exact Rat.le_refl
      · rw [hl, hh]
        have htmHi2 : f64ValRat tmW ≤ (f64ValRat loT + f64ValRat hiT) / 2 + δm :=
          r_le_add_comm_of_sub hδ2
        have hstep := r_sub_le htmHi2 (Rat.le_refl (a := f64ValRat loT))
        rw [show (f64ValRat loT + f64ValRat hiT) / 2 + δm - f64ValRat loT =
            ((f64ValRat loT + f64ValRat hiT) / 2 - f64ValRat loT) + δm by
            simp only [Rat.sub_eq_add_neg]; ac_rfl, r_mid_lo] at hstep
        refine r_tr hstep (r_tr (r_ar hw2) ?_)
        rw [Rat.add_assoc, ← r_two_mul]; exact Rat.le_refl
    by_cases hgt : fcmpLeaf .gt .d rt tmW = true
    · have hgtR : f64ValRat tmW < f64ValRat rt := (fcmpLeaf_eq_rat_gt hrtF htmF).mp hgt
      dsimp only [loT', hiT']; simp only [hgt, ↓reduceIte]
      left
      refine ⟨hhiGe, hwidthNext tmW hiT (Or.inl ⟨rfl, rfl⟩), fun hγ =>
        ⟨(hSubγ hγ).1 hgtR, (hγBds hγ).2⟩⟩
    · have hleR : f64ValRat rt ≤ f64ValRat tmW :=
        Rat.not_lt.mp fun hlt => hgt ((fcmpLeaf_eq_rat_gt hrtF htmF).mpr hlt)
      dsimp only [loT', hiT']; simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      by_cases htmGe : pow2Z (-398) ≤ f64ValRat tmW
      · left
        refine ⟨htmGe, hwidthNext loT tmW (Or.inr ⟨rfl, rfl⟩), fun hγ =>
          ⟨(hγBds hγ).1, ((hSubγ hγ).2 hleR).1⟩⟩
      · have htmSmall := Rat.not_le.mp htmGe
        right
        refine ⟨htmSmall, Or.inr ⟨tmW, htmF, htmLo, htmSmall, Rat.le_refl, ?_, fun hγ =>
          ((hSubγ hγ).2 hleR).2 htmSmall⟩⟩
        intro j h0 h1
        have hc := hxCoord j h0 h1
        have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
          have hp20 := dim_le_pow2Z20_z P.hp.2
          have h1' := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn hp20 u64_le_pow2Z_z
            (c := -33) (by decide)
          have h2' := r_ml (r_tr h1' (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(4 : Nat))))
            (r_nle 0 4 rfl)
          rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 4 (by decide), r_mul_one_div] at h2'
          exact r_tr h2' (r_qle 4 (2 ^ 4) 1 2 rfl)
        have h1p : (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt ≤ (3 / 2) * pow2Z (-398) :=
          rat_mul_le_mul_nn
            (r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn))
            hrtNN (by rw [← r_nadd_q 1 1 2 3 rfl]; exact r_al hpu4)
            (r_tr hleR (Rat.le_of_lt htmSmall))
        have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
          have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
            rw [show (-398 : Int) = -399 + 1 by decide, pow2Z_add_one, ← Rat.mul_assoc,
              r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
          rw [h399]; exact pow2Z_le_of_le (by decide)
        have hsum := r_tr hc (r_add_le h1p h520)
        rwa [← Rat.add_mul, r_add_div, r_nadd 3 1 4 rfl, r_qeq_n 4 2 2 rfl,
          show (2 : Rat) * pow2Z (-398) = pow2Z (-397) by rw [← pow2Z_add_one]; rfl] at hsum
  · right
    have hhi'Le : f64ValRat hiT' ≤ f64ValRat hiT := by
      dsimp only [hiT']; by_cases hgt : fcmpLeaf .gt .d rt tmW = true
      · simp only [hgt, ↓reduceIte]; exact Rat.le_refl
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]; exact Rat.le_of_lt htmLt
    refine ⟨r_le_lt hhi'Le hhiSmall, ?_⟩
    rcases hTiny with ⟨h1, h2⟩ | ⟨tmHit, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨h1, r_tr hhi'Le h2⟩
    · exact Or.inr ⟨tmHit, h1, h2, h3, r_tr hhi'Le h4, h5, h6⟩

/-- Discharges `SglBisectRes` at exit of `bwen_vsolv_sgl_bisect_t` (either `bi = 52` OR early break
`tm ≤ loT ∨ tm ≥ hiT ∨ !(tm > 0)`). -/
public theorem sgl_bisect_exit_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) {LgW gwW tHi loT hiT : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {aEx bEx : Rat} {bi : Nat}
    (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (htHiBd : f64ValRat tHi ≤ pow2Z 480)
    (htHiγ : R.γ_sgl_rel < 1 →
      f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel)
    (hInv : SglBisectInv R gF pb LgW gwW tHi betaWs gradWs aEx bEx loT hiT bi)
    (hExit : bi = 52 ∨
      let tm := f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)
      f64ValRat tm ≤ f64ValRat loT ∨ f64ValRat hiT ≤ f64ValRat tm ∨ f64ValRat tm ≤ 0) :
    let tStar := f64Mul 0x3FE0000000000000#64 (f64Add loT hiT)
    (UnpackedFloat.add .binary64 (unpackFloat .d loT) (unpackFloat .d hiT)).isNaN = false ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d 0x3FE0000000000000#64)
      (unpackFloat .d (f64Add loT hiT))).isNaN = false ∧
    SglBisectRes R gF pb LgW gwW tHi betaWs gradWs aEx bEx tStar := by
  intro tStar
  rcases hInv with ⟨hloF, hhiF, hloNN, hlohi, hhiThi, hMode⟩
  have hhiNN : 0 ≤ f64ValRat hiT := r_tr hloNN hlohi
  have htHiNN : 0 ≤ f64ValRat tHi := r_tr hhiNN hhiThi
  have hmid := sgl_midpoint_err hloF hhiF hloNN hlohi (r_tr hhiThi htHiBd)
  rcases hmid with ⟨hsumNN, _, hmulNN, htsF, htsNN, htsErr, hts400⟩
  have htsLeHi : f64ValRat tStar ≤ (1 + 4 * u64) * f64ValRat hiT + eta64 := by
    have h1 := r_le_add_comm_of_sub (rat_abs_le_iff.mp htsErr).2
    have hmidLe : (f64ValRat loT + f64ValRat hiT) / 2 ≤ f64ValRat hiT := by
      have h := rat_div_le_div_of_nonneg_right (r_ar (c := f64ValRat hiT) hlohi) r_two_pos
      rwa [← r_two_mul, Rat.mul_comm 2, Rat.mul_div_cancel r_two_ne] at h
    have h2u : (2 + u64) * u64 ≤ 4 * u64 :=
      r_mr (by rw [← r_nadd 2 2 4 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 2 rfl))) r_u_nn
    have hstep := r_tr h1 (r_add_le hmidLe (r_ar (c := eta64) (r_mr h2u hhiNN)))
    rwa [show f64ValRat hiT + (4 * u64 * f64ValRat hiT + eta64) =
      (1 + 4 * u64) * f64ValRat hiT + eta64 by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_assoc]] at hstep
  have hts481 : f64ValRat tStar ≤ pow2Z 481 := by
    have h4u : 4 * u64 ≤ 1 / 2 := r_u_mul_le 4 1 2 rfl
    have h1 : (1 + 4 * u64) * f64ValRat hiT ≤ (3 / 2) * pow2Z 480 :=
      rat_mul_le_mul_nn (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 4 rfl) r_u_nn)) hhiNN
        (by rw [← r_nadd_q 1 1 2 3 rfl]; exact r_al h4u) (r_tr hhiThi htHiBd)
    have h2 : eta64 ≤ (1 / 2) * pow2Z 480 := by
      have h479 : (1 / 2 : Rat) * pow2Z 480 = pow2Z 479 := by
        rw [show (480 : Int) = 479 + 1 by decide, pow2Z_add_one, ← Rat.mul_assoc,
          r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
      rw [h479]; exact r_tr eta64_le_pow2Z_z (pow2Z_le_of_le (by decide))
    have hsum := r_tr htsLeHi (r_add_le h1 h2)
    rwa [← Rat.add_mul, r_add_div, r_nadd 3 1 4 rfl, r_qeq_n 4 2 2 rfl,
      show (2 : Rat) * pow2Z 480 = pow2Z 481 by rw [← pow2Z_add_one]; rfl] at hsum
  refine ⟨hsumNN, hmulNN, htsF, htsNN, hts481, ?_⟩
  by_cases hγBig : 1 ≤ R.γ_sgl_rel
  · exact Or.inl hγBig
  · right
    have hγLt1 : R.γ_sgl_rel < 1 := Rat.not_le.mp hγBig
    rcases hMode with ⟨hhiGe, hwidth, hγBds⟩ | hTiny
    · left
      have htsLo : pow2Z (-400) ≤ f64ValRat tStar := hts400 hhiGe
      have ⟨hloBd, hhiBd⟩ := hγBds hγLt1
      have htHiSmall := htHiγ hγLt1
      let δm := (2 + u64) * u64 * f64ValRat tHi + eta64
      have hδmHi : (f64ValRat tStar - (f64ValRat loT + f64ValRat hiT) / 2).abs ≤ δm :=
        r_tr htsErr (r_ar (r_ml hhiThi (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn)))
      have hts480 : f64ValRat tStar ≤ pow2Z 480 := by
        have hpow := tier2_pow2_bounds R
        have ⟨_, _, _, _, _, hMwb, hρMinb, _, _, _⟩ := R.hNoOverflow
        have hT0474 := hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hMwρ : R.M_w / R.ρMin ≤ pow2Z 150 := by
          rw [rat_div_le_iff R.hρMinPos]
          have h1 := r_ml hρMinb (Rat.le_of_lt (pow2Z_pos 150))
          rw [← pow2Z_add] at h1; exact r_tr hMwb h1
        have htHi476 : f64ValRat tHi ≤ pow2Z 476 := by
          have h1 : (101 / 100) * R.T0_sgl ≤ pow2Z 475 := by
            have h := rat_mul_le_mul_nn (r_qnn 101 100 rfl) (Rat.le_of_lt R.T0_sgl_pos)
              (r_qle_n 101 100 2 rfl) hT0474
            rwa [show (2 : Rat) * pow2Z 474 = pow2Z 475 by rw [← pow2Z_add_one]; rfl] at h
          have h2 : (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ≤ pow2Z 475 := by
            have ha := r_le_one_mul (Rat.le_of_lt hγLt1)
              (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))
            rw [Rat.mul_comm] at ha
            have hb := r_le_one_mul (r_qle_n 1 2 1 rfl) (rat_div_nonneg R.hMw R.hρMinPos)
            exact r_tr ha (r_tr hb (r_tr hMwρ (pow2Z_le_of_le (by decide))))
          have hsum := r_tr htHiSmall (r_add_le h1 h2)
          rwa [← r_two_mul, show (2 : Rat) * pow2Z 475 = pow2Z 476 by rw [← pow2Z_add_one]; rfl]
            at hsum
        have h1 : (1 + 4 * u64) * f64ValRat hiT ≤ pow2Z 477 := by
          have h4u : 1 + 4 * u64 ≤ 2 := by
            rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr (r_u_mul_le 4 1 1 rfl) (r_qle_n 1 1 1 rfl))
          have hm := rat_mul_le_mul_nn (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 4 rfl) r_u_nn)) hhiNN
            h4u (r_tr hhiThi htHi476)
          rwa [show (2 : Rat) * pow2Z 476 = pow2Z 477 by rw [← pow2Z_add_one]; rfl] at hm
        have he : eta64 ≤ pow2Z 477 := r_tr eta64_le_pow2Z_z (pow2Z_le_of_le (by decide))
        have hsum := r_tr htsLeHi (r_add_le h1 he)
        rw [← r_two_mul, show (2 : Rat) * pow2Z 477 = pow2Z 478 by rw [← pow2Z_add_one]; rfl]
          at hsum
        exact r_tr hsum (pow2Z_le_of_le (by decide))
      have hHalfW : (f64ValRat hiT - f64ValRat loT) / 2 + δm ≤
          51 / 10 * u64 * f64ValRat tHi + 2 * eta64 := by
        have h2u : 2 + u64 ≤ 201 / 100 := by
          rw [show (201 / 100 : Rat) = 2 + 1 / 100 by rw [r_nadd_q 2 1 100 201 rfl]]
          exact r_al (by
            have h := r_u_mul_le 1 1 100 rfl; rwa [Rat.one_mul] at h)
        have hδBd : δm ≤ (201 / 100) * u64 * f64ValRat tHi + eta64 :=
          r_ar (r_mr (r_mr h2u r_u_nn) htHiNN)
        have huT : 0 ≤ u64 * f64ValRat tHi := r_mn r_u_nn htHiNN
        rcases hExit with rfl | hBrk
        · have h52 : f64ValRat tHi / pow2Nat 52 = 2 * u64 * f64ValRat tHi := by
            unfold u64
            have h53 : pow2Z (-53) = 1 / ((2 ^ 53 : Nat) : Rat) := pow2Z_neg_nat_eq 53 (by decide)
            have h52' : pow2Nat 52 = ((2 ^ 52 : Nat) : Rat) := pow2Nat_eq_natCast 52
            have hpow2 : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 : Nat) : Rat) := by
              rw [show 2 ^ 53 = 2 * 2 ^ 52 by rw [Nat.pow_succ, Nat.mul_comm], Rat.natCast_mul]; rfl
            have hne : ((2 ^ 52 : Nat) : Rat) ≠ 0 :=
              Rat.ne_of_gt (by rw [← h52']; exact pow2Nat_pos 52)
            rw [h53, h52', hpow2, ← r_div_div_eq r_two_ne hne,
              show 2 * (1 / 2 / ((2 ^ 52 : Nat) : Rat)) * f64ValRat tHi =
                (2 * (1 / 2)) * (f64ValRat tHi / ((2 ^ 52 : Nat) : Rat)) by
                simp only [Rat.div_def]; ac_rfl,
              Rat.mul_comm 2, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
          rw [h52] at hwidth
          have hw2 := rat_div_le_div_of_nonneg_right hwidth r_two_pos
          rw [← r_add_div, show 2 * u64 * f64ValRat tHi / 2 = u64 * f64ValRat tHi by
            rw [show 2 * u64 * f64ValRat tHi = (u64 * f64ValRat tHi) * 2 by ac_rfl,
              Rat.mul_div_cancel r_two_ne],
            Rat.mul_comm 2 δm, Rat.mul_div_cancel r_two_ne] at hw2
          have hstep := r_tr (r_ar (c := δm) hw2) (by
            rw [Rat.add_assoc (u64 * f64ValRat tHi), ← r_two_mul δm]
            exact r_al (r_ml hδBd (r_nle 0 2 rfl)))
          refine r_tr hstep ?_
          rw [Rat.mul_add 2, ← Rat.add_assoc, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
            show u64 * f64ValRat tHi + 2 * (201 / 100) * u64 * f64ValRat tHi =
              (1 + 402 / 100) * (u64 * f64ValRat tHi) by
              rw [Rat.mul_assoc (2 * (201 / 100)), Rat.add_mul (1 : Rat), Rat.one_mul,
                show (2 : Rat) * (201 / 100) = 402 / 100 by
                  rw [Rat.div_def, ← Rat.mul_assoc, r_nmul 2 201 402 rfl, ← Rat.div_def]],
            r_nadd_q 1 402 100 502 rfl, Rat.mul_assoc (51 / 10)]
          exact r_ar (r_mr (r_qle 502 100 51 10 rfl) huT)
        · have h2d : 2 * δm ≤ 51 / 10 * u64 * f64ValRat tHi + 2 * eta64 := by
            refine r_tr (r_ml hδBd (r_nle 0 2 rfl)) ?_
            rw [Rat.mul_add 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
              show (2 : Rat) * (201 / 100) = 402 / 100 by
                rw [Rat.div_def, ← Rat.mul_assoc, r_nmul 2 201 402 rfl, ← Rat.div_def],
              Rat.mul_assoc (402 / 100), Rat.mul_assoc (51 / 10)]
            exact r_ar (r_mr (r_qle 402 100 51 10 rfl) huT)
          rcases hBrk with h1 | h2 | h3
          · have hloD : (f64ValRat hiT - f64ValRat loT) / 2 ≤ δm := by
              have h := r_ar (c := (f64ValRat loT + f64ValRat hiT) / 2) (rat_abs_le_iff.mp hδmHi).1
              rw [Rat.sub_eq_add_neg (f64ValRat tStar), Rat.add_assoc, Rat.neg_add_cancel,
                Rat.add_zero] at h
              have h3 := r_ar (c := δm - f64ValRat loT) (r_tr h h1)
              rw [show -δm + (f64ValRat loT + f64ValRat hiT) / 2 + (δm - f64ValRat loT) =
                  (f64ValRat loT + f64ValRat hiT) / 2 - f64ValRat loT by
                  simp only [Rat.sub_eq_add_neg]
                  rw [show -δm + (f64ValRat loT + f64ValRat hiT) / 2 + (δm + -f64ValRat loT) =
                    (-δm + δm) + ((f64ValRat loT + f64ValRat hiT) / 2 + -f64ValRat loT) by ac_rfl,
                    Rat.neg_add_cancel, Rat.zero_add], r_mid_lo,
                show f64ValRat loT + (δm - f64ValRat loT) = δm by
                  rw [Rat.sub_eq_add_neg, show f64ValRat loT + (δm + -f64ValRat loT) =
                    (f64ValRat loT + -f64ValRat loT) + δm by ac_rfl,
                    Rat.add_neg_cancel, Rat.zero_add]] at h3
              exact h3
            exact r_tr (by rw [r_two_mul]; exact r_ar hloD) h2d
          · have hhiD : (f64ValRat hiT - f64ValRat loT) / 2 ≤ δm := by
              have h := r_tr h2 (r_le_add_comm_of_sub (rat_abs_le_iff.mp hδmHi).2)
              have h3 := r_sub_le_of_le_add h
              rwa [r_mid_hi] at h3
            exact r_tr (by rw [r_two_mul]; exact r_ar hhiD) h2d
          · exact absurd (r_tr htsLo h3) (Rat.not_le.mpr (pow2Z_pos (-400)))
      have h51tHi : (51 / 10) * u64 * f64ValRat tHi + 2 * eta64 ≤
          (6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
        have hm := r_ml htHiSmall (r_mn (r_qnn 51 10 rfl) r_u_nn)
        rw [Rat.mul_add] at hm
        have h1 : (51 / 10) * u64 * ((101 / 100) * R.T0_sgl) ≤ 6 * u64 * R.T0_sgl := by
          rw [show (51 / 10) * u64 * ((101 / 100) * R.T0_sgl) =
            ((51 / 10) * (101 / 100)) * (u64 * R.T0_sgl) by ac_rfl,
            r_qmul_q 51 10 101 100 5151 1000 rfl, Rat.mul_assoc 6]
          exact r_mr (r_qle_n 5151 1000 6 rfl) (r_mn r_u_nn (Rat.le_of_lt R.T0_sgl_pos))
        have h2 : (51 / 10) * u64 * ((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) ≤
            (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
          have ha : (51 / 10) * u64 ≤ 1 := by
            have h := r_mr (r_qle_n 51 10 6 rfl) r_u_nn
            exact r_tr h (r_tr (r_u_mul_le 6 1 1 rfl) (r_qle_n 1 1 1 rfl))
          exact r_le_one_mul ha (r_mn (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))
            R.γ_sgl_rel_nonneg)
        have h24 : 2 * eta64 ≤ 4 * eta64 := r_mr (r_nle 2 4 rfl) r_e_nn
        have hsum := r_add_le (r_tr hm (r_add_le h1 h2)) h24
        rwa [show 6 * u64 * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel + 4 * eta64 =
          (6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel by ac_rfl]
          at hsum
      have hW51 := r_tr hHalfW h51tHi
      refine ⟨htsLo, hts480, ?_⟩
      have hT0nn : 0 ≤ R.T0_sgl * R.γ_sgl_rel := r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
      have h100nn : 0 ≤ R.T0_sgl / pow2Nat 100 :=
        rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
      have ⟨hδ1, hδ2⟩ := rat_abs_le_iff.mp hδmHi
      rw [rat_abs_le_iff]; constructor
      · have h1 : f64ValRat hiT - ((f64ValRat hiT - f64ValRat loT) / 2 + δm) ≤ f64ValRat tStar := by
          have ha := r_ar (c := (f64ValRat loT + f64ValRat hiT) / 2) hδ1
          rw [Rat.sub_eq_add_neg (f64ValRat tStar), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
            at ha
          rwa [show -δm + (f64ValRat loT + f64ValRat hiT) / 2 =
              f64ValRat hiT - ((f64ValRat hiT - f64ValRat loT) / 2 + δm) by
            rw [← r_mid_hi (f64ValRat loT) (f64ValRat hiT)]
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show f64ValRat hiT + (-f64ValRat hiT + (f64ValRat loT + f64ValRat hiT) / 2 + -δm) =
              (f64ValRat hiT + -f64ValRat hiT) + (-δm + (f64ValRat loT + f64ValRat hiT) / 2) by
              ac_rfl, Rat.add_neg_cancel, Rat.zero_add]] at ha
        have haEq : aEx = bEx - R.T0_sgl / pow2Nat 100 := by
          rw [← hdiff]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show bEx + (-bEx + aEx) = (bEx + -bEx) + aEx by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]
        rw [haEq] at hhiBd
        have hhiLo : bEx - R.T0_sgl / pow2Nat 100 -
            ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ≤ f64ValRat hiT := by
          have h := r_ar (c := -(((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel))
            hhiBd
          rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h
        have hstep := r_tr (r_sub_le hhiLo hW51) h1
        have hsub := r_ar (c := -bEx) hstep
        rw [← Rat.sub_eq_add_neg (f64ValRat tStar)] at hsub
        refine r_tr ?_ hsub
        rw [show bEx - R.T0_sgl / pow2Nat 100 -
              ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel -
              ((6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) +
              -bEx =
            -((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              ((1 / 2) * R.T0_sgl * R.γ_sgl_rel + (R.M_w / R.ρMin) * R.γ_sgl_rel)) by
          rw [Rat.add_mul ((1 / 2) * R.T0_sgl)]
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]
          rw [show bEx + -(R.T0_sgl / pow2Nat 100) +
              (-((1 / 2) * R.T0_sgl * R.γ_sgl_rel) + -((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel)) +
              (-(6 * u64 * R.T0_sgl) + -(4 * eta64) + -((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel)) +
              -bEx =
            (bEx + -bEx) + (-(6 * u64 * R.T0_sgl) + -(4 * eta64) + -(R.T0_sgl / pow2Nat 100) +
              (-((1 / 2) * R.T0_sgl * R.γ_sgl_rel) +
                (-((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) +
                  -((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel)))) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add,
            show -((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) +
                -((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) = -((R.M_w / R.ρMin) * R.γ_sgl_rel) by
              rw [← Rat.neg_add, Rat.mul_assoc (1 / 2), r_half_add_half]]]
        refine Rat.neg_le_neg (r_al (by
          rw [Rat.add_mul R.T0_sgl]
          exact r_ar (by
            rw [Rat.mul_assoc (1 / 2)]; exact r_le_one_mul (r_qle_n 1 2 1 rfl) hT0nn)))
      · have h1 : f64ValRat tStar ≤ f64ValRat loT + ((f64ValRat hiT - f64ValRat loT) / 2 + δm) := by
          have ha := r_le_add_comm_of_sub hδ2
          rwa [show (f64ValRat loT + f64ValRat hiT) / 2 + δm =
              f64ValRat loT + ((f64ValRat hiT - f64ValRat loT) / 2 + δm) by
            rw [← r_mid_lo (f64ValRat loT) (f64ValRat hiT)]
            simp only [Rat.sub_eq_add_neg]
            rw [show f64ValRat loT + ((f64ValRat loT + f64ValRat hiT) / 2 + -f64ValRat loT + δm) =
              (f64ValRat loT + -f64ValRat loT) + ((f64ValRat loT + f64ValRat hiT) / 2 + δm) by
              ac_rfl, Rat.add_neg_cancel, Rat.zero_add]] at ha
        have hstep0 := r_tr h1 (r_add_le hloBd hW51)
        rw [Rat.add_assoc bEx] at hstep0
        have hstep := r_sub_le_of_le_add hstep0
        refine r_tr hstep ?_
        rw [show (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel +
            ((6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) =
          (6 * u64 * R.T0_sgl + 4 * eta64) + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel by
          rw [Rat.add_mul R.T0_sgl, Rat.add_mul R.T0_sgl,
            show R.T0_sgl * R.γ_sgl_rel + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel +
                ((6 * u64 * R.T0_sgl + 4 * eta64) + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel) =
              (6 * u64 * R.T0_sgl + 4 * eta64) + (R.T0_sgl * R.γ_sgl_rel +
                ((1 / 2) * ((R.M_w / R.ρMin) * R.γ_sgl_rel) +
                  (1 / 2) * ((R.M_w / R.ρMin) * R.γ_sgl_rel))) by
              rw [Rat.mul_assoc (1 / 2) (R.M_w / R.ρMin)]; ac_rfl, r_half_add_half]]
        exact r_ar (r_le_add_r h100nn)
    · exact Or.inr ⟨f64ValRat hiT, htsLeHi, hTiny⟩

/-! ## 2. Closed-Form `uniform_unb` & `zero_in_box ∧ s_norm ≤ gw` Accuracy (`≤ R.ε_sgl`) -/

private theorem sgl_softEx_normSq_le {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {Lg : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β) :
    rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) ≤
      ratSq ((P.p : Rat) * R.M_z) := by
  have hzBd := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1
  have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.M_z := by
    rw [← P.rangeSum_const_eq_size gF]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.M_z_nonneg]
    exact r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) (hzBd j)
  have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) :=
    r_tr (Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF))
      (by unfold ratSq; exact r_one_le_mul (Rat.natCast_le_natCast.mpr P.hp.1) r_nn)
  rw [r_sq_mul]
  exact r_tr h1 (r_mr hszP2 (ratSq_nonneg R.M_z))

private theorem sgl_sDiff_div_le_eta {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sLo sHi d : Rat} (hsDiff : sHi - sLo = (P.p : Rat) * R.M_z / pow2Nat 1600)
    (hdGe : R.ρMin ≤ d) :
    (sHi - sLo) / d ≤ eta64 := by
  have hdPos : 0 < d := r_lt_le R.hρMinPos hdGe
  rw [hsDiff, rat_div_le_iff hdPos]
  have hpow := tier2_pow2_bounds R
  have hpMz : (P.p : Rat) * R.M_z ≤ pow2Z 422 :=
    pow2Z_mul_le_z r_nn R.M_z_nonneg (dim_le_pow2Z20_z P.hp.2) hpow.2.2.2.2.2.1 (c := 422)
      (by decide)
  have hdiv1 := rat_div_le_div_of_nonneg_right hpMz (pow2Nat_pos 1600)
  have hdiv2 := pow2Z_div_pow2Nat_le 422 1600 (-1125) (by decide)
  have hηd : pow2Z (-1125) ≤ eta64 * d := by
    have h1 := r_ml (r_tr R.hNoOverflow.2.2.2.2.2.2.1 hdGe) r_e_nn
    rwa [show eta64 * pow2Z (-50) = pow2Z (-1125) by unfold eta64; rw [← pow2Z_add]; rfl] at h1
  exact r_tr hdiv1 (r_tr hdiv2 hηd)

private theorem sgl_sz_eS_div_le {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF) {d : Rat} (hdGe : R.ρMin ≤ d) :
    ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / d ≤
      (1 / 4) * (R.M_w / R.ρMin) * ((4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) := by
  have hdPos : 0 < d := r_lt_le R.hρMinPos hdGe
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  have heSnn : 0 ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := r_an R.δ_z_nonneg (r_mn r_u_nn (r_mz_dz_nn R))
  have hnum : R.δ_z + u64 * (R.M_z + R.δ_z) ≤
      R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) :=
    r_tr (r_al (by
        have h := r_one_le_mul (r_nle 1 16 rfl) (r_mn r_u_nn (r_mz_dz_nn R))
        rwa [← Rat.mul_assoc] at h))
      (r_le_add_r (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))
  have hXnn : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) := r_tr heSnn hnum
  have h1 := rat_div_le_div_of_nonneg_right (rat_mul_le_mul_nn r_nn heSnn hszLeP hnum) hdPos
  have h2 := r_div_le_div_inv (r_mn (r_nn (n := P.p)) hXnn) R.hρMinPos hdGe
  have h1w : 1 ≤ R.M_w / R.wMin := by
    have h := rat_div_le_div_of_nonneg_right
      (r_tr (R.hgwLo gF hkind hgwPos) (R.hgwHi gF)) R.hwMinPos
    rwa [show R.wMin / R.wMin = 1 by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt R.hwMinPos)]] at h
  have h3 := r_one_le_mul h1w (rat_div_nonneg (r_mn (r_nn (n := P.p)) hXnn) R.hρMinPos)
  refine r_tr h1 (r_tr h2 (r_tr h3 ?_))
  have h14 : (1 : Rat) * (4 : Rat)⁻¹ * 4 = 1 := by rw [← Rat.div_def, r_qmul_n 1 4 4 1 rfl]
  simp only [Rat.div_def]
  rw [show (1 : Rat) * (4 : Rat)⁻¹ * (R.M_w * R.ρMin⁻¹) *
      (4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
        R.wMin⁻¹) =
    ((1 : Rat) * (4 : Rat)⁻¹ * 4) * (R.M_w * R.wMin⁻¹ * ((P.p : Rat) *
      (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) * R.ρMin⁻¹)) by ac_rfl,
    h14, Rat.one_mul]
  exact Rat.le_refl

private theorem sgl_small_sNorm_bEx_le {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    (hNormLeS : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j))) /
          ratSq (R.ρMin + P.gWeight gF / t))
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hsNormLeGw : f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF) :
    bEx ≤ 4 * eta64 + R.T0_sgl / pow2Nat 100 + (R.M_w / R.ρMin) * R.γ_sgl_rel := by
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (Nat.le_trans (Nat.sub_le _ _) hg1p)
  have hpM := P.hp.2
  let sEx : Fin P.p → Rat := fun j =>
    ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  let S_sq := rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (sEx j))
  have hSnn : 0 ≤ S_sq := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  have hTopS : S_sq ≤ ratSq ((P.p : Rat) * R.M_z) := sgl_softEx_normSq_le R gF hLgNN hLgLe hBox hβBd
  obtain ⟨sLo, sHi, hsLo0, hsLoHi, _, hsDiff, hsLoSq, hsHiSq⟩ :=
    sgl_ratSqrtBracket_exists hSnn (r_mn r_nn R.M_z_nonneg) hTopS 1600
  have heSnn : 0 ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := r_an R.δ_z_nonneg (r_mn r_u_nn (r_mz_dz_nn R))
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hsSqF hsSqNN hsSqLe heSnn hsjErr hLo hHi
  rcases hsq with ⟨_, hrtNN, _, hDn⟩
  have h6puNN : 0 ≤ 6 * (P.p : Rat) * u64 := r_mn (r_mn (r_nle 0 6 rfl) r_nn) r_u_nn
  have hsLoLe : sLo ≤ (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) := by
    by_cases hbig : pow2Z (-450) ≤ f64ValRat (f64Sqrt sSq)
    · have h1 := (hDn sLo hsLo0 hsLoSq).2 hbig
      exact r_tr h1 (r_ar (r_ml hsNormLeGw (r_an (r_nle 0 1 rfl) h6puNN)))
    · have h1 := (hDn sLo hsLo0 hsLoSq).1
      have hgw50 : pow2Z (-50) ≤ P.gWeight gF :=
        r_tr R.hNoOverflow.2.2.2.2.2.2.2.1 (R.hgwLo gF hkind hgwPos)
      have hsmall : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) + pow2Z (-520) ≤
          (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF := by
        have h4pu : (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) ≤ 2 * pow2Z (-450) := by
          have hpu := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn (dim_le_pow2Z20_z hpM) u64_le_pow2Z_z
            (c := -33) (by decide)
          have h4 := r_ml (r_tr hpu (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(3 : Nat))))
            (r_nle 0 4 rfl)
          rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 3 (by decide), r_mul_one_div] at h4
          exact rat_mul_le_mul_nn
            (r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn)) hrtNN
            (by rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr h4 (r_qle_n 4 (2 ^ 3) 1 rfl)))
            (Rat.le_of_lt (Rat.not_le.mp hbig))
        have h3 : 2 * pow2Z (-450) + pow2Z (-450) ≤ pow2Z (-50) := by
          rw [show 2 * pow2Z (-450) + pow2Z (-450) = 3 * pow2Z (-450) by
            rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
          exact r_tr (r_mr (r_nle 3 4 rfl) (Rat.le_of_lt (pow2Z_pos (-450))))
            (by rw [r_p2_mul4_eq]; exact pow2Z_le_of_le (by decide))
        have hgwGe : P.gWeight gF ≤ (1 + 6 * (P.p : Rat) * u64) * P.gWeight gF :=
          r_one_le_mul (r_le_add_r h6puNN) (Rat.le_of_lt hgwPos)
        exact r_tr (r_add_le h4pu (pow2Z_le_of_le (by decide))) (r_tr h3 (r_tr hgw50 hgwGe))
      rw [show (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) + pow2Z (-520) =
        ((1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) + pow2Z (-520)) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) by ac_rfl] at h1
      exact r_tr h1 (r_ar hsmall)
  have haLe : aEx ≤ (sHi - sLo) / R.ρMin +
      (6 * (P.p : Rat) * u64 * P.gWeight gF +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin := by
    by_cases haP : 0 < aEx
    · have hdenPos : 0 < R.ρMin + P.gWeight gF / aEx :=
        r_lt_le R.hρMinPos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) haP))
      have hSdiv : S_sq / ratSq (R.ρMin + P.gWeight gF / aEx) ≤
          ratSq (sHi / (R.ρMin + P.gWeight gF / aEx)) := by
        have h1 := rat_div_le_div_of_nonneg_right hsHiSq
          (show 0 < ratSq (R.ρMin + P.gWeight gF / aEx) from rat_mul_pos hdenPos hdenPos)
        rwa [ratSq_div sHi _ (Rat.ne_of_gt hdenPos)] at h1
      have haLeFrac : aEx ≤ sHi / (R.ρMin + P.gWeight gF / aEx) :=
        rat_le_of_sq_le ha0 (rat_div_nonneg (r_tr hsLo0 hsLoHi) hdenPos)
          (r_tr (Rat.le_of_lt (haOk haP)) (r_tr (hNormLeS aEx haP) hSdiv))
      rw [rat_le_div_iff hdenPos, Rat.mul_add,
        show aEx * (P.gWeight gF / aEx) = P.gWeight gF by
          rw [Rat.mul_comm, r_div_mul_cancel (Rat.ne_of_gt haP)]] at haLeFrac
      have hsHiLe : sHi ≤ (sHi - sLo) + (P.gWeight gF + (6 * (P.p : Rat) * u64 * P.gWeight gF +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)))) := by
        have h := r_al (c := sHi - sLo) hsLoLe
        rwa [show sHi - sLo + sLo = sHi by
            rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero],
          Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_assoc (P.gWeight gF)] at h
      have hdiff1 : aEx * R.ρMin ≤ (sHi - sLo) +
          (6 * (P.p : Rat) * u64 * P.gWeight gF +
            ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) := by
        have h := r_ar (c := -P.gWeight gF) (r_tr haLeFrac hsHiLe)
        rwa [Rat.add_assoc (aEx * R.ρMin), Rat.add_neg_cancel, Rat.add_zero,
          show sHi - sLo + (P.gWeight gF + (6 * (P.p : Rat) * u64 * P.gWeight gF +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)))) +
              -P.gWeight gF =
            (sHi - sLo) + (6 * (P.p : Rat) * u64 * P.gWeight gF +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) +
              (P.gWeight gF + -P.gWeight gF) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero] at h
      have hdiv := rat_div_le_div_of_nonneg_right hdiff1 R.hρMinPos
      rwa [Rat.mul_div_cancel (Rat.ne_of_gt R.hρMinPos), ← r_add_div] at hdiv
    · rw [Rat.le_antisymm (Rat.not_lt.mp haP) ha0]
      exact r_an (rat_div_nonneg (r_sub_nn hsLoHi) R.hρMinPos)
        (rat_div_nonneg (r_an (r_mn h6puNN (Rat.le_of_lt hgwPos)) (r_mn r_nn heSnn)) R.hρMinPos)
  have hsDiffLe : (sHi - sLo) / R.ρMin ≤ eta64 :=
    sgl_sDiff_div_le_eta R hsDiff Rat.le_refl
  have hMainLe : (6 * (P.p : Rat) * u64 * P.gWeight gF +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / R.ρMin ≤
      (R.M_w / R.ρMin) * R.γ_sgl_rel := by
    rw [← r_add_div]
    have h1 : 6 * (P.p : Rat) * u64 * P.gWeight gF / R.ρMin ≤
        (R.M_w / R.ρMin) * (16 * (P.p : Rat) * u64) := by
      have hm := rat_div_le_div_of_nonneg_right (r_ml (R.hgwHi gF) h6puNN) R.hρMinPos
      rw [show 6 * (P.p : Rat) * u64 * R.M_w / R.ρMin =
        (R.M_w / R.ρMin) * (6 * (P.p : Rat) * u64) by simp only [Rat.div_def]; ac_rfl] at hm
      exact r_tr hm (r_ml (r_mr (r_mr (r_nle 6 16 rfl) r_nn) r_u_nn)
        (rat_div_nonneg R.hMw R.hρMinPos))
    have h2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.M_w / R.ρMin) * ((4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) := by
      have hA := sgl_sz_eS_div_le R gF hkind hgwPos (d := R.ρMin) Rat.le_refl
      refine r_tr hA ?_
      rw [Rat.mul_assoc (1 / 4)]
      exact r_le_one_mul (r_qle_n 1 4 1 rfl) (r_mn (rat_div_nonneg R.hMw R.hρMinPos)
        (rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) r_nn)
          (r_an (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R)))
            (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))) R.hwMinPos))
    unfold Tier2BlockRegime.γ_sgl_rel
    rw [Rat.mul_add (R.M_w / R.ρMin), Rat.add_comm ((R.M_w / R.ρMin) * _)]
    exact r_add_le h1 h2
  have hbEq : bEx = aEx + R.T0_sgl / pow2Nat 100 := by
    rw [← hdiff, Rat.sub_eq_add_neg, show aEx + (bEx + -aEx) = (aEx + -aEx) + bEx by ac_rfl,
      Rat.add_neg_cancel, Rat.zero_add]
  rw [hbEq]
  have h1 := r_ar (c := R.T0_sgl / pow2Nat 100) (r_tr haLe (r_add_le hsDiffLe hMainLe))
  have h14 : eta64 ≤ 4 * eta64 := r_one_le_mul (r_nle 1 4 rfl) r_e_nn
  rw [show eta64 + (R.M_w / R.ρMin) * R.γ_sgl_rel + R.T0_sgl / pow2Nat 100 =
    eta64 + R.T0_sgl / pow2Nat 100 + (R.M_w / R.ρMin) * R.γ_sgl_rel by ac_rfl] at h1
  exact r_tr h1 (r_ar (r_ar h14))

/-- Discharges `zero_in_box = true ∧ s_norm ≤ gw` (`t_star = 0`, `nb_j = 0`):
`|0 - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`! -/
public theorem sgl_zeroBox_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hZeroBox : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hsNormLeGw : f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF) :
    optClamp (P.lo j) (P.hi j) 0 = 0 ∧
    (0 - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  have hcl0 : optClamp (P.lo j) (P.hi j) 0 = 0 :=
    optClamp_eq_self (hZeroBox j hj0 hj1).1 (hZeroBox j hj0 hj1).2
  refine ⟨hcl0, ?_⟩
  have hNormLeS : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) /
          ratSq (R.ρMin + P.gWeight gF / t) := by
    intro t ht
    have hdenPos : 0 < R.ρMin + P.gWeight gF / t :=
      r_lt_le R.hρMinPos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) ht))
    have hpull : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) /
          ratSq (R.ρMin + P.gWeight gF / t) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) /
            (R.ρMin + P.gWeight gF / t))) := by
      rw [← r_mul_one_div _ (ratSq _), Rat.mul_comm]
      unfold rangeSum; rw [← finSum_mul_left]
      refine finSum_congr fun k => ?_
      by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        rw [Rat.mul_comm, r_mul_one_div, ratSq_div _ _ (Rat.ne_of_gt hdenPos)]
      · simp only [hr, ↓reduceIte, Rat.mul_zero]
    rw [hpull]
    refine rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le ?_
    unfold UnifiedProb.sglProxCoord
    have hcl := optClamp_abs_le_of_zero_in_box (P.hbox k) (hZeroBox k hk0 hk1)
      (u := ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) /
        (Lg + P.rho k + P.gWeight gF / t))
    have hdk : R.ρMin + P.gWeight gF / t ≤ Lg + P.rho k + P.gWeight gF / t :=
      r_ar (r_tr (R.hrhoLo k) (r_le_add_l hLgNN))
    have hdkPos : 0 < Lg + P.rho k + P.gWeight gF / t := r_lt_le hdenPos hdk
    rw [r_abs_div_pos hdkPos] at hcl; rw [r_abs_div_pos hdenPos]
    exact r_tr hcl (r_div_le_div_inv (rat_abs_nonneg _) hdenPos hdk)
  have hbLe := sgl_small_sNorm_bEx_le R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd ha0 hdiff haOk
    hNormLeS hsSqF hsSqNN hsSqLe hsjErr hLo hHi hsNormLeGw
  have hbPos : 0 < bEx := r_le_lt ha0 hab
  have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ (R.M_z / R.wMin) * bEx := by
    unfold UnifiedProb.sglProxCoord
    have hcl := optClamp_abs_le_of_zero_in_box (P.hbox j) (hZeroBox j hj0 hj1)
      (u := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) /
        (Lg + P.rho j + P.gWeight gF / bEx))
    have hdGe : R.wMin / bEx ≤ Lg + P.rho j + P.gWeight gF / bEx :=
      r_tr (rat_div_le_div_of_nonneg_right (R.hgwLo gF hkind hgwPos) hbPos)
        (r_le_add_l (Rat.le_of_lt (r_lt_le R.hρMinPos (r_tr (R.hrhoLo j) (r_le_add_l hLgNN)))))
    have hdPos : 0 < Lg + P.rho j + P.gWeight gF / bEx :=
      r_lt_le (rat_div_pos R.hwMinPos hbPos) hdGe
    rw [r_abs_div_pos hdPos] at hcl
    have hsLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
      r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
        ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
    have hm1 := rat_div_le_div_of_nonneg_right hsLe hdPos
    have hm2 := r_ml (rat_one_div_le_one_div (rat_div_pos R.hwMinPos hbPos) hdGe) R.M_z_nonneg
    rw [r_mul_one_div, r_div_inv_div (Rat.ne_of_gt R.hwMinPos) (Rat.ne_of_gt hbPos),
      Rat.mul_comm bEx] at hm2
    exact r_tr hcl (r_tr hm1 hm2)
  rw [show (0 : Rat) - P.sglProxCoord gF Lg β j bEx = -(P.sglProxCoord gF Lg β j bEx) by
      rw [Rat.sub_eq_add_neg, Rat.zero_add], rat_abs_neg]
  have hm := r_ml hbLe (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
  have h1 : 4 * eta64 + R.T0_sgl / pow2Nat 100 + (R.M_w / R.ρMin) * R.γ_sgl_rel ≤
      (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
    rw [Rat.add_mul R.T0_sgl]
    exact r_add_le
      (r_ar (r_le_add_l (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos))))
      (r_le_add_l (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg))
  have hm2 := r_ml h1 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
  have htail1 : 0 ≤ R.ε_elit + R.T0_sgl * R.γ_sgl_rel :=
    r_an R.ε_elit_nonneg (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg)
  have htail2 : 0 ≤ (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) :=
    r_an (rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R)))
      R.hρMinPos) (Rat.le_of_lt (pow2Z_pos (-330)))
  unfold Tier2BlockRegime.ε_sgl
  refine r_tr hwLe (r_tr hm (r_tr hm2 ?_))
  rw [show R.ε_elit + R.M_z / R.wMin *
        ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
          (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
      R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
    (R.ε_elit + R.T0_sgl * R.γ_sgl_rel +
      ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330))) +
      (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) by ac_rfl]
  exact r_le_add_l (r_an htail1 htail2)


/-- Pure IEEE-754 accuracy for `scale = (1.0 - gw / s_norm) / (Lg + rho0)` when `s_norm > gw`. -/
private theorem sgl_unb_scale_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {LgW gwW rho0W sNorm : BitVec 64} {Lg rho0 : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrho0F : f64IsFinite rho0W = true) (hrho0V : f64ValRat rho0W = rho0)
    (hρ0Lo : R.ρMin ≤ rho0) (hρ0Hi : rho0 ≤ R.M_ρ)
    (hsNormF : f64IsFinite sNorm = true) (hGtR : P.gWeight gF < f64ValRat sNorm) :
    let q := f64Div gwW sNorm
    let num := f64Sub 0x3FF0000000000000#64 q
    let den := f64Add LgW rho0W
    let sc := f64Div num den
    let scEx := (1 - P.gWeight gF / f64ValRat sNorm) / (Lg + rho0)
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d sNorm)).isNaN = false ∧
    (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
      (unpackFloat .d q)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0W)).isNaN = false ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d num) (unpackFloat .d den)).isNaN = false ∧
    f64IsFinite sc = true ∧
    (f64ValRat sc - scEx).abs ≤ 7 * u64 / (Lg + rho0) + eta64 ∧
    (f64ValRat sc).abs ≤ (1 + 8 * u64) / (Lg + rho0) := by
  intro q num den sc scEx
  have hρLeA : R.ρMin ≤ Lg + rho0 := r_tr hρ0Lo (r_le_add_l hLgNN)
  have hApos : 0 < Lg + rho0 := r_lt_le R.hρMinPos hρLeA
  have hAne : Lg + rho0 ≠ 0 := Rat.ne_of_gt hApos
  have hsNormPos : 0 < f64ValRat sNorm := r_lt_le hgwPos (Rat.le_of_lt hGtR)
  have hsNormNe : f64ValRat sNorm ≠ 0 := Rat.ne_of_gt hsNormPos
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF hsNormF hsNormNe
  have hqValLe1 : P.gWeight gF / f64ValRat sNorm ≤ 1 := by
    rw [rat_div_le_iff hsNormPos, Rat.one_mul]; exact Rat.le_of_lt hGtR
  have hqValNN : 0 ≤ P.gWeight gF / f64ValRat sNorm :=
    rat_div_nonneg (Rat.le_of_lt hgwPos) hsNormPos
  have h1mqNN : 0 ≤ 1 - P.gWeight gF / f64ValRat sNorm := r_sub_nn hqValLe1
  have hqF : f64IsFinite q = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hqNO ?_
    rw [hgwV, rat_abs_of_nn hqValNN]
    exact pow2Z_le_lt_maxFinP_z (by rw [pow2Z_zero]; exact hqValLe1) (by decide)
  have hqMix := fdiv_mixedRnErr hgwF hsNormF hsNormNe hqF
  unfold MixedRnErr at hqMix; rw [hgwV, rat_abs_of_nn hqValNN] at hqMix
  have heU : eta64 ≤ (1 / 4) * u64 := by
    unfold eta64 u64
    have h1 := pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -55)
    have h53 : (1 / 4 : Rat) * pow2Z (-53) = pow2Z (-55) := by
      rw [show pow2Z (-53) = 4 * pow2Z (-55) by rw [r_p2_mul4_eq]; rfl,
        ← Rat.mul_assoc, r_qmul_n 1 4 4 1 rfl, Rat.one_mul]
    rw [h53]; exact h1
  have hqErr : (f64ValRat q - P.gWeight gF / f64ValRat sNorm).abs ≤ u64 + eta64 :=
    r_tr hqMix (r_ar (by have h := r_ml hqValLe1 r_u_nn; rwa [Rat.mul_one] at h))
  have hqErr54 : (f64ValRat q - P.gWeight gF / f64ValRat sNorm).abs ≤ (5 / 4) * u64 := by
    have h := r_tr hqErr (r_al heU)
    rwa [show u64 + (1 / 4) * u64 = (5 / 4) * u64 by
      rw [← r_nadd_q 1 1 4 5 rfl, Rat.add_mul, Rat.one_mul]] at h
  have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow f64IsFinite_one_sgl hqF
  have hnumF : f64IsFinite num = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hnumNO ?_
    rw [f64ValRat_one_sgl]
    have hqAbs : (f64ValRat q).abs ≤ 2 := by
      have ht := r_tr (r_tri_abs (f64ValRat q) (P.gWeight gF / f64ValRat sNorm))
        (by rw [rat_abs_of_nn hqValNN]; exact r_add_le hqErr54 hqValLe1)
      have h54 : (5 / 4) * u64 ≤ 1 :=
        r_tr (r_mr (r_qle_n 5 4 2 rfl) r_u_nn) (r_tr (r_u_mul_le 2 1 1 rfl) (r_qle_n 1 1 1 rfl))
      rw [← r_nadd 1 1 2 rfl]; exact r_tr ht (r_ar h54)
    have htri := rat_abs_add_le (1 : Rat) (-f64ValRat q)
    rw [← Rat.sub_eq_add_neg, rat_abs_neg, rat_abs_of_nn (r_nle 0 1 rfl)] at htri
    exact pow2Z_le_lt_maxFinP_z (r_tr (r_tr htri (r_al hqAbs)) (by
      rw [r_nadd 1 2 3 rfl, pow2Z_nat_eq 2]; exact r_nle 3 4 rfl)) (by decide)
  have hnumRel := fsub_exact_subnormal_relErr f64IsFinite_one_sgl hqF hnumF
  rw [f64ValRat_one_sgl] at hnumRel
  have hnumErr : (f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)).abs ≤ 3 * u64 := by
    have htri1 := r_tri_sub (f64ValRat num) (1 - f64ValRat q) (1 - P.gWeight gF / f64ValRat sNorm)
    rw [show (1 - f64ValRat q) - (1 - P.gWeight gF / f64ValRat sNorm) =
        -(f64ValRat q - P.gWeight gF / f64ValRat sNorm) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show 1 + -f64ValRat q + (-1 + P.gWeight gF / f64ValRat sNorm) =
          (1 + -1) + (-f64ValRat q + P.gWeight gF / f64ValRat sNorm) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add], rat_abs_neg] at htri1
    have h1mAbs : (1 - f64ValRat q).abs ≤ 3 / 2 := by
      have ht := r_tri_abs (1 - f64ValRat q) (1 - P.gWeight gF / f64ValRat sNorm)
      rw [show (1 - f64ValRat q) - (1 - P.gWeight gF / f64ValRat sNorm) =
          -(f64ValRat q - P.gWeight gF / f64ValRat sNorm) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show 1 + -f64ValRat q + (-1 + P.gWeight gF / f64ValRat sNorm) =
            (1 + -1) + (-f64ValRat q + P.gWeight gF / f64ValRat sNorm) by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add], rat_abs_neg, rat_abs_of_nn h1mqNN] at ht
      have h54 : (5 / 4) * u64 ≤ 1 / 2 :=
        r_tr (r_mr (r_qle_n 5 4 2 rfl) r_u_nn) (r_u_mul_le 2 1 2 rfl)
      have hsum := r_tr ht (r_add_le (r_tr hqErr54 h54) (r_sub_le_self hqValNN))
      rwa [Rat.add_comm, r_nadd_q 1 1 2 3 rfl] at hsum
    have hsum := r_tr htri1 (r_add_le (r_tr hnumRel (r_ml h1mAbs r_u_nn)) hqErr54)
    refine r_tr hsum ?_
    rw [Rat.mul_comm u64, ← Rat.add_mul,
      show (3 / 2 : Rat) + 5 / 4 = 11 / 4 by
        rw [← r_qeq_q 6 4 3 2 rfl, r_add_div, r_nadd 6 5 11 rfl]]
    exact r_mr (r_qle_n 11 4 3 rfl) r_u_nn
  have ⟨hdenNN, hdenNO⟩ := fadd_nearestOrOverflow hLgF hrho0F
  have hA301 : Lg + rho0 ≤ pow2Z 301 := by
    have ⟨_, _, _, _, hMρb, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
    exact r_tr (r_add_le hLgLe hρ0Hi)
      (pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by decide) (by decide) (by decide))
  have hdenF : f64IsFinite den = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hdenNO ?_
    rw [hLgV, hrho0V, rat_abs_of_nn (Rat.le_of_lt hApos)]
    exact pow2Z_le_lt_maxFinP_z hA301 (by decide)
  have hdenRel := fadd_exact_subnormal_relErr hLgF hrho0F hdenF
  rw [hLgV, hrho0V, rat_abs_of_nn (Rat.le_of_lt hApos)] at hdenRel
  have hdenLo : (1 - u64) * (Lg + rho0) ≤ f64ValRat den := by
    have h := r_ar (c := Lg + rho0) (rat_abs_le_iff.mp hdenRel).1
    rwa [Rat.sub_eq_add_neg (f64ValRat den), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(u64 * (Lg + rho0)) + (Lg + rho0) = (1 - u64) * (Lg + rho0) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
  have h1muPos : 0 < 1 - u64 := r_sub_pos (r_le_lt u64_le_half_z (r_qlt_n 1 2 1 rfl))
  have hdenPos : 0 < f64ValRat den := r_lt_le (rat_mul_pos h1muPos hApos) hdenLo
  have hdenNe : f64ValRat den ≠ 0 := Rat.ne_of_gt hdenPos
  have ⟨hscNN, hscNO⟩ := fdiv_nearestOrOverflow hnumF hdenF hdenNe
  have hnumAbs : (f64ValRat num).abs ≤ 1 + 3 * u64 := by
    have ht := r_tri_abs (f64ValRat num) (1 - P.gWeight gF / f64ValRat sNorm)
    rw [rat_abs_of_nn h1mqNN] at ht
    have h := r_tr ht (r_add_le hnumErr (r_sub_le_self hqValNN))
    rwa [Rat.add_comm] at h
  have h6u : 6 * u64 ≤ 1 := r_tr (r_u_mul_le 6 1 1 rfl) (r_qle_n 1 1 1 rfl)
  have hinvDen : 1 / f64ValRat den ≤ (1 + 2 * u64) / (Lg + rho0) := by
    have h1 := rat_one_div_le_one_div (rat_mul_pos h1muPos hApos) hdenLo
    have h2 := r_mr (r_inv_one_sub_le r_u_nn u64_le_half_z) (rat_div_nonneg (r_nle 0 1 rfl) hApos)
    rw [r_one_div_mul_one_div (Rat.ne_of_gt h1muPos) hAne, r_mul_one_div] at h2
    exact r_tr h1 h2
  have hscDivAbs : (f64ValRat num / f64ValRat den).abs ≤ (1 + 6 * u64) / (Lg + rho0) := by
    rw [r_abs_div_pos hdenPos]
    have h1 := rat_div_le_div_of_nonneg_right hnumAbs hdenPos
    have h2 := r_ml hinvDen (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 3 rfl) r_u_nn))
    rw [r_mul_one_div,
      show (1 + 3 * u64) * ((1 + 2 * u64) / (Lg + rho0)) =
        (1 + 3 * u64) * (1 + 2 * u64) / (Lg + rho0) by simp only [Rat.div_def]; ac_rfl] at h2
    have hprod : (1 + 3 * u64) * (1 + 2 * u64) ≤ 1 + 6 * u64 := by
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (3 * u64), Rat.mul_one,
        show 3 * u64 * (2 * u64) = (6 * u64) * u64 by rw [← r_nmul 3 2 6 rfl]; ac_rfl]
      have hsum := r_al (c := 1 + 2 * u64) (r_al (c := 3 * u64) (r_le_one_mul h6u r_u_nn))
      rwa [show 1 + 2 * u64 + (3 * u64 + u64) = 1 + 6 * u64 by
        rw [← r_nadd 5 1 6 rfl, ← r_nadd 2 3 5 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        ac_rfl] at hsum
    exact r_tr h1 (r_tr h2 (rat_div_le_div_of_nonneg_right hprod hApos))
  have hscF : f64IsFinite sc = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hscNO ?_
    have hρ50 := R.hNoOverflow.2.2.2.2.2.2.1
    have h1 : (1 + 6 * u64) / (Lg + rho0) ≤ pow2Z 51 := by
      rw [rat_div_le_iff hApos]
      have ha := r_ml (r_tr hρ50 hρLeA) (Rat.le_of_lt (pow2Z_pos 51))
      rw [← pow2Z_add, show (51 : Int) + -50 = ((1 : Nat) : Int) by decide, pow2Z_nat_eq 1,
        show ((2 ^ 1 : Nat) : Rat) = 2 from rfl] at ha
      exact r_tr (by rw [← r_nadd 1 1 2 rfl]; exact r_al h6u) ha
    exact pow2Z_le_lt_maxFinP_z (r_tr hscDivAbs h1) (by decide)
  have hscMix := fdiv_mixedRnErr hnumF hdenF hdenNe hscF
  unfold MixedRnErr at hscMix
  have hscErr : (f64ValRat sc - scEx).abs ≤ 7 * u64 / (Lg + rho0) + eta64 := by
    have htri := r_tri_sub (f64ValRat sc) (f64ValRat num / f64ValRat den) scEx
    have hqDiff : (f64ValRat num / f64ValRat den - scEx).abs ≤ 5 * u64 / (Lg + rho0) := by
      have hde : f64ValRat num / f64ValRat den - scEx =
          (f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)) / f64ValRat den +
          (1 - P.gWeight gF / f64ValRat sNorm) * ((Lg + rho0) - f64ValRat den) /
            (f64ValRat den * (Lg + rho0)) := by
        dsimp only [scEx]; generalize 1 - P.gWeight gF / f64ValRat sNorm = qv
        rw [← r_mul_div_mul_r hdenNe hAne (a := f64ValRat num - qv), r_add_div,
          ← r_mul_div_mul_r hdenNe hAne (a := f64ValRat num),
          show qv / (Lg + rho0) = qv * f64ValRat den / (f64ValRat den * (Lg + rho0)) by
            rw [Rat.mul_comm (f64ValRat den), r_mul_div_mul_r hAne hdenNe],
          r_sub_div]
        congr 1; rw [r_sub_mul, r_mul_sub]
        simp only [Rat.sub_eq_add_neg]
        rw [show f64ValRat num * (Lg + rho0) + -(qv * (Lg + rho0)) +
            (qv * (Lg + rho0) + -(qv * f64ValRat den)) =
          (-(qv * (Lg + rho0)) + qv * (Lg + rho0)) +
            (f64ValRat num * (Lg + rho0) + -(qv * f64ValRat den)) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add]
      rw [hde]
      have ht := rat_abs_add_le
        ((f64ValRat num - (1 - P.gWeight gF / f64ValRat sNorm)) / f64ValRat den)
        ((1 - P.gWeight gF / f64ValRat sNorm) * ((Lg + rho0) - f64ValRat den) /
          (f64ValRat den * (Lg + rho0)))
      rw [r_abs_div_pos hdenPos, r_abs_div_pos (rat_mul_pos hdenPos hApos), rat_abs_mul,
        rat_abs_of_nn h1mqNN,
        show ((Lg + rho0) - f64ValRat den).abs = (f64ValRat den - (Lg + rho0)).abs by
          rw [← rat_abs_neg]; congr 1; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          ac_rfl] at ht
      have h1 := rat_div_le_div_of_nonneg_right hnumErr hdenPos
      have h2a := rat_mul_le_mul_nn h1mqNN (rat_abs_nonneg _) (r_sub_le_self hqValNN) hdenRel
      have h2 := rat_div_le_div_of_nonneg_right h2a (rat_mul_pos hdenPos hApos)
      rw [Rat.one_mul, r_mul_div_mul_r hdenNe hAne] at h2
      have h4sum := r_tr ht (r_add_le h1 h2)
      rw [r_add_div, show 3 * u64 + u64 = 4 * u64 by
        rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]] at h4sum
      have h4inv : 4 * u64 / f64ValRat den ≤ 5 * u64 / (Lg + rho0) := by
        have hm := r_ml hinvDen (r_mn (r_nle 0 4 rfl) r_u_nn)
        rw [r_mul_one_div, show 4 * u64 * ((1 + 2 * u64) / (Lg + rho0)) =
          (4 * (1 + 2 * u64)) * u64 / (Lg + rho0) by simp only [Rat.div_def]; ac_rfl] at hm
        have h45 : 4 * (1 + 2 * u64) ≤ 5 := by
          rw [Rat.mul_add 4, Rat.mul_one, ← Rat.mul_assoc, r_nmul 4 2 8 rfl, ← r_nadd 4 1 5 rfl]
          exact r_al (r_tr (r_u_mul_le 8 1 1 rfl) (r_qle_n 1 1 1 rfl))
        exact r_tr hm (rat_div_le_div_of_nonneg_right (r_mr h45 r_u_nn) hApos)
      exact r_tr h4sum h4inv
    have hu2 : u64 * ((1 + 6 * u64) / (Lg + rho0)) ≤ 2 * u64 / (Lg + rho0) := by
      have h1 := r_ml (rat_div_le_div_of_nonneg_right
        (show 1 + 6 * u64 ≤ 2 by rw [← r_nadd 1 1 2 rfl]; exact r_al h6u) hApos) r_u_nn
      rwa [show u64 * (2 / (Lg + rho0)) = 2 * u64 / (Lg + rho0) by
        simp only [Rat.div_def]; ac_rfl] at h1
    have hstep := r_tr htri
      (r_add_le (r_tr hscMix (r_ar (r_tr (r_ml hscDivAbs r_u_nn) hu2))) hqDiff)
    rwa [show 2 * u64 / (Lg + rho0) + eta64 + 5 * u64 / (Lg + rho0) =
      7 * u64 / (Lg + rho0) + eta64 by
      rw [show 2 * u64 / (Lg + rho0) + eta64 + 5 * u64 / (Lg + rho0) =
        (2 * u64 / (Lg + rho0) + 5 * u64 / (Lg + rho0)) + eta64 by ac_rfl,
        r_add_div, ← Rat.add_mul, r_nadd 2 5 7 rfl]] at hstep
  have hscAbs : (f64ValRat sc).abs ≤ (1 + 8 * u64) / (Lg + rho0) := by
    have hscExNN : 0 ≤ scEx := rat_div_nonneg h1mqNN hApos
    have hscExLe : scEx ≤ 1 / (Lg + rho0) :=
      rat_div_le_div_of_nonneg_right (r_sub_le_self hqValNN) hApos
    have ht := r_tri_abs (f64ValRat sc) scEx
    rw [rat_abs_of_nn hscExNN] at ht
    have hetaU : eta64 ≤ u64 / (Lg + rho0) := by
      rw [rat_le_div_iff hApos]
      have hm := r_ml hA301 r_e_nn
      rw [show eta64 * pow2Z 301 = pow2Z (-774) by unfold eta64; rw [← pow2Z_add]; rfl] at hm
      exact r_tr hm (by unfold u64; exact pow2Z_le_of_le (by decide))
    have hstep := r_tr ht (r_add_le (r_tr hscErr (r_al hetaU)) hscExLe)
    rwa [show 7 * u64 / (Lg + rho0) + u64 / (Lg + rho0) + 1 / (Lg + rho0) =
      (1 + 8 * u64) / (Lg + rho0) by
      rw [r_add_div, r_add_div, show 7 * u64 + u64 + 1 = 1 + 8 * u64 by
        rw [← r_nadd 7 1 8 rfl, Rat.add_mul, Rat.one_mul]; ac_rfl]] at hstep
  exact ⟨hqNN, hnumNN, hdenNN, hscNN, hscF, hscErr, hscAbs⟩

/-- Pure radius closeness `|(s_norm - gw) / (Lg + rho0) - bEx|` for `uniform_unb` when
`s_norm > gw` and `R.γ_sgl_rel < 1`. -/
private theorem sgl_unb_tFl_diff_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg rho0 aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hρ0Lo : R.ρMin ≤ rho0)
    (hUnb : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.rho j = rho0 ∧ P.lo j = none ∧ P.hi j = none)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sSq : BitVec 64} {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64))
    (hGtR : P.gWeight gF < f64ValRat (f64Sqrt sSq)) (hγLt1 : R.γ_sgl_rel < 1) :
    ((f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) - bEx).abs ≤
      eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (Nat.le_trans (Nat.sub_le _ _) hg1p)
  have hpM := P.hp.2
  have hρLeA : R.ρMin ≤ Lg + rho0 := r_tr hρ0Lo (r_le_add_l hLgNN)
  have hApos : 0 < Lg + rho0 := r_lt_le R.hρMinPos hρLeA
  have heSnn : 0 ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := r_an R.δ_z_nonneg (r_mn r_u_nn (r_mz_dz_nn R))
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hsSqF hsSqNN hsSqLe heSnn hsjErr hLo hHi
  rcases hsq with ⟨_, hsNormNN, hUp, hDn⟩
  let sEx : Fin P.p → Rat := fun j =>
    ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
  let S_sq := rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (sEx j))
  have hNormEq : ∀ t : Rat, 0 < t →
      P.sglProxNormSq gF Lg β t = S_sq / ratSq (Lg + rho0 + P.gWeight gF / t) := by
    intro t ht
    have hdPos : 0 < Lg + rho0 + P.gWeight gF / t :=
      r_lt_le hApos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) ht))
    rw [← r_mul_one_div S_sq, Rat.mul_comm]
    dsimp only [S_sq]; unfold UnifiedProb.sglProxNormSq rangeSum; rw [← finSum_mul_left]
    refine finSum_congr fun j => ?_
    by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]
      have ⟨hρ, hlo, hhi⟩ := hUnb j hr.1 hr.2
      unfold UnifiedProb.sglProxCoord; rw [hρ, hlo, hhi]; unfold optClamp; dsimp only [sEx]
      rw [Rat.mul_comm (1 / _), r_mul_one_div, ratSq_div _ _ (Rat.ne_of_gt hdPos)]
    · simp only [hr, ↓reduceIte, Rat.mul_zero]
  have hSnn : 0 ≤ S_sq := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
  have hTopS : S_sq ≤ ratSq ((P.p : Rat) * R.M_z) := sgl_softEx_normSq_le R gF hLgNN hLgLe hBox hβBd
  obtain ⟨sLo, sHi, hsLo0, hsLoHi, hsHiTop, hsDiff, hsLoSq, hsHiSq⟩ :=
    sgl_ratSqrtBracket_exists hSnn (r_mn r_nn R.M_z_nonneg) hTopS 1600
  have hgw50 : pow2Z (-50) ≤ f64ValRat (f64Sqrt sSq) :=
    r_tr R.hNoOverflow.2.2.2.2.2.2.2.1 (r_tr (R.hgwLo gF hkind hgwPos) (Rat.le_of_lt hGtR))
  have hsNormBig : pow2Z (-450) ≤ f64ValRat (f64Sqrt sSq) :=
    r_tr (pow2Z_le_of_le (by decide : (-450 : Int) ≤ -50)) hgw50
  have hsLoLe := (hDn sLo hsLo0 hsLoSq).2 hsNormBig
  have h6puNN : 0 ≤ 6 * (P.p : Rat) * u64 := r_mn (r_mn (r_nle 0 6 rfl) r_nn) r_u_nn
  have hsNormLe : f64ValRat (f64Sqrt sSq) ≤
      (1 + 6 * (P.p : Rat) * u64) * (sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z))) := by
    by_cases hUbig : pow2Z (-450) ≤ sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z))
    · exact (hUp sHi (r_tr hsLo0 hsLoHi) hsHiSq).2 hUbig
    · exfalso
      have h1 := (hUp sHi (r_tr hsLo0 hsLoHi) hsHiSq).1
      have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
        have ha := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn (dim_le_pow2Z20_z hpM) u64_le_pow2Z_z
          (c := -33) (by decide)
        have hb := r_ml (r_tr ha (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(4 : Nat))))
          (r_nle 0 4 rfl)
        rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 4 (by decide), r_mul_one_div] at hb
        exact r_tr hb (r_qle 4 (2 ^ 4) 1 2 rfl)
      have h2 : (1 + 4 * (P.p : Rat) * u64) * (sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (R.δ_z + u64 * (R.M_z + R.δ_z))) ≤ 2 * pow2Z (-450) :=
        rat_mul_le_mul_nn
          (r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn))
          (r_an (r_tr hsLo0 hsLoHi) (r_mn r_nn heSnn))
          (by rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr hpu4 (r_qle_n 1 2 1 rfl)))
          (Rat.le_of_lt (Rat.not_le.mp hUbig))
      have h3 : 2 * pow2Z (-450) + pow2Z (-450) ≤ pow2Z (-448) := by
        rw [show 2 * pow2Z (-450) + pow2Z (-450) = 3 * pow2Z (-450) by
            rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul],
          show pow2Z (-448) = 4 * pow2Z (-450) by rw [r_p2_mul4_eq]; rfl]
        exact r_mr (r_nle 3 4 rfl) (Rat.le_of_lt (pow2Z_pos (-450)))
      exact Rat.not_lt.mpr
        (r_tr hgw50 (r_tr h1 (r_tr (r_add_le h2 (pow2Z_le_of_le (by decide))) h3)))
        (pow2Z_lt_of_lt_z (by decide : (-448 : Int) < -50))
  have hbGeLo : (sLo - P.gWeight gF) / (Lg + rho0) ≤ bEx := by
    have hbPos : 0 < bEx := r_le_lt ha0 hab
    have hden : 0 < Lg + rho0 + P.gWeight gF / bEx :=
      r_lt_le hApos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) hbPos))
    have h1 := hNormEq bEx hbPos ▸ hbOk
    have h2 : ratSq (sLo / (Lg + rho0 + P.gWeight gF / bEx)) ≤ ratSq bEx := by
      have ha := rat_div_le_div_of_nonneg_right hsLoSq
        (show 0 < ratSq (Lg + rho0 + P.gWeight gF / bEx) from rat_mul_pos hden hden)
      rw [ratSq_div sLo _ (Rat.ne_of_gt hden)] at ha
      exact r_tr ha h1
    have h3 := rat_le_of_sq_le (rat_div_nonneg hsLo0 hden) (Rat.le_of_lt hbPos) h2
    rw [rat_div_le_iff hden, Rat.mul_add,
      show bEx * (P.gWeight gF / bEx) = P.gWeight gF by
        rw [Rat.mul_comm, r_div_mul_cancel (Rat.ne_of_gt hbPos)]] at h3
    rw [rat_div_le_iff hApos, Rat.add_comm (bEx * (Lg + rho0))] at *
    exact r_sub_le_of_le_add h3
  have haLeHi : aEx ≤ (sHi - P.gWeight gF) / (Lg + rho0) ∨ aEx = 0 := by
    by_cases haP : 0 < aEx
    · left
      have hden : 0 < Lg + rho0 + P.gWeight gF / aEx :=
        r_lt_le hApos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) haP))
      have h1 := hNormEq aEx haP ▸ haOk haP
      have h2 : ratSq aEx ≤ ratSq (sHi / (Lg + rho0 + P.gWeight gF / aEx)) := by
        have ha := rat_div_le_div_of_nonneg_right hsHiSq
          (show 0 < ratSq (Lg + rho0 + P.gWeight gF / aEx) from rat_mul_pos hden hden)
        rw [ratSq_div sHi _ (Rat.ne_of_gt hden)] at ha
        exact r_tr (Rat.le_of_lt h1) ha
      have h3 := rat_le_of_sq_le ha0 (rat_div_nonneg (r_tr hsLo0 hsLoHi) hden) h2
      rw [rat_le_div_iff hden, Rat.mul_add,
        show aEx * (P.gWeight gF / aEx) = P.gWeight gF by
          rw [Rat.mul_comm, r_div_mul_cancel (Rat.ne_of_gt haP)]] at h3
      rw [rat_le_div_iff hApos]
      have h4 := r_ar (c := -P.gWeight gF) h3
      rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h4
    · right; exact Rat.le_antisymm (Rat.not_lt.mp haP) ha0
  have hsDiffLe : (sHi - sLo) / (Lg + rho0) ≤ eta64 := sgl_sDiff_div_le_eta R hsDiff hρLeA
  have hsHiDiv : sHi / (Lg + rho0) ≤ R.T0_sgl := by
    have h1 := r_tr (rat_div_le_div_of_nonneg_right hsHiTop hApos)
      (r_div_le_div_inv (r_mn (r_nn (n := P.p)) R.M_z_nonneg) R.hρMinPos hρLeA)
    rw [show (P.p : Rat) * R.M_z / R.ρMin = (P.p : Rat) * (R.M_z / R.ρMin) by
      simp only [Rat.div_def]; ac_rfl] at h1
    unfold Tier2BlockRegime.T0_sgl
    exact r_tr h1 (r_tr (r_ml (r_le_add_r R.hMβ) r_nn) (r_le_add_r (r_nle 0 1 rfl)))
  have hszEDiv : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
    have hA := sgl_sz_eS_div_le R gF hkind hgwPos hρLeA
    unfold Tier2BlockRegime.γ_sgl_rel
    exact r_tr hA (r_ml (r_le_add_r (r_mn (r_mn (r_nle 0 16 rfl) r_nn) r_u_nn))
      (r_mn (r_qnn 1 4 rfl) (rat_div_nonneg R.hMw R.hρMinPos)))
  have hpu6 : 6 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have ha := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn (dim_le_pow2Z20_z hpM) u64_le_pow2Z_z
      (c := -33) (by decide)
    have hb := r_ml (r_tr ha (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(5 : Nat))))
      (r_nle 0 6 rfl)
    rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 5 (by decide), r_mul_one_div] at hb
    exact r_tr hb (r_qle 6 (2 ^ 5) 1 4 rfl)
  have h6puLeγ : 6 * (P.p : Rat) * u64 ≤ (1 / 2) * R.γ_sgl_rel := by
    unfold Tier2BlockRegime.γ_sgl_rel
    have hAnn : 0 ≤ (4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin :=
      rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) r_nn)
        (r_an (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R)))
          (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))) R.hwMinPos
    have h1 := r_ml (r_le_add_l (b := 16 * (P.p : Rat) * u64) hAnn) (r_qnn 1 2 rfl)
    rw [show (1 / 2 : Rat) * (16 * (P.p : Rat) * u64) = 8 * (P.p : Rat) * u64 by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_qmul_n 1 2 16 8 rfl]] at h1
    exact r_tr (r_mr (r_mr (r_nle 6 8 rfl) r_nn) r_u_nn) h1
  have hUpDiv := rat_div_le_div_of_nonneg_right hsNormLe hApos
  have hDnDiv := rat_div_le_div_of_nonneg_right hsLoLe hApos
  have h1 : f64ValRat (f64Sqrt sSq) / (Lg + rho0) ≤ (1 + 6 * (P.p : Rat) * u64) *
      (sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)) := by
    rwa [show (1 + 6 * (P.p : Rat) * u64) *
        (sHi + ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z))) / (Lg + rho0) =
      (1 + 6 * (P.p : Rat) * u64) * (sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)) by
      rw [r_add_div]; simp only [Rat.div_def]; ac_rfl] at hUpDiv
  have h2 : sLo / (Lg + rho0) ≤
      (1 + 6 * (P.p : Rat) * u64) * (f64ValRat (f64Sqrt sSq) / (Lg + rho0)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) := by
    rwa [← r_add_div, show (1 + 6 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) / (Lg + rho0) =
      (1 + 6 * (P.p : Rat) * u64) * (f64ValRat (f64Sqrt sSq) / (Lg + rho0)) by
      simp only [Rat.div_def]; ac_rfl] at hDnDiv
  have h3 : (6 * (P.p : Rat) * u64) * (sHi / (Lg + rho0)) ≤ (1 / 2) * R.T0_sgl * R.γ_sgl_rel := by
    have h := r_tr (r_ml hsHiDiv h6puNN) (r_mr h6puLeγ (Rat.le_of_lt R.T0_sgl_pos))
    rwa [show (1 / 2) * R.γ_sgl_rel * R.T0_sgl = (1 / 2) * R.T0_sgl * R.γ_sgl_rel by ac_rfl] at h
  have h4 : (6 * (P.p : Rat) * u64) * (((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)) ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel :=
    r_tr (r_le_one_mul (r_tr hpu6 (r_qle_n 1 4 1 rfl))
      (rat_div_nonneg (r_mn r_nn heSnn) hApos)) hszEDiv
  have h5 : (6 * (P.p : Rat) * u64) * (f64ValRat (f64Sqrt sSq) / (Lg + rho0)) ≤
      ((3 / 4) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
    have hsnBd : f64ValRat (f64Sqrt sSq) / (Lg + rho0) ≤
        (5 / 4) * (R.T0_sgl + (1 / 4) * (R.M_w / R.ρMin)) := by
      have ha : (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel ≤ (1 / 4) * (R.M_w / R.ρMin) := by
        have h := r_le_one_mul (Rat.le_of_lt hγLt1)
          (r_mn (r_qnn 1 4 rfl) (rat_div_nonneg R.hMw R.hρMinPos))
        rwa [Rat.mul_comm] at h
      exact r_tr h1 (rat_mul_le_mul_nn (r_an (r_nle 0 1 rfl) h6puNN)
        (r_an (rat_div_nonneg (r_tr hsLo0 hsLoHi) hApos) (rat_div_nonneg (r_mn r_nn heSnn) hApos))
        (by rw [← r_nadd_q 1 1 4 5 rfl]; exact r_al hpu6)
        (r_add_le hsHiDiv (r_tr hszEDiv ha)))
    have hc := rat_mul_le_mul_nn h6puNN (rat_div_nonneg hsNormNN hApos) h6puLeγ hsnBd
    refine r_tr hc ?_
    rw [show (1 / 2) * R.γ_sgl_rel * ((5 / 4) * (R.T0_sgl + (1 / 4) * (R.M_w / R.ρMin))) =
        (5 / 8) * (R.T0_sgl * R.γ_sgl_rel) + (5 / 32) * ((R.M_w / R.ρMin) * R.γ_sgl_rel) by
        rw [Rat.mul_add (5 / 4), Rat.mul_add ((1 / 2) * R.γ_sgl_rel),
          show (1 / 2) * R.γ_sgl_rel * ((5 / 4) * R.T0_sgl) =
            ((1 / 2) * (5 / 4)) * (R.T0_sgl * R.γ_sgl_rel) by ac_rfl,
          show (1 / 2) * R.γ_sgl_rel * ((5 / 4) * ((1 / 4) * (R.M_w / R.ρMin))) =
            (((1 / 2) * (5 / 4)) * (1 / 4)) * ((R.M_w / R.ρMin) * R.γ_sgl_rel) by ac_rfl,
          r_qmul_q 1 2 5 4 5 8 rfl, r_qmul_q 5 8 1 4 5 32 rfl],
      show ((3 / 4) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel =
        (3 / 4) * (R.T0_sgl * R.γ_sgl_rel) + (1 / 2) * ((R.M_w / R.ρMin) * R.γ_sgl_rel) by
        rw [Rat.add_mul]; ac_rfl]
    exact r_add_le
      (r_mr (r_qle 5 8 3 4 rfl) (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg))
      (r_mr (r_qle 5 32 1 2 rfl) (r_mn (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg))
  have h100nn : 0 ≤ R.T0_sgl / pow2Nat 100 :=
    rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)
  have hT0γNN : 0 ≤ R.T0_sgl * R.γ_sgl_rel := r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have hMwγNN : 0 ≤ (R.M_w / R.ρMin) * R.γ_sgl_rel :=
    r_mn (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg
  have htFlPos : 0 < (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) :=
    rat_div_pos (r_sub_pos hGtR) hApos
  rw [rat_abs_le_iff]; constructor
  · have haEq : aEx = bEx - R.T0_sgl / pow2Nat 100 := by
      rw [← hdiff]; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      rw [show bEx + (-bEx + aEx) = (bEx + -bEx) + aEx by ac_rfl,
        Rat.add_neg_cancel, Rat.zero_add]
    have hMain : bEx - (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) ≤
        eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
      rcases haLeHi with haLe | haZ
      · have h2' : sLo / (Lg + rho0) - f64ValRat (f64Sqrt sSq) / (Lg + rho0) ≤
            ((3 / 4) * R.T0_sgl + (3 / 4) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
          rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_assoc] at h2
          have hs := r_tr (r_sub_le_of_le_add h2) (r_add_le h5 hszEDiv)
          rwa [show ((3 / 4) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel +
              (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel =
            ((3 / 4) * R.T0_sgl + (3 / 4) * (R.M_w / R.ρMin)) * R.γ_sgl_rel by
            rw [Rat.add_mul ((3 / 4) * R.T0_sgl), Rat.add_mul ((3 / 4) * R.T0_sgl),
              Rat.add_assoc, Rat.mul_assoc (1 / 2), Rat.mul_assoc (1 / 4),
              Rat.mul_assoc (3 / 4) (R.M_w / R.ρMin), ← Rat.add_mul,
              ← r_qeq_q 2 4 1 2 rfl, r_add_div, r_nadd 2 1 3 rfl]] at hs
        have hstep : aEx - (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) ≤
            eta64 + ((3 / 4) * R.T0_sgl + (3 / 4) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
          have haSub := r_sub_le haLe
            (Rat.le_refl (a := (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0)))
          rw [show (sHi - P.gWeight gF) / (Lg + rho0) -
                (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) =
              (sHi - sLo) / (Lg + rho0) +
                (sLo / (Lg + rho0) - f64ValRat (f64Sqrt sSq) / (Lg + rho0)) by
              rw [← r_sub_div sHi, ← r_sub_div (f64ValRat (f64Sqrt sSq)), ← r_sub_div sHi sLo]
              simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
              rw [show sHi / (Lg + rho0) + -(sLo / (Lg + rho0)) +
                  (sLo / (Lg + rho0) + -(f64ValRat (f64Sqrt sSq) / (Lg + rho0))) =
                (-(sLo / (Lg + rho0)) + sLo / (Lg + rho0)) +
                  (sHi / (Lg + rho0) + -(f64ValRat (f64Sqrt sSq) / (Lg + rho0))) by ac_rfl,
                show sHi / (Lg + rho0) + -(P.gWeight gF / (Lg + rho0)) +
                  (-(f64ValRat (f64Sqrt sSq) / (Lg + rho0)) + P.gWeight gF / (Lg + rho0)) =
                (-(P.gWeight gF / (Lg + rho0)) + P.gWeight gF / (Lg + rho0)) +
                  (sHi / (Lg + rho0) + -(f64ValRat (f64Sqrt sSq) / (Lg + rho0))) by ac_rfl,
                Rat.neg_add_cancel, Rat.neg_add_cancel]] at haSub
          exact r_tr haSub (r_add_le hsDiffLe h2')
        have hbEq : bEx = aEx + R.T0_sgl / pow2Nat 100 := by
          rw [haEq, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [hbEq, show aEx + R.T0_sgl / pow2Nat 100 -
            (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) =
          (aEx - (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0)) + R.T0_sgl / pow2Nat 100 by
          simp only [Rat.sub_eq_add_neg]; ac_rfl]
        have h34 : ((3 / 4) * R.T0_sgl + (3 / 4) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ≤
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
          rw [Rat.add_mul, Rat.add_mul, Rat.mul_assoc (3 / 4), Rat.mul_assoc (3 / 4)]
          exact r_add_le (r_le_one_mul (r_qle_n 3 4 1 rfl) hT0γNN)
            (r_le_one_mul (r_qle_n 3 4 1 rfl) hMwγNN)
        have htot := r_ar (c := R.T0_sgl / pow2Nat 100) (r_tr hstep (r_al h34))
        rwa [show eta64 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel + R.T0_sgl / pow2Nat 100 =
          eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel by ac_rfl]
          at htot
      · have hbEq : bEx = R.T0_sgl / pow2Nat 100 := by
          rw [← hdiff, haZ, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
        rw [hbEq]
        refine r_tr (r_sub_le_self (Rat.le_of_lt htFlPos)) ?_
        exact r_tr (r_le_add_l r_e_nn)
          (r_le_add_r (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos))
            R.γ_sgl_rel_nonneg))
    have hneg := Rat.neg_le_neg hMain
    rwa [show -(bEx - (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0)) =
        (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) - bEx by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl] at hneg
  · have h1' : f64ValRat (f64Sqrt sSq) / (Lg + rho0) - sHi / (Lg + rho0) ≤
        ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (6 * (P.p : Rat) * u64),
        show sHi / (Lg + rho0) + ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) +
          (6 * (P.p : Rat) * u64 * (sHi / (Lg + rho0)) +
            6 * (P.p : Rat) * u64 * (((P.g1 gF - P.g0 gF : Nat) : Rat) *
              (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0))) =
        sHi / (Lg + rho0) + (6 * (P.p : Rat) * u64 * (sHi / (Lg + rho0)) +
          (((P.g1 gF - P.g0 gF : Nat) : Rat) * (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0) +
            6 * (P.p : Rat) * u64 * (((P.g1 gF - P.g0 gF : Nat) : Rat) *
              (R.δ_z + u64 * (R.M_z + R.δ_z)) / (Lg + rho0)))) by ac_rfl] at h1
      have hs := r_tr (r_sub_le_of_le_add h1) (r_add_le h3 (r_add_le hszEDiv h4))
      rwa [show (1 / 2) * R.T0_sgl * R.γ_sgl_rel +
          ((1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel + (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel) =
        ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel by
        rw [Rat.add_mul ((1 / 2) * R.T0_sgl), Rat.mul_assoc (1 / 4),
          Rat.mul_assoc (1 / 2) (R.M_w / R.ρMin),
          ← Rat.add_mul, r_add_div, r_nadd 1 1 2 rfl, r_qeq_q 2 4 1 2 rfl]] at hs
    have hstep := r_sub_le
      (Rat.le_refl (a := (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0))) hbGeLo
    rw [show (f64ValRat (f64Sqrt sSq) - P.gWeight gF) / (Lg + rho0) -
          (sLo - P.gWeight gF) / (Lg + rho0) =
        (sHi - sLo) / (Lg + rho0) +
          (f64ValRat (f64Sqrt sSq) / (Lg + rho0) - sHi / (Lg + rho0)) by
        rw [← r_sub_div (f64ValRat (f64Sqrt sSq)), ← r_sub_div sLo, ← r_sub_div sHi sLo]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [show sHi / (Lg + rho0) + -(sLo / (Lg + rho0)) +
            (f64ValRat (f64Sqrt sSq) / (Lg + rho0) + -(sHi / (Lg + rho0))) =
          (sHi / (Lg + rho0) + -(sHi / (Lg + rho0))) +
            (f64ValRat (f64Sqrt sSq) / (Lg + rho0) + -(sLo / (Lg + rho0))) by ac_rfl,
          show f64ValRat (f64Sqrt sSq) / (Lg + rho0) + -(P.gWeight gF / (Lg + rho0)) +
            (-(sLo / (Lg + rho0)) + P.gWeight gF / (Lg + rho0)) =
          (-(P.gWeight gF / (Lg + rho0)) + P.gWeight gF / (Lg + rho0)) +
            (f64ValRat (f64Sqrt sSq) / (Lg + rho0) + -(sLo / (Lg + rho0))) by ac_rfl,
          Rat.add_neg_cancel, Rat.neg_add_cancel]] at hstep
    have h12 : ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ≤
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
      rw [Rat.add_mul, Rat.add_mul, Rat.mul_assoc (1 / 2), Rat.mul_assoc (1 / 2)]
      exact r_add_le (r_le_one_mul (r_qle_n 1 2 1 rfl) hT0γNN)
        (r_le_one_mul (r_qle_n 1 2 1 rfl) hMwγNN)
    exact r_tr hstep (r_add_le (r_tr hsDiffLe (r_le_add_r h100nn)) (r_tr h1' h12))

/-- Closed-form `uniform_unb` accuracy (`|scale * sj - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`). -/
public theorem sgl_unb_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {LgW gwW rho0W sSq : BitVec 64} {Lg rho0 aEx bEx : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrho0F : f64IsFinite rho0W = true) (hrho0V : f64ValRat rho0W = rho0)
    (hUnb : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.rho j = rho0 ∧ P.lo j = none ∧ P.hi j = none)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {sjVec : Fin P.p → BitVec 64}
    (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqLe : f64ValRat sSq ≤ pow2Z 1020)
    (hsjFin : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → f64IsFinite (sjVec j) = true)
    (hsjAbs : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j)).abs ≤ (1 + u64) * (R.M_z + R.δ_z))
    (hsjErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (sjVec j) - ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z))
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (sjVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let sNorm := f64Sqrt sSq
    let scale := if fcmpLeaf .gt .d sNorm gwW then
      f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)) (f64Add LgW rho0W) else 0#64
    f64IsFinite sNorm = true ∧
    (fcmpLeaf .gt .d sNorm gwW = true →
      (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d sNorm)).isNaN = false ∧
      (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
        (unpackFloat .d (f64Div gwW sNorm))).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0W)).isNaN = false ∧
      (UnpackedFloat.div .binary64
        (unpackFloat .d (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)))
        (unpackFloat .d (f64Add LgW rho0W))).isNaN = false) ∧
    f64IsFinite scale = true ∧
    ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      let nb := f64Mul scale (sjVec j)
      (UnpackedFloat.mul .binary64
        (unpackFloat .d scale) (unpackFloat .d (sjVec j))).isNaN = false ∧
      f64IsFinite nb = true ∧
      (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
      (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro sNorm scale
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (Nat.le_trans (Nat.sub_le _ _) hg1p)
  have hg0Lt : P.g0 gF < P.p := Nat.lt_of_lt_of_le (P.hgPtrMono gF) hg1p
  have hρ0Eq : P.rho ⟨P.g0 gF, hg0Lt⟩ = rho0 :=
    (hUnb ⟨P.g0 gF, hg0Lt⟩ (Nat.le_refl _) (P.hgPtrMono gF)).1
  have hρ0Lo : R.ρMin ≤ rho0 := hρ0Eq ▸ R.hrhoLo ⟨P.g0 gF, hg0Lt⟩
  have hρ0Hi : rho0 ≤ R.M_ρ := hρ0Eq ▸ R.hrhoHi ⟨P.g0 gF, hg0Lt⟩
  have hρLeA : R.ρMin ≤ Lg + rho0 := r_tr hρ0Lo (r_le_add_l hLgNN)
  have hApos : 0 < Lg + rho0 := r_lt_le R.hρMinPos hρLeA
  have hsNormFin : f64IsFinite sNorm = true := (fsqrt_finite_of_nonneg hsSqF hsSqNN).2
  by_cases hGt : fcmpLeaf .gt .d sNorm gwW = true
  · have hGtR : P.gWeight gF < f64ValRat sNorm := by
      have := (fcmpLeaf_eq_rat_gt hsNormFin hgwF).mp hGt; rwa [hgwV] at this
    have hsNormPos : 0 < f64ValRat sNorm := r_lt_le hgwPos (Rat.le_of_lt hGtR)
    have hsc := sgl_unb_scale_pure R gF hgwPos hLgF hLgV hLgNN hLgLe hgwF hgwV hrho0F hrho0V
      hρ0Lo hρ0Hi hsNormFin hGtR
    rcases hsc with ⟨hqNN, hnumNN, hdenNN, hscNN, hscF0, hscErr, hscAbs⟩
    have hscEq : scale =
        f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)) (f64Add LgW rho0W) := by
      dsimp only [scale]; simp only [hGt, ↓reduceIte]
    have hscF : f64IsFinite scale = true := hscEq.symm ▸ hscF0
    rw [← hscEq] at hscErr hscAbs
    let scEx := (1 - P.gWeight gF / f64ValRat sNorm) / (Lg + rho0)
    have hqLe1 : P.gWeight gF / f64ValRat sNorm ≤ 1 := by
      rw [rat_div_le_iff hsNormPos, Rat.one_mul]; exact Rat.le_of_lt hGtR
    have hscExNN : 0 ≤ scEx := rat_div_nonneg (r_sub_nn hqLe1) hApos
    have hscExLe : scEx ≤ 1 / (Lg + rho0) :=
      rat_div_le_div_of_nonneg_right
        (r_sub_le_self (rat_div_nonneg (Rat.le_of_lt hgwPos) hsNormPos)) hApos
    refine ⟨hsNormFin, fun _ => ⟨hqNN, hnumNN, hdenNN, hscNN⟩, hscF, fun j hj0 hj1 => ?_⟩
    have ⟨hρj, hloj, hhij⟩ := hUnb j hj0 hj1
    have hsjF := hsjFin j hj0 hj1
    have hsjA := hsjAbs j hj0 hj1
    have hsjE := hsjErr j hj0 hj1
    let sExJ := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have ⟨hnbNN, hnbNO⟩ := fmul_nearestOrOverflow hscF hsjF
    have hpow := tier2_pow2_bounds R
    have h403 : R.M_z + R.δ_z ≤ pow2Z 403 :=
      pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (k := 402) (c := 403) (by decide) (by decide) (by decide)
    have hMzdzNN : 0 ≤ R.M_z + R.δ_z := r_mz_dz_nn R
    have hnbProdAbs : (f64ValRat scale * f64ValRat (sjVec j)).abs ≤
        (1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0) := by
      rw [rat_abs_mul]
      have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hscAbs hsjA
      rw [show (1 + 8 * u64) / (Lg + rho0) * ((1 + u64) * (R.M_z + R.δ_z)) =
        (1 + 8 * u64) * (1 + u64) * ((R.M_z + R.δ_z) / (Lg + rho0)) by
        simp only [Rat.div_def]; ac_rfl] at h1
      have h8u : 8 * u64 ≤ 1 := r_tr (r_u_mul_le 8 1 1 rfl) (r_qle_n 1 1 1 rfl)
      have hprod : (1 + 8 * u64) * (1 + u64) ≤ 1 + 10 * u64 := by
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (8 * u64), Rat.mul_one]
        have h := r_al (c := 1 + u64) (r_al (c := 8 * u64) (r_le_one_mul h8u r_u_nn))
        rwa [show 1 + u64 + (8 * u64 + u64) = 1 + 10 * u64 by
          rw [← r_nadd 9 1 10 rfl, ← r_nadd 8 1 9 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
          ac_rfl] at h
      have h2 := r_mr hprod (rat_div_nonneg hMzdzNN hApos)
      rw [show (1 + 10 * u64) * ((R.M_z + R.δ_z) / (Lg + rho0)) =
        (1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0) by simp only [Rat.div_def]; ac_rfl] at h2
      exact r_tr h1 h2
    have hnbF : f64IsFinite (f64Mul scale (sjVec j)) = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hnbNO ?_
      have hρ50 := R.hNoOverflow.2.2.2.2.2.2.1
      have h10u : 1 + 10 * u64 ≤ 2 := by
        rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr (r_u_mul_le 10 1 1 rfl) (r_qle_n 1 1 1 rfl))
      have hnum : (1 + 10 * u64) * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
        have h1 := rat_mul_le_mul_nn (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 10 rfl) r_u_nn))
          hMzdzNN h10u h403
        rwa [show (2 : Rat) * pow2Z 403 = pow2Z 404 by rw [← pow2Z_add_one]; rfl] at h1
      have hdiv : (1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0) ≤ pow2Z 454 := by
        rw [rat_div_le_iff hApos]
        have h1 := r_ml (r_tr hρ50 hρLeA) (Rat.le_of_lt (pow2Z_pos 454))
        rw [← pow2Z_add] at h1; exact r_tr hnum h1
      exact pow2Z_le_lt_maxFinP_z (r_tr hnbProdAbs hdiv) (by decide)
    have hnbMix := fmul_mixedRnErr hscF hsjF hnbF
    unfold MixedRnErr at hnbMix
    have hnbFpErr : (f64ValRat (f64Mul scale (sjVec j)) - scEx * sExJ).abs ≤
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-500) := by
      have ht1 := r_tri_sub (f64ValRat (f64Mul scale (sjVec j)))
        (f64ValRat scale * f64ValRat (sjVec j)) (scEx * sExJ)
      have ht2 := rat_abs_add_le ((f64ValRat scale - scEx) * f64ValRat (sjVec j))
        (scEx * (f64ValRat (sjVec j) - sExJ))
      rw [show (f64ValRat scale - scEx) * f64ValRat (sjVec j) +
            scEx * (f64ValRat (sjVec j) - sExJ) =
          f64ValRat scale * f64ValRat (sjVec j) - scEx * sExJ by
          rw [r_sub_mul, r_mul_sub]; simp only [Rat.sub_eq_add_neg]
          rw [show f64ValRat scale * f64ValRat (sjVec j) + -(scEx * f64ValRat (sjVec j)) +
              (scEx * f64ValRat (sjVec j) + -(scEx * sExJ)) =
            (-(scEx * f64ValRat (sjVec j)) + scEx * f64ValRat (sjVec j)) +
              (f64ValRat scale * f64ValRat (sjVec j) + -(scEx * sExJ)) by ac_rfl,
            Rat.neg_add_cancel, Rat.zero_add],
        rat_abs_mul, rat_abs_mul, rat_abs_of_nn hscExNN] at ht2
      have hterm1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hscErr hsjA
      have hterm2 := rat_mul_le_mul_nn hscExNN (rat_abs_nonneg _) hscExLe hsjE
      have hterm3 := r_ml hnbProdAbs r_u_nn
      have h10u : 7 * (1 + u64) + 1 + (1 + 10 * u64) ≤ 12 := by
        rw [Rat.mul_add 7, Rat.mul_one,
          show 7 + 7 * u64 + 1 + (1 + 10 * u64) = 9 + 17 * u64 by
            rw [← r_nadd 8 1 9 rfl, ← r_nadd 7 1 8 rfl, ← r_nadd 7 10 17 rfl, Rat.add_mul 7 10]
            ac_rfl, ← r_nadd 9 3 12 rfl]
        exact r_al (r_tr (r_u_mul_le 17 3 1 rfl) (r_qle_n 3 1 3 rfl))
      have hmainA : (7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) +
            (1 / (Lg + rho0)) * (R.δ_z + u64 * (R.M_z + R.δ_z)) +
            u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0)) ≤
          (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / (Lg + rho0) := by
        have hid : (7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) +
              (1 / (Lg + rho0)) * (R.δ_z + u64 * (R.M_z + R.δ_z)) +
              u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0)) =
            R.δ_z / (Lg + rho0) + (7 * (1 + u64) + 1 + (1 + 10 * u64)) *
              (u64 * (R.M_z + R.δ_z) / (Lg + rho0)) := by
          rw [Rat.mul_add (1 / (Lg + rho0)), Rat.add_mul (7 * (1 + u64) + 1),
            Rat.add_mul (7 * (1 + u64)), Rat.one_mul,
            show (7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) =
              7 * (1 + u64) * (u64 * (R.M_z + R.δ_z) / (Lg + rho0)) by
              simp only [Rat.div_def]; ac_rfl,
            show 1 / (Lg + rho0) * R.δ_z = R.δ_z / (Lg + rho0) by
              rw [Rat.mul_comm, r_mul_one_div],
            show 1 / (Lg + rho0) * (u64 * (R.M_z + R.δ_z)) =
              u64 * (R.M_z + R.δ_z) / (Lg + rho0) by rw [Rat.mul_comm, r_mul_one_div],
            show u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0)) =
              (1 + 10 * u64) * (u64 * (R.M_z + R.δ_z) / (Lg + rho0)) by
              simp only [Rat.div_def]; ac_rfl]
          ac_rfl
        rw [hid, ← r_add_div, show 12 * u64 * (R.M_z + R.δ_z) / (Lg + rho0) =
          12 * (u64 * (R.M_z + R.δ_z) / (Lg + rho0)) by simp only [Rat.div_def]; ac_rfl]
        exact r_al (r_mr h10u (rat_div_nonneg (r_mn r_u_nn hMzdzNN) hApos))
      have hmainρ : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / (Lg + rho0) ≤
          (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        r_div_le_div_inv (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 12 rfl) r_u_nn) hMzdzNN))
          R.hρMinPos hρLeA
      have hetaBd : eta64 * ((1 + u64) * (R.M_z + R.δ_z)) + eta64 ≤ pow2Z (-500) := by
        have h1 : (1 + u64) * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
          have ha := rat_mul_le_mul_nn r_1pu_nn hMzdzNN r_1pu_le2 h403
          rwa [show (2 : Rat) * pow2Z 403 = pow2Z 404 by rw [← pow2Z_add_one]; rfl] at ha
        have h2 := pow2Z_mul_le_z r_e_nn (r_mn r_1pu_nn hMzdzNN) eta64_le_pow2Z_z h1
          (c := -671) (by decide)
        exact r_tr (pow2Z_sum_le_z h2 eta64_le_pow2Z_z (k := -671) (c := -670)
          (by decide) (by decide) (by decide)) (pow2Z_le_of_le (by decide))
      rw [Rat.add_mul (7 * u64 / (Lg + rho0))] at hterm1
      have htot := r_tr ht1
        (r_add_le (r_tr hnbMix (r_ar hterm3)) (r_tr ht2 (r_add_le hterm1 hterm2)))
      rw [show u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0)) + eta64 +
          (7 * u64 / (Lg + rho0) * ((1 + u64) * (R.M_z + R.δ_z)) +
            eta64 * ((1 + u64) * (R.M_z + R.δ_z)) +
            1 / (Lg + rho0) * (R.δ_z + u64 * (R.M_z + R.δ_z))) =
        ((7 * u64 / (Lg + rho0)) * ((1 + u64) * (R.M_z + R.δ_z)) +
          (1 / (Lg + rho0)) * (R.δ_z + u64 * (R.M_z + R.δ_z)) +
          u64 * ((1 + 10 * u64) * (R.M_z + R.δ_z) / (Lg + rho0))) +
        (eta64 * ((1 + u64) * (R.M_z + R.δ_z)) + eta64) by ac_rfl] at htot
      exact r_tr htot (r_add_le (r_tr hmainA hmainρ) hetaBd)
    refine ⟨hnbNN, hnbF, by rw [hloj, hhij]; exact ⟨trivial, trivial⟩, ?_⟩
    have h500 : pow2Z (-500) ≤ pow2Z (-330) := pow2Z_le_of_le (by decide)
    have h12le16 : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
      rat_div_le_div_of_nonneg_right
        (r_al (r_mr (r_mr (r_nle 12 16 rfl) r_u_nn) hMzdzNN)) R.hρMinPos
    have hsExLe : sExJ.abs ≤ R.M_z :=
      r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
        ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
    have hbPos : 0 < bEx := r_le_lt ha0 hab
    by_cases hγBig : 1 ≤ R.γ_sgl_rel
    · have hscExS : (scEx * sExJ).abs ≤ R.M_z / R.ρMin := by
        rw [rat_abs_mul, rat_abs_of_nn hscExNN]
        have h1 := rat_mul_le_mul_nn hscExNN (rat_abs_nonneg _) hscExLe hsExLe
        rw [Rat.mul_comm (1 / _), r_mul_one_div] at h1
        exact r_tr h1 (r_div_le_div_inv R.M_z_nonneg R.hρMinPos hρLeA)
      have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
        r_tr (P.sglProxCoord_abs_le_inf gF
            (fun c => r_lt_le R.hρMinPos (r_tr (R.hrhoLo c) (r_le_add_l hLgNN))) hbPos β j)
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
      have h2T0 : 2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
        have h1 := r_mr (Rat.natCast_le_natCast.mpr hp2)
          (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)
        unfold Tier2BlockRegime.T0_sgl; exact r_tr h1 (r_le_add_r (r_nle 0 1 rfl))
      have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
        have h := r_one_le_mul hγBig (Rat.le_of_lt R.T0_sgl_pos); rwa [Rat.mul_comm] at h
      have htri := r_tri_sub (f64ValRat (f64Mul scale (sjVec j))) (scEx * sExJ)
        (P.sglProxCoord gF Lg β j bEx)
      have htri2 := rat_abs_add_le (scEx * sExJ) (-P.sglProxCoord gF Lg β j bEx)
      rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri2
      have hdiffLe : (scEx * sExJ - P.sglProxCoord gF Lg β j bEx).abs ≤ R.T0_sgl * R.γ_sgl_rel :=
        r_tr htri2 (r_tr (r_add_le (r_tr hscExS (r_le_add_r R.hMβ)) hwLe)
          (by rw [← r_two_mul]; exact r_tr h2T0 hT0γ))
      have hrestNN : 0 ≤ R.ε_elit + (R.M_z / R.wMin) *
          ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) :=
        r_an R.ε_elit_nonneg (r_mn (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
          (r_an (r_an (r_an (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos))
              (r_mn (r_nle 0 4 rfl) r_e_nn))
            (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
            (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos))
              R.γ_sgl_rel_nonneg)))
      have htot := r_tr htri (r_add_le (r_tr hnbFpErr (r_add_le h12le16 h500)) hdiffLe)
      unfold Tier2BlockRegime.ε_sgl
      refine r_tr htot ?_
      rw [show R.ε_elit + R.M_z / R.wMin *
            ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
          R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
        ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) + R.T0_sgl * R.γ_sgl_rel) +
          (R.ε_elit + (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) +
            R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)) by ac_rfl]
      exact r_le_add_r hrestNN
    · have hγLt1 : R.γ_sgl_rel < 1 := Rat.not_le.mp hγBig
      let tFl := (f64ValRat sNorm - P.gWeight gF) / (Lg + rho0)
      have htFlPos : 0 < tFl := rat_div_pos (r_sub_pos hGtR) hApos
      have hscProxEq : scEx * sExJ = P.sglProxCoord gF Lg β j tFl := by
        unfold UnifiedProb.sglProxCoord; rw [hρj, hloj, hhij]; unfold optClamp
        dsimp only [scEx, tFl, sExJ]
        have hAne : Lg + rho0 ≠ 0 := Rat.ne_of_gt hApos
        have hsubNe : f64ValRat sNorm - P.gWeight gF ≠ 0 := Rat.ne_of_gt (r_sub_pos hGtR)
        have hsnNe : f64ValRat sNorm ≠ 0 := Rat.ne_of_gt hsNormPos
        have hdenEq : Lg + rho0 + P.gWeight gF / ((f64ValRat sNorm - P.gWeight gF) / (Lg + rho0)) =
            (Lg + rho0) * f64ValRat sNorm / (f64ValRat sNorm - P.gWeight gF) := by
          rw [← r_mul_one_div (P.gWeight gF), r_div_inv_div hsubNe hAne,
            show (Lg + rho0) * (P.gWeight gF / (f64ValRat sNorm - P.gWeight gF)) =
              (Lg + rho0) * P.gWeight gF / (f64ValRat sNorm - P.gWeight gF) by
              simp only [Rat.div_def]; ac_rfl,
            show Lg + rho0 + (Lg + rho0) * P.gWeight gF / (f64ValRat sNorm - P.gWeight gF) =
              (Lg + rho0) * (f64ValRat sNorm - P.gWeight gF) / (f64ValRat sNorm - P.gWeight gF) +
              (Lg + rho0) * P.gWeight gF / (f64ValRat sNorm - P.gWeight gF) by
              rw [Rat.mul_div_cancel hsubNe],
            r_add_div, ← Rat.mul_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel,
            Rat.add_zero]
        have hnumEq : 1 - P.gWeight gF / f64ValRat sNorm =
            (f64ValRat sNorm - P.gWeight gF) / f64ValRat sNorm := by
          rw [← r_sub_div, show f64ValRat sNorm / f64ValRat sNorm = 1 by
            rw [Rat.div_def, Rat.mul_inv_cancel _ hsnNe]]
        have hdenNe : (Lg + rho0) * f64ValRat sNorm ≠ 0 :=
          Rat.ne_of_gt (rat_mul_pos hApos hsNormPos)
        rw [hdenEq, hnumEq, ← r_mul_one_div (ratSoftAsym _ _ _), r_div_inv_div hdenNe hsubNe,
          r_div_div_eq hsnNe hAne, Rat.mul_comm (f64ValRat sNorm)]
        simp only [Rat.div_def]; ac_rfl
      have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos hbPos htFlPos β j
      rw [← hscProxEq] at hLip
      have htFlDiff := sgl_unb_tFl_diff_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hρ0Lo hUnb
        hBox hβBd ha0 hab hdiff hbOk haOk hsSqF hsSqNN hsSqLe hsjErr hLo hHi hGtR hγLt1
      have hLipBd : (scEx * sExJ - P.sglProxCoord gF Lg β j bEx).abs ≤
          (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have h1 : sExJ.abs / P.gWeight gF ≤ R.M_z / R.wMin :=
          r_tr (rat_div_le_div_of_nonneg_right hsExLe hgwPos)
            (r_div_le_div_inv R.M_z_nonneg R.hwMinPos (R.hgwLo gF hkind hgwPos))
        have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
          h1 htFlDiff
        have h3 : eta64 + R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel ≤
            (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel :=
          r_ar (r_ar (r_tr (r_one_le_mul (r_nle 1 4 rfl) r_e_nn)
            (r_le_add_l (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos)))))
        have h4 := r_ml h3 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
        dsimp only [sExJ, tFl] at h2 ⊢
        exact r_tr hLip (r_tr h2 h4)
      have htri := r_tri_sub (f64ValRat (f64Mul scale (sjVec j))) (scEx * sExJ)
        (P.sglProxCoord gF Lg β j bEx)
      have hrestNN : 0 ≤ R.ε_elit + R.T0_sgl * R.γ_sgl_rel :=
        r_an R.ε_elit_nonneg (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg)
      have htot := r_tr htri (r_add_le (r_tr hnbFpErr (r_add_le h12le16 h500)) hLipBd)
      unfold Tier2BlockRegime.ε_sgl
      refine r_tr htot ?_
      rw [show R.ε_elit + R.M_z / R.wMin *
            ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
          R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
        ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) +
          (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)) + (R.ε_elit + R.T0_sgl * R.γ_sgl_rel)
        by ac_rfl]
      exact r_le_add_r hrestNN
  · have hsLeGw : f64ValRat sNorm ≤ P.gWeight gF :=
      Rat.not_lt.mp fun hlt =>
        hGt ((fcmpLeaf_eq_rat_gt hsNormFin hgwF).mpr (by rw [hgwV]; exact hlt))
    have hsc0 : scale = 0#64 := by dsimp only [scale]; simp [hGt]
    refine ⟨hsNormFin, fun h => absurd h hGt, hsc0 ▸ f64IsFinite_zero, fun j hj0 hj1 => ?_⟩
    have ⟨_, hloj, hhij⟩ := hUnb j hj0 hj1
    have hsjF := hsjFin j hj0 hj1
    rw [hsc0]
    have ⟨hnbNN, hnbNO⟩ := fmul_nearestOrOverflow f64IsFinite_zero hsjF
    have hnbF : f64IsFinite (f64Mul 0#64 (sjVec j)) = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hnbNO ?_
      rw [f64ValRat_zero, Rat.zero_mul, rat_abs_of_nn (r_nle 0 0 rfl)]
      exact pow2Z_le_lt_maxFinP_z (Rat.le_of_lt (pow2Z_pos 0)) (by decide)
    have hnb0 : f64ValRat (f64Mul 0#64 (sjVec j)) = 0 := by
      have hnear := fmul_isNearestF64 f64IsFinite_zero hsjF hnbF
      rw [f64ValRat_zero, Rat.zero_mul] at hnear
      have hle := hnear.2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl),
        Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hle
      exact r_abs_eq_zero hle
    refine ⟨hnbNN, hnbF, by rw [hloj, hhij]; exact ⟨trivial, trivial⟩, ?_⟩
    rw [hnb0]
    exact (sgl_zeroBox_coord_err_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hBox hβBd
      (fun k hk0 hk1 => by
        have ⟨_, hl, hh⟩ := hUnb k hk0 hk1; rw [hl, hh]; exact ⟨trivial, trivial⟩)
      ha0 hab hdiff haOk hsSqF hsSqNN hsSqLe hsjErr hLo hHi hsLeGw j hj0 hj1).2

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
