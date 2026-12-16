/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBranchMath

/-!
# `NumOpt.Proofs.Solver.Tier2SglTStarMath`: General `t_star` Loop-2 SGL Coordinate Accuracy

Pure zero-FrameCalc discharge (`<= std3`) for the `!uniform_unb` branches of Loop 2 in
`bwen_vsolv_update_group_sgl` (`t_star > 0.0` AND `!(t_star > 0.0)`), covering:
- Normal bisection exit (`pow2Z (-400) ≤ t_star ≤ pow2Z 480`),
- Tiny-radius mode (`t_hi < pow2Z (-398)` OR `tmHit ∈ [pow2Z (-400), pow2Z (-398))`, including
  both finite AND `+∞` overflow of `gw / t_star`!), and
- Large relative-error regime (`1 ≤ R.γ_sgl_rel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
open Float.Model

/-! ## 0. Pure Kernel `Rat` Micro-Kit & Shared Helpers -/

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
private theorem r_le_add_comm_of_sub {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h' := r_ar (c := b) h
  rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm c b] at h'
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
private theorem r_two_pos : (0 : Rat) < 2 := r_nat_pos (n := 2) rfl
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
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_add_div (a b d : Rat) : a / d + b / d = (a + b) / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_abs_div_pos {a d : Rat} (hd : 0 < d) : (a / d).abs = a.abs / d := by
  have hm := rat_abs_mul (a / d) d
  rw [rat_abs_of_nn (Rat.le_of_lt hd), r_div_mul_cancel (Rat.ne_of_gt hd)] at hm
  rw [hm, Rat.mul_div_cancel (Rat.ne_of_gt hd)]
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
private theorem r_inv_one_sub_mul_le {x d : Rat} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hd : 0 < d) :
    1 / ((1 - x) * d) ≤ (1 + 2 * x) / d := by
  have h1mx : 0 < 1 - x := r_sub_pos (r_le_lt hx (r_qlt_n 1 2 1 rfl))
  have h1u : 1 / (1 - x) ≤ 1 + 2 * x := by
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
  have hm := r_mr h1u (rat_div_nonneg (r_nle 0 1 rfl) hd)
  rwa [r_one_div_mul_one_div (Rat.ne_of_gt h1mx) (Rat.ne_of_gt hd), r_mul_one_div] at hm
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
private theorem r_abs_sub_le_add (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  have h := rat_abs_add_le a (-b); rwa [← Rat.sub_eq_add_neg, rat_abs_neg] at h
private theorem r_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [← rat_abs_neg]; congr 1; simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
private theorem r_abs_sub_self_le0 (x : Rat) : (x - x).abs ≤ 0 := by
  rw [Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl)]; exact Rat.le_refl
private theorem r_abs_np {a : Rat} (ha : a ≤ 0) : a.abs = -a := by
  rw [rat_abs_eq]; split
  · rename_i hnn; have h0 := Rat.le_antisymm ha hnn; rw [h0, Rat.neg_zero]
  · rfl
private theorem r_half_eq_one_sub : (1 / 2 : Rat) = 1 - 1 / 2 := by
  have h : (1 / 2 : Rat) + 1 / 2 = 1 := by rw [r_add_div, r_nadd 1 1 2 rfl, r_qeq_n 2 2 1 rfl]
  have h1 := congrArg (· + -(1 / 2 : Rat)) h
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
  exact h1
private theorem r_f64_nn_of_nearest {x y : Rat} (hy : 0 ≤ y) (h : (x - y).abs ≤ (0 - y).abs) :
    0 ≤ x := by
  rw [show (0 : Rat) - y = -y by rw [Rat.sub_eq_add_neg, Rat.zero_add], rat_abs_neg,
    rat_abs_of_nn hy] at h
  have h2 := r_ar (c := y) (rat_abs_le_iff.mp h).1
  rwa [Rat.neg_add_cancel, Rat.sub_eq_add_neg, Rat.add_assoc,
    Rat.neg_add_cancel, Rat.add_zero] at h2
private theorem r_f64_np_of_nearest {x y : Rat} (hy : y ≤ 0) (h : (x - y).abs ≤ (0 - y).abs) :
    x ≤ 0 := by
  rw [show (0 : Rat) - y = -y by rw [Rat.sub_eq_add_neg, Rat.zero_add], rat_abs_neg,
    r_abs_np hy] at h
  have h2 := r_ar (c := y) (rat_abs_le_iff.mp h).2
  rwa [Rat.neg_add_cancel, Rat.sub_eq_add_neg, Rat.add_assoc,
    Rat.neg_add_cancel, Rat.add_zero] at h2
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
private theorem r_p2_mul8_eq (k : Int) : 8 * pow2Z k = pow2Z (k + 3) := by
  rw [show k + 3 = (k + 2) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, ← r_p2_mul4_eq,
    ← Rat.mul_assoc, r_nmul 2 4 8 rfl]
private theorem r_1mu_nn : (0 : Rat) ≤ 1 - u64 :=
  r_sub_nn (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_1mu_pos : (0 : Rat) < 1 - u64 :=
  r_sub_pos (r_le_lt u64_le_half_z (r_qlt_n 1 2 1 rfl))
private theorem r_1pu_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u_nn
private theorem r_1pu_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_mz_dz_nn {P : UnifiedProb} (R : Tier2BlockRegime P) : 0 ≤ R.M_z + R.δ_z :=
  r_an R.M_z_nonneg R.δ_z_nonneg

private theorem sgl_two_inf_le_T0 {P : UnifiedProb} (R : Tier2BlockRegime P) (hp2 : 2 ≤ P.p) :
    2 * (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
  have h1 := r_mr (Rat.natCast_le_natCast.mpr hp2)
    (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)
  unfold Tier2BlockRegime.T0_sgl; exact r_tr h1 (r_le_add_r (r_nle 0 1 rfl))

private theorem sgl_mzγ_nn {P : UnifiedProb} (R : Tier2BlockRegime P) :
    0 ≤ (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) :=
  r_mn (rat_div_nonneg R.M_z_nonneg R.hwMinPos)
    (r_an (r_an (r_an (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos))
        (r_mn (r_nle 0 4 rfl) r_e_nn))
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
      (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos))
        R.γ_sgl_rel_nonneg))

private theorem sgl_term4_nn {P : UnifiedProb} (R : Tier2BlockRegime P) :
    0 ≤ (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
  rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R))) R.hρMinPos

private theorem sgl_xInf_small_of_tHi {P : UnifiedProb} {x tHi : Rat}
    (htHiSmall : tHi < pow2Z (-398))
    (hxInfCoord : x.abs ≤ (1 + 4 * (P.p : Rat) * u64) * tHi + pow2Z (-520)) :
    x.abs ≤ pow2Z (-397) := by
  have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 2 := by
    have ha := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn (dim_le_pow2Z20_z P.hp.2) u64_le_pow2Z_z
      (c := -33) (by decide)
    have hb := r_ml (r_tr ha (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(4 : Nat))))
      (r_nle 0 4 rfl)
    rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 4 (by decide), r_mul_one_div] at hb
    exact r_tr hb (r_qle 4 (2 ^ 4) 1 2 rfl)
  have h1pNN : 0 ≤ 1 + 4 * (P.p : Rat) * u64 :=
    r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn)
  have h1 : (1 + 4 * (P.p : Rat) * u64) * tHi ≤ (3 / 2) * pow2Z (-398) := by
    by_cases hnn : 0 ≤ tHi
    · exact rat_mul_le_mul_nn h1pNN hnn (by rw [← r_nadd_q 1 1 2 3 rfl]; exact r_al hpu4)
        (Rat.le_of_lt htHiSmall)
    · have hnp : tHi ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hnn)
      have hneg : (1 + 4 * (P.p : Rat) * u64) * tHi ≤ 0 := by
        have h := Rat.neg_le_neg (r_mn h1pNN (by
          have hn := Rat.neg_le_neg hnp; rwa [Rat.neg_zero] at hn))
        rwa [Rat.neg_zero, Rat.mul_neg, Rat.neg_neg] at h
      exact r_tr hneg (r_mn (r_qnn 3 2 rfl) (Rat.le_of_lt (pow2Z_pos (-398))))
  have h520 : pow2Z (-520) ≤ (1 / 2) * pow2Z (-398) := by
    have h399 : (1 / 2 : Rat) * pow2Z (-398) = pow2Z (-399) := by
      rw [show (-398 : Int) = -399 + 1 by decide, pow2Z_add_one, ← Rat.mul_assoc,
        r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
    rw [h399]; exact pow2Z_le_of_le (by decide)
  have hsum := r_tr hxInfCoord (r_add_le h1 h520)
  rwa [← Rat.add_mul, r_add_div, r_nadd 3 1 4 rfl, r_qeq_n 4 2 2 rfl,
    show (2 : Rat) * pow2Z (-398) = pow2Z (-397) by rw [← pow2Z_add_one]; rfl] at hsum

private theorem sgl_divBd_800' {P : UnifiedProb} (R : Tier2BlockRegime P) {zj a : BitVec 64}
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403) (haHalf : R.ρMin / 2 ≤ f64ValRat a) :
    (1 + u64) * (f64ValRat zj).abs / f64ValRat a ≤ pow2Z 800 := by
  have haPos : 0 < f64ValRat a := r_lt_le (rat_div_pos R.hρMinPos r_two_pos) haHalf
  have hρ51 : pow2Z (-51) ≤ f64ValRat a := by
    have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
    have h1 := r_ml (h50 ▸ R.hNoOverflow.2.2.2.2.2.2.1) (r_qnn 1 2 rfl)
    rw [← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul, ← r_div2_eq] at h1
    exact r_tr h1 haHalf
  rw [rat_div_le_iff haPos]
  have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 :=
    pow2Z_mul_le_z r_1pu_nn (rat_abs_nonneg _)
      (by rw [pow2Z_nat_eq 1, show ((2 ^ 1 : Nat) : Rat) = 2 from rfl]; exact r_1pu_le2)
      hzj403 (c := 404) (by decide)
  have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat a := by
    have h1 := r_ml hρ51 (Rat.le_of_lt (pow2Z_pos 800)); rw [← pow2Z_add] at h1; exact h1
  exact r_tr hnum (r_tr (pow2Z_le_of_le (by decide : (404 : Int) ≤ 749)) hrhs)

private theorem sgl_clamp0_bigγ_err {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hsz2 : 2 ≤ P.g1 gF - P.g0 gF) {Lg bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hbPos : 0 < bEx) (hγBig : 1 ≤ R.γ_sgl_rel) (j : Fin P.p) :
    (optClamp (P.lo j) (P.hi j) 0 - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (P.blockSize_le_p gF)
  have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c =>
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo c) (r_le_add_l hLgNN))
  have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
    r_tr (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
      ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
  have hcl0Bd : (optClamp (P.lo j) (P.hi j) 0).abs ≤ R.M_β := by
    have h1 := optClamp_zero_abs_le (P.hbox j) (u := β j)
    rw [optClamp_eq_self (hBox j).1 (hBox j).2] at h1; exact r_tr h1 (hβBd j)
  have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
    have h := r_one_le_mul hγBig (Rat.le_of_lt R.T0_sgl_pos); rwa [Rat.mul_comm] at h
  have hsum : R.M_β + (R.M_z / R.ρMin + R.M_β) ≤ R.T0_sgl := by
    have h := r_tr (r_ar (c := R.M_z / R.ρMin + R.M_β)
      (r_le_add_l (rat_div_nonneg R.M_z_nonneg R.hρMinPos)))
      (by rw [← r_two_mul]; exact sgl_two_inf_le_T0 R hp2)
    exact h
  have h1 := r_tr (r_abs_sub_le_add _ _) (r_tr (r_add_le hcl0Bd hwInfLe) (r_tr hsum hT0γ))
  unfold Tier2BlockRegime.ε_sgl
  refine r_tr h1 ?_
  rw [show R.ε_elit + R.M_z / R.wMin *
        ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
          (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
      R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
    R.T0_sgl * R.γ_sgl_rel + (R.ε_elit + R.M_z / R.wMin *
      ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
      ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330))) by ac_rfl]
  exact r_le_add_r (r_an (r_an R.ε_elit_nonneg (sgl_mzγ_nn R))
    (r_an (sgl_term4_nn R) (Rat.le_of_lt (pow2Z_pos (-330)))))

/-- Any non-NaN `NearestOrOverflow x z` with `0 ≤ x` is either finite or `+∞` (`0x7FF0...0`). -/
private theorem nearestOrOverflow_nonneg_fin_or_posInf {x : Rat} {z : BitVec 64}
    (hx : 0 ≤ x) (hno : NearestOrOverflow x z) (hnan : isFloatNaN .d z = false) :
    f64IsFinite z = true ∨ z = 0x7FF0000000000000#64 := by
  by_cases hf : f64IsFinite z = true
  · exact Or.inl hf
  · right
    have hexp : f64Exp z = 2047 := by
      have hnotLt : ¬(f64Exp z < 2047) := fun h => hf ((f64IsFinite_iff_exp_lt z).mpr h)
      have hlt : f64Exp z < 2048 := by
        unfold f64Exp; rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.not_lt.mp hnotLt)
    have hmant : f64Mant z = 0 := by
      by_cases hm0 : f64Mant z = 0
      · exact hm0
      · exfalso
        have hgt : ivExpMask < (z &&& ivAbsMask) := by
          rw [BitVec.lt_def]; unfold ivAbsMask; rw [f64AbsBits_toNat]
          have hde := f64_toNat_decomp z
          have hmlt := f64Mant_lt z
          have h2047 : 2047 * 2 ^ 52 = (ivExpMask : BitVec 64).toNat := by decide
          have hsumLt : 2047 * 2 ^ 52 + f64Mant z < 2 ^ 63 := by
            have h1 := Nat.add_lt_add_left hmlt (2047 * 2 ^ 52)
            exact Nat.lt_of_lt_of_le h1 (by decide)
          have hlt0 : 2047 * 2 ^ 52 < 2047 * 2 ^ 52 + f64Mant z :=
            Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hm0)
          rw [← h2047]
          cases hs : f64Sign z
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, hexp, Nat.zero_add] at hde
            rw [hde, Nat.mod_eq_of_lt hsumLt]; exact hlt0
          · simp only [hs, ↓reduceIte, hexp] at hde
            rw [hde, Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt hsumLt]; exact hlt0
        rw [(f64IsNaN_iff z).mpr hgt] at hnan; cases hnan
    have hde := f64_toNat_decomp z
    cases hs : f64Sign z
    · simp only [hs, hexp, hmant, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hde
      exact BitVec.eq_of_toNat_eq (hde.trans (by decide))
    · exfalso
      simp only [hs, hexp, hmant, ↓reduceIte, Nat.add_zero] at hde
      have hzEq : z = 0xFFF0000000000000#64 := BitVec.eq_of_toNat_eq (hde.trans (by decide))
      rw [hzEq] at hno
      have hupF : f64IsFinite (ivNextUp 0xFFF0000000000000#64) = true := by decide
      have hle := le_ivNextUp_of_nearestOrOverflow hno hupF
      have hupEq : ivNextUp 0xFFF0000000000000#64 = ivMaxFinN := by decide
      rw [hupEq, f64ValRat_maxFinN] at hle
      have hpos : 0 < ((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971 :=
        Rat.mul_pos (Rat.natCast_pos.mpr (by decide)) (pow2Z_pos 971)
      have hneg : -(((2 ^ 53 - 1 : Nat) : Rat) * pow2Z 971) < 0 := by
        have h := Rat.neg_lt_neg hpos; rwa [Rat.neg_zero] at h
      exact Rat.not_le.mpr (r_lt_le hneg hx) hle

private theorem isFloatNaN_pack_of_false {u : UnpackedFloat} (h : u.isNaN = false) :
    isFloatNaN .d (packFloat .d u) = false := by
  change isFloatNaN .d (UnpackedFloat.pack .binary64 u) = false
  cases u with
  | notANumber => cases h
  | infinity s => cases s <;> decide
  | zero s => cases s <;> decide
  | finite s m e hm =>
    unfold UnpackedFloat.pack; dsimp only
    split
    · cases s <;> decide
    · rename_i hno
      split
      · refine isFloatNaN_of_f64IsFinite_true ((f64IsFinite_iff_exp_lt _).mpr ?_)
        rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents,
          BitVec.toNat_ofNat]
        change ((e + 1023 + 52).toNat) % 2048 < 2047
        change ¬(2048 ≤ (e + 1023 + 52).toNat + 1) at hno
        have hlt2047 : (e + 1023 + 52).toNat < 2047 := Nat.lt_of_succ_lt_succ (Nat.lt_of_not_le hno)
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt2047 (by decide))]; exact hlt2047
      · refine isFloatNaN_of_f64IsFinite_true ((f64IsFinite_iff_exp_lt _).mpr ?_)
        rw [← unpackExponent_toNat_eq_f64Exp, UnpackedFloat.unpackExponent_packComponents]
        decide

/-- Same-numerator denominator comparison for `vsolvScalarProxStep`: if `aRef ≤ 2 * aJ`, then
`|vsolvScalarProxStep cJ aJ ...| ≤ 8 * |vsolvScalarProxStep cJ aRef ...| + 12 * eta64`. -/
private theorem vsolvScalarProxStep_abs_le_of_den_le
    {cJ aJ aRef lpJ lnJ loJ hiJ : BitVec 64} {loOpt hiOpt : Option Rat}
    (hcF : f64IsFinite cJ = true) (haF : f64IsFinite aJ = true) (haRefF : f64IsFinite aRef = true)
    (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloD : decodeLoBound loJ = some loOpt) (hhiD : decodeHiBound hiJ = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true)
    (haPos : 0 < f64ValRat aJ) (haRefPos : 0 < f64ValRat aRef)
    (hdenLe : f64ValRat aRef ≤ 2 * f64ValRat aJ)
    (hGoodJ : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
    (hGoodR : ProxInputsOptGood cJ aRef lpJ lnJ loJ hiJ) :
    (f64ValRat (vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ)).abs ≤
      8 * (f64ValRat (vsolvScalarProxStep cJ aRef lpJ lnJ loJ hiJ)).abs + 12 * eta64 := by
  have hdivSign : ∀ {num a : BitVec 64}, f64IsFinite num = true → f64IsFinite a = true →
      0 < f64ValRat a → f64IsFinite (f64Div num a) = true →
      (0 ≤ f64ValRat num → 0 ≤ f64ValRat (f64Div num a)) ∧
      (f64ValRat num ≤ 0 → f64ValRat (f64Div num a) ≤ 0) := by
    intro num a hnumF haF' haPos' hqF
    have h0le := (fdiv_isNearestF64 hnumF haF' (Rat.ne_of_gt haPos') hqF).2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero] at h0le
    refine ⟨fun hnn => r_f64_nn_of_nearest (rat_div_nonneg hnn haPos') h0le, fun hnp => ?_⟩
    have hqnp : f64ValRat num / f64ValRat a ≤ 0 := by
      have h := Rat.neg_le_neg (rat_div_nonneg (by
        have hn := Rat.neg_le_neg hnp; rwa [Rat.neg_zero] at hn) haPos')
      rwa [Rat.neg_zero, Rat.div_def (-f64ValRat num), Rat.neg_mul, Rat.neg_neg, ← Rat.div_def] at h
    exact r_f64_np_of_nearest hqnp h0le
  have hdivCmp : ∀ (num : BitVec 64), f64IsFinite num = true →
      f64IsFinite (f64Div num aJ) = true → f64IsFinite (f64Div num aRef) = true →
      (optClamp loOpt hiOpt (f64ValRat (f64Div num aJ))).abs ≤
        8 * (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))).abs + 12 * eta64 := by
    intro num hnumF hqJF hqRF
    have hqJMix := fdiv_mixedRnErr hnumF haF (Rat.ne_of_gt haPos) hqJF
    have hqRMix := fdiv_mixedRnErr hnumF haRefF (Rat.ne_of_gt haRefPos) hqRF
    unfold MixedRnErr at hqJMix hqRMix
    have hqJSign := hdivSign hnumF haF haPos hqJF
    have hqRSign := hdivSign hnumF haRefF haRefPos hqRF
    have hratio :
        (f64ValRat num / f64ValRat aJ).abs ≤ 2 * (f64ValRat num / f64ValRat aRef).abs := by
      rw [r_abs_div_pos haPos, r_abs_div_pos haRefPos]
      have hm := r_ml (rat_one_div_le_one_div haRefPos hdenLe) (rat_abs_nonneg (f64ValRat num))
      rw [show (f64ValRat num).abs * (1 / (2 * f64ValRat aJ)) =
          (1 / 2) * ((f64ValRat num).abs / f64ValRat aJ) by
        rw [← r_one_div_mul_one_div (Rat.ne_of_gt r_two_pos) (Rat.ne_of_gt haPos),
          ← Rat.mul_assoc, Rat.mul_comm _ (1 / 2), Rat.mul_assoc, r_mul_one_div],
        r_mul_one_div] at hm
      have hm2 := r_ml hm (r_nle 0 2 rfl)
      rwa [← Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.one_mul] at hm2
    have hu4 : u64 ≤ 1 / 4 := by
      have h := r_u_mul_le 1 1 4 rfl; rwa [Rat.one_mul] at h
    by_cases hsmall : (f64ValRat num / f64ValRat aRef).abs ≤ 4 * eta64
    · have hqJAbs : (f64ValRat (f64Div num aJ)).abs ≤ 12 * eta64 := by
        have ht := r_tri_abs (f64ValRat (f64Div num aJ)) (f64ValRat num / f64ValRat aJ)
        have h1 : (f64ValRat (f64Div num aJ)).abs ≤
            (1 + u64) * (f64ValRat num / f64ValRat aJ).abs + eta64 := by
          have h := r_tr ht (r_ar hqJMix)
          rwa [show u64 * (f64ValRat num / f64ValRat aJ).abs + eta64 +
              (f64ValRat num / f64ValRat aJ).abs =
            (1 + u64) * (f64ValRat num / f64ValRat aJ).abs + eta64 by
            rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h
        have h2 : (1 + u64) * (f64ValRat num / f64ValRat aJ).abs ≤ 10 * eta64 := by
          have hm := rat_mul_le_mul_nn r_1pu_nn (rat_abs_nonneg _)
            (show 1 + u64 ≤ 5 / 4 by rw [← r_nadd_q 1 1 4 5 rfl]; exact r_al hu4)
            (r_tr hratio (by
              have h := r_ml hsmall (r_nle 0 2 rfl)
              rwa [← Rat.mul_assoc, r_nmul 2 4 8 rfl] at h))
          rwa [← Rat.mul_assoc, r_qmul_n 5 4 8 10 rfl] at hm
        have hsum := r_tr h1 (r_ar h2)
        rw [show 10 * eta64 + eta64 = 11 * eta64 by
          rw [← r_nadd 10 1 11 rfl, Rat.add_mul, Rat.one_mul]] at hsum
        exact r_tr hsum (r_mr (r_nle 11 12 rfl) r_e_nn)
      have hne := optClamp_nonexpansive hbox (f64ValRat (f64Div num aJ)) 0
      rw [Rat.sub_eq_add_neg (f64ValRat (f64Div num aJ)), Rat.neg_zero, Rat.add_zero] at hne
      have hz := optClamp_zero_abs_le hbox (u := f64ValRat (f64Div num aRef))
      have hstep := r_tr (r_tri_abs _ (optClamp loOpt hiOpt 0)) (r_add_le (r_tr hne hqJAbs) hz)
      rw [Rat.add_comm] at hstep
      exact r_tr hstep (r_ar (r_one_le_mul (r_nle 1 8 rfl) (rat_abs_nonneg _)))
    · have hbig : 4 * eta64 < (f64ValRat num / f64ValRat aRef).abs := Rat.not_le.mp hsmall
      have h4e : eta64 ≤ (1 / 4) * (f64ValRat num / f64ValRat aRef).abs := by
        have hm := r_ml (Rat.le_of_lt hbig) (r_qnn 1 4 rfl)
        rwa [← Rat.mul_assoc, r_qmul_n 1 4 4 1 rfl, Rat.one_mul] at hm
      have hqRGe : (1 / 2) * (f64ValRat num / f64ValRat aRef).abs ≤
          (f64ValRat (f64Div num aRef)).abs := by
        have ht := r_tri_abs (f64ValRat num / f64ValRat aRef) (f64ValRat (f64Div num aRef))
        rw [r_abs_sub_comm] at ht
        have h1 := r_tr ht (r_ar (r_tr hqRMix (r_add_le (r_mr hu4 (rat_abs_nonneg _)) h4e)))
        rw [← Rat.add_mul, r_add_div, r_nadd 1 1 2 rfl, r_qeq_q 2 4 1 2 rfl] at h1
        have h2 := r_ar (c := -((1 / 2) * (f64ValRat num / f64ValRat aRef).abs)) h1
        have hhalfSub : ∀ z : Rat, z + -((1 / 2) * z) = (1 / 2) * z := fun z => by
          have h : (1 / 2 : Rat) * z + (1 / 2) * z = z := by
            rw [← Rat.add_mul, r_add_div, r_nadd 1 1 2 rfl, r_qeq_n 2 2 1 rfl, Rat.one_mul]
          have hc := congrArg (· + -((1 / 2 : Rat) * z)) h
          rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hc
          exact hc.symm
        rwa [hhalfSub,
          show (1 / 2) * (f64ValRat num / f64ValRat aRef).abs +
              (f64ValRat (f64Div num aRef)).abs +
              -((1 / 2) * (f64ValRat num / f64ValRat aRef).abs) =
            (f64ValRat (f64Div num aRef)).abs by
            rw [show (1 / 2) * (f64ValRat num / f64ValRat aRef).abs +
                (f64ValRat (f64Div num aRef)).abs +
                -((1 / 2) * (f64ValRat num / f64ValRat aRef).abs) =
              ((1 / 2) * (f64ValRat num / f64ValRat aRef).abs +
                -((1 / 2) * (f64ValRat num / f64ValRat aRef).abs)) +
                (f64ValRat (f64Div num aRef)).abs by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]] at h2
      have hqJLe : (f64ValRat (f64Div num aJ)).abs ≤ 8 * (f64ValRat (f64Div num aRef)).abs := by
        have ht := r_tri_abs (f64ValRat (f64Div num aJ)) (f64ValRat num / f64ValRat aJ)
        have h2 : (f64ValRat (f64Div num aJ)).abs ≤
            (5 / 4) * (f64ValRat num / f64ValRat aJ).abs + eta64 := by
          have h := r_tr ht (r_ar (r_tr hqJMix (r_ar (r_mr hu4 (rat_abs_nonneg _)))))
          rwa [show (1 / 4) * (f64ValRat num / f64ValRat aJ).abs + eta64 +
              (f64ValRat num / f64ValRat aJ).abs =
            (5 / 4) * (f64ValRat num / f64ValRat aJ).abs + eta64 by
            rw [← r_nadd_q 1 1 4 5 rfl, Rat.add_mul, Rat.one_mul]; ac_rfl] at h
        have h3 : (5 / 4) * (f64ValRat num / f64ValRat aJ).abs ≤
            (10 / 4) * (f64ValRat num / f64ValRat aRef).abs := by
          have h := r_ml hratio (r_qnn 5 4 rfl)
          rwa [← Rat.mul_assoc, show (5 / 4 : Rat) * 2 = 10 / 4 by
            rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((4 : Rat)⁻¹), ← Rat.mul_assoc,
              r_nmul 5 2 10 rfl, ← Rat.div_def]] at h
        have h4 : (10 / 4) * (f64ValRat num / f64ValRat aRef).abs +
            (1 / 4) * (f64ValRat num / f64ValRat aRef).abs ≤
            4 * (f64ValRat num / f64ValRat aRef).abs := by
          rw [← Rat.add_mul, r_add_div, r_nadd 10 1 11 rfl]
          exact r_mr (r_qle_n 11 4 4 rfl) (rat_abs_nonneg _)
        have h5 : 4 * (f64ValRat num / f64ValRat aRef).abs ≤
            8 * (f64ValRat (f64Div num aRef)).abs := by
          have h := r_ml hqRGe (r_nle 0 8 rfl)
          rwa [← Rat.mul_assoc, r_nmul_q 8 1 2 4 rfl] at h
        exact r_tr h2 (r_tr (r_add_le h3 h4e) (r_tr h4 h5))
      have hsc : (optClamp loOpt hiOpt (f64ValRat (f64Div num aJ))).abs ≤
          8 * (optClamp loOpt hiOpt (f64ValRat (f64Div num aRef))).abs := by
        by_cases hnn : 0 ≤ f64ValRat num
        · have hj0 := hqJSign.1 hnn; have hr0 := hqRSign.1 hnn
          rw [rat_abs_of_nn hj0, rat_abs_of_nn hr0] at hqJLe
          by_cases hle : f64ValRat (f64Div num aJ) ≤ f64ValRat (f64Div num aRef)
          · exact r_tr (UnifiedProb.optClamp_mono_of_same_sign hbox (Or.inl ⟨hj0, hle⟩))
              (r_one_le_mul (r_nle 1 8 rfl) (rat_abs_nonneg _))
          · exact UnifiedProb.optClamp_abs_le_scale hbox (r_nle 1 8 rfl)
              (Or.inl ⟨hr0, Rat.le_of_lt (Rat.not_le.mp hle), hqJLe⟩)
        · have hnp : f64ValRat num ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hnn)
          have hj0 := hqJSign.2 hnp; have hr0 := hqRSign.2 hnp
          rw [r_abs_np hj0, r_abs_np hr0] at hqJLe
          by_cases hle : f64ValRat (f64Div num aRef) ≤ f64ValRat (f64Div num aJ)
          · exact r_tr (UnifiedProb.optClamp_mono_of_same_sign hbox (Or.inr ⟨hle, hj0⟩))
              (r_one_le_mul (r_nle 1 8 rfl) (rat_abs_nonneg _))
          · have hge : 8 * f64ValRat (f64Div num aRef) ≤ f64ValRat (f64Div num aJ) := by
              have h := Rat.neg_le_neg hqJLe
              rwa [Rat.mul_neg, Rat.neg_neg, Rat.neg_neg] at h
            exact UnifiedProb.optClamp_abs_le_scale hbox (r_nle 1 8 rfl)
              (Or.inr ⟨hge, Rat.le_of_lt (Rat.not_le.mp hle), hr0⟩)
      exact r_tr hsc (r_le_add_r (r_mn (r_nle 0 12 rfl) r_e_nn))
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  have haRGt0 : fcmpLeaf .gt .d aRef 0#64 = true := (fcmpLeaf_gt_zero_iff haRefF).mpr haRefPos
  unfold vsolvScalarProxStep
  simp only [haGt0, haRGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : fcmpLeaf .gt .d cJ lpJ = true
  · simp only [hgt, ↓reduceIte]
    have hgtR := (fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt
    have ⟨_, hsubF, _, hqJF⟩ := hGoodJ.2.2.2.2.2.2.2.1 hgtR
    have ⟨_, _, _, hqRF⟩ := hGoodR.2.2.2.2.2.2.2.1 hgtR
    rw [(ivClampOpt_eq_optClamp hqJF hloD hhiD hbox).2,
      (ivClampOpt_eq_optClamp hqRF hloD hhiD hbox).2]
    exact hdivCmp (f64Sub cJ lpJ) hsubF hqJF hqRF
  · have hgtF : fcmpLeaf .gt .d cJ lpJ = false := Bool.eq_false_iff.mpr hgt
    have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
      rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
    by_cases hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
    · simp only [hgtF, hlt, Bool.false_eq_true, ↓reduceIte]
      have hltR : f64ValRat cJ < -f64ValRat lnJ := by
        have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
      have ⟨_, haddF, _, hqJF⟩ := hGoodJ.2.2.2.2.2.2.2.2 hltR
      have ⟨_, _, _, hqRF⟩ := hGoodR.2.2.2.2.2.2.2.2 hltR
      rw [(ivClampOpt_eq_optClamp hqJF hloD hhiD hbox).2,
        (ivClampOpt_eq_optClamp hqRF hloD hhiD hbox).2]
      exact hdivCmp (f64Add cJ lnJ) haddF hqJF hqRF
    · have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
      simp only [hgtF, hltF, Bool.false_eq_true, ↓reduceIte]
      exact r_tr (r_one_le_mul (r_nle 1 8 rfl) (rat_abs_nonneg _))
        (r_le_add_r (r_mn (r_nle 0 12 rfl) r_e_nn))

/-- Tiny-radius error helper: from `SglTinyWitness ... hiVal` and `|nbVal| ≤ pow2Z (-393)`,
proves `|nbVal - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl`. -/
private theorem sgl_tiny_to_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx hiVal nbVal : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520))
    (hxInfErr : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64)
    (ha0 : 0 ≤ aEx)
    (hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal)
    (hnbSmall : nbVal.abs ≤ pow2Z (-393)) :
    (nbVal - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c =>
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo c) (r_le_add_l hLgNN))
  have hbPos : 0 < bEx := r_le_lt ha0 hab
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (P.blockSize_le_p gF)
  have h2T0 := sgl_two_inf_le_T0 R hp2
  have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
    r_tr (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
      ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
  have hT0γNN : 0 ≤ R.T0_sgl * R.γ_sgl_rel := r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  by_cases hγBig : 1 ≤ R.γ_sgl_rel
  · have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
      have h := r_one_le_mul hγBig (Rat.le_of_lt R.T0_sgl_pos); rwa [Rat.mul_comm] at h
    have h1 : R.M_z / R.ρMin + R.M_β ≤ R.T0_sgl :=
      r_tr (r_one_le_mul (r_nle 1 2 rfl) (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)) h2T0
    have htot := r_tr (r_abs_sub_le_add nbVal _)
      (r_add_le (r_tr hnbSmall (pow2Z_le_of_le (by decide : (-393 : Int) ≤ -330)))
        (r_tr hwInfLe (r_tr h1 hT0γ)))
    unfold Tier2BlockRegime.ε_sgl
    refine r_tr htot ?_
    rw [show R.ε_elit + R.M_z / R.wMin *
          ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
        R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
      (pow2Z (-330) + R.T0_sgl * R.γ_sgl_rel) + (R.ε_elit + R.M_z / R.wMin *
        ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
          (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin) by ac_rfl]
    exact r_le_add_r (r_an (r_an R.ε_elit_nonneg (sgl_mzγ_nn R)) (sgl_term4_nn R))
  · have hγLt1 : R.γ_sgl_rel < 1 := Rat.not_le.mp hγBig
    have h393_397 : pow2Z (-393) + pow2Z (-397) + eta64 ≤ pow2Z (-330) := by
      have h1 := pow2Z_sum_le_z (Rat.le_refl : pow2Z (-393) ≤ pow2Z (-393))
        (Rat.le_refl : pow2Z (-397) ≤ pow2Z (-397)) (k := -393) (c := -392)
        (by decide) (by decide) (by decide)
      have h2 := pow2Z_sum_le_z h1 eta64_le_pow2Z_z (k := -392) (c := -391)
        (by decide) (by decide) (by decide)
      exact r_tr h2 (pow2Z_le_of_le (by decide))
    rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, _, htmCoord, htmA⟩
    · have hxInfSmall :
          (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤ pow2Z (-397) :=
        sgl_xInf_small_of_tHi htHiSmall hxInfCoord
      have hwLe : (P.sglProxCoord gF Lg β j bEx).abs ≤
          pow2Z (-397) + (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have ht := r_tri_abs (P.sglProxInfCoord Lg β j)
          (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
        rw [r_abs_sub_comm] at ht
        have hsum := r_tr (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
          (r_tr ht (r_add_le hxInfErr hxInfSmall))
        rwa [show (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 + pow2Z (-397) =
          pow2Z (-397) + (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 by ac_rfl] at hsum
      have h12le16 : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (r_al (r_mr (r_mr (r_nle 12 16 rfl) r_u_nn) (r_mz_dz_nn R))) R.hρMinPos
      have htot := r_tr (r_abs_sub_le_add nbVal _) (r_add_le hnbSmall hwLe)
      rw [show pow2Z (-393) + (pow2Z (-397) + (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin +
          eta64) =
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + (pow2Z (-393) + pow2Z (-397) + eta64) by
        ac_rfl] at htot
      unfold Tier2BlockRegime.ε_sgl
      refine r_tr htot (r_tr (r_add_le h12le16 h393_397) ?_)
      rw [show R.ε_elit + R.M_z / R.wMin *
            ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
          R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
        (R.ε_elit + R.M_z / R.wMin *
            ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) + R.T0_sgl * R.γ_sgl_rel) +
          ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330)) by ac_rfl]
      exact r_le_add_l (r_an (r_an R.ε_elit_nonneg (sgl_mzγ_nn R)) hT0γNN)
    · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
        r_tr (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by decide))
      have htmHitPos : 0 < f64ValRat tmHit := r_lt_le (pow2Z_pos (-400)) htmLo
      have hHitCoord := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      have hHitErr : (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val) -
          P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
          (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have h := hHitCoord.2.2.2.2.2.2.2.2.2.2.1; rw [hLgV] at h; exact h
      have hxHitExBd : (P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
          pow2Z (-397) + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
        have ht := r_tri_abs (P.sglProxCoord gF Lg β j (f64ValRat tmHit))
          (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
        rw [r_abs_sub_comm] at ht
        have hsum := r_tr ht (r_add_le hHitErr (htmCoord j hj0 hj1))
        rwa [show (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 + pow2Z (-397) =
          pow2Z (-397) + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 by ac_rfl] at hsum
      have h15le16 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (r_al (r_mr (r_mr (r_nle 15 16 rfl) r_u_nn) (r_mz_dz_nn R))) R.hρMinPos
      by_cases hble : bEx ≤ f64ValRat tmHit
      · have hwLe := r_tr (P.sglProxCoord_mono_abs gF hLgNN hApos hbPos hble β j) hxHitExBd
        have htot := r_tr (r_abs_sub_le_add nbVal _) (r_add_le hnbSmall hwLe)
        rw [show pow2Z (-393) + (pow2Z (-397) + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin +
            eta64) =
          (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + (pow2Z (-393) + pow2Z (-397) + eta64) by
          ac_rfl] at htot
        unfold Tier2BlockRegime.ε_sgl
        refine r_tr htot (r_tr (r_add_le h15le16 h393_397) ?_)
        rw [show R.ε_elit + R.M_z / R.wMin *
              ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
                (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
            R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
          (R.ε_elit + R.M_z / R.wMin *
              ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
                (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) + R.T0_sgl * R.γ_sgl_rel) +
            ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330)) by ac_rfl]
        exact r_le_add_l (r_an (r_an R.ε_elit_nonneg (sgl_mzγ_nn R)) hT0γNN)
      · have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos htmHitPos hbPos β j
        have haBd := htmA hγLt1
        have htmLeT0 : f64ValRat tmHit ≤ R.T0_sgl := by
          have hT1 : (1 : Rat) ≤ R.T0_sgl := by
            unfold Tier2BlockRegime.T0_sgl
            exact r_le_add_l (r_mn r_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ))
          have h1 : pow2Z (-398) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
          exact r_tr (Rat.le_of_lt htmHi) (r_tr h1 hT1)
        have hbSubTm : (bEx - f64ValRat tmHit).abs ≤
            R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
          rw [rat_abs_of_nn (r_sub_nn (Rat.le_of_lt (Rat.not_le.mp hble)))]
          have h1 : f64ValRat tmHit + P.gWeight gF / R.ρMin ≤ R.T0_sgl + R.M_w / R.ρMin :=
            r_add_le htmLeT0 (rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos)
          have h2 := r_mr h1 (rat_div_nonneg R.γ_sgl_rel_nonneg r_two_pos)
          have h3 : (R.T0_sgl + R.M_w / R.ρMin) * (R.γ_sgl_rel / 2) ≤
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
            rw [r_div2_eq, show (R.T0_sgl + R.M_w / R.ρMin) * ((1 / 2) * R.γ_sgl_rel) =
              (1 / 2) * ((R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) by ac_rfl]
            exact r_le_one_mul (r_qle_n 1 2 1 rfl)
              (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos))
                R.γ_sgl_rel_nonneg)
          have haSub : aEx - f64ValRat tmHit ≤ (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel := by
            have h := r_ar (c := -f64ValRat tmHit) haBd
            rw [Rat.add_comm (f64ValRat tmHit), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
              ← Rat.sub_eq_add_neg] at h
            exact r_tr h (r_tr h2 h3)
          have hbEq : bEx - f64ValRat tmHit = R.T0_sgl / pow2Nat 100 + (aEx - f64ValRat tmHit) := by
            rw [← hdiff]; simp only [Rat.sub_eq_add_neg]
            rw [show bEx + -aEx + (aEx + -f64ValRat tmHit) =
              (-aEx + aEx) + (bEx + -f64ValRat tmHit) by ac_rfl, Rat.neg_add_cancel, Rat.zero_add]
          rw [hbEq]; exact r_al haSub
        have hsExLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
          r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
            ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
        have hLipBd :
            (P.sglProxCoord gF Lg β j bEx - P.sglProxCoord gF Lg β j (f64ValRat tmHit)).abs ≤
            (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
          have h1 : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs /
              P.gWeight gF ≤ R.M_z / R.wMin :=
            r_tr (rat_div_le_div_of_nonneg_right hsExLe hgwPos)
              (r_div_le_div_inv R.M_z_nonneg R.hwMinPos (R.hgwLo gF hkind hgwPos))
          have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
            h1 hbSubTm
          have h3 : R.T0_sgl / pow2Nat 100 + (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel ≤
              (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel :=
            r_ar (r_le_add_l (r_an (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos))
              (r_mn (r_nle 0 4 rfl) r_e_nn)))
          exact r_tr hLip (r_tr h2 (r_ml h3 (rat_div_nonneg R.M_z_nonneg R.hwMinPos)))
        have ht1 := r_tri_sub nbVal (P.sglProxCoord gF Lg β j (f64ValRat tmHit))
          (P.sglProxCoord gF Lg β j bEx)
        rw [r_abs_sub_comm (P.sglProxCoord gF Lg β j (f64ValRat tmHit))] at ht1
        have ht2 := r_tr (r_abs_sub_le_add nbVal _) (r_add_le hnbSmall hxHitExBd)
        rw [show pow2Z (-393) + (pow2Z (-397) + (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin +
            eta64) =
          (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + (pow2Z (-393) + pow2Z (-397) + eta64) by
          ac_rfl] at ht2
        have htot := r_tr ht1 (r_add_le (r_tr ht2 (r_add_le h15le16 h393_397)) hLipBd)
        unfold Tier2BlockRegime.ε_sgl
        refine r_tr htot ?_
        rw [show R.ε_elit + R.M_z / R.wMin *
              ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
                (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
            R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
          ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) +
            R.M_z / R.wMin * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)) + (R.ε_elit + R.T0_sgl * R.γ_sgl_rel)
          by ac_rfl]
        exact r_le_add_r (r_an R.ε_elit_nonneg hT0γNN)

/-- Helper for `t_star > 0` in `1 ≤ R.γ_sgl_rel` (covers both finite and `+∞` `aJ`). -/
private theorem sgl_tStar_pos_bigγ_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg bEx : Rat}
    (_hLgF : f64IsFinite LgW = true) (_hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htsF : f64IsFinite tStar = true) (htsPos : 0 < f64ValRat tStar)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hbPos : 0 < bEx) (hγBig : 1 ≤ R.γ_sgl_rel)
    (j : Fin P.p)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (_hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (_hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (ha1NN : (UnpackedFloat.add .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (pb.rhoWs.getD j.val 0#64))).isNaN = false)
    (ha1F : f64IsFinite (f64Add LgW (pb.rhoWs.getD j.val 0#64)) = true)
    (ha1Lo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat (f64Add LgW (pb.rhoWs.getD j.val 0#64))) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
      (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
    ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  have htsNe : f64ValRat tStar ≠ 0 := Rat.ne_of_gt htsPos
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c =>
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo c) (r_le_add_l hLgNN))
  have hLgRhoPos : 0 < Lg + P.rho j := hApos j
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (P.blockSize_le_p gF)
  have h2T0 := sgl_two_inf_le_T0 R hp2
  have hwInfLe : (P.sglProxCoord gF Lg β j bEx).abs ≤ R.M_z / R.ρMin + R.M_β :=
    r_tr (P.sglProxCoord_abs_le_inf gF hApos hbPos β j)
      ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j)
  have hT0γ : R.T0_sgl ≤ R.T0_sgl * R.γ_sgl_rel := by
    have h := r_one_le_mul hγBig (Rat.le_of_lt R.T0_sgl_pos); rwa [Rat.mul_comm] at h
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htsF htsNe
  have hqPosOrInf : (f64IsFinite (f64Div gwW tStar) = true ∧ 0 ≤ f64ValRat (f64Div gwW tStar)) ∨
      f64Div gwW tStar = 0x7FF0000000000000#64 := by
    have h1 := nearestOrOverflow_nonneg_fin_or_posInf
      (by rw [hgwV]; exact rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) hqNO
      (isFloatNaN_pack_of_false hqNN)
    rcases h1 with hf | hpi
    · left; refine ⟨hf, ?_⟩
      have h0 := (fdiv_isNearestF64 hgwF htsF htsNe hf).2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, hgwV] at h0
      exact r_f64_nn_of_nearest (rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) h0
    · exact Or.inr hpi
  have ha1NN2 : 0 ≤ f64ValRat (f64Add LgW rhoJ) :=
    r_tr (r_mn r_1mu_nn (Rat.le_of_lt hLgRhoPos)) ha1Lo
  have haJOrInf : (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ((f64IsFinite (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = true ∧
        (1 - 2 * u64) * (Lg + P.rho j) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))) ∨
       f64Add (f64Add LgW rhoJ) (f64Div gwW tStar) = 0x7FF0000000000000#64) := by
    rcases hqPosOrInf with ⟨hqF, hqValNN⟩ | hqInf
    · have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
      refine ⟨haJNN, ?_⟩
      have h1 := nearestOrOverflow_nonneg_fin_or_posInf (r_an ha1NN2 hqValNN) haJNO
        (isFloatNaN_pack_of_false haJNN)
      rcases h1 with haJF | hpi
      · left; refine ⟨haJF, ?_⟩
        have hrel := fadd_exact_subnormal_relErr ha1F hqF haJF
        rw [rat_abs_of_nn (r_an ha1NN2 hqValNN)] at hrel
        have hlo : (1 - u64) * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) ≤
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
          have h := r_ar (c := f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar))
            (rat_abs_le_iff.mp hrel).1
          rwa [Rat.sub_eq_add_neg (f64ValRat _), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
            show -(u64 * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar))) +
                (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) =
              (1 - u64) * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) by
              rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
        have ha := r_ml (r_tr ha1Lo (r_le_add_r hqValNN)) r_1mu_nn
        have hc : (1 - 2 * u64) * (Lg + P.rho j) ≤ (1 - u64) * ((1 - u64) * (Lg + P.rho j)) := by
          rw [← Rat.mul_assoc]
          refine r_mr ?_ (Rat.le_of_lt hLgRhoPos)
          rw [show (1 - u64) * (1 - u64) = (1 - 2 * u64) + ratSq u64 by
            unfold ratSq; rw [r_mul_sub, r_sub_mul, r_sub_mul]
            simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show 1 + -u64 + (-u64 + u64 * u64) = 1 + (-u64 + -u64) + u64 * u64 by ac_rfl,
              ← Rat.neg_add, ← r_two_mul]]
          exact r_le_add_r (ratSq_nonneg u64)
        exact r_tr hc (r_tr ha hlo)
      · exact Or.inr hpi
    · rw [hqInf]; have ⟨h1, h2⟩ := f64Add_posInf_eq ha1F; exact ⟨h1, Or.inr h2⟩
  rcases haJOrInf.2 with ⟨haJF, haJLo⟩ | haJInf
  · have h2u : 2 * u64 ≤ 1 / 4 := r_u_mul_le 2 1 4 rfl
    have h1m2uHalf : (1 / 2 : Rat) ≤ 1 - 2 * u64 := by
      rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl (r_tr h2u (r_qle 1 4 1 2 rfl))
    have h1m2uPos : 0 < 1 - 2 * u64 :=
      r_lt_le (rat_div_pos (r_nat_pos (n := 1) rfl) r_two_pos) h1m2uHalf
    have haJPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) :=
      r_lt_le (rat_mul_pos h1m2uPos hLgRhoPos) haJLo
    have h1m2 : (1 - 2 * u64) * R.ρMin ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) :=
      r_tr (r_ml (r_tr (R.hrhoLo j) (r_le_add_l hLgNN)) (Rat.le_of_lt h1m2uPos)) haJLo
    have haJLoHalf : R.ρMin / 2 ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
      rw [r_div2_eq]; exact r_tr (r_mr h1m2uHalf (Rat.le_of_lt R.hρMinPos)) h1m2
    have hdivBd := sgl_divBd_800' R hzj403 haJLoHalf
    have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
      hlpNN hlnNN (r_an (P.hlamPos j) (P.hlamNeg j)) haJPos haJPos hzjErr (r_abs_sub_self_le0 _)
      (by rw [hlpV]; exact r_abs_sub_self_le0 _) (by rw [hlnV]; exact r_abs_sub_self_le0 _)
      (r_tr hzj403 (pow2Z_le_of_le (by decide))) hdivBd
    rcases hprox with ⟨hGood, hnbF, hnbSat, hnbErr0⟩
    refine ⟨hqNN, ha1NN, haJOrInf.1, Or.inl hGood, hnbF, hnbSat, ?_⟩
    let aVal := f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
    have hinv : 1 / aVal ≤ (1 + 4 * u64) / R.ρMin := by
      have h1 := rat_one_div_le_one_div (rat_mul_pos h1m2uPos R.hρMinPos) h1m2
      have h2 := r_inv_one_sub_mul_le (r_mn (r_nle 0 2 rfl) r_u_nn)
        (r_tr h2u (r_qle 1 4 1 2 rfl)) R.hρMinPos
      rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl] at h2
      exact r_tr h1 h2
    have hclBd : (optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)).abs ≤
        (1 + 4 * u64) * (R.M_z / R.ρMin) + R.M_β := by
      have h1 := optClamp_abs_le_add_feas (P.hbox j) (hBox j)
        (u := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)
      rw [r_abs_div_pos haJPos] at h1
      have hsLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
        r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
      have hq1 := rat_div_le_div_of_nonneg_right hsLe haJPos
      have hq2 := r_ml hinv R.M_z_nonneg
      rw [r_mul_one_div, show R.M_z * ((1 + 4 * u64) / R.ρMin) = (1 + 4 * u64) * (R.M_z / R.ρMin)
        by simp only [Rat.div_def]; ac_rfl] at hq2
      exact r_tr h1 (r_add_le (r_tr hq1 hq2) (hβBd j))
    have hnbErr1 : (f64ValRat nb - optClamp (P.lo j) (P.hi j)
          (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal)).abs ≤
        (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
      have hsCLe :
          (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs ≤ R.M_z + R.δ_z :=
        r_tr (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
      have hnum : (2 + u64) * u64 *
            (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs +
          R.δ_z ≤ R.δ_z + 3 * u64 * (R.M_z + R.δ_z) := by
        have h1 := r_ml hsCLe (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn)
        have h23 : 2 + u64 ≤ 3 := by
          rw [← r_nadd 2 1 3 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
        rw [Rat.add_comm _ R.δ_z]
        exact r_al (r_tr h1 (r_mr (r_mr h23 r_u_nn) (r_mz_dz_nn R)))
      have hnumNN : 0 ≤ R.δ_z + 3 * u64 * (R.M_z + R.δ_z) :=
        r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 3 rfl) r_u_nn) (r_mz_dz_nn R))
      have h1 := rat_div_le_div_of_nonneg_right hnum haJPos
      have h2 := r_ml hinv hnumNN
      rw [r_mul_one_div, show (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) * ((1 + 4 * u64) / R.ρMin) =
        ((1 + 4 * u64) * (R.δ_z + 3 * u64 * (R.M_z + R.δ_z))) / R.ρMin by
        simp only [Rat.div_def]; ac_rfl] at h2
      have h3 : (1 + 4 * u64) * (R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) ≤
          R.δ_z + 10 * u64 * (R.M_z + R.δ_z) := by
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (4 * u64)]
        have ha := r_ml (r_le_add_l R.M_z_nonneg : R.δ_z ≤ R.M_z + R.δ_z)
          (r_mn (r_nle 0 4 rfl) r_u_nn)
        have hb := r_le_one_mul (r_tr (r_u_mul_le 4 1 1 rfl) (r_qle_n 1 1 1 rfl))
          (r_mn (r_mn (r_nle 0 3 rfl) r_u_nn) (r_mz_dz_nn R))
        have hsum := r_al (c := R.δ_z + 3 * u64 * (R.M_z + R.δ_z)) (r_add_le ha hb)
        rwa [show R.δ_z + 3 * u64 * (R.M_z + R.δ_z) +
            (4 * u64 * (R.M_z + R.δ_z) + 3 * u64 * (R.M_z + R.δ_z)) =
          R.δ_z + 10 * u64 * (R.M_z + R.δ_z) by
          rw [Rat.add_assoc R.δ_z, ← Rat.add_assoc (3 * u64 * _), ← Rat.add_mul, ← Rat.add_mul,
            ← Rat.add_mul, ← Rat.add_mul, r_nadd 3 4 7 rfl, r_nadd 7 3 10 rfl]] at hsum
      have h4 := rat_div_le_div_of_nonneg_right h3 R.hρMinPos
      dsimp only [nb, sglXFlWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ, aVal] at hnbErr0 ⊢
      rw [Rat.add_zero, Rat.mul_zero, show (0 : Rat) / (aVal * aVal) = 0 by
        rw [Rat.div_def, Rat.zero_mul], Rat.add_zero, r_add_div, r_add_div,
        show (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs +
            u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs =
          (2 + u64) * u64 * (ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)).abs by
          rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_mul, Rat.add_mul (2 : Rat), r_two_mul,
            Rat.add_mul, Rat.add_mul]; ac_rfl] at hnbErr0
      exact r_tr hnbErr0 (r_ar (r_tr h1 (r_tr h2 h4)))
    have ht1 := r_tri_sub (f64ValRat nb)
      (optClamp (P.lo j) (P.hi j)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j) / aVal))
      (P.sglProxCoord gF Lg β j bEx)
    have ht2 := r_tr (r_abs_sub_le_add _ _) (r_add_le hclBd hwInfLe)
    rw [Rat.add_mul (1 : Rat), Rat.one_mul,
      show R.M_z / R.ρMin + 4 * u64 * (R.M_z / R.ρMin) + R.M_β + (R.M_z / R.ρMin + R.M_β) =
        2 * (R.M_z / R.ρMin + R.M_β) + 4 * u64 * (R.M_z / R.ρMin) by
        rw [r_two_mul]; ac_rfl] at ht2
    have h4uMz : 4 * u64 * (R.M_z / R.ρMin) + (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin := by
      rw [show 4 * u64 * (R.M_z / R.ρMin) = 4 * u64 * R.M_z / R.ρMin by
          simp only [Rat.div_def]; ac_rfl, r_add_div]
      refine rat_div_le_div_of_nonneg_right ?_ R.hρMinPos
      have h1 := r_ml (r_le_add_r R.δ_z_nonneg : R.M_z ≤ R.M_z + R.δ_z)
        (r_mn (r_nle 0 4 rfl) r_u_nn)
      have h2 := r_ar (c := R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) h1
      rw [show 4 * u64 * (R.M_z + R.δ_z) + (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) =
        R.δ_z + 14 * u64 * (R.M_z + R.δ_z) by
        rw [Rat.add_comm (4 * u64 * _), Rat.add_assoc R.δ_z, ← Rat.add_mul, ← Rat.add_mul,
          r_nadd 10 4 14 rfl]] at h2
      exact r_tr h2 (r_al (r_mr (r_mr (r_nle 14 16 rfl) r_u_nn) (r_mz_dz_nn R)))
    have heta330 : eta64 ≤ pow2Z (-330) := by unfold eta64; exact pow2Z_le_of_le (by decide)
    have htot := r_tr ht1 (r_add_le hnbErr1 ht2)
    rw [show (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 +
        (2 * (R.M_z / R.ρMin + R.M_β) + 4 * u64 * (R.M_z / R.ρMin)) =
      2 * (R.M_z / R.ρMin + R.M_β) +
        (4 * u64 * (R.M_z / R.ρMin) + (R.δ_z + 10 * u64 * (R.M_z + R.δ_z)) / R.ρMin) + eta64 by
      ac_rfl] at htot
    unfold Tier2BlockRegime.ε_sgl
    refine r_tr htot (r_tr (r_add_le (r_add_le (r_tr h2T0 hT0γ) h4uMz) heta330) ?_)
    rw [show R.ε_elit + R.M_z / R.wMin *
          ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
        R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
      (R.ε_elit + R.M_z / R.wMin * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
        (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)) +
      (R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330)) by
      ac_rfl]
    exact r_le_add_l (r_an R.ε_elit_nonneg (sgl_mzγ_nn R))
  · have hp := vsolvScalarProxStep_posInf hzjF hlpF hlnF hloD hhiD (P.hbox j) hlpNN hlnNN
      (r_tr hzj403 (pow2Z_le_of_le (by decide)))
    have hGood : ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
        lpJ lnJ loJ hiJ := by rw [haJInf]; exact hp.1
    have hnbEq2 : nb = vsolvScalarProxStep zj 0x7FF0000000000000#64 lpJ lnJ loJ hiJ := by
      dsimp only [nb]; unfold sglXFlWord; rw [haJInf]
    refine ⟨hqNN, ha1NN, haJOrInf.1, hGood, hnbEq2 ▸ hp.2.1, hnbEq2 ▸ hp.2.2.2, ?_⟩
    rw [hnbEq2, hp.2.2.1]
    exact sgl_clamp0_bigγ_err R gF hsz2 hLgNN hLgLe hBox hβBd hbPos hγBig j

private theorem sgl_clamp0_tiny_small {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx hiVal : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hxInfSat : loSat (P.lo j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) ∧
      hiSat (P.hi j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520))
    (hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal) :
    (optClamp (P.lo j) (P.hi j) 0).abs ≤ pow2Z (-393) := by
  have h393' : pow2Z (-397) ≤ pow2Z (-393) := pow2Z_le_of_le (by decide)
  rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, _, htmCoord, _⟩
  · have hle := optClamp_zero_abs_le (P.hbox j)
      (u := f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val))
    rw [optClamp_eq_self hxInfSat.1 hxInfSat.2] at hle
    exact r_tr hle (r_tr (sgl_xInf_small_of_tHi htHiSmall hxInfCoord) h393')
  · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
      r_tr (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by decide))
    have hHitC := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
      hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
      hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
    have hHitSat :
        loSat (P.lo j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) ∧
        hiSat (P.hi j) (f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val)) :=
      hHitC.2.2.2.2.2.2.2.2.2.1
    have hle := optClamp_zero_abs_le (P.hbox j)
      (u := f64ValRat (sglXFlWord pb LgW gwW tmHit betaWs gradWs j.val))
    rw [optClamp_eq_self hHitSat.1 hHitSat.2] at hle
    exact r_tr hle (r_tr (htmCoord j hj0 hj1) h393')

/-- Helper for `t_star > 0` in tiny-radius mode (covers finite AND `+∞` `aJ`). -/
private theorem sgl_tStar_pos_tiny_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx hiVal : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htsF : f64IsFinite tStar = true) (htsPos : 0 < f64ValRat tStar)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (htsLeHi : f64ValRat tStar ≤ (1 + 4 * u64) * hiVal + eta64)
    (hTiny : SglTinyWitness R gF pb LgW gwW tHi betaWs gradWs aEx hiVal)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (ha1NN : (UnpackedFloat.add .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (pb.rhoWs.getD j.val 0#64))).isNaN = false)
    (ha1F : f64IsFinite (f64Add LgW (pb.rhoWs.getD j.val 0#64)) = true)
    (ha1Lo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat (f64Add LgW (pb.rhoWs.getD j.val 0#64)))
    (hGoodInf : ProxInputsOptGood (sglZjWord LgW betaWs gradWs j.val)
      (f64Add LgW (pb.rhoWs.getD j.val 0#64)) (pb.lpWs.getD j.val 0#64)
      (pb.lnWs.getD j.val 0#64) (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64))
    (hxInfSat : loSat (P.lo j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) ∧
      hiSat (P.hi j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520))
    (hxInfErr : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
      (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
    ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  have htsNe : f64ValRat tStar ≠ 0 := Rat.ne_of_gt htsPos
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hρLeLg : R.ρMin ≤ Lg + P.rho j := r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
  have hLgRhoPos : 0 < Lg + P.rho j := r_lt_le R.hρMinPos hρLeLg
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htsF htsNe
  have hqPosOrInf : (f64IsFinite (f64Div gwW tStar) = true ∧ 0 ≤ f64ValRat (f64Div gwW tStar) ∧
        (1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64 ≤ f64ValRat (f64Div gwW tStar)) ∨
      f64Div gwW tStar = 0x7FF0000000000000#64 := by
    have h1 := nearestOrOverflow_nonneg_fin_or_posInf
      (by rw [hgwV]; exact rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) hqNO
      (isFloatNaN_pack_of_false hqNN)
    rcases h1 with hf | hpi
    · left
      have hmix := fdiv_mixedRnErr hgwF htsF htsNe hf
      unfold MixedRnErr at hmix
      rw [hgwV, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos)] at hmix
      have hlo : (1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64 ≤
          f64ValRat (f64Div gwW tStar) := by
        have h := r_ar (c := P.gWeight gF / f64ValRat tStar) (rat_abs_le_iff.mp hmix).1
        rwa [Rat.sub_eq_add_neg (f64ValRat _), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
          show -(u64 * (P.gWeight gF / f64ValRat tStar) + eta64) + P.gWeight gF / f64ValRat tStar =
            (1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64 by
            rw [r_sub_mul, Rat.one_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h
      have h0 := (fdiv_isNearestF64 hgwF htsF htsNe hf).2 0#64 f64IsFinite_zero
      rw [f64ValRat_zero, hgwV] at h0
      exact ⟨hf, r_f64_nn_of_nearest (rat_div_nonneg (Rat.le_of_lt hgwPos) htsPos) h0, hlo⟩
    · exact Or.inr hpi
  have ha1NN2 : 0 ≤ f64ValRat (f64Add LgW rhoJ) :=
    r_tr (r_mn r_1mu_nn (Rat.le_of_lt hLgRhoPos)) ha1Lo
  have haJOrInf : (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ((f64IsFinite (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) = true ∧
        (1 - u64) * f64ValRat (f64Add LgW rhoJ) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) ∧
        (1 - u64) * (f64ValRat (f64Add LgW rhoJ) +
          ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64)) ≤
          f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))) ∨
       f64Add (f64Add LgW rhoJ) (f64Div gwW tStar) = 0x7FF0000000000000#64) := by
    rcases hqPosOrInf with ⟨hqF, hqValNN, hqLo⟩ | hqInf
    · have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
      refine ⟨haJNN, ?_⟩
      have h1 := nearestOrOverflow_nonneg_fin_or_posInf (r_an ha1NN2 hqValNN) haJNO
        (isFloatNaN_pack_of_false haJNN)
      rcases h1 with haJF | hpi
      · left
        have hrel := fadd_exact_subnormal_relErr ha1F hqF haJF
        rw [rat_abs_of_nn (r_an ha1NN2 hqValNN)] at hrel
        have hlo : (1 - u64) * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) ≤
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
          have h := r_ar (c := f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar))
            (rat_abs_le_iff.mp hrel).1
          rwa [Rat.sub_eq_add_neg (f64ValRat _), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
            show -(u64 * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar))) +
                (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) =
              (1 - u64) * (f64ValRat (f64Add LgW rhoJ) + f64ValRat (f64Div gwW tStar)) by
              rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
        exact ⟨haJF, r_tr (r_ml (r_le_add_r hqValNN) r_1mu_nn) hlo,
          r_tr (r_ml (r_al hqLo) r_1mu_nn) hlo⟩
      · exact Or.inr hpi
    · rw [hqInf]; have ⟨h1, h2⟩ := f64Add_posInf_eq ha1F; exact ⟨h1, Or.inr h2⟩
  have h8 : 8 * pow2Z (-397) = pow2Z (-394) := by rw [r_p2_mul8_eq]; rfl
  have h12e : 12 * eta64 ≤ pow2Z (-394) := by
    have h1 : (12 : Rat) ≤ pow2Z (4 : Nat) := by rw [pow2Z_nat_eq 4]; exact r_nle 12 (2 ^ 4) rfl
    have h2 := pow2Z_mul_le_z (r_nle 0 12 rfl) r_e_nn h1 eta64_le_pow2Z_z (c := -1071) (by decide)
    exact r_tr h2 (pow2Z_le_of_le (by decide))
  have h393 : 2 * pow2Z (-394) = pow2Z (-393) := by rw [← pow2Z_add_one]; rfl
  rcases haJOrInf.2 with ⟨haJF, haJGeA1, haJGeQ⟩ | haJInf
  · have ha1Pos : 0 < f64ValRat (f64Add LgW rhoJ) := r_lt_le (rat_mul_pos r_1mu_pos hLgRhoPos) ha1Lo
    have haJPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) :=
      r_lt_le (rat_mul_pos r_1mu_pos ha1Pos) haJGeA1
    have hdivBd : (1 + u64) * (f64ValRat zj).abs /
        f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) ≤ pow2Z 800 := by
      have h2u : (1 / 2 : Rat) ≤ (1 - u64) * (1 - u64) := by
        have h1m2 : (1 / 2 : Rat) ≤ 1 - 2 * u64 := by
          rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl (r_u_mul_le 2 1 2 rfl)
        rw [show (1 - u64) * (1 - u64) = (1 - 2 * u64) + ratSq u64 by
          unfold ratSq; rw [r_mul_sub, r_sub_mul, r_sub_mul]
          simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          rw [show 1 + -u64 + (-u64 + u64 * u64) = 1 + (-u64 + -u64) + u64 * u64 by ac_rfl,
            ← Rat.neg_add, ← r_two_mul]]
        exact r_tr h1m2 (r_le_add_r (ratSq_nonneg u64))
      have hρLo : R.ρMin / 2 ≤ f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        rw [r_div2_eq]
        have h1 := r_tr (r_mr h2u (Rat.le_of_lt R.hρMinPos))
          (r_ml hρLeLg (r_mn r_1mu_nn r_1mu_nn))
        rw [Rat.mul_assoc] at h1
        exact r_tr h1 (r_tr (r_ml ha1Lo r_1mu_nn) haJGeA1)
      exact sgl_divBd_800' R hzj403 hρLo
    have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
      hlpNN hlnNN (r_an (P.hlamPos j) (P.hlamNeg j)) haJPos haJPos
      (r_abs_sub_self_le0 _) (r_abs_sub_self_le0 _)
      (by rw [hlpV]; exact r_abs_sub_self_le0 _) (by rw [hlnV]; exact r_abs_sub_self_le0 _)
      (r_tr hzj403 (pow2Z_le_of_le (by decide))) hdivBd
    rcases hprox with ⟨hGood, hnbF, hnbSat, _⟩
    refine ⟨hqNN, ha1NN, haJOrInf.1, Or.inl hGood, hnbF, hnbSat, ?_⟩
    refine sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
      hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      hxInfCoord hxInfErr ha0 hTiny ?_
    rcases hTiny.2 with ⟨htHiSmall, _⟩ | ⟨tmHit, htmF, htmLo, htmHi, hhiLeTm, htmCoord, _⟩
    · have hdenLe : f64ValRat (f64Add LgW rhoJ) ≤
          2 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have h1 := r_tr (r_mr (show (1 / 2 : Rat) ≤ 1 - u64 by
            rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl u64_le_half_z)
          (Rat.le_of_lt ha1Pos)) haJGeA1
        have h2 := r_ml h1 (r_nle 0 2 rfl)
        rwa [← Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.one_mul] at h2
      have hcmp := vsolvScalarProxStep_abs_le_of_den_le hzjF haJF ha1F hlpF hlnF hloD hhiD
        (P.hbox j) haJPos ha1Pos hdenLe hGood hGoodInf
      have hxInfSmall := sgl_xInf_small_of_tHi htHiSmall hxInfCoord
      dsimp only [nb, sglXFlWord, sglXInfWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ] at hcmp hxInfSmall ⊢
      have hsum := r_tr hcmp (r_add_le (r_ml hxInfSmall (r_nle 0 8 rfl)) h12e)
      rwa [h8, ← r_two_mul, h393] at hsum
    · have htmHit480 : f64ValRat tmHit ≤ pow2Z 480 :=
        r_tr (Rat.le_of_lt htmHi) (pow2Z_le_of_le (by decide))
      have htmHitPos : 0 < f64ValRat tmHit := r_lt_le (pow2Z_pos (-400)) htmLo
      have hHitC := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htmF htmLo htmHit480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      rcases hHitC with ⟨_, _, _, _, _, haRefF, haRefErr, hGoodRef, _, _, _, _, _⟩
      rw [hLgV] at haRefErr
      have htsLe2Tm : f64ValRat tStar ≤ (3 / 2) * f64ValRat tmHit := by
        have h4u : 4 * u64 ≤ 1 / 4 := r_u_mul_le 4 1 4 rfl
        have h1 : (1 + 4 * u64) * hiVal ≤ (5 / 4) * f64ValRat tmHit := by
          have h1p4NN : 0 ≤ 1 + 4 * u64 := r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 4 rfl) r_u_nn)
          by_cases hnn : 0 ≤ hiVal
          · exact rat_mul_le_mul_nn h1p4NN hnn
              (by rw [← r_nadd_q 1 1 4 5 rfl]; exact r_al h4u) hhiLeTm
          · have hnp : hiVal ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hnn)
            have hneg : (1 + 4 * u64) * hiVal ≤ 0 := by
              have h := Rat.neg_le_neg (r_mn h1p4NN (by
                have hn := Rat.neg_le_neg hnp; rwa [Rat.neg_zero] at hn))
              rwa [Rat.neg_zero, Rat.mul_neg, Rat.neg_neg] at h
            exact r_tr hneg (r_mn (r_qnn 5 4 rfl) (Rat.le_of_lt htmHitPos))
        have heta : eta64 ≤ (1 / 4) * f64ValRat tmHit := by
          have h402 : (1 / 4 : Rat) * pow2Z (-400) = pow2Z (-402) := by
            rw [show pow2Z (-400) = 4 * pow2Z (-402) by rw [r_p2_mul4_eq]; rfl,
              ← Rat.mul_assoc, r_qmul_n 1 4 4 1 rfl, Rat.one_mul]
          have h1' : eta64 ≤ pow2Z (-402) := by unfold eta64; exact pow2Z_le_of_le (by decide)
          rw [← h402] at h1'
          exact r_tr h1' (r_ml htmLo (r_qnn 1 4 rfl))
        have hsum := r_tr htsLeHi (r_add_le h1 heta)
        rwa [← Rat.add_mul, r_add_div, r_nadd 5 1 6 rfl, r_qeq_q 6 4 3 2 rfl] at hsum
      have hdTmPos : 0 < Lg + P.rho j + P.gWeight gF / f64ValRat tmHit :=
        r_lt_le hLgRhoPos (r_le_add_r (rat_div_nonneg (Rat.le_of_lt hgwPos) htmHitPos))
      have hdenLe : f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) ≤
          2 * f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
        have hgwDiv :
            (2 / 3) * (P.gWeight gF / f64ValRat tmHit) ≤ P.gWeight gF / f64ValRat tStar := by
          have hm := r_ml (rat_one_div_le_one_div htsPos htsLe2Tm) (Rat.le_of_lt hgwPos)
          rw [show P.gWeight gF * (1 / ((3 / 2) * f64ValRat tmHit)) =
              (2 / 3) * (P.gWeight gF / f64ValRat tmHit) by
            have hne32 : (3 / 2 : Rat) ≠ 0 :=
              Rat.ne_of_gt (rat_div_pos (r_nat_pos (n := 3) rfl) r_two_pos)
            have hinv32 : 1 / (3 / 2 : Rat) = 2 / 3 := by
              have hm1 : (2 / 3 : Rat) * (3 / 2) = 1 := by
                rw [r_qmul_q 2 3 3 2 1 1 rfl, r_qeq_n 1 1 1 rfl]
              have hc := congrArg (· / (3 / 2 : Rat)) hm1
              rw [Rat.mul_div_cancel hne32] at hc; exact hc.symm
            rw [← r_one_div_mul_one_div hne32 (Rat.ne_of_gt htmHitPos),
              hinv32, ← Rat.mul_assoc, Rat.mul_comm _ (2 / 3), Rat.mul_assoc, r_mul_one_div],
            r_mul_one_div] at hm
          exact hm
        have h4u : 4 * u64 ≤ 1 / 100 := r_u_mul_le 4 1 100 rfl
        have hu100 : u64 ≤ 1 / 100 := by
          have h := r_u_mul_le 1 1 100 rfl; rwa [Rat.one_mul] at h
        have h99 : (99 / 100 : Rat) ≤ 1 - u64 := by
          rw [show (99 / 100 : Rat) = 1 - 1 / 100 by
            have h : (99 / 100 : Rat) + 1 / 100 = 1 := by
              rw [r_add_div, r_nadd 99 1 100 rfl, r_qeq_n 100 100 1 rfl]
            have hc := congrArg (· + -(1 / 100 : Rat)) h
            rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hc]
          exact r_sub_le Rat.le_refl hu100
        have hetaSmall : eta64 ≤ (1 / 100) * (Lg + P.rho j) := by
          have h1 : eta64 ≤ pow2Z (-100) := by unfold eta64; exact pow2Z_le_of_le (by decide)
          have h2 : pow2Z (-100) ≤ (1 / 100) * pow2Z (-50) := by
            have h128 : pow2Z (-7) = 1 / ((2 ^ 7 : Nat) : Rat) := pow2Z_neg_nat_eq 7 (by decide)
            have hm := r_mr (show pow2Z (-7) ≤ 1 / 100 by
                rw [h128]; exact r_qle 1 (2 ^ 7) 1 100 rfl)
              (Rat.le_of_lt (pow2Z_pos (-50)))
            rw [← pow2Z_add] at hm
            exact r_tr (pow2Z_le_of_le (by decide : (-100 : Int) ≤ -7 + -50)) hm
          exact r_tr h1 (r_tr h2 (r_ml (r_tr R.hNoOverflow.2.2.2.2.2.2.1 hρLeLg) (r_qnn 1 100 rfl)))
        have haRefLe : f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) ≤
            (101 / 100) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) := by
          have h := r_le_add_comm_of_sub (rat_abs_le_iff.mp haRefErr).2
          rw [show Lg + P.rho j + P.gWeight gF / f64ValRat tmHit +
              4 * u64 * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) =
            (1 + 4 * u64) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) by
            rw [Rat.add_mul, Rat.one_mul]] at h
          exact r_tr h (r_mr (by rw [← r_nadd_q 1 1 100 101 rfl]; exact r_al h4u)
            (Rat.le_of_lt hdTmPos))
        have haJGe : (6 / 10) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) ≤
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) := by
          have hA : (98 / 100) * (Lg + P.rho j) ≤ f64ValRat (f64Add LgW rhoJ) - eta64 := by
            have h1 := r_sub_le (r_tr (r_mr h99 (Rat.le_of_lt hLgRhoPos)) ha1Lo) hetaSmall
            rwa [← r_sub_mul, show (99 / 100 : Rat) - 1 / 100 = 98 / 100 by
              have h : (98 / 100 : Rat) + 1 / 100 = 99 / 100 := by
                rw [r_add_div, r_nadd 98 1 99 rfl]
              have hc := congrArg (· + -(1 / 100 : Rat)) h
              rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hc
              exact hc.symm] at h1
          have hB : (66 / 100) * (P.gWeight gF / f64ValRat tmHit) ≤
              (1 - u64) * (P.gWeight gF / f64ValRat tStar) := by
            have h1 := r_tr (r_mr h99 (r_mn (r_qnn 2 3 rfl)
                (rat_div_nonneg (Rat.le_of_lt hgwPos) htmHitPos))) (r_ml hgwDiv r_1mu_nn)
            rwa [← Rat.mul_assoc, r_qmul_q 99 100 2 3 66 100 rfl] at h1
          have hinner : (65 / 100) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) ≤
              f64ValRat (f64Add LgW rhoJ) +
                ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64) := by
            rw [Rat.mul_add (65 / 100),
              show f64ValRat (f64Add LgW rhoJ) +
                  ((1 - u64) * (P.gWeight gF / f64ValRat tStar) - eta64) =
                (f64ValRat (f64Add LgW rhoJ) - eta64) +
                  (1 - u64) * (P.gWeight gF / f64ValRat tStar) by
                simp only [Rat.sub_eq_add_neg]; ac_rfl]
            exact r_add_le
              (r_tr (r_mr (r_qle 65 100 98 100 rfl) (Rat.le_of_lt hLgRhoPos)) hA)
              (r_tr (r_mr (r_qle 65 100 66 100 rfl)
                (rat_div_nonneg (Rat.le_of_lt hgwPos) htmHitPos)) hB)
          have hmul := r_tr (r_mr h99 (r_mn (r_qnn 65 100 rfl) (Rat.le_of_lt hdTmPos)))
            (r_tr (r_ml hinner r_1mu_nn) haJGeQ)
          rw [← Rat.mul_assoc, r_qmul_q 99 100 65 100 6435 10000 rfl] at hmul
          exact r_tr (r_mr (r_qle 6 10 6435 10000 rfl) (Rat.le_of_lt hdTmPos)) hmul
        have hmul2 := r_ml haJGe (r_nle 0 2 rfl)
        rw [← Rat.mul_assoc, show (2 : Rat) * (6 / 10) = 12 / 10 by
          rw [Rat.div_def, ← Rat.mul_assoc, r_nmul 2 6 12 rfl, ← Rat.div_def]] at hmul2
        exact r_tr haRefLe (r_tr (r_mr (r_qle 101 100 12 10 rfl) (Rat.le_of_lt hdTmPos)) hmul2)
      have haRefPos : 0 < f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) := by
        have hlo : (1 - 4 * u64) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) ≤
            f64ValRat (f64Add (f64Add LgW rhoJ) (f64Div gwW tmHit)) := by
          have h := r_ar (c := Lg + P.rho j + P.gWeight gF / f64ValRat tmHit)
            (rat_abs_le_iff.mp haRefErr).1
          rwa [Rat.sub_eq_add_neg (f64ValRat _), Rat.add_assoc (f64ValRat _), Rat.neg_add_cancel,
            Rat.add_zero, show -(4 * u64 * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit)) +
                (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) =
              (1 - 4 * u64) * (Lg + P.rho j + P.gWeight gF / f64ValRat tmHit) by
              rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
        have h1m4pos : 0 < 1 - 4 * u64 :=
          r_sub_pos (r_le_lt (r_u_mul_le 4 1 2 rfl) (r_qlt_n 1 2 1 rfl))
        exact r_lt_le (rat_mul_pos h1m4pos hdTmPos) hlo
      have hcmp := vsolvScalarProxStep_abs_le_of_den_le hzjF haJF haRefF hlpF hlnF hloD hhiD
        (P.hbox j) haJPos haRefPos hdenLe hGood hGoodRef
      have h397 := htmCoord j hj0 hj1
      dsimp only [nb, sglXFlWord, zj, rhoJ, lpJ, lnJ, loJ, hiJ] at hcmp h397 ⊢
      have hsum := r_tr hcmp (r_add_le (r_ml h397 (r_nle 0 8 rfl)) h12e)
      rwa [h8, ← r_two_mul, h393] at hsum
  · have hp := vsolvScalarProxStep_posInf hzjF hlpF hlnF hloD hhiD (P.hbox j) hlpNN hlnNN
      (r_tr hzj403 (pow2Z_le_of_le (by decide)))
    have hGood : ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar))
        lpJ lnJ loJ hiJ := by rw [haJInf]; exact hp.1
    have hnbEq2 : nb = vsolvScalarProxStep zj 0x7FF0000000000000#64 lpJ lnJ loJ hiJ := by
      dsimp only [nb]; unfold sglXFlWord; rw [haJInf]
    refine ⟨hqNN, ha1NN, haJOrInf.1, hGood, hnbEq2 ▸ hp.2.1, hnbEq2 ▸ hp.2.2.2, ?_⟩
    rw [hnbEq2, hp.2.2.1]
    exact sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
      hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      hxInfCoord hxInfErr ha0 hTiny
      (sgl_clamp0_tiny_small R gF hkind hgwPos pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
        j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
        hxInfSat hxInfCoord hTiny)

/-- General `!uniform_unb` Loop-2 coordinate accuracy (`|nb - sglProxCoord| ≤ R.ε_sgl`)
covering BOTH `t_star > 0.0` AND `!(t_star > 0.0)`, and ALL 3 modes of `SglBisectRes`! -/
public theorem sgl_tStar_coord_err_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (pb : ProbBufs) {LgW gwW tHi tStar : BitVec 64} {betaWs gradWs : List (BitVec 64)}
    {Lg aEx bEx : Rat}
    (hLgF : f64IsFinite LgW = true) (hLgV : f64ValRat LgW = Lg)
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hRes : SglBisectRes R gF pb LgW gwW tHi betaWs gradWs aEx bEx tStar)
    (j : Fin P.p) (hj0 : P.g0 gF ≤ j.val) (hj1 : j.val < P.g1 gF)
    (hzjF : f64IsFinite (sglZjWord LgW betaWs gradWs j.val) = true)
    (hzjErr : (f64ValRat (sglZjWord LgW betaWs gradWs j.val) - (Lg * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat (sglZjWord LgW betaWs gradWs j.val)).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite (pb.rhoWs.getD j.val 0#64) = true)
    (hrhoV : f64ValRat (pb.rhoWs.getD j.val 0#64) = P.rho j)
    (hlpF : f64IsFinite (pb.lpWs.getD j.val 0#64) = true)
    (hlpV : f64ValRat (pb.lpWs.getD j.val 0#64) = P.lamPos j)
    (hlnF : f64IsFinite (pb.lnWs.getD j.val 0#64) = true)
    (hlnV : f64ValRat (pb.lnWs.getD j.val 0#64) = P.lamNeg j)
    (hloD : decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hhiD : decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hxInfCoord : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)).abs ≤
      (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520)) :
    let zj := sglZjWord LgW betaWs gradWs j.val
    let rhoJ := pb.rhoWs.getD j.val 0#64
    let lpJ := pb.lpWs.getD j.val 0#64
    let lnJ := pb.lnWs.getD j.val 0#64
    let loJ := pb.loWs.getD j.val 0#64
    let hiJ := pb.hiWs.getD j.val 0#64
    let nb := if fcmpLeaf .gt .d tStar 0#64 then
        sglXFlWord pb LgW gwW tStar betaWs gradWs j.val
      else
        if fcmpLeaf .lt .d 0#64 loJ then loJ
        else if fcmpLeaf .gt .d 0#64 hiJ then hiJ
        else 0#64
    (fcmpLeaf .gt .d tStar 0#64 = true →
      (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
      (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
        (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
      ProxInputsOptGoodOrInf zj (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ) ∧
    f64IsFinite nb = true ∧
    (loSat (P.lo j) (f64ValRat nb) ∧ hiSat (P.hi j) (f64ValRat nb)) ∧
    (f64ValRat nb - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl := by
  intro zj rhoJ lpJ lnJ loJ hiJ nb
  rcases hRes with ⟨htsF, htsNN, _, hMode⟩
  have hbPos : 0 < bEx := r_le_lt ha0 hab
  have hxInf := sgl_xinf_pure R (hLgNN := hLgV ▸ hLgNN) (hLgLe := hLgV ▸ hLgLe)
    hLgF hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
  rcases hxInf with ⟨ha1NN, ha1F, ha1Lo, hGoodInf, _, hxInfSat, hxInfErr, _⟩
  rw [hLgV] at ha1Lo hxInfErr
  have hxInfSat' : loSat (P.lo j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) ∧
      hiSat (P.hi j) (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val)) := hxInfSat
  have hxInfErr' : (f64ValRat (sglXInfWord pb LgW betaWs gradWs j.val) -
      P.sglProxInfCoord Lg β j).abs ≤ (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 :=
    hxInfErr
  by_cases hGt0 : fcmpLeaf .gt .d tStar 0#64 = true
  · have htsPos : 0 < f64ValRat tStar := (fcmpLeaf_gt_zero_iff htsF).mp hGt0
    have hnbEq : nb = sglXFlWord pb LgW gwW tStar betaWs gradWs j.val := by
      dsimp only [nb]; simp only [hGt0, ↓reduceIte]
    rw [hnbEq]
    rcases hMode with hγBig | ⟨htsLo, hts480, htsErr⟩ | ⟨hiVal, htsLeHi, hTiny⟩
    · have h := sgl_tStar_pos_bigγ_pure R gF hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        htsF htsPos hBox hβBd hbPos hγBig j hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV
        hlnF hlnV hloD hhiD ha1NN ha1F ha1Lo
      exact ⟨fun _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    · have hc := sgl_bisect_coord_pure R gF hkind hgwPos hLgF (hLgV ▸ hLgNN) (hLgV ▸ hLgLe)
        hgwF hgwV htsF htsLo hts480 hBox hβBd hzjF (hLgV.symm ▸ hzjErr) hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
      rcases hc with ⟨hqNN, _, ha1NN', _, haJNN, _, _, hGood, hnbF, hnbSat, hnbErrA, _, _⟩
      rw [hLgV] at hnbErrA
      refine ⟨fun _ => ⟨hqNN, ha1NN', haJNN, Or.inl hGood⟩, hnbF, hnbSat, ?_⟩
      have hLip := P.sglProxCoord_lipschitz gF hLgNN hgwPos hbPos htsPos β j
      have hsExLe : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs ≤ R.M_z :=
        r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j))
          ((sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).1 j)
      have hLipBd :
          (P.sglProxCoord gF Lg β j (f64ValRat tStar) - P.sglProxCoord gF Lg β j bEx).abs ≤
          (R.M_z / R.wMin) * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) := by
        have h1 : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)).abs /
            P.gWeight gF ≤ R.M_z / R.wMin :=
          r_tr (rat_div_le_div_of_nonneg_right hsExLe hgwPos)
            (r_div_le_div_inv R.M_z_nonneg R.hwMinPos (R.hgwLo gF hkind hgwPos))
        have h2 := rat_mul_le_mul_nn (rat_div_nonneg (rat_abs_nonneg _) hgwPos) (rat_abs_nonneg _)
          h1 htsErr
        exact r_tr hLip h2
      have htri := r_tri_sub
        (f64ValRat (sglXFlWord pb LgW gwW tStar betaWs gradWs j.val))
        (P.sglProxCoord gF Lg β j (f64ValRat tStar)) (P.sglProxCoord gF Lg β j bEx)
      have h15le16 : (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin :=
        rat_div_le_div_of_nonneg_right
          (r_al (r_mr (r_mr (r_nle 15 16 rfl) r_u_nn) (r_mz_dz_nn R))) R.hρMinPos
      have heta330 : eta64 ≤ pow2Z (-330) := by unfold eta64; exact pow2Z_le_of_le (by decide)
      have htot := r_tr htri (r_add_le (r_tr hnbErrA (r_add_le h15le16 heta330)) hLipBd)
      unfold Tier2BlockRegime.ε_sgl
      refine r_tr htot ?_
      rw [show R.ε_elit + R.M_z / R.wMin *
            ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
              (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel) +
          R.T0_sgl * R.γ_sgl_rel + (R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) =
        ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z)) / R.ρMin + pow2Z (-330) +
          R.M_z / R.wMin * ((6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
            (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel)) + (R.ε_elit + R.T0_sgl * R.γ_sgl_rel)
        by ac_rfl]
      exact r_le_add_r (r_an R.ε_elit_nonneg (r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg))
    · have h := sgl_tStar_pos_tiny_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        htsF htsPos hBox hβBd ha0 hab hdiff htsLeHi hTiny j hj0 hj1 hzjF hzjErr hzjAbs hzj403
        hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD ha1NN ha1F ha1Lo hGoodInf hxInfSat'
        hxInfCoord hxInfErr'
      exact ⟨fun _ => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · have hts0 : f64ValRat tStar = 0 :=
      Rat.le_antisymm (Rat.not_lt.mp fun hp => hGt0 ((fcmpLeaf_gt_zero_iff htsF).mpr hp)) htsNN
    have hnbEq : nb = (if fcmpLeaf .lt .d 0#64 loJ then loJ
        else if fcmpLeaf .gt .d 0#64 hiJ then hiJ else 0#64) := by
      dsimp only [nb]; simp only [hGt0, Bool.false_eq_true, ↓reduceIte]
    have ⟨hclF, hclV⟩ := ivClampOpt_eq_optClamp f64IsFinite_zero hloD hhiD (P.hbox j)
    rw [f64ValRat_zero] at hclV
    refine ⟨fun h => absurd h hGt0, hnbEq ▸ hclF,
      by rw [hnbEq, hclV]; exact optClamp_sat (P.hbox j) 0, ?_⟩
    rw [hnbEq, hclV]
    rcases hMode with hγBig | ⟨htsLo, _, _⟩ | ⟨hiVal, _, hTiny⟩
    · exact sgl_clamp0_bigγ_err R gF hsz2 hLgNN hLgLe hBox hβBd hbPos hγBig j
    · exfalso; rw [hts0] at htsLo; exact Rat.not_le.mpr (pow2Z_pos (-400)) htsLo
    · exact sgl_tiny_to_err_pure R gF hkind hgwPos hsz2 pb hLgF hLgV hLgNN hLgLe hgwF hgwV
        hBox hβBd hab hdiff j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV
        hloD hhiD hxInfCoord hxInfErr' ha0 hTiny
        (sgl_clamp0_tiny_small R gF hkind hgwPos pb hLgF hLgV hLgNN hLgLe hgwF hgwV hBox hβBd
          j hj0 hj1 hzjF hzjErr hzjAbs hzj403 hrhoF hrhoV hlpF hlpV hlnF hlnV hloD hhiD
          hxInfSat' hxInfCoord hTiny)

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath
