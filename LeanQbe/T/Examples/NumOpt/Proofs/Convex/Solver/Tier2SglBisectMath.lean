/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath

/-!
# `NumOpt.Proofs.Solver.Tier2SglBisectMath`: Pure SGL Loop-1, Bisection & Loop-2 Accuracy Kit

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside symbolic stepping by `Tier2SglRate`:
1. Loop-1 coordinatewise `zj = Lg * β_j + gj`, `sj = soft(zj)`, `x_inf = prox(zj, Lg + rho_j)`,
   and `t_hi = f64Sqrt t_hi_sq` bounds (`sgl_zj_sj_pure`, `sgl_xinf_pure`, `sgl_tHi_bounds_pure`).
2. Bisection evaluation & 52-step loop invariants (`sgl_bisect_coord_pure`, `SglBisectInv`,
   `sgl_bisect_init_pure`, `sgl_bisect_step_pure`, `sgl_bisect_exit_pure`).
3. Loop-2 coordinatewise accuracy `|nb_j - P.sglProxCoord gF Lg β j bEx| ≤ R.ε_sgl` across all 4
   branches (`sgl_unb_coord_err_pure`, `sgl_zeroBox_coord_err_pure`, `sgl_tStar_coord_err_pure`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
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
private theorem r_abs_lt0 {a : Rat} (ha : a < 0) : a.abs = -a := by
  rw [rat_abs_eq]; simp only [Rat.not_le.mpr ha, ↓reduceIte]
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
private theorem r_qadd_n (a b c e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat b := by
  rw [Rat.add_comm]; exact r_nadd_q c a b e h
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
private theorem r_div2_eq (a : Rat) : a / 2 = (1 / 2) * a := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem r_half_eq_one_sub : (1 / 2 : Rat) = 1 - 1 / 2 := by
  have h : (1 / 2 : Rat) + 1 / 2 = 1 := by rw [r_add_div, r_nadd 1 1 2 rfl, r_qeq_n 2 2 1 rfl]
  have h1 := congrArg (· + -(1 / 2 : Rat)) h
  rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
  exact h1
private theorem r_mul_div_mul_r {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * c / (b * c) = a / b := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 := congrArg (· * c⁻¹) h
    rw [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one] at h1
    exact hb h1
  have hm : a / b * (b * c) = a * c := by
    rw [← Rat.mul_assoc, r_div_mul_cancel hb]
  rw [← hm, Rat.mul_div_cancel hbc]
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
private theorem r_div_inv_div {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * (1 / (b / c)) = c * (a / b) := by
  have hbc : b / c ≠ 0 := fun h => by
    have h1 := congrArg (· * c) h
    rw [Rat.zero_mul, r_div_mul_cancel hc] at h1; exact hb h1
  have hm : c / b * (b / c) = 1 := by
    rw [show c / b * (b / c) = (c / c) * (b / b) by
      simp only [Rat.div_def]; ac_rfl,
      show c / c = 1 by rw [Rat.div_def, Rat.mul_inv_cancel c hc],
      show b / b = 1 by rw [Rat.div_def, Rat.mul_inv_cancel b hb], Rat.mul_one]
  have hinv : 1 / (b / c) = c / b := by rw [← hm, Rat.mul_div_cancel hbc]
  rw [hinv, Rat.div_def, Rat.div_def]; ac_rfl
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
private theorem r_abs_sub_self_le0 (x : Rat) : (x - x).abs ≤ 0 := by
  rw [Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl)]; exact Rat.le_refl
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
private theorem r_1mu_nn : (0 : Rat) ≤ 1 - u64 :=
  r_sub_nn (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_1pu_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u_nn
private theorem r_1pu_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_mz_dz_nn {P : UnifiedProb} (R : Tier2BlockRegime P) : 0 ≤ R.M_z + R.δ_z :=
  r_an R.M_z_nonneg R.δ_z_nonneg
private theorem r_div_le_div_inv {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [← r_mul_one_div a c, ← r_mul_one_div a b]; exact r_ml (rat_one_div_le_one_div hb hbc) ha

/-! ## 1. Loop-1 Coordinatewise `zj`, `sj`, `x_inf` & `t_hi` Bounds -/

private theorem mz_add_dz_le_403 {P : UnifiedProb} (R : Tier2BlockRegime P) :
    R.M_z + R.δ_z ≤ pow2Z 403 :=
  have hpow := tier2_pow2_bounds R
  pow2Z_sum_le_z hpow.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (k := 402) (c := 403) (by decide) (by decide) (by decide)

private theorem zEx_abs_le_Mz {P : UnifiedProb} (R : Tier2BlockRegime P) {Lg : Rat}
    {β : RVec P.p} {j : Fin P.p} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β) :
    (Lg * β j + P.corr β j).abs ≤ R.M_z := by
  have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
  rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
  have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
  have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j
  unfold Tier2BlockRegime.M_z Tier2BlockRegime.M_r
  exact r_tr htri (r_add_le h1 h2)

private theorem u64_mul_12_le_1 : 12 * u64 ≤ 1 :=
  r_tr (r_u_mul_le 12 1 1 rfl) (r_qle_n 1 1 1 rfl)

private theorem u64_mul_15_le_1 : 15 * u64 ≤ 1 :=
  r_tr (r_u_mul_le 15 1 1 rfl) (r_qle_n 1 1 1 rfl)

private theorem sgl_divBd_800 {P : UnifiedProb} (R : Tier2BlockRegime P) {zj a : BitVec 64}
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403) (haHalf : R.ρMin / 2 ≤ f64ValRat a) :
    0 < f64ValRat a ∧ (1 + u64) * (f64ValRat zj).abs / f64ValRat a ≤ pow2Z 800 := by
  have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
  have haPos : 0 < f64ValRat a := r_lt_le (rat_div_pos R.hρMinPos (r_nat_pos (n := 2) rfl)) haHalf
  refine ⟨haPos, ?_⟩
  have hρ51 : pow2Z (-51) ≤ f64ValRat a := by
    have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
    have h1 := r_ml (h50 ▸ hρMinb) (r_qnn 1 2 rfl)
    rw [← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul, ← r_div2_eq] at h1
    exact r_tr h1 haHalf
  rw [rat_div_le_iff haPos]
  have hnum : (1 + u64) * (f64ValRat zj).abs ≤ pow2Z 404 := by
    have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
      rw [pow2Z_nat_eq 1]; exact r_1pu_le2
    exact pow2Z_mul_le_z r_1pu_nn (rat_abs_nonneg _) h1u hzj403 (c := 404) (by decide)
  have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat a := by
    have h1 := r_ml hρ51 (Rat.le_of_lt (pow2Z_pos 800))
    rw [← pow2Z_add] at h1; exact h1
  exact r_tr hnum (r_tr (pow2Z_le_of_le (by decide : (404 : Int) ≤ 749)) hrhs)

private theorem sgl_x_abs_le_460 {P : UnifiedProb} (R : Tier2BlockRegime P) {k x xEx : Rat}
    (hk : k * u64 ≤ 1) (hinf : xEx.abs ≤ R.M_z / R.ρMin + R.M_β)
    (herr : (x - xEx).abs ≤ (R.δ_z + k * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64) :
    x.abs ≤ pow2Z 460 := by
  have hMβb := R.hNoOverflow.2.2.1
  have hρMinb := R.hNoOverflow.2.2.2.2.2.2.1
  have htri := r_tri_abs x xEx
  have h403 := mz_add_dz_le_403 R
  have hnum : R.M_z + R.δ_z + k * u64 * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
    have hm := r_le_one_mul hk (r_mz_dz_nn R)
    have h404 : 2 * pow2Z 403 = pow2Z 404 := by rw [← pow2Z_add_one]; rfl
    rw [← h404, r_two_mul]
    exact r_add_le h403 (r_tr hm h403)
  have hdiv : (R.M_z + R.δ_z + k * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤ pow2Z 454 := by
    rw [rat_div_le_iff R.hρMinPos]
    have h1 := r_ml hρMinb (Rat.le_of_lt (pow2Z_pos 454))
    rw [← pow2Z_add] at h1; exact r_tr hnum h1
  have hrest : R.M_β + eta64 ≤ pow2Z 454 := by
    have h1 := pow2Z_sum_le_z hMβb eta64_le_pow2Z_z (k := 100) (c := 101)
      (by decide) (by decide) (by decide)
    exact r_tr h1 (pow2Z_le_of_le (by decide))
  have hsum : (R.δ_z + k * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 + (R.M_z / R.ρMin + R.M_β) ≤
      pow2Z 455 := by
    rw [show (R.δ_z + k * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 + (R.M_z / R.ρMin + R.M_β) =
      (R.M_z / R.ρMin + (R.δ_z + k * u64 * (R.M_z + R.δ_z)) / R.ρMin) + (R.M_β + eta64) by ac_rfl,
      r_add_div, ← Rat.add_assoc R.M_z R.δ_z,
      show pow2Z 455 = pow2Z 454 + pow2Z 454 by rw [← r_two_mul, ← pow2Z_add_one]; rfl]
    exact r_add_le hdiv hrest
  exact r_tr htri (r_tr (r_add_le herr hinf) (r_tr hsum (pow2Z_le_of_le (by decide))))

private theorem sgl_A_nonneg {P : UnifiedProb} (R : Tier2BlockRegime P) :
    0 ≤ (4 * (P.p : Rat) *
      (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin :=
  rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) r_nn)
    (r_an (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R)))
      (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))) R.hwMinPos

private theorem sgl_sqrt_coord_le {P : UnifiedProb} {g0 g1 : Nat}
    (hp2 : 2 ≤ P.p) (hpM : P.p ≤ bwenMaxDim) (hg01 : g0 ≤ g1) (hg1p : g1 ≤ P.p)
    {sSq : BitVec 64} {v : Fin P.p → BitVec 64}
    (hsF : f64IsFinite sSq = true) (hsNN : 0 ≤ f64ValRat sSq) (hsLe : f64ValRat sSq ≤ pow2Z 1020)
    (hLo : ratPow (1 - u64) (g1 - g0 + 1) *
        rangeSum g0 g1 (fun j => ratSq (f64ValRat (v j))) -
        ((g1 - g0 : Nat) : Rat) * eta64 ≤ f64ValRat sSq)
    (hHi : f64ValRat sSq ≤ ratPow (1 + u64) (g1 - g0 + 1) *
        rangeSum g0 g1 (fun j => ratSq (f64ValRat (v j))) +
        ((g1 - g0 : Nat) : Rat) * (2 * eta64)) :
    ∀ j : Fin P.p, g0 ≤ j.val → j.val < g1 →
      (f64ValRat (v j)).abs ≤
        (1 + 4 * (P.p : Rat) * u64) * f64ValRat (f64Sqrt sSq) + pow2Z (-520) := by
  have hsqSelf := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p hsF hsNN hsLe (r_nle 0 0 rfl)
    (u := fun j => f64ValRat (v j)) (v := fun j => f64ValRat (v j))
    (fun j _ _ => r_abs_sub_self_le0 _) hLo hHi
  intro j h0 h1
  have hle : ratSq (f64ValRat (v j)).abs ≤ rangeSum g0 g1 (fun k => ratSq (f64ValRat (v k))) := by
    rw [rat_abs_sq]; unfold rangeSum
    have h := finSum_le_of_nonneg_single (f := fun k : Fin P.p =>
        if g0 ≤ k.val ∧ k.val < g1 then ratSq (f64ValRat (v k)) else 0)
      (fun k => by
        by_cases hk : g0 ≤ k.val ∧ k.val < g1
        · simp only [hk]; exact ratSq_nonneg _
        · simp only [hk, ↓reduceIte]; exact Rat.le_refl) j
    simpa [h0, h1] using h
  have hbd := (hsqSelf.2.2.2 _ (rat_abs_nonneg _) hle).1
  rwa [Rat.mul_zero, Rat.add_zero] at hbd

private theorem sgl_proxInf_normSq_le_U0sq {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) {Lg : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β) :
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) ≤
      ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) := by
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  have hinf := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1
  have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) := by
    rw [← P.rangeSum_const_eq_size gF]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)]; exact hinf j
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) :=
    r_tr hszLeP (by unfold ratSq; exact r_one_le_mul hp1 r_nn)
  rw [r_sq_mul]
  exact r_tr h1 (r_mr hszP2 (ratSq_nonneg _))

/-- Pure IEEE-754 soft-threshold expression matching C0 `if (zj > lp) zj - lp else if (zj < -ln)
zj + ln else 0.0`. -/
@[expose] public def sglSoftFl (zj lpJ lnJ : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .gt .d zj lpJ then f64Sub zj lpJ
  else if fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) then f64Add zj lnJ
  else 0#64

/-- Discharges `zj = Lg * β_j + gj` and `sj = sglSoftFl zj lpJ lnJ` for a coordinate `j`. -/
public theorem sgl_zj_sj_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {LgW βJ gj lpJ lnJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hβF : f64IsFinite βJ = true) (hβV : f64ValRat βJ = β j)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hgjF : f64IsFinite gj = true)
    (hgjErr : (f64ValRat gj - P.corr β j).abs ≤ R.δ_dot + R.δ_drift)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j) :
    let Lg := f64ValRat LgW
    let p1 := f64Mul LgW βJ
    let zj := f64Add p1 gj
    let sj := sglSoftFl zj lpJ lnJ
    let zEx := Lg * β j + P.corr β j
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) zEx
    (UnpackedFloat.mul .binary64 (unpackFloat .d LgW) (unpackFloat .d βJ)).isNaN = false ∧
    f64IsFinite p1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d p1) (unpackFloat .d gj)).isNaN = false ∧
    f64IsFinite zj = true ∧
    (f64ValRat zj - zEx).abs ≤ R.δ_z ∧
    (f64ValRat zj).abs ≤ R.M_z + R.δ_z ∧
    (f64ValRat zj).abs ≤ pow2Z 403 ∧
    (f64ValRat lpJ < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpJ)).isNaN = false) ∧
    (f64ValRat zj < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnJ)).isNaN = false) ∧
    f64IsFinite sj = true ∧
    (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)).abs ≤
      u64 * (R.M_z + R.δ_z) ∧
    (f64ValRat sj - sEx).abs ≤ R.δ_z + u64 * (R.M_z + R.δ_z) ∧
    (f64ValRat sj).abs ≤ (1 + u64) * (R.M_z + R.δ_z) ∧
    (f64ValRat sj).abs ≤ pow2Z 460 := by
  intro Lg p1 zj sj zEx sEx
  have ⟨_, _, hMβb, _, _, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
  have hzExBd : zEx.abs ≤ R.M_z := zEx_abs_le_Mz R hLgNN hLgLe hβBd
  have ⟨hp1NN, hp1NO⟩ := fmul_nearestOrOverflow hLgF hβF
  have hp1F : f64IsFinite p1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hp1NO ?_
    rw [rat_abs_mul, rat_abs_of_nn hLgNN, hβV]
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := pow2Z_mul_le_z (Rat.le_of_lt R.hLmaxPos) R.hMβ hLmaxb hMβb (c := 400) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr h1 h2) (by decide)
  have hp1Mix := fmul_mixedRnErr hLgF hβF hp1F
  unfold MixedRnErr at hp1Mix
  rw [rat_abs_mul, rat_abs_of_nn hLgNN, hβV] at hp1Mix
  have hp1Err : (f64ValRat p1 - Lg * β j).abs ≤ u64 * R.L_max * R.M_β + eta64 := by
    have h1 := rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j)
    have h2 := r_ml h1 r_u_nn
    rw [← Rat.mul_assoc u64 R.L_max] at h2
    exact r_tr hp1Mix (r_ar h2)
  have hzSumErr : (f64ValRat p1 + f64ValRat gj - zEx).abs ≤
      R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64 := by
    have htri := rat_abs_add_le (f64ValRat p1 - Lg * β j) (f64ValRat gj - P.corr β j)
    rw [show f64ValRat p1 - Lg * β j + (f64ValRat gj - P.corr β j) =
        f64ValRat p1 + f64ValRat gj - zEx by
        dsimp only [zEx]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at htri
    have hsum := r_add_le hp1Err hgjErr
    rw [show u64 * R.L_max * R.M_β + eta64 + (R.δ_dot + R.δ_drift) =
      R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64 by ac_rfl] at hsum
    exact r_tr htri hsum
  have hzSumAbs : (f64ValRat p1 + f64ValRat gj).abs ≤
      R.M_z + (R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64) := by
    have h := r_tr (r_tri_abs (f64ValRat p1 + f64ValRat gj) zEx) (r_add_le hzSumErr hzExBd)
    rwa [Rat.add_comm _ R.M_z] at h
  have ⟨hzjNN, hzjNO⟩ := fadd_nearestOrOverflow hp1F hgjF
  let d0 := R.δ_dot + R.δ_drift + u64 * R.L_max * R.M_β + eta64
  have hd0NN : 0 ≤ d0 :=
    r_an (r_an (r_an R.δ_dot_nonneg R.δ_drift_nonneg)
      (r_mn (r_mn r_u_nn (Rat.le_of_lt R.hLmaxPos)) R.hMβ)) r_e_nn
  have hzjF : f64IsFinite zj = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hzjNO ?_
    have hd0Le : d0 ≤ R.δ_z := by
      unfold Tier2BlockRegime.δ_z
      change d0 ≤ (1 + u64) * d0 + u64 * R.M_z
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_assoc d0]
      exact r_le_add_r (r_an (r_mn r_u_nn hd0NN) (r_mn r_u_nn R.M_z_nonneg))
    exact pow2Z_le_lt_maxFinP_z (r_tr (r_tr hzSumAbs (r_al hd0Le)) (mz_add_dz_le_403 R)) (by decide)
  have hzjRel := fadd_exact_subnormal_relErr hp1F hgjF hzjF
  have hzjErr : (f64ValRat zj - zEx).abs ≤ R.δ_z := by
    have h1 := r_tr (r_tri_sub (f64ValRat zj) (f64ValRat p1 + f64ValRat gj) zEx)
      (r_add_le (r_tr hzjRel (r_ml hzSumAbs r_u_nn)) hzSumErr)
    unfold Tier2BlockRegime.δ_z
    change (f64ValRat zj - zEx).abs ≤ (1 + u64) * d0 + u64 * R.M_z
    rwa [show u64 * (R.M_z + d0) + d0 = (1 + u64) * d0 + u64 * R.M_z by
      rw [Rat.mul_add, Rat.add_mul, Rat.one_mul]; ac_rfl] at h1
  have hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z := by
    have h := r_tr (r_tri_abs (f64ValRat zj) zEx) (r_add_le hzjErr hzExBd)
    rwa [Rat.add_comm] at h
  have h403 : R.M_z + R.δ_z ≤ pow2Z 403 := mz_add_dz_le_403 R
  have hzj403 : (f64ValRat zj).abs ≤ pow2Z 403 := r_tr hzjAbs h403
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hBrP : f64ValRat lpJ < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub zj lpJ) = true := by
    intro hlt
    have ⟨hnn, hno⟩ := fsub_nearestOrOverflow hzjF hlpF
    have habs : (f64ValRat zj - f64ValRat lpJ).abs ≤ (f64ValRat zj).abs := by
      rw [rat_abs_of_nn (r_sub_nn (Rat.le_of_lt hlt)),
        rat_abs_of_nn (Rat.le_of_lt (r_le_lt hlpNN hlt))]
      exact r_sub_le_self hlpNN
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (r_tr habs hzj403) (by decide))⟩
  have hBrN : f64ValRat zj < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add zj lnJ) = true := by
    intro hlt
    have ⟨hnn, hno⟩ := fadd_nearestOrOverflow hzjF hlnF
    have hlt0 : f64ValRat zj + f64ValRat lnJ < 0 := by
      have h := Rat.add_lt_add_right (c := f64ValRat lnJ) |>.mpr hlt
      rwa [Rat.neg_add_cancel] at h
    have hzlt0 : f64ValRat zj < 0 := r_lt_le hlt (by
      have h := Rat.neg_le_neg hlnNN; rwa [Rat.neg_zero] at h)
    have habs : (f64ValRat zj + f64ValRat lnJ).abs ≤ (f64ValRat zj).abs := by
      rw [r_abs_lt0 hlt0, r_abs_lt0 hzlt0]
      exact Rat.neg_le_neg (r_le_add_r hlnNN)
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (r_tr habs hzj403) (by decide))⟩
  have hsjInfo : f64IsFinite sj = true ∧
      (f64ValRat sj - ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)).abs ≤
        u64 * (R.M_z + R.δ_z) := by
    dsimp only [sj]; unfold sglSoftFl
    by_cases hgt : fcmpLeaf .gt .d zj lpJ = true
    · simp only [hgt, ↓reduceIte]
      have hgtR : f64ValRat lpJ < f64ValRat zj := (fcmpLeaf_eq_rat_gt hzjF hlpF).mp hgt
      have hsubF := (hBrP hgtR).2
      have hrel := fsub_exact_subnormal_relErr hzjF hlpF hsubF
      have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) =
          f64ValRat zj - f64ValRat lpJ := by
        unfold ratSoftAsym; rw [← hlpV]; simp only [hgtR, ↓reduceIte]
      have habs : (f64ValRat zj - f64ValRat lpJ).abs ≤ R.M_z + R.δ_z := by
        rw [rat_abs_of_nn (r_sub_nn (Rat.le_of_lt hgtR))]
        rw [rat_abs_of_nn (Rat.le_of_lt (r_le_lt hlpNN hgtR))] at hzjAbs
        exact r_tr (r_sub_le_self hlpNN) hzjAbs
      refine ⟨hsubF, ?_⟩
      rw [hsEq]; exact r_tr hrel (r_ml habs r_u_nn)
    · have hgtF : fcmpLeaf .gt .d zj lpJ = false := Bool.eq_false_iff.mpr hgt
      have hngtR : ¬(P.lamPos j < f64ValRat zj) := fun h =>
        hgt ((fcmpLeaf_eq_rat_gt hzjF hlpF).mpr (by rw [hlpV]; exact h))
      have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
      by_cases hlt : fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) = true
      · simp only [hgtF, hlt, Bool.false_eq_true, ↓reduceIte]
        have hltR : f64ValRat zj < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hzjF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
        have haddF := (hBrN hltR).2
        have hrel := fadd_exact_subnormal_relErr hzjF hlnF haddF
        have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) =
            f64ValRat zj + f64ValRat lnJ := by
          unfold ratSoftAsym; rw [← hlnV]; simp only [hngtR, hltR, ↓reduceIte]
        have habs : (f64ValRat zj + f64ValRat lnJ).abs ≤ R.M_z + R.δ_z := by
          have hlt0 : f64ValRat zj + f64ValRat lnJ < 0 := by
            have h := Rat.add_lt_add_right (c := f64ValRat lnJ) |>.mpr hltR
            rwa [Rat.neg_add_cancel] at h
          have hzlt0 : f64ValRat zj < 0 := r_lt_le hltR (by
            have h := Rat.neg_le_neg hlnNN; rwa [Rat.neg_zero] at h)
          rw [r_abs_lt0 hlt0]; rw [r_abs_lt0 hzlt0] at hzjAbs
          exact r_tr (Rat.neg_le_neg (r_le_add_r hlnNN)) hzjAbs
        refine ⟨haddF, ?_⟩
        rw [hsEq]; exact r_tr hrel (r_ml habs r_u_nn)
      · have hltF : fcmpLeaf .lt .d zj (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
        have hnltR : ¬(f64ValRat zj < -P.lamNeg j) := fun h => by
          have h1 : f64ValRat zj < f64ValRat (lnJ ^^^ ivSignMask) := by
            rw [ivSignMask, f64ValRat_neg, hlnV]; exact h
          exact hlt ((fcmpLeaf_eq_rat_lt hzjF hnegF).mpr h1)
        simp only [hgtF, hltF, Bool.false_eq_true, ↓reduceIte]
        have hsEq : ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) = 0 := by
          unfold ratSoftAsym; simp only [hngtR, hnltR, ↓reduceIte]
        refine ⟨f64IsFinite_zero, ?_⟩
        rw [f64ValRat_zero, hsEq, Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl)]
        exact r_mn r_u_nn (r_mz_dz_nn R)
  have hsLip : (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj) - sEx).abs ≤ R.δ_z := by
    have hlam0 : 0 ≤ P.lamPos j + P.lamNeg j := r_an (P.hlamPos j) (P.hlamNeg j)
    have h1 := ratSoftAsym_lipschitz3 hlam0 hlam0 (x1 := f64ValRat zj) (x2 := zEx)
      (lp1 := P.lamPos j) (ln1 := P.lamNeg j) (lp2 := P.lamPos j) (ln2 := P.lamNeg j)
    rw [Rat.sub_self, Rat.sub_self, rat_abs_of_nn (r_nle 0 0 rfl),
      show (if (0 : Rat) ≤ 0 then (0 : Rat) else 0) = 0 by simp, Rat.add_zero] at h1
    exact r_tr h1 hzjErr
  have hsjErr : (f64ValRat sj - sEx).abs ≤ R.δ_z + u64 * (R.M_z + R.δ_z) := by
    have h := r_tr (r_tri_sub (f64ValRat sj)
        (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)) sEx)
      (r_add_le hsjInfo.2 hsLip)
    rwa [Rat.add_comm] at h
  have hsjAbs : (f64ValRat sj).abs ≤ (1 + u64) * (R.M_z + R.δ_z) := by
    have hsc := r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzjAbs
    have h := r_tr (r_tri_abs (f64ValRat sj) (ratSoftAsym (P.lamPos j) (P.lamNeg j) (f64ValRat zj)))
      (r_add_le hsjInfo.2 hsc)
    rwa [show u64 * (R.M_z + R.δ_z) + (R.M_z + R.δ_z) = (1 + u64) * (R.M_z + R.δ_z) by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at h
  have hsj460 : (f64ValRat sj).abs ≤ pow2Z 460 := by
    have h1 := rat_mul_le_mul_nn r_1pu_nn (r_mz_dz_nn R) r_1pu_le2 h403
    rw [show (2 : Rat) * pow2Z 403 = pow2Z 404 by rw [← pow2Z_add_one]; rfl] at h1
    exact r_tr hsjAbs (r_tr h1 (pow2Z_le_of_le (by decide)))
  exact ⟨hp1NN, hp1F, hzjNN, hzjF, hzjErr, hzjAbs, hzj403,
    fun h => (hBrP h).1, fun h => (hBrN h).1, hsjInfo.1, hsjInfo.2, hsjErr, hsjAbs, hsj460⟩

/-- Discharges `x_inf = scalar_prox_step(zj, Lg + rho_j, ...)` in SGL Loop 1. -/
public theorem sgl_xinf_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {LgW zj rhoJ lpJ lnJ loJ hiJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hzjF : f64IsFinite zj = true)
    (hzjErr : (f64ValRat zj - (f64ValRat LgW * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j)
    (hloD : decodeLoBound loJ = some (P.lo j)) (hhiD : decodeHiBound hiJ = some (P.hi j)) :
    let Lg := f64ValRat LgW
    let aInf := f64Add LgW rhoJ
    let xInf := vsolvScalarProxStep zj aInf lpJ lnJ loJ hiJ
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite aInf = true ∧
    (1 - u64) * (Lg + P.rho j) ≤ f64ValRat aInf ∧
    ProxInputsOptGood zj aInf lpJ lnJ loJ hiJ ∧
    f64IsFinite xInf = true ∧
    (loSat (P.lo j) (f64ValRat xInf) ∧ hiSat (P.hi j) (f64ValRat xInf)) ∧
    (f64ValRat xInf - P.sglProxInfCoord Lg β j).abs ≤
      (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 ∧
    (f64ValRat xInf).abs ≤ pow2Z 460 := by
  intro Lg aInf xInf
  have ⟨_, _, _, _, hMρb, _, _, _, hLmaxb, _⟩ := R.hNoOverflow
  have hρLe : R.ρMin ≤ Lg + P.rho j := r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
  have hdPos : 0 < Lg + P.rho j := r_lt_le R.hρMinPos hρLe
  have ⟨haNN, haNO⟩ := fadd_nearestOrOverflow hLgF hrhoF
  have haF : f64IsFinite aInf = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haNO ?_
    rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hdPos)]
    have hle : Lg + P.rho j ≤ R.L_max + R.M_ρ := r_add_le hLgLe (R.hrhoHi j)
    have hsum := pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301)
      (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr hle hsum) (by decide)
  have haRel := fadd_exact_subnormal_relErr hLgF hrhoF haF
  rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hdPos)] at haRel
  have haLo : (1 - u64) * (Lg + P.rho j) ≤ f64ValRat aInf := by
    have h := r_ar (c := Lg + P.rho j) (rat_abs_le_iff.mp haRel).1
    rwa [Rat.sub_eq_add_neg (f64ValRat aInf), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(u64 * (Lg + P.rho j)) + (Lg + P.rho j) = (1 - u64) * (Lg + P.rho j) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
  have h1mu : (1 - u64) * R.ρMin ≤ f64ValRat aInf := r_tr (r_ml hρLe r_1mu_nn) haLo
  have haLoHalf : R.ρMin / 2 ≤ f64ValRat aInf := by
    have hhalf : (1 / 2 : Rat) ≤ 1 - u64 := by
      rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl u64_le_half_z
    rw [r_div2_eq]; exact r_tr (r_mr hhalf (Rat.le_of_lt R.hρMinPos)) h1mu
  have ⟨haPos, hdivBd⟩ := sgl_divBd_800 R hzj403 haLoHalf
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hlam0 : 0 ≤ P.lamPos j + P.lamNeg j := r_an (P.hlamPos j) (P.hlamNeg j)
  have hprox := vsolvScalarProxStep_opt_err hzjF haF hlpF hlnF hloD hhiD (P.hbox j)
    hlpNN hlnNN hlam0 haPos hdPos hzjErr haRel
    (by rw [hlpV]; exact r_abs_sub_self_le0 _)
    (by rw [hlnV]; exact r_abs_sub_self_le0 _)
    (r_tr hzj403 (pow2Z_le_of_le (by decide))) hdivBd
  rcases hprox with ⟨hGood, hxF, hxSat, hxErr0⟩
  have hzExBd : (Lg * β j + P.corr β j).abs ≤ R.M_z := zEx_abs_le_Mz R hLgNN hLgLe hβBd
  have hxErr : (f64ValRat xInf - P.sglProxInfCoord Lg β j).abs ≤
      (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 := by
    let sC := ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hsCLe : sC.abs ≤ R.M_z + R.δ_z :=
      r_tr (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
    have hsExLe : sEx.abs ≤ R.M_z + R.δ_z :=
      r_tr (r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzExBd)
        (r_le_add_r R.δ_z_nonneg)
    have hcancel : sEx.abs * (u64 * (Lg + P.rho j)) / (f64ValRat aInf * (Lg + P.rho j)) =
        u64 * sEx.abs / f64ValRat aInf := by
      rw [show sEx.abs * (u64 * (Lg + P.rho j)) = (u64 * sEx.abs) * (Lg + P.rho j) by ac_rfl]
      exact r_mul_div_mul_r (Rat.ne_of_gt haPos) (Rat.ne_of_gt hdPos)
    have hnum : (1 + u64) * u64 * sC.abs / f64ValRat aInf + u64 * sC.abs / f64ValRat aInf +
        (R.δ_z + 0) / f64ValRat aInf +
        sEx.abs * (u64 * (Lg + P.rho j)) / (f64ValRat aInf * (Lg + P.rho j)) ≤
        (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) / f64ValRat aInf := by
      rw [hcancel, Rat.add_zero, r_add_div, r_add_div, r_add_div]
      refine rat_div_le_div_of_nonneg_right ?_ haPos
      rw [show (1 + u64) * u64 * sC.abs + u64 * sC.abs + R.δ_z + u64 * sEx.abs =
        R.δ_z + ((2 + u64) * u64 * sC.abs + u64 * sEx.abs) by
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_mul, Rat.add_mul (2 : Rat), r_two_mul,
          Rat.add_mul, Rat.add_mul]; ac_rfl]
      have h1 := r_ml hsCLe (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn)
      have h2 := r_ml hsExLe r_u_nn
      have hsum := r_add_le h1 h2
      rw [show (2 + u64) * u64 * (R.M_z + R.δ_z) + u64 * (R.M_z + R.δ_z) =
        (3 + u64) * u64 * (R.M_z + R.δ_z) by
        rw [← r_nadd 2 1 3 rfl, Rat.add_mul (2 + 1), Rat.add_mul 2 1 u64, Rat.one_mul,
          Rat.add_mul (2 : Rat), Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl] at hsum
      have h3 : (3 + u64) * u64 * (R.M_z + R.δ_z) ≤ 4 * u64 * (R.M_z + R.δ_z) := by
        have h34 : 3 + u64 ≤ 4 := by
          rw [← r_nadd 3 1 4 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
        exact r_mr (r_mr h34 r_u_nn) (r_mz_dz_nn R)
      exact r_al (r_tr hsum h3)
    have hdenPos : 0 < (1 - u64) * R.ρMin :=
      rat_mul_pos (r_sub_pos (r_le_lt u64_le_half_z (r_qlt_n 1 2 1 rfl))) R.hρMinPos
    have hinv := r_tr (rat_one_div_le_one_div hdenPos h1mu)
      (r_inv_one_sub_mul_le r_u_nn u64_le_half_z R.hρMinPos)
    have hnumNN : 0 ≤ R.δ_z + 4 * u64 * (R.M_z + R.δ_z) :=
      r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 4 rfl) r_u_nn) (r_mz_dz_nn R))
    have hstep1 := r_ml hinv hnumNN
    rw [r_mul_one_div, show (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) * ((1 + 2 * u64) / R.ρMin) =
      ((1 + 2 * u64) * (R.δ_z + 4 * u64 * (R.M_z + R.δ_z))) / R.ρMin by
      rw [Rat.div_def, Rat.div_def]; ac_rfl] at hstep1
    have hstep2 : (1 + 2 * u64) * (R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) ≤
        R.δ_z + 12 * u64 * (R.M_z + R.δ_z) := by
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (2 * u64)]
      have h1 := r_ml (r_le_add_l R.M_z_nonneg : R.δ_z ≤ R.M_z + R.δ_z)
        (r_mn (r_nle 0 2 rfl) r_u_nn)
      have h2 := r_le_one_mul (r_tr (r_u_mul_le 2 1 1 rfl) (r_qle_n 1 1 1 rfl))
        (r_mn (r_mn (r_nle 0 4 rfl) r_u_nn) (r_mz_dz_nn R))
      have hsum := r_al (c := R.δ_z + 4 * u64 * (R.M_z + R.δ_z)) (r_add_le h1 h2)
      rw [show R.δ_z + 4 * u64 * (R.M_z + R.δ_z) +
          (2 * u64 * (R.M_z + R.δ_z) + 4 * u64 * (R.M_z + R.δ_z)) =
        R.δ_z + 10 * u64 * (R.M_z + R.δ_z) by
        rw [Rat.add_assoc R.δ_z, ← Rat.add_assoc (4 * u64 * (R.M_z + R.δ_z)),
          ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul,
          r_nadd 4 2 6 rfl, r_nadd 6 4 10 rfl]] at hsum
      exact r_tr hsum (r_al (r_mr (r_mr (r_nle 10 12 rfl) r_u_nn) (r_mz_dz_nn R)))
    have hstep3 := rat_div_le_div_of_nonneg_right hstep2 R.hρMinPos
    dsimp only [sC, sEx] at hxErr0 hnum; unfold UnifiedProb.sglProxInfCoord
    rw [hlpV, hlnV] at hxErr0 hnum
    exact r_tr hxErr0 (r_ar (r_tr hnum (r_tr hstep1 hstep3)))
  have hx460 : (f64ValRat xInf).abs ≤ pow2Z 460 := by
    have h0eff : 0 < P.effNg := by
      unfold UnifiedProb.effNg; by_cases h : (P.ng == 0) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact h rfl
    exact sgl_x_abs_le_460 R u64_mul_12_le_1
      ((sgl_T0_top_ok R ⟨0, h0eff⟩ hLgNN hLgLe hBox hβBd).2.1 j) hxErr
  exact ⟨haNN, haF, haLo, hGood, hxF, hxSat, hxErr, hx460⟩

/-- Bounds `t_hi = f64Sqrt t_hi_sq` after Loop 1 (`2 ≤ g1 - g0 ≤ P.p`, `0 < gw`). -/
public theorem sgl_tHi_bounds_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {tHiSq : BitVec 64} {xInfVec : Fin P.p → BitVec 64}
    (htHiSqF : f64IsFinite tHiSq = true) (htHiSqNN : 0 ≤ f64ValRat tHiSq)
    (htHiSqLe : f64ValRat tHiSq ≤ pow2Z 1020)
    (hxErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xInfVec j) - P.sglProxInfCoord Lg β j).abs ≤
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64)
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xInfVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat tHiSq)
    (hHi : f64ValRat tHiSq ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xInfVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let tHi := f64Sqrt tHiSq
    f64IsFinite tHi = true ∧ 0 ≤ f64ValRat tHi ∧ f64ValRat tHi ≤ pow2Z 480 ∧
    (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xInfVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat tHi + pow2Z (-520)) ∧
    (R.γ_sgl_rel < 1 →
      f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ∧
      aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) := by
  intro tHi
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (Nat.le_trans (Nat.sub_le _ _) hg1p)
  have hpM := P.hp.2
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  let eInf := (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64
  have heInfNN : 0 ≤ eInf :=
    r_an (rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 12 rfl) r_u_nn) (r_mz_dz_nn R)))
      R.hρMinPos) r_e_nn
  have hsq := sgl_sqrt_sumSq_bounds hp2 hpM hg01 hg1p htHiSqF htHiSqNN htHiSqLe heInfNN
    (u := fun j => P.sglProxInfCoord Lg β j) (v := fun j => f64ValRat (xInfVec j))
    hxErr hLo hHi
  rcases hsq with ⟨htHiF, htHiNN, hUp, hDn⟩
  have hxCoord := sgl_sqrt_coord_le hp2 hpM hg01 hg1p htHiSqF htHiSqNN htHiSqLe hLo hHi
  let U0 := (P.p : Rat) * (R.M_z / R.ρMin + R.M_β)
  have hU0nn : 0 ≤ U0 := r_mn r_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)
  have hU0sq : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) ≤
      ratSq U0 := sgl_proxInf_normSq_le_U0sq R gF hLgNN hLgLe hBox hβBd
  have htHiUp0 := (hUp U0 hU0nn hU0sq).1
  have hwMinLeMw : R.wMin ≤ R.M_w := r_tr (R.hgwLo gF hkind hgwPos) (R.hgwHi gF)
  have hinvMw : 1 / R.ρMin ≤ (R.M_w / R.ρMin) / R.wMin := by
    have h1 := rat_div_le_div_of_nonneg_right hwMinLeMw R.hwMinPos
    rw [show R.wMin / R.wMin = 1 by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt R.hwMinPos)]] at h1
    have hm := r_mr h1 (rat_div_nonneg (r_nle 0 1 rfl) R.hρMinPos)
    rwa [Rat.one_mul, show R.M_w / R.wMin * (1 / R.ρMin) = (R.M_w / R.ρMin) / R.wMin by
      simp only [Rat.div_def, Rat.one_mul]; ac_rfl] at hm
  have hszEInf : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf ≤
      (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel + (P.p : Rat) * eta64 := by
    have hnum : R.δ_z + 12 * u64 * (R.M_z + R.δ_z) ≤
        R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) :=
      r_tr (r_al (r_mr (r_mr (r_nle 12 16 rfl) r_u_nn) (r_mz_dz_nn R)))
        (r_le_add_r (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))
    have hA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin) ≤
        (P.p : Rat) * ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) / R.ρMin) :=
      rat_mul_le_mul_nn r_nn
        (rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 12 rfl) r_u_nn) (r_mz_dz_nn R)))
          R.hρMinPos)
        hszLeP (rat_div_le_div_of_nonneg_right hnum R.hρMinPos)
    have hB : (P.p : Rat) *
          ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) / R.ρMin) ≤
        (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
      have hXnn : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) :=
        r_an (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mz_dz_nn R)))
          (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn))
      have hm := r_ml hinvMw (r_mn (r_nn (n := P.p)) hXnn)
      have heL : (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
          (1 / R.ρMin) =
          (P.p : Rat) * ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) /
            R.ρMin) := by simp only [Rat.div_def, Rat.one_mul]; ac_rfl
      have heR : (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
          ((R.M_w / R.ρMin) / R.wMin) =
          (1 / 4) * (R.M_w / R.ρMin) *
            ((4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) /
              R.wMin) := by
        have h14 : (1 : Rat) * (4 : Rat)⁻¹ * 4 = 1 := by
          rw [← Rat.div_def, r_qmul_n 1 4 4 1 rfl]
        simp only [Rat.div_def]
        rw [show (1 : Rat) * (4 : Rat)⁻¹ * (R.M_w * R.ρMin⁻¹) *
            (4 * (P.p : Rat) * (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
              R.wMin⁻¹) =
          ((1 : Rat) * (4 : Rat)⁻¹ * 4) * ((P.p : Rat) *
            (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) *
            (R.M_w * R.ρMin⁻¹ * R.wMin⁻¹)) by ac_rfl, h14, Rat.one_mul]
      rw [heL, heR] at hm
      unfold Tier2BlockRegime.γ_sgl_rel
      exact r_tr hm (r_ml (r_le_add_r (r_mn (r_mn (r_nle 0 16 rfl) r_nn) r_u_nn))
        (r_mn (r_qnn 1 4 rfl) (rat_div_nonneg R.hMw R.hρMinPos)))
    have hE := r_mr hszLeP r_e_nn
    dsimp only [eInf]; rw [Rat.mul_add]
    exact r_add_le (r_tr hA hB) hE
  have hpuNN : 0 ≤ 4 * (P.p : Rat) * u64 := r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn
  have hpu4 : 4 * (P.p : Rat) * u64 ≤ 1 / 100 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have h1 := pow2Z_mul_le_z (r_nn (n := P.p)) r_u_nn hp20 u64_le_pow2Z_z (c := -33) (by decide)
    have h2 := r_ml (r_tr h1 (pow2Z_le_of_le (by decide : (-33 : Int) ≤ -(9 : Nat))))
      (r_nle 0 4 rfl)
    rw [← Rat.mul_assoc, pow2Z_neg_nat_eq 9 (by decide), r_mul_one_div] at h2
    exact r_tr h2 (r_qle 4 (2 ^ 9) 1 100 rfl)
  have h1p4NN : 0 ≤ 1 + 4 * (P.p : Rat) * u64 := r_an (r_nle 0 1 rfl) hpuNN
  have h1p4Le2 : 1 + 4 * (P.p : Rat) * u64 ≤ 2 := by
    rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr hpu4 (r_qle_n 1 100 1 rfl))
  have htHi480 : f64ValRat tHi ≤ pow2Z 480 := by
    have hpow := tier2_pow2_bounds R
    have ⟨_, _, _, _, _, _, hρMinb, _, _, _⟩ := R.hNoOverflow
    have h403 := mz_add_dz_le_403 R
    have heInf455 : eInf ≤ pow2Z 455 := by
      have hnum : R.δ_z + 12 * u64 * (R.M_z + R.δ_z) ≤ pow2Z 404 := by
        have hm := r_le_one_mul u64_mul_12_le_1 (r_mz_dz_nn R)
        rw [show pow2Z 404 = pow2Z 403 + pow2Z 403 by rw [← r_two_mul, ← pow2Z_add_one]; rfl]
        exact r_add_le (r_tr (r_le_add_l R.M_z_nonneg) h403) (r_tr hm h403)
      have hdiv : (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin ≤ pow2Z 454 := by
        rw [rat_div_le_iff R.hρMinPos]
        have h1 := r_ml hρMinb (Rat.le_of_lt (pow2Z_pos 454))
        rw [← pow2Z_add] at h1; exact r_tr hnum h1
      exact pow2Z_sum_le_z hdiv eta64_le_pow2Z_z (k := 454) (c := 455)
        (by decide) (by decide) (by decide)
    have hszE475 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf ≤ pow2Z 475 := by
      have hp20 := dim_le_pow2Z20_z hpM
      exact pow2Z_mul_le_z r_nn heInfNN (r_tr hszLeP hp20) heInf455 (c := 475) (by decide)
    have hU0474 : U0 ≤ pow2Z 474 := by
      have h1 := hpow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold Tier2BlockRegime.T0_sgl at h1
      exact r_tr (r_le_add_r (r_nle 0 1 rfl)) h1
    have hsum476 := pow2Z_sum_le_z hU0474 hszE475 (k := 475) (c := 476)
      (by decide) (by decide) (by decide)
    have hmul : (1 + 4 * (P.p : Rat) * u64) * (U0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf) ≤
        pow2Z 477 := by
      have h1 := rat_mul_le_mul_nn h1p4NN (r_an hU0nn (r_mn r_nn heInfNN)) h1p4Le2 hsum476
      rwa [show (2 : Rat) * pow2Z 476 = pow2Z 477 by rw [← pow2Z_add_one]; rfl] at h1
    have h520 : pow2Z (-520) ≤ pow2Z 477 := pow2Z_le_of_le (by decide)
    have hsum := r_tr htHiUp0 (r_add_le hmul h520)
    rw [← r_two_mul, show (2 : Rat) * pow2Z 477 = pow2Z 478 by rw [← pow2Z_add_one]; rfl] at hsum
    exact r_tr hsum (pow2Z_le_of_le (by decide))
  refine ⟨htHiF, htHiNN, htHi480, hxCoord, fun _ => ?_⟩
  have hpe520 : 2 * ((P.p : Rat) * eta64) + pow2Z (-520) ≤ 1 := by
    have hp20 := dim_le_pow2Z20_z hpM
    have h1 := pow2Z_mul_le_z (r_nn (n := P.p)) r_e_nn hp20 eta64_le_pow2Z_z (c := -1055)
      (by decide)
    have h2 : 2 * ((P.p : Rat) * eta64) ≤ pow2Z (-1054) :=
      pow2Z_two_mul_le_z h1 (c := -1054) (by decide)
    have h3 := pow2Z_sum_le_z h2 (Rat.le_refl : pow2Z (-520) ≤ pow2Z (-520)) (k := -520) (c := -519)
      (by decide) (by decide) (by decide)
    exact r_tr h3 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  constructor
  · have h1 : (1 + 4 * (P.p : Rat) * u64) * U0 ≤ (101 / 100) * U0 :=
      r_mr (by rw [← r_nadd_q 1 1 100 101 rfl]; exact r_al hpu4) hU0nn
    have h2 : (1 + 4 * (P.p : Rat) * u64) * (((P.g1 gF - P.g0 gF : Nat) : Rat) * eInf) ≤
        (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel + 2 * ((P.p : Rat) * eta64) := by
      have hm := rat_mul_le_mul_nn h1p4NN (r_mn r_nn heInfNN) h1p4Le2 hszEInf
      rwa [Rat.mul_add 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
        show (2 : Rat) * (1 / 4) = 1 / 2 by
          rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_one, ← Rat.div_def]; exact r_qeq_q 2 4 1 2 rfl]
        at hm
    have h101 : (1 : Rat) ≤ 101 / 100 := by
      rw [← r_nadd_q 1 1 100 101 rfl]; exact r_le_add_r (r_qnn 1 100 rfl)
    rw [Rat.mul_add (1 + 4 * (P.p : Rat) * u64)] at htHiUp0
    have hsum := r_tr htHiUp0 (r_add_le (r_add_le h1 h2) (Rat.le_refl (a := pow2Z (-520))))
    rw [show (101 / 100) * U0 + ((1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel +
          2 * ((P.p : Rat) * eta64)) + pow2Z (-520) =
      (101 / 100) * U0 + (2 * ((P.p : Rat) * eta64) + pow2Z (-520)) +
        (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel by ac_rfl] at hsum
    have hT0 : (101 / 100) * U0 + 1 ≤ (101 / 100) * R.T0_sgl := by
      change (101 / 100) * U0 + 1 ≤ (101 / 100) * (U0 + 1)
      rw [Rat.mul_add, Rat.mul_one]; exact r_al h101
    exact r_tr hsum (r_ar (r_tr (r_al hpe520) hT0))
  · have htailNN : 0 ≤ ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel :=
      r_mn (r_an (r_mn (r_qnn 1 2 rfl) (Rat.le_of_lt R.T0_sgl_pos))
        (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))) R.γ_sgl_rel_nonneg
    by_cases haZ : aEx = 0
    · rw [haZ]; exact r_an htHiNN htailNN
    · have haPos : 0 < aEx :=
        Rat.not_le.mp fun hle => haZ (Rat.le_antisymm hle ha0)
      have haInf : ratSq aEx ≤
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) := by
        have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j =>
          r_lt_le R.hρMinPos (r_tr (R.hrhoLo j) (r_le_add_l hLgNN))
        exact r_tr (Rat.le_of_lt (haOk haPos)) (rangeSum_le fun j _ _ =>
          rat_sq_le_sq_of_abs_le (P.sglProxCoord_abs_le_inf gF hApos haPos β j))
      by_cases htBig : R.T0_sgl ≤ f64ValRat tHi
      · have haLeU0 : aEx ≤ U0 := rat_le_of_sq_le ha0 hU0nn (r_tr haInf hU0sq)
        have haLeT0 : aEx ≤ R.T0_sgl := r_tr haLeU0 (r_le_add_r (r_nle 0 1 rfl))
        exact r_tr haLeT0 (r_tr htBig (r_le_add_r htailNN))
      · have hdn := (hDn aEx ha0 haInf).1
        have h4puT : 4 * (P.p : Rat) * u64 * f64ValRat tHi ≤ 4 * (P.p : Rat) * u64 * R.T0_sgl :=
          r_ml (Rat.le_of_lt (Rat.not_le.mp htBig)) hpuNN
        have hpeT : (P.p : Rat) * eta64 + pow2Z (-520) ≤ 4 * (P.p : Rat) * u64 * R.T0_sgl := by
          have hp20 := dim_le_pow2Z20_z hpM
          have h1 := pow2Z_mul_le_z (r_nn (n := P.p)) r_e_nn hp20 eta64_le_pow2Z_z (c := -1055)
            (by decide)
          have h2 := pow2Z_sum_le_z h1 (Rat.le_refl : pow2Z (-520) ≤ pow2Z (-520)) (k := -520)
            (c := -519) (by decide) (by decide) (by decide)
          have h3 : pow2Z (-519) ≤ u64 := by unfold u64; exact pow2Z_le_of_le (by decide)
          have hT1 : (1 : Rat) ≤ R.T0_sgl := by
            change 1 ≤ U0 + 1; exact r_le_add_l hU0nn
          have hp1 : (1 : Rat) ≤ 4 * (P.p : Rat) := by
            have h2p : (2 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hp2
            have hm := r_ml h2p (r_nle 0 4 rfl)
            rw [r_nmul 4 2 8 rfl] at hm; exact r_tr (r_nle 1 8 rfl) hm
          have h4 := r_one_le_mul hp1 r_u_nn
          have h5 := rat_mul_le_mul_nn r_u_nn (r_nle 0 1 rfl) h4 hT1
          rw [Rat.mul_one] at h5
          exact r_tr h2 (r_tr h3 h5)
        have h8pu : 8 * (P.p : Rat) * u64 ≤ (1 / 2) * R.γ_sgl_rel := by
          unfold Tier2BlockRegime.γ_sgl_rel
          have h1 := r_ml (r_le_add_l (b := 16 * (P.p : Rat) * u64) (sgl_A_nonneg R))
            (r_qnn 1 2 rfl)
          rwa [show (1 / 2 : Rat) * (16 * (P.p : Rat) * u64) = 8 * (P.p : Rat) * u64 by
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_qmul_n 1 2 16 8 rfl]] at h1
        have h8T := r_mr h8pu (Rat.le_of_lt R.T0_sgl_pos)
        have hMwNN : 0 ≤ (R.M_w / R.ρMin) * R.γ_sgl_rel :=
          r_mn (rat_div_nonneg R.hMw R.hρMinPos) R.γ_sgl_rel_nonneg
        have hMw14 : (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel ≤
            (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel := by
          rw [Rat.mul_assoc (1 / 4), Rat.mul_assoc (1 / 2)]
          exact r_mr (r_qle 1 4 1 2 rfl) hMwNN
        rw [Rat.add_mul (1 : Rat), Rat.one_mul] at hdn
        have hsum1 := r_tr hdn (r_ar (r_add_le (r_al h4puT) hszEInf))
        rw [show f64ValRat tHi + 4 * (P.p : Rat) * u64 * R.T0_sgl +
              ((1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel + (P.p : Rat) * eta64) + pow2Z (-520) =
          f64ValRat tHi + ((4 * (P.p : Rat) * u64 * R.T0_sgl +
              ((P.p : Rat) * eta64 + pow2Z (-520))) +
            (1 / 4) * (R.M_w / R.ρMin) * R.γ_sgl_rel) by ac_rfl] at hsum1
        have h44 : 4 * (P.p : Rat) * u64 * R.T0_sgl + ((P.p : Rat) * eta64 + pow2Z (-520)) ≤
            (1 / 2) * R.γ_sgl_rel * R.T0_sgl := by
          have h := r_al (c := 4 * (P.p : Rat) * u64 * R.T0_sgl) hpeT
          rw [show 4 * (P.p : Rat) * u64 * R.T0_sgl + 4 * (P.p : Rat) * u64 * R.T0_sgl =
            8 * (P.p : Rat) * u64 * R.T0_sgl by
            rw [← r_nadd 4 4 8 rfl, Rat.add_mul, Rat.add_mul, Rat.add_mul]] at h
          exact r_tr h h8T
        refine r_tr hsum1 (r_al (r_tr (r_add_le h44 hMw14) ?_))
        rw [show (1 / 2) * R.γ_sgl_rel * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel =
          ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel by
          rw [Rat.add_mul]; ac_rfl]
        exact Rat.le_refl

/-! ## 2. Bisection Coordinate Evaluation (`tm ≥ 2^-400`), Loop Step, & Exit Theorems -/

/-- Discharges a single coordinate `xj_v = scalar_prox_step(zj, Lg + rho_j + gw / tm, ...)`
inside `bwen_vsolv_sgl_bisect_t` or Loop 2 when `pow2Z (-400) ≤ tm ≤ pow2Z 480`. -/
public theorem sgl_bisect_coord_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {LgW gwW tmW zj rhoJ lpJ lnJ loJ hiJ : BitVec 64} {β : RVec P.p} {j : Fin P.p}
    (hLgF : f64IsFinite LgW = true) (hLgNN : 0 ≤ f64ValRat LgW)
    (hLgLe : f64ValRat LgW ≤ R.L_max)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (htmF : f64IsFinite tmW = true)
    (htmLo : pow2Z (-400) ≤ f64ValRat tmW) (htmHi : f64ValRat tmW ≤ pow2Z 480)
    (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hzjF : f64IsFinite zj = true)
    (hzjErr : (f64ValRat zj - (f64ValRat LgW * β j + P.corr β j)).abs ≤ R.δ_z)
    (hzjAbs : (f64ValRat zj).abs ≤ R.M_z + R.δ_z)
    (hzj403 : (f64ValRat zj).abs ≤ pow2Z 403)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j)
    (hloD : decodeLoBound loJ = some (P.lo j)) (hhiD : decodeHiBound hiJ = some (P.hi j)) :
    let Lg := f64ValRat LgW
    let tm := f64ValRat tmW
    let q := f64Div gwW tmW
    let a1 := f64Add LgW rhoJ
    let aJ := f64Add a1 q
    let xFl := vsolvScalarProxStep zj aJ lpJ lnJ loJ hiJ
    let dEx := Lg + P.rho j + P.gWeight gF / tm
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tmW)).isNaN = false ∧
    f64IsFinite q = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite a1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d q)).isNaN = false ∧
    f64IsFinite aJ = true ∧
    (f64ValRat aJ - dEx).abs ≤ 4 * u64 * dEx ∧
    ProxInputsOptGood zj aJ lpJ lnJ loJ hiJ ∧
    f64IsFinite xFl = true ∧
    (loSat (P.lo j) (f64ValRat xFl) ∧ hiSat (P.hi j) (f64ValRat xFl)) ∧
    (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 ∧
    (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64 ∧
    (f64ValRat xFl).abs ≤ pow2Z 460 := by
  intro Lg tm q a1 aJ xFl dEx
  have ⟨_, _, _, _, hMρb, hMwb, _, hwMinb, hLmaxb, _⟩ := R.hNoOverflow
  have htmPos : 0 < tm := r_lt_le (pow2Z_pos (-400)) htmLo
  have htmNe : tm ≠ 0 := Rat.ne_of_gt htmPos
  have hgwLo := R.hgwLo gF hkind hgwPos
  have hgwHi := R.hgwHi gF
  have hqValPos : 0 < P.gWeight gF / tm := rat_div_pos hgwPos htmPos
  have hqValNN : 0 ≤ P.gWeight gF / tm := Rat.le_of_lt hqValPos
  have hqValLo : pow2Z (-530) ≤ P.gWeight gF / tm := by
    rw [rat_le_div_iff htmPos]
    have h1 := r_ml htmHi (Rat.le_of_lt (pow2Z_pos (-530)))
    rw [← pow2Z_add] at h1; exact r_tr h1 (r_tr hwMinb hgwLo)
  have hqValHi : P.gWeight gF / tm ≤ pow2Z 500 := by
    rw [rat_div_le_iff htmPos]
    have h1 := r_ml htmLo (Rat.le_of_lt (pow2Z_pos 500))
    rw [← pow2Z_add] at h1; exact r_tr (r_tr hgwHi hMwb) h1
  have ⟨hqNN, hqNO⟩ := fdiv_nearestOrOverflow hgwF htmF htmNe
  have hqF : f64IsFinite q = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hqNO ?_
    rw [hgwV, rat_abs_of_nn hqValNN]
    exact pow2Z_le_lt_maxFinP_z hqValHi (by decide)
  have hqMix := fdiv_mixedRnErr hgwF htmF htmNe hqF
  unfold MixedRnErr at hqMix
  rw [hgwV, rat_abs_of_nn hqValNN] at hqMix
  have hetaLeUq : eta64 ≤ u64 * (P.gWeight gF / tm) := by
    have h1 := r_ml hqValLo r_u_nn
    rw [show u64 * pow2Z (-530) = pow2Z (-583) by unfold u64; rw [← pow2Z_add]; rfl] at h1
    exact r_tr (by unfold eta64; exact pow2Z_le_of_le (by decide)) h1
  have hqErr : (f64ValRat q - P.gWeight gF / tm).abs ≤ 2 * u64 * (P.gWeight gF / tm) := by
    have h := r_tr hqMix (r_al hetaLeUq)
    rwa [← r_two_mul, ← Rat.mul_assoc] at h
  have hqValNN2 : 0 ≤ f64ValRat q := by
    have h := r_ar (c := P.gWeight gF / tm) (rat_abs_le_iff.mp hqErr).1
    rw [Rat.sub_eq_add_neg (f64ValRat q), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(2 * u64 * (P.gWeight gF / tm)) + P.gWeight gF / tm =
        (1 - 2 * u64) * (P.gWeight gF / tm) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
    exact r_tr (r_mn (r_sub_nn (r_tr (r_u_mul_le 2 1 1 rfl) (r_qle_n 1 1 1 rfl))) hqValNN) h
  have hρLeLg : R.ρMin ≤ Lg + P.rho j := r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
  have hLgRhoPos : 0 < Lg + P.rho j := r_lt_le R.hρMinPos hρLeLg
  have ⟨ha1NN, ha1NO⟩ := fadd_nearestOrOverflow hLgF hrhoF
  have hLgRho301 : Lg + P.rho j ≤ pow2Z 301 :=
    r_tr (r_add_le hLgLe (R.hrhoHi j))
      (pow2Z_sum_le_z hLmaxb hMρb (k := 300) (c := 301) (by decide) (by decide) (by decide))
  have ha1F : f64IsFinite a1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt ha1NO ?_
    rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hLgRhoPos)]
    exact pow2Z_le_lt_maxFinP_z hLgRho301 (by decide)
  have ha1Rel := fadd_exact_subnormal_relErr hLgF hrhoF ha1F
  rw [hrhoV, rat_abs_of_nn (Rat.le_of_lt hLgRhoPos)] at ha1Rel
  have ha1NN2 : 0 ≤ f64ValRat a1 := by
    have h := r_ar (c := Lg + P.rho j) (rat_abs_le_iff.mp ha1Rel).1
    rw [Rat.sub_eq_add_neg (f64ValRat a1), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(u64 * (Lg + P.rho j)) + (Lg + P.rho j) = (1 - u64) * (Lg + P.rho j) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
    exact r_tr (r_mn r_1mu_nn (Rat.le_of_lt hLgRhoPos)) h
  have hdPos : 0 < dEx := r_lt_le hLgRhoPos (r_le_add_r hqValNN)
  have haSumNN : 0 ≤ f64ValRat a1 + f64ValRat q := r_an ha1NN2 hqValNN2
  have haSumErr : (f64ValRat a1 + f64ValRat q - dEx).abs ≤ 2 * u64 * dEx := by
    have htri := rat_abs_add_le (f64ValRat a1 - (Lg + P.rho j)) (f64ValRat q - P.gWeight gF / tm)
    rw [show f64ValRat a1 - (Lg + P.rho j) + (f64ValRat q - P.gWeight gF / tm) =
        f64ValRat a1 + f64ValRat q - dEx by
        dsimp only [dEx]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at htri
    have h1 := r_one_le_mul (r_nle 1 2 rfl) (r_mn r_u_nn (Rat.le_of_lt hLgRhoPos))
    rw [← Rat.mul_assoc] at h1
    have hsum := r_tr htri (r_add_le (r_tr ha1Rel h1) hqErr)
    rwa [← Rat.mul_add] at hsum
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F hqF
  have haSumLe : f64ValRat a1 + f64ValRat q ≤ (1 + 2 * u64) * dEx := by
    have h := r_le_add_comm_of_sub (rat_abs_le_iff.mp haSumErr).2
    rwa [show dEx + 2 * u64 * dEx = (1 + 2 * u64) * dEx by rw [Rat.add_mul, Rat.one_mul]] at h
  have h1p2u : 1 + 2 * u64 ≤ 2 := by
    refine r_tr (r_al (r_tr (r_u_mul_le 2 1 1 rfl) (r_qle_n 1 1 1 rfl))) ?_
    rw [r_nadd 1 1 2 rfl]; exact Rat.le_refl
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn haSumNN]
    have hle1 : dEx ≤ pow2Z 501 :=
      pow2Z_sum_le_z hLgRho301 hqValHi (k := 500) (c := 501) (by decide) (by decide) (by decide)
    have hle2 : f64ValRat a1 + f64ValRat q ≤ 2 * dEx :=
      r_tr haSumLe (r_mr h1p2u (Rat.le_of_lt hdPos))
    exact pow2Z_le_lt_maxFinP_z (r_tr hle2 (pow2Z_two_mul_le_z hle1 (c := 502) (by decide)))
      (by decide)
  have haJRel := fadd_exact_subnormal_relErr ha1F hqF haJF
  rw [rat_abs_of_nn haSumNN] at haJRel
  have haJErr : (f64ValRat aJ - dEx).abs ≤ 4 * u64 * dEx := by
    have htri := r_tri_sub (f64ValRat aJ) (f64ValRat a1 + f64ValRat q) dEx
    have h1 := r_ml haSumLe r_u_nn
    have h2 : u64 * ((1 + 2 * u64) * dEx) ≤ 2 * u64 * dEx := by
      have hm := r_mr (r_mr h1p2u r_u_nn) (Rat.le_of_lt hdPos)
      rwa [show (1 + 2 * u64) * u64 * dEx = u64 * ((1 + 2 * u64) * dEx) by ac_rfl] at hm
    have hsum := r_tr htri (r_add_le (r_tr haJRel (r_tr h1 h2)) haSumErr)
    rwa [← Rat.add_mul, ← Rat.add_mul, r_nadd 2 2 4 rfl] at hsum
  have h4u14 : 4 * u64 ≤ 1 / 4 := r_u_mul_le 4 1 4 rfl
  have h1m4uHalf : (1 / 2 : Rat) ≤ 1 - 4 * u64 := by
    rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl (r_tr h4u14 (r_qle 1 4 1 2 rfl))
  have haJLo : (1 - 4 * u64) * dEx ≤ f64ValRat aJ := by
    have h := r_ar (c := dEx) (rat_abs_le_iff.mp haJErr).1
    rwa [Rat.sub_eq_add_neg (f64ValRat aJ), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(4 * u64 * dEx) + dEx = (1 - 4 * u64) * dEx by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
  have hρLeD : R.ρMin ≤ dEx := r_tr hρLeLg (r_le_add_r hqValNN)
  have hρLo : R.ρMin / 2 ≤ f64ValRat aJ := by
    rw [r_div2_eq]
    exact r_tr (r_mr h1m4uHalf (Rat.le_of_lt R.hρMinPos))
      (r_tr (r_ml hρLeD (r_tr (r_qnn 1 2 rfl) h1m4uHalf)) haJLo)
  have ⟨haJPos, hdivBd⟩ := sgl_divBd_800 R hzj403 hρLo
  have hlpNN : 0 ≤ f64ValRat lpJ := by rw [hlpV]; exact P.hlamPos j
  have hlnNN : 0 ≤ f64ValRat lnJ := by rw [hlnV]; exact P.hlamNeg j
  have hlam0 : 0 ≤ P.lamPos j + P.lamNeg j := r_an (P.hlamPos j) (P.hlamNeg j)
  have hprox := vsolvScalarProxStep_opt_err hzjF haJF hlpF hlnF hloD hhiD (P.hbox j)
    hlpNN hlnNN hlam0 haJPos hdPos hzjErr haJErr
    (by rw [hlpV]; exact r_abs_sub_self_le0 _)
    (by rw [hlnV]; exact r_abs_sub_self_le0 _)
    (r_tr hzj403 (pow2Z_le_of_le (by decide))) hdivBd
  rcases hprox with ⟨hGood, hxF, hxSat, hxErr0⟩
  have hzExBd : (Lg * β j + P.corr β j).abs ≤ R.M_z := zEx_abs_le_Mz R hLgNN hLgLe hβBd
  have hxErrD : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / dEx + eta64 := by
    let sC := ratSoftAsym (f64ValRat lpJ) (f64ValRat lnJ) (f64ValRat zj)
    let sEx := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hsCLe : sC.abs ≤ R.M_z + R.δ_z :=
      r_tr (Tier2SglMath.ratSoftAsym_abs_le hlpNN hlnNN) hzjAbs
    have hsExLe : sEx.abs ≤ R.M_z + R.δ_z :=
      r_tr (r_tr (Tier2SglMath.ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) hzExBd)
        (r_le_add_r R.δ_z_nonneg)
    have hcancel : sEx.abs * (4 * u64 * dEx) / (f64ValRat aJ * dEx) =
        4 * u64 * sEx.abs / f64ValRat aJ := by
      rw [show sEx.abs * (4 * u64 * dEx) = (4 * u64 * sEx.abs) * dEx by ac_rfl]
      exact r_mul_div_mul_r (Rat.ne_of_gt haJPos) (Rat.ne_of_gt hdPos)
    have hnum : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        (R.δ_z + 0) / f64ValRat aJ + sEx.abs * (4 * u64 * dEx) / (f64ValRat aJ * dEx) ≤
        (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) / f64ValRat aJ := by
      rw [hcancel, Rat.add_zero, r_add_div, r_add_div, r_add_div]
      refine rat_div_le_div_of_nonneg_right ?_ haJPos
      rw [show (1 + u64) * u64 * sC.abs + u64 * sC.abs + R.δ_z + 4 * u64 * sEx.abs =
        R.δ_z + ((2 + u64) * u64 * sC.abs + 4 * u64 * sEx.abs) by
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.add_mul, Rat.add_mul (2 : Rat), r_two_mul,
          Rat.add_mul, Rat.add_mul]; ac_rfl]
      have h1 := r_ml hsCLe (r_mn (r_an (r_nle 0 2 rfl) r_u_nn) r_u_nn)
      have h2 := r_ml hsExLe (r_mn (r_nle 0 4 rfl) r_u_nn)
      have hsum := r_add_le h1 h2
      rw [show (2 + u64) * u64 * (R.M_z + R.δ_z) + 4 * u64 * (R.M_z + R.δ_z) =
        (6 + u64) * u64 * (R.M_z + R.δ_z) by
        rw [← r_nadd 2 4 6 rfl, Rat.add_mul (2 + 4), Rat.add_mul (2 : Rat), Rat.add_mul (2 : Rat),
          Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl] at hsum
      have h6u : 6 + u64 ≤ 65 / 10 := by
        rw [show (65 / 10 : Rat) = 6 + 5 / 10 by rw [r_nadd_q 6 5 10 65 rfl]]
        exact r_al (r_tr u64_le_half_z (r_qle 1 2 5 10 rfl))
      exact r_al (r_tr hsum (r_mr (r_mr h6u r_u_nn) (r_mz_dz_nn R)))
    have hdenPos : 0 < (1 - 4 * u64) * dEx :=
      rat_mul_pos (r_sub_pos (r_le_lt h4u14 (r_qlt_n 1 4 1 rfl))) hdPos
    have hinv := r_tr (rat_one_div_le_one_div hdenPos haJLo)
      (by
        have h := r_inv_one_sub_mul_le (r_mn (r_nle 0 4 rfl) r_u_nn)
          (r_tr h4u14 (r_qle 1 4 1 2 rfl)) hdPos
        rwa [← Rat.mul_assoc, r_nmul 2 4 8 rfl] at h)
    have hnumNN : 0 ≤ R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z) :=
      r_an R.δ_z_nonneg (r_mn (r_mn (r_qnn 65 10 rfl) r_u_nn) (r_mz_dz_nn R))
    have hstep1 := r_ml hinv hnumNN
    rw [r_mul_one_div,
      show (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) * ((1 + 8 * u64) / dEx) =
        ((1 + 8 * u64) * (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z))) / dEx by
        simp only [Rat.div_def]; ac_rfl] at hstep1
    have hstep2 : (1 + 8 * u64) * (R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) ≤
        R.δ_z + 15 * u64 * (R.M_z + R.δ_z) := by
      have h52u : 52 * u64 ≤ 1 / 2 := r_u_mul_le 52 1 2 rfl
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (8 * u64)]
      have h1 := r_ml (r_le_add_l R.M_z_nonneg : R.δ_z ≤ R.M_z + R.δ_z)
        (r_mn (r_nle 0 8 rfl) r_u_nn)
      have h2 : 8 * u64 * ((65 / 10) * u64 * (R.M_z + R.δ_z)) ≤
          (1 / 2) * (u64 * (R.M_z + R.δ_z)) := by
        rw [show 8 * u64 * ((65 / 10) * u64 * (R.M_z + R.δ_z)) =
          (52 * u64) * (u64 * (R.M_z + R.δ_z)) by
          rw [show 8 * u64 * ((65 / 10) * u64 * (R.M_z + R.δ_z)) =
            (8 * (65 / 10)) * u64 * (u64 * (R.M_z + R.δ_z)) by ac_rfl, r_nmul_q 8 65 10 52 rfl]]
        exact r_mr h52u (r_mn r_u_nn (r_mz_dz_nn R))
      have hsum := r_al (c := R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z)) (r_add_le h1 h2)
      rwa [show R.δ_z + (65 / 10) * u64 * (R.M_z + R.δ_z) +
          (8 * u64 * (R.M_z + R.δ_z) + (1 / 2) * (u64 * (R.M_z + R.δ_z))) =
        R.δ_z + 15 * u64 * (R.M_z + R.δ_z) by
        rw [Rat.mul_assoc (65 / 10), Rat.mul_assoc 8, Rat.add_assoc R.δ_z,
          ← Rat.add_assoc ((65 / 10) * _), ← Rat.add_mul, ← Rat.add_mul,
          r_qadd_n 65 10 8 145 rfl,
          show (145 / 10 : Rat) + 1 / 2 = 15 by
            rw [← r_qeq_q 5 10 1 2 rfl, r_add_div, r_nadd 145 5 150 rfl, r_qeq_n 150 10 15 rfl],
          ← Rat.mul_assoc]] at hsum
    have hstep3 := rat_div_le_div_of_nonneg_right hstep2 hdPos
    dsimp only [sC, sEx] at hxErr0 hnum; unfold UnifiedProb.sglProxCoord
    rw [hlpV, hlnV] at hxErr0 hnum
    exact r_tr hxErr0 (r_ar (r_tr hnum (r_tr hstep1 hstep3)))
  have hNum15NN : 0 ≤ R.δ_z + 15 * u64 * (R.M_z + R.δ_z) :=
    r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 15 rfl) r_u_nn) (r_mz_dz_nn R))
  have hxErrA : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64 :=
    r_tr hxErrD (r_ar (r_div_le_div_inv hNum15NN R.hρMinPos hρLeD))
  have hxErrB : (f64ValRat xFl - P.sglProxCoord gF Lg β j tm).abs ≤
      tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64 := by
    have hdGe : R.wMin / tm ≤ dEx :=
      r_tr (rat_div_le_div_of_nonneg_right hgwLo htmPos) (r_le_add_l (Rat.le_of_lt hLgRhoPos))
    have hm := r_ml (rat_one_div_le_one_div (rat_div_pos R.hwMinPos htmPos) hdGe) hNum15NN
    rw [r_mul_one_div, r_div_inv_div (Rat.ne_of_gt R.hwMinPos) htmNe] at hm
    exact r_tr hxErrD (r_ar hm)
  have hx460 : (f64ValRat xFl).abs ≤ pow2Z 460 := by
    have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c =>
      r_lt_le R.hρMinPos (r_tr (R.hrhoLo c) (r_le_add_l hLgNN))
    have hinf := (sgl_T0_top_ok R gF hLgNN hLgLe hBox hβBd).2.1 j
    exact sgl_x_abs_le_460 R u64_mul_15_le_1
      (r_tr (P.sglProxCoord_abs_le_inf gF hApos htmPos β j) hinf) hxErrA
  exact ⟨hqNN, hqF, ha1NN, ha1F, haJNN, haJF, haJErr, hGood, hxF, hxSat, hxErrA, hxErrB, hx460⟩

private theorem sgl_bisect_sz_eB_le {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {tm : Rat} (htmLo : pow2Z (-400) ≤ tm) :
    let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
    ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
      ((1 / 4) * ((4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin) +
        (P.p : Rat) * u64) * tm := by
  intro eB
  have htmPos : 0 < tm := r_lt_le (pow2Z_pos (-400)) htmLo
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
  let eRel := (R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin
  have heRelNN : 0 ≤ eRel :=
    rat_div_nonneg
      (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 15 rfl) r_u_nn) (r_mz_dz_nn R))) R.hwMinPos
  have hetaTm : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ (P.p : Rat) * u64 * tm := by
    have h1 : eta64 ≤ u64 * pow2Z (-400) := by
      unfold eta64 u64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by decide)
    have h3 := rat_mul_le_mul_nn r_nn r_e_nn hszLeP (r_tr h1 (r_ml htmLo r_u_nn))
    rwa [← Rat.mul_assoc] at h3
  have hA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (tm * eRel) ≤
      ((1 / 4) * ((4 * (P.p : Rat) *
        (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin)) * tm := by
    have hnum : R.δ_z + 15 * u64 * (R.M_z + R.δ_z) ≤
        R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64) :=
      r_tr (r_al (r_mr (r_mr (r_nle 15 16 rfl) r_u_nn) (r_mz_dz_nn R)))
        (r_le_add_r (r_mn (Rat.le_of_lt (pow2Z_pos 400)) (r_mn (r_nle 0 8 rfl) r_e_nn)))
    have h1 := rat_mul_le_mul_nn r_nn heRelNN hszLeP
      (rat_div_le_div_of_nonneg_right hnum R.hwMinPos)
    have h2 := r_ml h1 (Rat.le_of_lt htmPos)
    rw [show tm * (((P.g1 gF - P.g0 gF : Nat) : Rat) * eRel) =
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (tm * eRel) by ac_rfl,
      show tm * ((P.p : Rat) *
          ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) / R.wMin)) =
        ((1 / 4) * ((4 * (P.p : Rat) *
          (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin)) * tm by
        have h14 : (1 : Rat) * (4 : Rat)⁻¹ * 4 = 1 := by
          rw [← Rat.div_def, r_qmul_n 1 4 4 1 rfl]
        simp only [Rat.div_def]
        rw [show (1 : Rat) * (4 : Rat)⁻¹ * (4 * (P.p : Rat) *
            (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) * R.wMin⁻¹) * tm =
          ((1 : Rat) * (4 : Rat)⁻¹ * 4) * (tm * ((P.p : Rat) *
            ((R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64)) * R.wMin⁻¹))) by
            ac_rfl, h14, Rat.one_mul]] at h2
    exact h2
  dsimp only [eB]; rw [Rat.mul_add, Rat.add_mul]
  exact r_add_le hA hetaTm

private theorem sgl_eB_nonneg {P : UnifiedProb} (R : Tier2BlockRegime P) {tm : Rat}
    (htmPos : 0 < tm) :
    0 ≤ tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64 :=
  r_an (r_mn (Rat.le_of_lt htmPos)
    (rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 15 rfl) r_u_nn) (r_mz_dz_nn R)))
      R.hwMinPos)) r_e_nn

private theorem sgl_bisect_gt_norm {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {Lg tm rtVal : Rat} {β : RVec P.p}
    (htmLo : pow2Z (-400) ≤ tm) (hγLt1 : R.γ_sgl_rel < 1) (hGt : tm < rtVal)
    (hUp : ∀ U : Rat, 0 ≤ U → P.sglProxNormSq gF Lg β tm ≤ ratSq U →
      let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
      pow2Z (-450) ≤ U + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB →
      rtVal ≤ (1 + 6 * (P.p : Rat) * u64) * (U + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB)) :
    ratSq ((1 - R.γ_sgl_rel / 2) * tm) < P.sglProxNormSq gF Lg β tm := by
  let γH := R.γ_sgl_rel / 2
  have htmPos : 0 < tm := r_lt_le (pow2Z_pos (-400)) htmLo
  have hγHlt : γH < 1 / 2 := by
    dsimp only [γH]; rw [r_div2_eq]
    have h := Rat.mul_lt_mul_of_pos_left hγLt1
      (rat_div_pos (r_nat_pos (n := 1) rfl) (r_nat_pos (n := 2) rfl))
    rwa [Rat.mul_one] at h
  have h1mγHalf : (1 / 2 : Rat) ≤ 1 - γH := by
    rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl (Rat.le_of_lt hγHlt)
  let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
  have heBnn : 0 ≤ eB := sgl_eB_nonneg R htmPos
  by_cases hle : P.sglProxNormSq gF Lg β tm ≤ ratSq ((1 - γH) * tm)
  · exfalso
    have hU0 : 0 ≤ (1 - γH) * tm := r_mn (r_tr (r_qnn 1 2 rfl) h1mγHalf) (Rat.le_of_lt htmPos)
    have hUbig : pow2Z (-450) ≤ (1 - γH) * tm + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB := by
      have h1 : (1 / 2) * pow2Z (-400) ≤ (1 - γH) * tm :=
        rat_mul_le_mul_nn (r_qnn 1 2 rfl) (Rat.le_of_lt (pow2Z_pos (-400))) h1mγHalf htmLo
      have h2 : pow2Z (-450) ≤ (1 / 2) * pow2Z (-400) := by
        have h401 : (1 / 2 : Rat) * pow2Z (-400) = pow2Z (-401) := by
          rw [show (-400 : Int) = -401 + 1 by decide, pow2Z_add_one, ← Rat.mul_assoc,
            r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
        rw [h401]; exact pow2Z_le_of_le (by decide)
      exact r_tr h2 (r_tr h1 (r_le_add_r (r_mn r_nn heBnn)))
    have hrtLe := hUp ((1 - γH) * tm) hU0 hle hUbig
    let A := (4 * (P.p : Rat) *
      (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin
    have hAnn : 0 ≤ A := sgl_A_nonneg R
    have hszEbA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
        ((1 / 4) * A + (P.p : Rat) * u64) * tm := sgl_bisect_sz_eB_le R gF htmLo
    have hγEq : γH = A / 2 + 8 * (P.p : Rat) * u64 := by
      change R.γ_sgl_rel / 2 = A / 2 + 8 * (P.p : Rat) * u64
      unfold Tier2BlockRegime.γ_sgl_rel
      change (A + 16 * (P.p : Rat) * u64) / 2 = A / 2 + 8 * (P.p : Rat) * u64
      rw [← r_add_div, r_div2_eq (16 * (P.p : Rat) * u64), ← Rat.mul_assoc, ← Rat.mul_assoc,
        r_qmul_n 1 2 16 8 rfl]
    generalize hAeq : A = Aop at hAnn hszEbA hγEq
    clear hAeq A
    have hsumLe : (1 - γH) * tm + ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
        (1 - Aop / 4 - 7 * (P.p : Rat) * u64) * tm := by
      rw [hγEq]
      have h1 : (1 - (Aop / 2 + 8 * (P.p : Rat) * u64)) * tm +
          ((1 / 4) * Aop + (P.p : Rat) * u64) * tm =
          (1 - Aop / 4 - 7 * (P.p : Rat) * u64) * tm := by
        rw [← Rat.add_mul]; congr 1
        have hA2 : Aop / 2 = Aop / 4 + Aop / 4 := by
          rw [r_add_div, ← r_two_mul, Rat.div_def (2 * Aop), Rat.div_def Aop,
            show 2 * Aop * (4 : Rat)⁻¹ = (2 / 4) * Aop by rw [Rat.div_def]; ac_rfl,
            r_qeq_q 2 4 1 2 rfl, ← r_div2_eq, Rat.div_def]
        have h87 : 8 * (P.p : Rat) * u64 = 7 * (P.p : Rat) * u64 + (P.p : Rat) * u64 := by
          rw [← r_nadd 7 1 8 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        rw [hA2, h87, show (1 / 4 : Rat) * Aop = Aop / 4 by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show 1 + (-(Aop / 4) + -(Aop / 4) + (-(7 * (P.p : Rat) * u64) + -((P.p : Rat) * u64))) +
            (Aop / 4 + (P.p : Rat) * u64) =
          1 + -(Aop / 4) + -(7 * (P.p : Rat) * u64) +
            ((-(Aop / 4) + Aop / 4) + (-((P.p : Rat) * u64) + (P.p : Rat) * u64)) by ac_rfl,
          Rat.neg_add_cancel, Rat.neg_add_cancel, Rat.add_zero, Rat.add_zero]
      rw [← h1]; exact r_al hszEbA
    have hpuNN : 0 ≤ (P.p : Rat) * u64 := r_mn r_nn r_u_nn
    have hmul := r_ml hsumLe
      (r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 6 rfl) (r_nn (n := P.p))) r_u_nn))
    have hcoeff : (1 + 6 * (P.p : Rat) * u64) * (1 - Aop / 4 - 7 * (P.p : Rat) * u64) ≤ 1 := by
      have h1 : 0 ≤ (6 * (P.p : Rat) * u64) * (Aop / 4 + 7 * (P.p : Rat) * u64) :=
        r_mn (r_mn (r_mn (r_nle 0 6 rfl) r_nn) r_u_nn)
          (r_an (rat_div_nonneg hAnn (r_nat_pos (n := 4) rfl))
            (r_mn (r_mn (r_nle 0 7 rfl) r_nn) r_u_nn))
      have h2 : 0 ≤ Aop / 4 + (P.p : Rat) * u64 :=
        r_an (rat_div_nonneg hAnn (r_nat_pos (n := 4) rfl)) hpuNN
      have hid : (1 + 6 * (P.p : Rat) * u64) * (1 - Aop / 4 - 7 * (P.p : Rat) * u64) =
          1 - ((Aop / 4 + (P.p : Rat) * u64) +
            (6 * (P.p : Rat) * u64) * (Aop / 4 + 7 * (P.p : Rat) * u64)) := by
        rw [show 1 - Aop / 4 - 7 * (P.p : Rat) * u64 = 1 - (Aop / 4 + 7 * (P.p : Rat) * u64) by
          simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
          Rat.add_mul (1 : Rat), Rat.one_mul, r_mul_sub, Rat.mul_one,
          show 7 * (P.p : Rat) * u64 = 6 * (P.p : Rat) * u64 + (P.p : Rat) * u64 by
            rw [← r_nadd 6 1 7 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show 1 + (-(Aop / 4) + (-(6 * (P.p : Rat) * u64) + -((P.p : Rat) * u64))) +
            (6 * (P.p : Rat) * u64 + -(6 * (P.p : Rat) * u64 *
              (Aop / 4 + (6 * (P.p : Rat) * u64 + (P.p : Rat) * u64)))) =
          1 + (-(Aop / 4) + -((P.p : Rat) * u64) + -(6 * (P.p : Rat) * u64 *
            (Aop / 4 + (6 * (P.p : Rat) * u64 + (P.p : Rat) * u64)))) +
            (-(6 * (P.p : Rat) * u64) + 6 * (P.p : Rat) * u64) by ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero]
      rw [hid]; exact r_sub_le_self (r_an h2 h1)
    have hmul2 := r_le_one_mul hcoeff (Rat.le_of_lt htmPos)
    rw [← Rat.mul_assoc] at hmul
    exact Rat.not_lt.mpr (r_tr hrtLe (r_tr hmul hmul2)) hGt
  · exact Rat.not_le.mp hle

private theorem sgl_bisect_branch_gt {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hgwPos : 0 < P.gWeight gF) {Lg aEx bEx tm : Rat}
    (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (htmPos : 0 < tm) (hγLt1 : R.γ_sgl_rel < 1)
    (hNormGt : ratSq ((1 - R.γ_sgl_rel / 2) * tm) < P.sglProxNormSq gF Lg β tm) :
    tm ≤ bEx + (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
  let γH := R.γ_sgl_rel / 2
  have hγHnn : 0 ≤ γH := rat_div_nonneg R.γ_sgl_rel_nonneg (r_nat_pos (n := 2) rfl)
  have hγHlt : γH < 1 / 2 := by
    dsimp only [γH]; rw [r_div2_eq]
    have h := Rat.mul_lt_mul_of_pos_left hγLt1
      (rat_div_pos (r_nat_pos (n := 1) rfl) (r_nat_pos (n := 2) rfl))
    rwa [Rat.mul_one] at h
  have h1mγHalf : (1 / 2 : Rat) ≤ 1 - γH := by
    rw [r_half_eq_one_sub]; exact r_sub_le Rat.le_refl (Rat.le_of_lt hγHlt)
  have h1mγNN : 0 ≤ 1 - γH := r_tr (r_qnn 1 2 rfl) h1mγHalf
  have hALe : ∀ j : Fin P.p, R.ρMin ≤ Lg + P.rho j := fun j =>
    r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
  have hTopT0 : P.sglProxNormSq gF Lg β tm ≤ ratSq R.T0_sgl := by
    have hApos : ∀ c : Fin P.p, 0 < Lg + P.rho c := fun c => r_lt_le R.hρMinPos (hALe c)
    have h1 : P.sglProxNormSq gF Lg β tm ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (P.sglProxInfCoord Lg β j)) :=
      rangeSum_le fun j _ _ =>
        rat_sq_le_sq_of_abs_le (P.sglProxCoord_abs_le_inf gF hApos htmPos β j)
    have hU0 := sgl_proxInf_normSq_le_U0sq R gF hLgNN hLgLe hBox hβBd
    have h2 : ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) ≤ ratSq R.T0_sgl := by
      refine rat_sq_le_sq_of_abs_le ?_
      have hnn : 0 ≤ (P.p : Rat) * (R.M_z / R.ρMin + R.M_β) :=
        r_mn r_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)
      rw [rat_abs_of_nn hnn, rat_abs_of_nn (Rat.le_of_lt R.T0_sgl_pos)]
      unfold Tier2BlockRegime.T0_sgl; exact r_le_add_r (r_nle 0 1 rfl)
    exact r_tr h1 (r_tr hU0 h2)
  have htm2T0 : tm ≤ 2 * R.T0_sgl := by
    have hle := rat_le_of_sq_le (r_mn h1mγNN (Rat.le_of_lt htmPos))
      (Rat.le_of_lt R.T0_sgl_pos) (r_tr (Rat.le_of_lt hNormGt) hTopT0)
    have hm := r_ml (r_tr (r_mr h1mγHalf (Rat.le_of_lt htmPos)) hle) (r_nle 0 2 rfl)
    rwa [← Rat.mul_assoc, r_nmul_q 2 1 2 1 rfl, Rat.one_mul] at hm
  by_cases hleB : tm ≤ bEx
  · have hnn := r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos)
      (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))) R.γ_sgl_rel_nonneg
    exact r_tr hleB (r_le_add_r hnn)
  · have hbPos : 0 < bEx := r_le_lt ha0 hab
    have hsub := P.sglProxNormSq_sublinear gF R.hρMinPos hALe hbPos
      (Rat.le_of_lt (Rat.not_le.mp hleB)) β
    let κ := (tm / bEx) * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF))
    have hden1 : 0 < R.ρMin * bEx + P.gWeight gF :=
      r_lt_le hgwPos (r_le_add_l (Rat.le_of_lt (rat_mul_pos R.hρMinPos hbPos)))
    have hden2 : 0 < R.ρMin * tm + P.gWeight gF :=
      r_lt_le hgwPos (r_le_add_l (Rat.le_of_lt (rat_mul_pos R.hρMinPos htmPos)))
    have hκb : κ * bEx = tm * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF)) := by
      dsimp only [κ]
      rw [show tm / bEx * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF)) * bEx =
        (tm / bEx * bEx) * ((R.ρMin * bEx + P.gWeight gF) / (R.ρMin * tm + P.gWeight gF)) by ac_rfl,
        r_div_mul_cancel (Rat.ne_of_gt hbPos)]
    have hκbNN : 0 ≤ κ * bEx := by
      rw [hκb]; exact r_mn (Rat.le_of_lt htmPos) (rat_div_nonneg (Rat.le_of_lt hden1) hden2)
    have hsqLe : P.sglProxNormSq gF Lg β tm ≤ ratSq (κ * bEx) := by
      rw [r_sq_mul]
      exact r_tr hsub (r_ml hbOk (ratSq_nonneg κ))
    have hleK := rat_le_of_sq_le (r_mn h1mγNN (Rat.le_of_lt htmPos))
      hκbNN (r_tr (Rat.le_of_lt hNormGt) hsqLe)
    rw [hκb] at hleK
    have hdivTm := rat_div_le_div_of_nonneg_right hleK htmPos
    rw [Rat.mul_div_cancel (Rat.ne_of_gt htmPos),
      Rat.mul_comm tm, Rat.mul_div_cancel (Rat.ne_of_gt htmPos)] at hdivTm
    have hmulD := r_mr hdivTm (Rat.le_of_lt hden2)
    rw [r_div_mul_cancel (Rat.ne_of_gt hden2)] at hmulD
    have hdiff1 : R.ρMin * (tm - bEx) ≤ γH * (R.ρMin * tm + P.gWeight gF) := by
      rw [r_sub_mul, Rat.one_mul] at hmulD
      have h1 := r_ar (c := γH * (R.ρMin * tm + P.gWeight gF)) hmulD
      rw [Rat.sub_eq_add_neg (R.ρMin * tm + P.gWeight gF), Rat.add_assoc,
        Rat.neg_add_cancel, Rat.add_zero] at h1
      have h2 := r_sub_le_of_le_add h1
      rwa [show R.ρMin * tm + P.gWeight gF - (R.ρMin * bEx + P.gWeight gF) =
          R.ρMin * (tm - bEx) by
        rw [r_mul_sub]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show R.ρMin * tm + P.gWeight gF + (-(R.ρMin * bEx) + -P.gWeight gF) =
          R.ρMin * tm + -(R.ρMin * bEx) + (P.gWeight gF + -P.gWeight gF) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_zero]] at h2
    have hdivρ := rat_div_le_div_of_nonneg_right hdiff1 R.hρMinPos
    rw [Rat.mul_comm R.ρMin, Rat.mul_div_cancel (Rat.ne_of_gt R.hρMinPos),
      show γH * (R.ρMin * tm + P.gWeight gF) / R.ρMin = (tm + P.gWeight gF / R.ρMin) * γH by
        rw [Rat.mul_add, ← r_add_div,
          show γH * (R.ρMin * tm) / R.ρMin = tm * γH by
            rw [show γH * (R.ρMin * tm) = (tm * γH) * R.ρMin by ac_rfl,
              Rat.mul_div_cancel (Rat.ne_of_gt R.hρMinPos)],
          show γH * P.gWeight gF / R.ρMin = P.gWeight gF / R.ρMin * γH by
            simp only [Rat.div_def]; ac_rfl, ← Rat.add_mul]] at hdivρ
    have hbd1 : tm + P.gWeight gF / R.ρMin ≤ 2 * R.T0_sgl + R.M_w / R.ρMin :=
      r_add_le htm2T0 (rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos)
    have hbd2 := r_mr hbd1 hγHnn
    have h3 : (2 * R.T0_sgl + R.M_w / R.ρMin) * γH =
        (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
      dsimp only [γH]
      rw [r_div2_eq, Rat.add_mul, Rat.add_mul, ← Rat.mul_assoc,
        show 2 * R.T0_sgl * (1 / 2) = R.T0_sgl by
          rw [show 2 * R.T0_sgl * (1 / 2) = (2 * (1 / 2)) * R.T0_sgl by ac_rfl,
            r_nmul_q 2 1 2 1 rfl, Rat.one_mul],
        show R.M_w / R.ρMin * ((1 / 2) * R.γ_sgl_rel) =
          (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel by ac_rfl]
    exact r_le_add_comm_of_sub (r_tr hdivρ (h3 ▸ hbd2))

private theorem sgl_bisect_le_norm {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {Lg tm rtVal : Rat} {β : RVec P.p}
    (htmLo : pow2Z (-400) ≤ tm) (hLe : rtVal ≤ tm)
    (hDn : ∀ L : Rat, 0 ≤ L → ratSq L ≤ P.sglProxNormSq gF Lg β tm →
      let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
      L ≤ (1 + 4 * (P.p : Rat) * u64) * rtVal +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB + pow2Z (-520)) :
    P.sglProxNormSq gF Lg β tm ≤ ratSq ((1 + R.γ_sgl_rel / 2) * tm) := by
  let γH := R.γ_sgl_rel / 2
  have htmPos : 0 < tm := r_lt_le (pow2Z_pos (-400)) htmLo
  have hγHnn : 0 ≤ γH := rat_div_nonneg R.γ_sgl_rel_nonneg (r_nat_pos (n := 2) rfl)
  let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
  by_cases hgt : ratSq ((1 + γH) * tm) < P.sglProxNormSq gF Lg β tm
  · exfalso
    have hL0 : 0 ≤ (1 + γH) * tm := r_mn (r_an (r_nle 0 1 rfl) hγHnn) (Rat.le_of_lt htmPos)
    have hrtBd := hDn ((1 + γH) * tm) hL0 (Rat.le_of_lt hgt)
    have h520 : pow2Z (-520) ≤ (P.p : Rat) * u64 * tm := by
      have h1 : pow2Z (-520) ≤ u64 * pow2Z (-400) := by
        unfold u64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by decide)
      have h2 := r_ml htmLo r_u_nn
      have h3 := r_one_le_mul (Rat.natCast_le_natCast.mpr P.hp.1)
        (r_mn r_u_nn (Rat.le_of_lt htmPos))
      rw [← Rat.mul_assoc] at h3
      exact r_tr h1 (r_tr h2 h3)
    have h4pu : (1 + 4 * (P.p : Rat) * u64) * rtVal ≤ (1 + 4 * (P.p : Rat) * u64) * tm :=
      r_ml hLe (r_an (r_nle 0 1 rfl) (r_mn (r_mn (r_nle 0 4 rfl) r_nn) r_u_nn))
    let A := (4 * (P.p : Rat) *
      (R.δ_z + 16 * u64 * (R.M_z + R.δ_z) + pow2Z 400 * (8 * eta64))) / R.wMin
    have hAnn : 0 ≤ A := sgl_A_nonneg R
    have hszEbA : ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB ≤
        ((1 / 4) * A + (P.p : Rat) * u64) * tm := sgl_bisect_sz_eB_le R gF htmLo
    have hγEq : γH = A / 2 + 8 * (P.p : Rat) * u64 := by
      change R.γ_sgl_rel / 2 = A / 2 + 8 * (P.p : Rat) * u64
      unfold Tier2BlockRegime.γ_sgl_rel
      change (A + 16 * (P.p : Rat) * u64) / 2 = A / 2 + 8 * (P.p : Rat) * u64
      rw [← r_add_div, r_div2_eq (16 * (P.p : Rat) * u64), ← Rat.mul_assoc, ← Rat.mul_assoc,
        r_qmul_n 1 2 16 8 rfl]
    generalize hAeq : A = Aop at hAnn hszEbA hγEq
    clear hAeq A
    have hstrict : (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm <
        (1 + γH) * tm := by
      rw [hγEq]
      have hpuPos : 0 < (P.p : Rat) * u64 := rat_mul_pos (Rat.natCast_pos.mpr P.hp.1) u64_pos
      have h2puPos : 0 < 2 * ((P.p : Rat) * u64) := rat_mul_pos (r_nat_pos (n := 2) rfl) hpuPos
      have hA4 : Aop / 4 ≤ Aop / 2 := by
        rw [show Aop / 4 = (1 / 4) * Aop by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm], r_div2_eq]
        exact r_mr (r_qle 1 4 1 2 rfl) hAnn
      have hlt : 1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64 <
          1 + (Aop / 2 + 8 * (P.p : Rat) * u64) := by
        rw [show 1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64 =
            1 + Aop / 4 + 6 * ((P.p : Rat) * u64) by
            rw [← r_nadd 4 2 6 rfl, Rat.add_mul 4 2, Rat.mul_assoc 4, Rat.mul_assoc 2]; ac_rfl,
          show 1 + (Aop / 2 + 8 * (P.p : Rat) * u64) =
            (1 + Aop / 2 + 6 * ((P.p : Rat) * u64)) + 2 * ((P.p : Rat) * u64) by
            rw [← r_nadd 6 2 8 rfl, Rat.add_mul 6 2, Rat.add_mul,
              Rat.mul_assoc 6, Rat.mul_assoc 2]; ac_rfl]
        have hle1 : 1 + Aop / 4 + 6 * ((P.p : Rat) * u64) ≤ 1 + Aop / 2 + 6 * ((P.p : Rat) * u64) :=
          r_ar (r_al hA4)
        have hlt2 := Rat.add_lt_add_left (c := 1 + Aop / 2 + 6 * ((P.p : Rat) * u64)) |>.mpr h2puPos
        rw [Rat.add_zero] at hlt2
        exact r_le_lt hle1 hlt2
      exact Rat.mul_lt_mul_of_pos_right hlt htmPos
    have hrtSum : (1 + 4 * (P.p : Rat) * u64) * rtVal +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eB + pow2Z (-520) ≤
        (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm := by
      have h1 : (1 + 4 * (P.p : Rat) * u64) * tm + ((1 / 4) * Aop + (P.p : Rat) * u64) * tm +
          (P.p : Rat) * u64 * tm =
          (1 + 4 * (P.p : Rat) * u64 + Aop / 4 + 2 * (P.p : Rat) * u64) * tm := by
        rw [← Rat.add_mul, ← Rat.add_mul]; congr 1
        rw [show (1 / 4 : Rat) * Aop = Aop / 4 by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm],
          show 2 * (P.p : Rat) * u64 = (P.p : Rat) * u64 + (P.p : Rat) * u64 by
            rw [Rat.mul_assoc 2, r_two_mul]]
        ac_rfl
      rw [← h1]
      exact r_add_le (r_add_le h4pu hszEbA) h520
    exact absurd hstrict (Rat.not_lt.mpr (r_tr hrtBd hrtSum))
  · exact Rat.not_lt.mp hgt

private theorem sgl_bisect_branch_le {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hgwPos : 0 < P.gWeight gF) {Lg aEx bEx tm : Rat} (hLgNN : 0 ≤ Lg) {β : RVec P.p}
    (hab : aEx < bEx) (hbT0 : bEx ≤ R.T0_sgl)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    (htmPos : 0 < tm)
    (hNormLe : P.sglProxNormSq gF Lg β tm ≤ ratSq ((1 + R.γ_sgl_rel / 2) * tm)) :
    aEx ≤ tm + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ∧
    (tm < pow2Z (-398) → aEx ≤ tm + (tm + P.gWeight gF / R.ρMin) * (R.γ_sgl_rel / 2)) := by
  let γH := R.γ_sgl_rel / 2
  have hγHnn : 0 ≤ γH := rat_div_nonneg R.γ_sgl_rel_nonneg (r_nat_pos (n := 2) rfl)
  have hALe : ∀ j : Fin P.p, R.ρMin ≤ Lg + P.rho j := fun j =>
    r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
  have hMainInv : aEx ≤ tm + (tm + P.gWeight gF / R.ρMin) * γH := by
    by_cases hgt : tm + (tm + P.gWeight gF / R.ρMin) * γH < aEx
    · exfalso
      have htmLtA : tm < aEx :=
        r_le_lt (r_le_add_r (r_mn (r_an (Rat.le_of_lt htmPos)
          (rat_div_nonneg (Rat.le_of_lt hgwPos) R.hρMinPos)) hγHnn)) hgt
      have haPos : 0 < aEx := r_lt_le htmPos (Rat.le_of_lt htmLtA)
      have haSqGt := haOk haPos
      have hsub := P.sglProxNormSq_sublinear gF R.hρMinPos hALe htmPos (Rat.le_of_lt htmLtA) β
      let κ := (aEx / tm) * ((R.ρMin * tm + P.gWeight gF) / (R.ρMin * aEx + P.gWeight gF))
      have hden1 : 0 < R.ρMin * tm + P.gWeight gF :=
        r_lt_le hgwPos (r_le_add_l (Rat.le_of_lt (rat_mul_pos R.hρMinPos htmPos)))
      have hden2 : 0 < R.ρMin * aEx + P.gWeight gF :=
        r_lt_le hgwPos (r_le_add_l (Rat.le_of_lt (rat_mul_pos R.hρMinPos haPos)))
      have hprodEq : κ * ((1 + γH) * tm) =
          aEx * (((1 + γH) * (R.ρMin * tm + P.gWeight gF)) / (R.ρMin * aEx + P.gWeight gF)) := by
        dsimp only [κ]
        rw [show aEx / tm * ((R.ρMin * tm + P.gWeight gF) / (R.ρMin * aEx + P.gWeight gF)) *
            ((1 + γH) * tm) =
          (aEx / tm * tm) * ((1 + γH) *
            ((R.ρMin * tm + P.gWeight gF) / (R.ρMin * aEx + P.gWeight gF))) by ac_rfl,
          r_div_mul_cancel (Rat.ne_of_gt htmPos)]
        simp only [Rat.div_def]; ac_rfl
      have hnumLt : (1 + γH) * (R.ρMin * tm + P.gWeight gF) < R.ρMin * aEx + P.gWeight gF := by
        have hmul := Rat.mul_lt_mul_of_pos_left hgt R.hρMinPos
        have heq : R.ρMin * (tm + (tm + P.gWeight gF / R.ρMin) * γH) =
            (1 + γH) * (R.ρMin * tm + P.gWeight gF) - P.gWeight gF := by
          rw [Rat.mul_add R.ρMin, ← Rat.mul_assoc R.ρMin, Rat.mul_add R.ρMin,
            show R.ρMin * (P.gWeight gF / R.ρMin) = P.gWeight gF by
              rw [Rat.mul_comm, r_div_mul_cancel (Rat.ne_of_gt R.hρMinPos)],
            Rat.add_mul (R.ρMin * tm), Rat.mul_add (1 + γH), Rat.add_mul (1 : Rat),
            Rat.add_mul (1 : Rat), Rat.one_mul, Rat.one_mul]
          simp only [Rat.sub_eq_add_neg]
          rw [show R.ρMin * tm + γH * (R.ρMin * tm) + (P.gWeight gF + γH * P.gWeight gF) +
              -P.gWeight gF =
            R.ρMin * tm + (R.ρMin * tm * γH + P.gWeight gF * γH) +
              (P.gWeight gF + -P.gWeight gF) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_zero]
        rw [heq] at hmul
        have h1 := Rat.add_lt_add_right (c := P.gWeight gF) |>.mpr hmul
        rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      have hfracLe :
          ((1 + γH) * (R.ρMin * tm + P.gWeight gF)) / (R.ρMin * aEx + P.gWeight gF) ≤ 1 := by
        rw [rat_div_le_iff hden2, Rat.one_mul]; exact Rat.le_of_lt hnumLt
      have hκLeA : κ * ((1 + γH) * tm) ≤ aEx := by
        rw [hprodEq]
        have hm := r_ml hfracLe (Rat.le_of_lt haPos)
        rwa [Rat.mul_one] at hm
      have hκNN : 0 ≤ κ * ((1 + γH) * tm) := by
        rw [hprodEq]
        exact r_mn (Rat.le_of_lt haPos)
          (rat_div_nonneg (r_mn (r_an (r_nle 0 1 rfl) hγHnn) (Rat.le_of_lt hden1)) hden2)
      have hsqLe : P.sglProxNormSq gF Lg β aEx ≤ ratSq aEx := by
        have h1 := r_ml hNormLe (ratSq_nonneg κ)
        have h2 := rat_sq_le_sq_of_abs_le (a := κ * ((1 + γH) * tm)) (b := aEx)
          (by rw [rat_abs_of_nn hκNN, rat_abs_of_nn (Rat.le_of_lt haPos)]; exact hκLeA)
        rw [r_sq_mul] at h2
        exact r_tr hsub (r_tr h1 h2)
      exact absurd haSqGt (Rat.not_lt.mpr hsqLe)
    · exact Rat.not_lt.mp hgt
  refine ⟨?_, fun _ => hMainInv⟩
  by_cases htmBig : R.T0_sgl ≤ tm
  · have hnn : 0 ≤ ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel :=
      r_mn (r_an (r_mn (r_qnn 1 2 rfl) (Rat.le_of_lt R.T0_sgl_pos))
        (r_mn (r_qnn 1 2 rfl) (rat_div_nonneg R.hMw R.hρMinPos))) R.γ_sgl_rel_nonneg
    exact r_tr (r_tr (Rat.le_of_lt hab) hbT0) (r_tr htmBig (r_le_add_r hnn))
  · have hbd1 : tm + P.gWeight gF / R.ρMin ≤ R.T0_sgl + R.M_w / R.ρMin :=
      r_add_le (Rat.le_of_lt (Rat.not_le.mp htmBig))
        (rat_div_le_div_of_nonneg_right (R.hgwHi gF) R.hρMinPos)
    have hbd2 := r_mr hbd1 hγHnn
    have h3 : (R.T0_sgl + R.M_w / R.ρMin) * γH =
        ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel := by
      dsimp only [γH]; rw [r_div2_eq, Rat.add_mul, Rat.add_mul]; ac_rfl
    rw [h3] at hbd2
    exact r_tr hMainInv (r_al hbd2)

/-- Pure sublinearity inversion for `tm ≥ pow2Z (-400)`: converts `f64Sqrt(x2) > tm` vs
`f64Sqrt(x2) ≤ tm` into exact bracket bounds on `(aEx, bEx)`! -/
public theorem sgl_bisect_sublinear_invert {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (_hkind : P.gKind gF = .groupSgl)
    (hgwPos : 0 < P.gWeight gF) (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hbT0 : bEx ≤ R.T0_sgl)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {tmW x2 : BitVec 64} {xFlVec : Fin P.p → BitVec 64}
    (htmLo : pow2Z (-400) ≤ f64ValRat tmW)
    (hx2F : f64IsFinite x2 = true) (hx2NN : 0 ≤ f64ValRat x2) (hx2Le : f64ValRat x2 ≤ pow2Z 1020)
    (hxErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xFlVec j) - P.sglProxCoord gF Lg β j (f64ValRat tmW)).abs ≤
        f64ValRat tmW * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64)
    (hLo : ratPow (1 - u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xFlVec j))) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ f64ValRat x2)
    (hHi : f64ValRat x2 ≤ ratPow (1 + u64) (P.g1 gF - P.g0 gF + 1) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (f64ValRat (xFlVec j))) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * (2 * eta64)) :
    let tm := f64ValRat tmW
    let rt := f64Sqrt x2
    f64IsFinite rt = true ∧ 0 ≤ f64ValRat rt ∧
    (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (f64ValRat (xFlVec j)).abs ≤ (1 + 4 * (P.p : Rat) * u64) * f64ValRat rt + pow2Z (-520)) ∧
    (R.γ_sgl_rel < 1 →
      (tm < f64ValRat rt →
        tm ≤ bEx + (R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) ∧
      (f64ValRat rt ≤ tm →
        aEx ≤ tm + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel ∧
        (tm < pow2Z (-398) →
          aEx ≤ tm + (tm + P.gWeight gF / R.ρMin) * (R.γ_sgl_rel / 2)))) := by
  intro tm rt
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hp2 : 2 ≤ P.p := Nat.le_trans hsz2 (Nat.le_trans (Nat.sub_le _ _) hg1p)
  have htmPos : 0 < tm := r_lt_le (pow2Z_pos (-400)) htmLo
  let eB := tm * ((R.δ_z + 15 * u64 * (R.M_z + R.δ_z)) / R.wMin) + eta64
  have heBnn : 0 ≤ eB := sgl_eB_nonneg R htmPos
  have ⟨hrtF, hrtNN, hUp, hDn⟩ := sgl_sqrt_sumSq_bounds hp2 P.hp.2 hg01 hg1p hx2F hx2NN hx2Le heBnn
    (u := fun j => P.sglProxCoord gF Lg β j tm) (v := fun j => f64ValRat (xFlVec j)) hxErr hLo hHi
  have hxCoord := sgl_sqrt_coord_le hp2 P.hp.2 hg01 hg1p hx2F hx2NN hx2Le hLo hHi
  refine ⟨hrtF, hrtNN, hxCoord, fun hγLt1 => ⟨fun hGt => ?_, fun hLe => ?_⟩⟩
  · have hNormGt := sgl_bisect_gt_norm R gF htmLo hγLt1 hGt (fun U hU hle => (hUp U hU hle).2)
    exact sgl_bisect_branch_gt R gF hgwPos hLgNN hLgLe hBox hβBd ha0 hab hbOk htmPos hγLt1 hNormGt
  · have hNormLe := sgl_bisect_le_norm R gF htmLo hLe (fun L hL hle => (hDn L hL hle).1)
    exact sgl_bisect_branch_le R gF hgwPos hLgNN hab hbT0 haOk htmPos hNormLe

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
