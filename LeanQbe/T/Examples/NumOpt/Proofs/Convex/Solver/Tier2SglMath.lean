/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers

/-!
# `NumOpt.Proofs.Solver.Tier2SglMath`: Pure IEEE-754 Discharge Kit for Group-SGL Blocks

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside symbolic stepping by `Tier2SglRate`:
1. Wide `f64Sqrt` rounding bounds (`≤ pow2Z 1020`), pure-`Rat` Minkowski inequality on `rangeSum`,
   IEEE-754 sum-of-squares accumulation (`sgl_sumSq_step_inv`) & sqrt bounds, midpoint rounding,
   and `+∞` denominator division handling (`ProxInputsOptGoodOrInf`).
2. Singleton SGL (`g1 - g0 = 1`) pure step delivering `Tier2GroupStepOk`.
3. Main-path Loop-1 (`zj`, `sj`, `x_inf`, `s_sq`, `t_hi_sq`, `s_norm`, `t_hi`) and
   52-step bisection (`sgl_bisect_coord_pure`, `sgl_bisect_step_pure`, `sgl_bisect_exit_pure`).
4. Loop-2 coordinate accuracy (`≤ R.ε_sgl = R.ε_blk`) across ALL 4 branches (`uniform_unb`,
   `zero_in_box ∧ s_norm ≤ gw`, `t_star > 0`, `t_star = 0`, including tiny-radius and `γ ≥ 1`),
   plus `sgl_main_assemble_pure` and `sgl_zeroX_assemble_pure` delivering `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u_nn : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_e_nn : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3 {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add_le (r_add_le h1 h2) h3
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b :=
  Rat.not_le.mp fun hle => Rat.not_le.mpr h (by
    have h1 := r_ar (c := b) hle
    rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1)
private theorem r_sub_le_self {a b : Rat} (hb : 0 ≤ b) : a - b ≤ a := by
  rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r hb
private theorem r_sub_le_add_comm {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  rw [Rat.add_comm] at h; exact Rat.sub_right_le_iff_le_add.mpr h
private theorem r_le_add_comm_of_sub {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  rw [Rat.add_comm]; exact Rat.sub_right_le_iff_le_add.mp h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_nonpos {a : Rat} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Rat.neg_le_neg ha; rwa [Rat.neg_zero] at h
private theorem r_neg_nonneg {a : Rat} (ha : a ≤ 0) : 0 ≤ -a := by
  have h := Rat.neg_le_neg ha; rwa [Rat.neg_zero] at h
private theorem r_neg_pos {a : Rat} (ha : a < 0) : 0 < -a :=
  Rat.not_le.mp fun h => Rat.not_le.mpr ha (by
    have h1 := Rat.neg_le_neg h; rwa [Rat.neg_neg, Rat.neg_zero] at h1)
private theorem r_le_one_mul {a b : Rat} (h1 : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr h1 hb; rwa [Rat.one_mul] at h
private theorem r_one_le_mul {a b : Rat} (h1 : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr h1 hb; rwa [Rat.one_mul] at h
private theorem r_abs_np {a : Rat} (ha : a ≤ 0) : a.abs = -a := by
  rw [rat_abs_eq]; by_cases h : 0 ≤ a
  · rw [ite_eq_left h, Rat.le_antisymm ha h, Rat.neg_zero]
  · rw [ite_eq_right h]
private theorem r_abs_lt0 {a : Rat} (ha : a < 0) : a.abs = -a := r_abs_np (Rat.le_of_lt ha)
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  Rat.ne_of_gt (r_nat_pos h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := rat_div_nonneg Rat.natCast_nonneg (r_nat_pos hb)
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos hb), show (c : Rat) / (d : Rat) * (b : Rat) =
    ((c : Rat) * (b : Rat)) / (d : Rat) by rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), ← Rat.natCast_mul, ← Rat.natCast_mul]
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
private theorem r_qadd_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f &&
      ((a * d + c * b) * f == e * (b * d))) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat d =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  change (a : Rat) / (b : Rat) + (c : Rat) / (d : Rat) = (e : Rat) / (f : Rat)
  have h1a : (a : Rat) / (b : Rat) = ((a * d : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq_q a b (a * d) (b * d) (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb, hbd⟩,
      beq_iff_eq.mpr (by rw [Nat.mul_comm b d, ← Nat.mul_assoc, Nat.mul_comm (a * d) b])⟩)
  have h2a : (c : Rat) / (d : Rat) = ((c * b : Nat) : Rat) / ((b * d : Nat) : Rat) :=
    r_qeq_q c d (c * b) (b * d) (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hbd⟩,
      beq_iff_eq.mpr (by rw [Nat.mul_assoc, Nat.mul_comm b d, ← Nat.mul_assoc])⟩)
  rw [h1a, h2a, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def, ← Rat.natCast_add]
  exact r_qeq_q (a * d + c * b) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← r_two_mul (a * b), Rat.mul_assoc]
private theorem r_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; ac_rfl
private theorem r_one_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) :
    1 / d * (d * x) = x := by
  rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.one_mul]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_qlt_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble (a + 1) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < OfNat.ofNat c := by
  have ⟨hb, hlt⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) < (c : Rat)
  refine Rat.not_le.mp fun hle => ?_
  have h1 := r_mr hle (Rat.le_of_lt (r_nat_pos hb))
  rw [r_div_mul_cancel (r_nat_ne hb), ← Rat.natCast_mul] at h1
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
        r_div_mul_cancel (r_nat_ne hb), r_div_mul_cancel (r_nat_ne hd)]
    rw [← hmul, Rat.mul_div_cancel (r_nat_ne hbd)]
  change (a : Rat) / (b : Rat) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [hprod]
  exact r_qeq_q (a * c) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
private theorem r_p2_mul4_eq (k : Int) : 4 * pow2Z k = pow2Z (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, pow2Z_add_one,
    ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
private theorem r_p2_mul8_eq (k : Int) : 8 * pow2Z k = pow2Z (k + 3) := by
  rw [show k + 3 = (k + 2) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, ← r_p2_mul4_eq,
    ← Rat.mul_assoc, r_nmul 2 4 8 rfl]
private theorem r_p2_le_q4 {k : Int} (h : k ≤ -2) : pow2Z k ≤ 1 / 4 := by
  have h1 := pow2Z_le_of_le h
  have h4 : pow2Z (-2) = 1 / 4 := by
    have hm : pow2Z (-2) * 4 = 1 := by rw [Rat.mul_comm, r_p2_mul4_eq]; exact pow2Z_zero
    rw [← hm, Rat.mul_div_cancel (show (4 : Rat) ≠ 0 from r_nat_ne (n := 4) rfl)]
  rwa [h4] at h1
private theorem r_p2_le_q8 {k : Int} (h : k ≤ -3) : pow2Z k ≤ 1 / 8 := by
  have h1 := pow2Z_le_of_le h
  have h8 : pow2Z (-3) = 1 / 8 := by
    have hm : pow2Z (-3) * 8 = 1 := by rw [Rat.mul_comm, r_p2_mul8_eq]; exact pow2Z_zero
    rw [← hm, Rat.mul_div_cancel (show (8 : Rat) ≠ 0 from r_nat_ne (n := 8) rfl)]
  rwa [h8] at h1
private theorem r_abs_div_pos {a d : Rat} (hd : 0 < d) : (a / d).abs = a.abs / d := by
  have hm := rat_abs_mul (a / d) d
  rw [rat_abs_of_nn (Rat.le_of_lt hd), r_div_mul_cancel (Rat.ne_of_gt hd)] at hm
  rw [hm, Rat.mul_div_cancel (Rat.ne_of_gt hd)]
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
private theorem r_f64_nn_of_nearest {x y : Rat} (hy : 0 ≤ y) (h : (x - y).abs ≤ (0 - y).abs) :
    0 ≤ x := by
  rw [show (0 : Rat) - y = -y by rw [Rat.sub_eq_add_neg, Rat.zero_add], rat_abs_neg,
    rat_abs_of_nn hy] at h
  have h1 := (rat_abs_le_iff.mp h).1
  have h2 := r_ar (c := y) h1
  rwa [Rat.neg_add_cancel, Rat.sub_eq_add_neg, Rat.add_assoc,
    Rat.neg_add_cancel, Rat.add_zero] at h2
private theorem r_1mu_nn : (0 : Rat) ≤ 1 - u64 :=
  r_sub_nn (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
private theorem r_1pu_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u_nn
private theorem r_1pu_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))

/-! ## 1. Pure Constants, `+∞` Division, `optClamp`, Minkowski & Sum-of-Squares `f64Sqrt` -/

public theorem f64IsFinite_half : f64IsFinite (0x3FE0000000000000#64) = true := by decide

public theorem f64ValRat_half : f64ValRat (0x3FE0000000000000#64) = 1 / 2 := by
  have h52 : ((2 ^ 52 : Nat) : Rat) = pow2Z 52 := by
    rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, pow2Z_ofNat, pow2Nat_eq_natCast]
  have h1 : f64Sign 0x3FE0000000000000#64 = false := by decide
  have h2 : f64Exp 0x3FE0000000000000#64 = 1022 := by decide
  have h3 : f64Mant 0x3FE0000000000000#64 = 0 := by decide
  unfold f64ValRat f64MagRat; rw [h1, h2, h3]
  simp only [Bool.false_eq_true, ↓reduceIte, show (1022 == 0) = false by decide, Nat.add_zero]
  rw [h52, ← pow2Z_add,
    show (52 : Int) + (((1022 : Nat) : Int) - 1075) = -1 by decide, pow2Z_neg_one]

public theorem f64IsFinite_one_sgl : f64IsFinite (0x3FF0000000000000#64) = true := by decide

public theorem f64ValRat_one_sgl : f64ValRat (0x3FF0000000000000#64) = 1 := f64ValRat_one

private theorem pow2Z_neg_eq (k : Nat) (hk : 0 < k) :
    pow2Z (-(k : Int)) = 1 / ((2 ^ k : Nat) : Rat) :=
  pow2Z_neg_nat_eq k hk

private theorem pow2Z_le_lt_maxFinP_wide {x : Rat} {k : Int}
    (hx : x ≤ pow2Z k) (hk : k ≤ 1020) : x < f64ValRat ivMaxFinP := by
  have hlt : pow2Z 1020 < f64ValRat ivMaxFinP := by
    have h1 := pow2Z_lt_of_lt_z (show (1020 : Int) < 1023 by decide)
    have h2 : pow2Z 1023 < f64ValRat ivMaxFinP := by
      rw [f64ValRat_maxFinP]
      have h52 : pow2Z (52 : Nat) < ((2 ^ 53 - 1 : Nat) : Rat) := by
        rw [pow2Z_nat_eq 52]; exact Rat.natCast_lt_natCast.mpr (by decide)
      have hmul := Rat.mul_lt_mul_of_pos_right h52 (pow2Z_pos 971)
      have hsum : pow2Z (52 : Nat) * pow2Z 971 = pow2Z 1023 := by rw [← pow2Z_add]; rfl
      rwa [hsum] at hmul
    exact r_lt_tr h1 h2
  exact r_le_lt (r_tr hx (pow2Z_le_of_le hk)) hlt

private theorem unpack_posInf :
    unpackFloat .d 0x7FF0000000000000#64 = .infinity .positive := rfl

public theorem f64Add_posInf_eq {a : BitVec 64} (ha : f64IsFinite a = true) :
    (UnpackedFloat.add .binary64 (unpackFloat .d a)
      (unpackFloat .d 0x7FF0000000000000#64)).isNaN = false ∧
    f64Add a 0x7FF0000000000000#64 = 0x7FF0000000000000#64 := by
  have hfa : (unpackFloat .d a).isFinite = true := (f64IsFinite_iff_isFinite a).symm.trans ha
  unfold f64Add; rw [unpack_posInf]
  cases hu : unpackFloat .d a <;> rw [hu] at hfa <;> (try cases hfa) <;>
    exact ⟨rfl, rfl⟩

public theorem f64Div_posInf_zero {a : BitVec 64} (ha : f64IsFinite a = true) :
    (UnpackedFloat.div .binary64 (unpackFloat .d a)
      (unpackFloat .d 0x7FF0000000000000#64)).isNaN = false ∧
    f64IsFinite (f64Div a 0x7FF0000000000000#64) = true ∧
    f64ValRat (f64Div a 0x7FF0000000000000#64) = 0 := by
  have hfa : (unpackFloat .d a).isFinite = true := (f64IsFinite_iff_isFinite a).symm.trans ha
  unfold f64Div; rw [unpack_posInf]
  cases hu : unpackFloat .d a <;> rw [hu] at hfa <;> (try cases hfa)
  · rename_i s; cases s <;> refine ⟨rfl, rfl, ?_⟩
    · change f64ValRat 0x8000000000000000#64 = 0; exact f64ValRat_negZero
    · change f64ValRat 0#64 = 0; exact f64ValRat_zero
  · rename_i s m e _; cases s <;> (unfold UnpackedFloat.div; dsimp only; refine ⟨rfl, rfl, ?_⟩)
    · change f64ValRat 0x8000000000000000#64 = 0; exact f64ValRat_negZero
    · change f64ValRat 0#64 = 0; exact f64ValRat_zero

/-- Extended `ProxInputsOptGood` also permitting `aJ = +∞` (tiny-radius `gw / t_star` overflow). -/
@[expose] public def ProxInputsOptGoodOrInf (cJ aJ lpJ lnJ loJ hiJ : BitVec 64) : Prop :=
  ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ ∨
  (aJ = 0x7FF0000000000000#64 ∧
   f64IsFinite cJ = true ∧ f64IsFinite lpJ = true ∧ f64IsFinite lnJ = true ∧
   ¬((9218868437227405312 : Nat) < loJ.toNat % 2 ^ 63) ∧
   ¬((9218868437227405312 : Nat) < hiJ.toNat % 2 ^ 63) ∧
   (f64ValRat lpJ < f64ValRat cJ →
     (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
     f64IsFinite (f64Sub cJ lpJ) = true) ∧
   (f64ValRat cJ < -f64ValRat lnJ →
     (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
     f64IsFinite (f64Add cJ lnJ) = true))

public theorem vsolvScalarProxStep_posInf {cJ lpJ lnJ loJ hiJ : BitVec 64}
    {loOpt hiOpt : Option Rat}
    (hcF : f64IsFinite cJ = true) (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloD : decodeLoBound loJ = some loOpt) (hhiD : decodeHiBound hiJ = some hiOpt)
    (hbox : optBoundLe loOpt hiOpt = true)
    (hlpNN : 0 ≤ f64ValRat lpJ) (hlnNN : 0 ≤ f64ValRat lnJ)
    (hcBd : (f64ValRat cJ).abs ≤ pow2Z 420) :
    let newB := vsolvScalarProxStep cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ
    ProxInputsOptGoodOrInf cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ ∧
    f64IsFinite newB = true ∧
    f64ValRat newB = optClamp loOpt hiOpt 0 ∧
    (loSat loOpt (f64ValRat newB) ∧ hiSat hiOpt (f64ValRat newB)) := by
  intro newB
  have hBrP : f64ValRat lpJ < f64ValRat cJ →
      (UnpackedFloat.sub .binary64 (unpackFloat .d cJ) (unpackFloat .d lpJ)).isNaN = false ∧
      f64IsFinite (f64Sub cJ lpJ) = true := by
    intro hlt
    have hnumAbs : (f64ValRat cJ - f64ValRat lpJ).abs ≤ (f64ValRat cJ).abs := by
      rw [rat_abs_of_nn (r_sub_nn (Rat.le_of_lt hlt)),
        rat_abs_of_nn (r_tr hlpNN (Rat.le_of_lt hlt))]
      exact r_sub_le_self hlpNN
    have ⟨hnn, hno⟩ := fsub_nearestOrOverflow hcF hlpF
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by decide))⟩
  have hBrN : f64ValRat cJ < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d cJ) (unpackFloat .d lnJ)).isNaN = false ∧
      f64IsFinite (f64Add cJ lnJ) = true := by
    intro hlt
    have hcl0 : f64ValRat cJ + f64ValRat lnJ ≤ 0 := by
      have h := r_ar (c := f64ValRat lnJ) (Rat.le_of_lt hlt)
      rwa [Rat.neg_add_cancel] at h
    have hc0 : f64ValRat cJ ≤ 0 := r_tr (Rat.le_of_lt hlt) (r_neg_nonpos hlnNN)
    have hnumAbs : (f64ValRat cJ + f64ValRat lnJ).abs ≤ (f64ValRat cJ).abs := by
      rw [r_abs_np hcl0, r_abs_np hc0]; exact Rat.neg_le_neg (r_le_add_r hlnNN)
    have ⟨hnn, hno⟩ := fadd_nearestOrOverflow hcF hlnF
    exact ⟨hnn, f64IsFinite_of_nearestOrOverflow_lt hno
      (pow2Z_le_lt_maxFinP_z (Rat.le_trans hnumAbs hcBd) (by decide))⟩
  have hGood : ProxInputsOptGoodOrInf cJ 0x7FF0000000000000#64 lpJ lnJ loJ hiJ :=
    Or.inr ⟨rfl, hcF, hlpF, hlnF, not_iv_is_nan_of_lo hloD, not_iv_is_nan_of_hi hhiD, hBrP, hBrN⟩
  have hinfGt0 : fcmpLeaf .gt .d 0x7FF0000000000000#64 0#64 = true := by decide
  have hfinV : f64IsFinite newB = true ∧ f64ValRat newB = optClamp loOpt hiOpt 0 := by
    dsimp only [newB]; unfold vsolvScalarProxStep
    simp only [hinfGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : fcmpLeaf .gt .d cJ lpJ = true
    · simp only [hgt, ↓reduceIte]
      have ⟨_, hsubF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
      have ⟨_, hqF, hqV⟩ := f64Div_posInf_zero hsubF
      have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
      rw [hqV] at hv; exact ⟨hf, hv⟩
    · have hgtF : fcmpLeaf .gt .d cJ lpJ = false := Bool.eq_false_iff.mpr hgt
      simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
      have hnegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
      by_cases hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
      · simp only [hlt, ↓reduceIte]
        have hltR : f64ValRat cJ < -f64ValRat lnJ := by
          have := (fcmpLeaf_eq_rat_lt hcF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
        have ⟨_, haddF⟩ := hBrN hltR
        have ⟨_, hqF, hqV⟩ := f64Div_posInf_zero haddF
        have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp hqF hloD hhiD hbox
        rw [hqV] at hv; exact ⟨hf, hv⟩
      · have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte]
        have ⟨hf, hv⟩ := ivClampOpt_eq_optClamp f64IsFinite_zero hloD hhiD hbox
        rw [f64ValRat_zero] at hv; exact ⟨hf, hv⟩
  refine ⟨hGood, hfinV.1, hfinV.2, ?_⟩
  rw [hfinV.2]; exact optClamp_sat hbox 0

private theorem r_abs_le_add_between {x u b : Rat}
    (h : (b ≤ x ∧ x ≤ u) ∨ (u ≤ x ∧ x ≤ b)) : x.abs ≤ u.abs + b.abs := by
  rw [rat_abs_le_iff]; constructor
  · have hnu : -u.abs ≤ u := by
      have h1 := Rat.neg_le_neg (rat_neg_le_abs u); rwa [Rat.neg_neg] at h1
    have hnb : -b.abs ≤ b := by
      have h1 := Rat.neg_le_neg (rat_neg_le_abs b); rwa [Rat.neg_neg] at h1
    rcases h with ⟨hbx, _⟩ | ⟨hux, _⟩
    · exact r_tr (Rat.neg_le_neg (r_le_add_l (rat_abs_nonneg u))) (r_tr hnb hbx)
    · exact r_tr (Rat.neg_le_neg (r_le_add_r (rat_abs_nonneg b))) (r_tr hnu hux)
  · rcases h with ⟨_, hxu⟩ | ⟨_, hxb⟩
    · exact r_tr hxu (r_tr (rat_le_abs u) (r_le_add_r (rat_abs_nonneg b)))
    · exact r_tr hxb (r_tr (rat_le_abs b) (r_le_add_l (rat_abs_nonneg u)))

public theorem optClamp_zero_abs_le {lo hi : Option Rat} {u : Rat}
    (hbox : optBoundLe lo hi = true) :
    (optClamp lo hi 0).abs ≤ (optClamp lo hi u).abs := by
  have hfeas := optClamp_sat hbox u
  cases lo with
  | none =>
    cases hi with
    | none => simp [optClamp]
    | some h =>
      unfold hiSat at hfeas; unfold optClamp; dsimp only
      by_cases hh : h < 0
      · simp only [hh, ↓reduceIte]
        have hle : (if h < u then h else u) ≤ h := by
          by_cases hu : h < u <;> simp only [hu, ↓reduceIte]
          · exact Rat.le_refl
          · exact Rat.not_lt.mp hu
        rw [r_abs_lt0 hh, r_abs_np (r_tr hle (Rat.le_of_lt hh))]; exact Rat.neg_le_neg hle
      · simp [hh]
  | some l =>
    unfold loSat at hfeas
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases hl : 0 < l
      · simp only [hl, ↓reduceIte]
        have hge : l ≤ (if u < l then l else u) := by
          by_cases hu : u < l <;> simp only [hu, ↓reduceIte]
          · exact Rat.le_refl
          · exact Rat.not_lt.mp hu
        rw [rat_abs_of_nn (Rat.le_of_lt hl), rat_abs_of_nn (r_tr (Rat.le_of_lt hl) hge)]; exact hge
      · simp [hl]
    | some h =>
      unfold hiSat at hfeas; have hlh : l ≤ h := of_decide_eq_true hbox
      unfold optClamp; dsimp only
      by_cases hl : 0 < l
      · have hnh : ¬(h < l) := Rat.not_lt.mpr hlh
        simp only [hl, hnh, ↓reduceIte]
        have hge : l ≤ (if h < (if u < l then l else u) then h else (if u < l then l else u)) := by
          by_cases hu : u < l
          · simp only [hu, hnh, ↓reduceIte]; exact Rat.le_refl
          · simp only [hu, ↓reduceIte]
            by_cases huh : h < u <;> simp only [huh, ↓reduceIte]
            · exact hlh
            · exact Rat.not_lt.mp hu
        rw [rat_abs_of_nn (Rat.le_of_lt hl), rat_abs_of_nn (r_tr (Rat.le_of_lt hl) hge)]; exact hge
      · by_cases hh : h < 0
        · simp only [hl, hh, ↓reduceIte]
          have hle :
              (if h < (if u < l then l else u) then h else (if u < l then l else u)) ≤ h := by
            by_cases hu : u < l
            · simp only [hu, Rat.not_lt.mpr hlh, ↓reduceIte]; exact hlh
            · simp only [hu, ↓reduceIte]
              by_cases huh : h < u <;> simp only [huh, ↓reduceIte]
              · exact Rat.le_refl
              · exact Rat.not_lt.mp huh
          rw [r_abs_lt0 hh, r_abs_np (r_tr hle (Rat.le_of_lt hh))]; exact Rat.neg_le_neg hle
        · simp [hl, hh]

public theorem optClamp_abs_le_add_feas {lo hi : Option Rat} {u b : Rat}
    (hbox : optBoundLe lo hi = true) (hb : loSat lo b ∧ hiSat hi b) :
    (optClamp lo hi u).abs ≤ u.abs + b.abs := by
  cases lo with
  | none =>
    cases hi with
    | none => unfold optClamp; exact r_le_add_r (rat_abs_nonneg b)
    | some h =>
      unfold hiSat at hb; unfold optClamp; dsimp only
      by_cases hu : h < u
      · simp only [hu, ↓reduceIte]; exact r_abs_le_add_between (Or.inl ⟨hb.2, Rat.le_of_lt hu⟩)
      · simp only [hu, ↓reduceIte]; exact r_le_add_r (rat_abs_nonneg b)
  | some l =>
    unfold loSat at hb
    cases hi with
    | none =>
      unfold optClamp; dsimp only
      by_cases hu : u < l
      · simp only [hu, ↓reduceIte]; exact r_abs_le_add_between (Or.inr ⟨Rat.le_of_lt hu, hb.1⟩)
      · simp only [hu, ↓reduceIte]; exact r_le_add_r (rat_abs_nonneg b)
    | some h =>
      unfold hiSat at hb; have hlh : l ≤ h := of_decide_eq_true hbox
      unfold optClamp; dsimp only
      by_cases hul : u < l
      · simp only [hul, Rat.not_lt.mpr hlh, ↓reduceIte]
        exact r_abs_le_add_between (Or.inr ⟨Rat.le_of_lt hul, hb.1⟩)
      · by_cases huh : h < u
        · simp only [hul, huh, ↓reduceIte]
          exact r_abs_le_add_between (Or.inl ⟨hb.2, Rat.le_of_lt huh⟩)
        · simp only [hul, huh, ↓reduceIte]; exact r_le_add_r (rat_abs_nonneg b)

public theorem optClamp_abs_le_of_zero_in_box {lo hi : Option Rat} {u : Rat}
    (hbox : optBoundLe lo hi = true) (h0 : loSat lo 0 ∧ hiSat hi 0) :
    (optClamp lo hi u).abs ≤ u.abs := by
  have h := optClamp_abs_le_add_feas (u := u) hbox h0
  rwa [show (0 : Rat).abs = 0 by decide, Rat.add_zero] at h

/-- Pure-`Rat` Minkowski inequality on `rangeSum` (zero `Real.sqrt`!). -/
public theorem rat_minkowski_rangeSum {p g0 g1 : Nat} (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p)
    {u v e : RVec p} {V E : Rat} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V)
    (heSq : rangeSum g0 g1 (fun j => ratSq (e j)) ≤ ratSq E)
    (htri : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → (u j).abs ≤ (v j).abs + (e j).abs) :
    rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq (V + E) := by
  have h1 : rangeSum g0 g1 (fun j => ratSq (u j)) ≤
      rangeSum g0 g1 (fun j => ratSq (v j)) +
      2 * rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) +
      rangeSum g0 g1 (fun j => ratSq (e j)) := by
    have hpt : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 →
        ratSq (u j) ≤ ratSq (v j) + 2 * ((v j).abs * (e j).abs) + ratSq (e j) := fun j h0 h1 => by
      have hsq := rat_sq_le_sq_of_abs_le (a := u j) (b := (v j).abs + (e j).abs)
        (by rw [rat_abs_of_nn (r_an (rat_abs_nonneg (v j)) (rat_abs_nonneg (e j)))]
            exact htri j h0 h1)
      rwa [r_sq_add, rat_abs_sq, rat_abs_sq, Rat.mul_assoc 2] at hsq
    have hsum := rangeSum_le hpt
    have hsplit :
        rangeSum g0 g1 (fun j => ratSq (v j) + 2 * ((v j).abs * (e j).abs) + ratSq (e j)) =
        rangeSum g0 g1 (fun j => ratSq (v j)) +
        2 * rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) +
        rangeSum g0 g1 (fun j => ratSq (e j)) := by
      unfold rangeSum; simp only [← finSum_mul_left, ← finSum_add]
      refine finSum_congr fun j => ?_
      by_cases hr : g0 ≤ j.val ∧ j.val < g1
      · simp only [hr, and_self, ↓reduceIte]
      · simp only [hr, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
    rwa [hsplit] at hsum
  let vs := sliceVec g0 g1 hg1p (fun j => (v j).abs)
  let es := sliceVec g0 g1 hg1p (fun j => (e j).abs)
  have hcs := cauchy_schwarz_sq vs es
  have hnv : normSq vs = rangeSum g0 g1 (fun j => ratSq (v j)) := by
    unfold normSq vs sliceVec
    rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (v j).abs)]
    exact rangeSum_congr fun j _ _ => rat_abs_sq _
  have hne : normSq es = rangeSum g0 g1 (fun j => ratSq (e j)) := by
    unfold normSq es sliceVec
    rw [finSum_slice_eq_rangeSum hg01 hg1p (fun j => ratSq (e j).abs)]
    exact rangeSum_congr fun j _ _ => rat_abs_sq _
  have hdotEq : dot vs es = rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) :=
    finSum_slice_eq_rangeSum hg01 hg1p (fun j => (v j).abs * (e j).abs)
  rw [hnv, hne, hdotEq] at hcs
  have hdotSq : ratSq (rangeSum g0 g1 (fun j => (v j).abs * (e j).abs)) ≤ ratSq (V * E) := by
    have heNN : 0 ≤ rangeSum g0 g1 (fun j => ratSq (e j)) :=
      rangeSum_nonneg fun j _ _ => ratSq_nonneg _
    exact r_tr hcs (r_tr (r_mr hvSq heNN) (r_sq_mul V E ▸ r_ml heSq (ratSq_nonneg V)))
  have hdotLe : rangeSum g0 g1 (fun j => (v j).abs * (e j).abs) ≤ V * E :=
    rat_le_of_sq_le
      (rangeSum_nonneg fun j _ _ => r_mn (rat_abs_nonneg _) (rat_abs_nonneg _))
      (r_mn hV hE) hdotSq
  rw [r_sq_add, Rat.mul_assoc 2]
  exact r_tr h1 (r_add3 hvSq (r_ml hdotLe (r_nle 0 2 rfl)) heSq)

private theorem f64NextDn_pos_sub {w : BitVec 64}
    (hs : f64Sign w = false) (hf : f64IsFinite w = true) (hne : w ≠ 0#64) :
    f64NextDn w = w - 1#64 ∧ f64IsFinite (w - 1#64) = true ∧ f64Sign (w - 1#64) = false := by
  have h1 := (f64IsFinite_iff_exp_lt w).mp hf
  have hnn := isFloatNaN_of_f64IsFinite_true hf
  have hdn := ivNextDn_eq_f64NextDn w hnn
  have hde := f64_toNat_decomp w
  simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hde
  have hmlt := f64Mant_lt w
  have hwLt63 : w.toNat < 2 ^ 63 := by
    have he1 : f64Exp w * 2 ^ 52 + f64Mant w < (f64Exp w + 1) * 2 ^ 52 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hmlt _
    have he2 : (f64Exp w + 1) * 2 ^ 52 ≤ 2047 * 2 ^ 52 := Nat.mul_le_mul_right _ h1
    rw [hde]; exact Nat.lt_of_lt_of_le he1 (Nat.le_trans he2 (by decide))
  have hposN : 0 < w.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq (h.trans rfl))
  have hnotNan : ¬(0x7FF0000000000000#64 < (w &&& 0x7FFFFFFFFFFFFFFF#64)) := fun h => by
    rw [(f64IsNaN_iff w).mpr h] at hnn; cases hnn
  have hnotNinf : (w == 0xFFF0000000000000#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hf; simp [f64IsFinite] at hf
  have hnotZ : ((w &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have h1' : (w &&& 0x7FFFFFFFFFFFFFFF#64).toNat = 0 := by rw [heq]; rfl
    rw [f64AbsBits_toNat, Nat.mod_eq_of_lt hwLt63] at h1'
    exact hne (BitVec.eq_of_toNat_eq (h1'.trans rfl))
  have hs0 : ((w &&& 0x8000000000000000#64) == 0#64) = true := beq_iff_eq.mpr (by
    by_cases hneM : (w &&& 0x8000000000000000#64) ≠ 0#64
    · have := (f64Sign_iff_mask w).mpr hneM; rw [this] at hs; cases hs
    · exact Classical.not_not.mp hneM)
  have hdnSub : f64NextDn w = w - 1#64 := by
    rw [← hdn]; unfold ivNextDn; dsimp only
    simp only [hnotNan, hnotNinf, hnotZ, hs0, Bool.false_eq_true, ↓reduceIte]
  have hsub : (w - 1#64).toNat = w.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hlt64 : w.toNat < 2 ^ 64 := w.isLt
    have heq : 2 ^ 64 - 1 + w.toNat = 2 ^ 64 + (w.toNat - 1) := by
      have h1' := Nat.sub_add_cancel hposN
      have h2' := Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64)
      calc 2 ^ 64 - 1 + w.toNat = 2 ^ 64 - 1 + (1 + (w.toNat - 1)) := by
            rw [Nat.add_comm 1, h1']
        _ = (2 ^ 64 - 1 + 1) + (w.toNat - 1) := (Nat.add_assoc _ _ _).symm
        _ = 2 ^ 64 + (w.toNat - 1) := by rw [h2']
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64)]
  have hs' : f64Sign (w - 1#64) = false := Bool.eq_false_iff.mpr fun h => by
    rw [f64Sign_iff_ge, hsub] at h
    exact Nat.not_lt.mpr h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hwLt63)
  have hf' : f64IsFinite (w - 1#64) = true := by
    have hde' := f64_toNat_decomp (w - 1#64)
    simp only [hs', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsub] at hde'
    rw [f64IsFinite_iff_exp_lt]
    have hltExp : f64Exp (w - 1#64) * 2 ^ 52 < 2047 * 2 ^ 52 := by
      have hsubLe : w.toNat - 1 ≤ w.toNat := Nat.sub_le _ _
      have hwLt2047 : w.toNat < 2047 * 2 ^ 52 := by
        have he1 : f64Exp w * 2 ^ 52 + f64Mant w < (f64Exp w + 1) * 2 ^ 52 := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hmlt _
        rw [hde]; exact Nat.lt_of_lt_of_le he1 (Nat.mul_le_mul_right _ h1)
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ (f64Mant (w - 1#64)))
        (hde' ▸ Nat.lt_of_le_of_lt hsubLe hwLt2047)
    exact Nat.lt_of_mul_lt_mul_right hltExp
  exact ⟨hdnSub, hf', hs'⟩

/-- Wide `f64Sqrt` upper bound covering `0 ≤ x ≤ pow2Z 1020` (for `t_hi_sq` / `x2 ≤ pow2Z 940`). -/
public theorem f64Sqrt_le_of_le_ratSq_wide {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 1020) (hsNN : 0 ≤ s) (hle : f64ValRat x ≤ ratSq s) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    f64ValRat (f64Sqrt x) ≤ (1 + 4 * u64) * s + 4 * eta64 := by
  have ⟨_, hrFin⟩ := fsqrt_finite_of_nonneg hxF hxNN
  have ⟨hrNN, hdnSq, _⟩ := sqrt_bracket_rat hxF hxNN hrFin
  refine ⟨hrFin, hrNN, ?_⟩
  by_cases hr0 : f64ValRat (f64Sqrt x) = 0
  · rw [hr0]; exact r_an (r_mn (r_an (r_nle 0 1 rfl) (r_mn (r_nle 0 4 rfl) r_u_nn)) hsNN)
      (r_mn (r_nle 0 4 rfl) r_e_nn)
  · have hrPos : 0 < f64ValRat (f64Sqrt x) :=
      Rat.not_le.mp fun hle0 => hr0 (Rat.le_antisymm hle0 hrNN)
    have hsFalse : f64Sign (f64Sqrt x) = false := by
      cases hs : f64Sign (f64Sqrt x)
      · rfl
      · unfold f64ValRat at hrPos; simp only [hs, ↓reduceIte] at hrPos
        exact absurd hrPos (Rat.not_lt.mpr (r_neg_nonpos (f64MagRat_nonneg _)))
    have hrNe0 : f64Sqrt x ≠ 0#64 := fun h => by
      rw [h, f64ValRat_zero] at hrPos; exact Rat.lt_irrefl hrPos
    have hdnEq := f64ValRat_nextDn_pos hsFalse hrFin hrNe0
    have ⟨hdnSub, hdnF0, hdnSign⟩ := f64NextDn_pos_sub hsFalse hrFin hrNe0
    have hdnF : f64IsFinite (f64NextDn (f64Sqrt x)) = true := hdnSub ▸ hdnF0
    have hdnNN0 : 0 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
      rw [hdnSub]; unfold f64ValRat; simp only [hdnSign, Bool.false_eq_true, ↓reduceIte]
      exact f64MagRat_nonneg _
    have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
      rw [rat_abs_of_nn hrNN]
      refine Rat.not_le.mp fun hge => ?_
      have hulp := f64UlpRat_le_two_u64_mag (f64Sqrt x)
      have hmagEq : f64MagRat (f64Sqrt x) = f64ValRat (f64Sqrt x) := by
        unfold f64ValRat; simp [hsFalse]
      have hu14 : 2 * u64 ≤ 1 / 4 := r_u_mul_le 2 1 4 rfl
      have heta1 : 2 * eta64 ≤ 1 := by
        unfold eta64
        have h1 := r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -1)) (r_nle 0 2 rfl)
        rwa [pow2Z_neg_one, r_nmul_q 2 1 2 1 rfl] at h1
      have hdnGe : pow2Z 949 ≤ f64ValRat (f64NextDn (f64Sqrt x)) := by
        have h950 : pow2Z 950 = 2 * pow2Z 949 := by rw [← pow2Z_add_one]; rfl
        have h1 : f64UlpRat (f64Sqrt x) ≤ (1 / 4) * f64ValRat (f64Sqrt x) + 1 :=
          r_tr (hmagEq ▸ hulp) (r_add_le (r_mr hu14 hrNN) heta1)
        have h949ge : (2 : Rat) ≤ pow2Z 949 := by
          change ((2 ^ 1 : Nat) : Rat) ≤ pow2Z 949
          rw [← pow2Z_nat_eq 1]; exact pow2Z_le_of_le (by decide)
        have hsub : pow2Z 949 ≤ f64ValRat (f64Sqrt x) - f64UlpRat (f64Sqrt x) := by
          have ha := r_sub_le (Rat.le_refl (a := f64ValRat (f64Sqrt x))) h1
          have hid : ∀ z : Rat, z - ((1 / 4) * z + 1) = (3 / 4) * z - 1 := fun z => by
            have hz : z = (1 / 4) * z + (3 / 4) * z := by
              rw [← Rat.add_mul, r_qadd_q 1 4 3 4 1 1 rfl, r_qeq_n 1 1 1 rfl, Rat.one_mul]
            rw [show z - ((1 / 4) * z + 1) =
                ((1 / 4) * z + (3 / 4) * z) - ((1 / 4) * z + 1) by rw [← hz]]
            simp only [Rat.sub_eq_add_neg, Rat.neg_add]
            rw [show (1 / 4) * z + (3 / 4) * z + (-((1 / 4) * z) + -1) =
              ((1 / 4) * z + -((1 / 4) * z)) + ((3 / 4) * z + -1) by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add]
          rw [hid] at ha
          have h1le : (1 : Rat) ≤ (1 / 2) * pow2Z 949 := by
            have h := r_ml h949ge (r_qnn 1 2 rfl); rwa [r_qmul_n 1 2 2 1 rfl] at h
          have hb := r_sub_le (r_ml (h950 ▸ hge) (r_qnn 3 4 rfl)) h1le
          rw [← Rat.mul_assoc,
            show (3 / 4 : Rat) * 2 = 1 + 1 / 2 by
              rw [r_nadd_q 1 1 2 3 rfl, Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((4 : Rat)⁻¹),
                ← Rat.mul_assoc, ← Rat.div_def, r_nmul 3 2 6 rfl]
              exact r_qeq_q 6 4 3 2 rfl,
            Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel,
            Rat.add_zero] at hb
          exact r_tr hb ha
        have hulpNN : 0 ≤ f64UlpRat (f64Sqrt x) := by
          unfold f64UlpRat; dsimp only; split <;> exact Rat.le_of_lt (pow2Z_pos _)
        rw [hdnEq]; split
        · refine r_tr hsub (r_sub_le Rat.le_refl ?_)
          rw [show f64UlpRat (f64Sqrt x) / 2 = (1 / 2) * f64UlpRat (f64Sqrt x) by
            rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
          exact r_le_one_mul (r_qle_n 1 2 1 rfl) hulpNN
        · exact hsub
      have hsqGe : pow2Z 1898 ≤ ratSq (f64ValRat (f64NextDn (f64Sqrt x))) := by
        have h1 := rat_sq_le_sq_of_abs_le (a := pow2Z 949)
          (b := f64ValRat (f64NextDn (f64Sqrt x)))
          (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 949)), rat_abs_of_nn hdnNN0]; exact hdnGe)
        have h2 : ratSq (pow2Z 949) = pow2Z 1898 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [h2] at h1
      exact Rat.not_lt.mpr (r_tr hsqGe (r_tr (hdnSq hdnF hdnNN0) hxLe))
        (pow2Z_lt_of_lt_z (by decide : (1020 : Int) < 1898))
    have ⟨hdnFin, hdnGe⟩ := f64ValRat_nextDn_ge hrFin hrLt950
    rw [rat_abs_of_nn hrNN] at hdnGe
    have hdnLeS : f64ValRat (f64NextDn (f64Sqrt x)) ≤ s :=
      rat_le_of_sq_le hdnNN0 hsNN (r_tr (hdnSq hdnFin hdnNN0) hle)
    have h2uLeHalf : 2 * u64 ≤ 1 / 2 := r_u_mul_le 2 1 2 rfl
    have hden : 0 < 1 - 2 * u64 := r_sub_pos (r_le_lt h2uLeHalf (r_qlt_n 1 2 1 rfl))
    have hinv : 1 / (1 - 2 * u64) ≤ 1 + 4 * u64 := by
      have h := r_inv_one_sub_le (r_mn (r_nle 0 2 rfl) r_u_nn) h2uLeHalf
      rwa [← Rat.mul_assoc, r_nmul 2 2 4 rfl] at h
    have hstep1 : (1 - 2 * u64) * f64ValRat (f64Sqrt x) ≤ s + 2 * eta64 := by
      have h1 := r_tr hdnGe hdnLeS
      rw [show f64ValRat (f64Sqrt x) - (2 * u64 * f64ValRat (f64Sqrt x) + 2 * eta64) =
        (1 - 2 * u64) * f64ValRat (f64Sqrt x) - 2 * eta64 by
        rw [r_sub_mul, Rat.one_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h1
      rw [Rat.add_comm s]; exact r_le_add_comm_of_sub h1
    have hmul1 := r_ml hstep1 (rat_div_nonneg (r_nle 0 1 rfl) hden)
    rw [r_one_div_mul_cancel (Rat.ne_of_gt hden)] at hmul1
    have hmul2 : 1 / (1 - 2 * u64) * (s + 2 * eta64) ≤
        (1 + 4 * u64) * s + (1 + 4 * u64) * (2 * eta64) := by
      rw [← Rat.mul_add]; exact r_mr hinv (r_an hsNN (r_mn (r_nle 0 2 rfl) r_e_nn))
    have h4e : (1 + 4 * u64) * (2 * eta64) ≤ 4 * eta64 := by
      have h1 : 1 + 4 * u64 ≤ 2 := by
        rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr (r_u_mul_le 4 1 2 rfl) (r_qle_n 1 2 1 rfl))
      refine r_tr (r_mr h1 (r_mn (r_nle 0 2 rfl) r_e_nn)) ?_
      rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl]; exact Rat.le_refl
    exact r_tr hmul1 (r_tr hmul2 (r_al h4e))

/-- Wide `f64Sqrt` lower bound covering `0 ≤ x ≤ pow2Z 1020`. -/
public theorem le_f64Sqrt_of_ratSq_le_wide {x : BitVec 64} {s : Rat}
    (hxF : f64IsFinite x = true) (hxNN : 0 ≤ f64ValRat x)
    (hxLe : f64ValRat x ≤ pow2Z 1020) (hsNN : 0 ≤ s) (hle : ratSq s ≤ f64ValRat x) :
    f64IsFinite (f64Sqrt x) = true ∧ 0 ≤ f64ValRat (f64Sqrt x) ∧
    s ≤ (1 + 2 * u64) * f64ValRat (f64Sqrt x) + 2 * eta64 := by
  have ⟨hrFin, hrNN, hrBd⟩ := f64Sqrt_le_of_le_ratSq_wide hxF hxNN hxLe (s := pow2Z 510)
    (Rat.le_of_lt (pow2Z_pos 510))
    (by have hsq : ratSq (pow2Z 510) = pow2Z 1020 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  have hrLt950 : (f64ValRat (f64Sqrt x)).abs < pow2Z 950 := by
    rw [rat_abs_of_nn hrNN]
    have h1 : (1 + 4 * u64) * pow2Z 510 ≤ 2 * pow2Z 510 :=
      r_mr (by rw [← r_nadd 1 1 2 rfl]
               exact r_al (r_tr (r_u_mul_le 4 1 2 rfl) (r_qle_n 1 2 1 rfl)))
        (Rat.le_of_lt (pow2Z_pos 510))
    have h2 : 4 * eta64 ≤ pow2Z 510 := by
      unfold eta64
      exact r_tr (r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ 508)) (r_nle 0 4 rfl))
        (by rw [r_p2_mul4_eq]; exact Rat.le_refl)
    have h3 : 2 * pow2Z 510 + pow2Z 510 ≤ pow2Z 512 := by
      rw [show 2 * pow2Z 510 + pow2Z 510 = 3 * pow2Z 510 by
        rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul],
        show pow2Z 512 = 4 * pow2Z 510 by rw [r_p2_mul4_eq]; rfl]
      exact r_mr (r_nle 3 4 rfl) (Rat.le_of_lt (pow2Z_pos 510))
    exact r_le_lt (r_tr hrBd (r_tr (r_add_le h1 h2) h3))
      (pow2Z_lt_of_lt_z (by decide : (512 : Int) < 950))
  have ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrLt950
  have ⟨_, _, hupSq⟩ := sqrt_bracket_rat hxF hxNN hrFin
  have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    r_tr hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
  have hsLeUp : s ≤ f64ValRat (f64NextUp (f64Sqrt x)) :=
    rat_le_of_sq_le hsNN hupNN (r_tr hle (hupSq hupFin))
  rw [rat_abs_of_nn hrNN] at hupLe
  refine ⟨hrFin, hrNN, r_tr hsLeUp ?_⟩
  rwa [show f64ValRat (f64Sqrt x) + 2 * u64 * f64ValRat (f64Sqrt x) =
    (1 + 2 * u64) * f64ValRat (f64Sqrt x) by rw [Rat.add_mul, Rat.one_mul]] at hupLe

private theorem ratPow_one_add_u64_le {k : Nat} (hk : k ≤ bwenMaxDim + 1) :
    ratPow (1 + u64) k ≤ 1 + (3 / 2) * (k : Rat) * u64 := by
  induction k with
  | zero =>
    rw [ratPow_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    exact Rat.le_refl
  | succ k ih =>
    have hkLe : k ≤ bwenMaxDim := Nat.le_of_succ_le_succ hk
    have hle := ih (Nat.le_trans hkLe (Nat.le_succ _))
    rw [ratPow_succ]
    have hmul := r_ml hle r_1pu_nn
    have hku : (k : Rat) * u64 ≤ 1 / 4 := by
      have h1 := pow2Z_mul_le_z r_nn r_u_nn (dim_le_pow2Z20_z hkLe) u64_le_pow2Z_z (c := -33)
        (by decide)
      exact r_tr h1 (r_p2_le_q4 (by decide))
    have hku2 : (3 / 2) * (k : Rat) * u64 * u64 ≤ (1 / 2) * u64 := by
      have hm := r_ml (r_mr hku r_u_nn) (r_qnn 3 2 rfl)
      rw [show (3 / 2) * ((k : Rat) * u64 * u64) = (3 / 2) * (k : Rat) * u64 * u64 by ac_rfl,
        ← Rat.mul_assoc, r_qmul_q 3 2 1 4 3 8 rfl] at hm
      exact r_tr hm (r_mr (r_qle 3 8 1 2 rfl) r_u_nn)
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    refine r_tr hmul ?_
    rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add u64, Rat.mul_one,
      show u64 * ((3 / 2) * (k : Rat) * u64) = (3 / 2) * (k : Rat) * u64 * u64 by ac_rfl,
      show 1 + (3 / 2) * ((k : Rat) + 1) * u64 =
        1 + (3 / 2) * (k : Rat) * u64 + (u64 + (1 / 2) * u64) by
        rw [Rat.mul_add (3 / 2), Rat.mul_one, Rat.add_mul,
          show (3 / 2 : Rat) * u64 = u64 + (1 / 2) * u64 by
            rw [← r_nadd_q 1 1 2 3 rfl, Rat.add_mul, Rat.one_mul]]; ac_rfl]
    exact r_al (r_al hku2)

private theorem ratPow_one_sub_u64_ge (k : Nat) :
    1 - (k : Rat) * u64 ≤ ratPow (1 - u64) k := by
  induction k with
  | zero =>
    rw [ratPow_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.sub_eq_add_neg,
      Rat.neg_zero, Rat.add_zero]
    exact Rat.le_refl
  | succ k ih =>
    rw [ratPow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    have hmul := r_ml ih r_1mu_nn
    refine r_tr ?_ hmul
    rw [r_mul_sub, Rat.mul_one, Rat.add_mul, Rat.one_mul,
      show (1 - u64) * ((k : Rat) * u64) = (k : Rat) * u64 - u64 * ((k : Rat) * u64)
        by rw [r_sub_mul, Rat.one_mul]]
    have hnn : 0 ≤ u64 * ((k : Rat) * u64) := r_mn r_u_nn (r_mn r_nn r_u_nn)
    rw [show 1 - u64 - ((k : Rat) * u64 - u64 * ((k : Rat) * u64)) =
      (1 - ((k : Rat) * u64 + u64)) + u64 * ((k : Rat) * u64) by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl]
    exact r_le_add_r hnn

/-- Single step of `acc = acc + v * v` preserving two-sided exact sum-of-squares bracket. -/
public theorem sgl_sumSq_step_pure {acc v : BitVec 64} {S : Rat} {k : Nat}
    (hk : k < bwenMaxDim) (haccF : f64IsFinite acc = true) (haccNN : 0 ≤ f64ValRat acc)
    (hvF : f64IsFinite v = true) (hvBd : (f64ValRat v).abs ≤ pow2Z 460)
    (hSnn : 0 ≤ S) (hSbd : S ≤ (k : Rat) * pow2Z 920)
    (hLo : ratPow (1 - u64) (k + 1) * S - (k : Rat) * eta64 ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64)) :
    let sq := f64Mul v v
    let acc' := f64Add acc sq
    let S' := S + ratSq (f64ValRat v)
    (UnpackedFloat.mul .binary64 (unpackFloat .d v) (unpackFloat .d v)).isNaN = false ∧
    f64IsFinite sq = true ∧ 0 ≤ f64ValRat sq ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d acc) (unpackFloat .d sq)).isNaN = false ∧
    f64IsFinite acc' = true ∧ 0 ≤ f64ValRat acc' ∧
    0 ≤ S' ∧ S' ≤ ((k + 1 : Nat) : Rat) * pow2Z 920 ∧
    ratPow (1 - u64) (k + 2) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤ f64ValRat acc' ∧
    f64ValRat acc' ≤ ratPow (1 + u64) (k + 2) * S' + ((k + 1 : Nat) : Rat) * (2 * eta64) := by
  intro sq acc' S'
  have ⟨hsqNN, hsqNO⟩ := fmul_nearestOrOverflow hvF hvF
  have hvSqLe : ratSq (f64ValRat v) ≤ pow2Z 920 := by
    have h1 := rat_sq_le_sq_of_abs_le (a := f64ValRat v) (b := pow2Z 460)
      (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 460))]; exact hvBd)
    have h2 : ratSq (pow2Z 460) = pow2Z 920 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rwa [h2] at h1
  have hsqF : f64IsFinite sq = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsqNO ?_
    rw [show (f64ValRat v * f64ValRat v) = ratSq (f64ValRat v) from rfl,
      rat_abs_of_nn (ratSq_nonneg _)]
    exact pow2Z_le_lt_maxFinP_wide hvSqLe (by decide)
  have hsqMix := fmul_mixedRnErr hvF hvF hsqF
  unfold MixedRnErr at hsqMix
  rw [show f64ValRat v * f64ValRat v = ratSq (f64ValRat v) from rfl,
    rat_abs_of_nn (ratSq_nonneg _)] at hsqMix
  have hsqValNN : 0 ≤ f64ValRat sq := by
    have h0le := (fmul_isNearestF64 hvF hvF hsqF).2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero] at h0le
    exact r_f64_nn_of_nearest (ratSq_nonneg _) h0le
  have hpowHi : ratPow (1 + u64) (k + 1) ≤ 2 := by
    have h1 := ratPow_one_add_u64_le (k := k + 1) (Nat.le_trans hk (Nat.le_succ _))
    have h2 := pow2Z_mul_le_z r_nn r_u_nn (dim_le_pow2Z20_z hk) u64_le_pow2Z_z (c := -33)
      (by decide)
    have h3 := r_tr h2 (r_p2_le_q4 (by decide))
    have h4 := r_ml h3 (r_qnn 3 2 rfl)
    rw [← Rat.mul_assoc, r_qmul_q 3 2 1 4 3 8 rfl] at h4
    refine r_tr h1 (r_tr (r_al (r_tr h4 (r_qle_n 3 8 1 rfl))) ?_)
    rw [r_nadd 1 1 2 rfl]; exact Rat.le_refl
  have hS'Le : S' ≤ ((k + 1 : Nat) : Rat) * pow2Z 920 := by
    rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    exact r_add_le hSbd hvSqLe
  have haccLe : f64ValRat acc ≤ pow2Z 942 := by
    have hk20 := dim_le_pow2Z20_z (Nat.le_of_lt hk)
    have hS940 : S ≤ pow2Z 940 := by
      have hm := r_mr hk20 (Rat.le_of_lt (pow2Z_pos 920))
      rw [← pow2Z_add] at hm; exact r_tr hSbd hm
    have h1 := r_tr (r_mr hpowHi hSnn) (r_ml hS940 (r_nle 0 2 rfl))
    rw [show (2 : Rat) * pow2Z 940 = pow2Z 941 by rw [← pow2Z_add_one]; rfl] at h1
    have hke : (k : Rat) * (2 * eta64) ≤ pow2Z 941 := by
      have ha := pow2Z_mul_le_z r_nn r_e_nn hk20 eta64_le_pow2Z_z (c := -1055) (by decide)
      rw [show (k : Rat) * (2 * eta64) = 2 * ((k : Rat) * eta64) by ac_rfl]
      exact pow2Z_two_mul_le_z (r_tr ha (pow2Z_le_of_le (by decide : (-1055 : Int) ≤ 940)))
        (by decide)
    have hsum := r_tr hHi (r_add_le h1 hke)
    rwa [← r_two_mul, show (2 : Rat) * pow2Z 941 = pow2Z 942 by rw [← pow2Z_add_one]; rfl] at hsum
  have hsqLe922 : f64ValRat sq ≤ pow2Z 922 := by
    have hsqHi := r_le_add_comm_of_sub (rat_abs_le_iff.mp hsqMix).2
    rw [show ratSq (f64ValRat v) + (u64 * ratSq (f64ValRat v) + eta64) =
      (1 + u64) * ratSq (f64ValRat v) + eta64 by rw [Rat.add_mul, Rat.one_mul, Rat.add_assoc]]
      at hsqHi
    have h1 := rat_mul_le_mul_nn r_1pu_nn (ratSq_nonneg _) r_1pu_le2 hvSqLe
    rw [show (2 : Rat) * pow2Z 920 = pow2Z 921 by rw [← pow2Z_add_one]; rfl] at h1
    have h3 : eta64 ≤ pow2Z 921 := r_tr eta64_le_pow2Z_z (pow2Z_le_of_le (by decide))
    have hsum := r_tr hsqHi (r_add_le h1 h3)
    rwa [← r_two_mul, show (2 : Rat) * pow2Z 921 = pow2Z 922 by rw [← pow2Z_add_one]; rfl] at hsum
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow haccF hsqF
  have haccSqNN : 0 ≤ f64ValRat acc + f64ValRat sq := r_an haccNN hsqValNN
  have hacc'F : f64IsFinite acc' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn haccSqNN]
    exact pow2Z_le_lt_maxFinP_wide
      (r_tr (r_add_le haccLe hsqLe922)
        (pow2Z_sum_le_z (Rat.le_refl : pow2Z 942 ≤ pow2Z 942)
          (Rat.le_refl : pow2Z 922 ≤ pow2Z 922) (k := 942) (c := 943)
          (by decide) (by decide) (by decide))) (by decide)
  have haddRel := fadd_exact_subnormal_relErr haccF hsqF hacc'F
  rw [rat_abs_of_nn haccSqNN, rat_abs_le_iff] at haddRel
  have haddLo : (1 - u64) * (f64ValRat acc + f64ValRat sq) ≤ f64ValRat acc' := by
    have h := r_ar (c := f64ValRat acc + f64ValRat sq) haddRel.1
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(u64 * (f64ValRat acc + f64ValRat sq)) + (f64ValRat acc + f64ValRat sq) =
        (1 - u64) * (f64ValRat acc + f64ValRat sq) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
  have haddHi : f64ValRat acc' ≤ (1 + u64) * (f64ValRat acc + f64ValRat sq) := by
    have h := r_le_add_comm_of_sub haddRel.2
    rwa [show f64ValRat acc + f64ValRat sq + u64 * (f64ValRat acc + f64ValRat sq) =
      (1 + u64) * (f64ValRat acc + f64ValRat sq) by rw [Rat.add_mul, Rat.one_mul]] at h
  have hacc'NN : 0 ≤ f64ValRat acc' := r_tr (r_mn r_1mu_nn haccSqNN) haddLo
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  have hLo' : ratPow (1 - u64) (k + 2) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤ f64ValRat acc' := by
    have hsqLo : (1 - u64) * ratSq (f64ValRat v) - eta64 ≤ f64ValRat sq := by
      have h := r_ar (c := ratSq (f64ValRat v)) (rat_abs_le_iff.mp hsqMix).1
      rwa [Rat.sub_eq_add_neg (f64ValRat sq), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
        show -(u64 * ratSq (f64ValRat v) + eta64) + ratSq (f64ValRat v) =
          (1 - u64) * ratSq (f64ValRat v) - eta64 by
          rw [r_sub_mul, Rat.one_mul]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h
    have hpowLe : ratPow (1 - u64) (k + 1) ≤ 1 - u64 := by
      rw [ratPow_succ]
      have hle1 := ratPow_le_one r_1mu_nn (r_sub_le_self r_u_nn) k
      have h := r_ml hle1 r_1mu_nn; rwa [Rat.mul_one] at h
    have hsqLo2 : ratPow (1 - u64) (k + 1) * ratSq (f64ValRat v) - eta64 ≤ f64ValRat sq :=
      r_tr (r_sub_le (r_mr hpowLe (ratSq_nonneg _)) Rat.le_refl) hsqLo
    have hsumLo : ratPow (1 - u64) (k + 1) * S' - ((k + 1 : Nat) : Rat) * eta64 ≤
        f64ValRat acc + f64ValRat sq := by
      have h := r_add_le hLo hsqLo2
      rwa [show ratPow (1 - u64) (k + 1) * S - (k : Rat) * eta64 +
          (ratPow (1 - u64) (k + 1) * ratSq (f64ValRat v) - eta64) =
        ratPow (1 - u64) (k + 1) * S' - ((k + 1 : Nat) : Rat) * eta64 by
        dsimp only [S']; rw [hcast, Rat.mul_add, Rat.add_mul, Rat.one_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h
    have hm := r_ml hsumLo r_1mu_nn
    rw [r_mul_sub, show (1 - u64) * (ratPow (1 - u64) (k + 1) * S') =
      ratPow (1 - u64) (k + 2) * S' by rw [← Rat.mul_assoc, ← ratPow_succ]] at hm
    have he2 : (1 - u64) * (((k + 1 : Nat) : Rat) * eta64) ≤ ((k + 1 : Nat) : Rat) * eta64 :=
      r_le_one_mul (r_sub_le_self r_u_nn) (r_mn r_nn r_e_nn)
    exact r_tr (r_sub_le Rat.le_refl he2) (r_tr hm haddLo)
  have hHi' : f64ValRat acc' ≤ ratPow (1 + u64) (k + 2) * S' +
      ((k + 1 : Nat) : Rat) * (2 * eta64) := by
    have hsqHi : f64ValRat sq ≤ (1 + u64) * ratSq (f64ValRat v) + eta64 := by
      have h := r_le_add_comm_of_sub (rat_abs_le_iff.mp hsqMix).2
      rwa [show ratSq (f64ValRat v) + (u64 * ratSq (f64ValRat v) + eta64) =
        (1 + u64) * ratSq (f64ValRat v) + eta64 by
        rw [Rat.add_mul, Rat.one_mul, Rat.add_assoc]] at h
    have hpowGe : 1 + u64 ≤ ratPow (1 + u64) (k + 1) := by
      rw [ratPow_succ]
      have hge1 := ratPow_mono_of_ge_one (r_le_add_r r_u_nn) (Nat.zero_le k)
      rw [ratPow_zero] at hge1
      have h := r_ml hge1 r_1pu_nn; rwa [Rat.mul_one] at h
    have hsqHi2 : f64ValRat sq ≤ ratPow (1 + u64) (k + 1) * ratSq (f64ValRat v) + eta64 :=
      r_tr hsqHi (r_ar (r_mr hpowGe (ratSq_nonneg _)))
    have hsumHi : f64ValRat acc + f64ValRat sq ≤
        ratPow (1 + u64) (k + 1) * S' + ((k : Rat) * (2 * eta64) + eta64) := by
      have h := r_add_le hHi hsqHi2
      rwa [show ratPow (1 + u64) (k + 1) * S + (k : Rat) * (2 * eta64) +
          (ratPow (1 + u64) (k + 1) * ratSq (f64ValRat v) + eta64) =
        ratPow (1 + u64) (k + 1) * S' + ((k : Rat) * (2 * eta64) + eta64) by
        dsimp only [S']; rw [Rat.mul_add]; ac_rfl] at h
    have hku : u64 * (2 * (k : Rat) + 1) ≤ 1 := by
      have h1 := pow2Z_two_mul_le_z (dim_le_pow2Z20_z (Nat.le_of_lt hk)) (c := 21) (by decide)
      have h2 : (1 : Rat) ≤ pow2Z 21 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
      have h2k1 : 2 * (k : Rat) + 1 ≤ pow2Z 22 :=
        pow2Z_sum_le_z h1 h2 (k := 21) (c := 22) (by decide) (by decide) (by decide)
      have h3 := pow2Z_mul_le_z r_u_nn (r_an (r_mn (r_nle 0 2 rfl) r_nn) (r_nle 0 1 rfl))
        u64_le_pow2Z_z h2k1 (c := -31) (by decide)
      exact r_tr h3 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
    have he2 : (1 + u64) * ((k : Rat) * (2 * eta64) + eta64) ≤
        ((k + 1 : Nat) : Rat) * (2 * eta64) := by
      rw [Rat.add_mul, Rat.one_mul, hcast, Rat.add_mul, Rat.one_mul,
        show u64 * ((k : Rat) * (2 * eta64) + eta64) = (u64 * (2 * (k : Rat) + 1)) * eta64 by
          rw [Rat.mul_add, Rat.mul_add, Rat.mul_one, Rat.add_mul]; ac_rfl,
        show (k : Rat) * (2 * eta64) + 2 * eta64 = (k : Rat) * (2 * eta64) + eta64 + eta64 by
          rw [r_two_mul eta64, Rat.add_assoc]]
      exact r_al (r_le_one_mul hku r_e_nn)
    refine r_tr haddHi (r_tr (r_ml hsumHi r_1pu_nn) ?_)
    rw [Rat.mul_add, ← Rat.mul_assoc, ← ratPow_succ]
    exact r_al he2
  exact ⟨hsqNN, hsqF, hsqValNN, haddNN, hacc'F, hacc'NN,
    r_an hSnn (ratSq_nonneg _), hS'Le, hLo', hHi'⟩

/-- Two-sided `f64Sqrt` sum-of-squares bounds for `2 ≤ p ≤ bwenMaxDim` (`sz = g1 - g0 ≤ p`).
Provides BOTH general (`+ pow2Z (-520)`) and No-Square-Root-Of-Eta (`≥ pow2Z (-450)`) bounds! -/
public theorem sgl_sqrt_sumSq_bounds {p g0 g1 : Nat} (hp2 : 2 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p)
    {acc : BitVec 64} {u v : RVec p} {e : Rat}
    (haccF : f64IsFinite acc = true) (haccNN : 0 ≤ f64ValRat acc)
    (haccLe : f64ValRat acc ≤ pow2Z 1020) (heNN : 0 ≤ e)
    (herr : ∀ j : Fin p, g0 ≤ j.val → j.val < g1 → (v j - u j).abs ≤ e)
    (hLo : ratPow (1 - u64) (g1 - g0 + 1) * rangeSum g0 g1 (fun j => ratSq (v j)) -
        ((g1 - g0 : Nat) : Rat) * eta64 ≤ f64ValRat acc)
    (hHi : f64ValRat acc ≤ ratPow (1 + u64) (g1 - g0 + 1) *
        rangeSum g0 g1 (fun j => ratSq (v j)) + ((g1 - g0 : Nat) : Rat) * (2 * eta64)) :
    let r := f64ValRat (f64Sqrt acc)
    let sz : Rat := ((g1 - g0 : Nat) : Rat)
    f64IsFinite (f64Sqrt acc) = true ∧ 0 ≤ r ∧
    (∀ U : Rat, 0 ≤ U → rangeSum g0 g1 (fun j => ratSq (u j)) ≤ ratSq U →
      r ≤ (1 + 4 * (p : Rat) * u64) * (U + sz * e) + pow2Z (-520) ∧
      (pow2Z (-450) ≤ U + sz * e → r ≤ (1 + 6 * (p : Rat) * u64) * (U + sz * e))) ∧
    (∀ L : Rat, 0 ≤ L → ratSq L ≤ rangeSum g0 g1 (fun j => ratSq (u j)) →
      L ≤ (1 + 4 * (p : Rat) * u64) * r + sz * e + pow2Z (-520) ∧
      (pow2Z (-450) ≤ r → L ≤ (1 + 6 * (p : Rat) * u64) * r + sz * e)) := by
  intro r sz
  have hszLeP : g1 - g0 ≤ p := Nat.le_trans (Nat.sub_le g1 g0) hg1p
  have hp20 := dim_le_pow2Z20_z hpM
  have hpGe2 : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp2
  have hpuNN : 0 ≤ (p : Rat) * u64 := r_mn r_nn r_u_nn
  have h1pNN : 0 ≤ 1 + (3 / 2) * (p : Rat) * u64 :=
    r_an (r_nle 0 1 rfl) (by rw [Rat.mul_assoc]; exact r_mn (r_qnn 3 2 rfl) hpuNN)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-33) :=
    pow2Z_mul_le_z r_nn r_u_nn hp20 u64_le_pow2Z_z (c := -33) (by decide)
  have hpu18 : (p : Rat) * u64 ≤ 1 / 8 := r_tr hpu (r_p2_le_q8 (by decide))
  have h1pLe2 : 1 + (3 / 2) * (p : Rat) * u64 ≤ 2 := by
    have hm := r_ml hpu18 (r_qnn 3 2 rfl)
    rw [← Rat.mul_assoc, r_qmul_q 3 2 1 8 3 16 rfl] at hm
    have h1 := r_al (c := (1 : Rat)) (r_tr hm (r_qle_n 3 16 1 rfl))
    rwa [r_nadd 1 1 2 rfl] at h1
  have h2pe : ((g1 - g0 : Nat) : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have h1 := pow2Z_mul_le_z r_nn r_e_nn (dim_le_pow2Z20_z (Nat.le_trans hszLeP hpM))
      eta64_le_pow2Z_z (c := -1055) (by decide)
    rw [show ((g1 - g0 : Nat) : Rat) * (2 * eta64) =
      2 * (((g1 - g0 : Nat) : Rat) * eta64) by ac_rfl]
    exact pow2Z_two_mul_le_z h1 (c := -1054) (by decide)
  have h527sq : pow2Z (-1054) = ratSq (pow2Z (-527)) := by unfold ratSq; rw [← pow2Z_add]; rfl
  have h1054_le_sq : ∀ x : Rat, pow2Z (-450) ≤ x → pow2Z (-1054) ≤ u64 * ratSq x := fun x hx => by
    have hxSq : pow2Z (-900) ≤ ratSq x := by
      have h1 := rat_sq_le_sq_of_abs_le (a := pow2Z (-450)) (b := x)
        (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-450))),
              rat_abs_of_nn (r_tr (Rat.le_of_lt (pow2Z_pos (-450))) hx)]; exact hx)
      have h2 : ratSq (pow2Z (-450)) = pow2Z (-900) := by unfold ratSq; rw [← pow2Z_add]; rfl
      rwa [h2] at h1
    have h1 := r_ml hxSq r_u_nn
    rw [show u64 * pow2Z (-900) = pow2Z (-953) by unfold u64; rw [← pow2Z_add]; rfl] at h1
    exact r_tr (pow2Z_le_of_le (by decide : (-1054 : Int) ≤ -953)) h1
  have hszSqE : rangeSum g0 g1 (fun j => ratSq (v j - u j)) ≤ ratSq (sz * e) := by
    have h1 : rangeSum g0 g1 (fun j => ratSq (v j - u j)) ≤ rangeSum g0 g1 (fun _ => ratSq e) :=
      rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le
        (by rw [rat_abs_of_nn heNN]; exact herr j h0 h1)
    have hconst : rangeSum g0 g1 (fun _ : Fin p => ratSq e) = sz * ratSq e := by
      rw [← finSum_slice_eq_rangeSum hg01 hg1p (fun _ : Fin p => ratSq e), finSum_const]
    have hszGe1 : sz * ratSq e ≤ ratSq (sz * e) := by
      cases h : g1 - g0 with
      | zero =>
        dsimp only [sz]; rw [h, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_mul]
        exact ratSq_nonneg _
      | succ k =>
        have hge1 : (1 : Rat) ≤ sz := by
          dsimp only [sz]; rw [h]; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos k)
        have hm := r_mr (r_one_le_mul hge1 (r_nn (n := g1 - g0))) (ratSq_nonneg e)
        rwa [show sz * sz * ratSq e = ratSq (sz * e) by unfold ratSq; ac_rfl] at hm
    rw [hconst] at h1; exact r_tr h1 hszGe1
  have hcast2p : ((g1 - g0 + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, r_two_mul]
    exact r_add_le (Rat.natCast_le_natCast.mpr hszLeP) (r_tr (r_nle 1 2 rfl) hpGe2)
  have h1sqPu : 1 + 3 * (p : Rat) * u64 ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
    rw [r_sq_add, show ratSq (1 : Rat) = 1 from Rat.one_mul 1,
      show 2 * 1 * ((3 / 2) * (p : Rat) * u64) = 3 * (p : Rat) * u64 by
        rw [Rat.mul_one, ← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul_q 2 3 2 3 rfl]]
    exact r_le_add_r (ratSq_nonneg _)
  have h1sqU : 1 + u64 ≤ ratSq (1 + u64) := by
    rw [r_sq_add, show ratSq (1 : Rat) = 1 from Rat.one_mul 1, Rat.mul_one]
    exact r_tr (r_al (r_one_le_mul (r_nle 1 2 rfl) r_u_nn)) (r_le_add_r (ratSq_nonneg u64))
  have h2leP : (1 : Rat) ≤ (1 / 2) * (p : Rat) := by
    have h := r_ml hpGe2 (r_qnn 1 2 rfl); rwa [r_qmul_n 1 2 2 1 rfl] at h
  have ⟨hrFin, hrNN, hrBd510⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe (s := pow2Z 510)
    (Rat.le_of_lt (pow2Z_pos 510))
    (by have hsq : ratSq (pow2Z 510) = pow2Z 1020 := by unfold ratSq; rw [← pow2Z_add]; rfl
        rwa [hsq])
  refine ⟨hrFin, hrNN, ?_, ?_⟩
  · intro U hU huSq
    have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq (U + sz * e) :=
      rat_minkowski_rangeSum hg01 hg1p hU (r_mn r_nn heNN) huSq hszSqE fun j _ _ => by
        have htri := rat_abs_add_le (u j) (v j - u j)
        rwa [show u j + (v j - u j) = v j by
          rw [Rat.sub_eq_add_neg, show u j + (v j + -u j) = (u j + -u j) + v j by ac_rfl,
            Rat.add_neg_cancel, Rat.zero_add]] at htri
    have hpowLe : ratPow (1 + u64) (g1 - g0 + 1) ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
      have h1 := ratPow_one_add_u64_le (k := g1 - g0 + 1)
        (Nat.add_le_add_right (Nat.le_trans hszLeP hpM) 1)
      have h2 : (3 / 2) * ((g1 - g0 + 1 : Nat) : Rat) * u64 ≤ 3 * (p : Rat) * u64 := by
        have hm := r_ml (r_mr hcast2p r_u_nn) (r_qnn 3 2 rfl)
        rwa [← Rat.mul_assoc, show (3 / 2) * (2 * (p : Rat) * u64) = 3 * (p : Rat) * u64 by
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_qmul_n 3 2 2 3 rfl]] at hm
      exact r_tr h1 (r_tr (r_al h2) h1sqPu)
    have hUSeNN : 0 ≤ U + sz * e := r_an hU (r_mn r_nn heNN)
    have haccSq1 : f64ValRat acc ≤
        ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e)) + pow2Z (-1054) := by
      have hvNN := rangeSum_nonneg (g0 := g0) (g1 := g1) (fun j _ _ => ratSq_nonneg (v j))
      rw [r_sq_mul]
      exact r_tr hHi (r_add_le (r_tr (r_mr hpowLe hvNN) (r_ml hvSq (ratSq_nonneg _))) h2pe)
    have h4uProd : (1 + 4 * u64) * (1 + (3 / 2) * (p : Rat) * u64) ≤ 1 + 4 * (p : Rat) * u64 := by
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one,
        show 4 * u64 * ((3 / 2) * (p : Rat) * u64) = (6 * u64) * ((p : Rat) * u64) by
          rw [show 4 * u64 * ((3 / 2) * (p : Rat) * u64) =
            (4 * (3 / 2)) * u64 * ((p : Rat) * u64) by ac_rfl, r_nmul_q 4 3 2 6 rfl]]
      have h4le2p : 4 * u64 ≤ 2 * ((p : Rat) * u64) := by
        have h := r_mr (r_ml hpGe2 (r_nle 0 2 rfl)) r_u_nn
        rwa [r_nmul 2 2 4 rfl, Rat.mul_assoc] at h
      have hsum := r_add3 (Rat.le_refl (a := 1 + (3 / 2) * (p : Rat) * u64)) h4le2p
        (r_mr (r_u_mul_le 6 1 2 rfl) hpuNN)
      rw [← Rat.add_assoc]
      rwa [show 1 + (3 / 2) * (p : Rat) * u64 + 2 * ((p : Rat) * u64) +
          (1 / 2) * ((p : Rat) * u64) = 1 + 4 * (p : Rat) * u64 by
        rw [Rat.mul_assoc (3 / 2), Rat.add_assoc 1, Rat.add_assoc 1, ← Rat.add_mul, ← Rat.add_mul,
          r_qadd_n 3 2 2 7 rfl, r_qadd_q 7 2 1 2 4 1 rfl, r_qeq_n 4 1 4 rfl, ← Rat.mul_assoc]]
        at hsum
    constructor
    · have haccSq : f64ValRat acc ≤
          ratSq ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e) + pow2Z (-527)) := by
        rw [h527sq] at haccSq1; rw [r_sq_add]
        refine r_tr haccSq1 (r_ar ?_)
        exact r_le_add_r (r_mn (r_mn (r_nle 0 2 rfl) (r_mn h1pNN hUSeNN))
          (Rat.le_of_lt (pow2Z_pos (-527))))
      have ⟨_, _, hrt⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe
        (r_an (r_mn h1pNN hUSeNN) (Rat.le_of_lt (pow2Z_pos (-527)))) haccSq
      have htail : (1 + 4 * u64) * pow2Z (-527) + 4 * eta64 ≤ pow2Z (-520) := by
        have h1 : (1 + 4 * u64) * pow2Z (-527) ≤ pow2Z (-526) := by
          have ha : 1 + 4 * u64 ≤ 2 := by
            rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr (r_u_mul_le 4 1 2 rfl) (r_qle_n 1 2 1 rfl))
          have hm := r_mr ha (Rat.le_of_lt (pow2Z_pos (-527)))
          rwa [show (2 : Rat) * pow2Z (-527) = pow2Z (-526) by rw [← pow2Z_add_one]; rfl] at hm
        have h3 : 4 * eta64 ≤ pow2Z (-526) := by
          unfold eta64
          exact r_tr (r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -528)) (r_nle 0 4 rfl))
            (by rw [r_p2_mul4_eq]; exact Rat.le_refl)
        have hsum := r_add_le h1 h3
        rw [← r_two_mul, show (2 : Rat) * pow2Z (-526) = pow2Z (-525) by
          rw [← pow2Z_add_one]; rfl] at hsum
        exact r_tr hsum (pow2Z_le_of_le (by decide))
      rw [Rat.mul_add, ← Rat.mul_assoc, Rat.add_assoc] at hrt
      exact r_tr hrt (r_add_le (r_mr h4uProd hUSeNN) htail)
    · intro hBig
      have hxBig : pow2Z (-450) ≤ (1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e) :=
        r_tr hBig (r_one_le_mul (r_le_add_r (by
          rw [Rat.mul_assoc]; exact r_mn (r_qnn 3 2 rfl) hpuNN)) hUSeNN)
      have haccSq : f64ValRat acc ≤
          ratSq ((1 + u64) * ((1 + (3 / 2) * (p : Rat) * u64) * (U + sz * e))) := by
        rw [r_sq_mul]
        have h1 := r_tr haccSq1 (r_al (h1054_le_sq _ hxBig))
        have hid : ∀ x : Rat, x + u64 * x = (1 + u64) * x := fun x => by
          rw [Rat.add_mul, Rat.one_mul]
        rw [hid] at h1
        exact r_tr h1 (r_mr h1sqU (ratSq_nonneg _))
      have ⟨_, _, hrt⟩ := f64Sqrt_le_of_le_ratSq_wide haccF haccNN haccLe
        (r_mn r_1pu_nn (r_mn h1pNN hUSeNN)) haccSq
      have h4eLe : 4 * eta64 ≤ (1 / 2) * (p : Rat) * u64 * (U + sz * e) := by
        have h4 : 4 * eta64 ≤ pow2Z (-503) := by
          unfold eta64
          exact r_tr (r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -505)) (r_nle 0 4 rfl))
            (by rw [r_p2_mul4_eq]; exact Rat.le_refl)
        have h2 := r_mr hBig r_u_nn
        rw [show pow2Z (-450) * u64 = pow2Z (-503) by unfold u64; rw [← pow2Z_add]; rfl,
          Rat.mul_comm (U + sz * e)] at h2
        have h3 := r_one_le_mul h2leP (r_mn r_u_nn hUSeNN)
        rw [show (1 / 2) * (p : Rat) * (u64 * (U + sz * e)) =
          (1 / 2) * (p : Rat) * u64 * (U + sz * e) by ac_rfl] at h3
        exact r_tr h4 (r_tr h2 h3)
      have hprod : (1 + 4 * u64) * (1 + u64) * (1 + (3 / 2) * (p : Rat) * u64) ≤
          1 + (11 / 2) * (p : Rat) * u64 := by
        have h1 : (1 + 4 * u64) * (1 + u64) ≤ 1 + 6 * u64 := by
          rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one]
          have ha := r_le_one_mul (r_tr (r_u_mul_le 4 1 2 rfl) (r_qle_n 1 2 1 rfl)) r_u_nn
          have hsum := r_al (c := 1 + u64) (r_al (c := 4 * u64) ha)
          rwa [show 1 + u64 + (4 * u64 + u64) = 1 + 6 * u64 by
            rw [← r_nadd 5 1 6 rfl, ← r_nadd 4 1 5 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
            ac_rfl] at hsum
        refine r_tr (r_mr h1 h1pNN) ?_
        rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (6 * u64), Rat.mul_one,
          show 6 * u64 * ((3 / 2) * (p : Rat) * u64) = (9 * u64) * ((p : Rat) * u64) by
            rw [show 6 * u64 * ((3 / 2) * (p : Rat) * u64) =
              (6 * (3 / 2)) * u64 * ((p : Rat) * u64) by ac_rfl, r_nmul_q 6 3 2 9 rfl]]
        have h6 : 6 * u64 ≤ 3 * ((p : Rat) * u64) := by
          have h := r_mr (r_ml hpGe2 (r_nle 0 3 rfl)) r_u_nn
          rwa [r_nmul 3 2 6 rfl, Rat.mul_assoc] at h
        have hsum := r_add3 (Rat.le_refl (a := 1 + (3 / 2) * (p : Rat) * u64)) h6
          (r_le_one_mul (r_tr (r_u_mul_le 9 1 2 rfl) (r_qle_n 1 2 1 rfl)) hpuNN)
        rw [← Rat.add_assoc]
        have hid : ∀ x : Rat, 1 + (3 / 2) * x + 3 * x + x = 1 + (11 / 2) * x := fun x => by
          rw [Rat.add_assoc 1, Rat.add_assoc 1, ← Rat.add_mul, r_qadd_n 3 2 3 9 rfl,
            show (9 / 2) * x + x = (9 / 2 + 1) * x by rw [Rat.add_mul, Rat.one_mul],
            r_qadd_n 9 2 1 11 rfl]
        rw [Rat.mul_assoc (3 / 2), hid, ← Rat.mul_assoc (3 / 2), ← Rat.mul_assoc (11 / 2)] at hsum
        exact hsum
      rw [← Rat.mul_assoc (1 + 4 * u64), ← Rat.mul_assoc ((1 + 4 * u64) * (1 + u64))] at hrt
      have hsum := r_tr hrt (r_add_le (r_mr hprod hUSeNN) h4eLe)
      rwa [show (1 + (11 / 2) * (p : Rat) * u64) * (U + sz * e) +
          (1 / 2) * (p : Rat) * u64 * (U + sz * e) = (1 + 6 * (p : Rat) * u64) * (U + sz * e) by
        rw [← Rat.add_mul, Rat.add_assoc 1, Rat.mul_assoc (11 / 2), Rat.mul_assoc (1 / 2),
          ← Rat.add_mul, r_qadd_q 11 2 1 2 6 1 rfl, r_qeq_n 6 1 6 rfl, ← Rat.mul_assoc]] at hsum
  · intro L hL hlSq
    have hpowGe : 1 - 2 * (p : Rat) * u64 ≤ ratPow (1 - u64) (g1 - g0 + 1) :=
      r_tr (r_sub_le Rat.le_refl (r_mr hcast2p r_u_nn)) (ratPow_one_sub_u64_ge (g1 - g0 + 1))
    have h2pu : 2 * (p : Rat) * u64 ≤ 1 / 4 := by
      have hm := r_ml hpu18 (r_nle 0 2 rfl)
      rwa [← Rat.mul_assoc, show (2 : Rat) * (1 / 8) = 1 / 4 by
        rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_one, ← Rat.div_def]
        exact r_qeq_q 2 8 1 4 rfl] at hm
    have hdenPos : 0 < 1 - 2 * (p : Rat) * u64 := r_sub_pos (r_le_lt h2pu (r_qlt_n 1 4 1 rfl))
    have hinvLe : 1 / (1 - 2 * (p : Rat) * u64) ≤ ratSq (1 + (3 / 2) * (p : Rat) * u64) := by
      have h1 : 1 / (1 - 2 * (p : Rat) * u64) ≤ 1 + 3 * (p : Rat) * u64 := by
        rw [rat_div_le_iff hdenPos]
        have h6 : 0 ≤ (p : Rat) * u64 * (1 - 6 * (p : Rat) * u64) :=
          r_mn hpuNN (r_sub_nn (by
            have hm := r_ml hpu18 (r_nle 0 6 rfl)
            rw [← Rat.mul_assoc] at hm
            exact r_tr hm (by
              rw [show (6 : Rat) * (1 / 8) = 6 / 8 by
                rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_one, ← Rat.div_def]]
              exact r_qle_n 6 8 1 rfl)))
        have hid : (1 + 3 * (p : Rat) * u64) * (1 - 2 * (p : Rat) * u64) =
            1 + (p : Rat) * u64 * (1 - 6 * (p : Rat) * u64) := by
          have hx : ∀ x : Rat, (1 + 3 * x) * (1 - 2 * x) = 1 + x * (1 - 6 * x) := fun x => by
            rw [r_mul_sub, r_mul_sub, Rat.add_mul, Rat.add_mul]
            simp only [Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_add]
            rw [show 3 * x * (2 * x) = x * (6 * x) by rw [← r_nmul 3 2 6 rfl]; ac_rfl,
              show 1 + 3 * x + (-(2 * x) + -(x * (6 * x))) =
                1 + (3 * x + -(2 * x)) + -(x * (6 * x)) by ac_rfl,
              show 3 * x + -(2 * x) = x by
                rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul,
                  show 2 * x + x + -(2 * x) = (2 * x + -(2 * x)) + x by ac_rfl,
                  Rat.add_neg_cancel, Rat.zero_add],
              Rat.add_assoc]
          rw [Rat.mul_assoc 3, Rat.mul_assoc 2, Rat.mul_assoc 6]; exact hx ((p : Rat) * u64)
        rw [hid]; exact r_le_add_r h6
      exact r_tr h1 h1sqPu
    have hrtLt950 : (f64ValRat (f64Sqrt acc)).abs < pow2Z 950 := by
      rw [rat_abs_of_nn hrNN]
      have h1 : (1 + 4 * u64) * pow2Z 510 ≤ 2 * pow2Z 510 :=
        r_mr (by rw [← r_nadd 1 1 2 rfl]
                 exact r_al (r_tr (r_u_mul_le 4 1 2 rfl) (r_qle_n 1 2 1 rfl)))
          (Rat.le_of_lt (pow2Z_pos 510))
      have h2 : 4 * eta64 ≤ pow2Z 510 := by
        unfold eta64
        exact r_tr (r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ 508)) (r_nle 0 4 rfl))
          (by rw [r_p2_mul4_eq]; exact Rat.le_refl)
      have h3 : 2 * pow2Z 510 + pow2Z 510 ≤ pow2Z 512 := by
        rw [show 2 * pow2Z 510 + pow2Z 510 = 3 * pow2Z 510 by
          rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul],
          show pow2Z 512 = 4 * pow2Z 510 by rw [r_p2_mul4_eq]; rfl]
        exact r_mr (r_nle 3 4 rfl) (Rat.le_of_lt (pow2Z_pos 510))
      exact r_le_lt (r_tr hrBd510 (r_tr (r_add_le h1 h2) h3))
        (pow2Z_lt_of_lt_z (by decide : (512 : Int) < 950))
    have ⟨hupFin, hupLe⟩ := f64ValRat_nextUp_le hrFin hrtLt950
    have ⟨_, _, hupSq⟩ := sqrt_bracket_rat haccF haccNN hrFin
    have hupNN : 0 ≤ f64ValRat (f64NextUp (f64Sqrt acc)) :=
      r_tr hrNN (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
    rw [rat_abs_of_nn hrNN] at hupLe
    have hupLe' : f64ValRat (f64NextUp (f64Sqrt acc)) ≤ (1 + 2 * u64) * r + 2 * eta64 := by
      rwa [show r + 2 * u64 * r = (1 + 2 * u64) * r by rw [Rat.add_mul, Rat.one_mul]] at hupLe
    have hsumV_le1 : rangeSum g0 g1 (fun j => ratSq (v j)) ≤
        ratSq (1 + (3 / 2) * (p : Rat) * u64) *
          (ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054)) := by
      have h1 : (1 - 2 * (p : Rat) * u64) * rangeSum g0 g1 (fun j => ratSq (v j)) ≤
          ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) := by
        have hvNN := rangeSum_nonneg (g0 := g0) (g1 := g1) (fun j _ _ => ratSq_nonneg (v j))
        have he1 : ((g1 - g0 : Nat) : Rat) * eta64 ≤ pow2Z (-1054) := by
          rw [show ((g1 - g0 : Nat) : Rat) * (2 * eta64) =
            2 * (((g1 - g0 : Nat) : Rat) * eta64) by ac_rfl] at h2pe
          exact r_tr (r_one_le_mul (r_nle 1 2 rfl) (r_mn r_nn r_e_nn)) h2pe
        have hstep := r_le_add_comm_of_sub (r_tr (r_sub_le (r_mr hpowGe hvNN) Rat.le_refl)
          (r_tr hLo (hupSq hupFin)))
        rw [Rat.add_comm] at hstep
        exact r_tr hstep (r_al he1)
      have hm1 := r_ml h1 (rat_div_nonneg (r_nle 0 1 rfl) hdenPos)
      rw [r_one_div_mul_cancel (Rat.ne_of_gt hdenPos)] at hm1
      exact r_tr hm1 (r_mr hinvLe (r_an (ratSq_nonneg _) (Rat.le_of_lt (pow2Z_pos (-1054)))))
    have hcoeff1 : (1 + (3 / 2) * (p : Rat) * u64) * (1 + 2 * u64) ≤ 1 + 4 * (p : Rat) * u64 := by
      rw [Rat.mul_add (1 + (3 / 2) * (p : Rat) * u64), Rat.mul_one, Rat.add_mul (1 : Rat),
        Rat.one_mul, show (3 / 2) * (p : Rat) * u64 * (2 * u64) = (3 * u64) * ((p : Rat) * u64) by
          rw [show (3 / 2) * (p : Rat) * u64 * (2 * u64) =
            ((3 / 2) * 2) * u64 * ((p : Rat) * u64) by ac_rfl, r_qmul_n 3 2 2 3 rfl]]
      have h2le : 2 * u64 ≤ (p : Rat) * u64 := r_mr hpGe2 r_u_nn
      have hsum := r_add3 (Rat.le_refl (a := 1 + (3 / 2) * (p : Rat) * u64)) h2le
        (r_le_one_mul (r_tr (r_u_mul_le 3 1 2 rfl) (r_qle_n 1 2 1 rfl)) hpuNN)
      rw [← Rat.add_assoc]
      have hid : ∀ x : Rat, 1 + (3 / 2) * x + x + x = 1 + (7 / 2) * x := fun x => by
        rw [Rat.add_assoc 1, Rat.add_assoc 1,
          show (3 / 2) * x + x = (3 / 2 + 1) * x by rw [Rat.add_mul, Rat.one_mul],
          r_qadd_n 3 2 1 5 rfl,
          show (5 / 2) * x + x = (5 / 2 + 1) * x by rw [Rat.add_mul, Rat.one_mul],
          r_qadd_n 5 2 1 7 rfl]
      rw [Rat.mul_assoc (3 / 2), hid, ← Rat.mul_assoc (3 / 2), ← Rat.mul_assoc (7 / 2)] at hsum
      exact r_tr hsum (r_al (by
        rw [Rat.mul_assoc (7 / 2), Rat.mul_assoc 4]; exact r_mr (r_qle_n 7 2 4 rfl) hpuNN))
    have hMink : ∀ V : Rat, 0 ≤ V → rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V →
        L ≤ V + sz * e := fun V hVnn hvSq => by
      have huSq := rat_minkowski_rangeSum hg01 hg1p hVnn (r_mn r_nn heNN) hvSq hszSqE
        fun j _ _ => by
          have htri := rat_abs_add_le (v j) (-(v j - u j))
          rwa [show v j + -(v j - u j) = u j by
            simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [show v j + (-v j + u j) = (v j + -v j) + u j by ac_rfl,
              Rat.add_neg_cancel, Rat.zero_add], rat_abs_neg] at htri
      exact rat_le_of_sq_le hL (r_an hVnn (r_mn r_nn heNN)) (r_tr hlSq huSq)
    constructor
    · let V := (1 + (3 / 2) * (p : Rat) * u64) *
        (f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527))
      have hVnn : 0 ≤ V := r_mn h1pNN (r_an hupNN (Rat.le_of_lt (pow2Z_pos (-527))))
      have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V := by
        have h1 : ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) ≤
            ratSq (f64ValRat (f64NextUp (f64Sqrt acc)) + pow2Z (-527)) := by
          rw [h527sq, r_sq_add]
          exact r_ar (r_le_add_r (r_mn (r_mn (r_nle 0 2 rfl) hupNN)
            (Rat.le_of_lt (pow2Z_pos (-527)))))
        rw [r_sq_mul]; exact r_tr hsumV_le1 (r_ml h1 (ratSq_nonneg _))
      have hVbd : V ≤ (1 + 4 * (p : Rat) * u64) * r + pow2Z (-520) := by
        have h1 := r_ml (by
          have h := r_ar (c := pow2Z (-527)) hupLe'; rwa [Rat.add_assoc] at h) h1pNN
        have h3 : (1 + (3 / 2) * (p : Rat) * u64) * (2 * eta64 + pow2Z (-527)) ≤ pow2Z (-520) := by
          have hb : 2 * eta64 ≤ pow2Z (-527) := by
            unfold eta64
            have hm := r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -528)) (r_nle 0 2 rfl)
            rwa [show (2 : Rat) * pow2Z (-528) = pow2Z (-527) by rw [← pow2Z_add_one]; rfl] at hm
          have hc := rat_mul_le_mul_nn h1pNN
            (r_an (r_mn (r_nle 0 2 rfl) r_e_nn) (Rat.le_of_lt (pow2Z_pos (-527))))
            h1pLe2 (r_tr (r_ar hb) (by rw [← r_two_mul]; exact Rat.le_refl))
          rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl, r_p2_mul4_eq] at hc
          exact r_tr hc (pow2Z_le_of_le (by decide))
        refine r_tr h1 ?_
        rw [Rat.mul_add, ← Rat.mul_assoc]
        exact r_add_le (r_mr hcoeff1 hrNN) h3
      have hLle := r_tr (hMink V hVnn hvSq) (r_ar hVbd)
      rwa [show (1 + 4 * (p : Rat) * u64) * r + pow2Z (-520) + sz * e =
        (1 + 4 * (p : Rat) * u64) * r + sz * e + pow2Z (-520) by ac_rfl] at hLle
    · intro hBig
      have hupBig : pow2Z (-450) ≤ f64ValRat (f64NextUp (f64Sqrt acc)) :=
        r_tr hBig (Rat.le_of_lt (f64ValRat_lt_nextUp hrFin hupFin))
      let V := (1 + (3 / 2) * (p : Rat) * u64) * ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc)))
      have hVnn : 0 ≤ V := r_mn h1pNN (r_mn r_1pu_nn hupNN)
      have hvSq : rangeSum g0 g1 (fun j => ratSq (v j)) ≤ ratSq V := by
        have h1 : ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) + pow2Z (-1054) ≤
            ratSq ((1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc))) := by
          rw [r_sq_mul]
          have ha := r_al (c := ratSq (f64ValRat (f64NextUp (f64Sqrt acc)))) (h1054_le_sq _ hupBig)
          rw [show ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) +
              u64 * ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) =
            (1 + u64) * ratSq (f64ValRat (f64NextUp (f64Sqrt acc))) by
            rw [Rat.add_mul, Rat.one_mul]] at ha
          exact r_tr ha (r_mr h1sqU (ratSq_nonneg _))
        rw [r_sq_mul]; exact r_tr hsumV_le1 (r_ml h1 (ratSq_nonneg _))
      have hVbd : V ≤ (1 + 6 * (p : Rat) * u64) * r := by
        have h1 := r_ml hupLe' (r_mn h1pNN r_1pu_nn)
        rw [Rat.mul_add ((1 + (3 / 2) * (p : Rat) * u64) * (1 + u64)),
          ← Rat.mul_assoc ((1 + (3 / 2) * (p : Rat) * u64) * (1 + u64)),
          show (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) * f64ValRat (f64NextUp (f64Sqrt acc)) =
            V by dsimp only [V]; ac_rfl] at h1
        have hprod : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) * (1 + 2 * u64) ≤
            1 + (11 / 2) * (p : Rat) * u64 := by
          have ha : (1 + u64) * (1 + 2 * u64) ≤ 1 + 4 * u64 := by
            rw [Rat.mul_add (1 + u64), Rat.mul_one, Rat.add_mul (1 : Rat), Rat.one_mul,
              show u64 * (2 * u64) = (2 * u64) * u64 by ac_rfl]
            have h := r_al (c := 1 + u64) (r_al (c := 2 * u64)
              (r_le_one_mul (r_tr (r_u_mul_le 2 1 2 rfl) (r_qle_n 1 2 1 rfl)) r_u_nn))
            rwa [show 1 + u64 + (2 * u64 + u64) = 1 + 4 * u64 by
              rw [← r_nadd 3 1 4 rfl, ← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
              ac_rfl] at h
          rw [Rat.mul_assoc (1 + (3 / 2) * (p : Rat) * u64)]
          refine r_tr (r_ml ha h1pNN) ?_
          rw [Rat.mul_add (1 + (3 / 2) * (p : Rat) * u64), Rat.mul_one, Rat.add_mul (1 : Rat),
            Rat.one_mul, show (3 / 2) * (p : Rat) * u64 * (4 * u64) = (6 * u64) * ((p : Rat) * u64)
              by rw [show (3 / 2) * (p : Rat) * u64 * (4 * u64) =
                ((3 / 2) * 4) * u64 * ((p : Rat) * u64) by ac_rfl, r_qmul_n 3 2 4 6 rfl]]
          have hb : 4 * u64 ≤ 2 * ((p : Rat) * u64) := by
            have h := r_mr (r_ml hpGe2 (r_nle 0 2 rfl)) r_u_nn
            rwa [r_nmul 2 2 4 rfl, Rat.mul_assoc] at h
          have hsum := r_add3 (Rat.le_refl (a := 1 + (3 / 2) * (p : Rat) * u64)) hb
            (r_le_one_mul (r_tr (r_u_mul_le 6 1 2 rfl) (r_qle_n 1 2 1 rfl)) hpuNN)
          rw [← Rat.add_assoc]
          have hid : ∀ x : Rat, 1 + (3 / 2) * x + 2 * x + x = 1 + (9 / 2) * x := fun x => by
            rw [Rat.add_assoc 1, Rat.add_assoc 1, ← Rat.add_mul, r_qadd_n 3 2 2 7 rfl,
              show (7 / 2) * x + x = (7 / 2 + 1) * x by rw [Rat.add_mul, Rat.one_mul],
              r_qadd_n 7 2 1 9 rfl]
          rw [Rat.mul_assoc (3 / 2), hid, ← Rat.mul_assoc (3 / 2), ← Rat.mul_assoc (9 / 2)] at hsum
          exact r_tr hsum (r_al (by
            rw [Rat.mul_assoc (9 / 2), Rat.mul_assoc (11 / 2)]
            exact r_mr (r_qle 9 2 11 2 rfl) hpuNN))
        have h2e : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) * (2 * eta64) ≤
            (1 / 2) * (p : Rat) * u64 * r := by
          have ha : (1 + (3 / 2) * (p : Rat) * u64) * (1 + u64) ≤ 4 := by
            have h := rat_mul_le_mul_nn h1pNN r_1pu_nn h1pLe2 r_1pu_le2
            rwa [r_nmul 2 2 4 rfl] at h
          have hb : 4 * (2 * eta64) ≤ pow2Z (-503) := by
            rw [← Rat.mul_assoc, r_nmul 4 2 8 rfl]; unfold eta64
            exact r_tr (r_ml (pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -506)) (r_nle 0 8 rfl))
              (by rw [r_p2_mul8_eq]; exact Rat.le_refl)
          have hc : pow2Z (-503) ≤ u64 * r := by
            have h2' := r_mr hBig r_u_nn
            rwa [show pow2Z (-450) * u64 = pow2Z (-503) by unfold u64; rw [← pow2Z_add]; rfl,
              Rat.mul_comm r] at h2'
          have hd := r_one_le_mul h2leP (r_mn r_u_nn hrNN)
          rw [show (1 / 2) * (p : Rat) * (u64 * r) = (1 / 2) * (p : Rat) * u64 * r by ac_rfl] at hd
          exact r_tr (r_mr ha (r_mn (r_nle 0 2 rfl) r_e_nn)) (r_tr hb (r_tr hc hd))
        have hsum := r_tr h1 (r_add_le (r_mr hprod hrNN) h2e)
        rwa [show (1 + (11 / 2) * (p : Rat) * u64) * r + (1 / 2) * (p : Rat) * u64 * r =
          (1 + 6 * (p : Rat) * u64) * r by
          rw [← Rat.add_mul, Rat.add_assoc 1, Rat.mul_assoc (11 / 2), Rat.mul_assoc (1 / 2),
            ← Rat.add_mul, r_qadd_q 11 2 1 2 6 1 rfl, r_qeq_n 6 1 6 rfl, ← Rat.mul_assoc]] at hsum
      exact r_tr (hMink V hVnn hvSq) (r_ar hVbd)

/-- Midpoint rounding bound for `tm = 0.5 * (lo + hi)` when `0 ≤ lo ≤ hi ≤ pow2Z 480`. -/
public theorem sgl_midpoint_err {lo hi : BitVec 64}
    (hloF : f64IsFinite lo = true) (hhiF : f64IsFinite hi = true)
    (hloNN : 0 ≤ f64ValRat lo) (hle : f64ValRat lo ≤ f64ValRat hi)
    (hhiBd : f64ValRat hi ≤ pow2Z 480) :
    let sum := f64Add lo hi
    let tm := f64Mul 0x3FE0000000000000#64 sum
    (UnpackedFloat.add .binary64 (unpackFloat .d lo) (unpackFloat .d hi)).isNaN = false ∧
    f64IsFinite sum = true ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d 0x3FE0000000000000#64)
      (unpackFloat .d sum)).isNaN = false ∧
    f64IsFinite tm = true ∧ 0 ≤ f64ValRat tm ∧
    (f64ValRat tm - (f64ValRat lo + f64ValRat hi) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat hi + eta64 ∧
    (pow2Z (-398) ≤ f64ValRat hi → pow2Z (-400) ≤ f64ValRat tm) := by
  intro sum tm
  have hhiNN : 0 ≤ f64ValRat hi := r_tr hloNN hle
  have hsumNN : 0 ≤ f64ValRat lo + f64ValRat hi := r_an hloNN hhiNN
  have hsumLe2hi : f64ValRat lo + f64ValRat hi ≤ 2 * f64ValRat hi := by
    rw [r_two_mul]; exact r_ar hle
  have ⟨hsumNNan, hsumNO⟩ := fadd_nearestOrOverflow hloF hhiF
  have hsumF : f64IsFinite sum = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsumNO ?_
    rw [rat_abs_of_nn hsumNN]
    exact pow2Z_le_lt_maxFinP_z
      (r_tr hsumLe2hi (pow2Z_two_mul_le_z hhiBd (c := 481) (by decide))) (by decide)
  have hsumRel := fadd_exact_subnormal_relErr hloF hhiF hsumF
  rw [rat_abs_of_nn hsumNN, rat_abs_le_iff] at hsumRel
  have hsumValNN : 0 ≤ f64ValRat sum := by
    have h := r_ar (c := f64ValRat lo + f64ValRat hi) hsumRel.1
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
      show -(u64 * (f64ValRat lo + f64ValRat hi)) + (f64ValRat lo + f64ValRat hi) =
        (1 - u64) * (f64ValRat lo + f64ValRat hi) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.add_comm]] at h
    exact r_tr (r_mn r_1mu_nn hsumNN) h
  have hsumLe1pu : f64ValRat sum ≤ (1 + u64) * (f64ValRat lo + f64ValRat hi) := by
    have h := r_le_add_comm_of_sub hsumRel.2
    rwa [show f64ValRat lo + f64ValRat hi + u64 * (f64ValRat lo + f64ValRat hi) =
      (1 + u64) * (f64ValRat lo + f64ValRat hi) by rw [Rat.add_mul, Rat.one_mul]] at h
  have hsumLe482 : f64ValRat sum ≤ pow2Z 482 := by
    have h1 := rat_mul_le_mul_nn r_1pu_nn hsumNN r_1pu_le2
      (r_tr hsumLe2hi (r_ml hhiBd (r_nle 0 2 rfl)))
    rw [← Rat.mul_assoc, r_nmul 2 2 4 rfl, r_p2_mul4_eq] at h1
    exact r_tr hsumLe1pu h1
  have ⟨htmNNan, htmNO⟩ := fmul_nearestOrOverflow f64IsFinite_half hsumF
  have htmF : f64IsFinite tm = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt htmNO ?_
    rw [f64ValRat_half, rat_abs_of_nn (r_mn (r_qnn 1 2 rfl) hsumValNN)]
    exact pow2Z_le_lt_maxFinP_z
      (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hsumValNN) hsumLe482) (by decide)
  have htmMix := fmul_mixedRnErr f64IsFinite_half hsumF htmF
  unfold MixedRnErr at htmMix
  rw [f64ValRat_half, rat_abs_of_nn (r_mn (r_qnn 1 2 rfl) hsumValNN)] at htmMix
  have htmNN : 0 ≤ f64ValRat tm := by
    have h0le := (fmul_isNearestF64 f64IsFinite_half hsumF htmF).2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, f64ValRat_half] at h0le
    exact r_f64_nn_of_nearest (r_mn (r_qnn 1 2 rfl) hsumValNN) h0le
  have herr : (f64ValRat tm - (f64ValRat lo + f64ValRat hi) / 2).abs ≤
      (2 + u64) * u64 * f64ValRat hi + eta64 := by
    have htri := rat_abs_add_le (f64ValRat tm - (1 / 2) * f64ValRat sum)
      ((1 / 2) * (f64ValRat sum - (f64ValRat lo + f64ValRat hi)))
    rw [show f64ValRat tm - (1 / 2) * f64ValRat sum +
          (1 / 2) * (f64ValRat sum - (f64ValRat lo + f64ValRat hi)) =
        f64ValRat tm - (f64ValRat lo + f64ValRat hi) / 2 by
        rw [r_mul_sub, show (1 / 2) * (f64ValRat lo + f64ValRat hi) =
          (f64ValRat lo + f64ValRat hi) / 2 by rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl]
        simp only [Rat.sub_eq_add_neg]
        rw [show f64ValRat tm + -((1 / 2) * f64ValRat sum) +
            ((1 / 2) * f64ValRat sum + -((f64ValRat lo + f64ValRat hi) / 2)) =
          (-((1 / 2) * f64ValRat sum) + (1 / 2) * f64ValRat sum) +
            (f64ValRat tm + -((f64ValRat lo + f64ValRat hi) / 2)) by ac_rfl,
          Rat.neg_add_cancel, Rat.zero_add],
      rat_abs_mul, rat_abs_of_nn (r_qnn 1 2 rfl)] at htri
    have h1 : (1 / 2) * f64ValRat sum ≤ (1 + u64) * f64ValRat hi := by
      have hm := r_ml (r_tr hsumLe1pu (r_ml hsumLe2hi r_1pu_nn)) (r_qnn 1 2 rfl)
      rwa [show (1 / 2) * ((1 + u64) * (2 * f64ValRat hi)) = (1 + u64) * f64ValRat hi by
        rw [show (1 / 2) * ((1 + u64) * (2 * f64ValRat hi)) =
          ((1 / 2) * 2) * ((1 + u64) * f64ValRat hi) by ac_rfl, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]]
        at hm
    have h2 : (1 / 2) * (f64ValRat sum - (f64ValRat lo + f64ValRat hi)).abs ≤
        u64 * f64ValRat hi := by
      have ha := r_ml (rat_abs_le_iff.mpr hsumRel) (r_qnn 1 2 rfl)
      have hb := r_ml (r_ml hsumLe2hi r_u_nn) (r_qnn 1 2 rfl)
      rw [show (1 / 2) * (u64 * (2 * f64ValRat hi)) = u64 * f64ValRat hi by
        rw [show (1 / 2) * (u64 * (2 * f64ValRat hi)) = ((1 / 2) * 2) * (u64 * f64ValRat hi) by
          ac_rfl, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]] at hb
      exact r_tr ha hb
    have h3 := r_tr htmMix (r_ar (r_ml h1 r_u_nn))
    have htot := r_tr htri (r_add_le h3 h2)
    rwa [show u64 * ((1 + u64) * f64ValRat hi) + eta64 + u64 * f64ValRat hi =
      (2 + u64) * u64 * f64ValRat hi + eta64 by
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add u64, Rat.add_mul (2 : Rat),
        Rat.add_mul, r_two_mul, Rat.add_mul]; ac_rfl] at htot
  refine ⟨hsumNNan, hsumF, htmNNan, htmF, htmNN, herr, fun hge => ?_⟩
  have hmidGe : pow2Z (-399) ≤ (f64ValRat lo + f64ValRat hi) / 2 := by
    have h1 := r_ml (r_tr hge (r_le_add_l hloNN)) (r_qnn 1 2 rfl)
    rw [show (1 / 2) * (f64ValRat lo + f64ValRat hi) = (f64ValRat lo + f64ValRat hi) / 2 by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl] at h1
    have h2 : pow2Z (-399) = (1 / 2) * pow2Z (-398) := by
      rw [show pow2Z (-398) = 2 * pow2Z (-399) by rw [← pow2Z_add_one]; rfl,
        ← Rat.mul_assoc, r_qmul_n 1 2 2 1 rfl, Rat.one_mul]
    rw [h2]; exact h1
  have h2u : (2 + u64) * u64 ≤ 1 / 8 := by
    have h1 : 2 + u64 ≤ 3 := by
      rw [← r_nadd 2 1 3 rfl]; exact r_al (r_tr u64_le_half_z (r_qle_n 1 2 1 rfl))
    exact r_tr (r_mr h1 r_u_nn) (r_u_mul_le 3 1 8 rfl)
  have heta : eta64 ≤ (1 / 4) * pow2Z (-400) := by
    unfold eta64
    have h1 := pow2Z_le_of_le (by decide : (-1075 : Int) ≤ -402)
    have h400 : (1 / 4) * pow2Z (-400) = pow2Z (-402) := by
      rw [show pow2Z (-400) = 4 * pow2Z (-402) by rw [r_p2_mul4_eq]; rfl,
        ← Rat.mul_assoc, r_qmul_n 1 4 4 1 rfl, Rat.one_mul]
    rw [h400]; exact h1
  have hsub := r_ar (c := (f64ValRat lo + f64ValRat hi) / 2) (rat_abs_le_iff.mp herr).1
  rw [Rat.sub_eq_add_neg (f64ValRat tm), Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hsub
  have hlow : (3 / 8) * f64ValRat hi - eta64 ≤
      -((2 + u64) * u64 * f64ValRat hi + eta64) + (f64ValRat lo + f64ValRat hi) / 2 := by
    have h1 : (1 / 2) * f64ValRat hi ≤ (f64ValRat lo + f64ValRat hi) / 2 := by
      have h := r_ml (r_le_add_l (b := f64ValRat hi) hloNN) (r_qnn 1 2 rfl)
      rwa [show (1 / 2) * (f64ValRat lo + f64ValRat hi) = (f64ValRat lo + f64ValRat hi) / 2 by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl] at h
    have h2 := r_sub_le h1 (r_ar (c := eta64) (r_mr h2u hhiNN))
    rw [Rat.sub_eq_add_neg ((f64ValRat lo + f64ValRat hi) / 2),
      Rat.add_comm ((f64ValRat lo + f64ValRat hi) / 2)] at h2
    rwa [show (1 / 2) * f64ValRat hi - ((1 / 8) * f64ValRat hi + eta64) =
      (3 / 8) * f64ValRat hi - eta64 by
      rw [show (1 / 2 : Rat) * f64ValRat hi = (1 / 8) * f64ValRat hi + (3 / 8) * f64ValRat hi by
        rw [← Rat.add_mul, r_qadd_q 1 8 3 8 1 2 rfl]]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show (1 / 8) * f64ValRat hi + (3 / 8) * f64ValRat hi +
          (-((1 / 8) * f64ValRat hi) + -eta64) =
        ((1 / 8) * f64ValRat hi + -((1 / 8) * f64ValRat hi)) + ((3 / 8) * f64ValRat hi + -eta64)
        by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]] at h2
  have h38 : pow2Z (-400) ≤ (3 / 8) * f64ValRat hi - eta64 := by
    have h1 := r_sub_le (r_ml hge (r_qnn 3 8 rfl)) heta
    rw [show pow2Z (-398) = 4 * pow2Z (-400) by rw [r_p2_mul4_eq]; rfl, ← Rat.mul_assoc,
      show (3 / 8 : Rat) * 4 = 3 / 2 by
        rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (8 : Rat)⁻¹, ← Rat.mul_assoc, ← Rat.div_def,
          r_nmul 3 4 12 rfl]; exact r_qeq_q 12 8 3 2 rfl,
      show (3 / 2) * pow2Z (-400) - (1 / 4) * pow2Z (-400) = (5 / 4) * pow2Z (-400) by
        rw [show (3 / 2 : Rat) * pow2Z (-400) = (5 / 4) * pow2Z (-400) + (1 / 4) * pow2Z (-400) by
          rw [← Rat.add_mul, r_qadd_q 5 4 1 4 3 2 rfl],
          Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]] at h1
    exact r_tr (r_one_le_mul (by rw [← r_qeq_n 4 4 1 rfl]; exact r_qle 4 4 5 4 rfl)
      (Rat.le_of_lt (pow2Z_pos (-400)))) h1
  exact r_tr h38 (r_tr hlow hsub)

/-! ## 2. Soft-Threshold Bound, `T0_sgl` Envelope, & Opaque Rational Bisection Witnesses -/

public theorem ratSoftAsym_abs_le {lp ln c : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln c).abs ≤ c.abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < c
  · simp only [h1, ↓reduceIte]
    rw [rat_abs_of_nn (r_sub_nn (Rat.le_of_lt h1)), rat_abs_of_nn (r_tr hlp (Rat.le_of_lt h1))]
    exact r_sub_le_self hlp
  · by_cases h2 : c < -ln
    · simp only [h1, h2, ↓reduceIte]
      have hcl0 : c + ln ≤ 0 := by
        have h := r_ar (c := ln) (Rat.le_of_lt h2); rwa [Rat.neg_add_cancel] at h
      rw [r_abs_np hcl0, r_abs_np (r_tr (Rat.le_of_lt h2) (r_neg_nonpos hln))]
      exact Rat.neg_le_neg (r_le_add_r hln)
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]; exact rat_abs_nonneg c

public theorem sgl_ε_elit_le_blk {P : UnifiedProb} (R : Tier2BlockRegime P) :
    R.ε_elit ≤ R.ε_blk := by
  unfold Tier2BlockRegime.ε_blk Tier2BlockRegime.ε_sgl
  have h1a : 0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel :=
    r_an (r_an (r_an (r_mn (r_mn (r_nle 0 6 rfl) r_u_nn) (Rat.le_of_lt R.T0_sgl_pos))
      (r_mn (r_nle 0 4 rfl) r_e_nn)) (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
      (r_mn (r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos)) R.γ_sgl_rel_nonneg)
  have h1 := r_mn (rat_div_nonneg R.M_z_nonneg R.hwMinPos) h1a
  have h2 := r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have h3 := rat_div_nonneg (r_an R.δ_z_nonneg (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn)
    (r_an R.M_z_nonneg R.δ_z_nonneg))) R.hρMinPos
  rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
  exact r_le_add_r (r_an h1 (r_an h2 (r_an h3 (Rat.le_of_lt (pow2Z_pos (-330))))))

/-- Exact `sglProxNormSq g Lg β R.T0_sgl ≤ ratSq R.T0_sgl` for any `0 ≤ Lg ≤ R.L_max` and
box-feasible `β` with `∀ c, |β c| ≤ R.M_β`. -/
public theorem sgl_T0_top_ok {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {Lg : Rat} (hLgNN : 0 ≤ Lg) (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} (hBox : P.BoxFeas β) (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β) :
    (∀ j : Fin P.p, (Lg * β j + P.corr β j).abs ≤ R.M_z) ∧
    (∀ j : Fin P.p, (P.sglProxInfCoord Lg β j).abs ≤ R.M_z / R.ρMin + R.M_β) ∧
    P.sglProxNormSq gF Lg β R.T0_sgl ≤ ratSq R.T0_sgl := by
  have hzBd : ∀ j : Fin P.p, (Lg * β j + P.corr β j).abs ≤ R.M_z := fun j => by
    have htri := rat_abs_add_le (Lg * β j) (P.corr β j)
    rw [rat_abs_mul, rat_abs_of_nn hLgNN] at htri
    exact r_tr htri (r_add_le (rat_mul_le_mul_nn hLgNN (rat_abs_nonneg _) hLgLe (hβBd j))
      (P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j))
  have hinfBd : ∀ j : Fin P.p,
      (P.sglProxInfCoord Lg β j).abs ≤ R.M_z / R.ρMin + R.M_β := fun j => by
    unfold UnifiedProb.sglProxInfCoord
    let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) (Lg * β j + P.corr β j)
    have hcl := optClamp_abs_le_add_feas (u := s / (Lg + P.rho j)) (P.hbox j) (hBox j)
    have hA : R.ρMin ≤ Lg + P.rho j := r_tr (R.hrhoLo j) (r_le_add_l hLgNN)
    have hApos : 0 < Lg + P.rho j := r_lt_le R.hρMinPos hA
    have hsLe : s.abs ≤ R.M_z := r_tr (ratSoftAsym_abs_le (P.hlamPos j) (P.hlamNeg j)) (hzBd j)
    have hqLe : s.abs / (Lg + P.rho j) ≤ R.M_z / R.ρMin := by
      have hm1 := r_mr hsLe (rat_div_nonneg (r_nle 0 1 rfl) hApos)
      have hm2 := r_ml (rat_one_div_le_one_div R.hρMinPos hA) R.M_z_nonneg
      rw [r_mul_one_div, r_mul_one_div] at hm1 hm2; exact r_tr hm1 hm2
    rw [r_abs_div_pos hApos] at hcl
    exact r_tr hcl (r_add_le hqLe (hβBd j))
  refine ⟨hzBd, hinfBd, ?_⟩
  have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j =>
    r_lt_le R.hρMinPos (r_tr (R.hrhoLo j) (r_le_add_l hLgNN))
  have hsumLe : P.sglProxNormSq gF Lg β R.T0_sgl ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) := by
    unfold UnifiedProb.sglProxNormSq; rw [← P.rangeSum_const_eq_size gF]
    refine rangeSum_le fun j _ _ => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)]
    exact r_tr (P.sglProxCoord_abs_le_inf gF hApos R.T0_sgl_pos β j) (hinfBd j)
  have hszP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) :=
    r_tr (Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF))
      (by unfold ratSq; exact r_one_le_mul (Rat.natCast_le_natCast.mpr P.hp.1) r_nn)
  have hle1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq (R.M_z / R.ρMin + R.M_β) ≤
      ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) := by
    rw [r_sq_mul]; exact r_mr hszP2 (ratSq_nonneg _)
  have hle2 : ratSq ((P.p : Rat) * (R.M_z / R.ρMin + R.M_β)) ≤ ratSq R.T0_sgl := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn (r_mn r_nn (r_an (rat_div_nonneg R.M_z_nonneg R.hρMinPos) R.hMβ)),
      rat_abs_of_nn (Rat.le_of_lt R.T0_sgl_pos)]
    unfold Tier2BlockRegime.T0_sgl; exact r_le_add_r (r_nle 0 1 rfl)
  exact r_tr hsumLe (r_tr hle1 hle2)

/-- Opaque existential wrapper for `P.sglRatBisect` at depth `k`, preventing `whnf` blowup
on concrete depths like `k = 100`! -/
public theorem sgl_ratBisect_exists (P : UnifiedProb) (gF : Fin P.effNg) {Lg T0 : Rat}
    (β : RVec P.p) (hT0 : 0 < T0) (hTop : P.sglProxNormSq gF Lg β T0 ≤ ratSq T0) (k : Nat) :
    ∃ a b : Rat, 0 ≤ a ∧ a < b ∧ b ≤ T0 ∧ b - a = T0 / pow2Nat k ∧
      P.sglProxNormSq gF Lg β b ≤ ratSq b ∧
      (0 < a → ratSq a < P.sglProxNormSq gF Lg β a) := by
  have h := P.sglRatBisect_inv gF β hT0 hTop k
  generalize P.sglRatBisect gF Lg β T0 k = ab at h
  exact ⟨ab.1, ab.2, h⟩

/-- Opaque existential wrapper for `UnifiedProb.ratSqrtBracket` at depth `k` (`k = 1600` safe!). -/
public theorem sgl_ratSqrtBracket_exists {a T0 : Rat} (ha : 0 ≤ a) (hT0 : 0 ≤ T0)
    (hTop : a ≤ ratSq T0) (k : Nat) :
    ∃ lo hi : Rat, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ T0 ∧ hi - lo = T0 / pow2Nat k ∧
      ratSq lo ≤ a ∧ a ≤ ratSq hi := by
  have h := UnifiedProb.ratSqrtBracket_inv ha hT0 hTop k
  generalize UnifiedProb.ratSqrtBracket a T0 k = lh at h
  exact ⟨lh.1, lh.2, h⟩

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
