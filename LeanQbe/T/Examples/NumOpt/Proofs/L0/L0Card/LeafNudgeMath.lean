/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafNudgeMath`: Early-Stop KKT Closure & Exact-Card Nudge Math (`<= std3`)

Pure (`<= std3`, zero C0 stepping) math for early-stop (`1e-13`) and exact-card leaf nudging in
`bwen_l0_card_node_propose_comp_wp`:
1. `l0_card_early_stop_dual_gap`: early-stop sweep → `B.obj β' - B.dualObj (B.res β') ≤ stopGap`.
2. `l0_card_nudge_coord_step` & `l0_card_nudge_obj_le`: RN-even exact-card leaf nudge arithmetic &
   total objective perturbation `≤ (3 / 8) * tol + l0CardNudgeErr R`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_u : (0 : Rat) ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_e : (0 : Rat) ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3 {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add (r_add h1 h2) h3
private theorem r_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_add_sub_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_le1_mul {a b : Rat} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_1le_mul {a b : Rat} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr ha hb; rwa [Rat.one_mul] at h
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b := Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qpos (a b : Nat) (h : (Nat.ble 1 a && Nat.ble 1 b) = true) :
    (0 : Rat) < OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  exact rat_div_pos (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true ha))
    (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
private theorem r_qeq_n (a b c : Nat) (h : (Nat.ble 1 b && (a == c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = OfNat.ofNat c := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) = (c : Rat)
  have h1 : (a : Rat) = (c : Rat) * (b : Rat) := by rw [← Rat.natCast_mul, beq_iff_eq.mp heq]
  rw [h1, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)))]
private theorem r_qmul_n (a b c d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c = OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) = (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]; exact r_qeq_n (a * c) b d h
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd)),
    ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h3)
private theorem r_qle_n (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_nle_q (c a b : Nat) (h : (Nat.ble 1 b && Nat.ble (c * b) a) = true) :
    OfNat.ofNat (α := Rat) c ≤ OfNat.ofNat a / OfNat.ofNat b := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (c : Rat) ≤ (a : Rat) / (b : Rat)
  rw [rat_le_div_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have hm : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [show a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) by ac_rfl,
      Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb, Rat.mul_one]
  have h2 := congrArg ((a * b)⁻¹ * ·) hm
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm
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
private theorem r_qmul_q (a b c d e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble 1 f && (a * c * f == e * (b * d))) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * (OfNat.ofNat c / OfNat.ofNat d) =
      OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨h2, hf⟩ := Bool.and_eq_true_iff.mp h1
  have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h2
  have hbne : ((b : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb))
  have hdne : ((d : Nat) : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hd))
  change ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.div_def, show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) =
      ((a : Rat) * (c : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) by ac_rfl,
    ← r_inv_mul hbne hdne, ← Rat.div_def, ← Rat.natCast_mul, ← Rat.natCast_mul]
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  exact r_qeq_q (a * c) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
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
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_nsub_q (c a b e : Nat)
    (h : (Nat.ble 1 b && Nat.ble a (c * b) && (c * b - a == e)) = true) :
    OfNat.ofNat (α := Rat) c - OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h1
  have hadd : OfNat.ofNat (α := Rat) e / OfNat.ofNat b + OfNat.ofNat a / OfNat.ofNat b =
      OfNat.ofNat c := by
    have hs : e + a = c * b := by
      rw [← beq_iff_eq.mp heq, Nat.sub_add_cancel (Nat.le_of_ble_eq_true hle)]
    change (e : Rat) / (b : Rat) + (a : Rat) / (b : Rat) = (c : Rat)
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def, ← Rat.natCast_add, hs]
    exact r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)
  rw [← hadd, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_neg_of_lt {x : Rat} (h : x < 0) : x.abs = -x := by
  rw [rat_abs_eq, ite_eq_right (Rat.not_le.mpr h)]
private theorem r_u128 : u64 ≤ 1 / 128 := by
  have h := r_ml u64_mul_32_le_quarter (r_qnn 1 32 rfl)
  rw [← Rat.mul_assoc, r_qmul_n 1 32 32 1 rfl, Rat.one_mul, r_qmul_q 1 32 1 4 1 128 rfl] at h
  exact h
private theorem r_p2_le1 {k : Int} (hk : decide (k ≤ 0) = true) : pow2Z k ≤ 1 := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
private theorem r_p2_one_le {k : Int} (hk : decide (0 ≤ k) = true) : (1 : Rat) ≤ pow2Z k := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le (of_decide_eq_true hk)
private theorem r_p2_neg_eq (k c : Nat) (e : Int) (h1 : 2 ^ k = c) (h2 : Nat.ble 1 c = true)
    (h3 : decide (-(k : Int) = e) = true) :
    pow2Z e = 1 / OfNat.ofNat c := by
  rw [← of_decide_eq_true h3]
  have hcne : OfNat.ofNat (α := Rat) c ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h2))
  have hm : OfNat.ofNat (α := Rat) c * pow2Z (-(k : Int)) = 1 := by
    change (c : Rat) * pow2Z (-(k : Int)) = 1
    rw [← h1, ← pow2Z_ofNat_eq k, ← pow2Z_add, Int.add_right_neg]; exact pow2Z_zero
  have h := congrArg ((OfNat.ofNat (α := Rat) c)⁻¹ * ·) hm
  rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hcne, Rat.one_mul, Rat.mul_one,
    ← Rat.one_mul (OfNat.ofNat c)⁻¹, ← Rat.div_def] at h

public section

/-! ## 1. Early-Stop (`1e-13`) Leaf KKT Dual-Gap Closure -/

theorem l0_card_early_stop_dual_gap {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0CardEpsCoord R)
    (hstepMove : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - approxCycle pre β0 st.coord).abs ≤ l0CardStopDeltaEff) :
    let β' := approxCycle steps β0
    B.obj β' - B.dualObj (B.res β') ≤ l0CardLeafStopGapEff R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hβ'Box : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(hlen.symm ▸ j.isLt) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(hlen.symm ▸ j.isLt)).coord = j := fun j => by
    have hj : j.val < steps.length := hlen.symm ▸ j.isLt
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hdec := B.dualGap_decomposition β' (B.res β')
  have hres0 : normSq (vecSub (B.res β') (B.res β')) = 0 := by
    unfold normSq vecSub ratSq
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by rw [Rat.sub_self, Rat.mul_zero]),
      finSum_zero]
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hstopNN : (0 : Rat) ≤ l0CardStopDeltaEff := rat_div_nonneg (by decide) (by decide)
  let Δv := ((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X *
    (l0CardStopDeltaEff + l0CardEpsCoord R)
  have hterm : ∀ j : Fin p,
      B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) - B.corr β' j * β' j ≤
        ratSq Δv / (2 * R.ρMin) +
          (R.M_lam + R.M_ρ * R.M_β + (n : Rat) * R.M_X * R.M_r) * l0CardEpsCoord R := fun j => by
    have hjLt : j.val < steps.length := hlen.symm ▸ j.isLt
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val; let st := steps[j.val]'hjLt
    let suf := steps.drop (j.val + 1); let β_j := approxCycle pre β0
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep β_j st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left (hacc st (List.getElem_mem hjLt))]
      unfold setCoord; rw [hcj, ite_eq_left rfl]
    have hclose : (β' j - B.coordTarget β_j j).abs ≤ l0CardEpsCoord R := by
      rw [hβ'j]; have h := hstepErr pre st suf hsp; rwa [hcj] at h
    have hmoveAll : ∀ k : Fin p, k ≠ j → (β' k - β_j k).abs ≤ l0CardStopDeltaEff := fun k hkj => by
      have hkLt : k.val < steps.length := hlen.symm ▸ k.isLt
      by_cases hlt : k.val < j.val
      · have hnotSuf : k ∉ (st :: suf).map ApproxStep.coord := by
          intro hmem
          have hmemPre : k ∈ pre.map ApproxStep.coord := by
            have h1 := hsplit_j k
            have hkl : k.val < pre.length := by
              rw [List.length_take]; exact Nat.lt_min.mpr ⟨hlt, hkLt⟩
            refine List.mem_map.mpr ⟨steps[k.val]'hkLt, ?_, h1.2⟩
            have : steps[k.val]'hkLt = pre[k.val]'hkl := by simp [pre]
            rw [this]; exact List.getElem_mem hkl
          rw [hsp, List.map_append, List.nodup_append] at hnodup
          exact hnodup.2.2 k hmemPre k hmem rfl
        have heq : β' k = β_j k := by
          dsimp only [β']; rw [hsp, approxCycle_append]
          exact approxCycle_apply_of_not_mem hnotSuf
        rw [heq, Rat.sub_self, show (0 : Rat).abs = 0 by decide]; exact hstopNN
      · have hgt : j.val < k.val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => hkj (Fin.ext h.symm))
        have ⟨hspk, hck⟩ := hsplit_j k
        let prek := steps.take k.val; let stk := steps[k.val]'hkLt
        let sufk := steps.drop (k.val + 1)
        have htailk : ((stk :: sufk).map ApproxStep.coord).Nodup := by
          rw [hspk, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
        simp only [List.map_cons, List.nodup_cons] at htailk
        have hβ'k : β' k = stk.value := by
          dsimp only [β']; rw [hspk, approxCycle_append]
          change approxCycle sufk (applyApproxStep (approxCycle prek β0) stk) k = stk.value
          rw [approxCycle_apply_of_not_mem (hck ▸ htailk.1)]
          unfold applyApproxStep; rw [ite_eq_left (hacc stk (List.getElem_mem hkLt))]
          unfold setCoord; rw [hck, ite_eq_left rfl]
        have hmid : prek = pre ++ (steps.drop j.val).take (k.val - j.val) := by
          dsimp only [prek, pre]
          have heq : k.val = j.val + (k.val - j.val) :=
            (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
          conv => lhs; rw [heq, List.take_add]
        have hnotMid : k ∉ ((steps.drop j.val).take (k.val - j.val)).map ApproxStep.coord := by
          intro hmem
          have hmemPrek : k ∈ prek.map ApproxStep.coord := by
            rw [hmid, List.map_append]; exact List.mem_append_right _ hmem
          have hmemTail : k ∈ (stk :: sufk).map ApproxStep.coord :=
            List.mem_map.mpr ⟨stk, List.mem_cons_self, hck⟩
          rw [hspk, List.map_append, List.nodup_append] at hnodup
          exact hnodup.2.2 k hmemPrek k hmemTail rfl
        have hβjk : approxCycle prek β0 k = β_j k := by
          rw [hmid, approxCycle_append]; exact approxCycle_apply_of_not_mem hnotMid
        rw [hβ'k, ← hβjk]; have hm := hstepMove prek stk sufk hspk; rwa [hck] at hm
    have hcorr : (B.corr β' j - (B.corr β_j j + B.colSq j * (β_j j - B.coordTarget β_j j))).abs ≤
        Δv := by
      let t_j := B.coordTarget β_j j
      have hdiff : B.corr β' j - B.corr β_j j =
          -finSum (fun k : Fin p => dot (B.col j) (B.col k) * (β' k - β_j k)) := by
        unfold BwenProblem.corr dot BwenProblem.res vecSub BwenProblem.matVec BwenProblem.col
        rw [← finSum_sub]
        have h1 : finSum (fun i : Fin n => B.X i j * (B.y i - finSum (fun k => B.X i k * β' k)) -
            B.X i j * (B.y i - finSum (fun k => B.X i k * β_j k))) =
            -finSum (fun i : Fin n => finSum (fun k : Fin p =>
              (B.X i j * B.X i k) * (β' k - β_j k))) := by
          have hneg : -finSum (fun i : Fin n => finSum (fun k : Fin p =>
              (B.X i j * B.X i k) * (β' k - β_j k))) =
              finSum (fun i : Fin n => (-1 : Rat) * finSum (fun k : Fin p =>
                (B.X i j * B.X i k) * (β' k - β_j k))) := by
            rw [finSum_mul_left, Rat.neg_mul, Rat.one_mul]
          rw [hneg]; refine finSum_congr fun i => ?_
          have h2 : finSum (fun k : Fin p => B.X i k * β' k) -
              finSum (fun k : Fin p => B.X i k * β_j k) =
              finSum (fun k : Fin p => B.X i k * (β' k - β_j k)) := by
            rw [← finSum_sub]; exact finSum_congr fun k => (r_mul_sub _ _ _).symm
          have h3 : B.X i j * finSum (fun k : Fin p => B.X i k * (β' k - β_j k)) =
              finSum (fun k : Fin p => (B.X i j * B.X i k) * (β' k - β_j k)) := by
            rw [← finSum_mul_left]; exact finSum_congr fun k => (Rat.mul_assoc _ _ _).symm
          rw [← h3, ← h2, Rat.neg_mul, Rat.one_mul]
          have hlin : ∀ a y u v : Rat, a * (y - u) - a * (y - v) = -(a * (u - v)) :=
            fun a y u v => by
            rw [r_mul_sub, r_mul_sub, r_mul_sub, r_neg_sub, Rat.sub_eq_add_neg (a * y - a * u),
              r_neg_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              show a * y + -(a * u) + (a * v + -(a * y)) = (a * y + -(a * y)) + (a * v + -(a * u))
                by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]
          exact hlin _ _ _ _
        rw [h1, finSum_swap]; congr 1; refine finSum_congr fun k => ?_
        rw [Rat.mul_comm, ← finSum_mul_left]
        exact finSum_congr fun i => Rat.mul_comm _ _
      have hrewrite : B.corr β' j - (B.corr β_j j + B.colSq j * (β_j j - t_j)) =
          -finSum (fun k : Fin p =>
            if k = j then B.colSq j * (β' j - t_j)
            else dot (B.col j) (B.col k) * (β' k - β_j k)) := by
        have hsub : ∀ a b c : Rat, a - (b + c) = (a - b) - c := fun a b c => by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            Rat.add_assoc]
        rw [hsub, hdiff]
        have hjj : dot (B.col j) (B.col j) = B.colSq j := by
          unfold dot BwenProblem.colSq normSq ratSq; rfl
        have hsplit : finSum (fun k : Fin p => dot (B.col j) (B.col k) * (β' k - β_j k)) +
            B.colSq j * (β_j j - t_j) =
            finSum (fun k : Fin p =>
              if k = j then B.colSq j * (β' j - t_j)
              else dot (B.col j) (B.col k) * (β' k - β_j k)) := by
          have hs := finSum_ite_eq j (B.colSq j * (β_j j - t_j))
          rw [← hs, ← finSum_add]; refine finSum_congr fun k => ?_
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte, hjj, ← Rat.mul_add]
            congr 1
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              show β' k + -β_j k + (β_j k + -t_j) = β' k + (-β_j k + β_j k) + -t_j by ac_rfl,
              Rat.neg_add_cancel, Rat.add_zero]
          · simp only [hkj, ↓reduceIte, Rat.add_zero]
        rw [← hsplit, Rat.neg_add, ← Rat.sub_eq_add_neg]
      rw [hrewrite, rat_abs_neg]
      refine r_tr (finSum_abs_le _) ?_
      have hdotBd : ∀ k : Fin p, (dot (B.col j) (B.col k)).abs ≤ (n : Rat) * ratSq R.M_X :=
        fun k => by
          unfold dot BwenProblem.col; refine r_tr (finSum_abs_le _) ?_
          rw [← finSum_const (n := n)]; refine finSum_le fun i => by
            rw [rat_abs_mul]; unfold ratSq
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.hX i k)
      have hcolBd : (B.colSq j).abs ≤ (n : Rat) * ratSq R.M_X := by
        rw [show B.colSq j = dot (B.col j) (B.col j) by
          unfold dot BwenProblem.colSq normSq ratSq; rfl]
        exact hdotBd j
      have htermLe : finSum (fun k : Fin p =>
            (if k = j then B.colSq j * (β' j - t_j)
             else dot (B.col j) (B.col k) * (β' k - β_j k)).abs) ≤
          (p : Rat) * ((n : Rat) * ratSq R.M_X * (l0CardStopDeltaEff + l0CardEpsCoord R)) := by
        rw [← finSum_const (n := p)]; refine finSum_le fun k => ?_
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hcolBd
            (r_tr hclose (r_le_add_l hstopNN))
        · simp only [hkj, ↓reduceIte, rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hdotBd k)
            (r_tr (hmoveAll k hkj) (r_le_add_r hepsNN))
      have hple : (p : Rat) ≤ ((p + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_succ p)
      have hfacNN : 0 ≤ (n : Rat) * ratSq R.M_X * (l0CardStopDeltaEff + l0CardEpsCoord R) :=
        r_mn (r_mn r_nn (ratSq_nonneg R.M_X)) (r_an hstopNN hepsNN)
      have hm := r_mr hple hfacNN
      dsimp only [Δv]
      refine r_tr htermLe ?_
      rwa [show ((p + 1 : Nat) : Rat) * ((n : Rat) * ratSq R.M_X *
          (l0CardStopDeltaEff + l0CardEpsCoord R)) =
        ((p + 1 : Nat) : Rat) * (n : Rat) * ratSq R.M_X *
          (l0CardStopDeltaEff + l0CardEpsCoord R) by ac_rfl] at hm
    have hcorrBd : (B.corr β' j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le _) ?_
      rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
      refine finSum_le fun i => by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (regime_res_abs_le_Mr R hβ'Box i).2
    exact bwen_leaf_stop_coord_gap B R hρPos j hβ'Box hepsNN hclose hcorr hcorrBd
  have hsum := finSum_le hterm
  rw [finSum_const] at hsum
  unfold l0CardLeafStopGapEff
  dsimp only [Δv] at hsum; rw [hres0] at hdec
  unfold BwenProblem.dualGap at hdec
  have hcorrEq : ∀ j : Fin p, B.xtVec (B.res β') j = B.corr β' j := fun _ => rfl
  simp only [hcorrEq] at hdec
  have hsub : finSum (fun j : Fin p => B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) -
      B.corr β' j * β' j) =
    finSum (fun j : Fin p => B.penCoord j (β' j) + B.conjCoord j (B.corr β' j) -
      β' j * B.corr β' j) := finSum_congr fun j => by rw [Rat.mul_comm (B.corr β' j)]
  rw [hdec, Rat.mul_zero, Rat.zero_add, ← hsub]; exact hsum

/-! ## 2. Exact-Card Leaf Nudge Arithmetic & Objective Perturbation (`<= std3`) -/

private theorem rn_add_nonneg_tight {a b r : BitVec 64} {Bnd : Rat}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (ha0 : 0 ≤ f64ValRat a) (hb0 : 0 ≤ f64ValRat b)
    (hle : f64ValRat a + f64ValRat b ≤ Bnd) (hB : Bnd ≤ pow2Z 650)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧
    (1 - u64) * (f64ValRat a + f64ValRat b) ≤ f64ValRat r ∧
    f64ValRat r ≤ (1 + u64) * (f64ValRat a + f64ValRat b) := by
  have hsumNN : 0 ≤ f64ValRat a + f64ValRat b := r_an ha0 hb0
  have ⟨hnn, hno⟩ := fadd_nearestOrOverflow haF hbF
  have heq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnn
  have hrF : f64IsFinite r = true := by
    rw [heq]; refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
    rw [r_abs_nn hsumNN]
    exact pow2Z_le_lt_maxFinP (r_tr hle hB) (by decide)
  have hrel := fadd_exact_subnormal_relErr haF hbF (heq ▸ hrF)
  rw [← heq, r_abs_nn hsumNN, rat_abs_le_iff] at hrel
  refine ⟨hrF, rn_fadd_nonneg haF hbF ha0 hb0 hrF hRel, ?_, ?_⟩
  · have h1 := r_al (c := f64ValRat a + f64ValRat b) hrel.1
    rwa [show f64ValRat a + f64ValRat b + -(u64 * (f64ValRat a + f64ValRat b)) =
        (1 - u64) * (f64ValRat a + f64ValRat b) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg],
      show f64ValRat a + f64ValRat b + (f64ValRat r - (f64ValRat a + f64ValRat b)) =
        f64ValRat r by rw [Rat.add_comm, r_add_sub_cancel]] at h1
  · have h2 := r_al (c := f64ValRat a + f64ValRat b) hrel.2
    rwa [show f64ValRat a + f64ValRat b + (f64ValRat r - (f64ValRat a + f64ValRat b)) =
        f64ValRat r by rw [Rat.add_comm, r_add_sub_cancel],
      show f64ValRat a + f64ValRat b + u64 * (f64ValRat a + f64ValRat b) =
        (1 + u64) * (f64ValRat a + f64ValRat b) by rw [Rat.add_mul, Rat.one_mul]] at h2

private theorem nudge_chain4_lo {p a b c d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    p * p * p * p * (a + b + c + d) ≤
      p * (p * (p * (p * a + b) + c) + d) := by
  have hp2 : 0 ≤ p * p := r_mn hp0 hp0
  have hp3 : 0 ≤ p * p * p := r_mn hp2 hp0
  have hS3 : p * p * p * p ≤ p * p * p := by
    rw [Rat.mul_comm (p * p * p)]; exact r_le1_mul hp1 hp3
  have hS2 : p * p * p * p ≤ p * p :=
    r_tr hS3 (by rw [Rat.mul_comm (p * p)]; exact r_le1_mul hp1 hp2)
  have hS1 : p * p * p * p ≤ p := r_tr hS2 (r_le1_mul hp1 hp0)
  have hexp : p * (p * (p * (p * a + b) + c) + d) =
      p * p * p * p * a + p * p * p * b + p * p * c + p * d := by
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    rw [show p * (p * (p * (p * a))) = p * p * p * p * a by ac_rfl,
      show p * (p * (p * b)) = p * p * p * b by ac_rfl,
      show p * (p * c) = p * p * c by ac_rfl]
  rw [hexp, Rat.mul_add, Rat.mul_add, Rat.mul_add]
  exact r_add (r_add3 Rat.le_refl (r_mr hS3 hb) (r_mr hS2 hc)) (r_mr hS1 hd)

private theorem nudge_chain4_hi {p a b c d : Rat} (hp1 : 1 ≤ p)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    p * (p * (p * (p * a + b) + c) + d) ≤
      p * p * p * p * (a + b + c + d) := by
  have hp0 : 0 ≤ p := r_tr (r_nle 0 1 rfl) hp1
  have hp2 : 0 ≤ p * p := r_mn hp0 hp0
  have hp3 : 0 ≤ p * p * p := r_mn hp2 hp0
  have hS3 : p * p * p ≤ p * p * p * p := by
    rw [Rat.mul_comm (p * p * p)]; exact r_1le_mul hp1 hp3
  have hS2 : p * p ≤ p * p * p * p :=
    r_tr (by rw [Rat.mul_comm (p * p)]; exact r_1le_mul hp1 hp2) hS3
  have hS1 : p ≤ p * p * p * p := r_tr (r_1le_mul hp1 hp0) hS2
  have hexp : p * (p * (p * (p * a + b) + c) + d) =
      p * p * p * p * a + p * p * p * b + p * p * c + p * d := by
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    rw [show p * (p * (p * (p * a))) = p * p * p * p * a by ac_rfl,
      show p * (p * (p * b)) = p * p * p * b by ac_rfl,
      show p * (p * c) = p * p * c by ac_rfl]
  rw [hexp, Rat.mul_add, Rat.mul_add, Rat.mul_add]
  exact r_add (r_add3 Rat.le_refl (r_mr hS3 hb) (r_mr hS2 hc)) (r_mr hS1 hd)

private theorem nudge_sum4_bounds {axr lamM x2W rhoW s1W s2W s3W ljW : BitVec 64} {M : Rat}
    (hMnn : 0 ≤ M) (hM639 : M ≤ pow2Z 639)
    (haxrF : f64IsFinite axr = true) (haxrNN : 0 ≤ f64ValRat axr)
    (hlamMF : f64IsFinite lamM = true) (hlamMNN : 0 ≤ f64ValRat lamM)
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hrhoF : f64IsFinite rhoW = true) (hrhoNN : 0 ≤ f64ValRat rhoW)
    (hrawLe : 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW ≤ M)
    (hs1Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d axr)) s1W)
    (hs2Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s1W) (unpackFloat .d lamM)) s2W)
    (hs3Rel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2W) (unpackFloat .d x2W)) s3W)
    (hljRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s3W) (unpackFloat .d rhoW)) ljW) :
    f64IsFinite ljW = true ∧ 0 ≤ f64ValRat ljW ∧
    (15 / 16) * (1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW) ≤
      f64ValRat ljW ∧
    f64ValRat ljW ≤ (17 / 16) * M := by
  have h1u2 : (1 + u64) ≤ 2 := by
    rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half (r_qle_n 1 2 1 rfl))
  have hM640 := pow2Z_two_mul_le hM639 (c := 640) (by decide)
  have hM641 := pow2Z_two_mul_le hM640 (c := 641) (by decide)
  have hM642 := pow2Z_two_mul_le hM641 (c := 642) (by decide)
  have h1aLeM : 1 + f64ValRat axr ≤ M :=
    r_tr (r_le_add_r hrhoNN) (r_tr (r_ar (r_le_add_r hx2NN))
      (r_tr (r_ar (r_ar (r_le_add_r hlamMNN))) hrawLe))
  have hlamLeM : f64ValRat lamM ≤ M :=
    r_tr (r_le_add_l (r_an (r_nle 0 1 rfl) haxrNN))
      (r_tr (r_le_add_r hx2NN) (r_tr (r_le_add_r hrhoNN) hrawLe))
  have hx2LeM : f64ValRat x2W ≤ M :=
    r_tr (r_le_add_l (r_an (r_an (r_nle 0 1 rfl) haxrNN) hlamMNN))
      (r_tr (r_le_add_r hrhoNN) hrawLe)
  have hrhoLeM : f64ValRat rhoW ≤ M :=
    r_tr (r_le_add_l (r_an (r_an (r_an (r_nle 0 1 rfl) haxrNN) hlamMNN) hx2NN)) hrawLe
  have ⟨hs1F, hs1NN, hs1Lo, hs1Hi⟩ := rn_add_nonneg_tight f64IsFinite_one haxrF
    (by rw [f64ValRat_one]; exact r_nle 0 1 rfl) haxrNN
    (by rw [f64ValRat_one]; exact h1aLeM)
    (r_tr hM639 (pow2Z_le_of_le (by decide))) hs1Rel
  rw [f64ValRat_one] at hs1Lo hs1Hi
  have hs1Le2 : f64ValRat s1W ≤ 2 * (1 + f64ValRat axr) :=
    r_tr hs1Hi (r_mr h1u2 (r_an (r_nle 0 1 rfl) haxrNN))
  have hs1pLam : f64ValRat s1W + f64ValRat lamM ≤ 2 * M := by
    have h1 := r_add hs1Le2 (r_1le_mul (r_nle 1 2 rfl) hlamMNN)
    refine r_tr h1 ?_; rw [← Rat.mul_add]
    exact r_ml (r_tr (r_le_add_r hx2NN) (r_tr (r_le_add_r hrhoNN) hrawLe)) (r_nle 0 2 rfl)
  have ⟨hs2F, hs2NN, hs2Lo, hs2Hi⟩ := rn_add_nonneg_tight hs1F hlamMF hs1NN hlamMNN
    hs1pLam (r_tr hM640 (pow2Z_le_of_le (by decide))) hs2Rel
  have hs2Le4 : f64ValRat s2W ≤ 4 * M := by
    refine r_tr hs2Hi (r_tr (r_mr h1u2 (r_an hs1NN hlamMNN)) ?_)
    have h := r_ml hs1pLam (r_nle 0 2 rfl)
    rwa [← Rat.mul_assoc, r_nmul 2 2 4 rfl] at h
  have h5M : 5 * M ≤ pow2Z 642 := by
    have h58 : 5 * M ≤ 8 * M := r_mr (r_nle 5 8 rfl) hMnn
    refine r_tr h58 (r_tr ?_ hM642)
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 2 4 rfl, r_nmul 4 2 8 rfl]; exact Rat.le_refl
  have hs2pX2 : f64ValRat s2W + f64ValRat x2W ≤ 5 * M := by
    refine r_tr (r_add hs2Le4 hx2LeM) ?_
    rw [← r_nadd 4 1 5 rfl, Rat.add_mul, Rat.one_mul]; exact Rat.le_refl
  have ⟨hs3F, hs3NN, hs3Lo, hs3Hi⟩ := rn_add_nonneg_tight hs2F hx2F hs2NN hx2NN
    hs2pX2 (r_tr h5M (pow2Z_le_of_le (by decide))) hs3Rel
  have hs3Le16 : f64ValRat s3W + f64ValRat rhoW ≤ 2 * (2 * (2 * (2 * M))) := by
    have h3 : f64ValRat s3W ≤ 10 * M := by
      refine r_tr hs3Hi (r_tr (r_mr h1u2 (r_an hs2NN hx2NN)) ?_)
      have h := r_ml hs2pX2 (r_nle 0 2 rfl)
      rwa [← Rat.mul_assoc, r_nmul 2 5 10 rfl] at h
    refine r_tr (r_add h3 hrhoLeM) ?_
    rw [show 10 * M + M = 11 * M by rw [← r_nadd 10 1 11 rfl, Rat.add_mul, Rat.one_mul],
      show 2 * (2 * (2 * (2 * M))) = 16 * M by
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, r_nmul 2 2 4 rfl,
          r_nmul 4 2 8 rfl, r_nmul 8 2 16 rfl]]
    exact r_mr (r_nle 11 16 rfl) hMnn
  have h16M : 2 * (2 * (2 * (2 * M))) ≤ pow2Z 643 := pow2Z_two_mul_le hM642 (c := 643) (by decide)
  have ⟨hljF, hljNN, hljLo, hljHi⟩ := rn_add_nonneg_tight hs3F hrhoF hs3NN hrhoNN
    hs3Le16 (r_tr h16M (pow2Z_le_of_le (by decide))) hljRel
  have hu : u64 ≤ 1 / 128 := r_u128
  have h1uLo : (15 / 16 : Rat) ≤ (1 - u64) * (1 - u64) * (1 - u64) * (1 - u64) := by
    have h1 : (127 / 128 : Rat) ≤ 1 - u64 := by
      rw [← r_nsub_q 1 1 128 127 rfl]; exact r_sub Rat.le_refl hu
    have h2 := rat_mul_le_mul (r_qnn 127 128 rfl) (r_qnn 127 128 rfl) h1 h1
    have h3 := rat_mul_le_mul (r_mn (r_qnn 127 128 rfl) (r_qnn 127 128 rfl))
      (r_mn (r_qnn 127 128 rfl) (r_qnn 127 128 rfl)) h2 h2
    rw [r_qmul_q 127 128 127 128 16129 16384 rfl,
      r_qmul_q 16129 16384 16129 16384 260144641 268435456 rfl, ← Rat.mul_assoc] at h3
    exact r_tr (r_qle 15 16 260144641 268435456 rfl) h3
  have h1uHi : (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) ≤ 17 / 16 := by
    have h1 : 1 + u64 ≤ 129 / 128 := by rw [← r_nadd_q 1 1 128 129 rfl]; exact r_al hu
    have h1p' : 0 ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u
    have h2 := rat_mul_le_mul h1p' h1p' h1 h1
    have h3 := rat_mul_le_mul (r_mn h1p' h1p') (r_mn h1p' h1p') h2 h2
    rw [r_qmul_q 129 128 129 128 16641 16384 rfl,
      r_qmul_q 16641 16384 16641 16384 276922881 268435456 rfl, ← Rat.mul_assoc] at h3
    exact r_tr h3 (r_qle 276922881 268435456 17 16 rfl)
  have h01 : 0 ≤ 1 - u64 :=
    r_tr (r_qnn 127 128 rfl) (by rw [← r_nsub_q 1 1 128 127 rfl]; exact r_sub Rat.le_refl hu)
  have hle1 : 1 - u64 ≤ 1 := by
    rw [Rat.sub_right_le_iff_le_add]; exact r_le_add_r r_u
  have hge1 : 1 ≤ 1 + u64 := r_le_add_r r_u
  have h1p : 0 ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u
  have hLo : (15 / 16) * (1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW) ≤
      f64ValRat ljW := by
    have hB := r_tr (r_ml (r_ar hs1Lo) h01) hs2Lo
    have hC := r_tr (r_ml (r_ar hB) h01) hs3Lo
    have hD := r_tr (r_ml (r_ar hC) h01) hljLo
    have hCh := nudge_chain4_lo h01 hle1 (r_an (r_nle 0 1 rfl) haxrNN) hlamMNN hx2NN hrhoNN
    have hSnn : 0 ≤ 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW :=
      r_an (r_an (r_an (r_an (r_nle 0 1 rfl) haxrNN) hlamMNN) hx2NN) hrhoNN
    exact r_tr (r_mr h1uLo hSnn) (r_tr hCh hD)
  have hHi : f64ValRat ljW ≤ (17 / 16) * M := by
    have hB := r_tr hs2Hi (r_ml (r_ar hs1Hi) h1p)
    have hC := r_tr hs3Hi (r_ml (r_ar hB) h1p)
    have hD := r_tr hljHi (r_ml (r_ar hC) h1p)
    have hCh := nudge_chain4_hi hge1 (r_an (r_nle 0 1 rfl) haxrNN) hlamMNN hx2NN hrhoNN
    have hp4 : 0 ≤ (1 + u64) * (1 + u64) * (1 + u64) * (1 + u64) :=
      r_mn (r_mn (r_mn h1p h1p) h1p) h1p
    exact r_tr hD (r_tr hCh (r_tr (r_ml hrawLe hp4) (r_mr h1uHi hMnn)))
  exact ⟨hljF, hljNN, hLo, hHi⟩

private theorem f64ValRat_abs_le_maxFinP_loc {x : BitVec 64} (hx : f64IsFinite x = true) :
    (f64ValRat x).abs ≤ f64ValRat ivMaxFinP := by
  have hexp : f64Exp x < 2047 := (f64IsFinite_iff_exp_lt x).mp hx
  have hmant : f64Mant x ≤ 2 ^ 52 - 1 := by
    have h1 : f64Mant x ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
      unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact h1
  have habsEq : (f64ValRat x).abs = f64MagRat x := by
    unfold f64ValRat; have hnn := f64MagRat_nonneg x
    cases f64Sign x <;> simp only [Bool.false_eq_true, ↓reduceIte, rat_abs_neg] <;>
      exact r_abs_nn hnn
  rw [habsEq, f64ValRat_maxFinP]
  unfold f64MagRat
  by_cases he0 : f64Exp x = 0
  · simp only [he0, beq_self_eq_true, ↓reduceIte]
    have h1 : (f64Mant x : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans hmant (by decide : 2 ^ 52 - 1 ≤ 2 ^ 53 - 1))
    exact rat_mul_le_mul r_nn (Rat.le_of_lt (pow2Z_pos _)) h1 (pow2Z_le_of_le (by decide))
  · simp only [beq_eq_false_iff_ne.mpr he0, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((2 ^ 52 + f64Mant x : Nat) : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr
        (Nat.le_trans (Nat.add_le_add_left hmant (2 ^ 52))
          (by decide : 2 ^ 52 + (2 ^ 52 - 1) ≤ 2 ^ 53 - 1))
    have hexpLe : ((f64Exp x : Int) - 1075) ≤ 971 := by
      have hle : f64Exp x ≤ 2046 := Nat.le_of_lt_succ hexp
      have hi : (f64Exp x : Int) ≤ (2046 : Int) := Int.ofNat_le.mpr hle
      exact Int.le_trans (Int.sub_le_sub_right hi 1075) (by decide)
    exact rat_mul_le_mul r_nn (Rat.le_of_lt (pow2Z_pos _)) h1 (pow2Z_le_of_le hexpLe)

private theorem nudge_div_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {S : Rat} {ljW denomPW tolW denW scaledW : BitVec 64}
    (hS1 : 1 ≤ S) (hSLe : S ≤ (4 / 3) * l0CardNudgeLMax R)
    (hM639 : (4 / 3) * l0CardNudgeLMax R ≤ pow2Z 639)
    (hljF : f64IsFinite ljW = true) (hljNN : 0 ≤ f64ValRat ljW)
    (hljLo : (15 / 16) * S ≤ f64ValRat ljW)
    (hljHi : f64ValRat ljW ≤ (17 / 16) * ((4 / 3) * l0CardNudgeLMax R))
    (hdenPF : f64IsFinite denomPW = true) (hdenPV : f64ValRat denomPW = 4 * ((p + 1 : Nat) : Rat))
    (htolF : f64IsFinite tolW = true) (htolMin : l0CardNudgeMinTol R < f64ValRat tolW)
    (hdenRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d denomPW) (unpackFloat .d ljW)) denW)
    (hscRel : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d tolW) (unpackFloat .d denW)) scaledW) :
    f64IsFinite denW = true ∧ 0 < f64ValRat denW ∧ f64IsFinite scaledW = true ∧
    l0CardMinNudge ≤ f64ValRat scaledW ∧
    S * f64ValRat scaledW ≤ (9 / 8) * f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat)) := by
  have h1sNN : 0 ≤ l0CardNudgeLMax R := by
    have h0 : (0 : Rat) ≤ (4 / 3) * l0CardNudgeLMax R := r_tr (r_tr (r_nle 0 1 rfl) hS1) hSLe
    have h1 := r_ml h0 (r_qnn 3 4 rfl)
    rwa [Rat.mul_zero, ← Rat.mul_assoc, r_qmul_q 3 4 4 3 1 1 rfl, r_qeq_n 1 1 1 rfl,
      Rat.one_mul] at h1
  have hp1Pos : (0 : Rat) < ((p + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have hdenPPos : 0 < f64ValRat denomPW := by
    rw [hdenPV]; exact rat_mul_pos (r_nlt 0 4 rfl) hp1Pos
  have hdenP17 : f64ValRat denomPW ≤ pow2Z 17 := by
    rw [hdenPV]
    have hle : 4 * (p + 1) ≤ 2 ^ 17 :=
      Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hpM 1)) (by decide)
    have hcast : ((4 * (p + 1) : Nat) : Rat) ≤ pow2Z 17 := by
      change _ ≤ pow2Z ((17 : Nat) : Int); rw [pow2Z_ofNat_eq 17]
      exact Rat.natCast_le_natCast.mpr hle
    rwa [Rat.natCast_mul] at hcast
  have hljLe640 : f64ValRat ljW ≤ pow2Z 640 :=
    r_tr hljHi (r_tr (r_mr (r_qle_n 17 16 2 rfl) (r_tr (r_tr (r_nle 0 1 rfl) hS1) hSLe))
      (pow2Z_two_mul_le hM639 (c := 640) (by decide)))
  have ⟨hdenNN, hdenNO⟩ := fmul_nearestOrOverflow hdenPF hljF
  have hdenEq : denW = f64Mul denomPW ljW := floatResultRel_eq_pack_of_res_not_nan hdenRel hdenNN
  have hdenF : f64IsFinite denW = true := by
    rw [hdenEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdenNO ?_
    rw [r_abs_nn (r_mn (Rat.le_of_lt hdenPPos) hljNN)]
    exact pow2Z_le_lt_maxFinP
      (pow2Z_mul_le (Rat.le_of_lt hdenPPos) hljNN hdenP17 hljLe640 (c := 657) (by decide))
      (by decide)
  have hdenMix := fmul_mixedRnErr hdenPF hljF (hdenEq ▸ hdenF)
  unfold MixedRnErr at hdenMix
  rw [← hdenEq, r_abs_nn (r_mn (Rat.le_of_lt hdenPPos) hljNN), rat_abs_le_iff] at hdenMix
  have hljGe15 : (15 / 16 : Rat) ≤ f64ValRat ljW := by
    have h := r_ml hS1 (r_qnn 15 16 rfl); rw [Rat.mul_one] at h; exact r_tr h hljLo
  have hprodGe7 : (15 / 2 : Rat) ≤ 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW := by
    have h2 : (2 : Rat) ≤ ((p + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.add_le_add_right R.hDims.2.2.1 1)
    have h8 : (8 : Rat) ≤ 4 * ((p + 1 : Nat) : Rat) := by
      have h := r_ml h2 (r_nle 0 4 rfl); rwa [r_nmul 4 2 8 rfl] at h
    have h3 := rat_mul_le_mul (r_nle 0 8 rfl) (r_qnn 15 16 rfl) h8 hljGe15
    rwa [show (8 : Rat) * (15 / 16) = 15 / 2 by
      rw [Rat.mul_comm, Rat.div_def, Rat.div_def,
        show (15 : Rat) * 16⁻¹ * 8 = 15 * (8 * 16⁻¹) by ac_rfl,
        ← Rat.div_def, r_qeq_q 8 16 1 2 rfl, Rat.div_def, Rat.one_mul]] at h3
  have hprodNN : 0 ≤ 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW :=
    r_mn (r_mn (r_nle 0 4 rfl) (Rat.le_of_lt hp1Pos)) hljNN
  have hdenGeS : (63 / 64) * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) ≤ f64ValRat denW := by
    have he : eta64 ≤ 1 / 64 :=
      r_tr eta64_le_pow2Z (r_tr (pow2Z_le_of_le (b := -6) (by decide))
        (by rw [r_p2_neg_eq 6 64 (-6) rfl rfl rfl]; exact Rat.le_refl))
    have h1 := r_tr he (r_tr (r_qle 1 64 15 256 rfl)
      (by have h := r_ml hprodGe7 (r_qnn 1 128 rfl)
          rwa [r_qmul_q 1 128 15 2 15 256 rfl] at h))
    have hm := r_mr r_u128 hprodNN
    have hlo := hdenMix.1; rw [hdenPV] at hlo
    have h2 := r_al (c := 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) hlo
    rw [show 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW +
        (f64ValRat denW - 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) = f64ValRat denW by
        rw [Rat.add_comm, r_add_sub_cancel]] at h2
    refine r_tr ?_ h2
    rw [show 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW +
        -(u64 * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) + eta64) =
      4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW -
        (u64 * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) + eta64) by rw [Rat.sub_eq_add_neg]]
    refine r_tr ?_ (r_sub Rat.le_refl (r_add hm h1))
    rw [← Rat.add_mul, r_qadd_q 1 128 1 128 1 64 rfl,
      show 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW -
        1 / 64 * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) =
        (1 - 1 / 64) * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) by
          rw [r_sub_mul, Rat.one_mul],
      r_nsub_q 1 1 64 63 rfl]
    exact Rat.le_refl
  have hdenGe4 : 4 ≤ f64ValRat denW := by
    have h1 := r_tr (r_ml hprodGe7 (r_qnn 63 64 rfl)) hdenGeS
    rw [r_qmul_q 63 64 15 2 945 128 rfl] at h1
    exact r_tr (r_nle_q 4 945 128 rfl) h1
  have hdenPos : 0 < f64ValRat denW := rat_lt_of_lt_of_le (r_nlt 0 4 rfl) hdenGe4
  have htolPos : 0 < f64ValRat tolW := by
    unfold l0CardNudgeMinTol l0CardMinNudge at htolMin
    have hm := rat_mul_pos (rat_mul_pos (rat_mul_pos (r_nlt 0 8 rfl) hp1Pos)
      (rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_l h1sNN))) (pow2Z_pos (-900))
    exact rat_lt_of_lt_of_le hm (Rat.le_of_lt htolMin)
  have hdenNe : f64ValRat denW ≠ 0 := Rat.ne_of_gt hdenPos
  have ⟨hscNN, hscNO⟩ := fdiv_nearestOrOverflow htolF hdenF hdenNe
  have hscEq : scaledW = f64Div tolW denW := floatResultRel_eq_pack_of_res_not_nan hscRel hscNN
  have hscF : f64IsFinite scaledW = true := by
    rw [hscEq]; refine f64IsFinite_of_nearestOrOverflow_lt hscNO ?_
    have hqNN : 0 ≤ f64ValRat tolW / f64ValRat denW := rat_div_nonneg (Rat.le_of_lt htolPos) hdenPos
    rw [r_abs_nn hqNN]
    have htolMax := f64ValRat_abs_le_maxFinP_loc htolF
    rw [r_abs_nn (Rat.le_of_lt htolPos)] at htolMax
    have hinv := rat_one_div_le_one_div (r_nlt 0 4 rfl) hdenGe4
    have hm := rat_mul_le_mul (Rat.le_of_lt htolPos) (rat_div_nonneg (r_nle 0 1 rfl) hdenPos)
      htolMax hinv
    rw [r_mul_one_div] at hm
    have hmfPos : 0 < f64ValRat ivMaxFinP :=
      rat_lt_of_lt_of_le (pow2Z_pos 1023) (Rat.le_of_lt pow2Z_1023_lt_maxFinP)
    have hqLt : f64ValRat ivMaxFinP * (1 / 4) < f64ValRat ivMaxFinP := by
      have h1 : (1 / 4 : Rat) < 1 := by
        rw [Rat.div_lt_iff (r_nlt 0 4 rfl), Rat.one_mul]; exact r_nlt 1 4 rfl
      have h := Rat.mul_lt_mul_of_pos_left h1 hmfPos; rwa [Rat.mul_one] at h
    exact rat_lt_of_le_of_lt hm hqLt
  have hscMix := fdiv_mixedRnErr htolF hdenF hdenNe (hscEq ▸ hscF)
  unfold MixedRnErr at hscMix
  rw [← hscEq, r_abs_nn (rat_div_nonneg (Rat.le_of_lt htolPos) hdenPos), rat_abs_le_iff] at hscMix
  have hdenUb : f64ValRat denW ≤ 6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) := by
    have hdpNN := Rat.le_of_lt hdenPPos
    have hm1 := r_ml hljHi hdpNN
    have hm2 := r_mr r_u128 (r_mn hdpNN hljNN)
    have he : eta64 ≤ 1 := r_tr eta64_le_pow2Z (r_p2_le1 rfl)
    have hp1Ge1 : (1 : Rat) ≤ ((p + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos _)
    have hlo := hdenMix.2; rw [hdenPV] at hlo
    have hsum : f64ValRat denW ≤
        (1 + 1 / 128) * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) + 1 := by
      have h1 := r_al (c := 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) hlo
      rw [show 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW +
          (f64ValRat denW - 4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) = f64ValRat denW by
          rw [Rat.add_comm, r_add_sub_cancel]] at h1
      rw [hdenPV] at hm2
      refine r_tr h1 ?_
      rw [← Rat.add_assoc]
      refine r_add ?_ he
      rw [Rat.add_mul, Rat.one_mul]; exact r_al hm2
    rw [hdenPV] at hm1
    have h2 : (1 + 1 / 128) * (4 * ((p + 1 : Nat) : Rat) * f64ValRat ljW) ≤
        6 * ((p + 1 : Nat) : Rat) * l0CardNudgeLMax R := by
      rw [r_nadd_q 1 1 128 129 rfl]
      refine r_tr (r_ml hm1 (r_qnn 129 128 rfl)) ?_
      rw [show (129 / 128 : Rat) * (4 * ((p + 1 : Nat) : Rat) *
            ((17 / 16) * ((4 / 3) * l0CardNudgeLMax R))) =
          ((129 / 128) * ((17 / 16) * (4 / 3)) * 4) *
            (((p + 1 : Nat) : Rat) * l0CardNudgeLMax R) by ac_rfl,
        r_qmul_q 17 16 4 3 17 12 rfl, r_qmul_q 129 128 17 12 731 512 rfl,
        show (731 / 512 : Rat) * 4 = 731 / 128 by
          rw [Rat.div_def, Rat.div_def, show (731 : Rat) * 512⁻¹ * 4 = 731 * (4 * 512⁻¹) by ac_rfl,
            ← Rat.div_def, r_qeq_q 4 512 1 128 rfl, Rat.div_def, Rat.one_mul]]
      exact r_tr (r_mr (r_qle_n 731 128 6 rfl) (r_mn (Rat.le_of_lt hp1Pos) h1sNN))
        (by rw [← Rat.mul_assoc]; exact Rat.le_refl)
    have h1le6p : (1 : Rat) ≤ 6 * ((p + 1 : Nat) : Rat) :=
      r_tr (r_nle 1 6 rfl) (by have h := r_ml hp1Ge1 (r_nle 0 6 rfl); rwa [Rat.mul_one] at h)
    refine r_tr hsum (r_tr (r_add h2 h1le6p) ?_)
    rw [Rat.mul_add, Rat.mul_one]; exact Rat.le_refl
  have hscGeMin : l0CardMinNudge ≤ f64ValRat scaledW := by
    unfold l0CardNudgeMinTol at htolMin
    have h6pos : 0 < 6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) :=
      rat_mul_pos (rat_mul_pos (r_nlt 0 6 rfl) hp1Pos)
        (rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_l h1sNN))
    have hinv := rat_one_div_le_one_div hdenPos hdenUb
    have hqGe : (4 / 3) * l0CardMinNudge ≤ f64ValRat tolW / f64ValRat denW := by
      have h1 := r_mr (Rat.le_of_lt htolMin) (rat_div_nonneg (r_nle 0 1 rfl) h6pos)
      have h2 := r_ml hinv (Rat.le_of_lt htolPos)
      have hne : ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) ≠ 0 :=
        Rat.ne_of_gt (rat_mul_pos hp1Pos (rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_l h1sNN)))
      have he1 : 8 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge *
          (1 / (6 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1))) =
          (4 / 3) * l0CardMinNudge := by
        rw [Rat.div_def, Rat.one_mul, Rat.mul_assoc 6,
          r_inv_mul (Rat.ne_of_gt (r_nlt 0 6 rfl)) hne,
          show 8 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge *
              (6⁻¹ * (((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1))⁻¹) =
            (8 * 6⁻¹) * (((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) *
              (((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1))⁻¹) * l0CardMinNudge by ac_rfl,
          Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def, r_qeq_q 8 6 4 3 rfl]
      rw [he1] at h1; rw [r_mul_one_div, r_mul_one_div] at h2; rw [r_mul_one_div] at h1
      exact r_tr h1 h2
    have hu8 : u64 ≤ 1 / 8 := r_tr r_u128 (r_qle 1 128 1 8 rfl)
    have hmnPos : 0 < l0CardMinNudge := pow2Z_pos (-900)
    have hmnNN := Rat.le_of_lt hmnPos
    have h78 : (7 / 8 : Rat) ≤ 1 - u64 := by
      rw [← r_nsub_q 1 1 8 7 rfl]; exact r_sub Rat.le_refl hu8
    have hm := rat_mul_le_mul (r_qnn 7 8 rfl) (r_mn (r_qnn 4 3 rfl) hmnNN) h78 hqGe
    have he : eta64 ≤ (1 / 16) * l0CardMinNudge := by
      unfold eta64 l0CardMinNudge
      have h1 : pow2Z (-1075) ≤ pow2Z (-904) := pow2Z_le_of_le (by decide)
      have h2 : (1 / 16 : Rat) * pow2Z (-900) = pow2Z (-904) := by
        rw [← r_p2_neg_eq 4 16 (-4) rfl rfl rfl, ← pow2Z_add]; rfl
      rw [h2]; exact h1
    have hlo := r_al (c := f64ValRat tolW / f64ValRat denW) hscMix.1
    rw [show f64ValRat tolW / f64ValRat denW +
        (f64ValRat scaledW - f64ValRat tolW / f64ValRat denW) = f64ValRat scaledW by
        rw [Rat.add_comm, r_add_sub_cancel],
      show f64ValRat tolW / f64ValRat denW +
        -(u64 * (f64ValRat tolW / f64ValRat denW) + eta64) =
        (1 - u64) * (f64ValRat tolW / f64ValRat denW) - eta64 by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
          Rat.add_assoc]] at hlo
    refine r_tr ?_ (r_tr (r_sub hm he) hlo)
    rw [← Rat.mul_assoc, r_qmul_q 7 8 4 3 7 6 rfl, ← r_sub_mul]
    have hge1 : (1 : Rat) ≤ 7 / 6 - 1 / 16 := by
      rw [show (7 / 6 : Rat) - 1 / 16 = 53 / 48 by
        rw [Rat.sub_eq_add_neg]
        have h : (53 / 48 : Rat) + 1 / 16 = 7 / 6 := r_qadd_q 53 48 1 16 7 6 rfl
        rw [← h, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
      exact r_nle_q 1 53 48 rfl
    exact r_1le_mul hge1 hmnNN
  have h4pPos : 0 < 4 * ((p + 1 : Nat) : Rat) := hdenPV ▸ hdenPPos
  have hSpos : 0 < S := rat_lt_of_lt_of_le (r_nlt 0 1 rfl) hS1
  have hdenGeRaw : (945 / 1024) * (4 * ((p + 1 : Nat) : Rat) * S) ≤ f64ValRat denW := by
    have hm := r_ml hljLo (Rat.le_of_lt h4pPos)
    have h1 := r_tr (r_ml hm (r_qnn 63 64 rfl)) hdenGeS
    rwa [show (63 / 64 : Rat) * (4 * ((p + 1 : Nat) : Rat) * ((15 / 16) * S)) =
        (945 / 1024) * (4 * ((p + 1 : Nat) : Rat) * S) by
        rw [show (63 / 64 : Rat) * (4 * ((p + 1 : Nat) : Rat) * ((15 / 16) * S)) =
          ((63 / 64) * (15 / 16)) * (4 * ((p + 1 : Nat) : Rat) * S) by ac_rfl,
          r_qmul_q 63 64 15 16 945 1024 rfl]] at h1
  have hinv := rat_one_div_le_one_div (rat_mul_pos (r_qpos 945 1024 rfl)
    (rat_mul_pos h4pPos hSpos)) hdenGeRaw
  have h4pNe : 4 * ((p + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt h4pPos
  have hSNe : S ≠ 0 := Rat.ne_of_gt hSpos
  have hqUb : f64ValRat tolW / f64ValRat denW ≤
      (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S)) := by
    have hm := r_ml hinv (Rat.le_of_lt htolPos)
    have h945ne : (945 / 1024 : Rat) ≠ 0 := Rat.ne_of_gt (r_qpos 945 1024 rfl)
    have hinv945 : (945 / 1024 : Rat)⁻¹ = 1024 / 945 := by
      have hm1 : (1024 / 945 : Rat) * (945 / 1024) = 1 := by
        rw [r_qmul_q 1024 945 945 1024 1 1 rfl, r_qeq_n 1 1 1 rfl]
      have h := congrArg (· * (945 / 1024 : Rat)⁻¹) hm1
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h945ne, Rat.mul_one, Rat.one_mul] at h
      exact h.symm
    have he2 : f64ValRat tolW * (1 / (945 / 1024 * (4 * ((p + 1 : Nat) : Rat) * S))) =
        (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S)) := by
      rw [Rat.div_def, Rat.one_mul, r_inv_mul h945ne (Rat.ne_of_gt (rat_mul_pos h4pPos hSpos)),
        hinv945, Rat.div_def (f64ValRat tolW)]; ac_rfl
    rwa [r_mul_one_div, he2] at hm
  have hSqUb : S * (f64ValRat tolW / f64ValRat denW) ≤
      (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
    have hm := r_ml hqUb (Rat.le_of_lt hSpos)
    have hcancel : S * ((1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat) * S))) =
        (1024 / 945) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
      rw [Rat.div_def (f64ValRat tolW), r_inv_mul h4pNe hSNe,
        show S * ((1024 / 945) * (f64ValRat tolW * ((4 * ((p + 1 : Nat) : Rat))⁻¹ * S⁻¹))) =
          (1024 / 945) * (f64ValRat tolW * (4 * ((p + 1 : Nat) : Rat))⁻¹) * (S * S⁻¹) by ac_rfl,
        Rat.mul_inv_cancel S hSNe, Rat.mul_one, ← Rat.div_def]
    rwa [hcancel] at hm
  have hSeta : S * eta64 ≤ (1 / 64) * (f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat))) := by
    have hSLe2 : S ≤ 2 * (l0CardNudgeLMax R + 1) :=
      r_tr hSLe (r_tr (r_mr (r_qle_n 4 3 2 rfl) h1sNN)
        (r_ml (r_le_add_r (r_nle 0 1 rfl)) (r_nle 0 2 rfl)))
    have he64 : eta64 ≤ (1 / 64) * l0CardMinNudge := by
      unfold eta64 l0CardMinNudge
      have h1 : pow2Z (-1075) ≤ pow2Z (-906) := pow2Z_le_of_le (by decide)
      have h2 : (1 / 64 : Rat) * pow2Z (-900) = pow2Z (-906) := by
        rw [← r_p2_neg_eq 6 64 (-6) rfl rfl rfl, ← pow2Z_add]; rfl
      rw [h2]; exact h1
    have hm := rat_mul_le_mul (Rat.le_of_lt hSpos) r_e hSLe2 he64
    have htolDiv : 2 * (l0CardNudgeLMax R + 1) * l0CardMinNudge ≤
        f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat)) := by
      unfold l0CardNudgeMinTol at htolMin; rw [rat_le_div_iff h4pPos]
      have h := Rat.le_of_lt htolMin
      rwa [show 2 * (l0CardNudgeLMax R + 1) * l0CardMinNudge * (4 * ((p + 1 : Nat) : Rat)) =
        8 * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge by
        rw [show 2 * (l0CardNudgeLMax R + 1) * l0CardMinNudge * (4 * ((p + 1 : Nat) : Rat)) =
          (2 * 4) * ((p + 1 : Nat) : Rat) * (l0CardNudgeLMax R + 1) * l0CardMinNudge by ac_rfl,
          r_nmul 2 4 8 rfl]]
    refine r_tr hm ?_
    rw [show 2 * (l0CardNudgeLMax R + 1) * ((1 / 64) * l0CardMinNudge) =
      (1 / 64) * (2 * (l0CardNudgeLMax R + 1) * l0CardMinNudge) by ac_rfl]
    exact r_ml htolDiv (r_qnn 1 64 rfl)
  have hscHi : f64ValRat scaledW ≤ (1 + u64) * (f64ValRat tolW / f64ValRat denW) + eta64 := by
    have h := r_al (c := f64ValRat tolW / f64ValRat denW) hscMix.2
    rwa [show f64ValRat tolW / f64ValRat denW +
        (f64ValRat scaledW - f64ValRat tolW / f64ValRat denW) = f64ValRat scaledW by
        rw [Rat.add_comm, r_add_sub_cancel],
      show f64ValRat tolW / f64ValRat denW +
        (u64 * (f64ValRat tolW / f64ValRat denW) + eta64) =
        (1 + u64) * (f64ValRat tolW / f64ValRat denW) + eta64 by
        rw [← Rat.add_assoc, Rat.add_mul, Rat.one_mul]] at h
  have hSsc := r_ml hscHi (Rat.le_of_lt hSpos)
  rw [Rat.mul_add, show S * ((1 + u64) * (f64ValRat tolW / f64ValRat denW)) =
    (1 + u64) * (S * (f64ValRat tolW / f64ValRat denW)) by ac_rfl] at hSsc
  have h1u1024 : (1 + u64) * (1024 / 945) + 1 / 64 ≤ 9 / 8 := by
    have h1 : 1 + u64 ≤ 129 / 128 := by rw [← r_nadd_q 1 1 128 129 rfl]; exact r_al r_u128
    have h2 := r_mr h1 (r_qnn 1024 945 rfl)
    rw [r_qmul_q 129 128 1024 945 344 315 rfl] at h2
    refine r_tr (r_ar h2) ?_
    rw [r_qadd_q 344 315 1 64 22331 20160 rfl]; exact r_qle 22331 20160 9 8 rfl
  have hm1 := r_ml hSqUb (r_an (r_nle 0 1 rfl) r_u)
  have hm2 := r_mr h1u1024 (rat_div_nonneg (Rat.le_of_lt htolPos) h4pPos)
  refine ⟨hdenF, hdenPos, hscF, hscGeMin, ?_⟩
  refine r_tr hSsc (r_tr (r_add hm1 hSeta) ?_)
  rw [← Rat.mul_assoc, ← Rat.add_mul]
  refine r_tr hm2 ?_
  rw [Rat.div_def (f64ValRat tolW), Rat.div_def ((9 / 8) * f64ValRat tolW), ← Rat.mul_assoc]
  exact Rat.le_refl

private theorem nudge_bnew_props {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (j : Fin p) (h0in : B.lo j ≤ 0 ∧ 0 ≤ B.hi j) (hnotZ : ¬(B.lo j = 0 ∧ B.hi j = 0))
    {loW hiW e : BitVec 64}
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (heF : f64IsFinite e = true) (hePos : 0 < f64ValRat e) :
    let bNew :=
      if fcmpLeaf .gt .d hiW 0#64 then
        if fcmpLeaf .gt .d e hiW then hiW else e
      else
        let ne := e ^^^ 0x8000000000000000#64
        if fcmpLeaf .lt .d ne loW then loW else ne
    f64IsFinite bNew = true ∧ f64ValRat bNew ≠ 0 ∧
    B.lo j ≤ f64ValRat bNew ∧ f64ValRat bNew ≤ B.hi j ∧
    (f64ValRat bNew).abs ≤ f64ValRat e ∧ (f64ValRat bNew).abs ≤ R.M_β := by
  intro bNew; dsimp only [bNew]
  by_cases hhiPos : fcmpLeaf .gt .d hiW 0#64 = true
  · simp only [hhiPos, ↓reduceIte]
    have hhiGt : 0 < B.hi j := by
      have := (fcmpLeaf_eq_rat_gt hhiF f64IsFinite_zero).mp hhiPos
      rwa [f64ValRat_zero, hhiV] at this
    by_cases hegt : fcmpLeaf .gt .d e hiW = true
    · simp only [hegt, ↓reduceIte]
      have hgt := (fcmpLeaf_eq_rat_gt heF hhiF).mp hegt
      rw [hhiV] at hgt ⊢
      exact ⟨hhiF, Rat.ne_of_gt hhiGt, r_tr h0in.1 (Rat.le_of_lt hhiGt), Rat.le_refl,
        by rw [r_abs_nn (Rat.le_of_lt hhiGt)]; exact Rat.le_of_lt hgt, (R.hbox j).2⟩
    · simp only [hegt, Bool.false_eq_true, ↓reduceIte]
      have hle : f64ValRat e ≤ B.hi j :=
        Rat.not_lt.mp fun hc => hegt ((fcmpLeaf_eq_rat_gt heF hhiF).mpr (hhiV.symm ▸ hc))
      have hhiAbs := (R.hbox j).2
      rw [r_abs_nn (Rat.le_of_lt hhiGt)] at hhiAbs
      exact ⟨heF, Rat.ne_of_gt hePos, r_tr h0in.1 (Rat.le_of_lt hePos), hle,
        by rw [r_abs_nn (Rat.le_of_lt hePos)]; exact Rat.le_refl,
        by rw [r_abs_nn (Rat.le_of_lt hePos)]; exact r_tr hle hhiAbs⟩
  · simp only [hhiPos, Bool.false_eq_true, ↓reduceIte]
    have hhi0 : B.hi j = 0 := by
      have hle0 : B.hi j ≤ 0 :=
        Rat.not_lt.mp fun hc =>
          hhiPos ((fcmpLeaf_eq_rat_gt hhiF f64IsFinite_zero).mpr
            (by rw [f64ValRat_zero, hhiV]; exact hc))
      exact Rat.le_antisymm hle0 h0in.2
    have hloNeg : B.lo j < 0 :=
      Rat.not_le.mp fun hc => hnotZ ⟨Rat.le_antisymm h0in.1 hc, hhi0⟩
    have hneF : f64IsFinite (e ^^^ 0x8000000000000000#64) = true := by rwa [f64IsFinite_fneg]
    have hneV : f64ValRat (e ^^^ 0x8000000000000000#64) = -f64ValRat e := f64ValRat_neg e
    have hnegLt0 : -f64ValRat e < 0 := by
      have h := Rat.neg_lt_neg hePos; rwa [Rat.neg_zero] at h
    by_cases hnelt : fcmpLeaf .lt .d (e ^^^ 0x8000000000000000#64) loW = true
    · simp only [hnelt, ↓reduceIte]
      have hlt := (fcmpLeaf_eq_rat_lt hneF hloF).mp hnelt
      rw [hneV, hloV] at hlt; rw [hloV]
      have hnegLe : -B.lo j ≤ f64ValRat e := by
        have h := Rat.neg_le_neg (Rat.le_of_lt hlt); rwa [Rat.neg_neg] at h
      exact ⟨hloF, Rat.ne_of_lt hloNeg, Rat.le_refl, r_tr h0in.1 h0in.2,
        by rw [r_abs_neg_of_lt hloNeg]; exact hnegLe, (R.hbox j).1⟩
    · simp only [hnelt, Bool.false_eq_true, ↓reduceIte]
      have hge : B.lo j ≤ -f64ValRat e :=
        Rat.not_lt.mp fun hc =>
          hnelt ((fcmpLeaf_eq_rat_lt hneF hloF).mpr (by rw [hneV, hloV]; exact hc))
      have hloAbs := (R.hbox j).1
      rw [r_abs_neg_of_lt hloNeg] at hloAbs
      have heLeNegLo : f64ValRat e ≤ -B.lo j := by
        have h := Rat.neg_le_neg hge; rwa [Rat.neg_neg] at h
      rw [hneV]
      exact ⟨hneF, Rat.ne_of_lt hnegLt0, hge, r_tr (Rat.le_of_lt hnegLt0) h0in.2,
        by rw [rat_abs_neg, r_abs_nn (Rat.le_of_lt hePos)]; exact Rat.le_refl,
        by rw [rat_abs_neg, r_abs_nn (Rat.le_of_lt hePos)]; exact r_tr heLeNegLo hloAbs⟩

/-- Exact RN-even arithmetic for one nudged `FIXED1` coordinate in `bwen_l0_card_node_propose`. -/
theorem l0_card_nudge_coord_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β) (h0in : B.lo j ≤ 0 ∧ 0 ≤ B.hi j) (hnotZ : ¬(B.lo j = 0 ∧ B.hi j = 0))
    (hrRef : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0LeafDeltaR0 R)
    {x2W xrW lpW lnW rhoW loW hiW tolW denomPW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (htolF : f64IsFinite tolW = true) (htolMin : l0CardNudgeMinTol R < f64ValRat tolW)
    (hdenPF : f64IsFinite denomPW = true) (hdenPV : f64ValRat denomPW = 4 * ((p + 1 : Nat) : Rat))
    {s1W s2W s3W ljW denW scaledW : BitVec 64}
    (hlamM : let lamM := if fcmpLeaf .gt .d lpW lnW then lpW else lnW
      let axr := xrW &&& 0x7FFFFFFFFFFFFFFF#64
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d axr)) s1W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s1W) (unpackFloat .d lamM)) s2W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s2W) (unpackFloat .d x2W)) s3W ∧
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d s3W) (unpackFloat .d rhoW)) ljW ∧
      floatResultRel .d (UnpackedFloat.mul .binary64
        (unpackFloat .d denomPW) (unpackFloat .d ljW)) denW ∧
      floatResultRel .d (UnpackedFloat.div .binary64
        (unpackFloat .d tolW) (unpackFloat .d denW)) scaledW) :
    let e0 := if f64IsFinite scaledW && fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
      then scaledW else 0x3D719799812DEA11#64
    let e := if !f64IsFinite e0 || fcmpLeaf .lt .d e0 0x07B0000000000000#64
      then 0x07B0000000000000#64 else e0
    let bNew :=
      if fcmpLeaf .gt .d hiW 0#64 then
        if fcmpLeaf .gt .d e hiW then hiW else e
      else
        let ne := e ^^^ 0x8000000000000000#64
        if fcmpLeaf .lt .d ne loW then loW else ne
    f64IsFinite ljW = true ∧ 0 < f64ValRat ljW ∧
    f64IsFinite denW = true ∧ 0 < f64ValRat denW ∧
    f64IsFinite scaledW = true ∧
    f64IsFinite bNew = true ∧ f64ValRat bNew ≠ 0 ∧
    B.lo j ≤ f64ValRat bNew ∧ f64ValRat bNew ≤ B.hi j ∧
    (f64ValRat bNew).abs ≤ 1 ∧ (p : Rat) * (f64ValRat bNew).abs ≤ 1 ∧
    ((B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j) *
        (f64ValRat bNew).abs ≤
      ((3 / 2) * f64ValRat tolW + 4 * l0CardNudgeErr R) / (4 * ((p + 1 : Nat) : Rat)) := by
  have hL0 := l0_card_base_pow2_bounds R hpM
  have ⟨_, _, _, hMrHat416, hnMX2_420, _, _, _, _⟩ := hL0
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  let lamM := if fcmpLeaf .gt .d lpW lnW then lpW else lnW
  let axr := xrW &&& 0x7FFFFFFFFFFFFFFF#64
  rcases hlamM with ⟨hs1Rel, hs2Rel, hs3Rel, hljRel, hdenRel, hscRel⟩
  have hlamMF : f64IsFinite lamM = true := by dsimp only [lamM]; split <;> assumption
  have hlamMV : f64ValRat lamM = max (B.lamPos j) (B.lamNeg j) := by
    dsimp only [lamM]
    by_cases hgt : fcmpLeaf .gt .d lpW lnW = true
    · simp only [hgt, ↓reduceIte]
      have h1 := (fcmpLeaf_eq_rat_gt hlpF hlnF).mp hgt
      rw [hlpV, hlnV] at h1
      change f64ValRat lpW = if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
      rw [ite_eq_right (Rat.not_le.mpr h1), hlpV]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      have h1 : B.lamPos j ≤ B.lamNeg j :=
        Rat.not_lt.mp fun hc =>
          hgt ((fcmpLeaf_eq_rat_gt hlpF hlnF).mpr (by rw [hlpV, hlnV]; exact hc))
      change f64ValRat lnW = if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
      rw [ite_eq_left h1, hlnV]
  have hlamMNN : 0 ≤ f64ValRat lamM := by
    rw [hlamMV]; change 0 ≤ if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j
    split; exact (R.hlamNN j).2; exact (R.hlamNN j).1
  have hlamMLe : f64ValRat lamM ≤ R.M_lam := by
    rw [hlamMV]; change (if B.lamPos j ≤ B.lamNeg j then B.lamNeg j else B.lamPos j) ≤ R.M_lam
    split; exact (R.hlam j).2; exact (R.hlam j).1
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn R.hMX]; exact R.hX i j
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    unfold ratSq; exact r_abs_nn (ratSq_nonneg (B.X i j))
  have h2nu : 2 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h1 := pow2Z_mul_le r_nn r_u hn20 u64_le_pow2Z (c := -33) (by decide)
    have h2 := pow2Z_two_mul_le h1 (c := -32) (by decide)
    rw [← Rat.mul_assoc] at h2
    exact r_tr h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by decide))
  have h2ne : 2 * (n : Rat) * eta64 ≤ 1 / 16 := by
    have h1 := pow2Z_mul_le r_nn r_e hn20 eta64_le_pow2Z (c := -1055) (by decide)
    have h2 := pow2Z_two_mul_le h1 (c := -1054) (by decide)
    rw [← Rat.mul_assoc] at h2
    exact r_tr h2 (r_tr (pow2Z_le_of_le (b := -4) (by decide))
      (by rw [r_p2_neg_eq 4 16 (-4) rfl rfl rfl]; exact Rat.le_refl))
  have hcolLeX2 : B.colSq j ≤ (4 / 3) * f64ValRat x2W + 1 / 8 := by
    rw [hcolAbsEq] at hx2Err; have hcsqNN : 0 ≤ B.colSq j := normSq_nonneg _
    have hm := r_mr h2nu hcsqNN
    have hlo := (rat_abs_le_iff.mp hx2Err).1
    have h1 : B.colSq j - ((1 / 4) * B.colSq j + 1 / 16) ≤ f64ValRat x2W := by
      have h1a := r_al (c := B.colSq j) hlo
      rw [show B.colSq j + (f64ValRat x2W - B.colSq j) = f64ValRat x2W by
        rw [Rat.add_comm, r_add_sub_cancel], ← Rat.sub_eq_add_neg] at h1a
      exact r_tr (r_sub Rat.le_refl (r_add hm h2ne)) h1a
    have h34 : (3 / 4) * B.colSq j ≤ f64ValRat x2W + 1 / 16 := by
      have h := r_ar (c := (1 / 16 : Rat)) h1
      rwa [show B.colSq j - (1 / 4 * B.colSq j + 1 / 16) + 1 / 16 = (3 / 4) * B.colSq j by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc, Rat.add_assoc, Rat.neg_add_cancel,
          Rat.add_zero, ← Rat.sub_eq_add_neg,
          show B.colSq j - 1 / 4 * B.colSq j = (1 - 1 / 4) * B.colSq j by
            rw [r_sub_mul, Rat.one_mul],
          r_nsub_q 1 1 4 3 rfl]] at h
    have h43 := r_ml h34 (r_qnn 4 3 rfl)
    rw [← Rat.mul_assoc, r_qmul_q 4 3 3 4 1 1 rfl, r_qeq_n 1 1 1 rfl, Rat.one_mul,
      Rat.mul_add, r_qmul_q 4 3 1 16 1 12 rfl] at h43
    exact r_tr h43 (r_al (r_qle 1 12 1 8 rfl))
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0LeafMrHat R := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [r_add_sub_cancel] at htri
    have hres := (regime_res_abs_le_Mr R hβBox i).2
    have hδLe : l0LeafDeltaR0 R ≤ l0LeafDeltaRMax R := by
      unfold l0LeafDeltaR0 l0LeafDeltaRMax
      exact r_add (r_mr (r_mr (r_mr (r_nle 4 24 rfl) r_nn) r_u) R.M_r_nonneg)
        (r_mr (r_mr (r_nle 4 12 rfl) r_nn) r_e)
    unfold l0LeafMrHat; rw [Rat.add_comm R.M_r]; exact r_tr htri (r_add (r_tr (hrRef i) hδLe) hres)
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0LeafMrHat R := by
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (hrHat i)
  have hxrDriftErr :
      (dot (B.col j) rVec - B.corr β j).abs ≤ (n : Rat) * R.M_X * l0LeafDeltaR0 R := by
    unfold BwenProblem.corr dot BwenProblem.col
    rw [← finSum_sub, finSum_congr (g := fun i => B.X i j * (rVec i - B.res β i))
      (fun i => (r_mul_sub _ _ _).symm)]
    refine r_tr (finSum_abs_le _) ?_
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrRef i)
  let errXr := 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R + 2 * (n : Rat) * eta64 +
    (n : Rat) * R.M_X * l0LeafDeltaR0 R
  have hxrTotErr : (f64ValRat xrW - B.corr β j).abs ≤ errXr := by
    have htri := rat_abs_add_le
      (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    rw [show f64ValRat xrW - dot (B.col j) rVec + (dot (B.col j) rVec - B.corr β j) =
      f64ValRat xrW - B.corr β j by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          show f64ValRat xrW + -dot (B.col j) rVec + (dot (B.col j) rVec + -B.corr β j) =
            f64ValRat xrW + (-dot (B.col j) rVec + dot (B.col j) rVec) + -B.corr β j by ac_rfl,
          Rat.neg_add_cancel, Rat.add_zero]] at htri
    have hm : 2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
        2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R) :=
      r_ml hxrAbsSum (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_u)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R) =
      2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0LeafMrHat R by ac_rfl] at hm
    exact r_tr htri (r_add (r_tr hxrErr (r_ar hm)) hxrDriftErr)
  have haxrF : f64IsFinite axr = true := by dsimp only [axr]; rw [f64IsFinite_fabs]; exact hxrF
  have haxrV : f64ValRat axr = (f64ValRat xrW).abs := f64ValRat_fabs xrW
  have haxrNN : 0 ≤ f64ValRat axr := by rw [haxrV]; exact rat_abs_nonneg _
  have hrhoNN : 0 ≤ f64ValRat rhoW := hrhoV ▸ B.hrho j
  have hnxrNN : 0 ≤ (n : Rat) * R.M_X * l0LeafMrHat R :=
    r_mn (r_mn r_nn R.hMX) (l0LeafMrHat_nonneg R)
  have hnx2NN : 0 ≤ (n : Rat) * ratSq R.M_X := r_mn r_nn (ratSq_nonneg R.M_X)
  have haxrLe : f64ValRat axr ≤ (5 / 4) * ((n : Rat) * R.M_X * l0LeafMrHat R) + 1 / 16 := by
    rw [haxrV]
    have hdotAbs : (dot (B.col j) rVec).abs ≤ (n : Rat) * R.M_X * l0LeafMrHat R := by
      unfold dot BwenProblem.col; exact r_tr (finSum_abs_le _) hxrAbsSum
    have ht := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec)
    rw [r_add_sub_cancel] at ht
    have hm : 2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
        2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0LeafMrHat R) :=
      r_ml hxrAbsSum (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_u)
    have hm2 := r_mr h2nu hnxrNN
    refine r_tr ht (r_tr (r_add (r_tr hxrErr (r_add (r_tr hm hm2) h2ne)) hdotAbs) ?_)
    rw [show 1 / 4 * ((n : Rat) * R.M_X * l0LeafMrHat R) + 1 / 16 +
        (n : Rat) * R.M_X * l0LeafMrHat R =
      (1 + 1 / 4) * ((n : Rat) * R.M_X * l0LeafMrHat R) + 1 / 16 by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl, r_nadd_q 1 1 4 5 rfl]
    exact Rat.le_refl
  have hx2Le : f64ValRat x2W ≤ (5 / 4) * ((n : Rat) * ratSq R.M_X) + 1 / 16 := by
    rw [hcolAbsEq] at hx2Err
    have hm : 2 * (n : Rat) * u64 * B.colSq j ≤ 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) :=
      r_ml hcolLe (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_u)
    have hm2 := r_mr h2nu hnx2NN
    have hhi := r_al (c := B.colSq j) (rat_abs_le_iff.mp hx2Err).2
    rw [show B.colSq j + (f64ValRat x2W - B.colSq j) = f64ValRat x2W by
      rw [Rat.add_comm, r_add_sub_cancel]] at hhi
    refine r_tr hhi (r_tr (r_add hcolLe (r_add (r_tr hm hm2) h2ne)) ?_)
    rw [show (n : Rat) * ratSq R.M_X + (1 / 4 * ((n : Rat) * ratSq R.M_X) + 1 / 16) =
      (1 + 1 / 4) * ((n : Rat) * ratSq R.M_X) + 1 / 16 by
        rw [Rat.add_mul, Rat.one_mul, ← Rat.add_assoc], r_nadd_q 1 1 4 5 rfl]
    exact Rat.le_refl
  have hNudge638 : l0CardNudgeLMax R ≤ pow2Z 638 := by
    unfold l0CardNudgeLMax
    have h1 := pow2Z_mul_le r_nn R.hMX hn20 R.hNoOverflow.1 (c := 220) (by decide)
    have h2 := pow2Z_mul_le (r_mn r_nn R.hMX) (l0LeafMrHat_nonneg R) h1 hMrHat416 (c := 636)
      (by decide)
    have h3 : (1 : Rat) ≤ pow2Z 200 := r_p2_one_le rfl
    have h4 := pow2Z_sum_le h3 R.hNoOverflow.2.2.2.1 (k := 200) (c := 201)
      (by decide) (by decide) (by decide)
    have h5 := pow2Z_sum_le hnMX2_420 R.hNoOverflow.2.2.2.2.1 (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
    have h6 := pow2Z_sum_le h4 h5 (k := 421) (c := 422) (by decide) (by decide) (by decide)
    have h7 := pow2Z_sum_le h2 h6 (k := 636) (c := 637) (by decide) (by decide) (by decide)
    have hrew : 1 + (n : Rat) * R.M_X * l0LeafMrHat R + R.M_lam + (n : Rat) * ratSq R.M_X + R.M_ρ =
        (n : Rat) * R.M_X * l0LeafMrHat R +
          ((1 + R.M_lam) + ((n : Rat) * ratSq R.M_X + R.M_ρ)) := by
      ac_rfl
    rw [hrew]; exact r_tr h7 (pow2Z_le_of_le (by decide))
  have h1sNN : 0 ≤ l0CardNudgeLMax R := by
    unfold l0CardNudgeLMax
    exact r_an (r_an (r_an (r_an (r_nle 0 1 rfl) hnxrNN) R.hMlam) hnx2NN) R.hMρ
  have hM639 : (4 / 3) * l0CardNudgeLMax R ≤ pow2Z 639 :=
    r_tr (r_mr (r_qle_n 4 3 2 rfl) h1sNN) (pow2Z_two_mul_le hNudge638 (c := 639) (by decide))
  let S := 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW
  have hrawLe : S ≤ (4 / 3) * l0CardNudgeLMax R := by
    have hrhoLe : f64ValRat rhoW ≤ R.M_ρ := hrhoV ▸ R.hrhoHi j
    dsimp only [S]; unfold l0CardNudgeLMax
    have h1 : 1 + f64ValRat axr + f64ValRat lamM + f64ValRat x2W + f64ValRat rhoW ≤
        (9 / 8) + (5 / 4) * ((n : Rat) * R.M_X * l0LeafMrHat R) + R.M_lam +
          (5 / 4) * ((n : Rat) * ratSq R.M_X) + R.M_ρ := by
      have ha := r_add (r_add (r_add (r_al (c := 1) haxrLe) hlamMLe) hx2Le) hrhoLe
      refine r_tr ha ?_
      rw [show 1 + (5 / 4 * ((n : Rat) * R.M_X * l0LeafMrHat R) + 1 / 16) + R.M_lam +
          (5 / 4 * ((n : Rat) * ratSq R.M_X) + 1 / 16) + R.M_ρ =
        (1 + (1 / 16 + 1 / 16)) + 5 / 4 * ((n : Rat) * R.M_X * l0LeafMrHat R) + R.M_lam +
          5 / 4 * ((n : Rat) * ratSq R.M_X) + R.M_ρ by ac_rfl,
        r_qadd_q 1 16 1 16 1 8 rfl, r_nadd_q 1 1 8 9 rfl]
      exact Rat.le_refl
    refine r_tr h1 ?_
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_one]
    exact r_add (r_add (r_add (r_add (r_qle 9 8 4 3 rfl) (r_mr (r_qle 5 4 4 3 rfl) hnxrNN))
      (r_1le_mul (r_nle_q 1 4 3 rfl) R.hMlam))
      (r_mr (r_qle 5 4 4 3 rfl) hnx2NN))
      (r_1le_mul (r_nle_q 1 4 3 rfl) R.hMρ)
  have ⟨hljF, hljNN, hljLo, hljHi⟩ := nudge_sum4_bounds (M := (4 / 3) * l0CardNudgeLMax R)
    (r_mn (r_qnn 4 3 rfl) h1sNN) hM639 haxrF haxrNN hlamMF hlamMNN hx2F hx2NN hrhoF hrhoNN hrawLe
    hs1Rel hs2Rel hs3Rel hljRel
  have hS1 : 1 ≤ S := by
    dsimp only [S]
    exact r_tr (r_le_add_r haxrNN) (r_tr (r_le_add_r hlamMNN)
      (r_tr (r_le_add_r hx2NN) (r_le_add_r hrhoNN)))
  have hljPos : 0 < f64ValRat ljW :=
    rat_lt_of_lt_of_le (r_qpos 15 16 rfl)
      (r_tr (by have h := r_ml hS1 (r_qnn 15 16 rfl); rwa [Rat.mul_one] at h) hljLo)
  have ⟨hdenF, hdenPos, hscF, hscGeMin, hprodRaw⟩ := nudge_div_step R hpM (S := S)
    hS1 hrawLe hM639 hljF hljNN hljLo hljHi hdenPF hdenPV htolF htolMin hdenRel hscRel
  let e0 := if f64IsFinite scaledW && fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64
    then scaledW else 0x3D719799812DEA11#64
  let e := if !f64IsFinite e0 || fcmpLeaf .lt .d e0 0x07B0000000000000#64
    then 0x07B0000000000000#64 else e0
  have he0F : f64IsFinite e0 = true := by
    dsimp only [e0]; split; exact hscF; exact f64IsFinite_1e12
  have he0Bds : l0CardMinNudge ≤ f64ValRat e0 ∧ f64ValRat e0 ≤ f64ValRat scaledW ∧
      f64ValRat e0 ≤ pow2Z (-39) := by
    have ⟨h12Lo, h12Hi⟩ := f64ValRat_1e12_bounds
    dsimp only [e0]
    by_cases hlt : fcmpLeaf .lt .d scaledW 0x3D719799812DEA11#64 = true
    · simp only [hscF, hlt, Bool.and_self, ↓reduceIte]
      have hltR := (fcmpLeaf_eq_rat_lt hscF f64IsFinite_1e12).mp hlt
      exact ⟨hscGeMin, Rat.le_refl, r_tr (Rat.le_of_lt hltR) h12Hi⟩
    · simp only [hscF, hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hgeR : f64ValRat 0x3D719799812DEA11#64 ≤ f64ValRat scaledW :=
        Rat.not_lt.mp fun hc => hlt ((fcmpLeaf_eq_rat_lt hscF f64IsFinite_1e12).mpr hc)
      exact ⟨h12Lo, hgeR, h12Hi⟩
  have heEq : e = e0 := by
    dsimp only [e]
    have hnotLt : fcmpLeaf .lt .d e0 0x07B0000000000000#64 = false := by
      cases h : fcmpLeaf .lt .d e0 0x07B0000000000000#64 with
      | false => rfl
      | true =>
        have hlt := (fcmpLeaf_eq_rat_lt he0F f64IsFinite_minNudge).mp h
        rw [f64ValRat_minNudge] at hlt; exact absurd he0Bds.1 (Rat.not_le.mpr hlt)
    simp [he0F, hnotLt]
  have heF : f64IsFinite e = true := heEq ▸ he0F
  have hePos : 0 < f64ValRat e := by
    rw [heEq]; exact rat_lt_of_lt_of_le (pow2Z_pos (-900)) he0Bds.1
  have heLeSc : f64ValRat e ≤ f64ValRat scaledW := heEq ▸ he0Bds.2.1
  have heLe39 : f64ValRat e ≤ pow2Z (-39) := heEq ▸ he0Bds.2.2
  have h1pLe1 : (p : Rat) * pow2Z (-39) ≤ 1 := by
    have h1 := pow2Z_mul_le r_nn (Rat.le_of_lt (pow2Z_pos (-39))) hp14 Rat.le_refl (c := 0)
      (by decide)
    rwa [pow2Z_zero] at h1
  have h39Le1 : pow2Z (-39) ≤ 1 := r_p2_le1 rfl
  let bNew :=
    if fcmpLeaf .gt .d hiW 0#64 then
      if fcmpLeaf .gt .d e hiW then hiW else e
    else
      let ne := e ^^^ 0x8000000000000000#64
      if fcmpLeaf .lt .d ne loW then loW else ne
  obtain ⟨hbF, hbNe, hbLo, hbHi, hbAbsE, hbAbsMb⟩ :=
    nudge_bnew_props R j h0in hnotZ hloF hloV hhiF hhiV heF hePos
  have hbAbs1 : (f64ValRat bNew).abs ≤ 1 := r_tr hbAbsE (r_tr heLe39 h39Le1)
  have hpbAbs1 : (p : Rat) * (f64ValRat bNew).abs ≤ 1 :=
    r_tr (r_ml (r_tr hbAbsE heLe39) r_nn) h1pLe1
  have hLexactLe : (B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j ≤
      (4 / 3) * S + errXr := by
    have hcorrLe : (B.corr β j).abs ≤ f64ValRat axr + errXr := by
      have ht := rat_abs_add_le (B.corr β j - f64ValRat xrW) (f64ValRat xrW)
      rw [r_add_sub_cancel] at ht
      have hsym : (B.corr β j - f64ValRat xrW).abs = (f64ValRat xrW - B.corr β j).abs := by
        rw [← r_neg_sub, rat_abs_neg]
      rw [hsym, ← haxrV] at ht; rw [Rat.add_comm]; exact r_tr ht (r_ar hxrTotErr)
    dsimp only [S]; rw [← hlamMV, ← hrhoV]
    have hsum1 := r_add (r_add (r_add hcorrLe (Rat.le_refl (a := f64ValRat lamM))) hcolLeX2)
      (Rat.le_refl (a := f64ValRat rhoW))
    refine r_tr hsum1 ?_
    rw [show f64ValRat axr + errXr + f64ValRat lamM + ((4 / 3) * f64ValRat x2W + 1 / 8) +
        f64ValRat rhoW =
      (1 / 8 + f64ValRat axr + f64ValRat lamM + (4 / 3) * f64ValRat x2W + f64ValRat rhoW) +
        errXr by ac_rfl,
      Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_one]
    exact r_ar (r_add (r_add (r_add (r_add (r_qle 1 8 4 3 rfl)
      (r_1le_mul (r_nle_q 1 4 3 rfl) haxrNN))
      (r_1le_mul (r_nle_q 1 4 3 rfl) hlamMNN)) Rat.le_refl)
      (r_1le_mul (r_nle_q 1 4 3 rfl) hrhoNN))
  have h1 := r_mr hLexactLe (rat_abs_nonneg (f64ValRat bNew))
  have h2 := r_ml (r_tr hbAbsE heLeSc) (r_mn (r_qnn 4 3 rfl) (r_tr (r_nle 0 1 rfl) hS1))
  have herrNN : 0 ≤ errXr := r_tr (rat_abs_nonneg _) hxrTotErr
  have h3 := r_ml hbAbsMb herrNN
  have h4 : errXr * R.M_β = 4 * l0CardNudgeErr R / (4 * ((p + 1 : Nat) : Rat)) := by
    unfold l0CardNudgeErr; dsimp only [errXr]
    have h4pNe : 4 * ((p + 1 : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_mul_pos (r_nlt 0 4 rfl) (Rat.natCast_pos.mpr (Nat.succ_pos _)))
    rw [show 4 * (((p + 1 : Nat) : Rat) * errXr * R.M_β) =
      (errXr * R.M_β) * (4 * ((p + 1 : Nat) : Rat)) by ac_rfl, Rat.mul_div_cancel h4pNe]
  refine ⟨hljF, hljPos, hdenF, hdenPos, hscF, hbF, hbNe, hbLo, hbHi, hbAbs1, hpbAbs1, ?_⟩
  refine r_tr h1 ?_
  rw [Rat.add_mul]
  refine r_tr (r_add h2 h3) ?_
  have h2' : (4 / 3) * S * f64ValRat scaledW ≤
      (3 / 2) * f64ValRat tolW / (4 * ((p + 1 : Nat) : Rat)) := by
    rw [Rat.mul_assoc]
    refine r_tr (r_ml hprodRaw (r_qnn 4 3 rfl)) ?_
    rw [Rat.div_def ((9 / 8) * f64ValRat tolW), Rat.div_def ((3 / 2) * f64ValRat tolW),
      ← Rat.mul_assoc (4 / 3), ← Rat.mul_assoc (4 / 3), r_qmul_q 4 3 9 8 3 2 rfl]
    exact Rat.le_refl
  rw [h4]; refine r_tr (r_ar h2') ?_
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]; exact Rat.le_refl

/-- Combines `l0_card_nudge_coord_step` across all `p` coords via `bwen_nudge_obj_increase_le`! -/
theorem l0_card_nudge_obj_le {n p : Nat} (B : BwenProblem n p) (R : BwenBoxRegime B)
    {β β' : RVec p} {tol : Rat} (htol : 0 ≤ tol)
    (hZeroOrEq : ∀ j : Fin p, β' j = β j ∨ β j = 0)
    (hBound : ∀ j : Fin p, β' j ≠ β j →
      (β' j).abs ≤ 1 ∧ (p : Rat) * (β' j).abs ≤ 1 ∧
      ((B.corr β j).abs + max (B.lamPos j) (B.lamNeg j) + B.colSq j + B.rho j) * (β' j).abs ≤
        ((3 / 2) * tol + 4 * l0CardNudgeErr R) / (4 * ((p + 1 : Nat) : Rat))) :
    B.obj β' - B.obj β ≤ (3 / 8) * tol + l0CardNudgeErr R := by
  have hnn : 0 ≤ (3 / 2) * tol + 4 * l0CardNudgeErr R :=
    r_an (r_mn (r_qnn 3 2 rfl) htol) (r_mn (r_nle 0 4 rfl) (l0CardNudgeErr_nonneg R))
  have h := bwen_nudge_obj_increase_le B (tol := (3 / 2) * tol + 4 * l0CardNudgeErr R) hnn
    hZeroOrEq hBound
  refine r_tr h ?_
  rw [Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def,
    show 4 * l0CardNudgeErr R / 4 = l0CardNudgeErr R by
      rw [Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt (r_nlt 0 4 rfl))],
    show (3 / 2) * tol / 4 = (3 / 8) * tol by
      rw [Rat.div_def, show (3 / 2) * tol * 4⁻¹ = ((3 / 2) * (1 / 4)) * tol by
        rw [Rat.div_def 1 4, Rat.one_mul]; ac_rfl, r_qmul_q 3 2 1 4 3 8 rfl]]
  exact Rat.le_refl

#assert_std3 l0_card_early_stop_dual_gap
#assert_std3 l0_card_nudge_coord_step
#assert_std3 l0_card_nudge_obj_le

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafNudgeMath
