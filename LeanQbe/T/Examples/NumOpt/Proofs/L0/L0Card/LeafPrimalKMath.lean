/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafPrimalKMath`: Support-`K` Outward Primal Interval Math (`<= std3`)

Pure rational & binary64 outward-rounding error bounds (zero C0 stepping, zero `sorry`, `<= std3`)
for the sparse column-major interval `bwen_l0_card_primal_upper` proof in `LeafPrimalKComp.lean`.
Works for all `0 ≤ K ≤ p` and all `Rg.ρMin ≥ 0` (including `ρ = 0` Pure BSS).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

@[expose] public section

def puDeltaRStep (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  10 * u64 * l0LeafMrK K M_y M_X M_β + 10 * eta64

def puPen0 (M_β M_lam M_ρ : Rat) : Rat :=
  M_lam * M_β + (1 / 2) * M_ρ * ratSq M_β

def puPenStep (K : Nat) (M_β M_lam M_ρ : Rat) : Rat :=
  let m0 := puPen0 M_β M_lam M_ρ
  24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * M_ρ) * eta64

def puL0Step (K : Nat) (M_lam0 : Rat) : Rat :=
  5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64

def puR2Max (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  let mr := l0LeafMrK K M_y M_X M_β
  let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
  ratSq (mr + dr)

def puFitRowAct (K : Nat) (M_X M_y M_β : Rat) : Rat :=
  let mr := l0LeafMrK K M_y M_X M_β
  let dra := (K : Rat) * puDeltaRStep K M_X M_y M_β
  2 * mr * dra + ratSq dra + 4 * u64 * puR2Max K M_X M_y M_β + 4 * eta64

def puFitAddStep (n K : Nat) (M_X M_y M_β : Rat) : Rat :=
  5 * u64 * ((n : Rat) * puR2Max K M_X M_y M_β) + 5 * eta64

end

public section

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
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
private theorem r_add4 {a1 b1 a2 b2 a3 b3 a4 b4 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) : a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 + b4 :=
  r_add_le (r_add3 h1 h2 h3) h4
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := r_ar (c := a) h
  rwa [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
private theorem r_le_sub_of_add_le {a b c : Rat} (h : a + b ≤ c) : b ≤ c - a := by
  have h1 := r_sub_le h (Rat.le_refl (a := a))
  rwa [Rat.add_comm a b, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem r_sub_le_add_comm {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  rw [Rat.add_comm] at h; exact Rat.sub_right_le_iff_le_add.mpr h
private theorem r_le_add_comm_of_sub {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  rw [Rat.add_comm]; exact Rat.sub_right_le_iff_le_add.mp h
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
private theorem r_sub_swap {a b c : Rat} (h : a - b ≤ c) : a - c ≤ b := by
  have h1 := r_sub_le (Rat.le_refl (a := a)) h
  rwa [show a - (a - b) = b by
    rw [Rat.sub_eq_add_neg a (a - b), r_neg_sub, Rat.sub_eq_add_neg b a,
      show a + (b + -a) = (a + -a) + b by ac_rfl, Rat.add_neg_cancel, Rat.zero_add]] at h1
private theorem r_abs_nn {a : Rat} (h : 0 ≤ a) : a.abs = a := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_le_one_mul {a b : Rat} (h1 : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  have h := r_mr h1 hb; rwa [Rat.one_mul] at h
private theorem r_one_le_mul {a b : Rat} (h1 : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have h := r_mr h1 hb; rwa [Rat.one_mul] at h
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
  change ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.div_def, show (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (d : Rat)⁻¹) =
      ((a : Rat) * (c : Rat)) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) by ac_rfl,
    ← r_inv_mul (r_nat_ne hb) (r_nat_ne hd), ← Rat.div_def, ← Rat.natCast_mul, ← Rat.natCast_mul]
  have hbd : Nat.ble 1 (b * d) = true :=
    Nat.ble_eq.mpr (Nat.mul_pos (Nat.le_of_ble_eq_true hb) (Nat.le_of_ble_eq_true hd))
  exact r_qeq_q (a * c) (b * d) e f
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hbd, hf⟩, heq⟩)
private theorem r_nmul_q_q (c a b e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && (c * a * f == e * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat e / OfNat.ofNat f := by
  have ⟨h1, heq⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp h1
  change (c : Rat) * ((a : Rat) / (b : Rat)) = (e : Rat) / (f : Rat)
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, ← Rat.natCast_mul]
  exact r_qeq_q (c * a) b e f (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb, hf⟩, heq⟩)
private theorem r_qmul_n_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && (c * a * f == e * b)) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * OfNat.ofNat c = OfNat.ofNat e / OfNat.ofNat f := by
  rw [Rat.mul_comm]; exact r_nmul_q_q c a b e f h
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
private theorem r_sq_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : ratSq a ≤ ratSq b :=
  rat_sq_le_sq_of_abs_le (by rw [r_abs_nn ha, r_abs_nn (r_tr ha hab)]; exact hab)
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a,
    show a * a + a * b + (a * b + b * b) = a * a + (a * b + a * b) + b * b by ac_rfl,
    ← r_two_mul (a * b), Rat.mul_assoc]
private theorem r_4u_nn : (0 : Rat) ≤ 4 * u64 := r_mn (r_nle 0 4 rfl) r_u_nn
private theorem r_nat_s1 (c : Nat) (x : Rat) : ((c + 1 : Nat) : Rat) * x = (c : Rat) * x + x := by
  rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
private theorem r_add_q4 (x : Rat) : x + (1 / 4) * x = (5 / 4) * x := by
  rw [← r_nadd_q 1 1 4 5 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_4u_q4 (x : Rat) : 4 * u64 * ((1 / 4) * x) = u64 * x := by
  rw [show 4 * u64 * ((1 / 4) * x) = (4 * (1 / 4)) * (u64 * x) by ac_rfl,
    r_nmul_q 4 1 4 1 rfl, Rat.one_mul]
private theorem r_4u_p1 (x : Rat) : 4 * u64 * x + u64 * x = 5 * u64 * x := by
  rw [← r_nadd 4 1 5 rfl, Rat.add_mul, Rat.one_mul, Rat.add_mul]
private theorem pow2Z_mul4_le {x : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hkc : k + 2 ≤ c) :
    4 * x ≤ pow2Z c := by
  have h1 : 4 * pow2Z k = pow2Z (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by rw [Int.add_assoc]; rfl, pow2Z_add_one, pow2Z_add_one,
      ← Rat.mul_assoc, r_nmul 2 2 4 rfl]
  exact r_tr (r_ml hx (r_nle 0 4 rfl)) (h1 ▸ pow2Z_le_of_le hkc)
private theorem pow2Z_one_le {k : Int} (hk : 0 ≤ k) : (1 : Rat) ≤ pow2Z k := by
  rw [← pow2Z_zero]; exact pow2Z_le_of_le hk
private theorem r_p2_sum3 {x y z : Rat} {k c : Int} (hx : x ≤ pow2Z k) (hy : y ≤ pow2Z k)
    (hz : z ≤ pow2Z k) (hkc : k + 2 ≤ c) : x + y + z ≤ pow2Z c := by
  have h34 : pow2Z k + pow2Z k + pow2Z k ≤ 4 * pow2Z k := by
    rw [← r_nadd 3 1 4 rfl, ← r_nadd 2 1 3 rfl, ← r_nadd 1 1 2 rfl,
      Rat.add_mul, Rat.add_mul, Rat.add_mul, Rat.one_mul]
    exact r_le_add_r (Rat.le_of_lt (pow2Z_pos k))
  exact r_tr (r_add3 hx hy hz) (r_tr h34 (pow2Z_mul4_le Rat.le_refl hkc))
private theorem card_u64_small : 400000000 * u64 ≤ (1 : Rat) / 16 := by
  have h1 : (400000000 : Rat) ≤ pow2Z ((29 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 29]; exact r_nle 400000000 (2 ^ 29) rfl
  have hm := r_mr h1 r_u_nn; unfold u64 at hm ⊢; rw [← pow2Z_add] at hm
  have h4 : pow2Z ((4 : Nat) : Int) * pow2Z (-4) = 1 := by rw [← pow2Z_add]; exact pow2Z_zero
  rw [pow2Z_ofNat_eq 4] at h4
  have h3 : pow2Z (-4) = (1 : Rat) / 16 := by
    have hm1 := congrArg ((1 / 16 : Rat) * ·) (show (16 : Rat) * pow2Z (-4) = 1 from h4)
    rwa [← Rat.mul_assoc, r_qmul_n 1 16 16 1 rfl, Rat.one_mul, Rat.mul_one] at hm1
  exact r_tr (show ((29 : Nat) : Int) + (-53 : Int) = -24 by decide ▸ hm)
    (h3 ▸ pow2Z_le_of_le (by decide))
private theorem card_cu_le {c b : Rat} (h : c ≤ 6400000000 * b) (hb : 0 ≤ b) : c * u64 ≤ b := by
  have h64 : 6400000000 * u64 ≤ 1 := by
    have hm := r_ml card_u64_small (r_nle 0 16 rfl)
    rwa [← Rat.mul_assoc, r_nmul 16 400000000 6400000000 rfl, r_nmul_q 16 1 16 1 rfl] at hm
  exact r_tr (r_mr h r_u_nn) (by
    rw [show 6400000000 * b * u64 = (6400000000 * u64) * b by ac_rfl]; exact r_le_one_mul h64 hb)
private theorem card_cu_q (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (6400000000 * c * b)) = true) :
    (OfNat.ofNat (α := Rat) a / OfNat.ofNat b) * u64 ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  refine card_cu_le ?_ (r_qnn c d hd)
  rw [r_nmul_q_q 6400000000 c d (6400000000 * c) d
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd, hd⟩, beq_iff_eq.mpr rfl⟩)]
  exact r_qle a b (6400000000 * c) d
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb, hd⟩, h3⟩)
private theorem card_cu_n (a c d : Nat)
    (h : (Nat.ble 1 d && Nat.ble (a * d) (6400000000 * c)) = true) :
    OfNat.ofNat (α := Rat) a * u64 ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨hd, h3⟩ := Bool.and_eq_true_iff.mp h
  have h1 := card_cu_q a 1 c d (Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, hd⟩, by rwa [Nat.mul_one]⟩)
  rwa [r_qeq_n a 1 a (Bool.and_eq_true_iff.mpr ⟨rfl, beq_iff_eq.mpr (Nat.mul_one a).symm⟩)] at h1
private theorem card_cu_nn (a c : Nat) (h : Nat.ble a (6400000000 * c) = true) :
    OfNat.ofNat (α := Rat) a * u64 ≤ OfNat.ofNat c :=
  card_cu_le (by rw [r_nmul 6400000000 c (6400000000 * c) (beq_iff_eq.mpr rfl)]; exact r_nle a _ h)
    (r_nle 0 c rfl)
private theorem card_eta64_le_neg1000 : eta64 ≤ pow2Z (-1000) := by
  unfold eta64; exact pow2Z_le_of_le (by decide)
private theorem card_eta64_small (c : Nat) (hc : c ≤ 10000000) : (c : Rat) * eta64 ≤ 1 / 512 := by
  have h1 : (c : Rat) ≤ pow2Z ((24 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 24]
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans hc (by decide : 10000000 ≤ 2 ^ 24))
  have hm := rat_mul_le_mul r_nn r_e_nn h1 card_eta64_le_neg1000; rw [← pow2Z_add] at hm
  have h9 : pow2Z ((9 : Nat) : Int) * pow2Z (-9) = 1 := by rw [← pow2Z_add]; exact pow2Z_zero
  rw [pow2Z_ofNat_eq 9] at h9
  have h3 : pow2Z (-9) = (1 : Rat) / 512 := by
    have hm1 := congrArg ((1 / 512 : Rat) * ·) (show (512 : Rat) * pow2Z (-9) = 1 from h9)
    rwa [← Rat.mul_assoc, r_qmul_n 1 512 512 1 rfl, Rat.one_mul, Rat.mul_one] at hm1
  exact r_tr hm (h3 ▸ pow2Z_le_of_le (by decide))
private theorem card_ce_le {c b : Rat} (h : c ≤ 5120000000 * b) (hb : 0 ≤ b) : c * eta64 ≤ b := by
  have h512 : 5120000000 * eta64 ≤ 1 := by
    have hm := r_ml (card_eta64_small 10000000 (Nat.le_refl _)) (r_nle 0 512 rfl)
    rwa [← Rat.mul_assoc, show (512 : Rat) * ((10000000 : Nat) : Rat) = 5120000000 from
      r_nmul 512 10000000 5120000000 rfl, r_nmul_q 512 1 512 1 rfl] at hm
  exact r_tr (r_mr h r_e_nn) (by
    rw [show 5120000000 * b * eta64 = (5120000000 * eta64) * b by ac_rfl]
    exact r_le_one_mul h512 hb)
private theorem card_ce_nn (a c : Nat) (h : Nat.ble a (5120000000 * c) = true) :
    OfNat.ofNat (α := Rat) a * eta64 ≤ OfNat.ofNat c :=
  card_ce_le (by rw [r_nmul 5120000000 c (5120000000 * c) (beq_iff_eq.mpr rfl)]; exact r_nle a _ h)
    (r_nle 0 c rfl)
private theorem card_mu_q {m M : Nat} (hm : m ≤ M) (a c d : Nat)
    (h : (Nat.ble 1 d && Nat.ble (a * M * d) (6400000000 * c)) = true) :
    OfNat.ofNat (α := Rat) a * (m : Rat) * u64 ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have h1 := r_mr (r_ml (Rat.natCast_le_natCast.mpr hm) (r_nle 0 a rfl)) r_u_nn
  change _ ≤ ((a : Rat) * (M : Rat)) * u64 at h1; rw [← Rat.natCast_mul] at h1
  exact r_tr h1 (card_cu_n (a * M) c d h)
private theorem card_mu_nn {m M : Nat} (hm : m ≤ M) (a c : Nat)
    (h : Nat.ble (a * M) (6400000000 * c) = true) :
    OfNat.ofNat (α := Rat) a * (m : Rat) * u64 ≤ OfNat.ofNat c := by
  have h1 := r_mr (r_ml (Rat.natCast_le_natCast.mpr hm) (r_nle 0 a rfl)) r_u_nn
  change _ ≤ ((a : Rat) * (M : Rat)) * u64 at h1; rw [← Rat.natCast_mul] at h1
  exact r_tr h1 (card_cu_nn (a * M) c h)
private theorem card_me_nn {m M : Nat} (hm : m ≤ M) (a c : Nat)
    (h : Nat.ble (a * M) (5120000000 * c) = true) :
    OfNat.ofNat (α := Rat) a * (m : Rat) * eta64 ≤ OfNat.ofNat c := by
  have h1 := r_mr (r_ml (Rat.natCast_le_natCast.mpr hm) (r_nle 0 a rfl)) r_e_nn
  change _ ≤ ((a : Rat) * (M : Rat)) * eta64 at h1; rw [← Rat.natCast_mul] at h1
  exact r_tr h1 (card_ce_nn (a * M) c h)
private theorem card_MrE_le {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    Rg.M_ρ * eta64 ≤ 1 := by
  have h1 := rat_mul_le_mul Rg.hMρ r_e_nn Rg.hNoOverflow.2.2.2.2.1 card_eta64_le_neg1000
  rw [← pow2Z_add] at h1; exact r_tr h1 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))

theorem pu_mrK_nonneg (K : Nat) {M_X M_y M_β : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMβ : 0 ≤ M_β) : 0 ≤ l0LeafMrK K M_y M_X M_β :=
  r_an hMy (r_mn (r_mn r_nn hMX) hMβ)

private theorem card_mr_dra_sq {n p : Nat} (K : Nat) {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
    let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
    ratSq mr + 2 * mr * dra + ratSq dra ≤ puR2Max K Rg.M_X Rg.M_y Rg.M_β := by
  intro mr dra
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hdraNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  rw [← r_sq_add mr dra]; unfold puR2Max
  refine r_sq_mono (r_an hMrNN hdraNN) (r_al (r_ml ?_ r_nn))
  unfold puDeltaRStep
  exact r_add_le (r_mr (r_mr (r_nle 10 20 rfl) r_u_nn) hMrNN) (r_mr (r_nle 10 20 rfl) r_e_nn)

theorem pu_mrK_le_Mr {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ Rg.M_r := by
  unfold l0LeafMrK BwenBoxRegime.M_r
  have h1 := r_mr (Rat.natCast_le_natCast.mpr hKp) (r_mn Rg.hMX Rg.hMβ)
  rw [Rat.mul_assoc, Rat.mul_assoc]
  exact r_al h1

theorem pu_mrK_le_pow415 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β ≤ pow2Z 415 :=
  Rat.le_trans (pu_mrK_le_Mr Rg hKp) (l0_card_base_pow2_bounds Rg hpMax).1

theorem pu_pen0_bounds {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B) :
    0 ≤ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ ∧ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ ≤ pow2Z 602 ∧
    ratSq Rg.M_β ≤ pow2Z 400 := by
  have hβ200 : Rg.M_β ≤ pow2Z 200 := Rg.hNoOverflow.2.2.1
  have hlam200 : Rg.M_lam ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.1
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hβSq400 : ratSq Rg.M_β ≤ pow2Z 400 := by
    have h1 := r_sq_mono Rg.hMβ hβ200
    have h400 : ratSq (pow2Z 200) = pow2Z 400 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rwa [h400] at h1
  refine ⟨r_an (r_mn Rg.hMlam Rg.hMβ) (r_mn (r_mn (r_qnn 1 2 rfl) Rg.hMρ) (ratSq_nonneg Rg.M_β)),
    ?_, hβSq400⟩
  unfold puPen0
  have h1 := rat_mul_le_mul Rg.hMlam Rg.hMβ hlam200 hβ200
  have h400 : pow2Z 200 * pow2Z 200 = pow2Z 400 := by rw [← pow2Z_add]; rfl
  have h2 := rat_mul_le_mul Rg.hMρ (ratSq_nonneg Rg.M_β) hρ200 hβSq400
  have h600 : pow2Z 200 * pow2Z 400 = pow2Z 600 := by rw [← pow2Z_add]; rfl
  rw [h400] at h1; rw [h600] at h2
  have h1' := r_tr h1 (pow2Z_le_of_le (by decide : (400 : Int) ≤ 600))
  have h2' : (1 / 2) * Rg.M_ρ * ratSq Rg.M_β ≤ pow2Z 600 := by
    rw [Rat.mul_assoc]
    exact r_tr (r_ml h2 (r_qnn 1 2 rfl))
      (r_tr (r_mr (r_qle_n 1 2 1 rfl) (Rat.le_of_lt (pow2Z_pos 600)))
        (by rw [Rat.one_mul]; exact Rat.le_refl))
  have h602 := pow2Z_mul4_le (x := pow2Z 600) (k := 600) (c := 602) Rat.le_refl (by decide)
  exact r_tr (r_add_le h1' h2') (r_tr (by
    rw [← r_two_mul]; exact r_mr (r_nle 2 4 rfl) (Rat.le_of_lt (pow2Z_pos 600))) h602)

theorem pu_r2Max_le_pow832 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) : puR2Max K Rg.M_X Rg.M_y Rg.M_β ≤ pow2Z 832 := by
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMr415 := pu_mrK_le_pow415 Rg hpMax hKp
  have hK16 : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hKR : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16
  have h20Ku : (K : Rat) * (20 * u64) ≤ 1 / 2 := by
    rw [show (K : Rat) * (20 * u64) = ((K : Rat) * 20) * u64 by ac_rfl]
    exact card_cu_le (r_tr (r_mr hKR (r_nle 0 20 rfl))
      (by rw [r_nmul 16384 20 327680 rfl, r_nmul_q 6400000000 1 2 3200000000 rfl]
          exact r_nle 327680 3200000000 rfl)) (r_qnn 1 2 rfl)
  have h20Ke : (K : Rat) * (20 * eta64) ≤ 1 / 2 := by
    rw [show (K : Rat) * (20 * eta64) = ((K : Rat) * 20) * eta64 by ac_rfl]
    exact card_ce_le (r_tr (r_mr hKR (r_nle 0 20 rfl))
      (by rw [r_nmul 16384 20 327680 rfl, r_nmul_q 5120000000 1 2 2560000000 rfl]
          exact r_nle 327680 2560000000 rfl)) (r_qnn 1 2 rfl)
  have hdrLe : (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) ≤
      (1 / 2) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 1 / 2 := by
    rw [Rat.mul_add, show (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) =
      ((K : Rat) * (20 * u64)) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β by ac_rfl]
    exact r_add_le (r_mr h20Ku hMrNN) h20Ke
  have hsum : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
      (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) ≤ pow2Z 416 := by
    have h416 : pow2Z 416 = 2 * pow2Z 415 := by
      rw [show (416 : Int) = 415 + 1 by decide, pow2Z_add_one]
    have h1le := pow2Z_one_le (k := 415) (by decide)
    have hstep := r_al (c := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) hdrLe
    have hlhs : l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
        ((1 / 2) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 1 / 2) ≤
        (3 / 2) * pow2Z 415 + (1 / 2) * pow2Z 415 := by
      rw [← Rat.add_assoc,
        show l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + (1 / 2) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β =
          (3 / 2) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β by
          rw [← r_nadd_q 1 1 2 3 rfl, Rat.add_mul, Rat.one_mul]]
      exact r_add_le (r_ml hMr415 (r_qnn 3 2 rfl)) (by
        have hm := r_ml h1le (r_qnn 1 2 rfl); rwa [Rat.mul_one] at hm)
    rw [← Rat.add_mul, r_qadd_q 3 2 1 2 2 1 rfl, r_qeq_n 2 1 2 rfl, ← h416] at hlhs
    exact r_tr hstep hlhs
  have hsumNN : 0 ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β +
      (K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64) :=
    r_an hMrNN (r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u_nn) hMrNN)
      (r_mn (r_nle 0 20 rfl) r_e_nn)))
  unfold puR2Max
  have hsq := r_sq_mono hsumNN hsum
  have h832 : ratSq (pow2Z 416) = pow2Z 832 := by unfold ratSq; rw [← pow2Z_add]; rfl
  rwa [h832] at hsq

theorem pu_partial_res_abs_le {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (hcard : supportCount β ≤ K) (i : Fin n) (j : Nat) :
    (B.y i - rangeSum 0 j (fun k => B.X i k * β k)).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β := by
  have hβAbs : ∀ k : Fin p, (β k).abs ≤ Rg.M_β := fun k => by
    have ⟨hlo, hhi⟩ := hβ k; have ⟨hloB, hhiB⟩ := Rg.hbox k
    rw [rat_abs_le_iff] at hloB hhiB ⊢
    exact ⟨r_tr hloB.1 hlo, r_tr hhi hhiB.2⟩
  have htri := rat_abs_add_le (B.y i) (-(rangeSum 0 j (fun k => B.X i k * β k)))
  rw [← Rat.sub_eq_add_neg, rat_abs_neg] at htri
  have hl1 : (rangeSum 0 j (fun k => B.X i k * β k)).abs ≤
      finSum (fun k : Fin p => if decide (β k ≠ 0) then Rg.M_X * Rg.M_β else 0) := by
    unfold rangeSum
    refine Rat.le_trans (finSum_abs_le_l1 _) ?_
    unfold l1Norm
    refine finSum_le fun k => ?_
    dsimp only
    by_cases hlt : 0 ≤ k.val ∧ k.val < j
    · simp only [hlt, and_self, ↓reduceIte]
      by_cases hz : β k = 0
      · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun hne => hne hz)
        rw [hdec, hz, Rat.mul_zero, show (0 : Rat).abs = 0 by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
        rw [hdec]; simp only [↓reduceIte, rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i k) (hβAbs k)
    · simp only [hlt, ↓reduceIte, show (0 : Rat).abs = 0 by decide]
      by_cases hz : β k = 0
      · have hdec : decide (β k ≠ 0) = false := decide_eq_false (fun hne => hne hz)
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Rat.le_refl
      · have hdec : decide (β k ≠ 0) = true := decide_eq_true hz
        rw [hdec]; simp only [↓reduceIte]
        exact Rat.mul_nonneg Rg.hMX Rg.hMβ
  rw [finSum_ite_bool_const] at hl1
  have hsc : finCount (fun k : Fin p => decide (β k ≠ 0)) = supportCount β :=
    finCount_congr fun k => by by_cases hz : β k = 0 <;> simp [hz]
  rw [hsc] at hl1
  have hK := r_mr (Rat.natCast_le_natCast.mpr hcard) (r_mn Rg.hMX Rg.hMβ)
  unfold l0LeafMrK
  rw [Rat.mul_assoc]
  exact r_tr htri (r_add_le (Rg.hy i) (r_tr hl1 hK))

theorem pu_col_step_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) {c : Nat} (hcLt : c < K)
    {rEx xj bj rLo rHi pLo pHi rLoN rHiN : Rat}
    (hrExNextBd : (rEx - xj * bj).abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)
    (hxj : xj.abs ≤ Rg.M_X) (hbj : bj.abs ≤ Rg.M_β)
    (hLo1 : rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLo) (hLo2 : rLo ≤ rEx)
    (hHi1 : rEx ≤ rHi) (hHi2 : rHi ≤ rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β) :
    (xj * bj).abs ≤ pow2Z 950 ∧
    (xj * bj - 4 * u64 * (xj * bj).abs - 4 * eta64 ≤ pLo → pLo ≤ xj * bj →
      xj * bj ≤ pHi → pHi ≤ xj * bj + 4 * u64 * (xj * bj).abs + 4 * eta64 →
      (rLo - pHi).abs ≤ pow2Z 950 ∧ (rHi - pLo).abs ≤ pow2Z 950 ∧
      (rLo - pHi - 4 * u64 * (rLo - pHi).abs - 4 * eta64 ≤ rLoN → rLoN ≤ rLo - pHi →
        rHi - pLo ≤ rHiN → rHiN ≤ rHi - pLo + 4 * u64 * (rHi - pLo).abs + 4 * eta64 →
        rEx - xj * bj - ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLoN ∧
        rLoN ≤ rEx - xj * bj ∧ rEx - xj * bj ≤ rHiN ∧
        rHiN ≤ rEx - xj * bj + ((c + 1 : Nat) : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMr415 := pu_mrK_le_pow415 Rg hpMax hKp
  have hK1 : (1 : Rat) ≤ (K : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.lt_of_le_of_lt (Nat.zero_le c) hcLt)
  have hxbLe : (xj * bj).abs ≤ mr := by
    rw [rat_abs_mul]
    have h1 := rat_mul_le_mul (rat_abs_nonneg xj) (rat_abs_nonneg bj) hxj hbj
    have h2 := r_mr hK1 (r_mn Rg.hMX Rg.hMβ); rw [Rat.one_mul, ← Rat.mul_assoc] at h2
    dsimp only [mr]; unfold l0LeafMrK
    exact r_tr h1 (r_tr h2 (r_le_add_l Rg.hMy))
  refine ⟨r_tr (r_tr hxbLe hMr415) (pow2Z_le_of_le (by decide)),
    fun hpLo1 hpLo2 hpHi1 hpHi2 => ?_⟩
  have hc16 : c ≤ 16384 := Nat.le_trans (Nat.le_of_lt hcLt) (Nat.le_trans hKp hpMax)
  have hcR : (c : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hc16
  have h4cu : 4 * u64 * ((c : Rat) * (10 * u64) + 4 * u64) ≤ u64 := by
    have h1 : (c : Rat) * (10 * u64) + 4 * u64 ≤ 1 / 4 := by
      rw [show (c : Rat) * (10 * u64) + 4 * u64 = ((c : Rat) * 10 + 4) * u64 by
        rw [Rat.add_mul]; ac_rfl]
      exact card_cu_le (r_tr (r_ar (r_mr hcR (r_nle 0 10 rfl))) (by
        rw [r_nmul 16384 10 163840 rfl, r_nadd 163840 4 163844 rfl,
          r_nmul_q 6400000000 1 4 1600000000 rfl]
        exact r_nle 163844 1600000000 rfl)) (r_qnn 1 4 rfl)
    have h2 := r_ml h1 (r_mn (r_nle 0 4 rfl) r_u_nn)
    rw [show 4 * u64 * (1 / 4) = u64 by
      rw [show (4 : Rat) * u64 * (1 / 4) = (4 * (1 / 4)) * u64 by ac_rfl,
        r_nmul_q 4 1 4 1 rfl, Rat.one_mul]] at h2
    exact h2
  have h4ce : 4 * u64 * ((c : Rat) * (10 * eta64) + 4 * eta64) ≤ eta64 := by
    rw [show 4 * u64 * ((c : Rat) * (10 * eta64) + 4 * eta64) =
      (((c : Rat) * 40 + 16) * u64) * eta64 by
      rw [Rat.mul_add, Rat.add_mul, Rat.add_mul, ← r_nmul 4 10 40 rfl, ← r_nmul 4 4 16 rfl]
      ac_rfl]
    have h1 : ((c : Rat) * 40 + 16) * u64 ≤ 1 :=
      card_cu_le (r_tr (r_ar (r_mr hcR (r_nle 0 40 rfl))) (by
        rw [r_nmul 16384 40 655360 rfl, r_nadd 655360 16 655376 rfl, Rat.mul_one]
        exact r_nle 655376 6400000000 rfl)) (r_nle 0 1 rfl)
    have hm := r_mr h1 r_e_nn; rwa [Rat.one_mul] at hm
  have hpHiBd : pHi - xj * bj ≤ 4 * u64 * mr + 4 * eta64 := by
    have hm := r_ml hxbLe (r_mn (r_nle 0 4 rfl) r_u_nn)
    exact r_sub_le_add_comm (r_tr hpHi2 (by rw [Rat.add_assoc]; exact r_al (r_ar hm)))
  have hpLoBd : xj * bj - pLo ≤ 4 * u64 * mr + 4 * eta64 := by
    have hm := r_ml hxbLe (r_mn (r_nle 0 4 rfl) r_u_nn)
    rw [r_sub_sub] at hpLo1
    exact r_tr (r_sub_swap hpLo1) (r_ar (c := 4 * eta64) hm)
  have h0c : 0 ≤ (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have h4mrNN : 0 ≤ 4 * u64 * mr + 4 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 4 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 4 rfl) r_e_nn)
  have hAbsL : (rLo - pHi).abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 := by
    have h1 := rat_abs_le_iff.mp hrExNextBd
    rw [rat_abs_le_iff]; constructor
    · have ha := r_sub_le hLo1 (r_le_add_comm_of_sub hpHiBd)
      have hb : rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β -
          (xj * bj + (4 * u64 * mr + 4 * eta64)) =
          (rEx - xj * bj) - ((c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
            (4 * u64 * mr + 4 * eta64)) := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
      rw [hb] at ha
      have hc := r_sub_le h1.1 (Rat.le_refl (a :=
        (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β + (4 * u64 * mr + 4 * eta64)))
      rw [show -mr - ((c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
          (4 * u64 * mr + 4 * eta64)) =
          -(mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
            4 * u64 * mr + 4 * eta64) by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hc
      exact r_tr hc ha
    · have ha := r_tr (r_sub_le hLo2 hpHi1) h1.2
      rw [Rat.add_assoc, Rat.add_assoc]
      exact r_tr ha (r_le_add_r (r_an h0c h4mrNN))
  have hAbsH : (rHi - pLo).abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 := by
    have h1 := rat_abs_le_iff.mp hrExNextBd
    rw [rat_abs_le_iff]; constructor
    · have ha := r_tr h1.1 (r_sub_le hHi1 hpLo2)
      have hb := Rat.neg_le_neg (r_le_add_r (a := mr) (r_an h0c h4mrNN))
      rw [← Rat.add_assoc, ← Rat.add_assoc] at hb
      exact r_tr hb ha
    · have hpLoGe : xj * bj - (4 * u64 * mr + 4 * eta64) ≤ pLo := r_sub_swap hpLoBd
      have ha := r_sub_le hHi2 hpLoGe
      have hb : rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β -
          (xj * bj - (4 * u64 * mr + 4 * eta64)) =
          (rEx - xj * bj) + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
            4 * u64 * mr + 4 * eta64 := by
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
      rw [hb] at ha
      exact r_tr ha (r_ar (r_ar (r_ar h1.2)))
  have h4uAbs : ∀ a : Rat, a.abs ≤ mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
      4 * u64 * mr + 4 * eta64 →
      a.abs ≤ pow2Z 950 ∧ 4 * u64 * a.abs ≤ 5 * u64 * mr + eta64 := fun a ha => by
    have hsp : mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β + 4 * u64 * mr + 4 * eta64 =
        mr + ((c : Rat) * (10 * u64) + 4 * u64) * mr +
          ((c : Rat) * (10 * eta64) + 4 * eta64) := by
      unfold puDeltaRStep; dsimp only [mr]
      rw [Rat.mul_add, Rat.add_mul,
        show (c : Rat) * (10 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) =
          (c : Rat) * (10 * u64) * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β by ac_rfl]
      ac_rfl
    have h950 : a.abs ≤ pow2Z 950 := by
      have h1u : (c : Rat) * (10 * u64) + 4 * u64 ≤ 1 := by
        rw [show (c : Rat) * (10 * u64) + 4 * u64 = ((c : Rat) * 10 + 4) * u64 by
          rw [Rat.add_mul]; ac_rfl]
        exact card_cu_le (r_tr (r_ar (r_mr hcR (r_nle 0 10 rfl))) (by
          rw [r_nmul 16384 10 163840 rfl, r_nadd 163840 4 163844 rfl, Rat.mul_one]
          exact r_nle 163844 6400000000 rfl)) (r_nle 0 1 rfl)
      have h2 : (c : Rat) * (10 * eta64) + 4 * eta64 ≤ 1 := by
        rw [show (c : Rat) * (10 * eta64) + 4 * eta64 = ((c : Rat) * 10 + 4) * eta64 by
          rw [Rat.add_mul]; ac_rfl]
        exact card_ce_le (r_tr (r_ar (r_mr hcR (r_nle 0 10 rfl))) (by
          rw [r_nmul 16384 10 163840 rfl, r_nadd 163840 4 163844 rfl, Rat.mul_one]
          exact r_nle 163844 5120000000 rfl)) (r_nle 0 1 rfl)
      rw [hsp] at ha
      exact r_tr ha (r_p2_sum3 hMr415 (r_tr (r_le_one_mul h1u hMrNN) hMr415)
        (r_tr h2 (pow2Z_one_le (k := 415) (by decide))) (by decide))
    have h4l : 4 * u64 * (mr + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
        4 * u64 * mr + 4 * eta64) ≤ 5 * u64 * mr + eta64 := by
      rw [hsp, Rat.mul_add, Rat.mul_add,
        show 4 * u64 * (((c : Rat) * (10 * u64) + 4 * u64) * mr) =
          (4 * u64 * ((c : Rat) * (10 * u64) + 4 * u64)) * mr by ac_rfl]
      have h1 := r_add3 (Rat.le_refl (a := 4 * u64 * mr)) (r_mr h4cu hMrNN) h4ce
      rwa [r_4u_p1 mr] at h1
    exact ⟨h950, r_tr (r_ml ha r_4u_nn) h4l⟩
  have ⟨hL950, hL4u⟩ := h4uAbs (rLo - pHi) hAbsL
  have ⟨hH950, hH4u⟩ := h4uAbs (rHi - pLo) hAbsH
  refine ⟨hL950, hH950, fun hRL1 hRL2 hRH1 hRH2 => ?_⟩
  have hc1 := r_nat_s1 c (puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
  have hStep : (4 * u64 * mr + 4 * eta64) + (5 * u64 * mr + eta64) + 4 * eta64 ≤
      puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β := by
    unfold puDeltaRStep; dsimp only [mr]
    rw [show (4 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 4 * eta64) +
        (5 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + eta64) + 4 * eta64 =
        9 * (u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) + 9 * eta64 by
      rw [← r_nadd 4 5 9 rfl, Rat.add_mul,
        show (4 + 5 : Rat) * eta64 = (4 + 1 + 4) * eta64 by
          rw [r_nadd 4 5 9 rfl, r_nadd 4 1 5 rfl, r_nadd 5 4 9 rfl],
        Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl,
      show 10 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β =
        10 * (u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β) by ac_rfl]
    exact r_add_le (r_mr (r_nle 9 10 rfl) (r_mn r_u_nn hMrNN)) (r_mr (r_nle 9 10 rfl) r_e_nn)
  refine ⟨?_, r_tr hRL2 (r_sub_le hLo2 hpHi1), r_tr (r_sub_le hHi1 hpLo2) hRH1, ?_⟩
  · have ha := r_sub_le hLo1 (r_le_add_comm_of_sub hpHiBd)
    have hb : rEx - (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β -
        (xj * bj + (4 * u64 * mr + 4 * eta64)) - (5 * u64 * mr + eta64) - 4 * eta64 =
        rEx - xj * bj - ((c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
          ((4 * u64 * mr + 4 * eta64) + (5 * u64 * mr + eta64) + 4 * eta64)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
    have hc := r_sub_le (r_sub_le ha hL4u) (Rat.le_refl (a := 4 * eta64))
    rw [hb] at hc
    rw [hc1]
    exact r_tr (r_sub_le (Rat.le_refl (a := rEx - xj * bj)) (r_al hStep)) (r_tr hc hRL1)
  · have hpLoGe : xj * bj - (4 * u64 * mr + 4 * eta64) ≤ pLo := r_sub_swap hpLoBd
    have ha := r_sub_le hHi2 hpLoGe
    have hb : rEx + (c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β -
        (xj * bj - (4 * u64 * mr + 4 * eta64)) + (5 * u64 * mr + eta64) + 4 * eta64 =
        rEx - xj * bj + ((c : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β +
          ((4 * u64 * mr + 4 * eta64) + (5 * u64 * mr + eta64) + 4 * eta64)) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
    have hc := r_ar (c := 4 * eta64) (r_add_le ha hH4u)
    rw [hb] at hc
    rw [hc1]
    exact r_tr hRH2 (r_tr hc (r_al (r_al hStep)))

private theorem pu_penCoord_bounds {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (j : Fin p) {bj : Rat} (hbj : bj.abs ≤ Rg.M_β) :
    0 ≤ B.penCoord j bj ∧ B.penCoord j bj ≤ puPen0 Rg.M_β Rg.M_lam Rg.M_ρ := by
  have hab := rat_abs_le_iff.mp hbj
  have h1NN : 0 ≤ B.lamPos j * ratPosPart bj :=
    r_mn (Rg.hlamNN j).1 (by unfold ratPosPart; split; assumption; exact Rat.le_refl)
  have h2NN : 0 ≤ B.lamNeg j * ratNegPart bj :=
    r_mn (Rg.hlamNN j).2 (by
      unfold ratNegPart; split
      · rename_i h; have h' := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h'
      · exact Rat.le_refl)
  have h3NN : 0 ≤ (B.rho j / 2) * ratSq bj :=
    r_mn (rat_div_nonneg (B.hrho j) (r_nat_pos (n := 2) rfl)) (ratSq_nonneg bj)
  refine ⟨by unfold BwenProblem.penCoord; exact r_an (r_an h1NN h2NN) h3NN, ?_⟩
  have hl1 : B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj ≤ Rg.M_lam * Rg.M_β := by
    unfold ratPosPart ratNegPart
    by_cases hp : 0 ≤ bj
    · by_cases hn : bj ≤ 0
      · have hz : bj = 0 := Rat.le_antisymm hn hp
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        exact r_mn Rg.hMlam Rg.hMβ
      · simp only [hp, hn, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
        exact rat_mul_le_mul (Rg.hlamNN j).1 hp (Rg.hlam j).1 hab.2
    · have hn : bj ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hp)
      have hnbNN : 0 ≤ -bj := by have h := Rat.neg_le_neg hn; rwa [Rat.neg_zero] at h
      have hnbLe : -bj ≤ Rg.M_β := by have h := Rat.neg_le_neg hab.1; rwa [Rat.neg_neg] at h
      simp only [hp, hn, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
      exact rat_mul_le_mul (Rg.hlamNN j).2 hnbNN (Rg.hlam j).2 hnbLe
  have hsq : ratSq bj ≤ ratSq Rg.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [r_abs_nn Rg.hMβ]; exact hbj)
  have hr := rat_mul_le_mul (B.hrho j) (ratSq_nonneg bj) (Rg.hrhoHi j) hsq
  have hr2 : (B.rho j / 2) * ratSq bj ≤ (1 / 2) * Rg.M_ρ * ratSq Rg.M_β := by
    rw [show (B.rho j / 2) * ratSq bj = (1 / 2) * (B.rho j * ratSq bj) by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl,
      Rat.mul_assoc]
    exact r_ml hr (r_qnn 1 2 rfl)
  unfold BwenProblem.penCoord puPen0
  exact r_add_le hl1 hr2

theorem pu_pen_coord_math {n p : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    {j : Fin p} {bj : Rat} (hbj : bj.abs ≤ Rg.M_β) :
    let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
    (0 < bj → (B.lamPos j * bj).abs ≤ pow2Z 950 ∧ (B.lamPos j * bj).abs ≤ m0) ∧
    (¬(0 < bj) → (B.lamNeg j * (-bj)).abs ≤ pow2Z 950 ∧ (B.lamNeg j * (-bj)).abs ≤ m0) ∧
    (∀ l1 : Rat,
      (0 < bj → B.lamPos j * bj ≤ l1 ∧ l1 ≤ B.lamPos j * bj + 4 * u64 * m0 + 4 * eta64) →
      (¬(0 < bj) → B.lamNeg j * (-bj) ≤ l1 ∧ l1 ≤ B.lamNeg j * (-bj) + 4 * u64 * m0 + 4 * eta64) →
      0 ≤ l1 ∧
      (0 < B.rho j → (bj * bj).abs ≤ pow2Z 950 ∧
        ∀ b2 : Rat, bj * bj ≤ b2 → b2 ≤ bj * bj + 4 * u64 * (bj * bj).abs + 4 * eta64 →
          (B.rho j * b2).abs ≤ pow2Z 950 ∧
          ∀ rb2 : Rat, B.rho j * b2 ≤ rb2 →
            rb2 ≤ B.rho j * b2 + 4 * u64 * (B.rho j * b2).abs + 4 * eta64 →
            ((1 / 2) * rb2).abs ≤ pow2Z 950 ∧
            ∀ q : Rat, (1 / 2) * rb2 ≤ q →
              q ≤ (1 / 2) * rb2 + 4 * u64 * ((1 / 2) * rb2).abs + 4 * eta64 →
              (l1 + q).abs ≤ pow2Z 950 ∧
              ∀ pq : Rat, l1 + q ≤ pq →
                pq ≤ l1 + q + 4 * u64 * (l1 + q).abs + 4 * eta64 →
                B.penCoord j bj ≤ pq ∧
                pq ≤ B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) ∧
      (B.rho j = 0 → B.penCoord j bj ≤ l1 ∧
        l1 ≤ B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64)) := by
  intro m0
  have ⟨hm0NN, hm0_602, hβSq400⟩ := pu_pen0_bounds Rg
  have hρ200 : Rg.M_ρ ≤ pow2Z 200 := Rg.hNoOverflow.2.2.2.2.1
  have hlmLe : Rg.M_lam * Rg.M_β ≤ m0 := by
    dsimp only [m0]; unfold puPen0
    exact r_le_add_r (r_mn (r_mn (r_qnn 1 2 rfl) Rg.hMρ) (ratSq_nonneg Rg.M_β))
  have hl1Pos : 0 < bj → (B.lamPos j * bj).abs ≤ pow2Z 950 ∧ (B.lamPos j * bj).abs ≤ m0 :=
    fun _ => by
    rw [rat_abs_mul]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
      (by rw [r_abs_nn (Rg.hlamNN j).1]; exact (Rg.hlam j).1) hbj
    exact ⟨r_tr h1 (r_tr (r_tr hlmLe hm0_602) (pow2Z_le_of_le (by decide))), r_tr h1 hlmLe⟩
  have hl1Neg : ¬(0 < bj) → (B.lamNeg j * (-bj)).abs ≤ pow2Z 950 ∧
      (B.lamNeg j * (-bj)).abs ≤ m0 := fun _ => by
    rw [rat_abs_mul, rat_abs_neg]
    have h1 := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
      (by rw [r_abs_nn (Rg.hlamNN j).2]; exact (Rg.hlam j).2) hbj
    exact ⟨r_tr h1 (r_tr (r_tr hlmLe hm0_602) (pow2Z_le_of_le (by decide))), r_tr h1 hlmLe⟩
  have hrhoB2 : B.rho j * ratSq bj ≤ 2 * m0 := by
    have hsq : ratSq bj ≤ ratSq Rg.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [r_abs_nn Rg.hMβ]; exact hbj)
    have h1 := rat_mul_le_mul (B.hrho j) (ratSq_nonneg bj) (Rg.hrhoHi j) hsq
    have h2 : Rg.M_ρ * ratSq Rg.M_β ≤ 2 * m0 := by
      dsimp only [m0]; unfold puPen0
      rw [Rat.mul_add, show (2 : Rat) * ((1 / 2) * Rg.M_ρ * ratSq Rg.M_β) =
          Rg.M_ρ * ratSq Rg.M_β by
        rw [show (2 : Rat) * ((1 / 2) * Rg.M_ρ * ratSq Rg.M_β) =
          (2 * (1 / 2)) * (Rg.M_ρ * ratSq Rg.M_β) by ac_rfl,
          r_nmul_q 2 1 2 1 rfl, Rat.one_mul]]
      exact r_le_add_l (r_mn (r_nle 0 2 rfl) (r_mn Rg.hMlam Rg.hMβ))
    exact r_tr h1 h2
  have hpenCoordLe : B.penCoord j bj ≤ m0 := (pu_penCoord_bounds Rg j hbj).2
  have hMrE_le : Rg.M_ρ * eta64 ≤ 1 := card_MrE_le Rg
  have h604_950 : 3 * pow2Z 602 + 8 ≤ pow2Z 950 := by
    have h1l : (8 : Rat) ≤ pow2Z 602 := by
      rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_ofNat_eq 3]; rfl]
      exact pow2Z_le_of_le (by decide)
    have hstep := r_al (c := 3 * pow2Z 602) h1l
    rw [show 3 * pow2Z 602 + pow2Z 602 = 4 * pow2Z 602 by
      rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]] at hstep
    exact r_tr hstep (pow2Z_mul4_le Rat.le_refl (by decide))
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have humNN : 0 ≤ u64 * m0 := r_mn r_u_nn hm0NN
  have h3m0_950 : ∀ x : Rat, x ≤ 3 * m0 + 8 → x ≤ pow2Z 950 := fun _ hx =>
    r_tr hx (r_tr (r_ar (r_ml hm0_602 (r_nle 0 3 rfl))) h604_950)
  refine ⟨hl1Pos, hl1Neg, fun l1 hl1P hl1N => ?_⟩
  have hl1NN : 0 ≤ l1 := by
    by_cases hpos : 0 < bj
    · exact r_tr (r_mn (Rg.hlamNN j).1 (Rat.le_of_lt hpos)) (hl1P hpos).1
    · have hnb0 : 0 ≤ -bj := by
        have h := Rat.neg_le_neg (Rat.not_lt.mp hpos); rwa [Rat.neg_zero] at h
      exact r_tr (r_mn (Rg.hlamNN j).2 hnb0) (hl1N hpos).1
  have hl1ExEq : B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj ≤ l1 ∧
      l1 ≤ B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj + 4 * u64 * m0 + 4 * eta64 := by
    unfold ratPosPart ratNegPart
    by_cases hpos : 0 < bj
    · simp only [Rat.le_of_lt hpos, Rat.not_le.mpr hpos, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
      exact hl1P hpos
    · have hle : bj ≤ 0 := Rat.not_lt.mp hpos
      by_cases hz : bj = 0
      · subst hz; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        have h := hl1N hpos; rwa [Rat.neg_zero, Rat.mul_zero] at h
      · simp only [show ¬(0 ≤ bj) from fun h => hz (Rat.le_antisymm hle h), hle, ↓reduceIte,
          Rat.mul_zero, Rat.zero_add]; exact hl1N hpos
  refine ⟨hl1NN, fun hrhoPos => ?_, fun hrho0 => ?_⟩
  · have hbbSq : ratSq bj ≤ pow2Z 400 :=
      r_tr (rat_sq_le_sq_of_abs_le (by rw [r_abs_nn Rg.hMβ]; exact hbj)) hβSq400
    have hbbAbs : (bj * bj).abs = ratSq bj := r_abs_nn (ratSq_nonneg bj)
    refine ⟨by rw [hbbAbs]; exact r_tr hbbSq (pow2Z_le_of_le (by decide)),
      fun b2 hb2Lo hb2Hi => ?_⟩
    rw [hbbAbs] at hb2Hi
    have hb2NN : 0 ≤ b2 := r_tr (ratSq_nonneg bj) hb2Lo
    have hrb2NN : 0 ≤ B.rho j * b2 := r_mn (Rat.le_of_lt hrhoPos) hb2NN
    have hrb2Abs : (B.rho j * b2).abs = B.rho j * b2 := r_abs_nn hrb2NN
    have hrb2Ub : B.rho j * b2 ≤ B.rho j * ratSq bj + 8 * u64 * m0 + 4 * Rg.M_ρ * eta64 := by
      have h1 := r_ml hb2Hi (Rat.le_of_lt hrhoPos)
      have h2 := r_ml hrhoB2 r_4u_nn
      rw [show 4 * u64 * (2 * m0) = 8 * u64 * m0 by rw [← r_nmul 4 2 8 rfl]; ac_rfl] at h2
      have h3 := r_mr (Rg.hrhoHi j) (r_mn (r_nle 0 4 rfl) r_e_nn)
      rw [show Rg.M_ρ * (4 * eta64) = 4 * Rg.M_ρ * eta64 by ac_rfl] at h3
      have heq : B.rho j * (bj * bj + 4 * u64 * ratSq bj + 4 * eta64) =
          B.rho j * ratSq bj + 4 * u64 * (B.rho j * ratSq bj) + B.rho j * (4 * eta64) := by
        unfold ratSq; rw [Rat.mul_add, Rat.mul_add]; congr 1; congr 1; ac_rfl
      rw [heq] at h1; exact r_tr h1 (r_add3 Rat.le_refl h2 h3)
    have hrb2_950 : (B.rho j * b2).abs ≤ pow2Z 950 := by
      rw [hrb2Abs]; refine h3m0_950 _ (r_tr hrb2Ub ?_)
      rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]
      exact r_add3 hrhoB2 (r_le_one_mul (card_cu_nn 8 1 rfl) hm0NN) (by
        rw [Rat.mul_assoc]
        exact r_tr (r_ml hMrE_le (r_nle 0 4 rfl)) (by rw [Rat.mul_one]; exact r_nle 4 8 rfl))
    refine ⟨hrb2_950, fun rb2 hrb2Lo hrb2Hi => ?_⟩
    rw [hrb2Abs] at hrb2Hi
    have h4uRb2 : 4 * u64 * (B.rho j * b2) ≤ (9 * u64) * m0 + (1 / 4) * Rg.M_ρ * eta64 := by
      have hm := r_ml hrb2Ub r_4u_nn
      have h1 : 4 * u64 * (8 * u64 * m0) ≤ u64 * m0 := by
        rw [show 4 * u64 * (8 * u64 * m0) = (32 * u64) * (u64 * m0) by
          rw [← r_nmul 4 8 32 rfl]; ac_rfl]
        exact r_le_one_mul (card_cu_nn 32 1 rfl) humNN
      have h2 : 4 * u64 * (4 * Rg.M_ρ * eta64) ≤ (1 / 4) * Rg.M_ρ * eta64 := by
        rw [show 4 * u64 * (4 * Rg.M_ρ * eta64) = (16 * u64) * (Rg.M_ρ * eta64) by
          rw [← r_nmul 4 4 16 rfl]; ac_rfl,
          show (1 / 4) * Rg.M_ρ * eta64 = (1 / 4) * (Rg.M_ρ * eta64) by ac_rfl]
        exact r_mr (card_cu_n 16 1 4 rfl) hrmNN
      have h3 := r_ml hrhoB2 r_4u_nn
      rw [show 4 * u64 * (2 * m0) = 8 * u64 * m0 by rw [← r_nmul 4 2 8 rfl]; ac_rfl] at h3
      rw [Rat.mul_add, Rat.mul_add] at hm
      have hsum := r_add3 h3 h1 h2
      rw [show 8 * u64 * m0 + u64 * m0 = 9 * u64 * m0 by
        rw [← r_nadd 8 1 9 rfl, Rat.add_mul, Rat.one_mul, Rat.add_mul]] at hsum
      exact r_tr hm hsum
    have hrb2Err : rb2 ≤ B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64 := by
      have h1 := r_tr hrb2Hi (r_ar (r_add_le hrb2Ub h4uRb2))
      have heq : B.rho j * ratSq bj + 8 * u64 * m0 + 4 * Rg.M_ρ * eta64 +
          (9 * u64 * m0 + (1 / 4) * Rg.M_ρ * eta64) + 4 * eta64 =
          B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64 := by
        rw [show 17 * u64 * m0 = 8 * u64 * m0 + 9 * u64 * m0 by
            rw [← r_nadd 8 9 17 rfl, Rat.add_mul, Rat.add_mul],
          show (4 + (17 / 4) * Rg.M_ρ) * eta64 =
            4 * eta64 + 4 * Rg.M_ρ * eta64 + (1 / 4) * Rg.M_ρ * eta64 by
            rw [← r_nadd_q 4 1 4 17 rfl]; simp only [Rat.add_mul]; ac_rfl]; ac_rfl
      exact heq ▸ h1
    have hrb2NN2 : 0 ≤ rb2 := r_tr hrb2NN hrb2Lo
    have hHalfAbs : ((1 / 2) * rb2).abs = (1 / 2) * rb2 := r_abs_nn (r_mn (r_qnn 1 2 rfl) hrb2NN2)
    have hHalf950 : ((1 / 2) * rb2).abs ≤ pow2Z 950 := by
      rw [hHalfAbs]
      refine h3m0_950 _ (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hrb2NN2) (r_tr hrb2Err ?_))
      rw [show (3 : Rat) * m0 = 2 * m0 + m0 by rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
      exact r_add3 hrhoB2 (r_le_one_mul (card_cu_nn 17 1 rfl) hm0NN) (by
        rw [Rat.add_mul, Rat.mul_assoc]
        exact r_tr (r_add_le (card_ce_nn 4 1 rfl) (r_tr (r_ml hMrE_le (r_qnn 17 4 rfl))
          (by rw [Rat.mul_one]; exact r_qle_n 17 4 7 rfl)))
          (by rw [r_nadd 1 7 8 rfl]; exact Rat.le_refl))
    refine ⟨hHalf950, fun q hqLo hqHi => ?_⟩
    rw [hHalfAbs] at hqHi
    have hq5 : q ≤ (B.rho j / 2) * ratSq bj + (12 + 3 / 4) * u64 * m0 +
        (7 + (19 / 8) * Rg.M_ρ) * eta64 := by
      have hm2 := r_ml hrb2Err (r_mn (r_nle 0 2 rfl) r_u_nn)
      have ha1 := r_ml hrhoB2 (r_mn (r_nle 0 2 rfl) r_u_nn)
      rw [show 2 * u64 * (2 * m0) = 4 * (u64 * m0) by rw [← r_nmul 2 2 4 rfl]; ac_rfl] at ha1
      have ha2 := r_mr (card_cu_n 34 1 4 rfl) humNN
      have ha3 := r_mr (card_cu_n 8 1 4 rfl) r_e_nn
      have ha4 := r_mr (card_cu_q 17 2 1 8 rfl) hrmNN
      have hrb2_half := r_ml hrb2Err (r_qnn 1 2 rfl)
      have hsum2 : (1 / 2) * (B.rho j * ratSq bj + 17 * u64 * m0 +
            (4 + (17 / 4) * Rg.M_ρ) * eta64) +
          2 * u64 * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64) +
          4 * eta64 ≤
          (B.rho j / 2) * ratSq bj + (12 + 3 / 4) * u64 * m0 + (7 + (19 / 8) * Rg.M_ρ) * eta64 := by
        have hlin : (1 / 2) * (B.rho j * ratSq bj + 17 * u64 * m0 +
              (4 + (17 / 4) * Rg.M_ρ) * eta64) +
            2 * u64 * (B.rho j * ratSq bj + 17 * u64 * m0 + (4 + (17 / 4) * Rg.M_ρ) * eta64) +
            4 * eta64 =
            (B.rho j / 2) * ratSq bj +
            ((17 / 2) * (u64 * m0) + 2 * u64 * (B.rho j * ratSq bj) + (34 * u64) * (u64 * m0)) +
            ((6 * eta64 + (8 * u64) * eta64) +
              ((17 / 8) * (Rg.M_ρ * eta64) + ((17 / 2) * u64) * (Rg.M_ρ * eta64))) := by
          rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.add_mul,
            Rat.mul_add, Rat.mul_add,
            show (1 / 2) * (B.rho j * ratSq bj) = (B.rho j / 2) * ratSq bj by
              rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl,
            show (1 / 2) * (17 * u64 * m0) = (17 / 2) * (u64 * m0) by
              rw [← r_qmul_n_q 1 2 17 17 2 rfl]; ac_rfl,
            show (1 / 2) * (4 * eta64) = 2 * eta64 by
              rw [← Rat.mul_assoc, r_qmul_n 1 2 4 2 rfl],
            show (1 / 2) * ((17 / 4) * Rg.M_ρ * eta64) = (17 / 8) * (Rg.M_ρ * eta64) by
              rw [← r_qmul_q 1 2 17 4 17 8 rfl]; ac_rfl,
            show 2 * u64 * (17 * u64 * m0) = (34 * u64) * (u64 * m0) by
              rw [← r_nmul 2 17 34 rfl]; ac_rfl,
            show 2 * u64 * (4 * eta64) = (8 * u64) * eta64 by
              rw [← r_nmul 2 4 8 rfl]; ac_rfl,
            show 2 * u64 * ((17 / 4) * Rg.M_ρ * eta64) = ((17 / 2) * u64) * (Rg.M_ρ * eta64) by
              rw [← r_nmul_q_q 2 17 4 17 2 rfl]; ac_rfl,
            ← r_nadd 2 4 6 rfl, Rat.add_mul]
          ac_rfl
        rw [hlin]
        have huPart : (17 / 2) * (u64 * m0) + 2 * u64 * (B.rho j * ratSq bj) +
            (34 * u64) * (u64 * m0) ≤ (12 + 3 / 4) * u64 * m0 := by
          have h' := r_add3 (Rat.le_refl (a := (17 / 2) * (u64 * m0))) ha1 ha2
          rwa [show (17 / 2) * (u64 * m0) + 4 * (u64 * m0) + (1 / 4) * (u64 * m0) =
              (12 + 3 / 4) * u64 * m0 by
            rw [← Rat.add_mul, ← Rat.add_mul, r_qadd_n 17 2 4 25 rfl,
              r_qadd_q 25 2 1 4 51 4 rfl, ← r_nadd_q 12 3 4 51 rfl, ← Rat.mul_assoc]] at h'
        have hePart : (6 * eta64 + (8 * u64) * eta64) +
            ((17 / 8) * (Rg.M_ρ * eta64) + ((17 / 2) * u64) * (Rg.M_ρ * eta64)) ≤
            (7 + (19 / 8) * Rg.M_ρ) * eta64 := by
          rw [Rat.add_mul]
          exact r_add_le
            (r_tr (r_al (c := 6 * eta64) ha3) (by
              rw [← Rat.add_mul, r_nadd_q 6 1 4 25 rfl]; exact r_mr (r_qle_n 25 4 7 rfl) r_e_nn))
            (r_tr (r_al (c := (17 / 8) * (Rg.M_ρ * eta64)) ha4) (by
              rw [← Rat.add_mul, r_qadd_q 17 8 1 8 18 8 rfl, Rat.mul_assoc]
              exact r_mr (r_qle 18 8 19 8 rfl) hrmNN))
        exact r_add3 Rat.le_refl huPart hePart
      rw [show 4 * u64 * ((1 / 2) * rb2) = 2 * u64 * rb2 by
        rw [show 4 * u64 * ((1 / 2) * rb2) = (4 * (1 / 2)) * (u64 * rb2) by ac_rfl,
          r_nmul_q 4 1 2 2 rfl, Rat.mul_assoc]] at hqHi
      exact r_tr hqHi (r_tr (r_ar (r_add_le hrb2_half hm2)) hsum2)
    have hqNN : 0 ≤ q := r_tr (r_mn (r_qnn 1 2 rfl) hrb2NN2) hqLo
    have hlqAbs : (l1 + q).abs = l1 + q := r_abs_nn (r_an hl1NN hqNN)
    have hlq5 : l1 + q ≤ B.penCoord j bj + (16 + 3 / 4) * u64 * m0 +
        (11 + (19 / 8) * Rg.M_ρ) * eta64 := by
      unfold BwenProblem.penCoord; have h1 := r_add_le hl1ExEq.2 hq5
      have heq : (B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj +
            4 * u64 * m0 + 4 * eta64) +
          ((B.rho j / 2) * ratSq bj + (12 + 3 / 4) * u64 * m0 +
            (7 + (19 / 8) * Rg.M_ρ) * eta64) =
          B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj + (B.rho j / 2) * ratSq bj +
            (16 + 3 / 4) * u64 * m0 + (11 + (19 / 8) * Rg.M_ρ) * eta64 := by
        rw [show (16 + 3 / 4 : Rat) * u64 * m0 = 4 * u64 * m0 + (12 + 3 / 4) * u64 * m0 by
            rw [← r_nadd 4 12 16 rfl]; simp only [Rat.add_mul]; ac_rfl,
          show (11 + (19 / 8) * Rg.M_ρ) * eta64 = 4 * eta64 + (7 + (19 / 8) * Rg.M_ρ) * eta64 by
            rw [← r_nadd 4 7 11 rfl]; simp only [Rat.add_mul]; ac_rfl]; ac_rfl
      exact heq ▸ h1
    have hlq950 : (l1 + q).abs ≤ pow2Z 950 := by
      rw [hlqAbs]; refine h3m0_950 _ (r_tr hlq5 ?_)
      have h16 : (16 + 3 / 4) * u64 * m0 ≤ m0 := by
        rw [r_nadd_q 16 3 4 67 rfl]
        exact r_le_one_mul (r_qeq_n 1 1 1 rfl ▸ card_cu_q 67 4 1 1 rfl) hm0NN
      have he11 : (11 + (19 / 8) * Rg.M_ρ) * eta64 ≤ 8 := by
        rw [Rat.add_mul, Rat.mul_assoc]
        exact r_tr (r_add_le (card_ce_nn 11 1 rfl) (r_tr (r_ml hMrE_le (r_qnn 19 8 rfl))
          (by rw [Rat.mul_one]; exact r_qle_n 19 8 7 rfl)))
          (by rw [r_nadd 1 7 8 rfl]; exact Rat.le_refl)
      exact r_tr (r_add3 hpenCoordLe h16 he11)
        (r_ar (by rw [← r_two_mul]; exact r_mr (r_nle 2 3 rfl) hm0NN))
    refine ⟨hlq950, fun pq hpqLo hpqHi => ?_⟩
    rw [hlqAbs] at hpqHi
    have hpqGe : B.penCoord j bj ≤ pq := by
      have h2 := r_ml (r_tr (r_ml hb2Lo (Rat.le_of_lt hrhoPos)) hrb2Lo) (r_qnn 1 2 rfl)
      rw [show (1 / 2) * (B.rho j * (bj * bj)) = (B.rho j / 2) * ratSq bj by
        unfold ratSq; rw [Rat.div_def, Rat.div_def, Rat.one_mul]; ac_rfl] at h2
      unfold BwenProblem.penCoord; exact r_tr (r_add_le hl1ExEq.1 (r_tr h2 hqLo)) hpqLo
    have hlin : B.penCoord j bj + (16 + 3 / 4) * u64 * m0 + (11 + (19 / 8) * Rg.M_ρ) * eta64 +
        4 * u64 * (B.penCoord j bj + (16 + 3 / 4) * u64 * m0 + (11 + (19 / 8) * Rg.M_ρ) * eta64) +
        4 * eta64 =
        B.penCoord j bj +
        ((16 + 3 / 4) * (u64 * m0) + 4 * u64 * B.penCoord j bj + (67 * u64) * (u64 * m0)) +
        ((15 * eta64 + (44 * u64) * eta64) +
          ((19 / 8) * (Rg.M_ρ * eta64) + ((19 / 2) * u64) * (Rg.M_ρ * eta64))) := by
      rw [Rat.mul_add (4 * u64), Rat.mul_add (4 * u64),
        show 4 * u64 * ((16 + 3 / 4) * u64 * m0) = (67 * u64) * (u64 * m0) by
          rw [r_nadd_q 16 3 4 67 rfl,
            show 4 * u64 * (67 / 4 * u64 * m0) = (4 * (67 / 4)) * u64 * (u64 * m0) by ac_rfl,
            r_nmul_q 4 67 4 67 rfl],
        show (11 + (19 / 8) * Rg.M_ρ) * eta64 = 11 * eta64 + (19 / 8) * (Rg.M_ρ * eta64) by
          rw [Rat.add_mul, Rat.mul_assoc], Rat.mul_add (4 * u64),
        show 4 * u64 * (11 * eta64) = (44 * u64) * eta64 by rw [← r_nmul 4 11 44 rfl]; ac_rfl,
        show 4 * u64 * ((19 / 8) * (Rg.M_ρ * eta64)) = ((19 / 2) * u64) * (Rg.M_ρ * eta64) by
          rw [← r_nmul_q_q 4 19 8 19 2 rfl]; ac_rfl,
        show (15 : Rat) * eta64 = 11 * eta64 + 4 * eta64 by rw [← r_nadd 11 4 15 rfl, Rat.add_mul]]
      ac_rfl
    have htot := r_tr hpqHi (r_ar (r_add_le hlq5 (r_ml hlq5 r_4u_nn))); rw [hlin] at htot
    have huPart : (16 + 3 / 4) * (u64 * m0) + 4 * u64 * B.penCoord j bj +
        (67 * u64) * (u64 * m0) ≤ 21 * u64 * m0 := by
      have h1' : 4 * u64 * B.penCoord j bj ≤ 4 * (u64 * m0) := by
        rw [← Rat.mul_assoc]; exact r_ml hpenCoordLe r_4u_nn
      have h' := r_add3 (Rat.le_refl (a := (16 + 3 / 4) * (u64 * m0))) h1'
        (r_mr (card_cu_n 67 1 4 rfl) humNN)
      rwa [show (16 + 3 / 4) * (u64 * m0) + 4 * (u64 * m0) + (1 / 4) * (u64 * m0) = 21 * u64 * m0
        by rw [← Rat.add_mul, ← Rat.add_mul, r_nadd_q 16 3 4 67 rfl, r_qadd_n 67 4 4 83 rfl,
          r_qadd_q 83 4 1 4 21 1 rfl, r_qeq_n 21 1 21 rfl, ← Rat.mul_assoc]] at h'
    have hePart : (15 * eta64 + (44 * u64) * eta64) +
        ((19 / 8) * (Rg.M_ρ * eta64) + ((19 / 2) * u64) * (Rg.M_ρ * eta64)) ≤
        (18 + (5 / 2) * Rg.M_ρ) * eta64 := by
      rw [Rat.add_mul]
      refine r_add_le ?_ ?_
      · have h' := r_al (c := 15 * eta64) (r_le_one_mul (card_cu_nn 44 1 rfl) r_e_nn)
        rw [show 15 * eta64 + eta64 = 16 * eta64 by
          rw [← r_nadd 15 1 16 rfl, Rat.add_mul, Rat.one_mul]] at h'
        exact r_tr h' (r_mr (r_nle 16 18 rfl) r_e_nn)
      · have h' := r_al (c := (19 / 8) * (Rg.M_ρ * eta64)) (r_mr (card_cu_q 19 2 1 8 rfl) hrmNN)
        rwa [show (19 / 8 : Rat) * (Rg.M_ρ * eta64) + (1 / 8) * (Rg.M_ρ * eta64) =
          (5 / 2) * Rg.M_ρ * eta64 by
          rw [← Rat.add_mul, r_qadd_q 19 8 1 8 5 2 rfl, Rat.mul_assoc]] at h'
    exact ⟨hpqGe, r_tr htot (r_add3 Rat.le_refl huPart hePart)⟩
  · unfold BwenProblem.penCoord; rw [hrho0, Rat.div_def, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    refine ⟨hl1ExEq.1, r_tr hl1ExEq.2 ?_⟩
    have h1 : 4 * u64 * m0 ≤ 21 * u64 * m0 := by
      rw [Rat.mul_assoc, Rat.mul_assoc]; exact r_mr (r_nle 4 21 rfl) humNN
    have h2 : 4 * eta64 ≤ (18 + (5 / 2) * Rg.M_ρ) * eta64 := by
      rw [Rat.add_mul, Rat.mul_assoc]
      exact r_tr (r_mr (r_nle 4 18 rfl) r_e_nn) (r_le_add_r (r_mn (r_qnn 5 2 rfl) hrmNN))
    rw [Rat.add_assoc (B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj),
      Rat.add_assoc (B.lamPos j * ratPosPart bj + B.lamNeg j * ratNegPart bj)]
    exact r_al (r_add_le h1 h2)

theorem pu_pen_acc_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    (hMl0200 : M_lam0 ≤ pow2Z 200) {c : Nat} (hcLt : c < K)
    {j : Fin p} {bj penHi l0Hi lam0j pq penEx l0Ex : Rat}
    (hbj : bj.abs ≤ Rg.M_β) (hlam0NN : 0 ≤ lam0j) (hlam0Le : lam0j ≤ M_lam0)
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (c : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (c : Rat) * M_lam0)
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (c : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (c : Rat) * puL0Step K M_lam0)
    (hpqGe : B.penCoord j bj ≤ pq)
    (hpqUb : pq ≤ B.penCoord j bj + 21 * u64 * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ +
      (18 + (5 / 2) * Rg.M_ρ) * eta64) :
    (penHi + pq).abs ≤ pow2Z 950 ∧ (l0Hi + lam0j).abs ≤ pow2Z 950 ∧
    ∀ penN l0N : Rat,
      penHi + pq ≤ penN → penN ≤ penHi + pq + 4 * u64 * (penHi + pq).abs + 4 * eta64 →
      l0Hi + lam0j ≤ l0N → l0N ≤ l0Hi + lam0j + 4 * u64 * (l0Hi + lam0j).abs + 4 * eta64 →
      penEx + B.penCoord j bj ≤ penN ∧
      penN ≤ penEx + B.penCoord j bj + ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ ∧
      l0Ex + lam0j ≤ l0N ∧
      l0N ≤ l0Ex + lam0j + ((c + 1 : Nat) : Rat) * puL0Step K M_lam0 := by
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  have ⟨hm0NN, hm0_602, _⟩ := pu_pen0_bounds Rg
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hK1 : (1 : Rat) ≤ (K : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.lt_of_le_of_lt (Nat.zero_le c) hcLt)
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt hcLt)
  have hc1Le : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hcLt
  have ⟨hpenCoordNN, hpenCoordLe⟩ := pu_penCoord_bounds Rg j hbj
  have hMrE_le : Rg.M_ρ * eta64 ≤ 1 := card_MrE_le Rg
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have hKm0NN : 0 ≤ (K : Rat) * m0 := r_mn r_nn hm0NN
  have hKMl0NN : 0 ≤ (K : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hPenSumUb : penHi + pq ≤ (K : Rat) * m0 +
      (K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * Rg.M_ρ) * eta64) +
      21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64 := by
    have hstepNN : 0 ≤ 24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) + (24 + 3 * Rg.M_ρ) * eta64 :=
      r_an (r_an (r_mn (r_mn (r_nle 0 24 rfl) r_u_nn) hm0NN)
        (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hKm0NN))
        (r_mn (r_an (r_nle 0 24 rfl) (r_mn (r_nle 0 3 rfl) Rg.hMρ)) r_e_nn)
    have h1 := r_mr hcLeK hstepNN
    have h2 : penEx + B.penCoord j bj ≤ (K : Rat) * m0 := by
      have ha := r_add_le hpenExUb hpenCoordLe
      rw [show (c : Rat) * m0 + m0 = ((c + 1 : Nat) : Rat) * m0 by
        rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]] at ha
      exact r_tr ha (r_mr hc1Le hm0NN)
    unfold puPenStep at hpenHi; dsimp only [m0] at hpenExUb hpenHi hpqUb ⊢
    have hsum := r_add_le hpenHi hpqUb
    rw [show penEx + (c : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) +
          (24 + 3 * Rg.M_ρ) * eta64) +
        (B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) =
        (penEx + B.penCoord j bj) + (c : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) +
          (24 + 3 * Rg.M_ρ) * eta64) + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64 by ac_rfl]
      at hsum
    exact r_tr hsum (r_add4 h2 h1 Rat.le_refl Rat.le_refl)
  have hK_err : (K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0)) + 21 * u64 * m0 ≤
      (1 / 4) * ((K : Rat) * m0) := by
    have h1 := r_mr (card_cu_n 24 1 16 rfl) hm0NN
    have h2 : 5 * u64 * ((K : Rat) * m0) ≤ (1 / 16) * m0 := by
      rw [show 5 * u64 * ((K : Rat) * m0) = (5 * (K : Rat) * u64) * m0 by ac_rfl]
      exact r_mr (card_mu_q hK16N 5 1 16 rfl) hm0NN
    have h3 : 21 * u64 * m0 ≤ (1 / 16) * ((K : Rat) * m0) := by
      have hm := r_mr (card_cu_n 21 1 16 rfl) hm0NN
      have hk := r_ml (r_mr hK1 hm0NN) (r_qnn 1 16 rfl); rw [Rat.one_mul] at hk
      exact r_tr hm hk
    have h12 := r_ml (r_add_le h1 h2) (r_nn (n := K))
    rw [← Rat.add_mul, r_qadd_q 1 16 1 16 1 8 rfl, show (K : Rat) * ((1 / 8) * m0) =
      (1 / 8) * ((K : Rat) * m0) by ac_rfl] at h12
    have hsum := r_add_le h12 h3
    rw [← Rat.add_mul, r_qadd_q 1 8 1 16 3 16 rfl] at hsum
    exact r_tr hsum (r_mr (r_qle 3 16 1 4 rfl) hKm0NN)
  have hE_lin : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64 ≤
      400000 * eta64 + 50000 * (Rg.M_ρ * eta64) := by
    have hm1 : ((K : Rat) * 24 + 18) * eta64 ≤ 400000 * eta64 :=
      r_mr (r_tr (r_ar (r_mr hK16 (r_nle 0 24 rfl))) (by
        rw [r_nmul 16384 24 393216 rfl, r_nadd 393216 18 393234 rfl]
        exact r_nle 393234 400000 rfl)) r_e_nn
    have hm2 : ((K : Rat) * 3 + 5 / 2) * (Rg.M_ρ * eta64) ≤ 50000 * (Rg.M_ρ * eta64) :=
      r_mr (r_tr (r_add_le (r_mr hK16 (r_nle 0 3 rfl)) (r_qle_n 5 2 3 rfl)) (by
        rw [r_nmul 16384 3 49152 rfl, r_nadd 49152 3 49155 rfl]
        exact r_nle 49155 50000 rfl)) hrmNN
    have heq : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64 =
        ((K : Rat) * 24 + 18) * eta64 + ((K : Rat) * 3 + 5 / 2) * (Rg.M_ρ * eta64) := by
      simp only [Rat.add_mul, Rat.mul_add]; ac_rfl
    rw [heq]; exact r_add_le hm1 hm2
  have hPenSp : (K : Rat) * m0 + (K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0) +
        (24 + 3 * Rg.M_ρ) * eta64) + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64 =
      (K : Rat) * m0 + ((K : Rat) * (24 * u64 * m0 + 5 * u64 * ((K : Rat) * m0)) +
        21 * u64 * m0) +
      ((K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64) := by
    rw [Rat.mul_add (K : Rat)]; ac_rfl
  have h4uPen : 4 * u64 * (penHi + pq) ≤ 5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 +
      eta64 := by
    have hE_err : 4 * u64 * ((K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) +
        (18 + (5 / 2) * Rg.M_ρ) * eta64) ≤ (1 / 2) * Rg.M_ρ * eta64 + eta64 := by
      refine r_tr (r_ml hE_lin r_4u_nn) ?_
      rw [Rat.mul_add, show 4 * u64 * (400000 * eta64) = (1600000 * u64) * eta64 by
          rw [← r_nmul 4 400000 1600000 rfl]; ac_rfl,
        show 4 * u64 * (50000 * (Rg.M_ρ * eta64)) = (200000 * u64) * (Rg.M_ρ * eta64) by
          rw [← r_nmul 4 50000 200000 rfl]; ac_rfl,
        Rat.add_comm ((1 / 2) * Rg.M_ρ * eta64), Rat.mul_assoc (1 / 2)]
      exact r_add_le (r_le_one_mul (card_cu_nn 1600000 1 rfl) r_e_nn)
        (r_mr (card_cu_n 200000 1 2 rfl) hrmNN)
    refine r_tr (r_ml (hPenSp ▸ hPenSumUb) r_4u_nn) ?_
    rw [Rat.mul_add, Rat.mul_add]
    have hkm := r_ml hK_err r_4u_nn; rw [r_4u_q4] at hkm
    have hsum := r_add3 (Rat.le_refl (a := 4 * u64 * ((K : Rat) * m0))) hkm hE_err
    rwa [r_4u_p1, ← Rat.add_assoc] at hsum
  have hPenAbs : (penHi + pq).abs = penHi + pq :=
    r_abs_nn (r_an (r_tr hpenExNN hpenLo) (r_tr hpenCoordNN hpqGe))
  have hPen950 : (penHi + pq).abs ≤ pow2Z 950 := by
    rw [hPenAbs]
    have h1 : (K : Rat) * m0 ≤ pow2Z 616 := by
      have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
      have hm := rat_mul_le_mul r_nn hm0NN h14 hm0_602; rwa [← pow2Z_add] at hm
    have h3 : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) + (18 + (5 / 2) * Rg.M_ρ) * eta64 ≤ 100000 :=
      r_tr hE_lin (r_tr (r_add_le (card_ce_nn 400000 1 rfl)
        (by have h := r_ml hMrE_le (r_nle 0 50000 rfl); rwa [Rat.mul_one] at h))
        (by rw [r_nadd 1 50000 50001 rfl]; exact r_nle 50001 100000 rfl))
    have h1l : (100000 : Rat) ≤ pow2Z 616 :=
      r_tr (by rw [pow2Z_ofNat_eq 17]; exact r_nle 100000 (2 ^ 17) rfl) (pow2Z_le_of_le (by decide))
    rw [hPenSp] at hPenSumUb
    exact r_tr hPenSumUb (r_p2_sum3 h1
      (r_tr hK_err (r_tr (r_le_one_mul (r_qle_n 1 4 1 rfl) hKm0NN) h1)) (r_tr h3 h1l) (by decide))
  have hL0SumUb : l0Hi + lam0j ≤ (K : Rat) * M_lam0 +
      (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) := by
    have hstepNN : 0 ≤ 5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64 :=
      r_an (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hKMl0NN) (r_mn (r_nle 0 5 rfl) r_e_nn)
    have h2 : l0Ex + lam0j ≤ (K : Rat) * M_lam0 :=
      r_tr (r_nat_s1 c M_lam0 ▸ r_add_le hl0ExUb hlam0Le) (r_mr hc1Le hMl0NN)
    unfold puL0Step at hl0Hi
    have hsum := r_ar (c := lam0j) hl0Hi
    rw [show l0Ex + (c : Rat) * (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) + lam0j =
        (l0Ex + lam0j) + (c : Rat) * (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) by ac_rfl]
      at hsum
    exact r_tr hsum (r_add_le h2 (r_mr hcLeK hstepNN))
  have h4uL0 : 4 * u64 * (l0Hi + lam0j) ≤ 5 * u64 * ((K : Rat) * M_lam0) + eta64 := by
    refine r_tr (r_ml hL0SumUb r_4u_nn) ?_
    rw [Rat.mul_add, Rat.mul_add (K : Rat), Rat.mul_add,
      show 4 * u64 * ((K : Rat) * (5 * u64 * ((K : Rat) * M_lam0))) =
        4 * u64 * ((5 * (K : Rat) * u64) * ((K : Rat) * M_lam0)) by ac_rfl,
      show 4 * u64 * ((K : Rat) * (5 * eta64)) = (20 * (K : Rat) * u64) * eta64 by
        rw [← r_nmul 4 5 20 rfl]; ac_rfl]
    have h3 := r_ml (r_mr (card_mu_q hK16N 5 1 4 rfl) hKMl0NN) r_4u_nn; rw [r_4u_q4] at h3
    have hsum := r_add3 (Rat.le_refl (a := 4 * u64 * ((K : Rat) * M_lam0))) h3
      (r_le_one_mul (card_mu_nn hK16N 20 1 rfl) r_e_nn)
    rwa [r_4u_p1, Rat.add_assoc] at hsum
  have hL0Abs : (l0Hi + lam0j).abs = l0Hi + lam0j :=
    r_abs_nn (r_an (r_tr hl0ExNN hl0Lo) hlam0NN)
  have hL0950 : (l0Hi + lam0j).abs ≤ pow2Z 950 := by
    rw [hL0Abs]
    have h1 : (K : Rat) * M_lam0 ≤ pow2Z 214 := by
      have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
      have hm := rat_mul_le_mul r_nn hMl0NN h14 hMl0200; rwa [← pow2Z_add] at hm
    have h2 : (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0)) ≤ (K : Rat) * M_lam0 := by
      rw [show (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0)) =
        (5 * (K : Rat) * u64) * ((K : Rat) * M_lam0) by ac_rfl]
      exact r_le_one_mul (card_mu_nn hK16N 5 1 rfl) hKMl0NN
    have h4 : (K : Rat) * (5 * eta64) ≤ 1 := by
      rw [show (K : Rat) * (5 * eta64) = 5 * (K : Rat) * eta64 by ac_rfl]
      exact card_me_nn hK16N 5 1 rfl
    rw [Rat.mul_add (K : Rat), ← Rat.add_assoc] at hL0SumUb
    exact r_tr hL0SumUb (r_p2_sum3 h1 (r_tr h2 h1) (r_tr h4 (pow2Z_one_le (k := 214) (by decide)))
      (by decide))
  refine ⟨hPen950, hL0950, fun penN l0N hP1 hP2 hL1 hL2 => ?_⟩
  rw [hPenAbs] at hP2; rw [hL0Abs] at hL2
  refine ⟨r_tr (r_add_le hpenLo hpqGe) hP1, ?_, r_tr (r_ar hl0Lo) hL1, ?_⟩
  · have hc1 : ((c + 1 : Nat) : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ =
        (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ + puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ := by
      rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    have hStep : (21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) +
        (5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 + eta64) + 4 * eta64 ≤
        puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ := by
      unfold puPenStep; dsimp only [m0]
      have heq : (21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) +
          (5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 + eta64) + 4 * eta64 =
          21 * (u64 * m0) + 5 * u64 * ((K : Rat) * m0) + (23 * eta64 + 3 * (Rg.M_ρ * eta64)) := by
        rw [Rat.add_mul, show (23 : Rat) * eta64 = 18 * eta64 + eta64 + 4 * eta64 by
            rw [← r_nadd 19 4 23 rfl, ← r_nadd 18 1 19 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul],
          show (3 : Rat) * (Rg.M_ρ * eta64) = (5 / 2) * Rg.M_ρ * eta64 + (1 / 2) * Rg.M_ρ * eta64 by
            rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.add_mul, r_qadd_q 5 2 1 2 3 1 rfl,
              r_qeq_n 3 1 3 rfl]]
        ac_rfl
      rw [heq, show (24 + 3 * Rg.M_ρ) * eta64 = 24 * eta64 + 3 * (Rg.M_ρ * eta64) by
          rw [Rat.add_mul, Rat.mul_assoc],
        show 24 * u64 * m0 = 24 * (u64 * m0) by ac_rfl]
      exact r_add3 (r_mr (r_nle 21 24 rfl) (r_mn r_u_nn hm0NN)) Rat.le_refl
        (r_ar (r_mr (r_nle 23 24 rfl) r_e_nn))
    have h1 := r_tr hP2 (r_ar (r_add_le (r_add_le hpenHi hpqUb) h4uPen))
    rw [show penEx + (c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ +
          (B.penCoord j bj + 21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) +
          (5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 + eta64) + 4 * eta64 =
        penEx + B.penCoord j bj + ((c : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ +
          ((21 * u64 * m0 + (18 + (5 / 2) * Rg.M_ρ) * eta64) +
            (5 * u64 * ((K : Rat) * m0) + (1 / 2) * Rg.M_ρ * eta64 + eta64) + 4 * eta64)) by
      ac_rfl] at h1
    rw [hc1]; exact r_tr h1 (r_al (r_al hStep))
  · have hc1 : ((c + 1 : Nat) : Rat) * puL0Step K M_lam0 =
        (c : Rat) * puL0Step K M_lam0 + puL0Step K M_lam0 := by
      rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    have h1 := r_tr hL2 (r_ar (r_add_le (r_ar hl0Hi) h4uL0))
    have heq : l0Ex + (c : Rat) * puL0Step K M_lam0 + lam0j +
        (5 * u64 * ((K : Rat) * M_lam0) + eta64) + 4 * eta64 =
        l0Ex + lam0j + ((c : Rat) * puL0Step K M_lam0 + puL0Step K M_lam0) := by
      unfold puL0Step
      rw [show (5 : Rat) * eta64 = eta64 + 4 * eta64 by
        rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
      ac_rfl
    rw [hc1, ← heq]; exact h1

theorem pu_fit_step_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {i : Nat} (hiLt : i < n) {resEx rLo rHi ra fitEx fitHi : Rat}
    (hresExBd : resEx.abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)
    (hrLo1 : resEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLo) (hrLo2 : rLo ≤ resEx)
    (hrHi1 : resEx ≤ rHi) (hrHi2 : rHi ≤ resEx + (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hraDef : ra = if rLo.abs > rHi.abs then rLo.abs else rHi.abs)
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (i : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (i : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β)) :
    ratSq resEx ≤ ratSq ra ∧ (ra * ra).abs ≤ pow2Z 950 ∧
    ∀ sq : Rat, ra * ra ≤ sq → sq ≤ ra * ra + 4 * u64 * (ra * ra).abs + 4 * eta64 →
      (fitHi + sq).abs ≤ pow2Z 950 ∧
      ∀ fitN : Rat, fitHi + sq ≤ fitN →
        fitN ≤ fitHi + sq + 4 * u64 * (fitHi + sq).abs + 4 * eta64 →
        fitEx + ratSq resEx ≤ fitN ∧
        fitN ≤ fitEx + ratSq resEx + ((i + 1 : Nat) : Rat) *
          (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hdraNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hradNN : 0 ≤ ra := by rw [hraDef]; split; exact rat_abs_nonneg _; exact rat_abs_nonneg _
  have hraUb : ra ≤ resEx.abs + dra := by
    have hL : rLo.abs ≤ resEx.abs + dra := by
      rw [rat_abs_le_iff]; constructor
      · have hneg : -resEx.abs ≤ resEx := by
          have h := Rat.neg_le_neg (rat_neg_le_abs resEx); rwa [Rat.neg_neg] at h
        rw [show -(resEx.abs + dra) = -resEx.abs - dra by rw [Rat.sub_eq_add_neg, Rat.neg_add]]
        exact r_tr (r_sub_le hneg Rat.le_refl) hrLo1
      · exact r_tr hrLo2 (r_tr (rat_le_abs resEx) (r_le_add_r hdraNN))
    have hH : rHi.abs ≤ resEx.abs + dra := by
      rw [rat_abs_le_iff]; constructor
      · have h1 := r_tr (by have h := Rat.neg_le_neg (rat_neg_le_abs resEx); rwa [Rat.neg_neg] at h)
          hrHi1
        exact r_tr (Rat.neg_le_neg (r_le_add_r (a := resEx.abs) hdraNN)) h1
      · exact r_tr hrHi2 (r_ar (rat_le_abs resEx))
    rw [hraDef]; split; exact hL; exact hH
  have hraMax : ra ≤ mr + (K : Rat) * (20 * u64 * mr + 20 * eta64) := by
    have hdraLe : dra ≤ (K : Rat) * (20 * u64 * mr + 20 * eta64) := by
      dsimp only [dra]; unfold puDeltaRStep; dsimp only [mr]
      exact r_ml (r_add_le (r_mr (r_mr (r_nle 10 20 rfl) r_u_nn) hMrNN)
        (r_mr (r_nle 10 20 rfl) r_e_nn)) r_nn
    exact r_tr hraUb (r_add_le hresExBd hdraLe)
  have hraSqGe : ratSq resEx ≤ ratSq ra := by
    have hab : resEx.abs ≤ ra := by
      have hLge : -resEx ≤ rLo.abs := r_tr (Rat.neg_le_neg hrLo2) (rat_neg_le_abs rLo)
      have hHge : resEx ≤ rHi.abs := r_tr hrHi1 (rat_le_abs rHi)
      rw [hraDef, rat_abs_eq resEx]
      by_cases hgt : rLo.abs > rHi.abs
      · simp only [hgt, ↓reduceIte]
        by_cases hp : 0 ≤ resEx
        · simp only [hp, ↓reduceIte]; exact r_tr hHge (Rat.le_of_lt hgt)
        · simp only [hp, ↓reduceIte]; exact hLge
      · simp only [hgt, ↓reduceIte]
        have hle : rLo.abs ≤ rHi.abs := Rat.not_lt.mp hgt
        by_cases hp : 0 ≤ resEx
        · simp only [hp, ↓reduceIte]; exact hHge
        · simp only [hp, ↓reduceIte]; exact r_tr hLge hle
    exact rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hradNN]; exact hab)
  have hraSqLeR2 : ratSq ra ≤ r2m := by
    dsimp only [r2m]; unfold puR2Max; exact r_sq_mono hradNN hraMax
  have hraSqDiff : ratSq ra ≤ ratSq resEx + 2 * mr * dra + ratSq dra := by
    have h1 := r_sq_mono hradNN hraUb
    rw [r_sq_add, rat_abs_sq] at h1
    exact r_tr h1 (r_ar (r_al (r_mr (r_ml hresExBd (r_nle 0 2 rfl)) hdraNN)))
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hraAbs : (ra * ra).abs = ratSq ra := r_abs_nn (ratSq_nonneg ra)
  have hra950 : (ra * ra).abs ≤ pow2Z 950 := by
    rw [hraAbs]; exact r_tr hraSqLeR2 (r_tr hr2m832 (pow2Z_le_of_le (by decide)))
  refine ⟨hraSqGe, hra950, fun sq hsqLo hsqHi => ?_⟩
  rw [hraAbs] at hsqHi
  have h4r2 : 4 * u64 * ratSq ra ≤ 4 * u64 * r2m := r_ml hraSqLeR2 (r_mn (r_nle 0 4 rfl) r_u_nn)
  have hsqUb : sq ≤ ratSq resEx + puFitRowAct K Rg.M_X Rg.M_y Rg.M_β := by
    have hsqE : ra * ra = ratSq ra := rfl
    rw [hsqE] at hsqHi; unfold puFitRowAct; dsimp only [mr, r2m, dra] at hraSqDiff h4r2 ⊢
    have h1 := r_tr hsqHi (r_ar (r_add_le hraSqDiff h4r2))
    rwa [show ratSq resEx + 2 * mr * dra + ratSq dra + 4 * u64 * r2m + 4 * eta64 =
      ratSq resEx + (2 * mr * dra + ratSq dra + 4 * u64 * r2m + 4 * eta64) by ac_rfl] at h1
  have hsqLeR2 : sq ≤ r2m + 4 * u64 * r2m + 4 * eta64 :=
    r_tr hsqHi (r_ar (r_add_le hraSqLeR2 h4r2))
  have hMrDraSq : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := card_mr_dra_sq K Rg
  have hn20N : n ≤ 1048576 := hnMax
  have hn20 : (n : Rat) ≤ 1048576 := Rat.natCast_le_natCast.mpr hn20N
  have hi1LeN : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hiLt
  have hnr2NN : 0 ≤ (n : Rat) * r2m := r_mn r_nn hr2mNN
  have hFitSumUb : fitHi + sq ≤ (n : Rat) * r2m +
      (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
    have h1 : fitHi ≤ (i : Rat) * r2m +
        (i : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
      have hm := r_ml hMrDraSq (r_nn (n := i))
      have ha := r_tr hfitHi (r_ar hfitExUb)
      unfold puFitRowAct puFitAddStep at ha; dsimp only [mr, r2m, dra] at hm ha ⊢
      have heq : (i : Rat) * ratSq mr + (i : Rat) * (2 * mr * dra + ratSq dra + 4 * u64 * r2m +
            4 * eta64 + (5 * u64 * ((n : Rat) * r2m) + 5 * eta64)) =
          (i : Rat) * (ratSq mr + 2 * mr * dra + ratSq dra) +
          (i : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
        rw [show (9 : Rat) * eta64 = 4 * eta64 + 5 * eta64 by
          rw [← r_nadd 4 5 9 rfl, Rat.add_mul]]
        simp only [Rat.mul_add]; ac_rfl
      rw [heq] at ha; exact r_tr ha (r_ar hm)
    let T : Rat := 4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64
    have htermNN : 0 ≤ T := r_an (r_an (r_mn r_4u_nn hr2mNN)
      (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hnr2NN)) (r_mn (r_nle 0 9 rfl) r_e_nn)
    have h2 : (i : Rat) * r2m + r2m ≤ (n : Rat) * r2m :=
      r_tr (r_nat_s1 i r2m ▸ Rat.le_refl) (r_mr hi1LeN hr2mNN)
    have h3 : (i : Rat) * T + (4 * u64 * r2m + 4 * eta64) ≤ (n : Rat) * T := by
      have hle1 : 4 * u64 * r2m + 4 * eta64 ≤ T :=
        r_add_le (r_le_add_r (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hnr2NN))
          (r_mr (r_nle 4 9 rfl) r_e_nn)
      have ha := r_al (c := (i : Rat) * T) hle1; rw [← r_nat_s1] at ha
      exact r_tr ha (r_mr hi1LeN htermNN)
    have hsum := r_add_le h1 hsqLeR2
    rw [show (i : Rat) * r2m + (i : Rat) * T + (r2m + 4 * u64 * r2m + 4 * eta64) =
      ((i : Rat) * r2m + r2m) + ((i : Rat) * T + (4 * u64 * r2m + 4 * eta64)) by ac_rfl] at hsum
    exact r_tr hsum (r_add_le h2 h3)
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h1 := r_add_le (card_cu_n 4 1 8 rfl) (card_mu_q hn20N 5 1 8 rfl)
    rwa [r_qadd_q 1 8 1 8 1 4 rfl] at h1
  have hFitSp : (n : Rat) * r2m + (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) +
        9 * eta64) =
      (n : Rat) * r2m + (4 * u64 + 5 * (n : Rat) * u64) * ((n : Rat) * r2m) +
        (9 * (n : Rat) * eta64) := by simp only [Rat.mul_add, Rat.add_mul]; ac_rfl
  have h4uFit : 4 * u64 * (fitHi + sq) ≤ 5 * u64 * ((n : Rat) * r2m) + eta64 := by
    refine r_tr (r_ml (hFitSp ▸ hFitSumUb) r_4u_nn) ?_
    rw [Rat.mul_add, Rat.mul_add, show 4 * u64 * (9 * (n : Rat) * eta64) =
      (36 * (n : Rat) * u64) * eta64 by rw [← r_nmul 4 9 36 rfl]; ac_rfl]
    have h2 := r_ml (r_mr h5nu hnr2NN) r_4u_nn; rw [r_4u_q4] at h2
    have hsum := r_add3 (Rat.le_refl (a := 4 * u64 * ((n : Rat) * r2m))) h2
      (r_le_one_mul (card_mu_nn hn20N 36 1 rfl) r_e_nn)
    rwa [r_4u_p1] at hsum
  have hFitAbs : (fitHi + sq).abs = fitHi + sq :=
    r_abs_nn (r_an (r_tr hfitExNN hfitLo) (r_tr (ratSq_nonneg ra) hsqLo))
  have hFit950 : (fitHi + sq).abs ≤ pow2Z 950 := by
    rw [hFitAbs]
    have hnr : (n : Rat) * r2m ≤ pow2Z 852 := by
      have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by rw [pow2Z_ofNat_eq 20]; exact hn20
      have hm := rat_mul_le_mul r_nn hr2mNN h20 hr2m832; rwa [← pow2Z_add] at hm
    have h1 := r_tr (r_mr h5nu hnr2NN) (r_tr (r_le_one_mul (r_qle_n 1 4 1 rfl) hnr2NN) hnr)
    rw [hFitSp] at hFitSumUb
    exact r_tr hFitSumUb (r_p2_sum3 hnr h1
      (r_tr (card_me_nn hn20N 9 1 rfl) (pow2Z_one_le (k := 852) (by decide))) (by decide))
  refine ⟨hFit950, fun fitN hFN1 hFN2 => ?_⟩
  rw [hFitAbs] at hFN2
  have hsqGe : ratSq resEx ≤ sq := r_tr hraSqGe hsqLo
  refine ⟨r_tr (r_add_le hfitLo hsqGe) hFN1, ?_⟩
  have htot := r_tr hFN2 (r_ar (r_add_le (r_add_le hfitHi hsqUb) h4uFit))
  have heq : fitEx + (i : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      (ratSq resEx + puFitRowAct K Rg.M_X Rg.M_y Rg.M_β) +
      (5 * u64 * ((n : Rat) * r2m) + eta64) + 4 * eta64 =
      fitEx + ratSq resEx + ((i + 1 : Nat) : Rat) *
        (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
    rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    unfold puFitAddStep; dsimp only [r2m]
    rw [show (5 : Rat) * eta64 = eta64 + 4 * eta64 by
      rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
    ac_rfl
  exact heq ▸ htot

private theorem pu_card_r2_row_bound {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    puR2Max K Rg.M_X Rg.M_y Rg.M_β ≤ (5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64 ∧
    puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤
      60 * ((n : Rat) + (p : Rat) + 1) * u64 * ratSq Rg.M_r +
      60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMrLe := pu_mrK_le_Mr Rg hKp
  have hn20N : n ≤ 1048576 := hnMax
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hKLeP : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hpeNN : 0 ≤ (p : Rat) * eta64 := r_mn r_nn r_e_nn
  have hkeNN : 0 ≤ (K : Rat) * eta64 := r_mn r_nn r_e_nn
  have hR2Exact : r2m ≤ (5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64 := by
    have h20Ku : 20 * (K : Rat) * u64 ≤ 1 / 16 := card_mu_q hK16N 20 1 16 rfl
    have h20Ke : 20 * (K : Rat) * eta64 ≤ 1 / 512 := by
      have h1 := card_eta64_small (20 * K) (Nat.le_trans (Nat.mul_le_mul_left 20 hK16N) (by decide))
      rwa [Rat.natCast_mul] at h1
    have hmr1 : mr + 20 * (K : Rat) * u64 * mr ≤ (17 / 16) * Rg.M_r := by
      have hm := r_add_le hMrLe (r_tr (r_mr h20Ku hMrNN) (r_ml hMrLe (r_qnn 1 16 rfl)))
      rwa [show Rg.M_r + (1 / 16) * Rg.M_r = (17 / 16) * Rg.M_r by
        rw [← r_nadd_q 1 1 16 17 rfl, Rat.add_mul, Rat.one_mul]] at hm
    have hr2e : r2m = ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) := by
      dsimp only [r2m]; unfold puR2Max; congr 1; dsimp only [mr]
      rw [Rat.mul_add (K : Rat)]; ac_rfl
    rw [hr2e]
    have h1 : ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) ≤
        (17 / 16) * ratSq (mr + 20 * (K : Rat) * u64 * mr) +
        17 * ratSq (20 * (K : Rat) * eta64) := by
      let A := mr + 20 * (K : Rat) * u64 * mr
      let Bv := 20 * (K : Rat) * eta64
      have hnn := ratSq_nonneg ((1 / 4) * A - 4 * Bv)
      have hid : ratSq ((1 / 4) * A - 4 * Bv) =
          (17 / 16) * ratSq A + 17 * ratSq Bv - ratSq (A + Bv) := by
        unfold ratSq
        simp only [r_sub_mul, r_mul_sub, Rat.add_mul, Rat.mul_add]
        have h16 : (1 / 4 : Rat) * A * ((1 / 4) * A) = (1 / 16) * (A * A) := by
          rw [show (1 / 4 : Rat) * A * ((1 / 4) * A) = ((1 / 4) * (1 / 4)) * (A * A) by ac_rfl,
            r_qmul_q 1 4 1 4 1 16 rfl]
        have h1a : (1 / 4 : Rat) * A * (4 * Bv) = A * Bv := by
          rw [show (1 / 4 : Rat) * A * (4 * Bv) = ((1 / 4) * 4) * (A * Bv) by ac_rfl,
            r_qmul_n 1 4 4 1 rfl, Rat.one_mul]
        have h1b : 4 * Bv * ((1 / 4) * A) = A * Bv := by
          rw [show 4 * Bv * ((1 / 4) * A) = (4 * (1 / 4)) * (A * Bv) by ac_rfl,
            r_nmul_q 4 1 4 1 rfl, Rat.one_mul]
        have h16b : 4 * Bv * (4 * Bv) = 16 * (Bv * Bv) := by
          rw [← r_nmul 4 4 16 rfl]; ac_rfl
        have h17a : (17 / 16 : Rat) * (A * A) = A * A + (1 / 16) * (A * A) := by
          rw [← r_nadd_q 1 1 16 17 rfl, Rat.add_mul, Rat.one_mul]
        have h17b : (17 : Rat) * (Bv * Bv) = Bv * Bv + 16 * (Bv * Bv) := by
          rw [← r_nadd 1 16 17 rfl, Rat.add_mul, Rat.one_mul]
        rw [h16, h1a, h1b, h16b, h17a, h17b]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [Rat.mul_comm Bv A,
          show A * A + (1 / 16) * (A * A) + (Bv * Bv + 16 * (Bv * Bv)) +
            (-(A * A) + -(A * Bv) + (-(A * Bv) + -(Bv * Bv))) =
            (A * A + -(A * A)) + (Bv * Bv + -(Bv * Bv)) +
            ((1 / 16) * (A * A) + -(A * Bv) + (-(A * Bv) + 16 * (Bv * Bv))) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
      rw [hid] at hnn; exact r_le_of_sub_nn hnn
    have h2 : ratSq (mr + 20 * (K : Rat) * u64 * mr) ≤ ratSq ((17 / 16) * Rg.M_r) :=
      r_sq_mono (r_an hMrNN (r_mn (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_u_nn) hMrNN)) hmr1
    have h3 : (17 / 16) * ratSq ((17 / 16) * Rg.M_r) ≤ (5 / 4) * ratSq Rg.M_r := by
      have heq : (17 / 16) * ratSq ((17 / 16) * Rg.M_r) = (4913 / 4096) * ratSq Rg.M_r := by
        unfold ratSq
        rw [show (17 / 16 : Rat) * ((17 / 16) * Rg.M_r * ((17 / 16) * Rg.M_r)) =
          ((17 / 16) * ((17 / 16) * (17 / 16))) * (Rg.M_r * Rg.M_r) by ac_rfl,
          r_qmul_q 17 16 17 16 289 256 rfl, r_qmul_q 17 16 289 256 4913 4096 rfl]
      rw [heq]; exact r_mr (r_qle 4913 4096 5 4 rfl) (ratSq_nonneg Rg.M_r)
    have h4 : 17 * ratSq (20 * (K : Rat) * eta64) ≤ (p : Rat) * eta64 := by
      unfold ratSq
      rw [show 17 * (20 * (K : Rat) * eta64 * (20 * (K : Rat) * eta64)) =
        (20 * (K : Rat) * eta64) * (340 * ((K : Rat) * eta64)) by
        rw [← r_nmul 17 20 340 rfl]; ac_rfl]
      have hm := r_mr h20Ke (r_mn (r_nle 0 340 rfl) hkeNN)
      rw [show (1 / 512) * (340 * ((K : Rat) * eta64)) = (340 / 512) * ((K : Rat) * eta64) by
        rw [← r_qmul_n_q 1 512 340 340 512 rfl]; ac_rfl] at hm
      exact r_tr hm (r_tr (r_mr (r_qle_n 340 512 1 rfl) hkeNN) (by
        rw [Rat.one_mul]; exact r_mr hKLeP r_e_nn))
    exact r_tr h1 (r_add_le (r_tr (r_ml h2 (r_qnn 17 16 rfl)) h3) h4)
  refine ⟨hR2Exact, ?_⟩
  have hsqM : ratSq mr ≤ ratSq Rg.M_r := r_sq_mono hMrNN hMrLe
  have huMrSqNN : 0 ≤ u64 * ratSq Rg.M_r := r_mn r_u_nn (ratSq_nonneg Rg.M_r)
  have hMrENN : 0 ≤ Rg.M_r * eta64 := r_mn Rg.M_r_nonneg r_e_nn
  have h2mrDra : 2 * mr * dra ≤ 20 * (p : Rat) * u64 * ratSq Rg.M_r +
      20 * (p : Rat) * Rg.M_r * eta64 := by
    have heq : 2 * mr * dra = (20 * (K : Rat) * u64) * ratSq mr +
        (20 * (K : Rat) * eta64) * mr := by
      dsimp only [dra, mr]; unfold puDeltaRStep ratSq
      rw [Rat.mul_add (K : Rat), Rat.mul_add (2 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β),
        ← r_nmul 2 10 20 rfl]; ac_rfl
    rw [heq]
    have h1 := rat_mul_le_mul (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_u_nn) (ratSq_nonneg mr)
      (r_mr (r_ml hKLeP (r_nle 0 20 rfl)) r_u_nn) hsqM
    have h2 := rat_mul_le_mul (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_e_nn) hMrNN
      (r_mr (r_ml hKLeP (r_nle 0 20 rfl)) r_e_nn) hMrLe
    rw [show 20 * (p : Rat) * eta64 * Rg.M_r = 20 * (p : Rat) * Rg.M_r * eta64 by ac_rfl] at h2
    exact r_add_le h1 h2
  have hdraSq : ratSq dra ≤ 10 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * eta64 := by
    have h10Ku : 10 * (K : Rat) * u64 ≤ 1 / 16 := card_mu_q hK16N 10 1 16 rfl
    have h10Ke : 10 * (K : Rat) * eta64 ≤ 1 / 512 := by
      have h' := card_eta64_small (10 * K) (Nat.le_trans (Nat.mul_le_mul_left 10 hK16N) (by decide))
      rwa [Rat.natCast_mul] at h'
    have hdaEq : dra = 10 * (K : Rat) * u64 * mr + 10 * (K : Rat) * eta64 := by
      dsimp only [dra]; unfold puDeltaRStep; dsimp only [mr]; rw [Rat.mul_add (K : Rat)]; ac_rfl
    rw [hdaEq]
    have hA : ratSq (10 * (K : Rat) * u64 * mr) ≤ 5 * (p : Rat) * u64 * ratSq Rg.M_r := by
      have h1' : ratSq (10 * (K : Rat) * u64 * mr) =
          (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) * ratSq mr := by unfold ratSq; ac_rfl
      rw [h1']
      have hnn := r_mn (r_mn (r_nle 0 10 rfl) (r_nn (n := K))) r_u_nn
      have hsqK : (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) ≤ 5 * (p : Rat) * u64 := by
        have hm := r_mr h10Ku hnn
        rw [show (1 / 16) * (10 * (K : Rat) * u64) = (10 / 16) * ((K : Rat) * u64) by
          rw [← r_qmul_n_q 1 16 10 10 16 rfl]; ac_rfl] at hm
        exact r_tr hm (r_tr (r_mr (r_qle_n 10 16 5 rfl) (r_mn r_nn r_u_nn))
          (by rw [← Rat.mul_assoc]; exact r_mr (r_ml hKLeP (r_nle 0 5 rfl)) r_u_nn))
      exact rat_mul_le_mul (r_mn hnn hnn) (ratSq_nonneg mr) hsqK hsqM
    have hB : ratSq (10 * (K : Rat) * eta64) ≤ 5 * (p : Rat) * eta64 := by
      have h1' : ratSq (10 * (K : Rat) * eta64) =
          (10 * (K : Rat) * eta64) * (10 * (K : Rat) * eta64) := rfl
      rw [h1']
      have hm := r_mr h10Ke (r_mn (r_mn (r_nle 0 10 rfl) (r_nn (n := K))) r_e_nn)
      rw [show (1 / 512) * (10 * (K : Rat) * eta64) = (10 / 512) * ((K : Rat) * eta64) by
        rw [← r_qmul_n_q 1 512 10 10 512 rfl]; ac_rfl] at hm
      exact r_tr hm (r_tr (r_mr (r_qle_n 10 512 5 rfl) hkeNN)
        (by rw [← Rat.mul_assoc]; exact r_mr (r_ml hKLeP (r_nle 0 5 rfl)) r_e_nn))
    have htot := r_tr (rat_sq_add_le_two_mul _ _)
      (r_add_le (r_ml hA (r_nle 0 2 rfl)) (r_ml hB (r_nle 0 2 rfl)))
    rwa [show 2 * (5 * (p : Rat) * u64 * ratSq Rg.M_r) =
        10 * (p : Rat) * u64 * ratSq Rg.M_r by rw [← r_nmul 2 5 10 rfl]; ac_rfl,
      show 2 * (5 * (p : Rat) * eta64) = 10 * (p : Rat) * eta64 by
        rw [← r_nmul 2 5 10 rfl]; ac_rfl] at htot
  have h4r2' : 4 * u64 * r2m ≤ 5 * u64 * ratSq Rg.M_r + (p : Rat) * eta64 := by
    refine r_tr (r_ml hR2Exact r_4u_nn) ?_
    rw [Rat.mul_add, show 4 * u64 * ((5 / 4) * ratSq Rg.M_r) = 5 * u64 * ratSq Rg.M_r by
        rw [show 4 * u64 * ((5 / 4) * ratSq Rg.M_r) = (4 * (5 / 4)) * (u64 * ratSq Rg.M_r) by
          ac_rfl, r_nmul_q 4 5 4 5 rfl, Rat.mul_assoc],
      show 4 * u64 * ((p : Rat) * eta64) = (4 * u64) * ((p : Rat) * eta64) by ac_rfl]
    exact r_al (r_le_one_mul (card_cu_nn 4 1 rfl) hpeNN)
  have h5nr2' : 5 * u64 * ((n : Rat) * r2m) ≤ 7 * (n : Rat) * u64 * ratSq Rg.M_r +
      (p : Rat) * eta64 := by
    refine r_tr (r_ml (r_ml hR2Exact (r_nn (n := n))) (r_mn (r_nle 0 5 rfl) r_u_nn)) ?_
    rw [Rat.mul_add (n : Rat), Rat.mul_add,
      show 5 * u64 * ((n : Rat) * ((5 / 4) * ratSq Rg.M_r)) =
        (25 / 4) * ((n : Rat) * (u64 * ratSq Rg.M_r)) by
        rw [← r_nmul_q_q 5 5 4 25 4 rfl]; ac_rfl,
      show 5 * u64 * ((n : Rat) * ((p : Rat) * eta64)) =
        (5 * (n : Rat) * u64) * ((p : Rat) * eta64) by ac_rfl,
      show 7 * (n : Rat) * u64 * ratSq Rg.M_r = 7 * ((n : Rat) * (u64 * ratSq Rg.M_r)) by ac_rfl]
    exact r_add_le (r_mr (r_qle_n 25 4 7 rfl) (r_mn (r_nn (n := n)) huMrSqNN))
      (r_le_one_mul (card_mu_nn hn20N 5 1 rfl) hpeNN)
  unfold puFitRowAct puFitAddStep; dsimp only [mr, r2m, dra] at h2mrDra hdraSq h4r2' h5nr2' ⊢
  have hsum := r_add4 (r_add_le h2mrDra hdraSq) h4r2' (Rat.le_refl (a := 4 * eta64))
    (r_ar (c := 5 * eta64) h5nr2')
  refine r_tr hsum ?_
  have hR1 : (20 * (p : Rat) * u64 * ratSq Rg.M_r + 20 * (p : Rat) * Rg.M_r * eta64 +
        (10 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * eta64)) +
      (5 * u64 * ratSq Rg.M_r + (p : Rat) * eta64) + 4 * eta64 +
      (7 * (n : Rat) * u64 * ratSq Rg.M_r + (p : Rat) * eta64 + 5 * eta64) =
      (7 * ((n : Rat) * (u64 * ratSq Rg.M_r)) + 30 * ((p : Rat) * (u64 * ratSq Rg.M_r)) +
        5 * (u64 * ratSq Rg.M_r)) +
      (20 * ((p : Rat) * (Rg.M_r * eta64)) + 12 * ((p : Rat) * eta64) + 9 * eta64) := by
    rw [show (30 : Rat) * ((p : Rat) * (u64 * ratSq Rg.M_r)) =
        20 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * u64 * ratSq Rg.M_r by
        rw [← r_nadd 20 10 30 rfl, Rat.add_mul]; ac_rfl,
      show (12 : Rat) * ((p : Rat) * eta64) = 10 * (p : Rat) * eta64 + (p : Rat) * eta64 +
        (p : Rat) * eta64 by
        rw [← r_nadd 11 1 12 rfl, ← r_nadd 10 1 11 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        ac_rfl,
      show (9 : Rat) * eta64 = 4 * eta64 + 5 * eta64 by rw [← r_nadd 4 5 9 rfl, Rat.add_mul]]
    ac_rfl
  have hR2 : 60 * ((n : Rat) + (p : Rat) + 1) * u64 * ratSq Rg.M_r +
      60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64 =
      (60 * ((n : Rat) * (u64 * ratSq Rg.M_r)) + 60 * ((p : Rat) * (u64 * ratSq Rg.M_r)) +
        60 * (u64 * ratSq Rg.M_r)) +
      ((60 * ((p : Rat) * (Rg.M_r * eta64)) + 60 * ((p : Rat) * eta64) + 60 * eta64) +
        60 * (Rg.M_r * eta64)) := by
    simp only [Rat.add_mul, Rat.mul_add, Rat.mul_one]; ac_rfl
  rw [hR1, hR2]
  exact r_add_le
    (r_add3 (r_mr (r_nle 7 60 rfl) (r_mn r_nn huMrSqNN))
      (r_mr (r_nle 30 60 rfl) (r_mn r_nn huMrSqNN)) (r_mr (r_nle 5 60 rfl) huMrSqNN))
    (r_tr (r_add3 (r_mr (r_nle 20 60 rfl) (r_mn r_nn hMrENN))
      (r_mr (r_nle 12 60 rfl) hpeNN) (r_mr (r_nle 9 60 rfl) r_e_nn))
      (r_le_add_r (r_mn (r_nle 0 60 rfl) hMrENN)))

private theorem pu_final_card_bound {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx) (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hHF1 : (1 / 2) * fitHi ≤ halfFit)
    (hHF2 : halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64)
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hBwNZ : penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
      bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64)
    (hBwZ : penHi = 0 → bwenHi = halfFit)
    (hPNZ : l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
      pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64)
    (hPZ : l0Hi = 0 → pHi = bwenHi) :
    pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0 := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let np1 : Rat := (n : Rat) + (p : Rat) + 1
  let np0 : Rat := (n : Rat) * (p : Rat) + (n : Rat) + 1
  let npp1 : Rat := (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1
  let mr1 : Rat := (Rg.M_r + 1) * eta64
  let mrr1 : Rat := (Rg.M_r + Rg.M_ρ + 1) * eta64
  let fr : Rat := Rg.M_fit + Rg.M_reg
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hm0NN := (pu_pen0_bounds Rg).1
  have hMrLe := pu_mrK_le_Mr Rg hKp
  have hKLeP : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hnpLe2m : np1 ≤ 2000000 :=
    r_tr (r_add3 (Rat.natCast_le_natCast.mpr hnMax) (Rat.natCast_le_natCast.mpr hpMax) Rat.le_refl)
      (by change ((1048576 : Nat) : Rat) + ((16384 : Nat) : Rat) + ((1 : Nat) : Rat) ≤
            ((2000000 : Nat) : Rat)
          rw [← Rat.natCast_add, ← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr (by decide))
  have hKm0_reg : (K : Rat) * m0 ≤ Rg.M_reg :=
    rat_mul_le_mul r_nn hm0NN hKLeP (by
      dsimp only [m0]; unfold puPen0; rw [Rat.mul_assoc]
      exact r_al (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_mn Rg.hMρ (ratSq_nonneg Rg.M_β))))
  have hFitExM : fitEx ≤ Rg.M_fit :=
    r_tr hfitExUb (r_ml (r_sq_mono hMrNN hMrLe) r_nn)
  have hrow := (pu_card_r2_row_bound Rg hnMax hpMax hKp).2
  have hnpAdd1 : (1 : Rat) ≤ np1 := r_le_add_l (r_an r_nn r_nn)
  have hnp1 : (1 : Rat) ≤ np0 := r_le_add_l (r_an (r_mn r_nn r_nn) r_nn)
  have hnp0p1 : (1 : Rat) ≤ npp1 := r_le_add_l (r_an (r_an (r_mn r_nn r_nn) r_nn) r_nn)
  have hnp0NN : 0 ≤ np0 := r_tr (r_nle 0 1 rfl) hnp1
  have hnp1NN : 0 ≤ np1 := r_tr (r_nle 0 1 rfl) hnpAdd1
  have hnpp1NN : 0 ≤ npp1 := r_tr (r_nle 0 1 rfl) hnp0p1
  have hMr1eNN : 0 ≤ mr1 := r_mn (r_an Rg.M_r_nonneg (r_nle 0 1 rfl)) r_e_nn
  have hMrr1eNN : 0 ≤ mrr1 := r_mn (r_an (r_an Rg.M_r_nonneg Rg.hMρ) (r_nle 0 1 rfl)) r_e_nn
  have hfrNN : 0 ≤ fr := r_an Rg.M_fit_nonneg Rg.M_reg_nonneg
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  have hPenHiNN : 0 ≤ penHi := r_tr hpenExNN hpenLo
  have hL0HiNN : 0 ≤ l0Hi := r_tr hl0ExNN hl0Lo
  have hU1 : 0 ≤ np1 * (u64 * fr) := r_mn hnp1NN (r_mn r_u_nn hfrNN)
  have hE1 : 0 ≤ npp1 * mrr1 := r_mn hnpp1NN hMrr1eNN
  have hBwErr_le_Ep : bwenHi - ((1 / 2) * fitEx + penEx) ≤ Rg.E_primal_hi := by
    have h1 : (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) ≤
        60 * (np1 * (u64 * Rg.M_fit)) + 60 * (np0 * mr1) := by
      refine r_tr (r_ml hrow (r_nn (n := n))) ?_; rw [Rat.mul_add]
      have hA : (n : Rat) * (60 * np1 * u64 * ratSq Rg.M_r) = 60 * (np1 * (u64 * Rg.M_fit)) := by
        unfold BwenBoxRegime.M_fit; ac_rfl
      have hB : (n : Rat) * (60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64) ≤ 60 * (np0 * mr1) := by
        rw [show (n : Rat) * (60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64) =
            60 * ((n : Rat) * (p : Rat) + (n : Rat)) * mr1 by
            dsimp only [mr1]
            rw [show (n : Rat) * (p : Rat) + (n : Rat) = (n : Rat) * ((p : Rat) + 1) by
              rw [Rat.mul_add, Rat.mul_one]]; ac_rfl,
          ← Rat.mul_assoc 60]
        exact r_mr (r_ml (r_le_add_r (r_nle 0 1 rfl)) (r_nle 0 60 rfl)) hMr1eNN
      rw [hA]; exact r_al hB
    have hHalfE : halfFit - (1 / 2) * fitEx ≤
        64 * (np1 * (u64 * Rg.M_fit)) + 64 * (np0 * mr1) := by
      have hfitLe1 : fitHi ≤ 2 * Rg.M_fit + 100 * (np0 * mr1) := by
        have h60u : 60 * np1 * u64 ≤ 1 := card_cu_le (r_tr (r_ml hnpLe2m (r_nle 0 60 rfl)) (by
          rw [r_nmul 60 2000000 120000000 rfl, Rat.mul_one]; exact r_nle 120000000 6400000000 rfl))
          (r_nle 0 1 rfl)
        have h2' : 60 * (np1 * (u64 * Rg.M_fit)) ≤ Rg.M_fit := by
          rw [show 60 * (np1 * (u64 * Rg.M_fit)) = (60 * np1 * u64) * Rg.M_fit by ac_rfl]
          exact r_le_one_mul h60u Rg.M_fit_nonneg
        have htot := r_tr hfitHi (r_add_le hFitExM (r_tr h1 (r_add_le h2'
          (r_mr (r_nle 60 100 rfl) (r_mn hnp0NN hMr1eNN)))))
        rwa [← Rat.add_assoc, ← r_two_mul Rg.M_fit] at htot
      have h4uEq : 4 * u64 * ((1 / 2) * fitHi) = 2 * u64 * fitHi := by
        rw [show 4 * u64 * ((1 / 2) * fitHi) = (4 * (1 / 2)) * (u64 * fitHi) by ac_rfl,
          r_nmul_q 4 1 2 2 rfl, Rat.mul_assoc]
      rw [h4uEq] at hHF2
      have h2uFit : 2 * u64 * fitHi ≤ 4 * (np1 * (u64 * Rg.M_fit)) + np0 * mr1 := by
        refine r_tr (r_ml hfitLe1 (r_mn (r_nle 0 2 rfl) r_u_nn)) ?_
        rw [Rat.mul_add, show 2 * u64 * (2 * Rg.M_fit) = 4 * (u64 * Rg.M_fit) by
            rw [← r_nmul 2 2 4 rfl]; ac_rfl,
          show 2 * u64 * (100 * (np0 * mr1)) = (200 * u64) * (np0 * mr1) by
            rw [← r_nmul 2 100 200 rfl]; ac_rfl]
        exact r_add_le (r_ml (r_one_le_mul hnpAdd1 (r_mn r_u_nn Rg.M_fit_nonneg)) (r_nle 0 4 rfl))
          (r_le_one_mul (card_cu_nn 200 1 rfl) (r_mn hnp0NN hMr1eNN))
      have h4eLe : 4 * eta64 ≤ 4 * (np0 * mr1) :=
        r_ml (r_tr (r_one_le_mul (r_le_add_l (b := 1) Rg.M_r_nonneg) r_e_nn)
          (r_one_le_mul hnp1 hMr1eNN)) (r_nle 0 4 rfl)
      have hHalfDiff : (1 / 2) * fitHi - (1 / 2) * fitEx ≤
          30 * (np1 * (u64 * Rg.M_fit)) + 30 * (np0 * mr1) := by
        have hm := r_ml (r_sub_le_add_comm (r_tr hfitHi (r_al h1))) (r_qnn 1 2 rfl)
        rwa [r_mul_sub, Rat.mul_add, ← Rat.mul_assoc (1 / 2), ← Rat.mul_assoc (1 / 2),
          r_qmul_n 1 2 60 30 rfl] at hm
      have hsub := r_sub_le hHF2 (Rat.le_refl (a := (1 / 2) * fitEx))
      rw [show (1 / 2) * fitHi + 2 * u64 * fitHi + 4 * eta64 - (1 / 2) * fitEx =
        ((1 / 2) * fitHi - (1 / 2) * fitEx) + 2 * u64 * fitHi + 4 * eta64 by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
      refine r_tr hsub (r_tr (r_add3 hHalfDiff h2uFit h4eLe) ?_)
      have hL : 30 * (np1 * (u64 * Rg.M_fit)) + 30 * (np0 * mr1) +
          (4 * (np1 * (u64 * Rg.M_fit)) + np0 * mr1) + 4 * (np0 * mr1) =
          34 * (np1 * (u64 * Rg.M_fit)) + 35 * (np0 * mr1) := by
        rw [show (34 : Rat) * (np1 * (u64 * Rg.M_fit)) = 30 * (np1 * (u64 * Rg.M_fit)) +
            4 * (np1 * (u64 * Rg.M_fit)) by rw [← r_nadd 30 4 34 rfl, Rat.add_mul],
          show (35 : Rat) * (np0 * mr1) = 30 * (np0 * mr1) + np0 * mr1 + 4 * (np0 * mr1) by
            rw [← r_nadd 31 4 35 rfl, ← r_nadd 30 1 31 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        ac_rfl
      rw [hL]
      exact r_add_le (r_mr (r_nle 34 64 rfl) (r_mn hnp1NN (r_mn r_u_nn Rg.M_fit_nonneg)))
        (r_mr (r_nle 35 64 rfl) (r_mn hnp0NN hMr1eNN))
    have hPenE : penHi - penEx ≤ 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) +
        30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) := by
      have h1' : (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ =
          (24 + 5 * (K : Rat)) * u64 * ((K : Rat) * m0) +
          (K : Rat) * (24 + 3 * Rg.M_ρ) * eta64 := by
        unfold puPenStep; dsimp only [m0]; simp only [Rat.mul_add, Rat.add_mul]; ac_rfl
      have h2b : (24 + 5 * (K : Rat)) * u64 ≤ 30 * ((p : Rat) + 1) * u64 := by
        rw [show 30 * ((p : Rat) + 1) = 30 + 30 * (p : Rat) by
          rw [Rat.mul_add, Rat.mul_one]; ac_rfl]
        exact r_mr (r_add_le (r_nle 24 30 rfl)
          (r_tr (r_mr (r_nle 5 30 rfl) r_nn) (r_ml hKLeP (r_nle 0 30 rfl)))) r_u_nn
      have h2 := rat_mul_le_mul (r_mn (r_an (r_nle 0 24 rfl) (r_mn (r_nle 0 5 rfl) r_nn)) r_u_nn)
        (r_mn r_nn hm0NN) h2b hKm0_reg
      have h3 : (K : Rat) * (24 + 3 * Rg.M_ρ) * eta64 ≤
          30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) := by
        have h24 : 24 + 3 * Rg.M_ρ ≤ 30 * (Rg.M_ρ + 1) := by
          rw [Rat.mul_add, Rat.mul_one, Rat.add_comm (30 * Rg.M_ρ)]
          exact r_add_le (r_nle 24 30 rfl) (r_mr (r_nle 3 30 rfl) Rg.hMρ)
        have hm := r_mr (rat_mul_le_mul r_nn (r_an (r_nle 0 24 rfl) (r_mn (r_nle 0 3 rfl) Rg.hMρ))
          hKLeP h24) r_e_nn
        rwa [show (p : Rat) * (30 * (Rg.M_ρ + 1)) * eta64 =
          30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) by ac_rfl] at hm
      rw [show 30 * ((p : Rat) + 1) * u64 * Rg.M_reg =
        30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) by ac_rfl] at h2
      exact r_tr (r_sub_le_add_comm hpenHi) (h1' ▸ r_add_le h2 h3)
    have hSumE : (halfFit - (1 / 2) * fitEx) + (penHi - penEx) ≤
        100 * (np1 * (u64 * fr)) + 100 * (npp1 * mrr1) := by
      have hA : 64 * (np1 * (u64 * Rg.M_fit)) + 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) ≤
          100 * (np1 * (u64 * fr)) := by
        rw [show 100 * (np1 * (u64 * fr)) = 100 * (np1 * (u64 * Rg.M_fit)) +
          100 * (np1 * (u64 * Rg.M_reg)) by dsimp only [fr]; simp only [Rat.mul_add]]
        have hpLe : (p : Rat) + 1 ≤ np1 := by
          rw [show np1 = (n : Rat) + ((p : Rat) + 1) by dsimp only [np1]; ac_rfl]
          exact r_le_add_l r_nn
        exact r_add_le (r_mr (r_nle 64 100 rfl) (r_mn hnp1NN (r_mn r_u_nn Rg.M_fit_nonneg)))
          (rat_mul_le_mul (r_nle 0 30 rfl) (r_mn (r_an r_nn (r_nle 0 1 rfl))
            (r_mn r_u_nn Rg.M_reg_nonneg)) (r_nle 30 100 rfl)
            (r_mr hpLe (r_mn r_u_nn Rg.M_reg_nonneg)))
      have hB : 64 * (np0 * mr1) + 30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) ≤
          100 * (npp1 * mrr1) := by
        have h1a : np0 ≤ npp1 := by
          rw [show npp1 = np0 + (p : Rat) by dsimp only [npp1, np0]; ac_rfl]; exact r_le_add_r r_nn
        have h1b : mr1 ≤ mrr1 := r_mr (by
          rw [show Rg.M_r + Rg.M_ρ + 1 = (Rg.M_r + 1) + Rg.M_ρ by ac_rfl]; exact r_le_add_r Rg.hMρ)
          r_e_nn
        have h2a : (p : Rat) ≤ npp1 := by
          rw [show npp1 = np0 + (p : Rat) by dsimp only [npp1, np0]; ac_rfl]
          exact r_le_add_l hnp0NN
        have h2b : (Rg.M_ρ + 1) * eta64 ≤ mrr1 := r_mr (by
          rw [show Rg.M_r + Rg.M_ρ + 1 = Rg.M_r + (Rg.M_ρ + 1) by ac_rfl]
          exact r_le_add_l Rg.M_r_nonneg) r_e_nn
        have h1' := r_ml (rat_mul_le_mul hnp0NN hMr1eNN h1a h1b) (r_nle 0 64 rfl)
        have h2' := r_ml (rat_mul_le_mul r_nn (r_mn (r_an Rg.hMρ (r_nle 0 1 rfl)) r_e_nn) h2a h2b)
          (r_nle 0 30 rfl)
        have hsum := r_add_le h1' h2'
        rw [← Rat.add_mul, r_nadd 64 30 94 rfl] at hsum
        exact r_tr hsum (r_mr (r_nle 94 100 rfl) hE1)
      have htot := r_add_le hHalfE hPenE
      rw [show 64 * (np1 * (u64 * Rg.M_fit)) + 64 * (np0 * mr1) +
          (30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) +
            30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64))) =
          (64 * (np1 * (u64 * Rg.M_fit)) + 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg))) +
          (64 * (np0 * mr1) + 30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64))) by ac_rfl] at htot
      exact r_tr htot (r_add_le hA hB)
    have hEpEq : Rg.E_primal_hi = 512 * (np1 * (u64 * fr)) + 512 * (npp1 * mrr1) := by
      unfold BwenBoxRegime.E_primal_hi; dsimp only [np1, npp1, mrr1, fr]; ac_rfl
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0, hEpEq]
      have hsubEq : halfFit - ((1 / 2) * fitEx + penEx) =
          (halfFit - (1 / 2) * fitEx) + (penHi - penEx) := by
        rw [hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.add_zero, Rat.sub_self, Rat.add_zero]
      rw [hsubEq]
      exact r_tr hSumE (r_add_le (r_mr (r_nle 100 512 rfl) hU1) (r_mr (r_nle 100 512 rfl) hE1))
    · have h2 := (hBwNZ hp0).2; rw [r_abs_nn (r_an hHalfNN hPenHiNN)] at h2
      have hExFit : (1 / 2) * fitEx + penEx ≤ fr :=
        r_add_le (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hfitExNN) hFitExM) (r_tr hpenExUb hKm0_reg)
      have h100u : 100 * np1 * u64 ≤ 1 := card_cu_le (r_tr (r_ml hnpLe2m (r_nle 0 100 rfl)) (by
        rw [r_nmul 100 2000000 200000000 rfl, Rat.mul_one]; exact r_nle 200000000 6400000000 rfl))
        (r_nle 0 1 rfl)
      have hhpUb : halfFit + penHi ≤ 2 * fr + 100 * (npp1 * mrr1) := by
        have hSumE' : halfFit + penHi - ((1 / 2) * fitEx + penEx) ≤
            (100 * np1 * u64) * fr + 100 * (npp1 * mrr1) := by
          rw [show halfFit + penHi - ((1 / 2) * fitEx + penEx) =
              halfFit - (1 / 2) * fitEx + (penHi - penEx) by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
            show (100 * np1 * u64) * fr = 100 * (np1 * (u64 * fr)) by ac_rfl]; exact hSumE
        have hsum := r_le_add_comm_of_sub hSumE'; rw [← Rat.add_assoc] at hsum
        have htot := r_tr hsum (r_add3 hExFit (r_le_one_mul h100u hfrNN) Rat.le_refl)
        rwa [← r_two_mul fr] at htot
      have h4u : 4 * u64 * (halfFit + penHi) ≤ 8 * (np1 * (u64 * fr)) + npp1 * mrr1 := by
        refine r_tr (r_ml hhpUb r_4u_nn) ?_
        rw [Rat.mul_add, show 4 * u64 * (2 * fr) = 8 * (u64 * fr) by
            rw [← r_nmul 4 2 8 rfl]; ac_rfl,
          show 4 * u64 * (100 * (npp1 * mrr1)) = (400 * u64) * (npp1 * mrr1) by
            rw [← r_nmul 4 100 400 rfl]; ac_rfl]
        exact r_add_le (r_ml (r_one_le_mul hnpAdd1 (r_mn r_u_nn hfrNN)) (r_nle 0 8 rfl))
          (r_le_one_mul (card_cu_nn 400 1 rfl) hE1)
      have h4e : 4 * eta64 ≤ 4 * (npp1 * mrr1) :=
        r_ml (r_tr (r_one_le_mul (r_le_add_l (b := 1) (r_an Rg.M_r_nonneg Rg.hMρ)) r_e_nn)
          (r_one_le_mul hnp0p1 hMrr1eNN)) (r_nle 0 4 rfl)
      have hsub := r_sub_le h2 (Rat.le_refl (a := (1 / 2) * fitEx + penEx))
      rw [show halfFit + penHi + 4 * u64 * (halfFit + penHi) + 4 * eta64 -
          ((1 / 2) * fitEx + penEx) =
          ((halfFit - (1 / 2) * fitEx) + (penHi - penEx)) + 4 * u64 * (halfFit + penHi) + 4 * eta64
        by simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hsub
      rw [hEpEq]; refine r_tr hsub (r_tr (r_add3 hSumE h4u h4e) ?_)
      rw [show 100 * (np1 * (u64 * fr)) + 100 * (npp1 * mrr1) +
            (8 * (np1 * (u64 * fr)) + npp1 * mrr1) + 4 * (npp1 * mrr1) =
          108 * (np1 * (u64 * fr)) + 105 * (npp1 * mrr1) by
        rw [show (108 : Rat) * (np1 * (u64 * fr)) = 100 * (np1 * (u64 * fr)) +
            8 * (np1 * (u64 * fr)) by rw [← r_nadd 100 8 108 rfl, Rat.add_mul],
          show (105 : Rat) * (npp1 * mrr1) = 100 * (npp1 * mrr1) + npp1 * mrr1 +
            4 * (npp1 * mrr1) by
            rw [← r_nadd 101 4 105 rfl, ← r_nadd 100 1 101 rfl, Rat.add_mul, Rat.add_mul,
              Rat.one_mul]]
        ac_rfl]
      exact r_add_le (r_mr (r_nle 108 512 rfl) hU1) (r_mr (r_nle 105 512 rfl) hE1)
  have hL0Err_le : l0Hi - l0Ex ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have hStepNN : 0 ≤ puL0Step K M_lam0 :=
      r_an (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn r_nn hMl0NN)) (r_mn (r_nle 0 5 rfl) r_e_nn)
    have hStepLe : puL0Step K M_lam0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
      unfold puL0Step
      exact r_add_le (rat_mul_le_mul (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn r_nn hMl0NN)
        (r_mr (r_nle 5 8 rfl) r_u_nn) (r_mr hKLeP hMl0NN)) (r_mr (r_nle 5 8 rfl) r_e_nn)
    exact r_tr (r_sub_le_add_comm hl0Hi) (rat_mul_le_mul r_nn hStepNN hKLeP hStepLe)
  have hExCard : (1 / 2) * fitEx + penEx + l0Ex ≤ Rg.M_fit + Rg.M_reg + (p : Rat) * M_lam0 :=
    r_add3 (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hfitExNN) hFitExM)
      (r_tr hpenExUb hKm0_reg) (r_tr hl0ExUb (r_mr hKLeP hMl0NN))
  unfold l0CardPrimalFpErr
  let l0Tail : Rat := (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)
  let MtotC : Rat := Rg.M_fit + Rg.M_reg + Rg.E_primal_hi + (p : Rat) * M_lam0 + l0Tail
  have hl0TailNN : 0 ≤ l0Tail := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u_nn) (r_mn r_nn hMl0NN)) (r_mn (r_nle 0 8 rfl) r_e_nn))
  have hMtotC_nn : 0 ≤ MtotC :=
    r_an (r_an (r_an (r_an Rg.M_fit_nonneg Rg.M_reg_nonneg) Rg.E_primal_hi_nonneg)
      (r_mn r_nn hMl0NN)) hl0TailNN
  have hblBase : bwenHi + l0Hi ≤ (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) := by
    have h1 := r_add_le (r_le_add_comm_of_sub hBwErr_le_Ep) (r_le_add_comm_of_sub hL0Err_le)
    rwa [show (1 / 2) * fitEx + penEx + Rg.E_primal_hi + (l0Ex + l0Tail) =
      (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) by ac_rfl] at h1
  by_cases hl0 : l0Hi = 0
  · rw [hPZ hl0]
    have h1 : bwenHi ≤ (1 / 2) * fitEx + penEx + l0Ex + Rg.E_primal_hi := by
      rw [Rat.le_antisymm (hl0 ▸ hl0Lo) hl0ExNN, Rat.add_zero]
      exact r_le_add_comm_of_sub hBwErr_le_Ep
    have htail : 0 ≤ l0Tail + 4 * u64 * MtotC + 4 * eta64 :=
      r_an (r_an hl0TailNN (r_mn r_4u_nn hMtotC_nn)) (r_mn (r_nle 0 4 rfl) r_e_nn)
    change bwenHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
      (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64)
    rw [show (1 / 2) * fitEx + penEx + l0Ex +
        (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64) =
      ((1 / 2) * fitEx + penEx + l0Ex + Rg.E_primal_hi) +
        (l0Tail + 4 * u64 * MtotC + 4 * eta64) by ac_rfl]
    exact r_tr h1 (r_le_add_r htail)
  · have hBwNN : 0 ≤ bwenHi := by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0]; exact hHalfNN
      · exact r_tr (r_an hHalfNN hPenHiNN) (hBwNZ hp0).1
    have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
    have hblC : bwenHi + l0Hi ≤ MtotC := by
      have h := r_tr hblBase (r_ar hExCard)
      rwa [show Rg.M_fit + Rg.M_reg + (p : Rat) * M_lam0 + (Rg.E_primal_hi + l0Tail) = MtotC by
        dsimp only [MtotC]; ac_rfl] at h
    have htot := r_tr h2 (r_ar (r_add_le hblBase (r_ml hblC r_4u_nn)))
    change pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
      (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64)
    rwa [show (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) +
        4 * u64 * MtotC + 4 * eta64 =
      (1 / 2) * fitEx + penEx + l0Ex +
        (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64) by ac_rfl] at htot

private theorem pu_combine_slack_both {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnPos : 1 ≤ n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi : Rat}
    (hfitExNN : 0 ≤ fitEx) (hfitLo : fitEx ≤ fitHi)
    (hpenExNN : 0 ≤ penEx) (hpenLo : penEx ≤ penHi)
    (hpenHi : penHi ≤ penEx + (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hHF1 : (1 / 2) * fitHi ≤ halfFit)
    (hHF_ub : halfFit ≤ (3 / 4) * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β) +
      10 * (n : Rat) * eta64)
    (hHF_err : halfFit - (1 / 2) * fitEx ≤ (1 / 2) * (n : Rat) *
      (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      4 * u64 * ((1 / 2) * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β +
        ((n : Rat) * (2 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β *
            ((K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)) +
          ratSq ((K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)) +
          4 * u64 * puR2Max K Rg.M_X Rg.M_y Rg.M_β + 4 * eta64) +
        (n : Rat) * (8 * u64 * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β) + 8 * eta64)))) +
      4 * eta64)
    (hPenUb852 : penHi ≤ (5 / 4) * ((K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ) +
      (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64))
    (hKge1 : 1 ≤ K)
    (hBwHi : bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64) :
    let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
    let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
    let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
    let m1 := Rg.M_lam * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β + M_lam0
    let fitRowErr := 2 * mr * dr + ratSq dr + 4 * u64 * r2m + 4 * eta64
    let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2m) + 8 * eta64)
    let M_fit := (n : Rat) * r2m + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penSumErr := (K : Rat) * (32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
      16 * u64 * ((K : Rat) * m1) + 16 * eta64)
    (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤ halfFitErr + penSumErr := by
  intro mr dr r2m m1 fitRowErr fitSumErr M_fit halfFitErr penSumErr
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let nr2 := (n : Rat) * r2m
  let km0 := (K : Rat) * m0
  let pAct := puFitRowAct K Rg.M_X Rg.M_y Rg.M_β
  let pAdd := puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β
  let pStep := puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ
  let lStep := puL0Step K M_lam0
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hm0NN := (pu_pen0_bounds Rg).1
  have hm1Eq : m1 = m0 + M_lam0 := rfl
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hnPos
  have hK1R : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hKge1
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have hnr2NN : 0 ≤ nr2 := r_mn r_nn hr2mNN
  have hdr2 : dr = 2 * dra := by
    dsimp only [dr, dra]; unfold puDeltaRStep; dsimp only [mr]
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat), Rat.mul_add 2,
      ← r_nmul 2 10 20 rfl]; ac_rfl
  have hdNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hdrNN : 0 ≤ dr := hdr2 ▸ r_mn (r_nle 0 2 rfl) hdNN
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  rw [r_abs_nn (r_an hHalfNN (r_tr hpenExNN hpenLo))] at hBwHi
  have hDrGe : 20 * u64 * mr + 20 * eta64 ≤ dr :=
    r_one_le_mul hK1R (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u_nn) hMrNN)
      (r_mn (r_nle 0 20 rfl) r_e_nn))
  have hRowSlack : 5 * u64 * r2m ≤ fitRowErr - pAct := by
    have hdif : fitRowErr - pAct = mr * dr + (3 / 4) * ratSq dr := by
      dsimp only [fitRowErr, pAct]; unfold puFitRowAct; rw [hdr2]
      have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by
        unfold ratSq; rw [← r_nmul 2 2 4 rfl]; ac_rfl
      rw [hsq2, show (3 / 4) * (4 * ratSq dra) = 3 * ratSq dra by
          rw [← Rat.mul_assoc, r_qmul_n 3 4 4 3 rfl],
        show 2 * mr * (2 * dra) = 2 * mr * dra + 2 * mr * dra by rw [← r_two_mul]; ac_rfl,
        show 4 * ratSq dra = ratSq dra + 3 * ratSq dra by
          rw [← r_nadd 1 3 4 rfl, Rat.add_mul, Rat.one_mul],
        show mr * (2 * dra) = 2 * mr * dra by ac_rfl]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      have hz := show ∀ a b c d e : Rat,
          a + a + (b + e) + c + d + (-a + -b + -c + -d) = a + e by
        intro a b c d e
        rw [show a + a + (b + e) + c + d + (-a + -b + -c + -d) =
          (a + -a) + (b + -b) + (c + -c) + (d + -d) + (a + e) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel,
          Rat.zero_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
      exact hz (2 * mr * dra) (ratSq dra) (4 * u64 * r2m) (4 * eta64) (3 * ratSq dra)
    have hr2E : r2m = ratSq mr + 2 * mr * dr + ratSq dr := r_sq_add mr dr
    rw [hdif, hr2E, Rat.mul_add, Rat.mul_add,
      show 5 * u64 * (2 * mr * dr) = 10 * u64 * (mr * dr) by rw [← r_nmul 5 2 10 rfl]; ac_rfl]
    have h1 : 5 * u64 * ratSq mr ≤ (1 / 4) * (mr * dr) := by
      have hm2 := r_ml (r_ml (r_tr (r_le_add_r (r_mn (r_nle 0 20 rfl) r_e_nn)) hDrGe) hMrNN)
        (r_qnn 1 4 rfl)
      rwa [show (1 / 4) * (mr * (20 * u64 * mr)) = 5 * u64 * ratSq mr by
        unfold ratSq; rw [show (1 / 4) * (mr * (20 * u64 * mr)) =
          ((1 / 4) * 20) * u64 * (mr * mr) by ac_rfl, r_qmul_n 1 4 20 5 rfl]] at hm2
    have hsum := r_add3 h1 (r_mr (card_cu_n 10 1 4 rfl) (r_mn hMrNN hdrNN))
      (r_mr (card_cu_n 5 3 4 rfl) (ratSq_nonneg dr))
    rw [← Rat.add_mul, r_qadd_q 1 4 1 4 1 2 rfl] at hsum
    exact r_tr hsum (r_ar (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_mn hMrNN hdrNN)))
  have hHFSlack : 4 * u64 * halfFit ≤ halfFitErr - (halfFit - (1 / 2) * fitEx) := by
    have h1 : 4 * u64 * halfFit ≤ 3 * u64 * nr2 + eta64 := by
      refine r_tr (r_ml hHF_ub r_4u_nn) ?_
      rw [Rat.mul_add, show 4 * u64 * ((3 / 4) * nr2) = 3 * u64 * nr2 by
          rw [show 4 * u64 * ((3 / 4) * nr2) = (4 * (3 / 4)) * (u64 * nr2) by ac_rfl,
            r_nmul_q 4 3 4 3 rfl, Rat.mul_assoc],
        show 4 * u64 * (10 * (n : Rat) * eta64) = (40 * (n : Rat) * u64) * eta64 by
          rw [← r_nmul 4 10 40 rfl]; ac_rfl]
      exact r_al (r_le_one_mul (card_mu_nn hnMax 40 1 rfl) r_e_nn)
    have h5 : 5 * u64 * nr2 ≤ (n : Rat) * (fitRowErr - pAct) := by
      have hm := r_ml hRowSlack (r_nn (n := n))
      rwa [show (n : Rat) * (5 * u64 * r2m) = 5 * u64 * nr2 by dsimp only [nr2]; ac_rfl] at hm
    have h6 : (n : Rat) * ((8 * u64 * nr2 + 8 * eta64) - pAdd) =
        (n : Rat) * (3 * u64 * nr2 + 3 * eta64) := by
      congr 1; dsimp only [pAdd]; unfold puFitAddStep; dsimp only [nr2, r2m]
      rw [show (8 : Rat) * u64 * nr2 = 5 * u64 * nr2 + 3 * u64 * nr2 by
          rw [← r_nadd 5 3 8 rfl, Rat.add_mul, Rat.add_mul],
        show (8 : Rat) * eta64 = 5 * eta64 + 3 * eta64 by rw [← r_nadd 5 3 8 rfl, Rat.add_mul]]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show 5 * u64 * nr2 + 3 * u64 * nr2 + (5 * eta64 + 3 * eta64) +
          (-(5 * u64 * nr2) + -(5 * eta64)) = (5 * u64 * nr2 + -(5 * u64 * nr2)) +
          (5 * eta64 + -(5 * eta64)) + (3 * u64 * nr2 + 3 * eta64) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
    have h7 : 3 * u64 * nr2 + 3 * eta64 ≤ (n : Rat) * (3 * u64 * nr2 + 3 * eta64) :=
      r_one_le_mul hn1 (r_an (r_mn (r_mn (r_nle 0 3 rfl) r_u_nn) hnr2NN)
        (r_mn (r_nle 0 3 rfl) r_e_nn))
    have hdif : fitSumErr - (n : Rat) * (pAct + pAdd) =
        (n : Rat) * (fitRowErr - pAct) + (n : Rat) * ((8 * u64 * nr2 + 8 * eta64) - pAdd) := by
      dsimp only [fitSumErr, nr2]; simp only [Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.mul_neg]; ac_rfl
    have h8 : 3 * u64 * nr2 + eta64 ≤ (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) := by
      rw [hdif, h6]
      have hsum := r_add_le h5 h7
      rw [show 5 * u64 * nr2 + (3 * u64 * nr2 + 3 * eta64) = 8 * (u64 * nr2) + 3 * eta64 by
        rw [← r_nadd 5 3 8 rfl, Rat.add_mul]; ac_rfl] at hsum
      have hm := r_ml hsum (r_qnn 1 2 rfl)
      rw [Rat.mul_add, show (1 / 2) * (8 * (u64 * nr2)) = 4 * (u64 * nr2) by
          rw [← Rat.mul_assoc, r_qmul_n 1 2 8 4 rfl],
        show (1 / 2) * (3 * eta64) = (3 / 2) * eta64 by
          rw [← Rat.mul_assoc, r_qmul_n_q 1 2 3 3 2 rfl]] at hm
      have hlow : 3 * u64 * nr2 + eta64 ≤ 4 * (u64 * nr2) + (3 / 2) * eta64 := by
        rw [Rat.mul_assoc]
        exact r_add_le (r_mr (r_nle 3 4 rfl) (r_mn r_u_nn hnr2NN))
          (r_one_le_mul (by rw [← r_qeq_n 2 2 1 rfl]; exact r_qle 2 2 3 2 rfl) r_e_nn)
      exact r_tr hlow hm
    have h9 : (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) ≤
        halfFitErr - (halfFit - (1 / 2) * fitEx) := by
      have hsub := r_sub_le (Rat.le_refl (a := halfFitErr)) hHF_err
      have heq : halfFitErr - ((1 / 2) * (n : Rat) * (pAct + pAdd) +
            4 * u64 * ((1 / 2) * M_fit) + 4 * eta64) =
          (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) := by
        dsimp only [halfFitErr]; rw [r_mul_sub (1 / 2), Rat.mul_assoc (1 / 2)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        have hz := show ∀ a b c d : Rat, a + b + c + (-d + -b + -c) = a + -d by
          intro a b c d
          rw [show a + b + c + (-d + -b + -c) = (b + -b) + (c + -c) + (a + -d) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
        exact hz ((1 / 2) * fitSumErr) (4 * u64 * ((1 / 2) * M_fit)) (4 * eta64)
          ((1 / 2) * ((n : Rat) * (pAct + pAdd)))
      exact heq ▸ hsub
    exact r_tr h1 (r_tr h8 h9)
  have hPenSlack : 4 * u64 * penHi + 4 * eta64 ≤
      penSumErr - ((K : Rat) * pStep + (K : Rat) * lStep) := by
    have h4p : 4 * u64 * penHi ≤ 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 := by
      refine r_tr (r_ml hPenUb852 r_4u_nn) ?_
      rw [Rat.mul_add, Rat.add_mul (24 : Rat), Rat.mul_add (K : Rat), Rat.mul_add,
        show 4 * u64 * ((5 / 4) * km0) = 5 * u64 * km0 by
          rw [show 4 * u64 * ((5 / 4) * km0) = (4 * (5 / 4)) * (u64 * km0) by ac_rfl,
            r_nmul_q 4 5 4 5 rfl, Rat.mul_assoc],
        show 4 * u64 * ((K : Rat) * (24 * eta64)) = (96 * (K : Rat) * u64) * eta64 by
          rw [← r_nmul 4 24 96 rfl]; ac_rfl,
        show 4 * u64 * ((K : Rat) * (3 * Rg.M_ρ * eta64)) =
          (12 * (K : Rat) * u64) * (Rg.M_ρ * eta64) by rw [← r_nmul 4 3 12 rfl]; ac_rfl,
        show 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 =
          5 * u64 * km0 + (eta64 + (1 / 2) * (Rg.M_ρ * eta64)) by ac_rfl]
      exact r_al (r_add_le (r_le_one_mul (card_mu_nn hK16N 96 1 rfl) r_e_nn)
        (r_mr (card_mu_q hK16N 12 1 2 rfl) hrmNN))
    have hstep : pStep + lStep + (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) ≤
        32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 + 16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
      dsimp only [pStep, lStep]; unfold puPenStep puL0Step; rw [hm1Eq]
      have hL : 24 * u64 * m0 + 5 * u64 * km0 + (24 + 3 * Rg.M_ρ) * eta64 +
          (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) + (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) =
          24 * (u64 * m0) + 10 * (u64 * km0) + 5 * (u64 * ((K : Rat) * M_lam0)) +
          34 * eta64 + 4 * (Rg.M_ρ * eta64) := by
        simp only [Rat.add_mul]
        rw [show (10 : Rat) * (u64 * km0) = 5 * u64 * km0 + 5 * u64 * km0 by
            rw [← r_nadd 5 5 10 rfl, Rat.add_mul]; ac_rfl,
          show (34 : Rat) * eta64 = 24 * eta64 + 5 * eta64 + 5 * eta64 by
            rw [← r_nadd 29 5 34 rfl, ← r_nadd 24 5 29 rfl, Rat.add_mul, Rat.add_mul],
          show (4 : Rat) * (Rg.M_ρ * eta64) = 3 * Rg.M_ρ * eta64 + Rg.M_ρ * eta64 by
            rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]; ac_rfl]; ac_rfl
      have hR : 32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64 +
          16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64 =
          (32 * (u64 * m0) + 16 * (u64 * km0) + 16 * (u64 * ((K : Rat) * M_lam0)) +
            48 * eta64 + 4 * (Rg.M_ρ * eta64)) + 32 * (u64 * M_lam0) := by
        dsimp only [km0]; simp only [Rat.mul_add, Rat.add_mul]
        rw [show (48 : Rat) * eta64 = 32 * eta64 + 16 * eta64 by
          rw [← r_nadd 32 16 48 rfl, Rat.add_mul]]; ac_rfl
      rw [hL, hR]
      exact r_tr (r_add_le (r_add4 (r_mr (r_nle 24 32 rfl) (r_mn r_u_nn hm0NN))
          (r_mr (r_nle 10 16 rfl) (r_mn r_u_nn (r_mn r_nn hm0NN)))
          (r_mr (r_nle 5 16 rfl) (r_mn r_u_nn (r_mn r_nn hMl0NN)))
          (r_mr (r_nle 34 48 rfl) r_e_nn)) Rat.le_refl)
        (r_le_add_r (r_mn (r_nle 0 32 rfl) (r_mn r_u_nn hMl0NN)))
    have h4p2 : 4 * u64 * penHi + 4 * eta64 ≤ 5 * u64 * km0 + (5 + Rg.M_ρ) * eta64 := by
      have h1 := r_ar (c := 4 * eta64) h4p
      rw [show 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 + 4 * eta64 =
          5 * u64 * km0 + (5 * eta64 + (1 / 2) * (Rg.M_ρ * eta64)) by
          rw [show (5 : Rat) * eta64 = eta64 + 4 * eta64 by
            rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]; ac_rfl] at h1
      rw [Rat.add_mul]; exact r_tr h1 (r_al (r_al (r_le_one_mul (r_qle_n 1 2 1 rfl) hrmNN)))
    have hge1 : 5 * u64 * km0 + (5 + Rg.M_ρ) * eta64 ≤
        (K : Rat) * (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) :=
      r_one_le_mul hK1R (r_an (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn (r_nn (n := K)) hm0NN))
        (r_mn (r_an (r_nle 0 5 rfl) Rg.hMρ) r_e_nn))
    have hmK := r_ml hstep (r_nn (n := K))
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat)] at hmK
    exact r_tr h4p2 (r_tr hge1 (r_le_sub_of_add_le hmK))
  have hbw : bwenHi - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) ≤
      ((halfFit - (1 / 2) * fitEx) + ((penHi - penEx) + (l0Hi - l0Ex))) +
      (4 * u64 * halfFit + (4 * u64 * penHi + 4 * eta64)) := by
    have hsub := r_ar (c := l0Hi - l0Ex)
      (r_sub_le (r_sub_le hBwHi (Rat.le_refl (a := (1 / 2) * fitEx))) (Rat.le_refl (a := penEx)))
    rwa [Rat.mul_add (4 * u64), show halfFit + penHi + (4 * u64 * halfFit + 4 * u64 * penHi) +
          4 * eta64 - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) =
        ((halfFit - (1 / 2) * fitEx) + ((penHi - penEx) + (l0Hi - l0Ex))) +
        (4 * u64 * halfFit + (4 * u64 * penHi + 4 * eta64)) by
      simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
  have h2 := r_add_le (r_add_le (Rat.le_refl (a := halfFit - (1 / 2) * fitEx))
    (r_add_le (r_sub_le_add_comm hpenHi) (r_sub_le_add_comm hl0Hi))) (r_add_le hHFSlack hPenSlack)
  have hcancel : ∀ a b c d : Rat, a + b + (c - a + (d - b)) = c + d := fun a b c d => by
    simp only [Rat.sub_eq_add_neg]
    rw [show a + b + (c + -a + (d + -b)) = (a + -a) + (b + -b) + (c + d) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
  rw [hcancel] at h2; exact r_tr hbw h2

theorem pu_final_combine_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnPos : 1 ≤ n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hpenNZ : penHi ≠ 0 → 1 ≤ K) :
    ((1 / 2) * fitHi).abs ≤ pow2Z 950 ∧
    ((1 / 2) * fitHi ≤ halfFit →
      halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi).abs + 4 * eta64 →
      (penHi ≠ 0 → (halfFit + penHi).abs ≤ pow2Z 950) ∧
      ((penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
          bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64) →
        (penHi = 0 → bwenHi = halfFit) →
        (l0Hi ≠ 0 → (bwenHi + l0Hi).abs ≤ pow2Z 950) ∧
        ((l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
            pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64) →
          (l0Hi = 0 → pHi = bwenHi) →
          (1 / 2) * fitEx + penEx + l0Ex ≤ pHi ∧ pHi ≤ pow2Z 890 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
            l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0))) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let m1 := Rg.M_lam * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β + M_lam0
  let fitRowErr := 2 * mr * dr + ratSq dr + 4 * u64 * r2m + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2m) + 8 * eta64)
  let M_fit := (n : Rat) * r2m + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let penSumErr := (K : Rat) * (32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * m1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * m1 + halfFitErr + penSumErr
  let nr2 := (n : Rat) * r2m
  let p852 := pow2Z 852
  let base := (1 / 2) * fitEx + penEx + l0Ex
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have ⟨hm0NN, hm0_602, _⟩ := pu_pen0_bounds Rg
  have hm1Eq : m1 = m0 + M_lam0 := rfl
  have hm1NN : 0 ≤ m1 := hm1Eq ▸ r_an hm0NN hMl0NN
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hnPos
  have hn20N : n ≤ 1048576 := hnMax
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hnr2NN : 0 ≤ nr2 := r_mn r_nn hr2mNN
  have hKm0NN : 0 ≤ (K : Rat) * m0 := r_mn r_nn hm0NN
  have hKMl0NN : 0 ≤ (K : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have hp852NN : 0 ≤ p852 := Rat.le_of_lt (pow2Z_pos 852)
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h := r_add_le (card_cu_n 4 1 8 rfl) (card_mu_q hn20N 5 1 8 rfl)
    rwa [r_qadd_q 1 8 1 8 1 4 rfl] at h
  have hdr2 : dr = 2 * dra := by
    dsimp only [dr, dra]; unfold puDeltaRStep; dsimp only [mr]
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat), Rat.mul_add 2,
      ← r_nmul 2 10 20 rfl]; ac_rfl
  have hdNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hdrNN : 0 ≤ dr := hdr2 ▸ r_mn (r_nle 0 2 rfl) hdNN
  have hMrSqR2 : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := card_mr_dra_sq K Rg
  have hRowLe : puFitRowAct K Rg.M_X Rg.M_y Rg.M_β ≤ fitRowErr := by
    unfold puFitRowAct; dsimp only [fitRowErr]; rw [hdr2]
    have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by unfold ratSq; rw [← r_nmul 2 2 4 rfl]; ac_rfl
    rw [hsq2, show 2 * mr * (2 * dra) = 4 * (mr * dra) by rw [← r_nmul 2 2 4 rfl]; ac_rfl,
      show 2 * mr * dra = 2 * (mr * dra) by ac_rfl]
    exact r_add4 (r_mr (r_nle 2 4 rfl) (r_mn hMrNN hdNN))
      (r_one_le_mul (r_nle 1 4 rfl) (ratSq_nonneg dra)) Rat.le_refl Rat.le_refl
  have hAddLe : puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤ 8 * u64 * nr2 + 8 * eta64 := by
    unfold puFitAddStep; rw [Rat.mul_assoc 5, Rat.mul_assoc 8]
    exact r_add_le (r_mr (r_nle 5 8 rfl) (r_mn r_u_nn hnr2NN)) (r_mr (r_nle 5 8 rfl) r_e_nn)
  have hFitLeMFit : fitHi ≤ M_fit := by
    have h3 : ratSq mr ≤ r2m :=
      r_tr (r_le_add_r (r_an (r_mn (r_mn (r_nle 0 2 rfl) hMrNN) hdNN) (ratSq_nonneg dra)))
        (by rw [← Rat.add_assoc]; exact hMrSqR2)
    have hsum := r_tr hfitHi (r_add_le (r_tr hfitExUb (r_ml h3 r_nn))
      (r_ml (r_add_le hRowLe hAddLe) r_nn))
    rwa [Rat.mul_add (n : Rat)] at hsum
  have hnr852 : nr2 ≤ p852 := by
    have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hn20N
    have hm := rat_mul_le_mul r_nn hr2mNN h20 hr2m832; rwa [← pow2Z_add] at hm
  have h9ne : 9 * (n : Rat) * eta64 ≤ 1 := card_me_nn hn20N 9 1 rfl
  have hFit854 : fitHi ≤ (5 / 4) * nr2 + 9 * (n : Rat) * eta64 := by
    have h1 := r_tr hfitHi (r_ar hfitExUb)
    unfold puFitRowAct puFitAddStep at h1; dsimp only [mr, nr2, r2m, dra] at h1 ⊢
    rw [show (n : Rat) * ratSq mr + (n : Rat) * (2 * mr * dra + ratSq dra + 4 * u64 * r2m +
          4 * eta64 + (5 * u64 * ((n : Rat) * r2m) + 5 * eta64)) =
        (n : Rat) * (ratSq mr + 2 * mr * dra + ratSq dra) +
        (4 * u64 + 5 * (n : Rat) * u64) * ((n : Rat) * r2m) + 9 * (n : Rat) * eta64 by
        rw [show (9 : Rat) * (n : Rat) * eta64 =
          (n : Rat) * (4 * eta64) + (n : Rat) * (5 * eta64) by
          rw [← r_nadd 4 5 9 rfl, Rat.add_mul, Rat.add_mul]; ac_rfl]
        simp only [Rat.mul_add, Rat.add_mul]; ac_rfl] at h1
    have h2 := r_add3 (r_ml hMrSqR2 (r_nn (n := n))) (r_mr h5nu hnr2NN)
      (Rat.le_refl (a := 9 * (n : Rat) * eta64))
    rw [r_add_q4] at h2; exact r_tr h1 h2
  have hHalfFitAbs : ((1 / 2) * fitHi).abs = (1 / 2) * fitHi :=
    r_abs_nn (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo))
  have hHalfFit950 : ((1 / 2) * fitHi).abs ≤ pow2Z 950 := by
    rw [hHalfFitAbs]
    have h2 : (5 / 4) * nr2 + 9 * (n : Rat) * eta64 ≤ 4 * p852 := by
      have ha := r_tr (r_ml hnr852 (r_qnn 5 4 rfl)) (r_mr (r_qle_n 5 4 3 rfl) hp852NN)
      have hsum := r_add_le ha (r_tr h9ne (pow2Z_one_le (k := 852) (by decide)))
      rwa [show 3 * p852 + p852 = 4 * p852 by rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]]
        at hsum
    exact r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_tr hfitExNN hfitLo))
      (r_tr hFit854 (r_tr h2 (pow2Z_mul4_le Rat.le_refl (by decide))))
  have hPenUb852 : penHi ≤ (5 / 4) * ((K : Rat) * m0) +
      (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) := by
    have h2 : 5 * u64 * ((K : Rat) * m0) ≤ (1 / 8) * m0 := by
      rw [show 5 * u64 * ((K : Rat) * m0) = (5 * (K : Rat) * u64) * m0 by ac_rfl]
      exact r_mr (card_mu_q hK16N 5 1 8 rfl) hm0NN
    have hm := r_ml (r_add_le (r_mr (card_cu_n 24 1 8 rfl) hm0NN) h2) (r_nn (n := K))
    rw [← Rat.add_mul, r_qadd_q 1 8 1 8 1 4 rfl, show (K : Rat) * ((1 / 4) * m0) =
      (1 / 4) * ((K : Rat) * m0) by ac_rfl] at hm
    unfold puPenStep at hpenHi; dsimp only [m0] at hpenExUb hpenHi ⊢
    rw [Rat.mul_add (K : Rat), ← Rat.add_assoc] at hpenHi
    have hsum := r_tr hpenHi (r_ar (r_add_le hpenExUb hm)); rwa [r_add_q4] at hsum
  have hL0Ub852 : l0Hi ≤ (5 / 4) * ((K : Rat) * M_lam0) + 5 * (K : Rat) * eta64 := by
    unfold puL0Step at hl0Hi
    rw [Rat.mul_add (K : Rat), ← Rat.add_assoc, show (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0)) =
        (5 * (K : Rat) * u64) * ((K : Rat) * M_lam0) by ac_rfl,
      show (K : Rat) * (5 * eta64) = 5 * (K : Rat) * eta64 by ac_rfl] at hl0Hi
    have hsum := r_tr hl0Hi (r_ar (r_add_le hl0ExUb (r_mr (card_mu_q hK16N 5 1 4 rfl) hKMl0NN)))
    rwa [r_add_q4] at hsum
  have hKm0_616 : (K : Rat) * m0 ≤ pow2Z 616 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul r_nn hm0NN h14 hm0_602; rwa [← pow2Z_add] at hm
  have hKl0_214 : (K : Rat) * M_lam0 ≤ pow2Z 214 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul r_nn hMl0NN h14 hMl0200; rwa [← pow2Z_add] at hm
  have hPenSmallE : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) ≤ 100000 := by
    rw [Rat.add_mul, Rat.mul_add (K : Rat),
      show (K : Rat) * (24 * eta64) = 24 * (K : Rat) * eta64 by ac_rfl,
      show (K : Rat) * (3 * Rg.M_ρ * eta64) = (3 * (K : Rat)) * (Rg.M_ρ * eta64) by ac_rfl]
    have h2 : (3 * (K : Rat)) * (Rg.M_ρ * eta64) ≤ 50000 :=
      r_tr (r_mr (r_tr (r_ml hK16 (r_nle 0 3 rfl)) (by
        rw [r_nmul 3 16384 49152 rfl]; exact r_nle 49152 50000 rfl)) hrmNN)
        (by have h := r_ml (card_MrE_le Rg) (r_nle 0 50000 rfl); rwa [Rat.mul_one] at h)
    exact r_tr (r_add_le (card_me_nn hK16N 24 1 rfl) h2)
      (by rw [r_nadd 1 50000 50001 rfl]; exact r_nle 50001 100000 rfl)
  have hL0SmallE : 5 * (K : Rat) * eta64 ≤ 1 := card_me_nn hK16N 5 1 rfl
  refine ⟨hHalfFit950, fun hHF1 hHF2 => ?_⟩
  rw [hHalfFitAbs] at hHF2
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  have hPenHiNN : 0 ≤ penHi := r_tr hpenExNN hpenLo
  have hL0HiNN : 0 ≤ l0Hi := r_tr hl0ExNN hl0Lo
  have h4uHalfEq : 4 * u64 * ((1 / 2) * fitHi) = 2 * u64 * fitHi := by
    rw [show 4 * u64 * ((1 / 2) * fitHi) = (4 * (1 / 2)) * (u64 * fitHi) by ac_rfl,
      r_nmul_q 4 1 2 2 rfl, Rat.mul_assoc]
  have hHF_ub : halfFit ≤ (3 / 4) * nr2 + 10 * (n : Rat) * eta64 := by
    have hHF2' : halfFit ≤ (1 / 2) * fitHi + 2 * u64 * fitHi + 4 * eta64 := h4uHalfEq ▸ hHF2
    refine r_tr hHF2' (r_tr (r_ar (r_add_le (r_ml hFit854 (r_qnn 1 2 rfl))
      (r_ml hFit854 (r_mn (r_nle 0 2 rfl) r_u_nn)))) ?_)
    rw [Rat.mul_add (1 / 2), Rat.mul_add (2 * u64),
      show (1 / 2) * ((5 / 4) * nr2) = (5 / 8) * nr2 by
        rw [← Rat.mul_assoc, r_qmul_q 1 2 5 4 5 8 rfl],
      show (1 / 2) * (9 * (n : Rat) * eta64) = (9 / 2) * ((n : Rat) * eta64) by
        rw [← r_qmul_n_q 1 2 9 9 2 rfl]; ac_rfl,
      show 2 * u64 * ((5 / 4) * nr2) = ((5 / 2) * u64) * nr2 by
        rw [← r_nmul_q_q 2 5 4 5 2 rfl]; ac_rfl,
      show 2 * u64 * (9 * (n : Rat) * eta64) = (18 * (n : Rat) * u64) * eta64 by
        rw [← r_nmul 2 9 18 rfl]; ac_rfl]
    have hA : (5 / 8) * nr2 + ((5 / 2) * u64) * nr2 ≤ (3 / 4) * nr2 := by
      have h := r_al (c := (5 / 8) * nr2) (r_mr (card_cu_q 5 2 1 8 rfl) hnr2NN)
      rwa [show (5 / 8 : Rat) * nr2 + (1 / 8) * nr2 = (3 / 4) * nr2 by
        rw [← Rat.add_mul, r_qadd_q 5 8 1 8 3 4 rfl]] at h
    have hB : (9 / 2) * ((n : Rat) * eta64) + (18 * (n : Rat) * u64) * eta64 + 4 * eta64 ≤
        10 * (n : Rat) * eta64 := by
      have h2 := r_tr (r_add_le (r_le_one_mul (card_mu_nn hn20N 18 1 rfl) r_e_nn)
        (Rat.le_refl (a := 4 * eta64))) (by
        rw [show eta64 + 4 * eta64 = 5 * eta64 by
          rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
        exact r_one_le_mul hn1 (r_mn (r_nle 0 5 rfl) r_e_nn))
      have h3 := r_add_le (Rat.le_refl (a := (9 / 2) * ((n : Rat) * eta64))) h2
      rw [show (n : Rat) * (5 * eta64) = 5 * ((n : Rat) * eta64) by ac_rfl,
        show (9 / 2 : Rat) * ((n : Rat) * eta64) + 5 * ((n : Rat) * eta64) =
          (19 / 2) * ((n : Rat) * eta64) by rw [← Rat.add_mul, r_qadd_n 9 2 5 19 rfl]] at h3
      rw [Rat.add_assoc, show 10 * (n : Rat) * eta64 = 10 * ((n : Rat) * eta64) by ac_rfl]
      exact r_tr h3 (r_mr (r_qle_n 19 2 10 rfl) (r_mn r_nn r_e_nn))
    rw [show (5 / 8) * nr2 + (9 / 2) * ((n : Rat) * eta64) +
        (((5 / 2) * u64) * nr2 + (18 * (n : Rat) * u64) * eta64) + 4 * eta64 =
        ((5 / 8) * nr2 + ((5 / 2) * u64) * nr2) +
        ((9 / 2) * ((n : Rat) * eta64) + (18 * (n : Rat) * u64) * eta64 + 4 * eta64) by ac_rfl]
    exact r_add_le hA hB
  have hHF_err : halfFit - (1 / 2) * fitEx ≤ (1 / 2) * (n : Rat) *
      (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      4 * u64 * ((1 / 2) * M_fit) + 4 * eta64 := by
    have h1 := r_ml (r_sub_le_add_comm hfitHi) (r_qnn 1 2 rfl)
    rw [r_mul_sub, ← Rat.mul_assoc] at h1
    have hsub := r_sub_le hHF2 (Rat.le_refl (a := (1 / 2) * fitEx))
    rw [show (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64 - (1 / 2) * fitEx =
      ((1 / 2) * fitHi - (1 / 2) * fitEx) + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64 by
      simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
    exact r_tr hsub (r_add3 h1 (r_ml (r_ml hFitLeMFit (r_qnn 1 2 rfl)) r_4u_nn) Rat.le_refl)
  have hHF_le_err : halfFit - (1 / 2) * fitEx ≤ halfFitErr := by
    have hm := r_ml (r_add_le hRowLe hAddLe) (r_mn (r_qnn 1 2 rfl) (r_nn (n := n)))
    rw [show (1 / 2) * (n : Rat) * (fitRowErr + (8 * u64 * nr2 + 8 * eta64)) = (1 / 2) * fitSumErr
      by dsimp only [fitSumErr, nr2]; rw [Rat.mul_assoc (1 / 2), Rat.mul_add (n : Rat)]] at hm
    exact r_tr hHF_err (r_ar (r_ar hm))
  have h100k2_852 : (100002 : Rat) ≤ p852 :=
    r_tr (by rw [pow2Z_ofNat_eq 17]; exact r_nle 100002 (2 ^ 17) rfl) (pow2Z_le_of_le (by decide))
  have hhpUb : halfFit + penHi ≤ 3 * p852 := by
    have h2 : 10 * (n : Rat) * eta64 + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) ≤ p852 :=
      r_tr (r_add_le (card_me_nn hn20N 10 2 rfl) hPenSmallE)
        (by rw [r_nadd 2 100000 100002 rfl]; exact h100k2_852)
    have htot := r_add_le hHF_ub hPenUb852
    rw [show (3 / 4) * nr2 + 10 * (n : Rat) * eta64 +
        ((5 / 4) * ((K : Rat) * m0) + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64)) =
        ((3 / 4) * nr2 + (5 / 4) * ((K : Rat) * m0)) +
        (10 * (n : Rat) * eta64 + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64)) by ac_rfl] at htot
    have h34 : (3 / 4) * nr2 + (5 / 4) * ((K : Rat) * m0) ≤ 2 * p852 := by
      have hs := r_add_le (r_ml hnr852 (r_qnn 3 4 rfl))
        (r_ml (r_tr hKm0_616 (pow2Z_le_of_le (by decide : (616 : Int) ≤ 852))) (r_qnn 5 4 rfl))
      rwa [← Rat.add_mul, r_qadd_q 3 4 5 4 2 1 rfl, r_qeq_n 2 1 2 rfl] at hs
    have hsum := r_tr htot (r_add_le h34 h2)
    rwa [show 2 * p852 + p852 = 3 * p852 by rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
      at hsum
  have hPenPlusHF_950 : (halfFit + penHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hHalfNN hPenHiNN)]
    exact r_tr hhpUb (r_tr (r_mr (r_nle 3 4 rfl) hp852NN) (pow2Z_mul4_le Rat.le_refl (by decide)))
  refine ⟨fun _ => hPenPlusHF_950, fun hBwNZ hBwZ => ?_⟩
  have hBwGe : (1 / 2) * fitEx + penEx ≤ bwenHi := by
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.add_zero]
      exact r_tr (r_ml hfitLo (r_qnn 1 2 rfl)) hHF1
    · exact r_tr (r_add_le (r_tr (r_ml hfitLo (r_qnn 1 2 rfl)) hHF1) hpenLo) (hBwNZ hp0).1
  have hBwNN : 0 ≤ bwenHi := r_tr (r_an (r_mn (r_qnn 1 2 rfl) hfitExNN) hpenExNN) hBwGe
  have h4e852 : 4 * eta64 ≤ (1 / 4) * p852 :=
    r_tr (card_ce_le (by rw [r_nmul_q 5120000000 1 4 1280000000 rfl]; exact r_nle 4 1280000000 rfl)
      (r_qnn 1 4 rfl))
      (by have h := r_ml (pow2Z_one_le (k := 852) (by decide)) (r_qnn 1 4 rfl)
          rwa [Rat.mul_one] at h)
  have hBwUb860 : bwenHi ≤ 4 * p852 := by
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0]
      exact r_tr (r_le_add_r hPenHiNN) (r_tr hhpUb (r_mr (r_nle 3 4 rfl) hp852NN))
    · have h2 := (hBwNZ hp0).2; rw [r_abs_nn (r_an hHalfNN hPenHiNN)] at h2
      have h4u := r_tr (r_mr (card_cu_n 4 1 4 rfl) (r_an hHalfNN hPenHiNN))
        (r_ml hhpUb (r_qnn 1 4 rfl))
      have htot := r_tr h2 (r_add3 hhpUb h4u h4e852)
      rwa [show 3 * p852 + (1 / 4) * (3 * p852) + (1 / 4) * p852 = 4 * p852 by
        rw [← Rat.mul_assoc, r_qmul_n_q 1 4 3 3 4 rfl, ← Rat.add_mul, ← Rat.add_mul,
          r_nadd_q 3 3 4 15 rfl, r_qadd_q 15 4 1 4 4 1 rfl, r_qeq_n 4 1 4 rfl]] at htot
  have hblUb : bwenHi + l0Hi ≤ 7 * p852 := by
    have hl03 : l0Hi ≤ 3 * p852 := by
      have ha := r_tr (r_ml (r_tr hKl0_214 (pow2Z_le_of_le (by decide))) (r_qnn 5 4 rfl))
        (r_mr (r_qle_n 5 4 2 rfl) hp852NN)
      have hs := r_tr hL0Ub852 (r_add_le ha (r_tr hL0SmallE (pow2Z_one_le (k := 852) (by decide))))
      rwa [show 2 * p852 + p852 = 3 * p852 by rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
        at hs
    have hsum := r_add_le hBwUb860 hl03; rwa [← Rat.add_mul, r_nadd 4 3 7 rfl] at hsum
  have h16_890 : 16 * p852 ≤ pow2Z 890 := by
    have h1 := pow2Z_mul4_le (x := p852) (k := 852) (c := 854) Rat.le_refl (by decide)
    have h2 := pow2Z_mul4_le (x := 4 * p852) (k := 854) (c := 890) h1 (by decide)
    rwa [← Rat.mul_assoc, r_nmul 4 4 16 rfl] at h2
  have hBwPlusL0_950 : (bwenHi + l0Hi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hBwNN hL0HiNN)]
    exact r_tr hblUb (r_tr (r_mr (r_nle 7 16 rfl) hp852NN)
      (r_tr h16_890 (pow2Z_le_of_le (by decide))))
  refine ⟨fun _ => hBwPlusL0_950, fun hPNZ hPZ => ?_⟩
  have hPGe : base ≤ pHi := by
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; dsimp only [base]; rw [Rat.le_antisymm (hl0 ▸ hl0Lo) hl0ExNN, Rat.add_zero]
      exact hBwGe
    · exact r_tr (r_add_le hBwGe hl0Lo) (hPNZ hl0).1
  have hP890 : pHi ≤ pow2Z 890 := by
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; exact r_tr hBwUb860 (r_tr (r_mr (r_nle 4 16 rfl) hp852NN) h16_890)
    · have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
      have htot := r_tr h2 (r_add3 hblUb
        (r_tr (r_le_one_mul (card_cu_nn 4 1 rfl) (r_an hBwNN hL0HiNN)) hblUb)
        (r_tr h4e852 (r_le_one_mul (r_qle_n 1 4 1 rfl) hp852NN)))
      rw [show 7 * p852 + 7 * p852 + p852 = 15 * p852 by
        rw [← r_nadd 14 1 15 rfl, ← r_nadd 7 7 14 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        at htot
      exact r_tr htot (r_tr (r_mr (r_nle 15 16 rfl) hp852NN) h16_890)
  have hErrK : pHi ≤ base + l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    have hGoalEq : l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 =
        halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64 := rfl
    rw [hGoalEq]
    have hfitRowNN : 0 ≤ fitRowErr := r_an (r_an (r_an (r_mn (r_mn (r_nle 0 2 rfl) hMrNN) hdrNN)
      (ratSq_nonneg dr)) (r_mn r_4u_nn hr2mNN)) (r_mn (r_nle 0 4 rfl) r_e_nn)
    have hfitSumNN : 0 ≤ fitSumErr := r_an (r_mn r_nn hfitRowNN)
      (r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u_nn) hnr2NN) (r_mn (r_nle 0 8 rfl) r_e_nn)))
    have hMFitNN : 0 ≤ M_fit := r_an hnr2NN hfitSumNN
    have hHFErrNN : 0 ≤ halfFitErr := r_an (r_an (r_mn (r_qnn 1 2 rfl) hfitSumNN)
      (r_mn r_4u_nn (r_mn (r_qnn 1 2 rfl) hMFitNN))) (r_mn (r_nle 0 4 rfl) r_e_nn)
    have hPenSumNN : 0 ≤ penSumErr := r_mn r_nn (r_an (r_an (r_an
      (r_mn (r_mn (r_nle 0 32 rfl) r_u_nn) hm1NN)
      (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) Rg.hMρ)) r_e_nn))
      (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mn r_nn hm1NN))) (r_mn (r_nle 0 16 rfl) r_e_nn))
    have hMtotNN : 0 ≤ M_tot :=
      r_an (r_an (r_an (r_mn (r_qnn 1 2 rfl) hMFitNN) (r_mn r_nn hm1NN)) hHFErrNN) hPenSumNN
    have hBwPlusL0_err : (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤
        halfFitErr + penSumErr := by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.sub_eq_add_neg, Rat.neg_zero,
          Rat.add_zero]
        have h1 : puL0Step K M_lam0 ≤ 32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
            16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
          unfold puL0Step; rw [hm1Eq]
          have h516 : 5 * u64 * ((K : Rat) * M_lam0) ≤ 16 * u64 * ((K : Rat) * (m0 + M_lam0)) := by
            rw [Rat.mul_add (K : Rat), Rat.mul_add (16 * u64), Rat.mul_assoc 5, Rat.mul_assoc 16,
              Rat.mul_assoc 16]
            exact r_tr (r_mr (r_nle 5 16 rfl) (r_mn r_u_nn hKMl0NN))
              (r_le_add_l (r_mn (r_nle 0 16 rfl) (r_mn r_u_nn hKm0NN)))
          have hsum := r_add_le h516 (r_mr (r_nle 5 16 rfl) r_e_nn)
          rw [show 32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64 +
              16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64 =
              (32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64) +
              (16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64) by ac_rfl]
          exact r_tr hsum (r_le_add_l (r_an (r_mn (r_mn (r_nle 0 32 rfl) r_u_nn)
            (r_an hm0NN hMl0NN))
            (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) Rg.hMρ)) r_e_nn)))
        exact r_add_le hHF_le_err (r_tr (r_sub_le_add_comm hl0Hi) (r_ml h1 r_nn))
      · exact pu_combine_slack_both Rg hnPos hnMax hpMax hKp hMl0NN hfitExNN hfitLo hpenExNN hpenLo
          hpenHi hl0Hi hHF1 hHF_ub hHF_err hPenUb852 (hpenNZ hp0) (hBwNZ hp0).2
    have hblBase : bwenHi + l0Hi ≤ base + (halfFitErr + penSumErr) := r_le_add_comm_of_sub (by
      rwa [show bwenHi - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) = bwenHi + l0Hi - base by
        dsimp only [base]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hBwPlusL0_err)
    have hBL_le_Mtot : bwenHi + l0Hi ≤ M_tot := by
      have h1 := r_ml (r_tr hfitLo hFitLeMFit) (r_qnn 1 2 rfl)
      have h2 : penEx + l0Ex ≤ (K : Rat) * m1 := by
        rw [hm1Eq, Rat.mul_add]; exact r_add_le hpenExUb hl0ExUb
      have h3 := r_tr hblBase (r_ar (by
        dsimp only [base]; rw [Rat.add_assoc]; exact r_add_le h1 h2))
      rwa [show (1 / 2) * M_fit + (K : Rat) * m1 + (halfFitErr + penSumErr) = M_tot by
        dsimp only [M_tot]; ac_rfl] at h3
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]
      have hb : bwenHi ≤ base + (halfFitErr + penSumErr) := by rwa [hl0, Rat.add_zero] at hblBase
      rw [show base + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) =
        (base + (halfFitErr + penSumErr)) + (4 * u64 * M_tot + 4 * eta64) by ac_rfl]
      exact r_tr hb (r_le_add_r (r_an (r_mn r_4u_nn hMtotNN) (r_mn (r_nle 0 4 rfl) r_e_nn)))
    · have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
      have htot := r_tr h2 (r_ar (r_add_le hblBase (r_ml hBL_le_Mtot r_4u_nn)))
      rwa [show base + (halfFitErr + penSumErr) + 4 * u64 * M_tot + 4 * eta64 =
        base + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) by ac_rfl] at htot
  exact ⟨hPGe, hP890, hErrK, pu_final_card_bound Rg hnMax hpMax hKp hMl0NN hfitExNN hfitExUb
    hpenExNN hpenExUb hl0ExNN hl0ExUb hfitLo hfitHi hHF1 hHF2
    hpenLo hpenHi hl0Lo hl0Hi hBwNZ hBwZ hPNZ hPZ⟩

#assert_std3 pu_col_step_math
#assert_std3 pu_pen_coord_math
#assert_std3 pu_pen_acc_math
#assert_std3 pu_fit_step_math
#assert_std3 pu_final_combine_math

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath
