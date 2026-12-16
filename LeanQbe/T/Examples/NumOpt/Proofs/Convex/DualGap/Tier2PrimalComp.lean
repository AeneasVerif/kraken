/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2PrimalComp`: Tier-2 Scalar, Purity & Primal-Upper Completeness

Proves (`<= std3`, zero `sorry`, zero `maxHeartbeats` overrides):
1. `f64_mul_lo_shrink_wp` (`f64MulLoShrinkSpec`)
2. `f64_sqrt_hi_tight_wp` (`f64SqrtHiTightSpec`)
3. `bwen_group_is_pure_t2_comp_wp` (`bwenGroupIsPureT2CompSpec`)
4. Pure Tier-2 regularizer math lemmas for `bwen_primal_upper_t2_comp_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` & `pow2Z` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_n0 (n : Nat) : (0 : Rat) ≤ OfNat.ofNat n := @r_nn n
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_add3_le {a1 b1 a2 b2 a3 b3 : Rat} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 + a2 + a3 ≤ b1 + b2 + b3 := r_add_le (r_add_le h1 h2) h3
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at this
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a := Rat.not_le.mp h
private theorem r_eq_of_le_le {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2
private theorem r_ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := Rat.ne_of_gt h
private theorem r_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_scale_le {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_le_scale {c x : Rat} (hc : 1 ≤ c) (hx : 0 ≤ x) : x ≤ c * x := by
  have := r_mr hc hx; rwa [Rat.one_mul] at this
private theorem r_one_add_mul (c x : Rat) : x + c * x = (1 + c) * x := by
  rw [Rat.add_mul, Rat.one_mul]
private theorem r_nat_pos {n : Nat} (h : Nat.ble 1 n = true) : (0 : Rat) < (n : Rat) :=
  Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nat_ne {n : Nat} (h : Nat.ble 1 n = true) : ((n : Nat) : Rat) ≠ 0 :=
  r_ne_of_pos (r_nat_pos h)
private theorem r_nadd (a b c : Nat) (h : (a + b == c) = true) :
    OfNat.ofNat (α := Rat) a + OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) + (b : Rat) = (c : Rat); rw [← Rat.natCast_add, beq_iff_eq.mp h]
private theorem r_nmul (a b c : Nat) (h : (a * b == c) = true) :
    OfNat.ofNat (α := Rat) a * OfNat.ofNat b = OfNat.ofNat c := by
  change (a : Rat) * (b : Rat) = (c : Rat); rw [← Rat.natCast_mul, beq_iff_eq.mp h]
private theorem r_nle (a b : Nat) (h : Nat.ble a b = true) :
    OfNat.ofNat (α := Rat) a ≤ OfNat.ofNat b :=
  Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_nlt (a b : Nat) (h : Nat.ble (a + 1) b = true) :
    OfNat.ofNat (α := Rat) a < OfNat.ofNat b :=
  Rat.natCast_lt_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_qnn (a b : Nat) (hb : Nat.ble 1 b = true) :
    (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := rat_div_nonneg (@r_nn a) (r_nat_pos hb)
private theorem r_qle (a b c d : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 d && Nat.ble (a * d) (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c / OfNat.ofNat d := by
  have ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h; have ⟨hb, hd⟩ := Bool.and_eq_true_iff.mp h1
  change (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat)
  rw [rat_div_le_iff (r_nat_pos hb),
    show (c : Rat) / (d : Rat) * (b : Rat) = ((c : Rat) * (b : Rat)) / (d : Rat) by
      rw [Rat.div_def, Rat.div_def]; ac_rfl,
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
    ← Rat.natCast_mul]
  exact r_qeq_n (a * c) b d h
private theorem r_nmul_q (c a b d : Nat) (h : (Nat.ble 1 b && (a * c == d * b)) = true) :
    OfNat.ofNat (α := Rat) c * (OfNat.ofNat a / OfNat.ofNat b) = OfNat.ofNat d := by
  rw [Rat.mul_comm]; exact r_qmul_n a b c d h
private theorem r_qmul_n_le (a b c d : Nat) (h : (Nat.ble 1 b && Nat.ble (a * c) (d * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat d := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (d : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle_n (a * c) b d h
private theorem r_qmul_n_le_q (a b c e f : Nat)
    (h : (Nat.ble 1 b && Nat.ble 1 f && Nat.ble (a * c * f) (e * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b * OfNat.ofNat c ≤ OfNat.ofNat e / OfNat.ofNat f := by
  change (a : Rat) / (b : Rat) * (c : Rat) ≤ (e : Rat) / (f : Rat)
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc, ← Rat.div_def,
    ← Rat.natCast_mul]
  exact r_qle (a * c) b e f h
private theorem r_nadd_q (c a b e : Nat) (h : (Nat.ble 1 b && (c * b + a == e)) = true) :
    OfNat.ofNat (α := Rat) c + OfNat.ofNat a / OfNat.ofNat b = OfNat.ofNat e / OfNat.ofNat b := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (c : Rat) + (a : Rat) / (b : Rat) = (e : Rat) / (b : Rat)
  have hc : (c : Rat) = ((c * b : Nat) : Rat) / (b : Rat) :=
    (r_qeq_n (c * b) b c (Bool.and_eq_true_iff.mpr ⟨hb, beq_iff_eq.mpr rfl⟩)).symm
  rw [hc, Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add,
    beq_iff_eq.mp heq]
private theorem r_qadd_q_eq_n (a b c : Nat) (h : (Nat.ble 1 b && (a + c == b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b + OfNat.ofNat c / OfNat.ofNat b = 1 := by
  have ⟨hb, heq⟩ := Bool.and_eq_true_iff.mp h
  change (a : Rat) / (b : Rat) + (c : Rat) / (b : Rat) = 1
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, beq_iff_eq.mp heq,
    Rat.mul_inv_cancel _ (r_nat_ne hb)]
private theorem r_two_mul (a : Rat) : 2 * a = a + a := by
  rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
private theorem r_div2_le {a b : Rat} (h : a ≤ b) : a / 2 ≤ b / 2 := by
  rw [Rat.div_def, Rat.div_def]
  exact r_mr h (by rw [← Rat.one_mul (2 : Rat)⁻¹, ← Rat.div_def]; exact r_qnn 1 2 rfl)
private theorem r_div2_nn {a : Rat} (h : 0 ≤ a) : 0 ≤ a / 2 := rat_div_nonneg h (r_nlt 0 2 rfl)
private theorem r_half_mul_eq (a : Rat) : (1 / 2) * a = a / 2 := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
private theorem p2_le {a b : Int} (h : decide (a ≤ b) = true) : pow2Z a ≤ pow2Z b :=
  pow2Z_le_of_le (of_decide_eq_true h)
private theorem p2_one_le {b : Int} (h : decide (0 ≤ b) = true) : (1 : Rat) ≤ pow2Z b :=
  pow2Z_zero ▸ p2_le h
private theorem p2_le_one {a : Int} (h : decide (a ≤ 0) = true) : pow2Z a ≤ 1 :=
  pow2Z_zero ▸ p2_le h
private theorem p2_mul_le {x y : Rat} {a b c : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (hc : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  r_tr (pow2Z_add a b ▸ rat_mul_le_mul_nn hx0 hy0 hx hy) (p2_le hc)
private theorem p2_sum_le {x y : Rat} {a b k c : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) (hc : decide (k + 1 ≤ c) = true) :
    x + y ≤ pow2Z c := by
  have h3 : pow2Z k + pow2Z k = pow2Z (k + 1) := by rw [pow2Z_add_one, r_two_mul]
  exact r_tr (h3 ▸ r_add_le (r_tr hx (p2_le ha)) (r_tr hy (p2_le hb))) (p2_le hc)
private theorem p2_sum1 {x y : Rat} {a b : Int} (k : Int) (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b)
    (ha : decide (a ≤ k) = true) (hb : decide (b ≤ k) = true) : x + y ≤ pow2Z (k + 1) :=
  p2_sum_le (k := k) hx hy ha hb (decide_eq_true (Int.le_refl _))
private theorem p2_nat_mul_le (c k : Nat) (a b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + a ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * pow2Z a ≤ pow2Z b := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_nat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact p2_mul_le r_nn (Rat.le_of_lt (pow2Z_pos a)) hc Rat.le_refl hab
private theorem p2_le_inv_p2 (a : Int) (k : Nat) (h : decide (a + (k : Int) ≤ 0) = true) :
    pow2Z a ≤ 1 / ((2 ^ k : Nat) : Rat) := by
  have hk : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
    Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)
  rw [rat_le_div_iff hk, ← pow2Z_nat_eq k, ← pow2Z_add]; exact p2_le_one h
private theorem p2_le_frac (a : Int) (k num den : Nat)
    (h1 : decide (a + (k : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ k)) = true) :
    pow2Z a ≤ OfNat.ofNat (α := Rat) num / OfNat.ofNat den := by
  have ⟨hd, hle⟩ := Bool.and_eq_true_iff.mp h2
  refine r_tr (p2_le_inv_p2 a k h1) ?_
  change (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ (num : Rat) / (den : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.pow_pos Nat.two_pos)),
    show (num : Rat) / (den : Rat) * ((2 ^ k : Nat) : Rat) =
      ((num : Rat) * ((2 ^ k : Nat) : Rat)) / (den : Rat) by
        rw [Rat.div_def, Rat.div_def]; ac_rfl,
    rat_le_div_iff (r_nat_pos hd), Rat.one_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_dim_u64 {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * u64 ≤ pow2Z (-33) :=
  p2_mul_le r_nn r_u64_nn (dim_le_pow2Z20_z hd) u64_le_pow2Z_z rfl
private theorem r_dim1_u64 {d : Nat} (hd : d ≤ bwenMaxDim) :
    ((d : Rat) + 1) * u64 ≤ pow2Z (-32) :=
  p2_mul_le (r_an r_nn r_nn) r_u64_nn
    (p2_sum1 20 (dim_le_pow2Z20_z hd) (p2_one_le (b := 20) rfl) rfl rfl) u64_le_pow2Z_z rfl
private theorem r_dim_eta {d : Nat} (hd : d ≤ bwenMaxDim) : (d : Rat) * eta64 ≤ pow2Z (-1055) :=
  p2_mul_le r_nn r_eta_nn (dim_le_pow2Z20_z hd) eta64_le_pow2Z_z rfl
private theorem r_u64_le_frac (c k num den : Nat)
    (hck : Nat.ble c (2 ^ k) = true)
    (h1 : decide ((k : Int) + (-53) + (12 : Int) ≤ 0) = true)
    (h2 : (Nat.ble 1 den && Nat.ble den (num * 2 ^ 12)) = true) :
    OfNat.ofNat (α := Rat) c * u64 ≤ OfNat.ofNat num / OfNat.ofNat den := by
  have hc : (c : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_nat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hck)
  exact r_tr (p2_mul_le (c := (k : Int) + (-53)) r_nn r_u64_nn hc u64_le_pow2Z_z
    (decide_eq_true (Int.le_refl _))) (p2_le_frac _ 12 num den h1 h2)
private theorem r_eta_mul_le_p2 (c k : Nat) (b : Int)
    (hck : Nat.ble c (2 ^ k) = true) (hab : decide ((k : Int) + (-1075) ≤ b) = true) :
    OfNat.ofNat (α := Rat) c * eta64 ≤ pow2Z b := p2_nat_mul_le c k (-1075) b hck hab
private theorem u64_4_le_8 : 4 * u64 ≤ (1 : Rat) / 8 := r_u64_le_frac 4 2 1 8 rfl rfl rfl
private theorem u64_4_le_1 : 4 * u64 ≤ 1 := r_tr u64_4_le_8 (r_qle_n 1 8 1 rfl)
private theorem r_one_add_4u64_nn : 0 ≤ 1 + 4 * u64 := r_an r_nn (r_mn r_nn r_u64_nn)
private theorem r_one_add_4u64_le_2 : 1 + 4 * u64 ≤ 2 := by
  have := r_al (c := 1) u64_4_le_1; rwa [r_nadd 1 1 2 rfl] at this
private theorem r_round_hi_le {x y B : Rat} (hxB : x ≤ B)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ (1 + 4 * u64) * B + 4 * eta64 := by
  rw [r_one_add_mul] at hy; exact r_tr hy (r_ar (r_ml hxB r_one_add_4u64_nn))
private theorem r_round_hi_p2 {x y : Rat} {k c : Int} (hk0 : decide (0 ≤ k) = true)
    (hkc : decide (k + 2 ≤ c) = true) (hxB : x ≤ pow2Z k)
    (hy : y ≤ x + 4 * u64 * x + 4 * eta64) : y ≤ pow2Z c :=
  r_tr (r_round_hi_le hxB hy) (p2_sum_le (k := k + 1)
    (r_tr (r_mr r_one_add_4u64_le_2 (Rat.le_of_lt (pow2Z_pos k)))
      (p2_nat_mul_le 2 1 k (k + 1) rfl (decide_eq_true (Int.le_of_eq (Int.add_comm 1 k)))))
    (r_tr (r_eta_mul_le_p2 4 2 0 rfl rfl) (p2_le hk0))
    (decide_eq_true (Int.le_refl _))
    (decide_eq_true (Int.le_trans (Int.le_refl k) (Int.le_trans (Int.le_of_eq (Int.add_zero k).symm)
      (Int.add_le_add_left (of_decide_eq_true (p := (0 : Int) ≤ 1) rfl) k))))
    (by
      have h : (k + 1) + 1 = k + 2 := Int.add_assoc k 1 1
      exact h ▸ hkc))

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_f64_arr64_mul8 {a j : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : j.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + j * 8#64) = some xs[j.toNat] := by
  rw [show a + j * 8#64 = a + BitVec.ofNat 64 (8 * j.toNat) from addr_mul8 a j j.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

/-! ## 1. Tight Scalar Completeness (`f64_mul_lo`, `f64_sqrt_hi`) & `bwen_group_is_pure` -/

public theorem f64_mul_lo_shrink_wp (Γ : Env)
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec) :
    ∀ xs m Q X, f64MulLoShrinkSpec xs m Q X → Func.wp Γ f64_mul_lo_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, haLo, haHi, hbLo, hbHi, hQ⟩
  have haPos : 0 < f64ValRat a := r_lt_le (pow2Z_pos (-900)) haLo
  have hbPos : 0 < f64ValRat b := r_lt_le (pow2Z_pos (-10)) hbLo
  have hQp : ∃ _ : Unit, ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
        f64ValRat a * f64ValRat b - 4 * u64 * (f64ValRat a * f64ValRat b).abs - 4 * eta64 ≤
          f64ValRat r ∧
        f64ValRat r ≤ f64ValRat a * f64ValRat b ∧
        f64ValRat r ≤ (1 - 2 * u64) * f64ValRat a) → Q (r, ()) mem :=
    ⟨(), fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4⟩
  clear hQ
  unfold Func.wp f64_mul_lo_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  fguard => _ haNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false ha haNF)
  fguard => _ hbNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hb hbNF)
  fguard => haEq0 _
  · exact absurd ((fcmpLeaf_eq_zero_iff ha).mp haEq0) (r_ne_of_pos haPos)
  fguard => hbEq0 _
  · exact absurd ((fcmpLeaf_eq_zero_iff hb).mp hbEq0) (r_ne_of_pos hbPos)
  fsteps_straight
  rename_i hrel
  refine head_wp_call (vs := (r, ())) rfl (hDn (r, ()) mem _ X ?_)
  obtain ⟨hnan, _⟩ := fmul_nearestOrOverflow ha hb
  have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  fsteps_straight
  exact hQp.2 _ (hpeq ▸ f64Mul_ivNextDn_shrink ha hb haLo haHi hbLo hbHi)

public theorem f64_sqrt_hi_tight_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiTightSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  have hQp : ∃ _ : Unit, ∀ r : BitVec 64,
      (f64IsFinite r = true ∧ 0 ≤ f64ValRat r ∧ f64ValRat x ≤ ratSq (f64ValRat r) ∧
        (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
          f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64)) → Q (r, ()) mem :=
    ⟨(), fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4⟩
  clear hQ
  unfold Func.wp f64_sqrt_hi_body
  fsteps_straight; apply wp_unroll_group; intro _ _
  fguard => _ hxNF
  rotate_left 1
  · exact False.elim (not_iv_is_finite_false hx hxNF)
  fguard => hxLt _
  · exact absurd hxNN (Rat.not_le.mpr ((fcmpLeaf_lt_zero_iff hx).mp hxLt))
  fguard => hxEq0 _
  · fsteps_straight
    have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hxEq0
    refine hQp.2 0#64 ⟨f64IsFinite_zero, by rw [f64ValRat_zero]; exact Rat.le_refl,
      by rw [f64ValRat_zero, hx0]; unfold ratSq; rw [Rat.mul_zero]; exact Rat.le_refl,
      fun B hB _ => ?_⟩
    rw [f64ValRat_zero]
    exact r_an (r_mn (r_an r_nn (r_mn r_nn r_u64_nn)) hB) (r_mn r_nn r_eta_nn)
  fsteps_straight
  rename_i hrel
  refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
  obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
  have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hrel hnan
  fsteps_straight
  exact hQp.2 _ (hreq ▸ ivNextUp_sqrt_5u hx hxNN hxBd hsFin)

public theorem bwen_group_is_pure_t2_comp_wp (Γ : Env) :
    ∀ xs m Q X, bwenGroupIsPureT2CompSpec xs m Q X →
      Func.wp Γ bwen_group_is_pure_body xs m Q X := by
  rintro ⟨probPtr, g0, g1, ⟨⟩⟩ mem Q X ⟨ps, pb, P, Rm, hm, hVal, hg01, hg1p, hρPos, hQ⟩
  unfold Func.wp bwen_group_is_pure_body
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg0Lt : g0.toNat < P.p := Nat.lt_of_lt_of_le hg01 hg1p
  let c0 : Fin P.p := ⟨g0.toNat, hg0Lt⟩
  have hρ0F : f64IsFinite (pb.rhoWs.getD g0.toNat 0#64) = true := (hC c0).2.2.2.2.1
  have hρ0V : f64ValRat (pb.rhoWs.getD g0.toNat 0#64) = P.rho c0 := (hC c0).2.2.2.2.2.1
  have hρ0Idx : g0.toNat < pb.rhoWs.length := hrhoL.symm ▸ hg0Lt
  have hρ0Ne : fcmpLeaf .ne .d (pb.rhoWs[g0.toNat]'hρ0Idx) 0#64 = true := by
    rw [getElem_eq_getD pb.rhoWs 0#64 hρ0Idx rfl, fcmpLeaf_ne_zero_iff hρ0F, hρ0V]
    exact r_ne_of_pos (hρPos c0)
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  have hmProb : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ _) mem := fperm% hm
  have hLdRhoPtr : loadVal mem i64 (probPtr + 56#64) = some ps.pRho :=
    loadVal_array64 (i := 7) (by dsimp only [List.length]; decide) hmProb
  have hLdRho0 : loadVal mem f64 (ps.pRho + g0 * 8#64) = some (pb.rhoWs[g0.toNat]'hρ0Idx) :=
    loadVal_f64_arr64_mul8 (a := ps.pRho) (xs := pb.rhoWs) (j := g0) hρ0Idx (fperm% hm)
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64]) (fun (j, ()) => j = g0) (fun _ => 0)
    (fun J hJ => by fsteps_straight; exact hJ (g0, ()) rfl)
    (fun J (j, ()) hjEq _ => ?_)
  subst hjEq
  fsteps_straight
  fguard => _ _
  refine wp_ld hLdRhoPtr ?_
  fsteps_straight
  refine wp_ld hLdRho0 ?_
  fsteps_straight
  fguard => _ hEq0
  · fsteps_straight; exact hQ
  · rw [hρ0Ne] at hEq0; cases hEq0

/-! ## 2. Pure Math Helpers for Tier-2 `pu_reg_t2_comp_wp` -/

private theorem rangeSum_const_eq {p : Nat} (g0 g1 : Nat) (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p)
    (v : Rat) : rangeSum (p := p) g0 g1 (fun _ => v) = ((g1 - g0 : Nat) : Rat) * v := by
  induction g1 with
  | zero =>
    have h0 : g0 = 0 := Nat.eq_zero_of_le_zero hg01
    rw [h0, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  | succ m ih =>
    by_cases heq : g0 = m + 1
    · rw [heq, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    · have hle : g0 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hg01 heq)
      have hsub : m + 1 - g0 = (m - g0) + 1 := Nat.succ_sub hle
      rw [rangeSum_step hle (Nat.lt_of_succ_le hg1p), ih hle (Nat.le_of_succ_le hg1p),
        hsub, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]

public theorem t2_pen_coord_bd {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (c : Fin P.p) :
    (β c).abs ≤ T2.R.M_β ∧
    0 ≤ P.penCoord c (β c) ∧
    P.penCoord c (β c) ≤ T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β := by
  have ⟨hloC, hhiC⟩ := hBox c
  rw [T2.hlo c] at hloC; rw [T2.hhi c] at hhiC
  dsimp only [loSat, hiSat] at hloC hhiC
  have ⟨hlB, hhB⟩ := T2.hboxBd c
  have hβBd : (β c).abs ≤ T2.R.M_β :=
    rat_abs_le_iff.mpr ⟨r_tr (rat_abs_le_iff.mp hlB).1 hloC, r_tr hhiC (rat_abs_le_iff.mp hhB).2⟩
  have hpos : 0 ≤ ratPosPart (β c) ∧ ratPosPart (β c) ≤ T2.R.M_β := by
    unfold ratPosPart
    by_cases h0 : 0 ≤ β c
    · rw [ite_eq_left h0]; exact ⟨h0, (rat_abs_le_iff.mp hβBd).2⟩
    · rw [ite_eq_right h0]; exact ⟨Rat.le_refl, T2.R.hMβ⟩
  have hneg : 0 ≤ ratNegPart (β c) ∧ ratNegPart (β c) ≤ T2.R.M_β := by
    unfold ratNegPart
    by_cases h0 : β c ≤ 0
    · rw [ite_eq_left h0]
      have hnn : 0 ≤ -β c := by have := Rat.neg_le_neg h0; rwa [Rat.neg_zero] at this
      have hle : -β c ≤ T2.R.M_β := by
        have := Rat.neg_le_neg (rat_abs_le_iff.mp hβBd).1; rwa [Rat.neg_neg] at this
      exact ⟨hnn, hle⟩
    · rw [ite_eq_right h0]; exact ⟨Rat.le_refl, T2.R.hMβ⟩
  have h1 := T2.R.hlam c; have h3 := T2.R.hrhoHi c
  have hlp := P.hlamPos c; have hln := P.hlamNeg c; have hρ := P.hrho c
  have hlpB := rat_mul_le_mul_nn hlp hpos.1 h1.1 hpos.2
  have hlnB := rat_mul_le_mul_nn hln hneg.1 h1.2 hneg.2
  have hl1 : P.lamPos c * ratPosPart (β c) + P.lamNeg c * ratNegPart (β c) ≤
      T2.R.M_lam * T2.R.M_β := by
    unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
    by_cases h0 : 0 ≤ β c
    · by_cases h0' : β c ≤ 0
      · have hz : β c = 0 := r_eq_of_le_le h0' h0
        rw [hz]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
        exact r_mn T2.R.hMlam T2.R.hMβ
      · simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.add_zero] at hlpB ⊢; exact hlpB
    · have h0' : β c ≤ 0 := Rat.le_of_lt (r_lt_of_not_le h0)
      simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.zero_add] at hlnB ⊢; exact hlnB
  have hb2 : ratSq (β c) ≤ ratSq T2.R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hβBd)
  have hrB : (P.rho c / 2) * ratSq (β c) ≤ T2.R.M_ρ * ratSq T2.R.M_β := by
    rw [← r_half_mul_eq, Rat.mul_assoc]
    exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) (r_mn hρ (ratSq_nonneg _)))
      (rat_mul_le_mul_nn hρ (ratSq_nonneg _) h3 hb2)
  unfold UnifiedProb.penCoord
  exact ⟨hβBd, r_an (r_an (r_mn hlp hpos.1) (r_mn hln hneg.1))
    (r_mn (r_div2_nn hρ) (ratSq_nonneg _)), r_add_le hl1 hrB⟩

private theorem t2_blockPen_le_M_reg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (k : Fin P.effNg) :
    let sTight : Rat := rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    0 ≤ P.blockPen k β sTight ∧
    P.blockPen k β sTight ≤
      ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) +
      ((T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β +
        1)) := by
  intro sTight
  have hcoordNN : 0 ≤ rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) :=
    rangeSum_nonneg fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.1
  have hcoordUb : rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) ≤
      ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) := by
    have h1 := rangeSum_le (p := P.p) (g0 := P.g0 k) (g1 := P.g1 k)
      (f := fun c => P.penCoord c (β c))
      (h := fun _ => T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)
      fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.2
    rwa [rangeSum_const_eq (P.g0 k) (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k)] at h1
  have hl1NN : 0 ≤ sTight := rangeSum_nonneg fun c _ _ => rat_abs_nonneg _
  have hl1Ub : sTight ≤ (P.p : Rat) * T2.R.M_β := by
    dsimp only [sTight]; unfold rangeSum
    have h1 : finSum (fun c : Fin P.p => if P.g0 k ≤ c.val ∧ c.val < P.g1 k then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by
        by_cases hc : P.g0 k ≤ c.val ∧ c.val < P.g1 k
        · rw [ite_eq_left hc]; exact (t2_pen_coord_bd T2 hBox c).1
        · rw [ite_eq_right hc]; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have hgwNN := P.hgWeight k; have hgwUb := T2.R.hgwHi k
  have helNN : 0 ≤ (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) :=
    r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _)
  have hpβNN : 0 ≤ (P.p : Rat) * T2.R.M_β + 1 := r_an (r_mn r_nn T2.R.hMβ) r_nn
  have hsglNN : 0 ≤ T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1) := r_mn T2.R.hMw hpβNN
  unfold UnifiedProb.blockPen
  cases P.gKind k with
  | bwen => exact ⟨hcoordNN, r_tr hcoordUb (r_le_add_r (r_an helNN hsglNN))⟩
  | elitist =>
    have hsq : ratSq sTight ≤ ratSq ((P.p : Rat) * T2.R.M_β) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hl1NN, rat_abs_of_nn (r_mn r_nn T2.R.hMβ)]; exact hl1Ub)
    have h1 := rat_mul_le_mul_nn (r_div2_nn hgwNN) (ratSq_nonneg sTight) (r_div2_le hgwUb) hsq
    exact ⟨r_an hcoordNN (r_mn (r_div2_nn hgwNN) (ratSq_nonneg _)),
      r_add_le hcoordUb (r_tr h1 (r_le_add_r hsglNN))⟩
  | groupSgl =>
    have h1 := rat_mul_le_mul_nn hgwNN hl1NN hgwUb (r_tr hl1Ub (r_le_add_r (r_n0 1)))
    exact ⟨r_an hcoordNN (r_mn hgwNN hl1NN), r_add_le hcoordUb (r_tr h1 (r_le_add_l helNN))⟩

public theorem t2_prefix_blockPen_le_M_reg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (g : Nat) :
    let sTight : Fin P.effNg → Rat := fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)
    0 ≤ finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ∧
    finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ≤
      T2.M_reg_t2 := by
  intro sTight
  have hnn : 0 ≤ finSum (fun k : Fin P.effNg =>
      if k.val < g then P.blockPen k β (sTight k) else 0) :=
    finSum_nonneg fun k => by
      by_cases hk : k.val < g
      · rw [ite_eq_left hk]; exact (t2_blockPen_le_M_reg T2 hBox k).1
      · rw [ite_eq_right hk]; exact Rat.le_refl
  refine ⟨hnn, ?_⟩
  have h1 : finSum (fun k : Fin P.effNg => if k.val < g then P.blockPen k β (sTight k) else 0) ≤
      finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) :=
    finSum_le fun k => by
      by_cases hk : k.val < g
      · rw [ite_eq_left hk]; exact Rat.le_refl
      · rw [ite_eq_right hk]; exact (t2_blockPen_le_M_reg T2 hBox k).1
  have h2 : finSum (fun k : Fin P.effNg => P.blockPen k β (sTight k)) ≤
      finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) +
      finSum (fun _ : Fin P.effNg =>
        (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β +
          1)) := by
    rw [← finSum_add]
    exact finSum_le fun k => (t2_blockPen_le_M_reg T2 hBox k).2
  have hszSum : finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) = (P.p : Rat) := by
    have hpart := finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun _ : Fin P.p => (1 : Rat))
    rw [finSum_const, Rat.mul_one] at hpart
    have heq : ∀ k : Fin P.effNg, rangeSum (p := P.p) (P.g0 k) (P.g1 k) (fun _ => (1 : Rat)) =
        ((P.g1 k - P.g0 k : Nat) : Rat) := fun k => by
      rw [rangeSum_const_eq (P.g0 k) (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k),
        Rat.mul_one]
    have hc : finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) =
        finSum (fun k : Fin P.effNg => rangeSum (P.g0 k) (P.g1 k) (fun _ => (1 : Rat))) :=
      finSum_congr fun k => (heq k).symm
    rw [hc]; unfold UnifiedProb.g0 UnifiedProb.g1; exact hpart
  have hpart1 : finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) =
      T2.boxReg.M_reg := by
    have hpull : finSum (fun k : Fin P.effNg =>
        ((P.g1 k - P.g0 k : Nat) : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β)) =
        (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) *
          finSum (fun k : Fin P.effNg => ((P.g1 k - P.g0 k : Nat) : Rat)) := by
      rw [← finSum_mul_left]; exact finSum_congr fun _ => Rat.mul_comm _ _
    rw [hpull, hszSum, Rat.mul_comm]; rfl
  have heffLe : (P.effNg : Rat) ≤ (P.p : Rat) := by
    have hle : P.effNg ≤ P.p := by
      unfold UnifiedProb.effNg
      by_cases hng : (P.ng == 0) = true
      · rw [ite_eq_left hng]; exact P.hp.1
      · rw [ite_eq_right hng]; exact P.hng
    exact Rat.natCast_le_natCast.mpr hle
  have hpart2 : finSum (fun _ : Fin P.effNg =>
        (T2.R.M_w / 2) * ratSq ((P.p : Rat) * T2.R.M_β) + T2.R.M_w * ((P.p : Rat) * T2.R.M_β + 1)) ≤
      T2.M_blk_reg := by
    rw [finSum_const]; unfold Tier2DualGapRegime.M_blk_reg
    exact r_mr heffLe (r_an (r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _))
      (r_mn T2.R.hMw (r_an (r_mn r_nn T2.R.hMβ) r_nn)))
  unfold Tier2DualGapRegime.M_reg_t2
  exact r_tr h1 (r_tr h2 (hpart1 ▸ r_al hpart2))

public theorem t2_l1_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {l1Hi bj : BitVec 64} (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hl1Lo : rangeSum g0 j (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Ub : f64ValRat l1Hi ≤ rangeSum g0 j (fun c => (β c).abs) +
      ((j - g0 : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) :
    let pb := (P.p : Rat) * T2.R.M_β
    (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs ≤ pow2Z 950 ∧
    ∀ l1New : BitVec 64,
      f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) ≤ f64ValRat l1New →
      f64ValRat l1New ≤ f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) +
        4 * u64 * (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs + 4 * eta64 →
      rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ f64ValRat l1New ∧
      f64ValRat l1New ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) +
        ((j + 1 - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) := by
  intro pb
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have habsEq : f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64) = (β ⟨j, hj⟩).abs := by
    rw [f64ValRat_abs_word, hbjV]
  have hsumLe : rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ pb := by
    unfold rangeSum
    have h1 : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j + 1 then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by
        by_cases hc : g0 ≤ c.val ∧ c.val < j + 1
        · rw [ite_eq_left hc]; exact (t2_pen_coord_bd T2 hBox c).1
        · rw [ite_eq_right hc]; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have hstepEq : rangeSum g0 (j + 1) (fun c => (β c).abs) =
      rangeSum g0 j (fun c => (β c).abs) + (β ⟨j, hj⟩).abs := rangeSum_step hg0 hj _
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc 8]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 8 3 (-33) (-30) rfl rfl) (p2_le_frac (-30) 12 1 4 rfl rfl))
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le j g0) (Nat.le_of_lt hj))
  have hnnPrev : 0 ≤ rangeSum g0 j (fun c => (β c).abs) := rangeSum_nonneg fun _ _ _ =>
    rat_abs_nonneg _
  have hnnSum : 0 ≤ f64ValRat l1Hi + (β ⟨j, hj⟩).abs := r_an (r_tr hnnPrev hl1Lo) (rat_abs_nonneg _)
  have hsumExact : f64ValRat l1Hi + (β ⟨j, hj⟩).abs ≤ rangeSum g0 (j + 1) (fun c => (β c).abs) +
      ((j - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) := by
    have h1 := r_ar (c := (β ⟨j, hj⟩).abs) hl1Ub
    rwa [show rangeSum g0 j (fun c => (β c).abs) +
        ((j - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) + (β ⟨j, hj⟩).abs =
      (rangeSum g0 j (fun c => (β c).abs) + (β ⟨j, hj⟩).abs) +
        ((j - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) by ac_rfl, ← hstepEq] at h1
  have hsumUb : f64ValRat l1Hi + (β ⟨j, hj⟩).abs ≤ (3 / 2) * pb + 8 * (P.p : Rat) * eta64 := by
    have h1 := r_tr hsumExact (r_add_le hsumLe
      (r_mr hjLeP (r_an (r_mn (r_mn r_nn r_u64_nn) hpbNN) (r_mn r_nn r_eta_nn))))
    rw [Rat.mul_add (P.p : Rat), ← Rat.add_assoc,
      show (P.p : Rat) * (8 * u64 * pb) = (8 * (P.p : Rat) * u64) * pb by ac_rfl,
      show (P.p : Rat) * (8 * eta64) = 8 * (P.p : Rat) * eta64 by ac_rfl] at h1
    refine r_tr h1 (r_ar ?_)
    have h2 := r_al (c := pb) (r_mr h8pu hpbNN)
    rw [r_one_add_mul (1 / 4 : Rat) pb, r_nadd_q 1 1 4 5 rfl] at h2
    exact r_tr h2 (r_mr (r_qle 5 4 3 2 rfl) hpbNN)
  have h8pe : 8 * (P.p : Rat) * eta64 ≤ pow2Z 120 := by
    rw [Rat.mul_assoc 8]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn) (p2_nat_mul_le 8 3 (-1055) 120 rfl rfl)
  have h950 : (f64ValRat l1Hi + f64ValRat (bj &&& 0x7FFFFFFFFFFFFFFF#64)).abs ≤ pow2Z 950 := by
    rw [habsEq, rat_abs_of_nn hnnSum]
    have hA : (3 / 2) * pb ≤ pow2Z 121 :=
      r_tr (r_ml hpb120 (r_qnn 3 2 rfl))
        (r_tr (r_mr (r_qle_n 3 2 2 rfl) (Rat.le_of_lt (pow2Z_pos 120)))
          (p2_nat_mul_le 2 1 120 121 rfl rfl))
    exact r_tr hsumUb (p2_sum_le (k := 121) hA h8pe rfl rfl rfl)
  refine ⟨h950, fun l1New hGe hLe => ?_⟩
  rw [habsEq] at hGe hLe; rw [rat_abs_of_nn hnnSum] at hLe
  refine ⟨r_tr (hstepEq ▸ r_ar hl1Lo) hGe, ?_⟩
  have h4s : 4 * u64 * (f64ValRat l1Hi + (β ⟨j, hj⟩).abs) ≤ 8 * u64 * pb + 4 * eta64 := by
    have h1 := r_ml hsumUb (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64) ((3 / 2) * pb)] at h1
    have hA : 4 * u64 * ((3 / 2) * pb) ≤ 8 * u64 * pb := by
      rw [show 4 * u64 * ((3 / 2) * pb) = ((3 / 2) * 4) * (u64 * pb) by ac_rfl,
        r_qmul_n 3 2 4 6 rfl, Rat.mul_assoc 8]
      exact r_mr (r_nle 6 8 rfl) (r_mn r_u64_nn hpbNN)
    have hB : 4 * u64 * (8 * (P.p : Rat) * eta64) ≤ 4 * eta64 := by
      rw [show 4 * u64 * (8 * (P.p : Rat) * eta64) =
        (8 * (P.p : Rat) * u64) * (4 * eta64) by ac_rfl]
      exact r_scale_le (r_tr h8pu (r_qle_n 1 4 1 rfl)) (r_mn r_nn r_eta_nn)
    exact r_tr h1 (r_add_le hA hB)
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [Nat.succ_sub hg0, Nat.succ_eq_add_one, Rat.natCast_add]; rfl
  have hComb := r_tr hLe (r_add3_le hsumExact h4s Rat.le_refl)
  rw [hsub, Rat.add_mul ((j - g0 : Nat) : Rat) 1, Rat.one_mul]
  rwa [show rangeSum g0 (j + 1) (fun c => (β c).abs) +
        ((j - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) +
        (8 * u64 * pb + 4 * eta64) + 4 * eta64 =
      rangeSum g0 (j + 1) (fun c => (β c).abs) +
        (((j - g0 : Nat) : Rat) * (8 * u64 * pb + 8 * eta64) +
          (8 * u64 * pb + (4 + 4) * eta64)) by
            rw [Rat.add_mul (4 : Rat) 4]; ac_rfl,
    r_nadd 4 4 8 rfl] at hComb

public theorem t2_l2_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {l2Hi bj : BitVec 64} (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hl2Lo : rangeSum g0 j (fun c => ratSq (β c)) ≤ f64ValRat l2Hi)
    (hl2Ub : f64ValRat l2Hi ≤
      (1 + 16 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
      16 * ((j - g0 : Nat) : Rat) * eta64) :
    (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 ∧
    ∀ b2 : BitVec 64,
      f64ValRat bj * f64ValRat bj ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bj * f64ValRat bj +
        4 * u64 * (f64ValRat bj * f64ValRat bj).abs + 4 * eta64 →
      (f64ValRat l2Hi + f64ValRat b2).abs ≤ pow2Z 950 ∧
      ∀ l2New : BitVec 64,
        f64ValRat l2Hi + f64ValRat b2 ≤ f64ValRat l2New →
        f64ValRat l2New ≤ f64ValRat l2Hi + f64ValRat b2 +
          4 * u64 * (f64ValRat l2Hi + f64ValRat b2).abs + 4 * eta64 →
        rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ f64ValRat l2New ∧
        f64ValRat l2New ≤
          (1 + 16 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) +
          16 * ((j + 1 - g0 : Nat) : Rat) * eta64 := by
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  let pb2 := ratSq ((P.p : Rat) * T2.R.M_β)
  have hpb120 : (P.p : Rat) * T2.R.M_β ≤ pow2Z 120 :=
    p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have hpb2_240 : pb2 ≤ pow2Z 240 :=
    p2_mul_le (r_mn r_nn T2.R.hMβ) (r_mn r_nn T2.R.hMβ) hpb120 hpb120 rfl
  have hbjSq : ratSq (β ⟨j, hj⟩) ≤ pb2 :=
    rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn (r_mn r_nn T2.R.hMβ)]
      exact r_tr (t2_pen_coord_bd T2 hBox ⟨j, hj⟩).1 (r_le_scale hp1 T2.R.hMβ))
  have hsqEq : f64ValRat bj * f64ValRat bj = ratSq (β ⟨j, hj⟩) := by rw [hbjV]; rfl
  have hb2_950 : (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 := by
    rw [hsqEq, rat_abs_of_nn (ratSq_nonneg _)]; exact r_tr hbjSq (r_tr hpb2_240 (p2_le rfl))
  have hsumLe : rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ pb2 := by
    have h1 : rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤
        finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold rangeSum; refine finSum_le fun c => ?_
      by_cases hc : g0 ≤ c.val ∧ c.val < j + 1
      · rw [ite_eq_left hc]
        exact rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMβ]; exact (t2_pen_coord_bd T2 hBox c).1)
      · rw [ite_eq_right hc]; exact ratSq_nonneg _
    rw [finSum_const] at h1
    have h3 : pb2 = ratSq (P.p : Rat) * ratSq T2.R.M_β := by dsimp only [pb2]; unfold ratSq; ac_rfl
    rw [h3]
    exact r_tr h1 (r_mr (r_le_scale hp1 r_nn) (ratSq_nonneg _))
  have hstepEq : rangeSum g0 (j + 1) (fun c => ratSq (β c)) =
      rangeSum g0 j (fun c => ratSq (β c)) + ratSq (β ⟨j, hj⟩) := rangeSum_step hg0 hj _
  have h64pu : 64 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc 64]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 64 6 (-33) (-27) rfl rfl) (p2_le_frac (-27) 12 1 4 rfl rfl))
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le j g0) (Nat.le_of_lt hj))
  have hnnPrev : 0 ≤ rangeSum g0 j (fun c => ratSq (β c)) := rangeSum_nonneg fun _ _ _ =>
    ratSq_nonneg _
  have hnnNext : 0 ≤ rangeSum g0 (j + 1) (fun c => ratSq (β c)) := rangeSum_nonneg fun _ _ _ =>
    ratSq_nonneg _
  refine ⟨hb2_950, fun b2 hb2Ge hb2Le => ?_⟩
  rw [hsqEq] at hb2Ge hb2Le; rw [rat_abs_of_nn (ratSq_nonneg _)] at hb2Le
  have hnnSum : 0 ≤ f64ValRat l2Hi + f64ValRat b2 :=
    r_an (r_tr hnnPrev hl2Lo) (r_tr (ratSq_nonneg _) hb2Ge)
  have hku : (16 * ((j - g0 : Nat) : Rat) + 4) * u64 ≤ 1 / 4 := by
    have h1 : 16 * ((j - g0 : Nat) : Rat) + 4 ≤ 64 * (P.p : Rat) := by
      have hA := r_add_le (r_ml hjLeP (r_n0 16)) (r_ml hp1 (r_n0 4))
      rw [Rat.mul_one, ← Rat.add_mul, r_nadd 16 4 20 rfl] at hA
      exact r_tr hA (r_mr (r_nle 20 64 rfl) r_nn)
    exact r_tr (r_mr h1 r_u64_nn) h64pu
  have hcomb : f64ValRat l2Hi + f64ValRat b2 ≤
      (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) +
      (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 := by
    have h1 : (1 + 16 * ((j - g0 : Nat) : Rat) * u64) ≤
        1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 := by
      rw [Rat.add_mul]; exact r_al (r_le_add_r (r_mn r_nn r_u64_nn))
    have h2 : 1 + 4 * u64 ≤ 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 := by
      rw [Rat.add_mul]; exact r_al (r_le_add_l (r_mn (r_mn r_nn r_nn) r_u64_nn))
    have hA := r_tr hl2Ub (r_ar (r_mr h1 hnnPrev))
    have hB : f64ValRat b2 ≤ (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) * ratSq (β ⟨j, hj⟩) +
        4 * eta64 := by
      rw [r_one_add_mul] at hb2Le
      exact r_tr hb2Le (r_ar (r_mr h2 (ratSq_nonneg _)))
    have hC := r_add_le hA hB
    rwa [show (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
        16 * ((j - g0 : Nat) : Rat) * eta64 +
        ((1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) * ratSq (β ⟨j, hj⟩) + 4 * eta64) =
      (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) *
          (rangeSum g0 j (fun c => ratSq (β c)) + ratSq (β ⟨j, hj⟩)) +
        (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 by
          rw [Rat.mul_add (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64),
            Rat.add_mul (16 * ((j - g0 : Nat) : Rat)) 4 eta64]; ac_rfl, ← hstepEq] at hC
  have h20pe : (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 ≤ pow2Z 240 := by
    have h1 : 16 * ((j - g0 : Nat) : Rat) + 4 ≤ 20 * (P.p : Rat) := by
      have hA := r_add_le (r_ml hjLeP (r_n0 16)) (r_ml hp1 (r_n0 4))
      rwa [Rat.mul_one, ← Rat.add_mul, r_nadd 16 4 20 rfl] at hA
    refine r_tr (r_mr h1 r_eta_nn) ?_
    rw [Rat.mul_assoc 20]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn) (p2_nat_mul_le 20 5 (-1055) 240 rfl rfl)
  have hs950 : (f64ValRat l2Hi + f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hnnSum]
    have hA : (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) *
        rangeSum g0 (j + 1) (fun c => ratSq (β c)) ≤ pow2Z 241 := by
      have hc : 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 ≤ 2 := by
        have := r_al (c := 1) hku; rw [r_nadd_q 1 1 4 5 rfl] at this
        exact r_tr this (r_qle_n 5 4 2 rfl)
      exact r_tr (r_mr hc hnnNext)
        (r_tr (r_ml (r_tr hsumLe hpb2_240) r_nn) (p2_nat_mul_le 2 1 240 241 rfl rfl))
    exact r_tr hcomb (p2_sum_le (k := 241) hA h20pe rfl rfl rfl)
  refine ⟨hs950, fun l2New hGe hLe => ?_⟩
  rw [rat_abs_of_nn hnnSum] at hLe
  refine ⟨r_tr (hstepEq ▸ r_add_le hl2Lo hb2Ge) hGe, ?_⟩
  have h1 := r_round_hi_le hcomb hLe
  rw [Rat.mul_add (1 + 4 * u64), ← Rat.mul_assoc (1 + 4 * u64), Rat.add_assoc] at h1
  have hmulC : (1 + 4 * u64) * (1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64) ≤
      1 + 16 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    rw [Rat.add_mul (1 : Rat) (4 * u64), Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one]
    have hQ : 4 * u64 * ((16 * ((j - g0 : Nat) : Rat) + 4) * u64) ≤ 8 * u64 := by
      rw [show 4 * u64 * ((16 * ((j - g0 : Nat) : Rat) + 4) * u64) =
        (4 * ((16 * ((j - g0 : Nat) : Rat) + 4) * u64)) * u64 by ac_rfl]
      exact r_mr (r_tr (r_ml hku r_nn) (r_tr (r_le_of_eq (r_nmul_q 4 1 4 1 rfl))
        (r_nle 1 8 rfl))) r_u64_nn
    refine r_tr (r_al (r_al hQ)) ?_
    rw [show 1 + (16 * ((j - g0 : Nat) : Rat) + 4) * u64 + (4 * u64 + 8 * u64) =
      1 + (16 * ((j - g0 : Nat) : Rat) + ((4 + 4) + 8)) * u64 by
        rw [Rat.add_mul (16 * ((j - g0 : Nat) : Rat)) 4,
          Rat.add_mul (16 * ((j - g0 : Nat) : Rat)) ((4 + 4) + 8),
          Rat.add_mul (4 + 4 : Rat) 8, Rat.add_mul (4 : Rat) 4]; ac_rfl,
      r_nadd 4 4 8 rfl, r_nadd 8 8 16 rfl,
      show 16 * (((j - g0 : Nat) : Rat) + 1) * u64 =
        (16 * ((j - g0 : Nat) : Rat) + 16) * u64 by rw [Rat.mul_add 16, Rat.mul_one]]
    exact Rat.le_refl
  have hmulE : (1 + 4 * u64) * ((16 * ((j - g0 : Nat) : Rat) + 4) * eta64) + 4 * eta64 ≤
      16 * (((j - g0 : Nat) : Rat) + 1) * eta64 := by
    rw [Rat.add_mul (1 : Rat) (4 * u64), Rat.one_mul]
    have hQ : 4 * u64 * ((16 * ((j - g0 : Nat) : Rat) + 4) * eta64) ≤ 8 * eta64 := by
      rw [show 4 * u64 * ((16 * ((j - g0 : Nat) : Rat) + 4) * eta64) =
        (4 * ((16 * ((j - g0 : Nat) : Rat) + 4) * u64)) * eta64 by ac_rfl]
      exact r_mr (r_tr (r_ml hku r_nn) (r_tr (r_le_of_eq (r_nmul_q 4 1 4 1 rfl))
        (r_nle 1 8 rfl))) r_eta_nn
    refine r_tr (r_ar (r_al hQ)) ?_
    rw [show (16 * ((j - g0 : Nat) : Rat) + 4) * eta64 + 8 * eta64 + 4 * eta64 =
      (16 * ((j - g0 : Nat) : Rat) + ((4 + 8) + 4)) * eta64 by
        rw [Rat.add_mul (16 * ((j - g0 : Nat) : Rat)) 4,
          Rat.add_mul (16 * ((j - g0 : Nat) : Rat)) ((4 + 8) + 4),
          Rat.add_mul (4 + 8 : Rat) 4, Rat.add_mul (4 : Rat) 8]; ac_rfl,
      r_nadd 4 8 12 rfl, r_nadd 12 4 16 rfl,
      show 16 * (((j - g0 : Nat) : Rat) + 1) * eta64 =
        (16 * ((j - g0 : Nat) : Rat) + 16) * eta64 by rw [Rat.mul_add 16, Rat.mul_one]]
    exact Rat.le_refl
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [Nat.succ_sub hg0, Nat.succ_eq_add_one, Rat.natCast_add]; rfl
  rw [hsub]; exact r_tr h1 (r_add_le (r_mr hmulC hnnNext) hmulE)

public theorem t2_reg_err_small {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    let Eblk : Rat := 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
      128 * (T2.R.M_w + T2.R.M_β + 1) * eta64
    let Ecoord : Rat := 48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64
    0 ≤ Eblk ∧ 0 ≤ Ecoord ∧
    (P.p : Rat) * Ecoord + (P.p : Rat) * Eblk ≤
      (1 / 2) * (T2.M_reg_t2 + 1) := by
  intro Eblk Ecoord
  have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1NN : 0 ≤ T2.M_reg_t2 + 1 := r_an hMreg0 r_nn
  have hp1NN : 0 ≤ (P.p : Rat) + 1 := r_an r_nn r_nn
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hEb0 : 0 ≤ Eblk := r_an (r_mn (r_mn (r_mn r_nn hp1NN) r_u64_nn) hMreg1NN)
    (r_mn (r_mn r_nn (r_an (r_an T2.R.hMw T2.R.hMβ) r_nn)) r_eta_nn)
  have hEc0 : 0 ≤ Ecoord := r_an (r_mn (r_mn r_nn r_u64_nn) hMreg1NN)
    (r_mn (r_mn r_nn (r_an T2.R.hMρ r_nn)) r_eta_nn)
  refine ⟨hEb0, hEc0, ?_⟩
  have hp1 : (P.p : Rat) + 1 ≤ pow2Z 21 := p2_sum1 20 hp20 (p2_one_le (b := 20) rfl) rfl rfl
  have h256p2u : 256 * (P.p : Rat) * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
    have h1 : (P.p : Rat) * ((P.p : Rat) + 1) * u64 ≤ pow2Z (-12) :=
      p2_mul_le (r_mn r_nn hp1NN) r_u64_nn (p2_mul_le (c := 41) r_nn hp1NN hp20 hp1 rfl)
        u64_le_pow2Z_z rfl
    rw [show 256 * (P.p : Rat) * ((P.p : Rat) + 1) * u64 =
      256 * ((P.p : Rat) * ((P.p : Rat) + 1) * u64) by ac_rfl]
    exact r_tr (r_ml h1 r_nn) (r_tr (p2_nat_mul_le 256 8 (-12) (-4) rfl rfl)
      (p2_le_frac (-4) 2 1 4 rfl rfl))
  have h176 : (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1)) * u64 ≤ 1 / 4 := by
    have h1 : 48 * (P.p : Rat) ≤ 128 * (P.p : Rat) * ((P.p : Rat) + 1) := by
      have hA : 48 * (P.p : Rat) ≤ 128 * (P.p : Rat) := r_mr (r_nle 48 128 rfl) r_nn
      rw [Rat.mul_comm (128 * (P.p : Rat))]
      exact r_tr hA (r_le_scale (r_le_add_l r_nn) (r_mn r_nn r_nn))
    have h2 := r_ar (c := 128 * (P.p : Rat) * ((P.p : Rat) + 1)) h1
    rw [show 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) =
        (128 + 128) * (P.p : Rat) * ((P.p : Rat) + 1) by rw [Rat.add_mul, Rat.add_mul],
      r_nadd 128 128 256 rfl] at h2
    exact r_tr (r_mr h2 r_u64_nn) h256p2u
  have hetaBd : (P.p : Rat) * (32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1)) * eta64 ≤
      1 / 4 := by
    have hM : T2.R.M_ρ + T2.R.M_w + T2.R.M_β + 2 ≤ pow2Z 103 := by
      have h2 : (2 : Rat) ≤ pow2Z 100 := by
        rw [show (2 : Rat) = pow2Z ((1 : Nat) : Int) by rw [pow2Z_nat_eq 1]; rfl]
        exact p2_le rfl
      rw [Rat.add_assoc (T2.R.M_ρ + T2.R.M_w)]
      exact p2_sum_le (k := 101)
        (p2_sum1 100 T2.R.hNoOverflow.2.2.2.2.1 T2.R.hNoOverflow.2.2.2.2.2.1 rfl rfl)
        (p2_sum1 100 T2.R.hNoOverflow.2.2.1 h2 rfl rfl) rfl rfl rfl
    have h128 : 32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) ≤ pow2Z 110 := by
      have h1 : 32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) ≤
          128 * (T2.R.M_ρ + T2.R.M_w + T2.R.M_β + 2) := by
        rw [show 128 * (T2.R.M_ρ + T2.R.M_w + T2.R.M_β + 2) =
          128 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1) by
            rw [← r_nadd 1 1 2 rfl, Rat.mul_add 128, Rat.mul_add 128, Rat.mul_add 128,
              Rat.mul_add 128, Rat.mul_add 128, Rat.mul_add 128, Rat.mul_add 128]; ac_rfl]
        exact r_ar (r_mr (r_nle 32 128 rfl) (r_an T2.R.hMρ r_nn))
      exact r_tr h1 (r_tr (r_ml hM r_nn) (p2_nat_mul_le 128 7 103 110 rfl rfl))
    have hfe : (P.p : Rat) * (32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1)) * eta64 ≤
        pow2Z (-945) :=
      p2_mul_le (r_mn r_nn (r_an (r_mn r_nn (r_an T2.R.hMρ r_nn))
        (r_mn r_nn (r_an (r_an T2.R.hMw T2.R.hMβ) r_nn)))) r_eta_nn
        (p2_mul_le (c := 130) r_nn (r_an (r_mn r_nn (r_an T2.R.hMρ r_nn))
          (r_mn r_nn (r_an (r_an T2.R.hMw T2.R.hMβ) r_nn))) hp20 h128 rfl) eta64_le_pow2Z_z rfl
    exact r_tr hfe (p2_le_frac (-945) 12 1 4 rfl rfl)
  dsimp only [Eblk, Ecoord]
  rw [show (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
      (P.p : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) =
    (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1)) * u64 * (T2.M_reg_t2 + 1) +
      (P.p : Rat) * (32 * (T2.R.M_ρ + 1) + 128 * (T2.R.M_w + T2.R.M_β + 1)) * eta64 by
        rw [Rat.mul_add (P.p : Rat), Rat.mul_add (P.p : Rat),
          Rat.add_mul (48 * (P.p : Rat)), Rat.add_mul (48 * (P.p : Rat) * u64),
          Rat.mul_add (P.p : Rat), Rat.add_mul ((P.p : Rat) * (32 * (T2.R.M_ρ + 1)))]; ac_rfl]
  have h1 := r_add_le (r_mr h176 hMreg1NN) (r_tr hetaBd (by
    have := r_le_scale (r_le_add_l hMreg0) (r_qnn 1 4 rfl); rwa [Rat.mul_comm] at this))
  rwa [← Rat.add_mul, show (1 / 4 : Rat) + 1 / 4 = 1 / 2 by
    exact r_eq_of_le_le (by
      rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, r_nadd 1 1 2 rfl, ← Rat.div_def]
      exact r_qle 2 4 1 2 rfl) (by
      rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, r_nadd 1 1 2 rfl, ← Rat.div_def]
      exact r_qle 1 2 2 4 rfl)] at h1

private theorem t2_blk_reg_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {regC term : BitVec 64} {blk : Rat}
    (hregNN : 0 ≤ f64ValRat regC)
    (hregUb : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hblkNN : 0 ≤ blk) (hblkLeMreg : blk ≤ T2.M_reg_t2)
    (htermGe : blk ≤ f64ValRat term)
    (htermUb : f64ValRat term ≤ blk + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
      16 * (T2.R.M_w + 1) * eta64) :
    (f64ValRat regC + f64ValRat term).abs ≤ pow2Z 950 ∧
    ∀ regAfter : BitVec 64,
      f64ValRat regC + f64ValRat term ≤ f64ValRat regAfter →
      f64ValRat regAfter ≤ f64ValRat regC + f64ValRat term +
        4 * u64 * (f64ValRat regC + f64ValRat term).abs + 4 * eta64 →
      f64ValRat regC + blk ≤ f64ValRat regAfter ∧
      f64ValRat regAfter ≤ f64ValRat regC + blk +
        128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1NN : 0 ≤ T2.M_reg_t2 + 1 := r_an hMreg0 r_nn
  have hp1NN : 0 ≤ (P.p : Rat) + 1 := r_an r_nn r_nn
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hsmall := t2_reg_err_small T2
  have htermLe : f64ValRat term ≤ blk + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have h1 : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 ≤
        128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have hA : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) ≤
          128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
        rw [show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
            64 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by ac_rfl,
          show 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
            128 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
        exact r_mr (r_nle 64 128 rfl) (r_mn (r_mn hp1NN r_u64_nn) hMreg1NN)
      have hB : 16 * (T2.R.M_w + 1) * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
        have hW : T2.R.M_w + 1 ≤ T2.R.M_w + T2.R.M_β + 1 := by
          rw [show T2.R.M_w + T2.R.M_β + 1 = (T2.R.M_w + 1) + T2.R.M_β by ac_rfl]
          exact r_le_add_r T2.R.hMβ
        exact r_mr (rat_mul_le_mul_nn r_nn (r_an T2.R.hMw r_nn) (r_nle 16 128 rfl) hW) r_eta_nn
      exact r_add_le hA hB
    have h2 : 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 ≤ (1 / 2) * (T2.M_reg_t2 + 1) :=
      r_tr (r_le_scale hp1 hsmall.1) (r_tr (r_le_add_l (r_mn r_nn hsmall.2.1)) hsmall.2.2)
    rw [Rat.add_assoc blk] at htermUb
    exact r_tr htermUb (r_al (r_tr h1 h2))
  have hsumNN : 0 ≤ f64ValRat regC + f64ValRat term := r_an hregNN (r_tr hblkNN htermGe)
  have hsumUb : f64ValRat regC + f64ValRat term ≤ 3 * (T2.M_reg_t2 + 1) := by
    have h1 := r_add_le hregUb (r_tr htermLe (r_ar (r_tr hblkLeMreg (r_le_add_r (r_n0 1)))))
    rwa [show (3 / 2) * (T2.M_reg_t2 + 1) + (T2.M_reg_t2 + 1 + (1 / 2) * (T2.M_reg_t2 + 1)) =
        ((3 / 2 + 1 / 2) + 1) * (T2.M_reg_t2 + 1) by
          rw [Rat.add_mul (3 / 2 + 1 / 2 : Rat) 1, Rat.one_mul, Rat.add_mul (3 / 2 : Rat) (1 / 2)];
          ac_rfl,
      show (3 / 2 : Rat) + 1 / 2 = 2 by
        rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, r_nadd 3 1 4 rfl, ← Rat.div_def,
          r_qeq_n 4 2 2 rfl],
      r_nadd 2 1 3 rfl] at h1
  have hsum950 : (f64ValRat regC + f64ValRat term).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have hM1 : T2.M_reg_t2 + 1 ≤ pow2Z 364 :=
      p2_sum1 363 hMreg363 (p2_one_le (b := 363) rfl) rfl rfl
    exact r_tr hsumUb (r_tr (r_ml hM1 r_nn) (p2_nat_mul_le 3 2 364 950 rfl rfl))
  refine ⟨hsum950, fun regAfter hGe hLe => ⟨r_tr (r_al htermGe) hGe, ?_⟩⟩
  rw [rat_abs_of_nn hsumNN] at hLe
  have h4s : 4 * u64 * (f64ValRat regC + f64ValRat term) ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h1 := r_ml hsumUb (r_mn (r_n0 4) r_u64_nn)
    rw [show 4 * u64 * (3 * (T2.M_reg_t2 + 1)) = (4 * 3) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl,
      r_nmul 4 3 12 rfl] at h1
    rw [show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
      (64 * ((P.p : Rat) + 1)) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
    have h12 : (12 : Rat) ≤ 64 * ((P.p : Rat) + 1) :=
      r_tr (r_nle 12 64 rfl) (by
        have := r_le_scale (r_le_add_l (a := (P.p : Rat)) r_nn) (r_n0 64)
        rwa [Rat.mul_comm] at this)
    exact r_tr h1 (r_mr h12 (r_mn r_u64_nn hMreg1NN))
  have hetaM : 16 * (T2.R.M_w + 1) * eta64 + 4 * eta64 ≤
      128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
    have hW : T2.R.M_w + 1 ≤ T2.R.M_w + T2.R.M_β + 1 := by
      rw [show T2.R.M_w + T2.R.M_β + 1 = (T2.R.M_w + 1) + T2.R.M_β by ac_rfl]
      exact r_le_add_r T2.R.hMβ
    have h4 : 4 * eta64 ≤ 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      rw [show 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        (T2.R.M_w + T2.R.M_β + 1) * (4 * eta64) by ac_rfl]
      exact r_le_scale (r_le_add_l (r_an T2.R.hMw T2.R.hMβ)) (r_mn r_nn r_eta_nn)
    have h1 := r_add_le (r_mr (r_ml hW (r_n0 16)) r_eta_nn) h4
    rw [show 16 * (T2.R.M_w + T2.R.M_β + 1) * eta64 + 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        (16 + 4) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) by rw [Rat.add_mul (16 : Rat) 4]; ac_rfl,
      r_nadd 16 4 20 rfl] at h1
    rw [Rat.mul_assoc 128]
    exact r_tr h1 (r_mr (r_nle 20 128 rfl) (r_mn (r_an (r_an T2.R.hMw T2.R.hMβ) r_nn) r_eta_nn))
  have hComb := r_tr hLe (r_add3_le (r_al htermUb) h4s Rat.le_refl)
  refine r_tr hComb ?_
  rw [show f64ValRat regC +
      (blk + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64) +
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 4 * eta64 =
    f64ValRat regC + blk +
      (64 + 64) * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) +
      (16 * (T2.R.M_w + 1) * eta64 + 4 * eta64) by
        rw [Rat.add_mul (64 : Rat) 64]; ac_rfl,
    r_nadd 64 64 128 rfl,
    show 128 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) =
      128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) by ac_rfl]
  exact r_al hetaM

public theorem t2_elitist_blk_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg)
    (_hkind : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {gwBit l1Hi regC : BitVec 64}
    (hgwV : f64ValRat gwBit = P.gWeight gF)
    (hregNN : 0 ≤ f64ValRat regC)
    (hregUb : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hl1Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ f64ValRat l1Hi)
    (hl1Ub : f64ValRat l1Hi ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (8 * u64 * ((P.p : Rat) * T2.R.M_β) + 8 * eta64)) :
    let L1 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)
    let blk := (P.gWeight gF / 2) * ratSq L1
    (f64ValRat l1Hi * f64ValRat l1Hi).abs ≤ pow2Z 950 ∧
    ∀ l1Sq : BitVec 64,
      f64ValRat l1Hi * f64ValRat l1Hi ≤ f64ValRat l1Sq →
      f64ValRat l1Sq ≤ f64ValRat l1Hi * f64ValRat l1Hi +
        4 * u64 * (f64ValRat l1Hi * f64ValRat l1Hi).abs + 4 * eta64 →
      (f64ValRat gwBit * f64ValRat l1Sq).abs ≤ pow2Z 950 ∧
      ∀ gwL1 : BitVec 64,
        f64ValRat gwBit * f64ValRat l1Sq ≤ f64ValRat gwL1 →
        f64ValRat gwL1 ≤ f64ValRat gwBit * f64ValRat l1Sq +
          4 * u64 * (f64ValRat gwBit * f64ValRat l1Sq).abs + 4 * eta64 →
        ((1 / 2 : Rat) * f64ValRat gwL1).abs ≤ pow2Z 950 ∧
        ∀ halfGw : BitVec 64,
          (1 / 2 : Rat) * f64ValRat gwL1 ≤ f64ValRat halfGw →
          f64ValRat halfGw ≤ (1 / 2 : Rat) * f64ValRat gwL1 +
            4 * u64 * ((1 / 2 : Rat) * f64ValRat gwL1).abs + 4 * eta64 →
          (f64ValRat regC + f64ValRat halfGw).abs ≤ pow2Z 950 ∧
          ∀ regAfter : BitVec 64,
            f64ValRat regC + f64ValRat halfGw ≤ f64ValRat regAfter →
            f64ValRat regAfter ≤ f64ValRat regC + f64ValRat halfGw +
              4 * u64 * (f64ValRat regC + f64ValRat halfGw).abs + 4 * eta64 →
            f64ValRat regC + blk ≤ f64ValRat regAfter ∧
            f64ValRat regAfter ≤ f64ValRat regC + blk +
              128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
              128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
  intro L1 blk
  have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1NN : 0 ≤ T2.M_reg_t2 + 1 := r_an hMreg0 r_nn
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hL1nn : 0 ≤ L1 := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
  have hl1NN : 0 ≤ f64ValRat l1Hi := r_tr hL1nn hl1Lo
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hL1ub : L1 ≤ pb := by
    dsimp only [L1]; unfold rangeSum
    have h1 : finSum (fun c : Fin P.p =>
      if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by
        by_cases hc : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
        · rw [ite_eq_left hc]; exact (t2_pen_coord_bd T2 hBox c).1
        · rw [ite_eq_right hc]; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 / 8 := by
    rw [Rat.mul_assoc 8]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 8 3 (-33) (-30) rfl rfl) (p2_le_frac (-30) 12 1 8 rfl rfl))
  have hMreg_ge_blk : (T2.R.M_w / 2) * ratSq pb + T2.R.M_w * (pb + 1) ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 Tier2DualGapRegime.M_blk_reg
    exact r_tr (r_le_scale hp1 (r_an (r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _))
      (r_mn T2.R.hMw (r_an hpbNN r_nn)))) (r_le_add_l T2.boxReg.M_reg_nonneg)
  have hgwHalfPb2 : (P.gWeight gF / 2) * ratSq pb ≤ T2.M_reg_t2 :=
    r_tr (r_mr (r_div2_le hgwUb) (ratSq_nonneg _))
      (r_tr (r_le_add_r (r_mn T2.R.hMw (r_an hpbNN r_nn))) hMreg_ge_blk)
  have hgwPb : P.gWeight gF * pb ≤ T2.M_reg_t2 :=
    r_tr (rat_mul_le_mul_nn hgwNN hpbNN hgwUb (r_le_add_r r_nn))
      (r_tr (r_le_add_l (r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _))) hMreg_ge_blk)
  have hblkNN : 0 ≤ blk := r_mn (r_div2_nn hgwNN) (ratSq_nonneg _)
  have hblkLeMreg : blk ≤ T2.M_reg_t2 := by
    have hsq : ratSq L1 ≤ ratSq pb :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hL1nn, rat_abs_of_nn hpbNN]; exact hL1ub)
    exact r_tr (r_ml hsq (r_div2_nn hgwNN)) hgwHalfPb2
  let δl1 := (P.p : Rat) * (8 * u64 * pb + 8 * eta64)
  have hδl1NN : 0 ≤ δl1 := r_mn r_nn (r_an (r_mn (r_mn r_nn r_u64_nn) hpbNN) (r_mn r_nn r_eta_nn))
  have hl1Diff : f64ValRat l1Hi ≤ L1 + δl1 :=
    r_tr hl1Ub (r_al (r_mr hszLeP (r_an (r_mn (r_mn r_nn r_u64_nn) hpbNN) (r_mn r_nn r_eta_nn))))
  have h8pe : 8 * (P.p : Rat) * eta64 ≤ 1 := by
    rw [Rat.mul_assoc 8]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 8 3 (-1055) 0 rfl rfl) (p2_le_one rfl))
  have hδl1Ub : δl1 ≤ (1 / 8) * pb + 1 := by
    dsimp only [δl1]; rw [Rat.mul_add (P.p : Rat),
      show (P.p : Rat) * (8 * u64 * pb) = (8 * (P.p : Rat) * u64) * pb by ac_rfl,
      show (P.p : Rat) * (8 * eta64) = 8 * (P.p : Rat) * eta64 by ac_rfl]
    exact r_add_le (r_mr h8pu hpbNN) h8pe
  have hl1Le122 : f64ValRat l1Hi ≤ pow2Z 122 := by
    have h1 : f64ValRat l1Hi ≤ 2 * pb + 1 := by
      have hA := r_tr hl1Diff (r_add_le hL1ub hδl1Ub)
      rw [← Rat.add_assoc] at hA
      refine r_tr hA (r_ar ?_)
      rw [r_one_add_mul, r_nadd_q 1 1 8 9 rfl]
      exact r_mr (r_qle_n 9 8 2 rfl) hpbNN
    exact r_tr h1 (p2_sum_le (k := 121)
      (r_tr (r_ml hpb120 r_nn) (p2_nat_mul_le 2 1 120 121 rfl rfl))
      (p2_one_le (b := 121) rfl) rfl rfl rfl)
  have hl1Sq244 : f64ValRat l1Hi * f64ValRat l1Hi ≤ pow2Z 244 :=
    p2_mul_le hl1NN hl1NN hl1Le122 hl1Le122 rfl
  have hl1Sq950 : (f64ValRat l1Hi * f64ValRat l1Hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (r_mn hl1NN hl1NN)]; exact r_tr hl1Sq244 (p2_le rfl)
  have hTinyEta : 12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 ≤ u64 := by
    have h1 : T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 ≤ pow2Z (-834) :=
      p2_mul_le (r_mn (r_mn T2.R.hMw (r_an hpbNN r_nn)) r_nn) r_eta_nn
        (p2_mul_le (c := 241) (r_mn T2.R.hMw (r_an hpbNN r_nn)) r_nn
          (p2_mul_le (c := 221) T2.R.hMw (r_an hpbNN r_nn) T2.R.hNoOverflow.2.2.2.2.2.1
            (p2_sum1 120 hpb120 (p2_one_le (b := 120) rfl) rfl rfl) rfl) hp20 rfl)
        eta64_le_pow2Z_z rfl
    rw [show 12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 =
      12 * (T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64) by ac_rfl]
    exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 12 4 (-834) (-53) rfl rfl)
  have hgwHalfDiff : (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) ≤
      blk + 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have hsq1 : f64ValRat l1Hi * f64ValRat l1Hi ≤ ratSq L1 + (3 * pb + 1) * δl1 := by
      have h1 : f64ValRat l1Hi * f64ValRat l1Hi ≤ ratSq (L1 + δl1) :=
        rat_mul_le_mul_nn hl1NN hl1NN hl1Diff hl1Diff
      have hexp : ratSq (L1 + δl1) = ratSq L1 + (2 * L1 + δl1) * δl1 := by
        unfold ratSq; rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, r_two_mul, Rat.add_mul,
          Rat.add_mul]; ac_rfl
      rw [hexp] at h1
      have hfac : 2 * L1 + δl1 ≤ 3 * pb + 1 := by
        have h2 := r_add_le (r_ml hL1ub (r_n0 2)) hδl1Ub
        rw [← Rat.add_assoc, ← Rat.add_mul, r_nadd_q 2 1 8 17 rfl] at h2
        exact r_tr h2 (r_ar (r_mr (r_qle_n 17 8 3 rfl) hpbNN))
      exact r_tr h1 (r_al (r_mr hfac hδl1NN))
    have hdist : (3 * pb + 1) * δl1 =
        24 * (P.p : Rat) * u64 * ratSq pb + 8 * (P.p : Rat) * u64 * pb +
        8 * (3 * pb + 1) * (P.p : Rat) * eta64 := by
      dsimp only [δl1]; unfold ratSq
      rw [Rat.mul_add (P.p : Rat), Rat.mul_add (3 * pb + 1), Rat.add_mul (3 * pb) 1,
        Rat.one_mul, show 3 * pb * ((P.p : Rat) * (8 * u64 * pb)) =
          (3 * 8) * (P.p : Rat) * u64 * (pb * pb) by ac_rfl, r_nmul 3 8 24 rfl]
      ac_rfl
    rw [hdist] at hsq1
    have hm1 := r_ml hsq1 (r_div2_nn hgwNN)
    rw [Rat.mul_add (P.gWeight gF / 2), Rat.mul_add (P.gWeight gF / 2),
      Rat.mul_add (P.gWeight gF / 2)] at hm1
    have htA : (P.gWeight gF / 2) * (24 * (P.p : Rat) * u64 * ratSq pb) ≤
        24 * (P.p : Rat) * u64 * (T2.M_reg_t2 + 1) := by
      rw [show (P.gWeight gF / 2) * (24 * (P.p : Rat) * u64 * ratSq pb) =
        (24 * (P.p : Rat) * u64) * ((P.gWeight gF / 2) * ratSq pb) by ac_rfl]
      exact r_ml (r_tr hgwHalfPb2 (r_le_add_r r_nn)) (r_mn (r_mn r_nn r_nn) r_u64_nn)
    have htB : (P.gWeight gF / 2) * (8 * (P.p : Rat) * u64 * pb) ≤
        4 * (P.p : Rat) * u64 * (T2.M_reg_t2 + 1) := by
      rw [show (P.gWeight gF / 2) * (8 * (P.p : Rat) * u64 * pb) =
          (((1 / 2) * 8) * (P.p : Rat) * u64) * (P.gWeight gF * pb) by
            rw [← r_half_mul_eq]; ac_rfl, r_qmul_n 1 2 8 4 rfl]
      exact r_ml (r_tr hgwPb (r_le_add_r r_nn)) (r_mn (r_mn r_nn r_nn) r_u64_nn)
    have htC : (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) ≤
        u64 * (T2.M_reg_t2 + 1) := by
      have h3 : 3 * pb + 1 ≤ 3 * (pb + 1) := by
        rw [Rat.mul_add 3, Rat.mul_one]; exact r_al (r_nle 1 3 rfl)
      have h1 : (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) ≤
          12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 := by
        rw [show (P.gWeight gF / 2) * (8 * (3 * pb + 1) * (P.p : Rat) * eta64) =
            ((1 / 2 * 8) * (P.gWeight gF * (3 * pb + 1))) * ((P.p : Rat) * eta64) by
              rw [← r_half_mul_eq]; ac_rfl, r_qmul_n 1 2 8 4 rfl,
          show 12 * T2.R.M_w * (pb + 1) * (P.p : Rat) * eta64 =
            ((4 * 3) * (T2.R.M_w * (pb + 1))) * ((P.p : Rat) * eta64) by
              rw [r_nmul 4 3 12 rfl]; ac_rfl]
        have hM := rat_mul_le_mul_nn hgwNN (r_an (r_mn r_nn hpbNN) r_nn) hgwUb h3
        rw [show T2.R.M_w * (3 * (pb + 1)) = 3 * (T2.R.M_w * (pb + 1)) by ac_rfl] at hM
        exact r_mr (by
          have := r_ml hM (r_n0 4); rwa [← Rat.mul_assoc 4 3] at this) (r_mn r_nn r_eta_nn)
      exact r_tr (r_tr h1 hTinyEta) (by
        have := r_le_scale (r_le_add_l hMreg0) r_u64_nn; rwa [Rat.mul_comm] at this)
    refine r_tr (r_tr hm1 (r_al (r_add3_le htA htB htC))) ?_
    rw [show blk + (24 * (P.p : Rat) * u64 * (T2.M_reg_t2 + 1) +
        4 * (P.p : Rat) * u64 * (T2.M_reg_t2 + 1) + u64 * (T2.M_reg_t2 + 1)) =
      blk + ((24 + 4) * ((P.p : Rat) * (u64 * (T2.M_reg_t2 + 1))) +
        1 * (u64 * (T2.M_reg_t2 + 1))) by
          rw [Rat.add_mul (24 : Rat) 4, Rat.one_mul]; ac_rfl,
      r_nadd 24 4 28 rfl,
      show 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
        40 * ((P.p : Rat) * (u64 * (T2.M_reg_t2 + 1))) + 40 * (u64 * (T2.M_reg_t2 + 1)) by
          rw [Rat.mul_add 40, Rat.mul_one, Rat.add_mul (40 * (P.p : Rat)),
            Rat.add_mul (40 * (P.p : Rat) * u64)]; ac_rfl]
    exact r_al (r_add_le (r_mr (r_nle 28 40 rfl) (r_mn r_nn (r_mn r_u64_nn hMreg1NN)))
      (r_mr (r_nle 1 40 rfl) (r_mn r_u64_nn hMreg1NN)))
  refine ⟨hl1Sq950, fun l1Sq hl1SqGe hl1SqLe => ?_⟩
  rw [rat_abs_of_nn (r_mn hl1NN hl1NN)] at hl1SqLe
  have hl1SqNN : 0 ≤ f64ValRat l1Sq := r_tr (r_mn hl1NN hl1NN) hl1SqGe
  have hl1Sq246 : f64ValRat l1Sq ≤ pow2Z 246 := r_round_hi_p2 rfl rfl hl1Sq244 hl1SqLe
  have hgwL1_346 : P.gWeight gF * f64ValRat l1Sq ≤ pow2Z 346 :=
    p2_mul_le hgwNN hl1SqNN (r_tr hgwUb T2.R.hNoOverflow.2.2.2.2.2.1) hl1Sq246 rfl
  have hgwL1_950 : (f64ValRat gwBit * f64ValRat l1Sq).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (r_mn hgwNN hl1SqNN)]; exact r_tr hgwL1_346 (p2_le rfl)
  refine ⟨hgwL1_950, fun gwL1 hgwL1Ge hgwL1Le => ?_⟩
  rw [hgwV] at hgwL1Ge hgwL1Le; rw [rat_abs_of_nn (r_mn hgwNN hl1SqNN)] at hgwL1Le
  have hgwL1NN : 0 ≤ f64ValRat gwL1 := r_tr (r_mn hgwNN hl1SqNN) hgwL1Ge
  have hgwL1_348 : f64ValRat gwL1 ≤ pow2Z 348 := r_round_hi_p2 rfl rfl hgwL1_346 hgwL1Le
  have hhalf950 : ((1 / 2 : Rat) * f64ValRat gwL1).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (r_mn (r_qnn 1 2 rfl) hgwL1NN)]
    exact r_tr (r_scale_le (r_qle_n 1 2 1 rfl) hgwL1NN) (r_tr hgwL1_348 (p2_le rfl))
  refine ⟨hhalf950, fun halfGw hhalfGe hhalfLe => ?_⟩
  rw [rat_abs_of_nn (r_mn (r_qnn 1 2 rfl) hgwL1NN)] at hhalfLe
  have hge1 : blk ≤ f64ValRat halfGw := by
    have h1 := r_tr (r_ml (r_tr (rat_mul_le_mul_nn hL1nn hL1nn hl1Lo hl1Lo) hl1SqGe) hgwNN) hgwL1Ge
    have h2 := r_tr (r_ml h1 (r_qnn 1 2 rfl)) hhalfGe
    rwa [show (1 / 2 : Rat) * (P.gWeight gF * (L1 * L1)) = blk by
      dsimp only [blk]; unfold ratSq; rw [← r_half_mul_eq (P.gWeight gF)]; ac_rfl] at h2
  have hhalfUb : f64ValRat halfGw ≤
      blk + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 := by
    have h1 : (P.gWeight gF / 2) * f64ValRat l1Sq ≤
        (1 + 4 * u64) * ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) +
        2 * T2.R.M_w * eta64 := by
      have hA := r_ml (r_round_hi_le Rat.le_refl hl1SqLe) (r_div2_nn hgwNN)
      rw [Rat.mul_add (P.gWeight gF / 2),
        show P.gWeight gF / 2 * ((1 + 4 * u64) * (f64ValRat l1Hi * f64ValRat l1Hi)) =
          (1 + 4 * u64) * ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) by ac_rfl] at hA
      refine r_tr hA (r_al ?_)
      rw [show P.gWeight gF / 2 * (4 * eta64) = ((1 / 2 * 4) * P.gWeight gF) * eta64 by
          rw [← r_half_mul_eq]; ac_rfl, r_qmul_n 1 2 4 2 rfl]
      exact r_mr (r_ml hgwUb (r_n0 2)) r_eta_nn
    have h2 : (1 / 2 : Rat) * f64ValRat gwL1 ≤
        (1 + 4 * u64) * ((P.gWeight gF / 2) * f64ValRat l1Sq) + 2 * eta64 := by
      have hA := r_ml (r_round_hi_le Rat.le_refl hgwL1Le) (r_qnn 1 2 rfl)
      rwa [Rat.mul_add (1 / 2 : Rat),
        show (1 / 2 : Rat) * ((1 + 4 * u64) * (P.gWeight gF * f64ValRat l1Sq)) =
          (1 + 4 * u64) * ((P.gWeight gF / 2) * f64ValRat l1Sq) by
            rw [← r_half_mul_eq (P.gWeight gF)]; ac_rfl,
        ← Rat.mul_assoc (1 / 2 : Rat) 4, r_qmul_n 1 2 4 2 rfl] at hA
    have h3 := r_round_hi_le (r_tr h2 (r_ar (r_ml h1 r_one_add_4u64_nn))) hhalfLe
    have h123 : (1 + 4 * u64) * (1 + 4 * u64) * (1 + 4 * u64) ≤ 1 + 16 * u64 := by
      have h12 : (1 + 4 * u64) * (1 + 4 * u64) ≤ 1 + 9 * u64 := by
        rw [Rat.add_mul (1 : Rat) (4 * u64), Rat.one_mul, Rat.mul_add (4 * u64), Rat.mul_one]
        have h16 : 4 * u64 * (4 * u64) ≤ u64 := by
          rw [show 4 * u64 * (4 * u64) = ((4 * 4) * u64) * u64 by ac_rfl, r_nmul 4 4 16 rfl]
          exact r_scale_le (r_tr (r_u64_le_frac 16 4 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)) r_u64_nn
        refine r_tr (r_al (r_al h16)) ?_
        rw [show 1 + 4 * u64 + (4 * u64 + u64) = 1 + ((4 + 4) + 1) * u64 by
            rw [Rat.add_mul (4 + 4 : Rat) 1, Rat.one_mul, Rat.add_mul (4 : Rat) 4]; ac_rfl,
          r_nadd 4 4 8 rfl, r_nadd 8 1 9 rfl]
        exact Rat.le_refl
      have hA := r_mr h12 r_one_add_4u64_nn
      rw [Rat.mul_add (1 + 9 * u64), Rat.mul_one,
        Rat.add_mul (1 : Rat) (9 * u64), Rat.one_mul] at hA
      have h36 : 9 * u64 * (4 * u64) ≤ 3 * u64 := by
        rw [show 9 * u64 * (4 * u64) = ((9 * 4) * u64) * u64 by ac_rfl, r_nmul 9 4 36 rfl]
        exact r_mr (r_tr (r_u64_le_frac 36 6 1 1 rfl rfl rfl) (r_qle_n 1 1 3 rfl)) r_u64_nn
      refine r_tr (r_tr hA (r_al (r_al h36))) ?_
      rw [show 1 + 9 * u64 + (4 * u64 + 3 * u64) = 1 + ((9 + 4) + 3) * u64 by
          rw [Rat.add_mul (9 + 4 : Rat) 3, Rat.add_mul (9 : Rat) 4]; ac_rfl,
        r_nadd 9 4 13 rfl, r_nadd 13 3 16 rfl]
      exact Rat.le_refl
    have hbaseM : (P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi) ≤
        (5 / 4) * (T2.M_reg_t2 + 1) := by
      have h40 : 40 * (((P.p : Rat) + 1) * u64) ≤ 1 / 4 :=
        r_tr (r_ml (r_dim1_u64 P.hp.2) r_nn)
          (r_tr (p2_nat_mul_le 40 6 (-32) (-26) rfl rfl) (p2_le_frac (-26) 12 1 4 rfl rfl))
      have hA := r_tr hgwHalfDiff (r_add_le (r_tr hblkLeMreg (r_le_add_r (r_n0 1)))
        (by rw [show 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
          (40 * (((P.p : Rat) + 1) * u64)) * (T2.M_reg_t2 + 1) by ac_rfl]
            exact r_mr h40 hMreg1NN))
      rwa [r_one_add_mul, r_nadd_q 1 1 4 5 rfl] at hA
    have hT1 : (1 + 4 * u64) * (1 + 4 * u64) * (1 + 4 * u64) *
        ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) ≤
        blk + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
      have hA := r_mr h123 (r_mn (r_div2_nn hgwNN) (r_mn hl1NN hl1NN))
      rw [Rat.add_mul (1 : Rat) (16 * u64), Rat.one_mul] at hA
      have hB : 16 * u64 * ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) ≤
          24 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
        have hB1 := r_ml hbaseM (r_mn (r_n0 16) r_u64_nn)
        rw [show 16 * u64 * ((5 / 4) * (T2.M_reg_t2 + 1)) =
          ((5 / 4) * 16) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl, r_qmul_n 5 4 16 20 rfl] at hB1
        rw [show 24 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
          (24 * ((P.p : Rat) + 1)) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
        exact r_tr hB1 (r_mr (r_tr (r_nle 20 24 rfl) (by
          have := r_le_scale (r_le_add_l (a := (P.p : Rat)) r_nn) (r_n0 24)
          rwa [Rat.mul_comm] at this)) (r_mn r_u64_nn hMreg1NN))
      have hC := r_tr hA (r_add_le hgwHalfDiff hB)
      rwa [show blk + 40 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          24 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
        blk + (40 + 24) * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by
          rw [Rat.add_mul (40 : Rat) 24]; ac_rfl,
        r_nadd 40 24 64 rfl,
        show 64 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) =
          64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) by ac_rfl] at hC
    have hT2 : (1 + 4 * u64) * ((1 + 4 * u64) * (2 * T2.R.M_w * eta64)) +
        ((1 + 4 * u64) * (2 * eta64) + 4 * eta64) ≤ 16 * (T2.R.M_w + 1) * eta64 := by
      have h14sq : (1 + 4 * u64) * (1 + 4 * u64) ≤ 2 := by
        have h98 : 1 + 4 * u64 ≤ 9 / 8 := by
          have := r_al (c := 1) u64_4_le_8; rwa [r_nadd_q 1 1 8 9 rfl] at this
        have hA := rat_mul_le_mul_nn r_one_add_4u64_nn r_one_add_4u64_nn h98 h98
        rw [show (9 / 8 : Rat) * (9 / 8) = 81 / 64 by
          rw [Rat.div_def, Rat.div_def, show (9 : Rat) * (8 : Rat)⁻¹ * (9 * (8 : Rat)⁻¹) =
            (9 * 9) * ((8 : Rat)⁻¹ * (8 : Rat)⁻¹) by ac_rfl, r_nmul 9 9 81 rfl]
          have h64 : (8 : Rat)⁻¹ * (8 : Rat)⁻¹ = (64 : Rat)⁻¹ := by
            have h1 : (64 : Rat) * ((8 : Rat)⁻¹ * (8 : Rat)⁻¹) = 1 := by
              rw [← r_nmul 8 8 64 rfl,
                show (8 : Rat) * 8 * ((8 : Rat)⁻¹ * (8 : Rat)⁻¹) =
                  (8 * (8 : Rat)⁻¹) * (8 * (8 : Rat)⁻¹) by ac_rfl,
                Rat.mul_inv_cancel (8 : Rat) (by decide), Rat.mul_one]
            have h2 := congrArg ((64 : Rat)⁻¹ * ·) h1
            rwa [← Rat.mul_assoc, Rat.inv_mul_cancel (64 : Rat) (by decide), Rat.one_mul,
              Rat.mul_one] at h2
          rw [h64]] at hA
        exact r_tr hA (r_qle_n 81 64 2 rfl)
      have hA : (1 + 4 * u64) * ((1 + 4 * u64) * (2 * T2.R.M_w * eta64)) ≤
          4 * T2.R.M_w * eta64 := by
        rw [← Rat.mul_assoc (1 + 4 * u64)]
        have h := r_mr h14sq (r_mn (r_mn (r_n0 2) T2.R.hMw) r_eta_nn)
        rwa [show 2 * (2 * T2.R.M_w * eta64) = (2 * 2) * T2.R.M_w * eta64 by ac_rfl,
          r_nmul 2 2 4 rfl] at h
      have hB : (1 + 4 * u64) * (2 * eta64) + 4 * eta64 ≤ 8 * eta64 := by
        have h := r_ar (c := 4 * eta64) (r_mr r_one_add_4u64_le_2 (r_mn (r_n0 2) r_eta_nn))
        rwa [show 2 * (2 * eta64) + 4 * eta64 = (2 * 2 + 4) * eta64 by
            rw [Rat.add_mul (2 * 2 : Rat) 4]; ac_rfl,
          r_nmul 2 2 4 rfl, r_nadd 4 4 8 rfl] at h
      have hC := r_add_le hA hB
      refine r_tr hC ?_
      rw [show 16 * (T2.R.M_w + 1) * eta64 = 16 * (T2.R.M_w * eta64) + 16 * eta64 by
          rw [Rat.mul_add 16, Rat.mul_one, Rat.add_mul (16 * T2.R.M_w) 16]; ac_rfl,
        Rat.mul_assoc 4]
      exact r_add_le (r_mr (r_nle 4 16 rfl) (r_mn T2.R.hMw r_eta_nn))
        (r_mr (r_nle 8 16 rfl) r_eta_nn)
    have heq : (1 + 4 * u64) * ((1 + 4 * u64) * ((1 + 4 * u64) *
          ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) + 2 * T2.R.M_w * eta64) +
          2 * eta64) + 4 * eta64 =
        (1 + 4 * u64) * (1 + 4 * u64) * (1 + 4 * u64) *
          ((P.gWeight gF / 2) * (f64ValRat l1Hi * f64ValRat l1Hi)) +
        ((1 + 4 * u64) * ((1 + 4 * u64) * (2 * T2.R.M_w * eta64)) +
          ((1 + 4 * u64) * (2 * eta64) + 4 * eta64)) := by
      rw [Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64), Rat.mul_add (1 + 4 * u64)]; ac_rfl
    rw [heq] at h3
    exact r_tr h3 (r_add_le hT1 hT2)
  exact t2_blk_reg_add_step T2 hregNN hregUb hblkNN hblkLeMreg hge1 hhalfUb

private theorem t2_sgl_gwSq_of_s0 {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {sqBit gwSq : BitVec 64} {s0 : Rat}
    (h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 4)
    (hgwPb : P.gWeight gF * ((P.p : Rat) * T2.R.M_β) ≤ T2.M_reg_t2)
    (hgwTiny : 4 * T2.R.M_w * pow2Z (-500) ≤ u64)
    (hsqS : f64ValRat sqBit ≤ s0 + 20 * ((P.p : Rat) + 1) * u64 * ((P.p : Rat) * T2.R.M_β) +
      2 * pow2Z (-500) + 8 * eta64)
    (hs0Pb : s0 ≤ (P.p : Rat) * T2.R.M_β)
    (hgwSqLe : f64ValRat gwSq ≤ P.gWeight gF * f64ValRat sqBit +
      4 * u64 * (P.gWeight gF * f64ValRat sqBit) + 4 * eta64) :
    f64ValRat gwSq ≤ P.gWeight gF * s0 +
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 := by
  have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1NN : 0 ≤ T2.M_reg_t2 + 1 := r_an hMreg0 r_nn
  have hp1NN : 0 ≤ (P.p : Rat) + 1 := r_an r_nn r_nn
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  let pb := (P.p : Rat) * T2.R.M_β
  have hm1 := r_ml hsqS hgwNN
  rw [Rat.mul_add (P.gWeight gF), Rat.mul_add (P.gWeight gF), Rat.mul_add (P.gWeight gF)] at hm1
  have ht1 : P.gWeight gF * (20 * ((P.p : Rat) + 1) * u64 * pb) ≤
      20 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    rw [show P.gWeight gF * (20 * ((P.p : Rat) + 1) * u64 * pb) =
      (20 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF * pb) by ac_rfl]
    exact r_ml (r_tr hgwPb (r_le_add_r r_nn)) (r_mn (r_mn r_nn hp1NN) r_u64_nn)
  have ht2 : P.gWeight gF * (2 * pow2Z (-500)) ≤ ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h1 : P.gWeight gF * (2 * pow2Z (-500)) ≤ u64 := by
      have hA := r_mr hgwUb (r_mn (r_n0 2) (Rat.le_of_lt (pow2Z_pos (-500))))
      rw [show T2.R.M_w * (2 * pow2Z (-500)) = 2 * (T2.R.M_w * pow2Z (-500)) by ac_rfl] at hA
      rw [show 4 * T2.R.M_w * pow2Z (-500) = 4 * (T2.R.M_w * pow2Z (-500)) by ac_rfl] at hgwTiny
      exact r_tr hA (r_tr (r_mr (r_nle 2 4 rfl) (r_mn T2.R.hMw (Rat.le_of_lt (pow2Z_pos (-500)))))
        hgwTiny)
    have h2 : (1 : Rat) ≤ ((P.p : Rat) + 1) * (T2.M_reg_t2 + 1) := by
      have := rat_mul_le_mul_nn (r_n0 1) (r_n0 1) (r_le_add_l (r_nn (n := P.p)))
        (r_le_add_l hMreg0)
      rwa [Rat.one_mul] at this
    rw [show ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
      (((P.p : Rat) + 1) * (T2.M_reg_t2 + 1)) * u64 by ac_rfl]
    exact r_tr h1 (r_le_scale h2 r_u64_nn)
  have ht3 : P.gWeight gF * (8 * eta64) ≤ 8 * T2.R.M_w * eta64 := by
    rw [show 8 * T2.R.M_w * eta64 = T2.R.M_w * (8 * eta64) by ac_rfl]
    exact r_mr hgwUb (r_mn r_nn r_eta_nn)
  have hgwSqRaw : P.gWeight gF * f64ValRat sqBit ≤
      P.gWeight gF * s0 + 21 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        8 * T2.R.M_w * eta64 := by
    have h1 := r_tr hm1 (r_add_le (r_add3_le Rat.le_refl ht1 ht2) ht3)
    rwa [show P.gWeight gF * s0 + 20 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
      P.gWeight gF * s0 + (20 + 1) * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by
        rw [Rat.add_mul (20 : Rat) 1, Rat.one_mul]; ac_rfl,
      r_nadd 20 1 21 rfl,
      show 21 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) =
        21 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) by ac_rfl] at h1
  have hgwRawM : P.gWeight gF * f64ValRat sqBit ≤ 2 * (T2.M_reg_t2 + 1) + 8 * T2.R.M_w * eta64 := by
    have h21 : 21 * ((P.p : Rat) + 1) * u64 ≤ 1 := by
      have hp1_2p : (P.p : Rat) + 1 ≤ 2 * (P.p : Rat) := by rw [r_two_mul]; exact r_al hp1
      have h1 : 21 * ((P.p : Rat) + 1) * u64 ≤ 42 * (P.p : Rat) * u64 := by
        rw [show 42 * (P.p : Rat) * u64 = 21 * (2 * (P.p : Rat)) * u64 by
          rw [← r_nmul 21 2 42 rfl]; ac_rfl]
        exact r_mr (r_ml hp1_2p r_nn) r_u64_nn
      have h2 : 42 * (P.p : Rat) * u64 ≤ 48 * (P.p : Rat) * u64 :=
        r_mr (r_mr (r_nle 42 48 rfl) r_nn) r_u64_nn
      have h3 : 48 * (P.p : Rat) * u64 ≤ 3 / 4 := by
        have hA := r_ml h16pu (r_n0 3)
        rw [show 3 * (16 * (P.p : Rat) * u64) = (3 * 16) * (P.p : Rat) * u64 by ac_rfl,
          r_nmul 3 16 48 rfl, Rat.mul_comm 3 (1 / 4)] at hA
        exact r_tr hA (r_qmul_n_le_q 1 4 3 3 4 rfl)
      exact r_tr (r_tr h1 h2) (r_tr h3 (r_qle_n 3 4 1 rfl))
    have h1 := r_tr hgwSqRaw (r_ar (r_add_le
      (r_tr (r_ml hs0Pb hgwNN) (r_tr hgwPb (r_le_add_r (r_n0 1)))) (r_scale_le h21 hMreg1NN)))
    rwa [← r_two_mul] at h1
  have h4raw : 4 * u64 * (P.gWeight gF * f64ValRat sqBit) ≤
      43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 4 * T2.R.M_w * eta64 := by
    have h1 := r_ml hgwRawM (r_mn (r_n0 4) r_u64_nn)
    rw [Rat.mul_add (4 * u64)] at h1
    have hA : 4 * u64 * (2 * (T2.M_reg_t2 + 1)) ≤
        43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
      rw [show 4 * u64 * (2 * (T2.M_reg_t2 + 1)) = (4 * 2) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl,
        r_nmul 4 2 8 rfl,
        show 43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
          (43 * ((P.p : Rat) + 1)) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
      exact r_mr (r_tr (r_nle 8 43 rfl) (by
        have := r_le_scale (r_le_add_l (a := (P.p : Rat)) r_nn) (r_n0 43)
        rwa [Rat.mul_comm] at this))
        (r_mn r_u64_nn hMreg1NN)
    have hB : 4 * u64 * (8 * T2.R.M_w * eta64) ≤ 4 * T2.R.M_w * eta64 := by
      rw [show 4 * u64 * (8 * T2.R.M_w * eta64) = (4 * u64 * 8) * (T2.R.M_w * eta64) by ac_rfl,
        Rat.mul_assoc 4 T2.R.M_w eta64]
      exact r_mr (r_tr (r_mr u64_4_le_8 r_nn) (r_qmul_n_le 1 8 8 4 rfl)) (r_mn T2.R.hMw r_eta_nn)
    exact r_tr h1 (r_add_le hA hB)
  have hComb := r_tr hgwSqLe (r_add3_le hgwSqRaw h4raw Rat.le_refl)
  refine r_tr hComb ?_
  rw [show P.gWeight gF * s0 + 21 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
      8 * T2.R.M_w * eta64 +
      (43 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 4 * T2.R.M_w * eta64) + 4 * eta64 =
    P.gWeight gF * s0 + (21 + 43) * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) +
      ((8 + 4) * (T2.R.M_w * eta64) + 4 * eta64) by
        rw [Rat.add_mul (21 : Rat) 43, Rat.add_mul (8 : Rat) 4]; ac_rfl,
    r_nadd 21 43 64 rfl, r_nadd 8 4 12 rfl,
    show 64 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) =
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) by ac_rfl,
    show 16 * (T2.R.M_w + 1) * eta64 = 16 * (T2.R.M_w * eta64) + 16 * eta64 by
      rw [Rat.mul_add 16, Rat.mul_one, Rat.add_mul (16 * T2.R.M_w) 16]; ac_rfl]
  exact r_al (r_add_le (r_mr (r_nle 12 16 rfl) (r_mn T2.R.hMw r_eta_nn))
    (r_mr (r_nle 4 16 rfl) r_eta_nn))

public theorem t2_sgl_blk_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg)
    (_hkind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {gwBit l2Hi regC : BitVec 64}
    (hgwV : f64ValRat gwBit = P.gWeight gF)
    (hregNN : 0 ≤ f64ValRat regC)
    (hregUb : f64ValRat regC ≤ (3 / 2) * (T2.M_reg_t2 + 1))
    (hl2Lo : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ f64ValRat l2Hi)
    (hl2Ub : f64ValRat l2Hi ≤
      (1 + 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) +
      16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64) :
    0 ≤ f64ValRat l2Hi ∧ f64ValRat l2Hi ≤ pow2Z 900 ∧
    ∀ sqBit : BitVec 64,
      0 ≤ f64ValRat sqBit →
      f64ValRat l2Hi ≤ ratSq (f64ValRat sqBit) →
      (∀ B : Rat,
        0 ≤ B → f64ValRat l2Hi ≤ ratSq B → f64ValRat sqBit ≤ (1 + 8 * u64) * B + 8 * eta64) →
      (f64ValRat gwBit * f64ValRat sqBit).abs ≤ pow2Z 950 ∧
      ∀ gwSq : BitVec 64,
        f64ValRat gwBit * f64ValRat sqBit ≤ f64ValRat gwSq →
        f64ValRat gwSq ≤ f64ValRat gwBit * f64ValRat sqBit +
          4 * u64 * (f64ValRat gwBit * f64ValRat sqBit).abs + 4 * eta64 →
        (f64ValRat regC + f64ValRat gwSq).abs ≤ pow2Z 950 ∧
        ∀ regAfter : BitVec 64,
          f64ValRat regC + f64ValRat gwSq ≤ f64ValRat regAfter →
          f64ValRat regAfter ≤ f64ValRat regC + f64ValRat gwSq +
            4 * u64 * (f64ValRat regC + f64ValRat gwSq).abs + 4 * eta64 →
          (0 ≤ f64ValRat sqBit ∧
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq (f64ValRat sqBit) ∧
            f64ValRat regC + P.gWeight gF * f64ValRat sqBit ≤ f64ValRat regAfter) ∧
          (∀ s' : Rat, 0 ≤ s' →
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s' →
            f64ValRat regAfter ≤ f64ValRat regC + P.gWeight gF * s' +
              128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
              128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) := by
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := r_mn r_nn T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 := p2_mul_le r_nn T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 rfl
  have hgwNN : 0 ≤ P.gWeight gF := Rat.le_of_lt hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) (P.g1_le_p gF))
  have hS2nn : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have hS2ub : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq pb := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold rangeSum; refine finSum_le fun c => ?_
      by_cases hc : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
      · rw [ite_eq_left hc]
        exact rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMβ]; exact (t2_pen_coord_bd T2 hBox c).1)
      · rw [ite_eq_right hc]; exact ratSq_nonneg _
    rw [finSum_const] at h1
    have h3 : ratSq pb = ratSq (P.p : Rat) * ratSq T2.R.M_β := by
      dsimp only [pb]; unfold ratSq; ac_rfl
    rw [h3]; exact r_tr h1 (r_mr (r_le_scale hp1 r_nn) (ratSq_nonneg _))
  have h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    rw [Rat.mul_assoc 16]
    exact r_tr (r_ml (r_dim_u64 P.hp.2) r_nn)
      (r_tr (p2_nat_mul_le 16 4 (-33) (-29) rfl rfl) (p2_le_frac (-29) 12 1 4 rfl rfl))
  have h16pe : 16 * (P.p : Rat) * eta64 ≤ ratSq (pow2Z (-500)) := by
    unfold ratSq
    rw [← pow2Z_add, show (-500 : Int) + (-500) = -1000 from of_decide_eq_true rfl,
      Rat.mul_assoc 16]
    exact r_tr (r_ml (r_dim_eta P.hp.2) r_nn) (p2_nat_mul_le 16 4 (-1055) (-1000) rfl rfl)
  have hl2NN : 0 ≤ f64ValRat l2Hi := r_tr hS2nn hl2Lo
  have hpuNN : 0 ≤ (P.p : Rat) * u64 := r_mn r_nn r_u64_nn
  have hl2_s0 : ∀ s0 : Rat, 0 ≤ s0 → rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      ratSq (β c)) ≤ ratSq s0 →
      f64ValRat l2Hi ≤ ratSq ((1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)) := by
    intro s0 hs0 hS0
    have h1 : (1 + 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        (1 + 16 * (P.p : Rat) * u64) * ratSq s0 :=
      rat_mul_le_mul_nn (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) hS2nn
        (r_al (r_mr (r_ml hszLeP r_nn) r_u64_nn)) hS0
    have h2 : 1 + 16 * (P.p : Rat) * u64 ≤ ratSq (1 + 8 * (P.p : Rat) * u64) := by
      unfold ratSq
      rw [Rat.add_mul (1 : Rat), Rat.one_mul, Rat.mul_add (8 * (P.p : Rat) * u64), Rat.mul_one,
        show 1 + 8 * (P.p : Rat) * u64 +
            (8 * (P.p : Rat) * u64 + 8 * (P.p : Rat) * u64 * (8 * (P.p : Rat) * u64)) =
          1 + (8 + 8) * (P.p : Rat) * u64 +
            (8 * (P.p : Rat) * u64) * (8 * (P.p : Rat) * u64) by
              rw [Rat.add_mul (8 : Rat) 8, Rat.add_mul (8 * (P.p : Rat))]; ac_rfl,
        r_nadd 8 8 16 rfl]
      exact r_le_add_r (ratSq_nonneg _)
    have h3 : (1 + 16 * (P.p : Rat) * u64) * ratSq s0 ≤
        ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) := by
      rw [show ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) =
        ratSq (1 + 8 * (P.p : Rat) * u64) * ratSq s0 by unfold ratSq; ac_rfl]
      exact r_mr h2 (ratSq_nonneg s0)
    have h4 : 16 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * eta64 ≤ ratSq (pow2Z (-500)) :=
      r_tr (r_mr (r_ml hszLeP r_nn) r_eta_nn) h16pe
    have hsq : ratSq ((1 + 8 * (P.p : Rat) * u64) * s0) + ratSq (pow2Z (-500)) ≤
        ratSq ((1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)) := by
      let A := (1 + 8 * (P.p : Rat) * u64) * s0
      change ratSq A + ratSq (pow2Z (-500)) ≤ ratSq (A + pow2Z (-500))
      unfold ratSq
      rw [Rat.add_mul A (pow2Z (-500)), Rat.mul_add A, Rat.mul_add (pow2Z (-500)),
        show A * A + A * pow2Z (-500) + (pow2Z (-500) * A + pow2Z (-500) * pow2Z (-500)) =
          (A * A + pow2Z (-500) * pow2Z (-500)) + (A * pow2Z (-500) + pow2Z (-500) * A) by ac_rfl]
      exact r_le_add_r (r_an (r_mn (r_mn (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) hs0)
        (Rat.le_of_lt (pow2Z_pos (-500))))
        (r_mn (Rat.le_of_lt (pow2Z_pos (-500)))
          (r_mn (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) hs0)))
    exact r_tr hl2Ub (r_tr (r_add_le (r_tr h1 h3) h4) hsq)
  have h8puLe1 : 8 * (P.p : Rat) * u64 ≤ 1 :=
    r_tr (r_mr (r_mr (r_nle 8 16 rfl) r_nn) r_u64_nn) (r_tr h16pu (r_qle_n 1 4 1 rfl))
  have hl2_900 : f64ValRat l2Hi ≤ pow2Z 900 := by
    have hB : (1 + 8 * (P.p : Rat) * u64) * pb + pow2Z (-500) ≤ pow2Z 122 := by
      have hc : 1 + 8 * (P.p : Rat) * u64 ≤ 2 := by
        have := r_al (c := 1) h8puLe1; rwa [r_nadd 1 1 2 rfl] at this
      exact p2_sum_le (k := 121)
        (r_tr (r_mr hc hpbNN) (r_tr (r_ml hpb120 r_nn) (p2_nat_mul_le 2 1 120 121 rfl rfl)))
        (p2_le (b := 121) rfl) rfl rfl rfl
    have hBnn : 0 ≤ (1 + 8 * (P.p : Rat) * u64) * pb + pow2Z (-500) :=
      r_an (r_mn (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) hpbNN)
        (Rat.le_of_lt (pow2Z_pos (-500)))
    exact r_tr (hl2_s0 pb hpbNN hS2ub) (p2_mul_le hBnn hBnn hB hB rfl)
  have hgwPb : P.gWeight gF * pb ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 Tier2DualGapRegime.M_blk_reg
    have h1 := rat_mul_le_mul_nn hgwNN hpbNN hgwUb (r_le_add_r (r_n0 1))
    exact r_tr h1 (r_tr (r_le_add_l (r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _)))
      (r_tr (r_le_scale hp1 (r_an (r_mn (r_div2_nn T2.R.hMw) (ratSq_nonneg _))
        (r_mn T2.R.hMw (r_an hpbNN r_nn)))) (r_le_add_l T2.boxReg.M_reg_nonneg)))
  have hgwTiny : 4 * T2.R.M_w * pow2Z (-500) ≤ u64 := by
    have h1 : T2.R.M_w * pow2Z (-500) ≤ pow2Z (-400) :=
      p2_mul_le T2.R.hMw (Rat.le_of_lt (pow2Z_pos (-500))) T2.R.hNoOverflow.2.2.2.2.2.1
        Rat.le_refl rfl
    rw [Rat.mul_assoc 4]
    exact r_tr (r_ml h1 r_nn) (p2_nat_mul_le 4 2 (-400) (-53) rfl rfl)
  refine ⟨hl2NN, hl2_900, fun sqBit hsqNN hsqGe hsqUb => ?_⟩
  have hsqOfS0 : ∀ s0 : Rat, 0 ≤ s0 → s0 ≤ pb →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 →
      f64ValRat sqBit ≤ s0 + 20 * ((P.p : Rat) + 1) * u64 * pb + 2 * pow2Z (-500) + 8 * eta64 := by
    intro s0 hs0 hs0Pb hS0
    let B := (1 + 8 * (P.p : Rat) * u64) * s0 + pow2Z (-500)
    have hBnn : 0 ≤ B := r_an (r_mn (r_an r_nn (r_mn (r_mn r_nn r_nn) r_u64_nn)) hs0)
      (Rat.le_of_lt (pow2Z_pos (-500)))
    have hb := hsqUb B hBnn (hl2_s0 s0 hs0 hS0)
    have h8u1 : 8 * u64 ≤ 1 := r_tr (r_u64_le_frac 8 3 1 1 rfl rfl rfl) (r_qle_n 1 1 1 rfl)
    have h18u2 : 1 + 8 * u64 ≤ 2 := by have := r_al (c := 1) h8u1; rwa [r_nadd 1 1 2 rfl] at this
    have hprod : (1 + 8 * u64) * (1 + 8 * (P.p : Rat) * u64) ≤
        1 + 20 * ((P.p : Rat) + 1) * u64 := by
      rw [Rat.add_mul (1 : Rat) (8 * u64), Rat.one_mul, Rat.mul_add (8 * u64), Rat.mul_one]
      have h64 : 8 * u64 * (8 * (P.p : Rat) * u64) ≤ u64 := by
        have hA : 64 * (P.p : Rat) * u64 ≤ 1 := by
          have := r_ml h16pu (r_n0 4)
          rwa [show 4 * (16 * (P.p : Rat) * u64) = (4 * 16) * (P.p : Rat) * u64 by ac_rfl,
            r_nmul 4 16 64 rfl, r_nmul_q 4 1 4 1 rfl] at this
        rw [show 8 * u64 * (8 * (P.p : Rat) * u64) = (64 * (P.p : Rat) * u64) * u64 by
          rw [← r_nmul 8 8 64 rfl]; ac_rfl]
        exact r_scale_le hA r_u64_nn
      refine r_tr (r_al (r_al h64)) ?_
      rw [show 1 + 8 * (P.p : Rat) * u64 + (8 * u64 + u64) =
          1 + (8 * ((P.p : Rat) * u64) + (8 + 1) * u64) by
            rw [Rat.add_mul (8 : Rat) 1, Rat.one_mul]; ac_rfl,
        r_nadd 8 1 9 rfl,
        show 1 + 20 * ((P.p : Rat) + 1) * u64 = 1 + (20 * ((P.p : Rat) * u64) + 20 * u64) by
          rw [Rat.mul_add 20, Rat.mul_one, Rat.add_mul (20 * (P.p : Rat))]; ac_rfl]
      exact r_al (r_add_le (r_mr (r_nle 8 20 rfl) hpuNN) (r_mr (r_nle 9 20 rfl) r_u64_nn))
    dsimp only [B] at hb
    rw [Rat.mul_add (1 + 8 * u64), ← Rat.mul_assoc (1 + 8 * u64)] at hb
    refine r_tr hb (r_ar (r_add_le ?_ (r_mr h18u2 (Rat.le_of_lt (pow2Z_pos (-500))))))
    have h1 := r_mr hprod hs0
    rw [Rat.add_mul (1 : Rat) (20 * ((P.p : Rat) + 1) * u64), Rat.one_mul] at h1
    exact r_tr h1 (r_al (r_ml hs0Pb (r_mn (r_mn r_nn (r_an r_nn r_nn)) r_u64_nn)))
  have hsqPb := hsqOfS0 pb hpbNN Rat.le_refl hS2ub
  have hsq122 : f64ValRat sqBit ≤ pow2Z 122 := by
    have h20 : 20 * (((P.p : Rat) + 1) * u64) ≤ 1 :=
      r_tr (r_ml (r_dim1_u64 P.hp.2) r_nn)
        (r_tr (p2_nat_mul_le 20 5 (-32) 0 rfl rfl) (p2_le_one rfl))
    have h1 : pb + 20 * ((P.p : Rat) + 1) * u64 * pb ≤ pow2Z 121 := by
      rw [show 20 * ((P.p : Rat) + 1) * u64 * pb = (20 * (((P.p : Rat) + 1) * u64)) * pb by ac_rfl]
      exact p2_sum1 120 hpb120 (r_tr (r_scale_le h20 hpbNN) hpb120) rfl rfl
    have h2 : 2 * pow2Z (-500) + 8 * eta64 ≤ pow2Z 121 :=
      p2_sum_le (k := 120) (p2_nat_mul_le 2 1 (-500) 120 rfl rfl)
        (r_eta_mul_le_p2 8 3 120 rfl rfl) rfl rfl rfl
    rw [Rat.add_assoc (pb + 20 * ((P.p : Rat) + 1) * u64 * pb)] at hsqPb
    exact r_tr hsqPb (p2_sum_le (k := 121) h1 h2 rfl rfl rfl)
  have hgwSq950 : (f64ValRat gwBit * f64ValRat sqBit).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (r_mn hgwNN hsqNN)]
    exact p2_mul_le hgwNN hsqNN (r_tr hgwUb T2.R.hNoOverflow.2.2.2.2.2.1) hsq122 rfl
  refine ⟨hgwSq950, fun gwSq hgwSqGe hgwSqLe => ?_⟩
  rw [hgwV] at hgwSqGe hgwSqLe; rw [rat_abs_of_nn (r_mn hgwNN hsqNN)] at hgwSqLe
  have hgwSqOfS0 : ∀ s0 : Rat, 0 ≤ s0 → s0 ≤ pb →
      rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 →
      f64ValRat gwSq ≤ P.gWeight gF * s0 +
        64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 :=
    fun s0 hs0 hs0Pb hS0 =>
      t2_sgl_gwSq_of_s0 T2 gF hgwPos h16pu hgwPb hgwTiny (hsqOfS0 s0 hs0 hs0Pb hS0) hs0Pb hgwSqLe
  have hgwSqPb := hgwSqOfS0 pb hpbNN Rat.le_refl hS2ub
  have hgwSqNN : 0 ≤ f64ValRat gwSq := r_tr (r_mn hgwNN hsqNN) hgwSqGe
  have hsmall := t2_reg_err_small T2
  have hMreg0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg1NN : 0 ≤ T2.M_reg_t2 + 1 := r_an hMreg0 r_nn
  have hgwSqLe : f64ValRat gwSq ≤ P.gWeight gF * pb + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have h1 : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 16 * (T2.R.M_w + 1) * eta64 ≤
        128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have hA : 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) ≤
          128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
        rw [show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
            64 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by ac_rfl,
          show 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
            128 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
        exact r_mr (r_nle 64 128 rfl) (r_mn (r_mn (r_an r_nn r_nn) r_u64_nn) hMreg1NN)
      have hB : 16 * (T2.R.M_w + 1) * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
        have hW : T2.R.M_w + 1 ≤ T2.R.M_w + T2.R.M_β + 1 := by
          rw [show T2.R.M_w + T2.R.M_β + 1 = (T2.R.M_w + 1) + T2.R.M_β by ac_rfl]
          exact r_le_add_r T2.R.hMβ
        exact r_mr (rat_mul_le_mul_nn r_nn (r_an T2.R.hMw r_nn) (r_nle 16 128 rfl) hW) r_eta_nn
      exact r_add_le hA hB
    have h2 : 128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 ≤ (1 / 2) * (T2.M_reg_t2 + 1) :=
      r_tr (r_le_scale hp1 hsmall.1) (r_tr (r_le_add_l (r_mn r_nn hsmall.2.1)) hsmall.2.2)
    rw [Rat.add_assoc (P.gWeight gF * pb)] at hgwSqPb
    exact r_tr hgwSqPb (r_al (r_tr h1 h2))
  have hsumNN : 0 ≤ f64ValRat regC + f64ValRat gwSq := r_an hregNN hgwSqNN
  have hsumUb : f64ValRat regC + f64ValRat gwSq ≤ 3 * (T2.M_reg_t2 + 1) := by
    have h1 := r_add_le hregUb (r_tr hgwSqLe (r_ar (r_tr hgwPb (r_le_add_r (r_n0 1)))))
    rwa [show (3 / 2) * (T2.M_reg_t2 + 1) + (T2.M_reg_t2 + 1 + (1 / 2) * (T2.M_reg_t2 + 1)) =
        ((3 / 2 + 1 / 2) + 1) * (T2.M_reg_t2 + 1) by
          rw [Rat.add_mul (3 / 2 + 1 / 2 : Rat) 1, Rat.one_mul, Rat.add_mul (3 / 2 : Rat) (1 / 2)];
          ac_rfl,
      show (3 / 2 : Rat) + 1 / 2 = 2 by
        rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, r_nadd 3 1 4 rfl, ← Rat.div_def,
          r_qeq_n 4 2 2 rfl],
      r_nadd 2 1 3 rfl] at h1
  have hsum950 : (f64ValRat regC + f64ValRat gwSq).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    exact r_tr hsumUb (r_tr (r_ml (p2_sum1 363 hMreg363 (p2_one_le (b := 363) rfl) rfl rfl) r_nn)
      (p2_nat_mul_le 3 2 364 950 rfl rfl))
  refine ⟨hsum950, fun regAfter hGe hLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hLe
  refine ⟨⟨hsqNN, r_tr hl2Lo hsqGe, r_tr (r_al hgwSqGe) hGe⟩, fun s' hs' hS' => ?_⟩
  let s0 : Rat := min s' pb
  have hs0NN : 0 ≤ s0 := by
    dsimp only [s0]; change 0 ≤ if s' ≤ pb then s' else pb
    by_cases h : s' ≤ pb
    · rw [ite_eq_left h]; exact hs'
    · rw [ite_eq_right h]; exact hpbNN
  have hs0LePb : s0 ≤ pb := by
    dsimp only [s0]; change (if s' ≤ pb then s' else pb) ≤ pb
    by_cases h : s' ≤ pb
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact Rat.le_refl
  have hs0LeS' : s0 ≤ s' := by
    dsimp only [s0]; change (if s' ≤ pb then s' else pb) ≤ s'
    by_cases h : s' ≤ pb
    · rw [ite_eq_left h]; exact Rat.le_refl
    · rw [ite_eq_right h]; exact Rat.le_of_lt (r_lt_of_not_le h)
  have hS0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤ ratSq s0 := by
    dsimp only [s0]; change _ ≤ ratSq (if s' ≤ pb then s' else pb)
    by_cases h : s' ≤ pb
    · rw [ite_eq_left h]; exact hS'
    · rw [ite_eq_right h]; exact hS2ub
  have hgwS0 := r_tr (hgwSqOfS0 s0 hs0NN hs0LePb hS0) (r_ar (r_ar (r_ml hs0LeS' hgwNN)))
  have h4s : 4 * u64 * (f64ValRat regC + f64ValRat gwSq) ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have h1 := r_ml hsumUb (r_mn (r_n0 4) r_u64_nn)
    rw [show 4 * u64 * (3 * (T2.M_reg_t2 + 1)) = (4 * 3) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl,
      r_nmul 4 3 12 rfl] at h1
    rw [show 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) =
      (64 * ((P.p : Rat) + 1)) * (u64 * (T2.M_reg_t2 + 1)) by ac_rfl]
    exact r_tr h1 (r_mr (r_tr (r_nle 12 64 rfl) (by
      have := r_le_scale (r_le_add_l (a := (P.p : Rat)) r_nn) (r_n0 64)
      rwa [Rat.mul_comm] at this))
      (r_mn r_u64_nn hMreg1NN))
  have hetaM : 16 * (T2.R.M_w + 1) * eta64 + 4 * eta64 ≤
      128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
    have hW : T2.R.M_w + 1 ≤ T2.R.M_w + T2.R.M_β + 1 := by
      rw [show T2.R.M_w + T2.R.M_β + 1 = (T2.R.M_w + 1) + T2.R.M_β by ac_rfl]
      exact r_le_add_r T2.R.hMβ
    have h4 : 4 * eta64 ≤ 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      rw [show 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        (T2.R.M_w + T2.R.M_β + 1) * (4 * eta64) by ac_rfl]
      exact r_le_scale (r_le_add_l (r_an T2.R.hMw T2.R.hMβ)) (r_mn r_nn r_eta_nn)
    have h1 := r_add_le (r_mr (r_ml hW (r_n0 16)) r_eta_nn) h4
    rw [show 16 * (T2.R.M_w + T2.R.M_β + 1) * eta64 + 4 * (T2.R.M_w + T2.R.M_β + 1) * eta64 =
        (16 + 4) * ((T2.R.M_w + T2.R.M_β + 1) * eta64) by rw [Rat.add_mul (16 : Rat) 4]; ac_rfl,
      r_nadd 16 4 20 rfl] at h1
    rw [Rat.mul_assoc 128]
    exact r_tr h1 (r_mr (r_nle 20 128 rfl) (r_mn (r_an (r_an T2.R.hMw T2.R.hMβ) r_nn) r_eta_nn))
  have hComb := r_tr hLe (r_add3_le (r_al hgwS0) h4s Rat.le_refl)
  refine r_tr hComb ?_
  rw [show f64ValRat regC +
      (P.gWeight gF * s' + 64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        16 * (T2.R.M_w + 1) * eta64) +
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) + 4 * eta64 =
    f64ValRat regC + P.gWeight gF * s' +
      (64 + 64) * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) +
      (16 * (T2.R.M_w + 1) * eta64 + 4 * eta64) by
        rw [Rat.add_mul (64 : Rat) 64]; ac_rfl,
    r_nadd 64 64 128 rfl,
    show 128 * (((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1)) =
      128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) by ac_rfl]
  exact r_al hetaM

#assert_std3 f64_mul_lo_shrink_wp
#assert_std3 f64_sqrt_hi_tight_wp
#assert_std3 bwen_group_is_pure_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
