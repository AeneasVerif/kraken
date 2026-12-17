/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafCcdCardMath`: Pure RN-Even Multi-Sweep Leaf CCD Math (`<= std3`)

Pure (`<= std3`, zero C0 stepping) math for multi-sweep unrefreshed CCD in
`bwen_l0_card_node_propose_comp_wp`:
1. Binary64 constant bounds (`4.0`, `2^-900`, `1e-13`, `1e-12`) & multi-sweep power-of-2 envelopes.
2. Multi-sweep coordinate `curv`/`g`/`prox`/`delta`/`ad` (`l0_card_coord_curv_g_prox`).
3. Multi-sweep residual add-update (`l0_card_res_add_step`) and geometric cycle contraction
   (`l0_card_cycle_contraction`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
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
private theorem r_sub_tri (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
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
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_sub_pos {a b : Rat} (h : b < a) : 0 < a - b := by
  have h1 := Rat.add_lt_add_right (c := -b).mpr h
  rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
private theorem r_le_sub_of_add {a b c : Rat} (h : a + c ≤ b) : a ≤ b - c := by
  have h1 := r_sub h (Rat.le_refl (a := c))
  rwa [Rat.sub_eq_add_neg (a + c), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_abs_nn {x : Rat} (h : 0 ≤ x) : x.abs = x := by rw [rat_abs_eq, ite_eq_left h]
private theorem r_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg, ← rat_abs_neg b]; exact rat_abs_add_le a (-b)
private theorem r_p2_nat_le (c k : Nat) (h : Nat.ble c (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) c ≤ pow2Z (k : Int) := by
  change (c : Rat) ≤ pow2Z (k : Int); rw [pow2Z_ofNat_eq k]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem r_p2_scale {x : Rat} (c k : Nat) (e r : Int) (hx : x ≤ pow2Z e)
    (h1 : Nat.ble c (2 ^ k) = true) (h2 : decide ((k : Int) + e ≤ r) = true) :
    OfNat.ofNat c * x ≤ pow2Z r := by
  have h1' : OfNat.ofNat c * x ≤ pow2Z (k : Int) * pow2Z e :=
    r_tr (r_ml hx (r_nle 0 c rfl)) (r_mr (r_p2_nat_le c k h1) (Rat.le_of_lt (pow2Z_pos e)))
  rw [← pow2Z_add] at h1'; exact r_tr h1' (pow2Z_le_of_le (of_decide_eq_true h2))
private theorem r_1u_ge1 : (1 : Rat) ≤ 1 + u64 := r_le_add_r r_u
private theorem r_1u_nn : (0 : Rat) ≤ 1 + u64 := r_an (r_nle 0 1 rfl) r_u
private theorem r_1u_le2 : 1 + u64 ≤ 2 := by
  rw [← r_nadd 1 1 2 rfl]; exact r_al (r_tr u64_le_half (r_qle_n 1 2 1 rfl))
private theorem r_u128 : u64 ≤ 1 / 128 := by
  have h := r_ml u64_mul_32_le_quarter (r_qnn 1 32 rfl)
  rw [← Rat.mul_assoc, r_qmul_n 1 32 32 1 rfl, Rat.one_mul] at h
  refine r_tr h ?_
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hinv : (32 : Rat)⁻¹ * (4 : Rat)⁻¹ = (128 : Rat)⁻¹ := by
    have hm : (128 : Rat) * ((32 : Rat)⁻¹ * (4 : Rat)⁻¹) = 1 := by
      rw [← r_nmul 32 4 128 rfl,
        show (32 : Rat) * 4 * (32⁻¹ * 4⁻¹) = (32 * 32⁻¹) * (4 * 4⁻¹) by ac_rfl,
        Rat.mul_inv_cancel _ (by decide), Rat.mul_inv_cancel _ (by decide), Rat.mul_one]
    have h1 := congrArg ((128 : Rat)⁻¹ * ·) hm
    rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by decide), Rat.one_mul, Rat.mul_one] at h1
  rw [hinv, ← Rat.one_mul (128 : Rat)⁻¹, ← Rat.div_def]; exact Rat.le_refl

public section

/-! ## 1. Concrete Binary64 Constants & Multi-Sweep Power-of-Two Envelopes -/

private theorem f64ValRat_pow2_exact {b : BitVec 64} {e : Nat}
    (hs : f64Sign b = false) (he : f64Exp b = e) (hne : e ≠ 0) (hm : f64Mant b = 0) :
    f64ValRat b = pow2Z ((e : Int) - 1023) := by
  unfold f64ValRat f64MagRat; rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, beq_eq_false_iff_ne.mpr hne]
  rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]; congr 1
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_left_comm]
  congr 1

private theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym; rw [rat_abs_eq x]
  by_cases h1 : lp < x
  · have hx0 : 0 ≤ x := Rat.le_of_lt (rat_lt_of_le_of_lt hlp h1)
    have hsub0 : 0 ≤ x - lp := r_sub_nn (Rat.le_of_lt h1)
    simp only [h1, ↓reduceIte, hx0]
    rw [r_abs_nn hsub0, Rat.sub_right_le_iff_le_add]; exact r_le_add_r hlp
  · by_cases h2 : x < -ln
    · have hneg0 : -ln ≤ 0 := by have h := Rat.neg_le_neg hln; rwa [Rat.neg_zero] at h
      have hxLt0 : x < 0 := rat_lt_of_lt_of_le h2 hneg0
      have haddLt : x + ln < 0 := by
        have h := Rat.add_lt_add_right (c := ln).mpr h2; rwa [Rat.neg_add_cancel] at h
      simp only [h1, h2, ↓reduceIte, Rat.not_le.mpr hxLt0]
      rw [rat_abs_eq (x + ln), ite_eq_right (Rat.not_le.mpr haddLt), Rat.neg_add]
      have h3 := r_al (c := -x) hneg0; rwa [Rat.add_zero] at h3
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]
      split
      · assumption
      · rename_i h
        have h1 := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp h)); rwa [Rat.neg_zero] at h1

theorem f64IsFinite_four : f64IsFinite 0x4010000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by decide)

theorem f64ValRat_four : f64ValRat 0x4010000000000000#64 = 4 := by
  rw [f64ValRat_pow2_exact (e := 1025) rfl rfl (by decide) rfl]
  rw [show ((1025 : Nat) : Int) - 1023 = 2 by decide]; exact pow2Z_2_eq

theorem f64IsFinite_minNudge : f64IsFinite 0x07B0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by decide)

theorem f64ValRat_minNudge : f64ValRat 0x07B0000000000000#64 = l0CardMinNudge := by
  rw [f64ValRat_pow2_exact (e := 123) rfl rfl (by decide) rfl]; rfl

theorem f64IsFinite_1e13 : f64IsFinite 0x3D3C25C268497682#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by decide)

theorem f64ValRat_1e13_le :
    f64ValRat 0x3D3C25C268497682#64 ≤ (1 - u64) * l0CardStopDeltaEff := by
  have hv : f64ValRat 0x3D3C25C268497682#64 ≤ pow2Z (-43) := by
    unfold f64ValRat f64MagRat
    rw [show f64Sign 0x3D3C25C268497682#64 = false from rfl,
      show f64Exp 0x3D3C25C268497682#64 = 979 from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, show (979 : Nat) ≠ 0 by decide]
    have hm : 2 ^ 52 + f64Mant 0x3D3C25C268497682#64 ≤ 2 ^ 53 := by
      have h1 : f64Mant 0x3D3C25C268497682#64 ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
        unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
      exact Nat.le_trans (Nat.add_le_add_left h1 (2 ^ 52)) (by decide)
    have hcast : ((2 ^ 52 + f64Mant 0x3D3C25C268497682#64 : Nat) : Rat) ≤ pow2Z 53 := by
      change _ ≤ pow2Z ((53 : Nat) : Int); rw [pow2Z_ofNat_eq 53]
      exact Rat.natCast_le_natCast.mpr hm
    have hmul := r_mr hcast (Rat.le_of_lt (pow2Z_pos ((979 : Nat) - 1075)))
    rw [← pow2Z_add] at hmul; exact r_tr hmul (pow2Z_le_of_le (by decide))
  have h1u : (3 / 4 : Rat) ≤ 1 - u64 := by
    rw [← r_nsub_q 1 1 4 3 rfl]
    exact r_sub Rat.le_refl (r_tr r_u128 (r_qle 1 128 1 4 rfl))
  have h43 : pow2Z (-43) ≤ (3 / 4) * l0CardStopDeltaEff := by
    unfold l0CardStopDeltaEff
    have hp : pow2Z (-43) = 1 / pow2Z 43 := by
      have h := pow2Z_add 43 (-43); have hpos := pow2Z_pos 43
      rw [show (43 : Int) + -43 = 0 by decide, pow2Z_zero] at h
      have h1 := congrArg ((pow2Z 43)⁻¹ * ·) h
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos), Rat.one_mul, Rat.mul_one,
        ← Rat.one_mul (pow2Z 43)⁻¹, ← Rat.div_def] at h1
    rw [hp]
    have h43v : pow2Z 43 = ((2 ^ 43 : Nat) : Rat) := by
      change pow2Z ((43 : Nat) : Int) = _; exact pow2Z_ofNat_eq 43
    rw [h43v]
    have hpos : (0 : Rat) < ((2 ^ 43 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
    have h4pos : (0 : Rat) < ((4 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
    have h10pos : (0 : Rat) < ((10000000000000 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
    have h40ne : ((4 : Nat) : Rat) * ((10000000000000 : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_mul_pos h4pos h10pos)
    rw [rat_div_le_iff hpos, show (3 / 4 : Rat) * (2 / 10000000000000) * ((2 ^ 43 : Nat) : Rat) =
      ((3 * 2 * 2 ^ 43 : Nat) : Rat) / ((4 * 10000000000000 : Nat) : Rat) by
        change ((3 : Nat) : Rat) / ((4 : Nat) : Rat) *
            (((2 : Nat) : Rat) / ((10000000000000 : Nat) : Rat)) * ((2 ^ 43 : Nat) : Rat) = _
        rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.natCast_mul, Rat.natCast_mul,
          Rat.natCast_mul]
        have hinv : ((4 : Nat) : Rat)⁻¹ * ((10000000000000 : Nat) : Rat)⁻¹ =
            (((4 : Nat) : Rat) * ((10000000000000 : Nat) : Rat))⁻¹ := by
          have hm : (((4 : Nat) : Rat) * ((10000000000000 : Nat) : Rat)) *
              (((4 : Nat) : Rat)⁻¹ * ((10000000000000 : Nat) : Rat)⁻¹) = 1 := by
            rw [show ((4 : Nat) : Rat) * ((10000000000000 : Nat) : Rat) *
                (((4 : Nat) : Rat)⁻¹ * ((10000000000000 : Nat) : Rat)⁻¹) =
              (((4 : Nat) : Rat) * ((4 : Nat) : Rat)⁻¹) *
                (((10000000000000 : Nat) : Rat) * ((10000000000000 : Nat) : Rat)⁻¹) by ac_rfl,
              Rat.mul_inv_cancel _ (Rat.ne_of_gt h4pos),
              Rat.mul_inv_cancel _ (Rat.ne_of_gt h10pos), Rat.mul_one]
          have h1 := congrArg ((((4 : Nat) : Rat) * ((10000000000000 : Nat) : Rat))⁻¹ * ·) hm
          rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ h40ne, Rat.one_mul, Rat.mul_one] at h1
        rw [← hinv]; ac_rfl,
      rat_le_div_iff (Rat.natCast_pos.mpr (by decide)), Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (by decide)
  have hnn : (0 : Rat) ≤ l0CardStopDeltaEff := rat_div_nonneg (by decide) (by decide)
  exact r_tr hv (r_tr h43 (r_mr h1u hnn))

theorem f64IsFinite_1e12 : f64IsFinite 0x3D719799812DEA11#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by decide)

theorem f64ValRat_1e12_bounds :
    l0CardMinNudge ≤ f64ValRat 0x3D719799812DEA11#64 ∧
    f64ValRat 0x3D719799812DEA11#64 ≤ pow2Z (-39) := by
  unfold f64ValRat f64MagRat
  rw [show f64Sign 0x3D719799812DEA11#64 = false from rfl,
    show f64Exp 0x3D719799812DEA11#64 = 983 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, show (983 : Nat) ≠ 0 by decide]
  have hmLo : 2 ^ 52 ≤ 2 ^ 52 + f64Mant 0x3D719799812DEA11#64 := Nat.le_add_right _ _
  have hmHi : 2 ^ 52 + f64Mant 0x3D719799812DEA11#64 ≤ 2 ^ 53 := by
    have h1 : f64Mant 0x3D719799812DEA11#64 ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
      unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact Nat.le_trans (Nat.add_le_add_left h1 (2 ^ 52)) (by decide)
  have hcLo : pow2Z 52 ≤ ((2 ^ 52 + f64Mant 0x3D719799812DEA11#64 : Nat) : Rat) := by
    change pow2Z ((52 : Nat) : Int) ≤ _; rw [pow2Z_ofNat_eq 52]
    exact Rat.natCast_le_natCast.mpr hmLo
  have hcHi : ((2 ^ 52 + f64Mant 0x3D719799812DEA11#64 : Nat) : Rat) ≤ pow2Z 53 := by
    change _ ≤ pow2Z ((53 : Nat) : Int); rw [pow2Z_ofNat_eq 53]
    exact Rat.natCast_le_natCast.mpr hmHi
  have h1 := r_mr hcLo (Rat.le_of_lt (pow2Z_pos ((983 : Nat) - 1075)))
  have h2 := r_mr hcHi (Rat.le_of_lt (pow2Z_pos ((983 : Nat) - 1075)))
  rw [← pow2Z_add] at h1 h2
  refine ⟨r_tr ?_ h1, r_tr h2 (pow2Z_le_of_le (by decide))⟩
  unfold l0CardMinNudge; exact pow2Z_le_of_le (by decide)

theorem ratPow_one_add_u64_le_two_24 {k : Nat} (hk : k ≤ 2 ^ 24) :
    ratPow (1 + u64) k ≤ 2 := by
  have hk24 : (k : Rat) ≤ pow2Z 24 := by
    change _ ≤ pow2Z ((24 : Nat) : Int); rw [pow2Z_ofNat_eq 24]
    exact Rat.natCast_le_natCast.mpr hk
  have hkU : (k : Rat) * u64 ≤ 1 / 2 := by
    have h1 := pow2Z_mul_le r_nn r_u hk24 u64_le_pow2Z (c := -1) (by decide)
    rwa [pow2Z_neg_one] at h1
  have hkLt1 : (k : Rat) * u64 < 1 :=
    rat_lt_of_le_of_lt hkU
      (by rw [Rat.div_lt_iff (r_nlt 0 2 rfl), Rat.one_mul]; exact r_nlt 1 2 rfl)
  have hgam := one_add_pow_sub_one_le_gamma r_u k hkLt1
  unfold highamGamma at hgam
  have hden : 0 < 1 - (k : Rat) * u64 := r_sub_pos hkLt1
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 1 := by
    rw [rat_div_le_iff hden, Rat.one_mul]
    refine r_le_sub_of_add ?_
    have h1 := r_add hkU hkU
    have hhalf2 : (1 / 2 : Rat) + 1 / 2 = 1 := by
      rw [← Rat.mul_one (1 / 2 : Rat), ← Rat.mul_add, r_nadd 1 1 2 rfl, r_qmul_n 1 2 2 1 rfl]
    rwa [hhalf2] at h1
  have h2 := r_ar (c := 1) (r_tr hgam hdiv)
  rwa [r_add_sub_cancel, r_nadd 1 1 2 rfl] at h2

theorem l0CardDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0CardDriftBound R 0 = 0 := by
  unfold l0CardDriftBound; rw [ratPow_zero, Rat.one_mul, show ((0 : Nat) : Rat) = 0 from rfl,
    Rat.zero_mul]

theorem l0CardDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) : l0CardDriftBound R t₁ ≤ l0CardDriftBound R t₂ := by
  unfold l0CardDriftBound
  have hp1 := ratPow_mono_of_ge_one r_1u_ge1 hle
  have hnn : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) R.M_r_nonneg) (r_mn (r_nle 0 2 rfl) r_e)
  have ht := r_mr (Rat.natCast_le_natCast.mpr hle) hnn
  exact rat_mul_le_mul (ratPow_nonneg r_1u_nn t₁) (r_mn r_nn hnn) hp1 ht

theorem cardMaxP_le_pow2Z14 {p : Nat} (hp : p ≤ l0CardMaxP) : (p : Rat) ≤ pow2Z 14 := by
  unfold l0CardMaxP at hp
  change _ ≤ pow2Z ((14 : Nat) : Int); rw [pow2Z_ofNat_eq 14]
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans hp (by decide))

theorem l0CardDriftBound_le_max {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {t : Nat} (ht : t ≤ 3 * p) :
    l0CardDriftBound R t ≤ l0CardDeltaRMax R := by
  have ht24 : t ≤ 2 ^ 24 :=
    Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left 3 hpM) (by decide))
  have hpow := ratPow_one_add_u64_le_two_24 ht24
  have hnn : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) R.M_r_nonneg) (r_mn (r_nle 0 2 rfl) r_e)
  have htR : (t : Rat) ≤ 4096 * (p : Rat) := by
    have h1 : (t : Rat) ≤ ((4096 * p : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans ht (Nat.mul_le_mul_right p (by decide : 3 ≤ 4096)))
    rwa [Rat.natCast_mul] at h1
  have hterm := r_mr htR hnn
  have hm := rat_mul_le_mul (ratPow_nonneg r_1u_nn t) (r_mn r_nn hnn) hpow hterm
  unfold l0CardDriftBound l0CardDeltaRMax
  refine r_tr hm ?_
  rw [Rat.mul_add, Rat.mul_add,
    show 2 * (4096 * (p : Rat) * (8 * u64 * R.M_r)) = 65536 * (p : Rat) * u64 * R.M_r by
      rw [show 2 * (4096 * (p : Rat) * (8 * u64 * R.M_r)) =
        (2 * 4096 * 8) * (p : Rat) * u64 * R.M_r by ac_rfl,
        r_nmul 2 4096 8192 rfl, r_nmul 8192 8 65536 rfl],
    show 2 * (4096 * (p : Rat) * (2 * eta64)) = 16384 * (p : Rat) * eta64 by
      rw [show 2 * (4096 * (p : Rat) * (2 * eta64)) =
        (2 * 4096 * 2) * (p : Rat) * eta64 by ac_rfl,
        r_nmul 2 4096 8192 rfl, r_nmul 8192 2 16384 rfl]]
  exact Rat.le_refl

theorem l0LeafDeltaR0_le_driftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0LeafDeltaR0 R ≤ l0CardDriftBound R (2 * p) := by
  have hpowGe1 : 1 ≤ ratPow (1 + u64) (2 * p) := by
    have h := ratPow_mono_of_ge_one r_1u_ge1 (Nat.zero_le (2 * p))
    rwa [ratPow_zero] at h
  have hnn : 0 ≤ ((2 * p : Nat) : Rat) * (8 * u64 * R.M_r + 2 * eta64) :=
    r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) R.M_r_nonneg) (r_mn (r_nle 0 2 rfl) r_e))
  have hm := r_1le_mul hpowGe1 hnn
  have hcast : ((2 * p : Nat) : Rat) = 2 * (p : Rat) := by simp [Rat.natCast_mul]
  have hpmr : 0 ≤ (p : Rat) * u64 * R.M_r := r_mn (r_mn r_nn r_u) R.M_r_nonneg
  unfold l0LeafDeltaR0 l0CardDriftBound; rw [hcast] at hm ⊢
  refine r_tr ?_ hm
  rw [Rat.mul_add, show 2 * (p : Rat) * (8 * u64 * R.M_r) = 16 * ((p : Rat) * u64 * R.M_r) by
      rw [show 2 * (p : Rat) * (8 * u64 * R.M_r) = (2 * 8) * ((p : Rat) * u64 * R.M_r) by ac_rfl,
        r_nmul 2 8 16 rfl],
    show 2 * (p : Rat) * (2 * eta64) = 4 * (p : Rat) * eta64 by
      rw [show 2 * (p : Rat) * (2 * eta64) = (2 * 2) * (p : Rat) * eta64 by ac_rfl,
        r_nmul 2 2 4 rfl],
    show 4 * (p : Rat) * u64 * R.M_r = 4 * ((p : Rat) * u64 * R.M_r) by ac_rfl]
  exact r_ar (r_mr (r_nle 4 16 rfl) hpmr)

/-- Self-contained `p ≤ 16384` (`2^14`) power-of-two regime envelope (replaces
`l0_regime_pow2_bounds` which capped `p ≤ 4096`). -/
theorem l0_card_base_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) :
    R.M_r ≤ pow2Z 415 ∧
    l0LeafDeltaR0 R ≤ pow2Z 379 ∧
    l0LeafDeltaRMax R ≤ pow2Z 382 ∧
    l0LeafMrHat R ≤ pow2Z 416 ∧
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 636 ∧
    R.δ_diag ≤ pow2Z 607 := by
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  have hMx2 : ratSq R.M_X ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMX R.hMX R.hNoOverflow.1 R.hNoOverflow.1 (c := 400) (by decide)
  have hnMx2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    pow2Z_mul_le r_nn (ratSq_nonneg _) hn20 hMx2 (c := 420) (by decide)
  have hcmax421 : R.c_max ≤ pow2Z 421 := by
    unfold BwenBoxRegime.c_max
    exact pow2Z_sum_le hnMx2 R.hNoOverflow.2.2.2.2.1 (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
  have hMxMb : R.M_X * R.M_β ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 (c := 400) (by decide)
  have hpMxMb : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 414 := by
    rw [Rat.mul_assoc (p : Rat)]
    exact pow2Z_mul_le r_nn (r_mn R.hMX R.hMβ) hp14 hMxMb (c := 414) (by decide)
  have hMr415 : R.M_r ≤ pow2Z 415 := by
    unfold BwenBoxRegime.M_r
    exact pow2Z_sum_le R.hNoOverflow.2.1 hpMxMb (k := 414) (c := 415)
      (by decide) (by decide) (by decide)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le r_nn r_u hp14 u64_le_pow2Z (c := -39) (by decide)
  have hpuMr : (p : Rat) * u64 * R.M_r ≤ pow2Z 376 :=
    pow2Z_mul_le (r_mn r_nn r_u) R.M_r_nonneg hpu hMr415 (c := 376) (by decide)
  have hpeta : (p : Rat) * eta64 ≤ pow2Z (-1061) :=
    pow2Z_mul_le r_nn r_e hp14 eta64_le_pow2Z (c := -1061) (by decide)
  have hδr0 : l0LeafDeltaR0 R ≤ pow2Z 379 := by
    unfold l0LeafDeltaR0
    have h1 : 4 * (p : Rat) * u64 * R.M_r ≤ pow2Z 378 := by
      rw [Rat.mul_assoc 4, Rat.mul_assoc 4]; exact r_p2_scale 4 2 376 378 hpuMr rfl rfl
    have h2 : 4 * (p : Rat) * eta64 ≤ pow2Z (-1059) := by
      rw [Rat.mul_assoc 4]; exact r_p2_scale 4 2 (-1061) (-1059) hpeta rfl rfl
    exact pow2Z_sum_le h1 h2 (k := 378) (c := 379) (by decide) (by decide) (by decide)
  have hδrMax : l0LeafDeltaRMax R ≤ pow2Z 382 := by
    unfold l0LeafDeltaRMax
    have h1 : 24 * (p : Rat) * u64 * R.M_r ≤ pow2Z 381 := by
      rw [Rat.mul_assoc 24, Rat.mul_assoc 24]; exact r_p2_scale 24 5 376 381 hpuMr rfl rfl
    have h2 : 12 * (p : Rat) * eta64 ≤ pow2Z (-1057) := by
      rw [Rat.mul_assoc 12]; exact r_p2_scale 12 4 (-1061) (-1057) hpeta rfl rfl
    exact pow2Z_sum_le h1 h2 (k := 381) (c := 382) (by decide) (by decide) (by decide)
  have hMrHat416 : l0LeafMrHat R ≤ pow2Z 416 := by
    unfold l0LeafMrHat
    exact pow2Z_sum_le hMr415 hδrMax (k := 415) (c := 416) (by decide) (by decide) (by decide)
  have hδcol389 : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have h1 := pow2Z_mul_le r_nn r_u hn20 u64_le_pow2Z (c := -33) (by decide)
    have h2 := pow2Z_mul_le (r_mn r_nn r_u) (r_mn r_nn (ratSq_nonneg _)) h1 hnMx2 (c := 387)
      (by decide)
    have h3' : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by
      rw [show 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X =
        2 * ((n : Rat) * u64 * ((n : Rat) * ratSq R.M_X)) by ac_rfl]
      exact pow2Z_two_mul_le h2 (c := 388) (by decide)
    have h4 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
      have ha := pow2Z_mul_le r_nn r_e hn20 eta64_le_pow2Z (c := -1055) (by decide)
      rw [Rat.mul_assoc 2]; exact pow2Z_two_mul_le ha (c := -1054) (by decide)
    exact pow2Z_sum_le h3' h4 (k := 388) (c := 389) (by decide) (by decide) (by decide)
  have hMg636 : R.M_g ≤ pow2Z 636 := by
    unfold BwenBoxRegime.M_g
    have h1 := pow2Z_mul_le (r_mn r_nn (ratSq_nonneg _)) R.hMβ hnMx2 R.hNoOverflow.2.2.1 (c := 620)
      (by decide)
    have h2a := pow2Z_mul_le r_nn R.hMX hn20 R.hNoOverflow.1 (c := 220) (by decide)
    have h2 := pow2Z_mul_le (r_mn r_nn R.hMX) R.M_r_nonneg h2a hMr415 (c := 635) (by decide)
    exact pow2Z_sum_le h1 h2 (k := 635) (c := 636) (by decide) (by decide) (by decide)
  have hδdiag607 : R.δ_diag ≤ pow2Z 607 := by
    unfold BwenBoxRegime.δ_diag
    have h1' := r_tr (r_mr r_1u_le2 R.δ_col_nonneg)
      (pow2Z_two_mul_le hδcol389 (c := 390) (by decide))
    have h2 := pow2Z_mul_le (r_mn r_1u_nn R.δ_col_nonneg) R.hMβ h1' R.hNoOverflow.2.2.1 (c := 590)
      (by decide)
    have h3a := pow2Z_mul_le r_u (r_mn r_nn (ratSq_nonneg _)) u64_le_pow2Z hnMx2 (c := 367)
      (by decide)
    have h3 := pow2Z_mul_le (r_mn r_u (r_mn r_nn (ratSq_nonneg _))) R.hMβ h3a R.hNoOverflow.2.2.1
      (c := 567) (by decide)
    have h3' : u64 * (n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 567 := by
      rwa [← Rat.mul_assoc u64 (n : Rat) (ratSq R.M_X)] at h3
    have h4 := pow2Z_sum_le h2 h3' (k := 590) (c := 591) (by decide) (by decide) (by decide)
    exact pow2Z_sum_le h4 eta64_le_pow2Z (k := 591) (c := 607) (by decide) (by decide) (by decide)
  exact ⟨hMr415, hδr0, hδrMax, hMrHat416, hnMx2, hcmax421, hδcol389, hMg636, hδdiag607⟩

theorem l0_card_regime_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) :
    R.M_r ≤ pow2Z 415 ∧
    l0CardDeltaRMax R ≤ pow2Z 393 ∧
    l0CardMrHat R ≤ pow2Z 416 ∧
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 636 ∧
    l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag ≤ pow2Z 623 ∧
    l0CardDeltaC R ≤ pow2Z 625 ∧
    R.M_g + l0CardDeltaC R ≤ pow2Z 637 := by
  have ⟨hMr415, _, _, _, hnMX2_420, hcmax421, hδcol389, hMg636, hδdiag⟩ :=
    l0_card_base_pow2_bounds R hpM
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le r_nn r_nn hn20 hn20 (c := 40) (by decide)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le r_nn r_u hp14 u64_le_pow2Z (c := -39) (by decide)
  have hpuMr : (p : Rat) * u64 * R.M_r ≤ pow2Z 376 :=
    pow2Z_mul_le (r_mn r_nn r_u) R.M_r_nonneg hpu hMr415 (c := 376) (by decide)
  have hδrm393 : l0CardDeltaRMax R ≤ pow2Z 393 := by
    unfold l0CardDeltaRMax
    have h1 : 65536 * (p : Rat) * u64 * R.M_r ≤ pow2Z 392 := by
      rw [Rat.mul_assoc 65536, Rat.mul_assoc 65536]; exact r_p2_scale 65536 16 376 392 hpuMr rfl rfl
    have h2 : 16384 * (p : Rat) * eta64 ≤ pow2Z (-1047) := by
      have hpeta := pow2Z_mul_le r_nn r_e hp14 eta64_le_pow2Z (c := -1061) (by decide)
      rw [Rat.mul_assoc 16384]; exact r_p2_scale 16384 14 (-1061) (-1047) hpeta rfl rfl
    exact pow2Z_sum_le h1 h2 (k := 392) (c := 393) (by decide) (by decide) (by decide)
  have hMrHat416 : l0CardMrHat R ≤ pow2Z 416 := by
    unfold l0CardMrHat
    exact pow2Z_sum_le hMr415 hδrm393 (k := 415) (c := 416) (by decide) (by decide) (by decide)
  have hδnn : 0 ≤ l0CardDeltaRMax R := by
    unfold l0CardDeltaRMax
    exact r_an (r_mn (r_mn (r_mn (r_nle 0 65536 rfl) r_nn) r_u) R.M_r_nonneg)
      (r_mn (r_mn (r_nle 0 16384 rfl) r_nn) r_e)
  have hmrhNN : 0 ≤ l0CardMrHat R := r_an R.M_r_nonneg hδnn
  have hδdot : l0CardDeltaDot R ≤ pow2Z 605 := by
    unfold l0CardDeltaDot
    have h1 := pow2Z_mul_le (r_mn r_nn r_nn) r_u hn2 u64_le_pow2Z (c := -13) (by decide)
    have h2 := pow2Z_mul_le (r_mn (r_mn r_nn r_nn) r_u) R.hMX h1 R.hNoOverflow.1 (c := 187)
      (by decide)
    have h3 := pow2Z_mul_le (r_mn (r_mn (r_mn r_nn r_nn) r_u) R.hMX) hmrhNN h2 hMrHat416 (c := 603)
      (by decide)
    have h4' : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0CardMrHat R ≤ pow2Z 604 := by
      rw [Rat.mul_assoc 2, Rat.mul_assoc 2, Rat.mul_assoc 2, Rat.mul_assoc 2]
      exact pow2Z_two_mul_le h3 (c := 604) (by decide)
    have h5 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
      have ha := pow2Z_mul_le r_nn r_e hn20 eta64_le_pow2Z (c := -1055) (by decide)
      rw [Rat.mul_assoc 2]; exact pow2Z_two_mul_le ha (c := -1054) (by decide)
    exact pow2Z_sum_le h4' h5 (k := 604) (c := 605) (by decide) (by decide) (by decide)
  have hδdrift : l0CardDeltaDrift R ≤ pow2Z 613 := by
    unfold l0CardDeltaDrift
    have h1 := pow2Z_mul_le r_nn R.hMX hn20 R.hNoOverflow.1 (c := 220) (by decide)
    exact pow2Z_mul_le (r_mn r_nn R.hMX) hδnn h1 hδrm393 (c := 613) (by decide)
  have hsum623 : l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag ≤ pow2Z 623 := by
    have h1 := pow2Z_sum_le hδdot hδdrift (k := 613) (c := 614) (by decide) (by decide) (by decide)
    exact pow2Z_sum_le h1 hδdiag (k := 614) (c := 623) (by decide) (by decide) (by decide)
  have hδc625 : l0CardDeltaC R ≤ pow2Z 625 := by
    unfold l0CardDeltaC
    have ha : 0 ≤ l0CardDeltaDot R := by
      unfold l0CardDeltaDot
      exact r_an (r_mn (r_mn (r_mn (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_nn) r_u) R.hMX) hmrhNN)
        (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_e)
    have hb : 0 ≤ l0CardDeltaDrift R := r_mn (r_mn r_nn R.hMX) hδnn
    have hc : 0 ≤ R.δ_diag := by
      unfold BwenBoxRegime.δ_diag
      exact r_an (r_an (r_mn (r_mn r_1u_nn R.δ_col_nonneg) R.hMβ)
        (r_mn (r_mn (r_mn r_u r_nn) (ratSq_nonneg R.M_X)) R.hMβ)) r_e
    have h1' := r_tr (r_mr r_1u_le2 (r_an (r_an ha hb) hc))
      (pow2Z_two_mul_le hsum623 (c := 624) (by decide))
    have h2 := pow2Z_mul_le r_u R.M_g_nonneg u64_le_pow2Z hMg636 (c := 583) (by decide)
    exact pow2Z_sum_le h1' h2 (k := 624) (c := 625) (by decide) (by decide) (by decide)
  have hMgdc637 : R.M_g + l0CardDeltaC R ≤ pow2Z 637 :=
    pow2Z_sum_le hMg636 hδc625 (k := 636) (c := 637) (by decide) (by decide) (by decide)
  exact ⟨hMr415, hδrm393, hMrHat416, hnMX2_420, hcmax421, hδcol389, hMg636,
    hsum623, hδc625, hMgdc637⟩

/-! ## 2. Multi-Sweep Coordinate Step (`curv`, `g`, `prox`, `delta`, `ad`) & Residual Update -/

private theorem card_coord_xunc_props {gW curvW lpW lnW xuncW : BitVec 64} {Mg : Rat}
    (hgF : f64IsFinite gW = true) (hcurvF : f64IsFinite curvW = true)
    (hlpF : f64IsFinite lpW = true) (hlnF : f64IsFinite lnW = true)
    (hlpNN : 0 ≤ f64ValRat lpW) (hlnNN : 0 ≤ f64ValRat lnW)
    (hcurvPos : 0 < f64ValRat curvW) (hcurv201 : pow2Z (-201) ≤ f64ValRat curvW)
    (hgAbsLe : (f64ValRat gW).abs ≤ Mg) (hMg637 : Mg ≤ pow2Z 637)
    (hBrPos : f64ValRat lpW < f64ValRat gW →
      ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW)
    (hBrNeg : ¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
      ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
          (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
        floatResultRel .d (UnpackedFloat.div .binary64
          (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW)
    (hBrZero : ¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
      xuncW = 0#64) :
    f64IsFinite xuncW = true ∧
    (f64ValRat lpW < f64ValRat gW →
      f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
    (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
      f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
    (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
      f64ValRat xuncW = 0) := by
  have hcurvNe : f64ValRat curvW ≠ 0 := Rat.ne_of_gt hcurvPos
  have hdivFinOf : ∀ (numW : BitVec 64), f64IsFinite numW = true →
      (f64ValRat numW).abs ≤ pow2Z 638 → f64IsFinite (f64Div numW curvW) = true :=
    fun numW hnumF hnumAbs => by
      have ⟨_, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
      refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
      have hqAbs : (f64ValRat numW / f64ValRat curvW).abs =
          (f64ValRat numW).abs / f64ValRat curvW := by
        have hm := rat_abs_mul (f64ValRat numW / f64ValRat curvW) (f64ValRat curvW)
        rw [r_abs_nn (Rat.le_of_lt hcurvPos),
          show f64ValRat numW / f64ValRat curvW * f64ValRat curvW = f64ValRat numW by
            rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hcurvNe, Rat.mul_one]] at hm
        have h := congrArg (· / f64ValRat curvW) hm
        rw [Rat.mul_div_cancel hcurvNe] at h; exact h.symm
      rw [hqAbs]
      have hinv := rat_one_div_le_one_div (pow2Z_pos (-201)) hcurv201
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (rat_div_nonneg (r_nle 0 1 rfl) hcurvPos) hnumAbs hinv
      have hpowEq : pow2Z 638 * (1 / pow2Z (-201)) = pow2Z 839 := by
        have hp := pow2Z_add 839 (-201)
        have hne : pow2Z (-201) ≠ 0 := Rat.ne_of_gt (pow2Z_pos (-201))
        rw [show (839 : Int) + -201 = 638 by decide] at hp
        rw [r_mul_one_div, hp, Rat.mul_div_cancel hne]
      rw [r_mul_one_div, hpowEq] at hmul; exact pow2Z_le_lt_maxFinP hmul (by decide)
  have h638 : 2 * pow2Z 637 = pow2Z 638 := by rw [← pow2Z_add_one]; rfl
  by_cases h1 : f64ValRat lpW < f64ValRat gW
  · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
    have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
    have hnumEq : numW = f64Sub gW lpW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
    have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ Mg := by
      have hsub0 : 0 ≤ f64ValRat gW - f64ValRat lpW := r_sub_nn (Rat.le_of_lt h1)
      rw [r_abs_nn hsub0, Rat.sub_right_le_iff_le_add]
      exact r_tr (rat_abs_le_iff.mp hgAbsLe).2 (r_le_add_r hlpNN)
    have hnumF : f64IsFinite (f64Sub gW lpW) = true :=
      f64IsFinite_of_nearestOrOverflow_lt hnumNO
        (pow2Z_le_lt_maxFinP (r_tr hnumExAbs hMg637) (by decide))
    have hnumRelErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
    have hnumAbs636 : (f64ValRat (f64Sub gW lpW)).abs ≤ pow2Z 638 := by
      have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW))
        (f64ValRat gW - f64ValRat lpW)
      rw [r_add_sub_cancel] at ht
      have h1a := r_tr ht (r_ar hnumRelErr)
      rw [show u64 * (f64ValRat gW - f64ValRat lpW).abs + (f64ValRat gW - f64ValRat lpW).abs =
        (1 + u64) * (f64ValRat gW - f64ValRat lpW).abs by
        rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at h1a
      rw [← h638]
      exact r_tr h1a (rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le2 (r_tr hnumExAbs hMg637))
    have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
    rw [hnumEq] at hdivRel
    have hxEq : xuncW = f64Div (f64Sub gW lpW) curvW :=
      floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
    exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun _ => ⟨hnumF, hxEq⟩,
      fun h => absurd h1 h, fun h => absurd h1 h⟩
  · by_cases h2 : f64ValRat gW < -f64ValRat lnW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
      have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
      have hnumEq : numW = f64Add gW lnW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
      have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ Mg := by
        have hlt0 : f64ValRat gW + f64ValRat lnW < 0 := by
          have h := Rat.add_lt_add_right (c := f64ValRat lnW).mpr h2
          rwa [Rat.neg_add_cancel] at h
        rw [rat_abs_eq, ite_eq_right (Rat.not_le.mpr hlt0), Rat.neg_add]
        have hnegLe : -f64ValRat gW ≤ Mg := by
          have h := Rat.neg_le_neg (rat_abs_le_iff.mp hgAbsLe).1; rwa [Rat.neg_neg] at h
        have hlnNeg : -f64ValRat lnW ≤ 0 := by
          have h := Rat.neg_le_neg hlnNN; rwa [Rat.neg_zero] at h
        have h3 := r_add hnegLe hlnNeg; rwa [Rat.add_zero] at h3
      have hnumF : f64IsFinite (f64Add gW lnW) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hnumNO
          (pow2Z_le_lt_maxFinP (r_tr hnumExAbs hMg637) (by decide))
      have hnumRelErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
      have hnumAbs636 : (f64ValRat (f64Add gW lnW)).abs ≤ pow2Z 638 := by
        have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW))
          (f64ValRat gW + f64ValRat lnW)
        rw [r_add_sub_cancel] at ht
        have h1a := r_tr ht (r_ar hnumRelErr)
        rw [show u64 * (f64ValRat gW + f64ValRat lnW).abs + (f64ValRat gW + f64ValRat lnW).abs =
          (1 + u64) * (f64ValRat gW + f64ValRat lnW).abs by
          rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]] at h1a
        rw [← h638]
        exact r_tr h1a (rat_mul_le_mul r_1u_nn (rat_abs_nonneg _) r_1u_le2 (r_tr hnumExAbs hMg637))
      have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF hcurvNe
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div (f64Add gW lnW) curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun h => absurd h h1,
        fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
    · rw [hBrZero h1 h2]
      exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
        fun _ _ => f64ValRat_zero⟩

private theorem card_coord_delta_abs {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (j : Fin p) {β : RVec p} {boldW bnewW deltaW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true) (hβjAbs : (β j).abs ≤ R.M_β)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW) :
    let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
    f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
    (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW := by
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨r_tr h1 hbnewBox.1, r_tr hbnewBox.2 h2⟩
  have hdF : f64IsFinite deltaW = true := by
    rw [hdEq]; refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have h1 : (f64ValRat boldW - f64ValRat bnewW).abs ≤ 2 * R.M_β := by
      rw [hboldV, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
      exact r_tr (r_abs_sub_le _ _) (r_add hβjAbs hbnewAbs)
    exact pow2Z_le_lt_maxFinP
      (r_tr h1 (pow2Z_two_mul_le R.hNoOverflow.2.2.1 (c := 201) (by decide))) (by decide)
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdF)
  rw [← hdEq, hboldV] at hdRelErr
  have hsym : (β j - f64ValRat bnewW).abs = (f64ValRat bnewW - β j).abs := by
    rw [← r_neg_sub, rat_abs_neg]
  have htri := rat_abs_add_le (f64ValRat deltaW) (β j - f64ValRat bnewW - f64ValRat deltaW)
  rw [show f64ValRat deltaW + (β j - f64ValRat bnewW - f64ValRat deltaW) =
    β j - f64ValRat bnewW by rw [Rat.add_comm, r_add_sub_cancel]] at htri
  have hsym2 : (β j - f64ValRat bnewW - f64ValRat deltaW).abs =
      (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs := by
    rw [← r_neg_sub, rat_abs_neg]
  rw [hsym2] at htri
  refine ⟨hdF, by rw [f64IsFinite_fabs]; exact hdF, ?_⟩
  rw [f64ValRat_fabs]
  have h1 := r_tr htri (r_al hdRelErr)
  rw [hsym] at h1
  have h2 := r_sub h1 (Rat.le_refl (a := u64 * (f64ValRat bnewW - β j).abs))
  rwa [show (f64ValRat bnewW - β j).abs - u64 * (f64ValRat bnewW - β j).abs =
      (1 - u64) * (f64ValRat bnewW - β j).abs by rw [r_sub_mul, Rat.one_mul],
    show (f64ValRat deltaW).abs + u64 * (f64ValRat bnewW - β j).abs -
      u64 * (f64ValRat bnewW - β j).abs = (f64ValRat deltaW).abs by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]] at h2

theorem l0_card_coord_curv_g_prox {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {t : Nat} (ht : t ≤ 3 * p)
    {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β)
    (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0CardDriftBound R t)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2bW) (unpackFloat .d xrW)) gW) :
    (f64IsFinite curvW = true ∧ R.ρMin / 2 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0CardDeltaC R) ∧
    (∀ (xuncW bnewW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW →
        ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        xuncW = 0#64) →
      (let b1 := if fcmpLeaf .lt .d xuncW loW then loW else xuncW
       bnewW = if fcmpLeaf .gt .d b1 hiW then hiW else b1) →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0CardEpsCoord R ∧
      ∀ (deltaW : BitVec 64),
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
        let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
        f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
        (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW) := by
  have hBds := l0_card_regime_pow2_bounds R hpM
  have ⟨_, _, _, hnMX2_420, hcmax421, hδcol389, hMg634, hsum619, _, hMgdc635⟩ := hBds
  have hρ200 : pow2Z (-200) ≤ R.ρMin := hcMinEq ▸ R.hNoOverflow.2.2.2.2.2.1
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn R.hMX]; exact R.hX i j
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    unfold ratSq; exact r_abs_nn (ratSq_nonneg (B.X i j))
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err; unfold BwenBoxRegime.δ_col
    have hm : 2 * (n : Rat) * u64 * B.colSq j ≤ 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) :=
      r_ml hcolLe (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_u)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_X) =
      2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
    exact r_tr hx2Err (r_ar hm)
  have hcurvLe : B.curv j ≤ R.c_max := r_add hcolLe (R.hrhoHi j)
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := r_an hx2NN (hrhoV ▸ B.hrho j)
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    have h1 := r_al (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
    rw [show B.colSq j + (f64ValRat x2W - B.colSq j) = f64ValRat x2W by
      rw [Rat.add_comm, r_add_sub_cancel]] at h1
    exact r_tr h1 (r_ar hcolLe)
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    rw [hrhoV]
    have h1 := r_al (c := B.colSq j) (rat_abs_le_iff.mp hx2δcol).2
    rw [show B.colSq j + (f64ValRat x2W - B.colSq j) = f64ValRat x2W by
      rw [Rat.add_comm, r_add_sub_cancel]] at h1
    have h2 := r_ar (c := B.rho j) h1
    rw [show B.colSq j + R.δ_col + B.rho j = B.curv j + R.δ_col by
      unfold BwenProblem.curv; ac_rfl] at h2
    exact r_tr h2 (r_ar hcurvLe)
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]; refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [r_abs_nn hcurvSumNN]
    exact pow2Z_le_lt_maxFinP
      (r_tr hcurvSumLe (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422)
        (by decide) (by decide) (by decide))) (by decide)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, r_abs_nn hcurvSumNN] at hcurvRelErr
  have hcurvLo : R.ρMin / 2 ≤ f64ValRat curvW := by
    have hsumGe : R.ρMin ≤ f64ValRat x2W + f64ValRat rhoW := by
      rw [hrhoV]; exact r_tr (R.hrhoLo j) (r_le_add_l hx2NN)
    have h1u : (1 / 2 : Rat) ≤ 1 - u64 := by
      rw [← r_nsub_q 1 1 2 1 rfl]; exact r_sub Rat.le_refl u64_le_half
    have hm := rat_mul_le_mul (r_qnn 1 2 rfl) (Rat.le_of_lt hρPos) h1u hsumGe
    have hlo := r_al (c := f64ValRat x2W + f64ValRat rhoW) (rat_abs_le_iff.mp hcurvRelErr).1
    rw [show f64ValRat x2W + f64ValRat rhoW +
        (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW)) = f64ValRat curvW by
        rw [Rat.add_comm, r_add_sub_cancel],
      show f64ValRat x2W + f64ValRat rhoW + -(u64 * (f64ValRat x2W + f64ValRat rhoW)) =
        (1 - u64) * (f64ValRat x2W + f64ValRat rhoW) by
        rw [r_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg]] at hlo
    rw [show (1 / 2 : Rat) * R.ρMin = R.ρMin / 2 by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]] at hm
    exact r_tr hm hlo
  have hcurvPos : 0 < f64ValRat curvW :=
    rat_lt_of_lt_of_le (rat_div_pos hρPos (r_nlt 0 2 rfl)) hcurvLo
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW))
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j)
    rw [r_sub_tri, show (f64ValRat x2W + f64ValRat rhoW) - B.curv j = f64ValRat x2W - B.colSq j by
      rw [hrhoV]; unfold BwenProblem.curv
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        show f64ValRat x2W + B.rho j + (-B.colSq j + -B.rho j) =
          f64ValRat x2W + -B.colSq j + (B.rho j + -B.rho j) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_zero]] at htri
    have hm := r_ml hcurvSumLe r_u
    unfold BwenBoxRegime.δ_a
    refine r_tr htri (r_tr (r_add (r_tr hcurvRelErr hm) hx2δcol) ?_)
    rw [Rat.mul_add, Rat.add_mul, Rat.one_mul,
      show u64 * R.c_max + u64 * R.δ_col + R.δ_col = R.δ_col + u64 * R.δ_col + u64 * R.c_max by
        ac_rfl]
    exact Rat.le_refl
  have hδtLe : l0CardDriftBound R t ≤ l0CardDeltaRMax R := l0CardDriftBound_le_max R hpM ht
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0CardMrHat R := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [r_add_sub_cancel] at htri
    unfold l0CardMrHat; rw [Rat.add_comm R.M_r]
    exact r_tr htri (r_add (r_tr (hrDrift i) hδtLe) (regime_res_abs_le_Mr R hβBox i).2)
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0CardMrHat R := by
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ l0CardDeltaDot R := by
    unfold l0CardDeltaDot
    have hm : 2 * (n : Rat) * u64 * finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
        2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0CardMrHat R) :=
      r_ml hxrAbsSum (r_mn (r_mn (r_nle 0 2 rfl) r_nn) r_u)
    rw [show 2 * (n : Rat) * u64 * ((n : Rat) * R.M_X * l0CardMrHat R) =
      2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0CardMrHat R by ac_rfl] at hm
    exact r_tr hxrErr (r_ar hm)
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ l0CardDeltaDrift R := by
    unfold BwenProblem.corr dot BwenProblem.col l0CardDeltaDrift
    rw [← finSum_sub, finSum_congr (g := fun i => B.X i j * (rVec i - B.res β i))
      (fun i => (r_mul_sub _ _ _).symm)]
    refine r_tr (finSum_abs_le _) ?_
    rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (r_tr (hrDrift i) hδtLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, r_abs_nn hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]; refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 := pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_mul_le (r_an (r_mn r_nn (ratSq_nonneg R.M_X)) R.δ_col_nonneg) R.hMβ
      h1 R.hNoOverflow.2.2.1 (c := 621) (by decide)
    exact pow2Z_le_lt_maxFinP (r_tr hx2bProdAbs h2) (by decide)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW)
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j)
    rw [r_sub_tri] at htri
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, ← r_sub_mul, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have hm := r_ml hx2bProdAbs r_u
    unfold BwenBoxRegime.δ_diag
    refine r_tr htri (r_tr (r_add (r_tr hx2bMix (r_ar hm)) hdiff) ?_)
    rw [Rat.add_mul ((n : Rat) * ratSq R.M_X), Rat.mul_add u64, Rat.add_mul (1 : Rat),
      Rat.one_mul, Rat.add_mul (R.δ_col)]
    rw [show u64 * ((n : Rat) * ratSq R.M_X * R.M_β) + u64 * (R.δ_col * R.M_β) + eta64 +
          R.δ_col * R.M_β =
        (R.δ_col * R.M_β + u64 * R.δ_col * R.M_β) + u64 * (n : Rat) * ratSq R.M_X * R.M_β +
          eta64 by ac_rfl]
    exact Rat.le_refl
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g := by
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, r_abs_nn hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col; refine r_tr (finSum_abs_le _) ?_
      rw [Rat.mul_assoc (n : Rat), ← finSum_const (n := n)]
      refine finSum_le fun i => by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (regime_res_abs_le_Mr R hβBox i).2
    unfold BwenBoxRegime.M_g
    exact r_tr (rat_abs_add_le _ _) (r_add h1 h2)
  have hgSumErr : (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)).abs ≤
      l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag := by
    have h1 := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    have h2 := rat_abs_add_le (f64ValRat xrW - B.corr β j) (f64ValRat x2bW - B.colSq j * β j)
    rw [r_sub_tri] at h1
    rw [show f64ValRat xrW - B.corr β j + (f64ValRat x2bW - B.colSq j * β j) =
      f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at h2
    exact r_tr h2 (r_add (r_tr h1 (r_add hxrDotErr hxrDriftErr)) hx2bDiagErr)
  have hgSumAbs : (f64ValRat x2bW + f64ValRat xrW).abs ≤
      R.M_g + (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) := by
    have ht := rat_abs_add_le (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [r_add_sub_cancel] at ht; rw [Rat.add_comm R.M_g]
    exact r_tr ht (r_add hgSumErr hgExAbs)
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hx2bF hxrF
  have hgEq : gW = f64Add x2bW xrW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]; refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    exact pow2Z_le_lt_maxFinP
      (r_tr hgSumAbs (pow2Z_sum_le hMg634 hsum619 (k := 636) (c := 637)
        (by decide) (by decide) (by decide))) (by decide)
  have hgRelErr := fadd_exact_subnormal_relErr hx2bF hxrF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0CardDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW))
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
    rw [r_sub_tri] at ht
    have hm := r_ml hgSumAbs r_u
    unfold l0CardDeltaC
    refine r_tr ht (r_tr (r_add (r_tr hgRelErr hm) hgSumErr) ?_)
    rw [Rat.mul_add u64, Rat.add_mul (1 : Rat), Rat.one_mul]
    rw [show u64 * R.M_g + u64 * (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) +
          (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) =
        l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag +
          u64 * (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) + u64 * R.M_g by ac_rfl]
    exact Rat.le_refl
  have hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0CardDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [r_add_sub_cancel] at ht; rw [Rat.add_comm R.M_g]
    exact r_tr ht (r_add hgErr hgExAbs)
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF, hgErr⟩,
    fun xuncW bnewW hBrPos hBrNeg hBrZero hbnewDef => ?_⟩
  have hcurv201 : pow2Z (-201) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) / 2 = pow2Z (-201) := by
      rw [show (-200 : Int) = (-201) + 1 by decide, pow2Z_add_one, Rat.mul_comm,
        Rat.mul_div_cancel (Rat.ne_of_gt (r_nlt 0 2 rfl))]
    exact r_tr (h2 ▸ rat_div_le_div_of_nonneg_right hρ200 (r_nlt 0 2 rfl)) hcurvLo
  have hxuncRes := card_coord_xunc_props hgF hcurvF hlpF hlnF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) hcurvPos hcurv201 hgAbsLe hMgdc635
    hBrPos hBrNeg hBrZero
  have hxuncF := hxuncRes.1
  dsimp only at hbnewDef
  have hbnewF : f64IsFinite bnewW = true := by rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    have hboxW : f64ValRat loW ≤ f64ValRat hiW := by rw [hloV, hhiV]; exact B.hbox j
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true =>
          have hgt := (fcmpLeaf_eq_rat_gt hloF hhiF).mp h
          exact absurd hboxW (Rat.not_le.mpr hgt)
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncRes.2 hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hbnewErr : (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0CardEpsCoord R := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2
    have htEq : ratClamp (B.lo j) (B.hi j)
        (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j) / B.curv j) =
        B.coordTarget β j := rfl
    rw [htEq] at h2
    have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤
        R.M_g + l0CardDeltaC R :=
      r_tr (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
    have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
        R.M_g := r_tr (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have hδcNN : 0 ≤ l0CardDeltaC R := r_tr (rat_abs_nonneg _) hgErr
    have h2uNN : 0 ≤ (2 + u64) * u64 := r_mn (r_an (r_nle 0 2 rfl) r_u) r_u
    have hinvC := rat_one_div_le_one_div (rat_div_pos hρPos (r_nlt 0 2 rfl)) hcurvLo
    have hnum1 : (2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0CardDeltaC R ≤ (2 + u64) * u64 * (R.M_g + l0CardDeltaC R) + l0CardDeltaC R :=
      r_ar (r_ml hsCLe h2uNN)
    have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0CardDeltaC R) / f64ValRat curvW ≤
        ((2 + u64) * u64 * (R.M_g + l0CardDeltaC R) + l0CardDeltaC R) / (R.ρMin / 2) := by
      have hm := rat_mul_le_mul (r_an (r_mn h2uNN (rat_abs_nonneg _)) hδcNN)
        (rat_div_nonneg (r_nle 0 1 rfl) hcurvPos) hnum1 hinvC
      rwa [r_mul_one_div, r_mul_one_div] at hm
    have hdenProd : (R.ρMin / 2) * R.ρMin ≤ f64ValRat curvW * B.curv j :=
      rat_mul_le_mul (rat_div_nonneg (Rat.le_of_lt hρPos) (r_nlt 0 2 rfl))
        (Rat.le_of_lt hρPos) hcurvLo (hcMinEq ▸ R.hcurvLo j)
    have hinvCD := rat_one_div_le_one_div
      (rat_mul_pos (rat_div_pos hρPos (r_nlt 0 2 rfl)) hρPos) hdenProd
    have hnum2 := r_mr hsExLe R.δ_a_nonneg
    have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) ≤ R.M_g * R.δ_a / ((R.ρMin / 2) * R.ρMin) := by
      have hm := rat_mul_le_mul (r_mn (rat_abs_nonneg _) R.δ_a_nonneg)
        (rat_div_nonneg (r_nle 0 1 rfl) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
      rwa [r_mul_one_div, r_mul_one_div] at hm
    unfold l0CardEpsCoord; exact r_tr h2 (r_ar (r_add ht1 ht2))
  exact ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErr, fun deltaW hdeltaRel =>
    card_coord_delta_abs R j hboldF hboldV hbnewF hβjAbs hbnewBox hdeltaRel⟩

/-- Non-FMA residual ADD-update step `prod = delta * xj[i]; rNew = r[i] + prod`. -/
theorem l0_card_res_add_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {t : Nat} (ht : t ≤ 3 * p)
    {β : RVec p} (j : Fin p) (i : Fin n) (hβBox : B.BoxFeas β)
    {boldW bnewW deltaW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW)
    (hdeltaF : f64IsFinite deltaW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0CardDriftBound R t)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0CardDriftBound R (t + 1) := by
  intro β'
  have hBds := l0_card_regime_pow2_bounds R hpM
  have hMrHat414 := hBds.2.2.1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have holdBAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hnewBAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j; dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (β j - f64ValRat bnewW).abs ≤ 2 * R.M_β := by
    rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
    exact r_tr (r_abs_sub_le _ _) (r_add holdBAbs hnewBAbs)
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdeltaF)
  rw [← hdEq, hboldV] at hdRelErr
  have hdAbs : (f64ValRat deltaW).abs ≤ 3 * R.M_β := by
    have ht' := rat_abs_add_le (f64ValRat deltaW - (β j - f64ValRat bnewW)) (β j - f64ValRat bnewW)
    rw [r_add_sub_cancel] at ht'
    have hm := r_mr u64_le_half (rat_abs_nonneg (β j - f64ValRat bnewW))
    have h1 := r_tr ht' (r_ar (r_tr hdRelErr hm))
    rw [show (1 / 2 : Rat) * (β j - f64ValRat bnewW).abs + (β j - f64ValRat bnewW).abs =
      (3 / 2) * (β j - f64ValRat bnewW).abs by
      rw [show (3 / 2 : Rat) = 1 + 1 / 2 by exact (r_nadd_q 1 1 2 3 rfl).symm,
        Rat.add_mul, Rat.one_mul, Rat.add_comm]] at h1
    refine r_tr h1 (r_tr (r_ml hdiffExAbs (r_qnn 3 2 rfl)) ?_)
    rw [← Rat.mul_assoc, r_qmul_n 3 2 2 3 rfl]; exact Rat.le_refl
  have hprodExAbs : (f64ValRat deltaW * f64ValRat xW).abs ≤ 3 * R.M_X * R.M_β := by
    rw [rat_abs_mul, hxV]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdAbs (R.hX i j)
    rwa [show 3 * R.M_β * R.M_X = 3 * R.M_X * R.M_β by ac_rfl] at hm
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdeltaF hxF
  have hpEq : prodW = f64Mul deltaW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h4Mb : 3 * R.M_β ≤ pow2Z 202 := r_p2_scale 3 2 200 202 R.hNoOverflow.2.2.1 rfl rfl
    have h402 := pow2Z_mul_le (r_mn (r_nle 0 3 rfl) R.hMβ) R.hMX h4Mb R.hNoOverflow.1 (c := 402)
      (by decide)
    rw [show 3 * R.M_β * R.M_X = 3 * R.M_X * R.M_β by ac_rfl] at h402
    exact pow2Z_le_lt_maxFinP (r_tr hprodExAbs h402) (by decide)
  have hpMix := fmul_mixedRnErr hdeltaF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hresId := B.res_setCoord β j (f64ValRat bnewW) i
  have hmidErr : (f64ValRat rW + f64ValRat prodW - B.res β' i).abs ≤
      l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have heq : f64ValRat rW + f64ValRat prodW - B.res β' i =
        (f64ValRat rW - B.res β i) +
        ((f64ValRat prodW - f64ValRat deltaW * f64ValRat xW) +
          (f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j) := by
      dsimp only [β']; rw [hresId, hxV]
      have hlin2 : ∀ r b p d a c x : Rat, r + p - (b - (c - a) * x) =
          (r - b) + ((p - d * x) + (d - (a - c)) * x) := fun r b p d a c x => by
        rw [r_sub_mul, r_sub_mul, r_sub_mul]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        have hcan : p + -(d * x) + (d * x + (-(a * x) + c * x)) =
            p + (-(a * x) + c * x) := by
          rw [show p + -(d * x) + (d * x + (-(a * x) + c * x)) =
            p + (-(d * x) + d * x) + (-(a * x) + c * x) by ac_rfl,
            Rat.neg_add_cancel, Rat.add_zero]
        rw [hcan]; ac_rfl
      exact hlin2 _ _ _ _ _ _ _
    rw [heq]
    have ht1 := rat_abs_add_le (f64ValRat rW - B.res β i)
      ((f64ValRat prodW - f64ValRat deltaW * f64ValRat xW) +
        (f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j)
    have ht2 := rat_abs_add_le (f64ValRat prodW - f64ValRat deltaW * f64ValRat xW)
      ((f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j)
    rw [rat_abs_mul] at ht2
    have h1 : (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs ≤ 2 * u64 * R.M_β := by
      have hm := r_ml hdiffExAbs r_u
      rw [show u64 * (2 * R.M_β) = 2 * u64 * R.M_β by ac_rfl] at hm
      exact r_tr hdRelErr hm
    have h2 : (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs * (B.X i j).abs ≤
        2 * u64 * R.M_X * R.M_β := by
      have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j)
      rwa [show 2 * u64 * R.M_β * R.M_X = 2 * u64 * R.M_X * R.M_β by ac_rfl] at hm
    have h3 : u64 * (f64ValRat deltaW * f64ValRat xW).abs ≤ 3 * u64 * R.M_X * R.M_β := by
      have h := r_ml hprodExAbs r_u
      rwa [show u64 * (3 * R.M_X * R.M_β) = 3 * u64 * R.M_X * R.M_β by ac_rfl] at h
    refine r_tr ht1 (r_tr (r_add hrDrift (r_tr ht2 (r_add (r_tr hpMix (r_ar h3)) h2))) ?_)
    rw [show l0CardDriftBound R t + (3 * u64 * R.M_X * R.M_β + eta64 + 2 * u64 * R.M_X * R.M_β) =
      l0CardDriftBound R t + (3 + 2) * u64 * R.M_X * R.M_β + eta64 by
      rw [Rat.add_mul, Rat.add_mul, Rat.add_mul]; ac_rfl, r_nadd 3 2 5 rfl]
    exact Rat.le_refl
  have hmidAbs : (f64ValRat rW + f64ValRat prodW).abs ≤
      R.M_r + l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have ht' := rat_abs_add_le (f64ValRat rW + f64ValRat prodW - B.res β' i) (B.res β' i)
    rw [r_add_sub_cancel] at ht'
    refine r_tr ht' (r_tr (r_add hmidErr (regime_res_abs_le_Mr R hβ'Box i).2) ?_)
    rw [show l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 + R.M_r =
      R.M_r + l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 by ac_rfl]
    exact Rat.le_refl
  have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    have hp1 : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have h1 := r_1le_mul hp1 (r_mn R.hMX R.hMβ)
    rw [← Rat.mul_assoc] at h1; exact r_tr h1 (r_le_add_l R.hMy)
  have ⟨hrNN, hrNO⟩ := fadd_nearestOrOverflow hrF hpF
  have hrNewEq : rNewW = f64Add rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrNewEq]; refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hδLe := l0CardDriftBound_le_max R hpM ht
    have h5u : 5 * u64 * R.M_X * R.M_β ≤ R.M_r := by
      have h5 : 5 * u64 ≤ 1 := by
        have h := r_mr (r_tr r_u128 (r_qle 1 128 1 5 rfl)) (r_nle 0 5 rfl)
        rwa [Rat.mul_comm, r_qmul_n 1 5 5 1 rfl] at h
      rw [Rat.mul_assoc (5 * u64)]
      exact r_tr (r_le1_mul h5 (r_mn R.hMX R.hMβ)) hMxMbLe
    have hMr2 : R.M_r + l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β ≤ 2 * l0CardMrHat R := by
      have hδrmNN : 0 ≤ l0CardDeltaRMax R := r_tr (r_tr (rat_abs_nonneg _) hrDrift) hδLe
      unfold l0CardMrHat
      refine r_tr (r_add (r_al hδLe) h5u) ?_
      rw [← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
      exact r_al (r_le_add_r hδrmNN)
    have h417 := pow2Z_two_mul_le hMrHat414 (c := 417) (by decide)
    exact pow2Z_le_lt_maxFinP
      (r_tr hmidAbs (pow2Z_sum_le (r_tr hMr2 h417) eta64_le_pow2Z
        (k := 417) (c := 418) (by decide) (by decide) (by decide))) (by decide)
  have hrAddRel := fadd_exact_subnormal_relErr hrF hpF (hrNewEq ▸ hrNewF)
  rw [← hrNewEq] at hrAddRel
  refine ⟨hpF, hrNewF, ?_⟩
  have hstepTri : (f64ValRat rNewW - B.res β' i).abs ≤
      (1 + u64) * l0CardDriftBound R t +
        (u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64)) := by
    have ht' := rat_abs_add_le (f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW))
      (f64ValRat rW + f64ValRat prodW - B.res β' i)
    rw [r_sub_tri] at ht'
    have hm := r_ml hmidAbs r_u
    refine r_tr ht' (r_tr (r_add (r_tr hrAddRel hm) hmidErr) ?_)
    rw [Rat.mul_add u64, Rat.mul_add u64, Rat.mul_add u64, Rat.mul_add (1 + u64),
      Rat.add_mul 1 u64, Rat.add_mul 1 u64, Rat.add_mul 1 u64, Rat.one_mul, Rat.one_mul,
      Rat.one_mul]
    rw [show u64 * R.M_r + u64 * l0CardDriftBound R t + u64 * (5 * u64 * R.M_X * R.M_β) +
          u64 * eta64 + (l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64) =
        l0CardDriftBound R t + u64 * l0CardDriftBound R t +
          (u64 * R.M_r +
            (5 * u64 * R.M_X * R.M_β + u64 * (5 * u64 * R.M_X * R.M_β) +
              (eta64 + u64 * eta64))) by ac_rfl]
    exact Rat.le_refl
  have hArBd : u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64) ≤
      8 * u64 * R.M_r + 2 * eta64 := by
    have h1u : 1 + u64 ≤ 7 / 5 := by
      rw [show (7 / 5 : Rat) = 1 + 2 / 5 by exact (r_nadd_q 1 2 5 7 rfl).symm]
      exact r_al (r_tr r_u128 (r_qle 1 128 2 5 rfl))
    have hm1 := r_ml hMxMbLe r_u
    have h51 : (1 + u64) * 5 ≤ 7 := by
      have h := r_mr h1u (r_nle 0 5 rfl); rwa [r_qmul_n 7 5 5 7 rfl] at h
    have hm2 := rat_mul_le_mul (r_mn r_1u_nn (r_nle 0 5 rfl))
      (r_mn r_u (r_mn R.hMX R.hMβ)) h51 hm1
    have hm3 := r_mr r_1u_le2 r_e
    rw [Rat.mul_add (1 + u64),
      show (1 + u64) * (5 * u64 * R.M_X * R.M_β) = (1 + u64) * 5 * (u64 * (R.M_X * R.M_β)) by
        ac_rfl]
    refine r_tr (r_al (r_add hm2 hm3)) ?_
    rw [show u64 * R.M_r + (7 * (u64 * R.M_r) + 2 * eta64) =
      (1 + 7) * u64 * R.M_r + 2 * eta64 by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl, r_nadd 1 7 8 rfl]
    exact Rat.le_refl
  have hArNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 :=
    r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u) R.M_r_nonneg) (r_mn (r_nle 0 2 rfl) r_e)
  have hpowGe1 : 1 ≤ ratPow (1 + u64) (t + 1) := by
    have h := ratPow_mono_of_ge_one r_1u_ge1 (Nat.zero_le (t + 1))
    rwa [ratPow_zero] at h
  have hArMul := r_1le_mul hpowGe1 hArNN
  have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by simp [Rat.natCast_add]
  unfold l0CardDriftBound at hstepTri ⊢
  rw [ratPow_succ, hcast]
  refine r_tr hstepTri (r_tr (r_al (r_tr hArBd hArMul)) ?_)
  have halg : ∀ a b t' A : Rat,
      a * (b * (t' * A)) + a * b * A = a * b * ((t' + 1) * A) := fun a b t' A => by
    rw [Rat.add_mul t' 1, Rat.one_mul, Rat.mul_add (a * b), Rat.mul_assoc a b (t' * A)]
  rw [ratPow_succ, halg]; exact Rat.le_refl

/-- Full-cycle geometric contraction with `l0CardEpsCoord R` → `l0CardECyc R`. -/
theorem l0_card_cycle_contraction {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0CardEpsCoord R) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ γ : RVec p, B.BoxFeas γ →
      B.obj β' - B.obj γ ≤ bwenCycleFactorQ p R.ρMin R.L * (B.obj β0 - B.obj γ) + l0CardECyc R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun γ hγ => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(hlen.symm ▸ j.isLt) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(hlen.symm ▸ j.isLt)).coord = j := fun j => by
    have hj : j.val < steps.length := hlen.symm ▸ j.isLt
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(hlen.symm ▸ j.isLt),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j; ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0CardEpsCoord R := fun j => by
    have hjLt : j.val < steps.length := hlen.symm ▸ j.isLt
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val; let st := steps[j.val]'hjLt
    let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem hjLt)
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]; unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0CardDelta2 R := by
    unfold normSq vecSub l0CardDelta2; rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [r_abs_nn hepsNN]; exact hfinal_sub_w j
  have hEw : B.obj β' - B.obj w ≤ l0CardEw R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        l0CardEStep R := fun pre st suf hsp _ => by
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hEStepNN : 0 ≤ l0CardEStep R := by
    unfold l0CardEStep
    exact r_an (r_mn (rat_div_nonneg R.c_max_nonneg (r_nlt 0 2 rfl)) (ratSq_nonneg _))
      (r_mn R.G_1_nonneg hepsNN)
  have hPath : actualStepSq steps β0 ≤ (4 / R.ρMin) * (B.obj β0 - B.obj β') + l0CardEPath R := by
    have hp := B.actualStepSq_le_of_step_slack hρPos (hcMinEq ▸ R.hcurvLo) hEStepNN steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := B.perturbed_ccd_cycle_contraction hρPos R.hrhoLo R.hLip hnodup hcover hγ
    before hbefore hEw hPath
  dsimp only at hcon
  let c := (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin
  have hcNN : 0 ≤ c :=
    rat_div_nonneg (r_mn (r_mn (r_nle 0 4 rfl) r_nn) (ratSq_nonneg R.L)) (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := rat_lt_of_lt_of_le (r_nlt 0 1 rfl) (r_le_add_r hcNN)
  have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
    rat_div_nonneg (r_mn r_nn (ratSq_nonneg R.L)) hρPos
  have hnumLe :
      l0CardEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0CardEPath R + 4 * normSq (vecSub β' w)) ≤
      l0CardEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0CardEPath R + 4 * l0CardDelta2 R) :=
    r_al (r_ml (r_al (r_ml hΔ2 (r_nle 0 4 rfl))) hcoefNN)
  have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
  unfold bwenCycleFactorQ l0CardECyc bwenCycleRatioC
  dsimp only [β', w, c] at hcon hEcycLe ⊢
  exact r_tr hcon (r_al hEcycLe)

/-! ## 3. Nonzero-Count RN-Even Refresh Lemmas (`p ≤ 16384` & Support-`K` Tight!) -/

private theorem card_ratPow_ge_one (k : Nat) : 1 ≤ ratPow (1 + u64) k := by
  have h := ratPow_mono_of_ge_one r_1u_ge1 (Nat.zero_le k)
  rwa [ratPow_zero] at h

private theorem card_ratPow_sub_one_ge_u64 {k : Nat} (hk : 1 ≤ k) :
    u64 ≤ ratPow (1 + u64) k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h1 := card_ratPow_ge_one k'
  rw [ratPow_succ]
  have h2 := r_ml h1 r_1u_nn; rw [Rat.mul_one] at h2
  have h3 := r_sub h2 (Rat.le_refl (a := 1))
  rwa [show 1 + u64 - 1 = u64 by
    rw [Rat.sub_eq_add_neg, Rat.add_comm 1 u64, Rat.add_assoc, Rat.add_neg_cancel,
      Rat.add_zero]] at h3

private theorem card_rangeSum_abs_le {p : Nat} (m : Nat) (f : Fin p → Rat) :
    (rangeSum 0 m f).abs ≤ rangeSum 0 m (fun k => (f k).abs) := by
  unfold rangeSum
  refine r_tr (finSum_abs_le _) (finSum_le fun k => ?_)
  split; exact Rat.le_refl; decide

theorem card_refresh_step {p j cnt : Nat} {yi Mr : Rat} {xRow β : RVec p}
    (hj : j < p) (hcntLe : cnt ≤ j) (hpM : p ≤ l0CardMaxP) (_hMrNN : 0 ≤ Mr)
    (hMr421 : Mr ≤ pow2Z 421)
    (hA1Le : yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) ≤ Mr)
    {s xW bW prod s' : BitVec 64}
    (hsF : f64IsFinite s = true)
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = xRow ⟨j, hj⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d bW)) prod)
    (hsRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d s) (unpackFloat .d prod)) s') :
    f64IsFinite prod = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64 := by
  let S0 := rangeSum 0 j (fun k => xRow k * β k)
  let A0 := yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)
  let S1 := rangeSum 0 (j + 1) (fun k => xRow k * β k)
  let A1 := yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)
  have hSstep : S1 = S0 + xRow ⟨j, hj⟩ * β ⟨j, hj⟩ := rangeSum_step (Nat.zero_le _) hj _
  have hAstep : A1 = A0 + (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    dsimp only [A1, A0]; rw [rangeSum_step (Nat.zero_le _) hj, Rat.add_assoc]
  have hA0nn : 0 ≤ A0 := by
    dsimp only [A0]; unfold rangeSum
    exact r_an (rat_abs_nonneg yi) (finSum_nonneg fun k : Fin p => by
      split; exact rat_abs_nonneg _; exact Rat.le_refl)
  have hA1nn : 0 ≤ A1 := by rw [hAstep]; exact r_an hA0nn (rat_abs_nonneg _)
  have htermLe : (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs ≤ Mr :=
    r_tr (r_le_add_l hA0nn) (hAstep ▸ hA1Le)
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hxF hbF
  have hpEq : prod = f64Mul xW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prod = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [hxV, hbV]; exact pow2Z_le_lt_maxFinP (r_tr htermLe hMr421) (by decide)
  have hpMix : MixedRnErr u64 eta64 (xRow ⟨j, hj⟩ * β ⟨j, hj⟩) (f64ValRat prod) := by
    rw [hpEq, ← hxV, ← hbV]; exact fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hcntP : cnt ≤ p := Nat.le_trans hcntLe (Nat.le_of_lt hj)
  have hc1Le : cnt + 1 ≤ 2 ^ 21 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hcntP hpM) 1) (by decide)
  have hpow1Le2 : ratPow (1 + u64) (cnt + 1) ≤ 2 := ratPow_one_add_u64_le_two hc1Le
  have hpowLe2 : ratPow (1 + u64) cnt ≤ 2 :=
    ratPow_one_add_u64_le_two (Nat.le_trans (Nat.le_succ cnt) hc1Le)
  have hpowGe1 : 1 ≤ ratPow (1 + u64) cnt := card_ratPow_ge_one cnt
  have hpowNN : 0 ≤ ratPow (1 + u64) cnt := r_tr (r_nle 0 1 rfl) hpowGe1
  have huLe : u64 ≤ ratPow (1 + u64) (cnt + 1) - 1 :=
    card_ratPow_sub_one_ge_u64 (Nat.succ_pos cnt)
  have hmidErr : (f64ValRat s - f64ValRat prod - (yi - S1)).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * A1 + ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - (yi - S0))
      (-(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [rat_abs_neg, show f64ValRat s - (yi - S0) + -(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩) =
      f64ValRat s - f64ValRat prod - (yi - S1) by
        rw [hSstep, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add, Rat.neg_add,
          Rat.neg_add, Rat.neg_neg, Rat.neg_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]; ac_rfl]
      at htri
    have hmul := r_mr huLe (rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [hAstep, Rat.mul_add, Rat.add_mul ((cnt : Rat) * ratPow (1 + u64) cnt) 1, Rat.one_mul]
    refine r_tr htri (r_tr (r_add hsErr (r_tr hpMix (r_ar hmul))) ?_)
    rw [show (ratPow (1 + u64) (cnt + 1) - 1) * A0 + (cnt : Rat) * ratPow (1 + u64) cnt * eta64 +
          ((ratPow (1 + u64) (cnt + 1) - 1) * (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs + eta64) =
        ((ratPow (1 + u64) (cnt + 1) - 1) * A0 +
          (ratPow (1 + u64) (cnt + 1) - 1) * (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs) +
        ((cnt : Rat) * ratPow (1 + u64) cnt * eta64 + eta64) by ac_rfl]
    exact Rat.le_refl
  have hmidAbs : (f64ValRat s - f64ValRat prod).abs ≤
      ratPow (1 + u64) (cnt + 1) * A1 + ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - f64ValRat prod - (yi - S1)) (yi - S1)
    rw [r_add_sub_cancel] at htri
    have hExAbs : (yi - S1).abs ≤ A1 :=
      r_tr (r_abs_sub_le yi S1) (r_al (card_rangeSum_abs_le (j + 1) (fun k => xRow k * β k)))
    refine r_tr htri (r_tr (r_add hmidErr hExAbs) ?_)
    rw [show (ratPow (1 + u64) (cnt + 1) - 1) * A1 +
          ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 + A1 =
        ((ratPow (1 + u64) (cnt + 1) - 1) * A1 + A1) +
          ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 by ac_rfl,
      show (ratPow (1 + u64) (cnt + 1) - 1) * A1 + A1 = ratPow (1 + u64) (cnt + 1) * A1 by
        rw [r_sub_mul, Rat.one_mul, r_add_sub_cancel]]
    exact Rat.le_refl
  have hc14 : (cnt : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 (Nat.le_trans hcntP hpM)
  have hcEta : ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 ≤ pow2Z (-1058) := by
    have h1 : (cnt : Rat) * ratPow (1 + u64) cnt ≤ pow2Z 15 := by
      have h := rat_mul_le_mul r_nn hpowNN hc14 hpowLe2
      rwa [Rat.mul_comm (pow2Z 14), ← pow2Z_add_one] at h
    have h1le : (1 : Rat) ≤ pow2Z 15 := pow2Z_zero ▸ pow2Z_le_of_le (by decide)
    have h2 : (cnt : Rat) * ratPow (1 + u64) cnt + 1 ≤ pow2Z 16 :=
      pow2Z_sum_le h1 h1le (k := 15) (c := 16) (by decide) (by decide) (by decide)
    exact pow2Z_mul_le (r_an (r_mn r_nn hpowNN) (r_nle 0 1 rfl)) r_e h2 eta64_le_pow2Z
      (c := -1058) (by decide)
  have ⟨hs'NN, hs'NO⟩ := fsub_nearestOrOverflow hsF hpF
  have hs'Eq : s' = f64Sub s prod := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
  have hs'F : f64IsFinite s' = true := by
    rw [hs'Eq]; refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
    have h1 : ratPow (1 + u64) (cnt + 1) * A1 ≤ pow2Z 422 := by
      have h := rat_mul_le_mul (r_tr (r_nle 0 1 rfl) (card_ratPow_ge_one (cnt + 1))) hA1nn
        hpow1Le2 (r_tr hA1Le hMr421)
      rwa [← pow2Z_add_one] at h
    exact pow2Z_le_lt_maxFinP
      (r_tr hmidAbs (pow2Z_sum_le h1 hcEta (k := 422) (c := 423)
        (by decide) (by decide) (by decide))) (by decide)
  have hsubRel : (f64ValRat s' - (f64ValRat s - f64ValRat prod)).abs ≤
      u64 * (f64ValRat s - f64ValRat prod).abs := by
    rw [hs'Eq]; exact fsub_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
  refine ⟨hpF, hs'F, ?_⟩
  change (f64ValRat s' - (yi - S1)).abs ≤ (ratPow (1 + u64) (cnt + 2) - 1) * A1 +
    ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64
  have htri := rat_abs_add_le (f64ValRat s' - (f64ValRat s - f64ValRat prod))
    (f64ValRat s - f64ValRat prod - (yi - S1))
  rw [r_sub_tri] at htri
  have hm := r_ml hmidAbs r_u
  have hcast : ((cnt + 1 : Nat) : Rat) = (cnt : Rat) + 1 := by simp [Rat.natCast_add]
  have h1le : (cnt : Rat) * ratPow (1 + u64) cnt + 1 ≤
      ((cnt : Rat) + 1) * ratPow (1 + u64) cnt := by
    rw [Rat.add_mul, Rat.one_mul]; exact r_al hpowGe1
  have hetaStep := r_mr (r_ml h1le r_1u_nn) r_e
  have hrp1 : ratPow (1 + u64) (cnt + 2) = (1 + u64) * ratPow (1 + u64) (cnt + 1) :=
    ratPow_succ _ (cnt + 1)
  have hrp2 : ratPow (1 + u64) (cnt + 1) = (1 + u64) * ratPow (1 + u64) cnt := ratPow_succ _ _
  have hmulA : (ratPow (1 + u64) (cnt + 1) - 1) * A1 + u64 * (ratPow (1 + u64) (cnt + 1) * A1) =
      (ratPow (1 + u64) (cnt + 2) - 1) * A1 := by
    rw [hrp1, r_sub_mul, r_sub_mul, Rat.add_mul 1 u64, Rat.one_mul, Rat.add_mul, Rat.one_mul]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.mul_assoc u64]; ac_rfl
  have hmulE : ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 +
      u64 * (((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64) ≤
      ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64 := by
    rw [hrp2, hcast]
    have hrew : ∀ x u e : Rat, x * e + u * (x * e) = (1 + u) * x * e := fun x u e => by
      rw [Rat.add_mul 1 u, Rat.one_mul, Rat.add_mul, Rat.mul_assoc u]
    rw [hrew]
    rwa [show (1 + u64) * (((cnt : Rat) + 1) * ratPow (1 + u64) cnt) * eta64 =
      ((cnt : Rat) + 1) * ((1 + u64) * ratPow (1 + u64) cnt) * eta64 by ac_rfl] at hetaStep
  refine r_tr htri (r_tr (r_add (r_tr hsubRel hm) hmidErr) ?_)
  rw [Rat.mul_add u64,
    show u64 * (ratPow (1 + u64) (cnt + 1) * A1) +
        u64 * (((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64) +
        ((ratPow (1 + u64) (cnt + 1) - 1) * A1 +
          ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64) =
      ((ratPow (1 + u64) (cnt + 1) - 1) * A1 + u64 * (ratPow (1 + u64) (cnt + 1) * A1)) +
      (((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 +
        u64 * (((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64)) by ac_rfl, hmulA]
  exact r_al hmulE

theorem card_refresh_skip_cnt {p j cnt : Nat} {yi : Rat} {xRow β : RVec p}
    (hj : j < p) (hβ0 : β ⟨j, hj⟩ = 0) {s : BitVec 64}
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64) :
    (f64ValRat s - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64 := by
  have hSstep : rangeSum 0 (j + 1) (fun k => xRow k * β k) =
      rangeSum 0 j (fun k => xRow k * β k) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0, Rat.mul_zero, Rat.add_zero]
  have hAstep : rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) =
      rangeSum 0 j (fun k => (xRow k * β k).abs) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0, Rat.mul_zero,
      show (0 : Rat).abs = 0 by decide, Rat.add_zero]
  rwa [hSstep, hAstep]

theorem card_refresh_finish {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {β : RVec p} (hβBox : B.BoxFeas β) (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (p + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (p : Rat) * ratPow (1 + u64) p * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0 R := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMr : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤ R.M_r := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
      rw [Rat.mul_assoc (p : Rat), ← finSum_const (n := p)]
      refine finSum_le fun k => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
          (R.boxFeas_abs_le hβBox k)
    unfold BwenBoxRegime.M_r; exact r_add (R.hy i) hsum
  have hp1 := R.hDims.2.2.1
  have hp21 : p + 1 ≤ 2 ^ 21 := Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)
  have hpowSub := ratPow_one_add_u64_sub_one_le hp21
  have hpowLe2 := ratPow_one_add_u64_le_two (Nat.le_trans (Nat.le_succ p) hp21)
  have h2p1 : 2 * ((p + 1 : Nat) : Rat) * u64 ≤ 4 * (p : Rat) * u64 := by
    have hpLe : ((p + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
      rw [Rat.natCast_add, ← r_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
      exact r_al (Rat.natCast_le_natCast.mpr hp1)
    have h := r_mr (r_ml hpLe (r_nle 0 2 rfl)) r_u
    rwa [← Rat.mul_assoc 2 2, r_nmul 2 2 4 rfl] at h
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) :=
    r_an (rat_abs_nonneg (B.y i)) (finSum_nonneg fun k : Fin p => rat_abs_nonneg (B.X i k * β k))
  have h1 := rat_mul_le_mul (r_sub_nn (card_ratPow_ge_one (p + 1))) hAnn
    (r_tr hpowSub h2p1) hALeMr
  have h2 : (p : Rat) * ratPow (1 + u64) p * eta64 ≤ 4 * (p : Rat) * eta64 := by
    have h2a := r_mr (r_ml hpowLe2 (@r_nn p)) r_e
    rw [show (p : Rat) * 2 * eta64 = 2 * ((p : Rat) * eta64) by ac_rfl] at h2a
    exact r_tr h2a (r_tr (r_mr (r_nle 2 4 rfl) (r_mn r_nn r_e))
      (by rw [← Rat.mul_assoc]; exact Rat.le_refl))
  unfold BwenProblem.res vecSub l0LeafDeltaR0
  exact r_tr hsErr (r_add h1 h2)

/-- Support-`K` row residual refresh finish (`|s - B.res β i| ≤ l0LeafDeltaR0K K`, ZERO `p`!). -/
theorem card_refresh_finish_K {n p K cnt : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKpos : 1 ≤ K) (hcntK : cnt ≤ K) (hKLeP : K ≤ p)
    {β : RVec p} (hβBox : B.BoxFeas β) (hSupp : supportCount β ≤ K)
    (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0K K R.M_y R.M_X R.M_β := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMrK : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤
      l0LeafMrK K R.M_y R.M_X R.M_β := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (K : Rat) * R.M_X * R.M_β := by
      have h1 := finSum_le (f := fun k : Fin p => (B.X i k * β k).abs)
        (g := fun k : Fin p => if decide (β k ≠ 0) then R.M_X * R.M_β else 0) fun k => by
          by_cases hz : β k = 0
          · simp [hz]
          · simp only [ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte]
            rw [rat_abs_mul]
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
              (R.boxFeas_abs_le hβBox k)
      rw [finSum_ite_bool_const] at h1
      have hfc : finCount (fun k : Fin p => decide (β k ≠ 0)) = supportCount β := by
        unfold supportCount
        exact finCount_congr fun k => by by_cases h : β k = 0 <;> simp [h]
      rw [hfc] at h1
      have h2 := r_mr (Rat.natCast_le_natCast.mpr hSupp) (r_mn R.hMX R.hMβ)
      rw [← Rat.mul_assoc (K : Rat)] at h2; exact r_tr h1 h2
    unfold l0LeafMrK; exact r_add (R.hy i) hsum
  have hc21 : cnt + 1 ≤ 2 ^ 21 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_trans hcntK hKLeP) hpM) 1) (by decide)
  have hpowSub := ratPow_one_add_u64_sub_one_le hc21
  have hpowLe2 := ratPow_one_add_u64_le_two (Nat.le_trans (Nat.le_succ cnt) hc21)
  have h2c1 : 2 * ((cnt + 1 : Nat) : Rat) * u64 ≤ 4 * (K : Rat) * u64 := by
    have hLe : ((cnt + 1 : Nat) : Rat) ≤ 2 * (K : Rat) := by
      have hnat : cnt + 1 ≤ 2 * K := by
        rw [Nat.two_mul]; exact Nat.add_le_add hcntK hKpos
      have h1 : ((cnt + 1 : Nat) : Rat) ≤ ((2 * K : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
      rwa [Rat.natCast_mul] at h1
    have h := r_mr (r_ml hLe (r_nle 0 2 rfl)) r_u
    rwa [← Rat.mul_assoc 2 2, r_nmul 2 2 4 rfl] at h
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) :=
    r_an (rat_abs_nonneg (B.y i)) (finSum_nonneg fun k : Fin p => rat_abs_nonneg (B.X i k * β k))
  have h1 := rat_mul_le_mul (r_sub_nn (card_ratPow_ge_one (cnt + 1))) hAnn
    (r_tr hpowSub h2c1) hALeMrK
  have hcLeK : (cnt : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hcntK
  have h2 : (cnt : Rat) * ratPow (1 + u64) cnt * eta64 ≤ 4 * (K : Rat) * eta64 := by
    have h2a := r_mr (rat_mul_le_mul r_nn (r_tr (r_nle 0 1 rfl) (card_ratPow_ge_one cnt))
      hcLeK hpowLe2) r_e
    rw [show (K : Rat) * 2 * eta64 = 2 * ((K : Rat) * eta64) by ac_rfl] at h2a
    exact r_tr h2a (r_tr (r_mr (r_nle 2 4 rfl) (r_mn r_nn r_e))
      (by rw [← Rat.mul_assoc]; exact Rat.le_refl))
  unfold BwenProblem.res vecSub l0LeafDeltaR0K
  exact r_tr hsErr (r_add h1 h2)

#assert_std3 l0CardDriftBound_le_max
#assert_std3 l0_card_base_pow2_bounds
#assert_std3 card_refresh_step
#assert_std3 card_refresh_finish
#assert_std3 card_refresh_finish_K
#assert_std3 l0_card_regime_pow2_bounds
#assert_std3 l0_card_coord_curv_g_prox
#assert_std3 l0_card_res_add_step
#assert_std3 l0_card_cycle_contraction

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
