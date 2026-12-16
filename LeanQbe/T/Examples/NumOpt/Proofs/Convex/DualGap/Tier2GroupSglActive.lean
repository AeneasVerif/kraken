/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglActive`: Tight Deterministic `iv64` Specs & Active `GROUP_SGL`

Provides:
1. Deterministic tight outward-rounding contracts (`f64AddHiTightSpec`, `f64MulHiTightSpec`,
   `f64SqrtHiDetTightSpec`) with `(31/10) * u64` error and exact bit-level determinism (so an
   early break in `bwen_group_conj_hi`'s 6-try projection guarantees `unorm_chk = unorm_hi ≤ gw`
   by `rfl`!), plus 2-line monotonicity adapters to the standard `*CompSpec`s.
2. Active `GROUP_SGL` (`sStar gF > 0`, `g1 - g0 ≤ 4`) 6-try projection & Loop 12 completeness
   (`t2_case5a_sgl_wp`, `t2_case5_loop12_wp`, `<= std3`, zero `maxHeartbeats` overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 0. Local Private Arithmetic & Power-of-Two Micro-Lemmas -/

private theorem rat_add_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_l (c : Rat) {a b : Rat} (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_r c h1) (rat_add_le_l b h2)

private theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a :=
  Rat.neg_le_neg_iff.mpr h

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_add h1 (rat_neg_le_neg h2)

private theorem rat_sub_le_r {a b : Rat} (c : Rat) (h : a ≤ b) : a - c ≤ b - c :=
  rat_sub_le_sub h Rat.le_refl

private theorem rat_sub_le_l (c : Rat) {a b : Rat} (h : b ≤ a) : c - a ≤ c - b :=
  rat_sub_le_sub Rat.le_refl h

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_add_right_comm (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]

private theorem rat_mul_right_comm (a b c : Rat) : a * b * c = a * c * b := by
  rw [Rat.mul_assoc, Rat.mul_comm b c, ← Rat.mul_assoc]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_le_add_of_sub_le {a b c : Rat} (h : a - b ≤ c) : a ≤ b + c := by
  have h1 := rat_add_le_r b h; rwa [Rat.sub_add_cancel, Rat.add_comm] at h1

private theorem rat_sub_le_of_le_add {a b c : Rat} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := rat_sub_le_r b h; rwa [Rat.add_comm b c, Rat.add_sub_cancel] at h1

private theorem rat_le_of_neg_le_sub {a b c : Rat} (h : -c ≤ a - b) : b - c ≤ a := by
  have h1 := rat_add_le_r b h
  rwa [Rat.sub_add_cancel, Rat.add_comm (-c) b, ← Rat.sub_eq_add_neg] at h1

private theorem rat_sub_nonneg_of_le {a b : Rat} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := rat_sub_le_r a h; rwa [Rat.sub_self] at h1

private theorem rat_sub_pos_of_lt {a b : Rat} (h : a < b) : 0 < b - a :=
  Rat.lt_iff_le_and_ne.mpr ⟨rat_sub_nonneg_of_le (Rat.le_of_lt h), fun h0 => by
    have heq : a = b := by
      have := congrArg (· + a) h0; rwa [Rat.zero_add, Rat.sub_add_cancel] at this
    exact Rat.lt_irrefl (heq ▸ h)⟩

private theorem rat_le_of_add_nonneg {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := rat_add_le_l a hb; rwa [Rat.add_zero] at h

private theorem rat_le_of_nonneg_add {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := rat_add_le_r b ha; rwa [Rat.zero_add] at h

private theorem rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b :=
  match @Rat.le_total a b with
  | Or.inl hle => hle
  | Or.inr hge =>
    if heq : a = b then heq ▸ Rat.le_refl
    else False.elim (h (Rat.lt_iff_le_and_ne.mpr ⟨hge, fun hba => heq hba.symm⟩))

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬ b ≤ a) : a < b :=
  Rat.lt_iff_le_and_ne.mpr
    ⟨match @Rat.le_total a b with | Or.inl hle => hle | Or.inr hge => False.elim (h hge),
     fun hab => h (hab ▸ Rat.le_refl)⟩

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
  rw [Rat.div_def, h1, Rat.mul_one]

private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_div_mul_assoc (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]

private theorem rat_mul_div_cancel_right {a : Rat} (ha : a ≠ 0) (b : Rat) : (b * a) / a = b := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]

private theorem rat_mul_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : (a * b) / a = b := by
  rw [Rat.mul_comm a b, rat_mul_div_cancel_right ha]

private theorem rat_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]

private theorem rat_div_mul_div (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by
  have hinv : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by
    by_cases hb : b = 0
    · subst hb; rw [Rat.zero_mul, Rat.inv_zero, Rat.zero_mul]
    · by_cases hd : d = 0
      · subst hd; rw [Rat.mul_zero, Rat.inv_zero, Rat.mul_zero]
      · have hbd : b * d ≠ 0 := fun h => hb (by
          have := congrArg (· * d⁻¹) h
          rwa [Rat.mul_assoc, Rat.mul_inv_cancel d hd, Rat.mul_one, Rat.zero_mul] at this)
        have h1 : (b * d) * (b⁻¹ * d⁻¹) = 1 := by
          rw [Rat.mul_assoc b d, rat_mul_left_comm d b⁻¹, ← Rat.mul_assoc b b⁻¹,
            Rat.mul_inv_cancel b hb, Rat.one_mul, Rat.mul_inv_cancel d hd]
        have h2 := congrArg ((b * d)⁻¹ * ·) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbd, Rat.one_mul, Rat.mul_one] at h2
        exact h2.symm
  rw [Rat.div_def, Rat.div_def, Rat.div_def, hinv, Rat.mul_assoc a b⁻¹,
    rat_mul_left_comm b⁻¹ c d⁻¹, ← Rat.mul_assoc a c]

private theorem rat_nadd (a b c : Nat) (h : a + b = c) :
    (OfNat.ofNat a : Rat) + (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  have h1 : ((a : Nat) : Rat) + ((b : Nat) : Rat) = ((c : Nat) : Rat) := by
    rw [← Rat.natCast_add, h]
  exact h1

private theorem rat_nmul (a b c : Nat) (h : a * b = c) :
    (OfNat.ofNat a : Rat) * (OfNat.ofNat b : Rat) = (OfNat.ofNat c : Rat) := by
  have h1 : ((a : Nat) : Rat) * ((b : Nat) : Rat) = ((c : Nat) : Rat) := by
    rw [← Rat.natCast_mul, h]
  exact h1

private theorem rat_f_nn (a b : Nat) (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) :
    (0 : Rat) ≤ (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) :=
  rat_div_nonneg (Rat.natCast_nonneg (a := a)) hb

private theorem rat_f_add (a b c d p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hd : (OfNat.ofNat d : Rat) ≠ 0)
    (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : (a * d + c * b) * q = p * (b * d)) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hbd : (OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat) ≠ 0 := fun hz =>
    hb (by have := congrArg (· * (OfNat.ofNat d : Rat)⁻¹) hz
           rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hd, Rat.mul_one, Rat.zero_mul] at this)
  have hrat : ((OfNat.ofNat a : Rat) * (OfNat.ofNat d : Rat) +
      (OfNat.ofNat c : Rat) * (OfNat.ofNat b : Rat)) * (OfNat.ofNat q : Rat) =
      (OfNat.ofNat p : Rat) * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat)) := by
    have hn : (((a * d + c * b) * q : Nat) : Rat) = ((p * (b * d) : Nat) : Rat) :=
      congrArg (fun k : Nat => (k : Rat)) h
    simp only [Rat.natCast_mul, Rat.natCast_add] at hn; exact hn
  have hsum : (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) +
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      ((OfNat.ofNat a : Rat) * (OfNat.ofNat d : Rat) +
        (OfNat.ofNat c : Rat) * (OfNat.ofNat b : Rat)) /
        ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat)) := by
    have hinv : ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ =
        (OfNat.ofNat b : Rat)⁻¹ * (OfNat.ofNat d : Rat)⁻¹ := by
      have h1 := rat_div_mul_div 1 (OfNat.ofNat b : Rat) 1 (OfNat.ofNat d : Rat)
      rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
        Rat.one_mul] at h1
      exact h1.symm
    rw [Rat.div_def, Rat.div_def, Rat.div_def, hinv, Rat.add_mul,
      Rat.mul_assoc (OfNat.ofNat a : Rat),
      rat_mul_left_comm (OfNat.ofNat d : Rat) (OfNat.ofNat b : Rat)⁻¹,
      Rat.mul_inv_cancel _ hd, Rat.mul_one, Rat.mul_assoc (OfNat.ofNat c : Rat),
      ← Rat.mul_assoc (OfNat.ofNat b : Rat), Rat.mul_inv_cancel _ hb, Rat.one_mul]
  rw [hsum]
  have hmul := congrArg (· * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ *
    (OfNat.ofNat q : Rat)⁻¹) hrat
  rw [rat_mul_right_comm _ (OfNat.ofNat q : Rat) ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹,
    Rat.mul_assoc _ (OfNat.ofNat q : Rat) (OfNat.ofNat q : Rat)⁻¹,
    Rat.mul_inv_cancel _ hq, Rat.mul_one,
    Rat.mul_assoc (OfNat.ofNat p : Rat), Rat.mul_inv_cancel _ hbd, Rat.mul_one] at hmul
  rwa [Rat.div_def, Rat.div_def]

private theorem rat_f_mul (a b c d p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hd : (OfNat.ofNat d : Rat) ≠ 0)
    (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * (b * d)) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) *
      ((OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat)) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hbd : (OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat) ≠ 0 := fun hz =>
    hb (by have := congrArg (· * (OfNat.ofNat d : Rat)⁻¹) hz
           rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hd, Rat.mul_one, Rat.zero_mul] at this)
  have hn : (((a * c * q : Nat) : Rat)) = ((p * (b * d) : Nat) : Rat) :=
    congrArg (fun k : Nat => (k : Rat)) h
  simp only [Rat.natCast_mul] at hn
  change (OfNat.ofNat a : Rat) * (OfNat.ofNat c : Rat) * (OfNat.ofNat q : Rat) =
    (OfNat.ofNat p : Rat) * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat)) at hn
  have h1 := congrArg (· * ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹ *
    (OfNat.ofNat q : Rat)⁻¹) hn
  rw [rat_mul_right_comm _ (OfNat.ofNat q : Rat) ((OfNat.ofNat b : Rat) * (OfNat.ofNat d : Rat))⁻¹,
    Rat.mul_assoc _ (OfNat.ofNat q : Rat) (OfNat.ofNat q : Rat)⁻¹,
    Rat.mul_inv_cancel _ hq, Rat.mul_one,
    Rat.mul_assoc (OfNat.ofNat p : Rat), Rat.mul_inv_cancel _ hbd, Rat.mul_one] at h1
  rw [rat_div_mul_div, Rat.div_def, Rat.div_def]; exact h1

private theorem rat_f_mul_i (a b c p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) * (OfNat.ofNat c : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 := rat_f_mul a b c 1 p q hb (by decide) hq (by rw [Nat.mul_one]; exact h)
  rwa [rat_div_one] at h1

private theorem rat_i_mul_f (c a b p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    (OfNat.ofNat c : Rat) * ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i a b c p q hb hq h

private theorem rat_i_add_f (a c d p q : Nat)
    (hd : (OfNat.ofNat d : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0)
    (h : (a * d + c) * q = p * d) :
    (OfNat.ofNat a : Rat) + (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have h1 := rat_f_add a 1 c d p q (by decide) hd hq (by rw [Nat.mul_one, Nat.one_mul]; exact h)
  rwa [rat_div_one] at h1

private theorem rat_fle (a b c d : Nat)
    (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) (hd : (0 : Rat) < (OfNat.ofNat d : Rat))
    (h : a * d ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤
      (OfNat.ofNat c : Rat) / (OfNat.ofNat d : Rat) := by
  rw [rat_div_le_iff hb, rat_div_mul_assoc, rat_le_div_iff hd]
  have hn : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul] at hn; exact hn

private theorem rat_fle_i (a b c : Nat)
    (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) (h : a ≤ c * b) :
    (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) ≤ (OfNat.ofNat c : Rat) := by
  rw [rat_div_le_iff hb]
  have hn : ((a : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul] at hn; exact hn

private theorem rat_i_le_f (c a b : Nat)
    (hb : (0 : Rat) < (OfNat.ofNat b : Rat)) (h : c * b ≤ a) :
    (OfNat.ofNat c : Rat) ≤ (OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat) := by
  rw [rat_le_div_iff hb]
  have hn : ((c * b : Nat) : Rat) ≤ ((a : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul] at hn; exact hn

private theorem pow2Z_mul_pow2_nat (k m : Nat) (e c : Int) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) :
    (OfNat.ofNat m : Rat) * pow2Z e = pow2Z c := by
  rw [← hc, pow2Z_add, pow2Z_nat_eq k, ← hm]; rfl

private theorem pow2Z_inv_pow2_nat (k m : Nat) (e : Int) (hk : 0 < k) (hm : m = 2 ^ k)
    (he : -(k : Int) = e) :
    (1 : Rat) / (OfNat.ofNat m : Rat) = pow2Z e := by
  rw [← he, pow2Z_neg_nat_eq k hk, ← hm]; rfl

private theorem pow2Z_mul_const_le {x : Rat} {e c : Int} (k m : Nat) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) (hx : x ≤ pow2Z e) :
    (OfNat.ofNat m : Rat) * x ≤ pow2Z c := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (Rat.natCast_nonneg (a := m))
  change (OfNat.ofNat m : Rat) * x ≤ (OfNat.ofNat m : Rat) * pow2Z e at h
  rwa [pow2Z_mul_pow2_nat k m e c hm hc] at h

private theorem pow2Z_sum2_le {a b : Rat} {e c : Int} (hc : e + 1 = c)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) :
    a + b ≤ pow2Z c := by
  rw [← hc, pow2Z_add_one, ← rat_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul]
  exact rat_add_le_add ha hb

private theorem pow2Z_sum4_le {a b c d : Rat} {e e2 : Int} (he2 : e + 2 = e2)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) (hc : c ≤ pow2Z e) (hd : d ≤ pow2Z e) :
    a + b + c + d ≤ pow2Z e2 := by
  have h1 := pow2Z_sum2_le rfl ha hb
  have h2 := pow2Z_sum2_le rfl hc hd
  have h3 := pow2Z_sum2_le (c := e2) (by rw [Int.add_assoc, show (1 : Int) + 1 = 2 from rfl, he2])
    h1 h2
  rwa [Rat.add_assoc (a + b) c d]

private theorem pow2Z_sum3_le {a b c : Rat} {e e2 : Int} (he2 : e + 2 = e2)
    (ha : a ≤ pow2Z e) (hb : b ≤ pow2Z e) (hc : c ≤ pow2Z e) :
    a + b + c ≤ pow2Z e2 := by
  have h := pow2Z_sum4_le (d := 0) he2 ha hb hc (Rat.le_of_lt (pow2Z_pos e))
  rwa [Rat.add_zero] at h

private theorem u64_mul_le_pow2 (m k : Nat) (e : Int) (hm : m ≤ 2 ^ k)
    (he : (k : Int) + (-53) ≤ e) :
    (OfNat.ofNat m : Rat) * u64 ≤ pow2Z e := by
  unfold u64
  have h1 : (OfNat.ofNat m : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_nat_eq k]; exact Rat.natCast_le_natCast.mpr hm
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-53)))
  rw [← pow2Z_add] at h2
  exact Rat.le_trans h2 (pow2Z_le_of_le he)

private theorem u64_mul_le_one (m k : Nat) (hm : m ≤ 2 ^ k) (he : (k : Int) + (-53) ≤ 0) :
    (OfNat.ofNat m : Rat) * u64 ≤ 1 := by
  have h := u64_mul_le_pow2 m k 0 hm he
  rwa [pow2Z_zero] at h

private theorem eta64_mul_le_pow2 (m k : Nat) (e : Int) (hm : m ≤ 2 ^ k)
    (he : (k : Int) + (-1075) ≤ e) :
    (OfNat.ofNat m : Rat) * eta64 ≤ pow2Z e := by
  unfold eta64
  have h1 : (OfNat.ofNat m : Rat) ≤ pow2Z (k : Int) := by
    rw [pow2Z_nat_eq k]; exact Rat.natCast_le_natCast.mpr hm
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pow2Z_pos (-1075)))
  rw [← pow2Z_add] at h2
  exact Rat.le_trans h2 (pow2Z_le_of_le he)

private theorem rat_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; rw [Rat.mul_assoc a b, rat_mul_left_comm b a b, ← Rat.mul_assoc a a]

private theorem rat_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, ← Rat.add_assoc,
    Rat.add_assoc (a * a), ← Rat.mul_one (a * b), ← Rat.mul_add, Rat.mul_comm (a * b),
    rat_nadd 1 1 2 rfl, ← Rat.mul_assoc 2 a b]

private theorem rat_sq_sub (a b : Rat) : ratSq (a - b) = ratSq a - 2 * a * b + ratSq b := by
  have h := rat_sq_add a (-b)
  rw [← Rat.sub_eq_add_neg, Rat.mul_neg, ← Rat.sub_eq_add_neg,
    show ratSq (-b) = ratSq b from by unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]] at h
  exact h

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

/-! ## 1. Deterministic Tight Outward-Rounding Specs & WPs (`<= std3`) -/

@[expose] public def f64AddHiDet (a b : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d b 0#64 then a
  else if fcmpLeaf .eq .d a 0#64 then b
  else ivNextUp (f64Add a b)

@[expose] public def f64MulHiDet (a b : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d a 0#64 then 0#64
  else if fcmpLeaf .eq .d b 0#64 then 0#64
  else ivNextUp (f64Mul a b)

@[expose] public def f64SqrtHiDet (x : BitVec 64) : BitVec 64 :=
  if fcmpLeaf .eq .d x 0#64 then 0#64
  else ivNextUp (f64Sqrt x)

/-- Tight `(31 / 10) * u64` + deterministic word contract for `f64_add_hi`. -/
@[expose] public def f64AddHiTightSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a + f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      r = f64AddHiDet a b →
      f64IsFinite r = true →
      f64ValRat a + f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a + f64ValRat b + (31 / 10) * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

/-- Tight `(31 / 10) * u64` + deterministic word contract for `f64_mul_hi`. -/
@[expose] public def f64MulHiTightSpec : Spec [f64, f64] [f64] :=
  fun (a, b, ()) m Q _ =>
    f64IsFinite a = true ∧ f64IsFinite b = true ∧
    (f64ValRat a * f64ValRat b).abs ≤ pow2Z 950 ∧
    ∀ r : BitVec 64,
      r = f64MulHiDet a b →
      f64IsFinite r = true →
      f64ValRat a * f64ValRat b ≤ f64ValRat r →
      f64ValRat r ≤
        f64ValRat a * f64ValRat b + (31 / 10) * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64 →
      Q (r, ()) m

/-- Tight `(1 + 5 * u64)` + deterministic word contract for `f64_sqrt_hi`. -/
@[expose] public def f64SqrtHiDetTightSpec : Spec [f64] [f64] :=
  fun (x, ()) m Q _ =>
    f64IsFinite x = true ∧ 0 ≤ f64ValRat x ∧ f64ValRat x ≤ pow2Z 900 ∧
    ∀ r : BitVec 64,
      r = f64SqrtHiDet x →
      f64IsFinite r = true →
      0 ≤ f64ValRat r →
      f64ValRat x ≤ ratSq (f64ValRat r) →
      (∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
        f64ValRat r ≤ (1 + 5 * u64) * B + 8 * eta64) →
      Q (r, ()) m

private theorem ivNextUp_tight_31 {x : Rat} {z : BitVec 64}
    (hnear : IsNearestF64 x z) (hmix : MixedRnErr u64 eta64 x (f64ValRat z))
    (hx : x.abs ≤ pow2Z 950) :
    f64IsFinite (ivNextUp z) = true ∧
    x ≤ f64ValRat (ivNextUp z) ∧
    f64ValRat (ivNextUp z) ≤ x + (31 / 10) * u64 * x.abs + 4 * eta64 := by
  have h4 := ivNextUp_of_nearest_bound hnear hmix hx
  refine ⟨h4.1, h4.2.1, ?_⟩
  unfold MixedRnErr at hmix
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have htri := rat_abs_add_le x (f64ValRat z - x)
  rw [Rat.add_comm x, Rat.sub_add_cancel] at htri
  have hzAbs : (f64ValRat z).abs ≤ pow2Z 1000 := by
    have hu : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    have he : eta64 ≤ pow2Z 950 := by unfold eta64; exact pow2Z_le_of_le (by decide)
    have hm := Rat.mul_le_mul_of_nonneg_right hu (rat_abs_nonneg x)
    rw [Rat.one_mul] at hm
    have hsum : x.abs + (f64ValRat z - x).abs ≤ pow2Z 952 := by
      have h1 := rat_add_le_l x.abs (Rat.le_trans hmix (rat_add_le_r eta64 hm))
      rw [← Rat.add_assoc] at h1
      exact Rat.le_trans h1 (pow2Z_sum3_le (e2 := 952) rfl hx hx he)
    exact Rat.le_trans htri (Rat.le_trans hsum (pow2Z_le_of_le (by decide)))
  have hup := ivNextUp_finite_and_err hnear.1 hzAbs
  have hu2 : 2 * (u64 * u64) ≤ (1 / 10) * u64 := by
    have h20 := u64_mul_le_one 20 5 (by decide) (by decide)
    have h1 := Rat.mul_le_mul_of_nonneg_left h20 (rat_f_nn 1 10 (by decide))
    rw [Rat.mul_one, ← Rat.mul_assoc, rat_f_mul_i 1 10 20 2 1 (by decide) (by decide) rfl,
      rat_div_one] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 huNN
    rwa [Rat.mul_assoc 2 u64 u64] at h2
  have h2u : 2 * u64 ≤ 1 := u64_mul_le_one 2 1 (by decide) (by decide)
  have hzAbsUb : (f64ValRat z).abs ≤ (1 + u64) * x.abs + eta64 := by
    have h1 := Rat.le_trans htri (rat_add_le_l x.abs hmix)
    rw [← Rat.add_assoc] at h1
    rw [Rat.add_mul 1 u64 x.abs, Rat.one_mul]; exact h1
  have hm1 := Rat.mul_le_mul_of_nonneg_left hzAbsUb
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) huNN)
  have hdist : 2 * u64 * ((1 + u64) * x.abs + eta64) =
      2 * u64 * x.abs + (2 * (u64 * u64)) * x.abs + (2 * u64) * eta64 := by
    rw [Rat.mul_add, Rat.add_mul, Rat.one_mul, Rat.mul_add, ← Rat.mul_assoc (2 * u64) u64,
      Rat.mul_assoc 2 u64 u64]
  rw [hdist] at hm1
  have hm2 := Rat.mul_le_mul_of_nonneg_right hu2 (rat_abs_nonneg x)
  have hm3 := Rat.mul_le_mul_of_nonneg_right h2u heNN
  rw [Rat.one_mul] at hm3
  have hzUb : f64ValRat z ≤ x + u64 * x.abs + eta64 := by
    have h := rat_le_add_of_sub_le (rat_abs_le_iff.mp hmix).2
    rwa [← Rat.add_assoc] at h
  have hupLe := rat_le_add_of_sub_le hup.2.2
  rw [← Rat.add_assoc] at hupLe
  have hstep1 := Rat.le_trans hupLe
    (rat_add_le_r (2 * eta64) (rat_add_le_add hzUb
      (Rat.le_trans hm1 (rat_add_le_add (rat_add_le_l _ hm2) hm3))))
  have hre : (x + u64 * x.abs + eta64) +
      (2 * u64 * x.abs + (1 / 10) * u64 * x.abs + eta64) + 2 * eta64 =
      x + (31 / 10) * u64 * x.abs + 4 * eta64 := by
    have aux : ∀ x a b c e : Rat,
        (x + a + e) + (b + c + e) + 2 * e = x + (a + b + c) + (e + e + 2 * e) :=
      fun x a b c e => by
        rw [Rat.add_assoc x a e, Rat.add_assoc x (a + e),
          Rat.add_assoc x (a + e + (b + c + e)) (2 * e),
          Rat.add_assoc (a + e) (b + c + e) (2 * e),
          Rat.add_assoc a e (b + c + e + 2 * e), Rat.add_assoc (b + c) e (2 * e),
          Rat.add_left_comm e (b + c) (e + 2 * e), ← Rat.add_assoc a (b + c),
          ← Rat.add_assoc a b c, ← Rat.add_assoc e e (2 * e), ← Rat.add_assoc x (a + b + c)]
    rw [aux]
    have hcoef : u64 * x.abs + 2 * u64 * x.abs + (1 / 10) * u64 * x.abs =
        (31 / 10) * u64 * x.abs := by
      rw [Rat.mul_assoc 2 u64, Rat.mul_assoc (1 / 10 : Rat) u64]
      conv => lhs; lhs; lhs; rw [← Rat.one_mul (u64 * x.abs)]
      rw [← Rat.add_mul, rat_nadd 1 2 3 rfl, ← Rat.add_mul,
        rat_i_add_f 3 1 10 31 10 (by decide) (by decide) rfl, ← Rat.mul_assoc]
    have he4 : eta64 + eta64 + 2 * eta64 = 4 * eta64 := by
      have h2e : eta64 + eta64 = 2 * eta64 := by
        have h : (1 : Rat) * eta64 + 1 * eta64 = (1 + 1) * eta64 := (Rat.add_mul 1 1 eta64).symm
        rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at h
      rw [h2e, ← Rat.add_mul, rat_nadd 2 2 4 rfl]
    rw [hcoef, he4]
  rwa [hre] at hstep1

public theorem f64_add_hi_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64AddHiTightSpec xs m Q X → Func.wp Γ f64_add_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_add_hi_body
  have hnn : 0 ≤ (31 / 10) * u64 * (f64ValRat a + f64ValRat b).abs + 4 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_f_nn 31 10 (by decide))
      (Rat.le_of_lt u64_pos)) (rat_abs_nonneg _))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  fsteps_straight
  fguard => _ haNF
  · fsteps_straight
    fguard => _ hbNF
    · fsteps_straight
      fguard => hbZ hbNZ
      · fsteps_straight
        have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
        exact hQ a (by unfold f64AddHiDet; rw [hbZ]; rfl) ha
          (by rw [hb0, Rat.add_zero]; exact Rat.le_refl)
          (by rw [hb0, Rat.add_zero, Rat.add_assoc]
              exact rat_le_of_add_nonneg (by rw [hb0, Rat.add_zero] at hnn; exact hnn))
      · fsteps_straight
        fguard => haZ haNZ
        · fsteps_straight
          have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
          exact hQ b (by unfold f64AddHiDet; rw [hbNZ, haZ]; rfl) hb
            (by rw [ha0, Rat.zero_add]; exact Rat.le_refl)
            (by rw [ha0, Rat.zero_add, Rat.add_assoc]
                exact rat_le_of_add_nonneg (by rw [ha0, Rat.zero_add] at hnn; exact hnn))
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          obtain ⟨hnan, hno⟩ := fadd_nearestOrOverflow ha hb
          have hseq : r = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
          have hsFin : f64IsFinite (f64Add a b) = true :=
            f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
          rw [hseq]
          have ht :=
            ivNextUp_tight_31 (fadd_isNearestF64 ha hb hsFin) (fadd_mixedRnErr ha hb hsFin) habs
          exact hQ (ivNextUp (f64Add a b)) (by unfold f64AddHiDet; rw [hbNZ, haNZ]; rfl)
            ht.1 ht.2.1 ht.2.2
    · exact False.elim (((f64IsFinite_iff_expMask b).mp hb) hbNF)
  · exact False.elim (((f64IsFinite_iff_expMask a).mp ha) haNF)

public theorem f64_mul_hi_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64MulHiTightSpec xs m Q X → Func.wp Γ f64_mul_hi_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X ⟨ha, hb, habs, hQ⟩
  unfold Func.wp f64_mul_hi_body
  have hnn : 0 ≤ (31 / 10) * u64 * (f64ValRat a * f64ValRat b).abs + 4 * eta64 :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_f_nn 31 10 (by decide))
      (Rat.le_of_lt u64_pos)) (rat_abs_nonneg _))
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
  fsteps_straight
  fguard => _ haNF
  · fsteps_straight
    fguard => _ hbNF
    · fsteps_straight
      fguard => haZ haNZ
      · fsteps_straight
        have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff ha).mp haZ
        exact hQ 0#64 (by unfold f64MulHiDet; rw [haZ]; rfl) f64IsFinite_zero
          (by rw [f64ValRat_zero, ha0, Rat.zero_mul]; exact Rat.le_refl)
          (by rw [f64ValRat_zero, ha0, Rat.zero_mul, Rat.add_assoc]
              exact rat_le_of_add_nonneg (by rw [ha0, Rat.zero_mul] at hnn; exact hnn))
      · fsteps_straight
        fguard => hbZ hbNZ
        · fsteps_straight
          have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hb).mp hbZ
          exact hQ 0#64 (by unfold f64MulHiDet; rw [haNZ, hbZ]; rfl) f64IsFinite_zero
            (by rw [f64ValRat_zero, hb0, Rat.mul_zero]; exact Rat.le_refl)
            (by rw [f64ValRat_zero, hb0, Rat.mul_zero, Rat.add_assoc]
                exact rat_le_of_add_nonneg (by rw [hb0, Rat.mul_zero] at hnn; exact hnn))
        · fsteps_straight
          rename_i r hRel
          refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
          unfold f64NextUpSpec; fsteps_straight
          obtain ⟨hnan, hno⟩ := fmul_nearestOrOverflow ha hb
          have hpeq : r = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hRel hnan
          have hpFin : f64IsFinite (f64Mul a b) = true :=
            f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 habs (by decide))
          rw [hpeq]
          have ht :=
            ivNextUp_tight_31 (fmul_isNearestF64 ha hb hpFin) (fmul_mixedRnErr ha hb hpFin) habs
          exact hQ (ivNextUp (f64Mul a b)) (by unfold f64MulHiDet; rw [haNZ, hbNZ]; rfl)
            ht.1 ht.2.1 ht.2.2
    · exact False.elim (((f64IsFinite_iff_expMask b).mp hb) hbNF)
  · exact False.elim (((f64IsFinite_iff_expMask a).mp ha) haNF)

public theorem f64_sqrt_hi_det_tight_wp (Γ : Env) (hUp : Γ.Has "f64_next_up" f64NextUpSpec) :
    ∀ xs m Q X, f64SqrtHiDetTightSpec xs m Q X → Func.wp Γ f64_sqrt_hi_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X ⟨hx, hxNN, hxBd, hQ⟩
  unfold Func.wp f64_sqrt_hi_body
  fsteps_straight
  fguard => _ hxNF
  · fsteps_straight
    fguard => hxLt _
    · exact False.elim (Rat.not_le.mpr ((fcmpLeaf_lt_zero_iff hx).mp hxLt) hxNN)
    · fsteps_straight
      fguard => hxZ hxNZ
      · fsteps_straight
        have hx0 : f64ValRat x = 0 := (fcmpLeaf_eq_zero_iff hx).mp hxZ
        refine hQ 0#64 (by unfold f64SqrtHiDet; rw [hxZ]; rfl) f64IsFinite_zero
          (by rw [f64ValRat_zero]; exact Rat.le_refl)
          (by rw [f64ValRat_zero, hx0]; unfold ratSq; rw [Rat.mul_zero]; exact Rat.le_refl)
          fun B hB _ => ?_
        rw [f64ValRat_zero]
        exact Rat.add_nonneg
          (Rat.mul_nonneg (Rat.add_nonneg (by decide)
            (Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos))) hB)
          (Rat.mul_nonneg (by decide) (Rat.le_of_lt eta64_pos))
      · fsteps_straight
        rename_i r hRel
        refine head_wp_call (vs := (r, ())) rfl (hUp (r, ()) mem _ X ?_)
        unfold f64NextUpSpec; dsimp only; fsteps_straight
        obtain ⟨hnan, hsFin⟩ := fsqrt_finite_of_nonneg hx hxNN
        have hreq : r = f64Sqrt x := floatResultRel_eq_pack_of_res_not_nan hRel hnan
        rw [hreq]
        have h5 := ivNextUp_sqrt_5u hx hxNN hxBd hsFin
        exact hQ (ivNextUp (f64Sqrt x)) (by unfold f64SqrtHiDet; rw [hxNZ]; rfl)
          h5.1 h5.2.1 h5.2.2.1 h5.2.2.2
  · exact False.elim (((f64IsFinite_iff_expMask x).mp hx) hxNF)

public theorem f64AddHiComp_of_tight {Γ : Env} (h : Γ.Has "f64_add_hi" f64AddHiTightSpec) :
    Γ.Has "f64_add_hi" f64AddHiCompSpec := fun (a, b, ()) m Q X ⟨ha, hb, habs, hQ⟩ =>
  h (a, b, ()) m Q X ⟨ha, hb, habs, fun r _ hrF hGe hLe =>
    hQ r hrF hGe (Rat.le_trans hLe (rat_add_le_r (4 * eta64) (rat_add_le_l _ (by
      rw [Rat.mul_assoc (31 / 10 : Rat), Rat.mul_assoc 4]
      exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 31 10 4 (by decide) (by decide))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _))))))⟩

public theorem f64MulHiComp_of_tight {Γ : Env} (h : Γ.Has "f64_mul_hi" f64MulHiTightSpec) :
    Γ.Has "f64_mul_hi" f64MulHiCompSpec := fun (a, b, ()) m Q X ⟨ha, hb, habs, hQ⟩ =>
  h (a, b, ()) m Q X ⟨ha, hb, habs, fun r _ hrF hGe hLe =>
    hQ r hrF hGe (Rat.le_trans hLe (rat_add_le_r (4 * eta64) (rat_add_le_l _ (by
      rw [Rat.mul_assoc (31 / 10 : Rat), Rat.mul_assoc 4]
      exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 31 10 4 (by decide) (by decide))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (rat_abs_nonneg _))))))⟩

public theorem f64SqrtHiComp_of_det_tight {Γ : Env}
    (h : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec) :
    Γ.Has "f64_sqrt_hi" f64SqrtHiCompSpec := fun (x, ()) m Q X ⟨hx, hxNN, hxBd, hQ⟩ =>
  h (x, ()) m Q X ⟨hx, hxNN, hxBd, fun r _ hrF hrNN hGe hUb =>
    hQ r hrF hrNN hGe fun B hB hBsq =>
      Rat.le_trans (hUb B hB hBsq) (rat_add_le_r (8 * eta64)
        (Rat.mul_le_mul_of_nonneg_right
          (rat_add_le_l 1 (Rat.mul_le_mul_of_nonneg_right (by decide : (5 : Rat) ≤ 8)
            (Rat.le_of_lt u64_pos))) hB))⟩

#assert_std3 f64_add_hi_tight_wp
#assert_std3 f64_mul_hi_tight_wp
#assert_std3 f64_sqrt_hi_det_tight_wp

/-! ## 2. Active `GROUP_SGL` (`sStar gF > 0`, `g1 - g0 ≤ 4`) Pure Math Helpers (`<= std3`) -/

@[expose] public def t2SglUsqDet (scale : BitVec 64) (betaWs : List (BitVec 64)) (g0 : Nat) :
    Nat → BitVec 64
  | 0 => 0#64
  | k + 1 =>
    let uj := f64Mul scale (betaWs.getD (g0 + k) 0#64)
    f64AddHiDet (t2SglUsqDet scale betaWs g0 k) (f64MulHiDet uj uj)

private theorem f64_nonneg_of_nearest {x : Rat} {z : BitVec 64}
    (hx : 0 ≤ x) (hnear : IsNearestF64 x z) : 0 ≤ f64ValRat z := by
  by_cases hlt : f64ValRat z < 0
  · exfalso
    have h0 := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, rat_zero_sub, rat_abs_neg, rat_abs_of_nn hx] at h0
    have hneg : f64ValRat z - x < 0 := by
      have h := rat_sub_le_l (f64ValRat z) hx; rw [rat_sub_zero] at h
      exact rat_lt_of_le_of_lt h hlt
    have hnotnn : ¬ 0 ≤ f64ValRat z - x := Rat.not_le.mpr hneg
    rw [rat_abs_eq, ite_eq_right hnotnn, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg] at h0
    have hle := rat_sub_le_r x h0
    rw [Rat.add_sub_cancel, Rat.sub_self] at hle
    have hpos : 0 < -f64ValRat z := by
      have h := rat_sub_pos_of_lt hlt; rwa [rat_zero_sub] at h
    exact Rat.not_le.mpr hpos hle
  · exact rat_le_of_not_lt hlt

/-- Rational lower/upper bounds on `S2 = ‖β_g‖₂²` for an active `GROUP_SGL` block (`<= std3`). -/
public theorem t2_sgl_act_S2_bounds {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) {β : RVec P.p} (hBox : P.BoxFeas β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) :
    let S2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
    T2.δ_sc ≤ T2.sStar gF ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = ratSq (T2.sStar gF) ∧
    ratSq ((3 / 4) * T2.sStar gF) ≤ S2 ∧
    pow2Z (-202) ≤ S2 ∧ S2 ≤ ratSq ((P.p : Rat) * T2.R.M_β) ∧ S2 ≤ pow2Z 240 := by
  intro S2
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hsEq : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = ratSq (T2.sStar gF) :=
    hscSgl.1
  have hδLeS : T2.δ_sc ≤ T2.sStar gF := by
    rcases hscSgl.2 with hge | ⟨hs0, _⟩
    · exact hge
    · exfalso; exact Rat.lt_irrefl (hs0 ▸ hsPos)
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hLge2 : 2 ≤ T2.L_ident := by
    unfold Tier2DualGapRegime.L_ident
    have hsum1 : (1 : Rat) ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
        (P.p : Rat) * T2.R.M_w + 1 :=
      rat_le_of_nonneg_add (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt T2.R.hLmaxPos)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
          (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg _)))
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw))
    have hm1 := rat_mul_le_mul_nn (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1) hp1 hsum1
    rw [Rat.one_mul] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by decide : (0 : Rat) ≤ 2)
    rwa [Rat.mul_one] at hm2
  have hLpos : 0 < T2.L_ident := rat_lt_of_lt_of_le (by decide : (0 : Rat) < 2) hLge2
  have hNear1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      ratSq (β c - T2.βstar c)) ≤ ratSq (T2.sStar gF / 4) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
        ratSq (β c - T2.βstar c)) ≤ normSq (vecSub β T2.βstar) := by
      unfold rangeSum normSq vecSub; exact finSum_le fun c => by
        by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte]; exact Rat.le_refl
        · simp only [hr, ↓reduceIte]; exact ratSq_nonneg _
    have hmin := rat_min_le_right (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))
    have hdiv : T2.δ_sc / (4 * T2.L_ident) ≤ T2.sStar gF / 4 := by
      rw [rat_div_le_iff (rat_mul_pos (by decide) hLpos), rat_div_mul_assoc,
        rat_mul_left_comm (T2.sStar gF) 4 T2.L_ident,
        rat_mul_div_cancel_left (by decide : (4 : Rat) ≠ 0)]
      have hL1 : (1 : Rat) ≤ T2.L_ident := Rat.le_trans (by decide : (1 : Rat) ≤ 2) hLge2
      have hmul := Rat.mul_le_mul_of_nonneg_left hL1 (Rat.le_of_lt hsPos)
      rw [Rat.mul_one] at hmul; exact Rat.le_trans hδLeS hmul
    have h2 : ratSq (T2.δ_sc / (4 * T2.L_ident)) ≤ ratSq (T2.sStar gF / 4) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt T2.hsc.1) (rat_mul_pos (by decide) hLpos)),
          rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hsPos) (by decide))]
        exact hdiv)
    exact Rat.le_trans h1 (Rat.le_trans hβNear (Rat.le_trans hmin h2))
  have hS2ge : ratSq ((3 / 4) * T2.sStar gF) ≤ S2 := by
    by_cases hle : ratSq ((3 / 4) * T2.sStar gF) ≤ S2
    · exact hle
    · exfalso
      have hcs := cauchy_schwarz_sq
        (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0)
        (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0)
      have hd : dot (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0)
          (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c) := by
        unfold dot rangeSum; exact finSum_congr fun c => by
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte, Rat.mul_zero]
      have hn1 : normSq (fun c : Fin P.p =>
          if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then β c else 0) = S2 := by
        unfold normSq S2 rangeSum; exact finSum_congr fun c => by
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte]; unfold ratSq; exact Rat.mul_zero 0
      have hn2 : normSq (fun c : Fin P.p =>
          if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then T2.βstar c else 0) =
          ratSq (T2.sStar gF) := by
        rw [← hsEq]; unfold normSq rangeSum; exact finSum_congr fun c => by
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]
          · simp only [hr, ↓reduceIte]; unfold ratSq; exact Rat.mul_zero 0
      rw [hd, hn1, hn2] at hcs
      have hexp : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c - T2.βstar c)) =
          S2 + ratSq (T2.sStar gF) - 2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
            β c * T2.βstar c) := by
        rw [← hsEq]; unfold S2 rangeSum; rw [← finSum_mul_left, ← finSum_add, ← finSum_sub]
        exact finSum_congr fun c => by
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]
            rw [rat_sq_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
              rat_add_right_comm (ratSq (β c)) (-(2 * β c * T2.βstar c)) (ratSq (T2.βstar c)),
              Rat.mul_assoc 2]
          · simp only [hr, ↓reduceIte, Rat.add_zero, Rat.mul_zero, rat_sub_zero]
      have h2d : S2 + (15 / 16) * ratSq (T2.sStar gF) ≤ 2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
          β c * T2.βstar c) := by
        have hq : ratSq (T2.sStar gF / 4) = (1 / 16) * ratSq (T2.sStar gF) := by
          unfold ratSq
          rw [rat_div_mul_div, rat_nmul 4 4 16 rfl, Rat.div_def, Rat.mul_comm,
            ← Rat.one_mul (16 : Rat)⁻¹, ← Rat.div_def]
        rw [hexp, hq] at hNear1
        have hstep := rat_sub_le_r ((1 / 16) * ratSq (T2.sStar gF)) (rat_le_add_of_sub_le hNear1)
        rw [Rat.add_sub_cancel] at hstep
        have h15 : S2 + ratSq (T2.sStar gF) - (1 / 16) * ratSq (T2.sStar gF) =
            S2 + (15 / 16) * ratSq (T2.sStar gF) := by
          have h1 : (15 / 16 : Rat) * ratSq (T2.sStar gF) + (1 / 16) * ratSq (T2.sStar gF) =
              ratSq (T2.sStar gF) := by
            rw [← Rat.add_mul, rat_f_add 15 16 1 16 1 1 (by decide) (by decide) (by decide) rfl,
              rat_div_one, Rat.one_mul]
          conv => lhs; lhs; rhs; rw [← h1]
          rw [← Rat.add_assoc S2, Rat.add_sub_cancel]
        rwa [h15] at hstep
      have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
      have hLnn : 0 ≤ S2 + (15 / 16) * ratSq (T2.sStar gF) :=
        Rat.add_nonneg hS2nn (Rat.mul_nonneg (rat_f_nn 15 16 (by decide)) (ratSq_nonneg _))
      have hsq2d : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) ≤ 4 * S2 * ratSq (T2.sStar gF) := by
        have h1 : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) ≤
            ratSq (2 * rangeSum (P.g0 gF) (P.g1 gF) (fun c => β c * T2.βstar c)) :=
          rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn hLnn, rat_abs_of_nn (Rat.le_trans hLnn h2d)]; exact h2d)
        rw [rat_sq_mul,
          show ratSq (2 : Rat) = 4 from by unfold ratSq; exact rat_nmul 2 2 4 rfl] at h1
        have h4 := Rat.mul_le_mul_of_nonneg_left hcs (by decide : (0 : Rat) ≤ 4)
        rw [← Rat.mul_assoc] at h4
        exact Rat.le_trans h1 h4
      have hfac : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) - 4 * S2 * ratSq (T2.sStar gF) =
          ((9 / 16) * ratSq (T2.sStar gF) - S2) * ((25 / 16) * ratSq (T2.sStar gF) - S2) := by
        have hprod : ((9 / 16 : Rat) * ratSq (T2.sStar gF) - S2) *
            ((25 / 16) * ratSq (T2.sStar gF) - S2) =
            ratSq S2 - (17 / 8) * (S2 * ratSq (T2.sStar gF)) +
              (225 / 256) * ratSq (ratSq (T2.sStar gF)) := by
          rw [rat_sub_mul, rat_mul_sub, rat_mul_sub]
          have hc1 : (9 / 16 : Rat) * ratSq (T2.sStar gF) * ((25 / 16) * ratSq (T2.sStar gF)) =
              (225 / 256) * ratSq (ratSq (T2.sStar gF)) := by
            rw [Rat.mul_assoc (9 / 16 : Rat), rat_mul_left_comm (ratSq (T2.sStar gF)) (25 / 16),
              ← Rat.mul_assoc (9 / 16 : Rat),
              rat_f_mul 9 16 25 16 225 256 (by decide) (by decide) (by decide) rfl]
            rfl
          have hc2 : (9 / 16 : Rat) * ratSq (T2.sStar gF) * S2 +
              S2 * ((25 / 16) * ratSq (T2.sStar gF)) = (17 / 8) * (S2 * ratSq (T2.sStar gF)) := by
            rw [Rat.mul_assoc (9 / 16 : Rat), Rat.mul_comm (ratSq (T2.sStar gF)) S2,
              rat_mul_left_comm S2 (25 / 16), ← Rat.add_mul,
              rat_f_add 9 16 25 16 17 8 (by decide) (by decide) (by decide) rfl]
          have aux : ∀ a b c d : Rat, (a - b) - (c - d) = d - (b + c) + a := fun a b c d => by
            rw [Rat.sub_eq_add_neg (a - b), Rat.sub_eq_add_neg c d, Rat.neg_add, Rat.neg_neg,
              Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg d, Rat.neg_add,
              Rat.add_assoc a (-b), Rat.add_comm (-c) d, ← Rat.add_assoc (-b) d (-c),
              Rat.add_comm (-b) d, Rat.add_assoc d (-b) (-c), Rat.add_comm a]
          rw [aux, hc1, hc2]; rfl
        have hlhs : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) - 4 * S2 * ratSq (T2.sStar gF) =
            ratSq S2 - (17 / 8) * (S2 * ratSq (T2.sStar gF)) +
              (225 / 256) * ratSq (ratSq (T2.sStar gF)) := by
          rw [rat_sq_add, rat_sq_mul,
            show ratSq (15 / 16 : Rat) = 225 / 256 from by
              unfold ratSq; exact rat_f_mul 15 16 15 16 225 256 (by decide) (by decide)
                (by decide) rfl,
            show 2 * S2 * ((15 / 16) * ratSq (T2.sStar gF)) =
              (15 / 8) * (S2 * ratSq (T2.sStar gF)) from by
              rw [Rat.mul_assoc 2, rat_mul_left_comm S2 (15 / 16), ← Rat.mul_assoc 2 (15 / 16),
                rat_i_mul_f 2 15 16 15 8 (by decide) (by decide) rfl],
            Rat.mul_assoc 4 S2, Rat.sub_eq_add_neg (ratSq S2 + _ + _),
            rat_add_right_comm (ratSq S2 + _) ((225 / 256) * ratSq (ratSq (T2.sStar gF))),
            Rat.add_assoc (ratSq S2)]
          congr 1; rw [Rat.sub_eq_add_neg]; congr 1
          have hsub : (17 / 8 : Rat) + 15 / 8 = 4 := by
            rw [rat_f_add 17 8 15 8 4 1 (by decide) (by decide) (by decide) rfl, rat_div_one]
          rw [← hsub, Rat.add_mul, Rat.neg_add, Rat.add_comm (-(17 / 8 * _)),
            ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
        rw [hlhs, hprod]
      have hq34 : ratSq ((3 / 4) * T2.sStar gF) = (9 / 16) * ratSq (T2.sStar gF) := by
        rw [rat_sq_mul]
        congr 1; unfold ratSq; exact rat_f_mul 3 4 3 4 9 16 (by decide) (by decide) (by decide) rfl
      have hlt1 : 0 < (9 / 16) * ratSq (T2.sStar gF) - S2 :=
        rat_sub_pos_of_lt (hq34 ▸ rat_lt_of_not_le hle)
      have hlt2 : 0 < (25 / 16) * ratSq (T2.sStar gF) - S2 := by
        have h925 := Rat.mul_le_mul_of_nonneg_right
          (rat_fle 9 16 25 16 (by decide) (by decide) (by decide)) (ratSq_nonneg (T2.sStar gF))
        exact rat_lt_of_lt_of_le hlt1 (rat_sub_le_r S2 h925)
      have hpos := rat_mul_pos hlt1 hlt2
      rw [← hfac] at hpos
      have hle0 : ratSq (S2 + (15 / 16) * ratSq (T2.sStar gF)) - 4 * S2 * ratSq (T2.sStar gF) ≤ 0 :=
        by have h := rat_sub_le_r (4 * S2 * ratSq (T2.sStar gF)) hsq2d; rwa [Rat.sub_self] at h
      exact Rat.not_le.mpr hpos hle0
  have hS2_202 : pow2Z (-202) ≤ S2 := by
    have h1 : pow2Z (-101) ≤ (3 / 4) * T2.sStar gF := by
      have hhalf : pow2Z (-101) = (1 / 2) * pow2Z (-100) := by
        rw [show (-100 : Int) = (-101) + 1 from rfl, pow2Z_add_one (-101), ← Rat.mul_assoc,
          rat_f_mul_i 1 2 2 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
      rw [hhalf]
      have h2 := Rat.mul_le_mul_of_nonneg_right
        (rat_fle 1 2 3 4 (by decide) (by decide) (by decide)) (Rat.le_of_lt (pow2Z_pos (-100)))
      exact Rat.le_trans h2
        (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans T2.hδ_lo hδLeS) (rat_f_nn 3 4 (by decide)))
    have hsq : ratSq (pow2Z (-101)) ≤ ratSq ((3 / 4) * T2.sStar gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-101))),
          rat_abs_of_nn (Rat.mul_nonneg (rat_f_nn 3 4 (by decide)) (Rat.le_of_lt hsPos))]
        exact h1)
    have hp : ratSq (pow2Z (-101)) = pow2Z (-202) := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [hp] at hsq; exact Rat.le_trans hsq hS2ge
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hS2ub : S2 ≤ ratSq ((P.p : Rat) * T2.R.M_β) := by
    have h1 : S2 ≤ finSum (fun _ : Fin P.p => ratSq T2.R.M_β) := by
      unfold S2 rangeSum; exact finSum_le fun c => by
        by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte]
          exact rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn T2.R.hMβ]; exact (t2_pen_coord_bd T2 hBox c).1)
        · simp only [hr, ↓reduceIte]; exact ratSq_nonneg _
    rw [finSum_const] at h1
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq
      have h := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p))
      rwa [Rat.one_mul] at h
    have h2 := Rat.mul_le_mul_of_nonneg_right hpSq (ratSq_nonneg T2.R.M_β)
    rw [← rat_sq_mul] at h2
    exact Rat.le_trans h1 h2
  have hS2_240 : S2 ≤ pow2Z 240 := by
    have hpb := pow2Z_mul_le_z (c := 120) Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1
      (by decide)
    have hsq : ratSq ((P.p : Rat) * T2.R.M_β) ≤ pow2Z 240 := by
      unfold ratSq
      exact pow2Z_mul_le_z (c := 240) (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ)
        (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ) hpb hpb (by decide)
    exact Rat.le_trans hS2ub hsq
  exact ⟨hδLeS, hsEq, hS2ge, hS2_202, hS2ub, hS2_240⟩

/-- Plain FP `bnorm2 += beta[j] * beta[j]` step for `m ≤ 4` (`<= std3`). -/
public theorem t2_sgl_act_bnorm2_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p) (hk4 : j - g0 <
      4)
    {bn2 bj : BitVec 64} (hbnF : f64IsFinite bn2 = true) (hbnNN : 0 ≤ f64ValRat bn2)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hLo : (1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) -
        4 * ((j - g0 : Nat) : Rat) * eta64 ≤ f64ValRat bn2)
    (hUb : f64ValRat bn2 ≤ (1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c =>
      ratSq (β c)) +
        4 * ((j - g0 : Nat) : Rat) * eta64) :
    let b2 := f64Mul bj bj
    let bn2' := f64Add bn2 b2
    f64IsFinite b2 = true ∧ f64IsFinite bn2' = true ∧ 0 ≤ f64ValRat bn2' ∧
    (1 - 4 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c => ratSq (β c)) -
        4 * ((j + 1 - g0 : Nat) : Rat) * eta64 ≤ f64ValRat bn2' ∧
    f64ValRat bn2' ≤ (1 + 4 * ((j + 1 - g0 : Nat) : Rat) * u64) * rangeSum g0 (j + 1) (fun c =>
      ratSq (β c)) +
        4 * ((j + 1 - g0 : Nat) : Rat) * eta64 := by
  intro b2 bn2'
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hMβ2 : ratSq T2.R.M_β ≤ pow2Z 200 := by
    unfold ratSq
    exact pow2Z_mul_le_z (c := 200) T2.R.hMβ T2.R.hMβ T2.R.hNoOverflow.2.2.1
      T2.R.hNoOverflow.2.2.1 (by decide)
  have hβcLe : ∀ c : Fin P.p, ratSq (β c) ≤ pow2Z 200 := fun c =>
    Rat.le_trans (rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn T2.R.hMβ]; exact (t2_pen_coord_bd T2 hBox c).1)) hMβ2
  have hb2Le : ratSq (β ⟨j, hj⟩) ≤ pow2Z 200 := hβcLe ⟨j, hj⟩
  have hb2_950 : (f64ValRat bj * f64ValRat bj).abs ≤ pow2Z 950 := by
    rw [hbjV, rat_abs_of_nn (show 0 ≤ β ⟨j, hj⟩ * β ⟨j, hj⟩ from ratSq_nonneg _)]
    exact Rat.le_trans hb2Le (pow2Z_le_of_le (by decide))
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hbjF hbjF
  have hb2F : f64IsFinite b2 = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000 hb2_950 (by decide))
  have hb2Err := fmul_mixedRnErr hbjF hbjF hb2F
  unfold MixedRnErr at hb2Err
  rw [hbjV, rat_abs_of_nn (show 0 ≤ β ⟨j, hj⟩ * β ⟨j, hj⟩ from ratSq_nonneg _)] at hb2Err
  have hb2NN : 0 ≤ f64ValRat b2 :=
    f64_nonneg_of_nearest (ratSq_nonneg (f64ValRat bj)) (fmul_isNearestF64 hbjF hbjF hb2F)
  have hkLe4 : ((j - g0 : Nat) : Rat) ≤ 4 :=
    (show ((4 : Nat) : Rat) = 4 from rfl) ▸ Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk4)
  have hS2le : rangeSum g0 j (fun c => ratSq (β c)) ≤ 4 * pow2Z 200 := by
    have h1 := rangeSum_le (g0 := g0) (g1 := j) (fun c _ _ => hβcLe c)
    rw [rangeSum_const hg0 (Nat.le_of_lt hj)] at h1
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos 200)))
  have h16u : 16 * u64 ≤ 1 / 4 := by
    rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
    exact u64_mul_le_pow2 16 4 (-2) (by decide) (by decide)
  have h4ku : 4 * ((j - g0 : Nat) : Rat) * u64 ≤ 1 / 4 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right hkLe4 huNN) (by decide : (0 : Rat) ≤ 4)
    rw [← Rat.mul_assoc 4, ← Rat.mul_assoc 4, rat_nmul 4 4 16 rfl] at h1
    exact Rat.le_trans h1 h16u
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  have hsum950 : (f64ValRat bn2 + f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.add_nonneg hbnNN hb2NN)]
    have h1 : f64ValRat bn2 ≤ 6 * pow2Z 200 := by
      have h4kuNN : 0 ≤ 4 * ((j - g0 : Nat) : Rat) * u64 :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) Rat.natCast_nonneg) huNN
      have hm2 := Rat.mul_le_mul_of_nonneg_left hS2le
        (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) h4kuNN)
      have h54 : 1 + 4 * ((j - g0 : Nat) : Rat) * u64 ≤ 5 / 4 := by
        have h := rat_add_le_l (1 : Rat) h4ku
        rwa [rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl] at h
      have hm3 := Rat.mul_le_mul_of_nonneg_right h54
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt (pow2Z_pos 200)))
      rw [← Rat.mul_assoc (5 / 4 : Rat) 4,
        rat_f_mul_i 5 4 4 5 1 (by decide) (by decide) rfl, rat_div_one] at hm3
      have h16e : 4 * ((j - g0 : Nat) : Rat) * eta64 ≤ pow2Z 200 := by
        have ha := Rat.mul_le_mul_of_nonneg_left
          (Rat.mul_le_mul_of_nonneg_right hkLe4 heNN) (by decide : (0 : Rat) ≤ 4)
        rw [← Rat.mul_assoc 4, ← Rat.mul_assoc 4, rat_nmul 4 4 16 rfl] at ha
        exact Rat.le_trans ha (eta64_mul_le_pow2 16 4 200 (by decide) (by decide))
      have h56 : 5 * pow2Z 200 + pow2Z 200 = 6 * pow2Z 200 := by
        conv => lhs; rhs; rw [← Rat.one_mul (pow2Z 200)]
        rw [← Rat.add_mul, rat_nadd 5 1 6 rfl]
      exact Rat.le_trans hUb (h56 ▸ rat_add_le_add (Rat.le_trans hm2 hm3) h16e)
    have h2 : f64ValRat b2 ≤ 2 * pow2Z 200 := by
      have h1' := rat_le_add_of_sub_le (rat_abs_le_iff.mp hb2Err).2
      have h1u : u64 * ratSq (β ⟨j, hj⟩) ≤ (1 / 2) * pow2Z 200 := by
        have hu12 : u64 ≤ 1 / 2 := by
          unfold u64; rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by decide)
        exact rat_mul_le_mul_nn huNN (ratSq_nonneg _) hu12 hb2Le
      have he : eta64 ≤ (1 / 2) * pow2Z 200 := by
        have h199 : (1 / 2 : Rat) * pow2Z 200 = pow2Z 199 := by
          rw [show (200 : Int) = 199 + 1 from rfl, pow2Z_add_one 199, ← Rat.mul_assoc,
            rat_f_mul_i 1 2 2 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
        rw [h199]; unfold eta64; exact pow2Z_le_of_le (by decide)
      have hsum := rat_add_le_add hb2Le (rat_add_le_add h1u he)
      rw [← Rat.add_mul, rat_f_add 1 2 1 2 1 1 (by decide) (by decide) (by decide) rfl,
        rat_div_one, Rat.one_mul,
        show pow2Z 200 + pow2Z 200 = 2 * pow2Z 200 from by
          have x : (1 : Rat) * pow2Z 200 + 1 * pow2Z 200 = (1 + 1) * pow2Z 200 :=
            (Rat.add_mul 1 1 _).symm
          rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at x] at hsum
      exact Rat.le_trans h1' hsum
    have h62 : 6 * pow2Z 200 + 2 * pow2Z 200 = pow2Z 203 := by
      rw [← Rat.add_mul, rat_nadd 6 2 8 rfl, pow2Z_mul_pow2_nat 3 8 200 203 rfl rfl]
    exact Rat.le_trans (h62 ▸ rat_add_le_add h1 h2) (pow2Z_le_of_le (by decide))
  obtain ⟨_, haddNO⟩ := fadd_nearestOrOverflow hbnF hb2F
  have hbnF' : f64IsFinite bn2' = true :=
    f64IsFinite_of_nearestOrOverflow_lt haddNO (pow2Z_le_lt_maxFinP_1000 hsum950 (by decide))
  have haddErr := fadd_mixedRnErr hbnF hb2F hbnF'
  unfold MixedRnErr at haddErr; rw [rat_abs_of_nn (Rat.add_nonneg hbnNN hb2NN)] at haddErr
  have hbnNN' : 0 ≤ f64ValRat bn2' :=
    f64_nonneg_of_nearest (Rat.add_nonneg hbnNN hb2NN) (fadd_isNearestF64 hbnF hb2F hbnF')
  have hstep := rangeSum_step hg0 hj (fun c => ratSq (β c))
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [Nat.sub_add_comm hg0, Rat.natCast_add]; rfl
  rw [rat_abs_le_iff] at hb2Err haddErr
  have hS2nn : 0 ≤ rangeSum g0 j (fun c => ratSq (β c)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have huProd1 : 1 - 4 * (((j - g0 : Nat) : Rat) + 1) * u64 ≤
      (1 - u64) * (1 - 4 * ((j - g0 : Nat) : Rat) * u64) := by
    rw [rat_sub_mul 1 u64, Rat.one_mul, rat_mul_sub u64 1, Rat.mul_one,
      Rat.mul_add 4, Rat.mul_one, Rat.add_mul,
      Rat.sub_eq_add_neg (1 - 4 * ((j - g0 : Nat) : Rat) * u64),
      Rat.sub_eq_add_neg u64, Rat.neg_add, Rat.neg_neg, Rat.sub_eq_add_neg 1,
      Rat.sub_eq_add_neg 1, Rat.neg_add, ← Rat.add_assoc 1]
    have h41 : -(4 * u64) ≤ -u64 := rat_neg_le_neg (by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 4) huNN
      rwa [Rat.one_mul] at h)
    have hnn := Rat.mul_nonneg huNN
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
        (Rat.natCast_nonneg (a := j - g0))) huNN)
    exact Rat.le_trans (rat_add_le_l _ h41) (rat_add_le_l _ (rat_le_of_add_nonneg hnn))
  have huProd2 : (1 + u64) * (1 + 4 * ((j - g0 : Nat) : Rat) * u64) ≤
      1 + 4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    rw [Rat.add_mul 1 u64, Rat.one_mul, Rat.mul_add u64 1, Rat.mul_one,
      Rat.mul_add 4, Rat.mul_one, Rat.add_mul, ← Rat.add_assoc 1]
    have hm := Rat.mul_le_mul_of_nonneg_left h4ku huNN
    have hsum := rat_add_le_l u64 hm
    have h14 : u64 + u64 * (1 / 4) ≤ 4 * u64 := by
      rw [Rat.mul_comm u64 (1 / 4)]
      conv => lhs; lhs; rw [← Rat.one_mul u64]
      rw [← Rat.add_mul, rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl]
      exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 5 4 4 (by decide) (by decide)) huNN
    exact rat_add_le_l _ (Rat.le_trans hsum h14)
  have huProd3 : (1 + u64) * (1 + u64) ≤ 1 + 4 * (((j - g0 : Nat) : Rat) + 1) * u64 := by
    rw [Rat.add_mul 1 u64, Rat.one_mul, Rat.mul_add u64 1, Rat.mul_one,
      Rat.add_assoc 1 u64, Rat.mul_add 4, Rat.mul_one, Rat.add_mul]
    have hu2 : u64 * u64 ≤ u64 := by
      have h := Rat.mul_le_mul_of_nonneg_right hu1 huNN; rwa [Rat.one_mul] at h
    have h3u : u64 + (u64 + u64 * u64) ≤ 4 * u64 := by
      have h := rat_add_le_l u64 (rat_add_le_l u64 hu2)
      have h3 : u64 + (u64 + u64) = 3 * u64 := by
        have h2 : u64 + u64 = 2 * u64 := by
          have x : (1 : Rat) * u64 + 1 * u64 = (1 + 1) * u64 := (Rat.add_mul 1 1 u64).symm
          rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at x
        rw [h2, Rat.add_comm]; conv => lhs; rhs; rw [← Rat.one_mul u64]
        rw [← Rat.add_mul, rat_nadd 2 1 3 rfl]
      rw [h3] at h
      exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (by decide : (3 : Rat) ≤ 4) huNN)
    exact rat_add_le_l 1 (Rat.le_trans h3u
      (rat_le_of_nonneg_add (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) huNN)))
  have huProd4 : 1 - 4 * (((j - g0 : Nat) : Rat) + 1) * u64 ≤ (1 - u64) * (1 - u64) := by
    rw [rat_sub_mul 1 u64, Rat.one_mul, rat_mul_sub u64 1, Rat.mul_one,
      Rat.mul_add 4, Rat.mul_one, Rat.add_mul,
      Rat.sub_eq_add_neg (1 - u64), Rat.sub_eq_add_neg u64, Rat.neg_add, Rat.neg_neg,
      Rat.sub_eq_add_neg 1, Rat.sub_eq_add_neg 1, Rat.neg_add,
      Rat.add_assoc 1 (-u64) (-u64 + u64 * u64)]
    have h42 : -(4 * ((j - g0 : Nat) : Rat) * u64) + -(4 * u64) ≤ -u64 + -u64 := by
      have h1 : -(4 * ((j - g0 : Nat) : Rat) * u64) ≤ 0 := by
        have h := rat_neg_le_neg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
          (Rat.natCast_nonneg (a := j - g0))) huNN)
        rwa [Rat.neg_zero] at h
      have h2 : -(4 * u64) ≤ -u64 + -u64 := by
        have h2u : u64 + u64 ≤ 4 * u64 := by
          have x : (1 : Rat) * u64 + 1 * u64 = (1 + 1) * u64 := (Rat.add_mul 1 1 u64).symm
          rw [Rat.one_mul, rat_nadd 1 1 2 rfl] at x
          rw [x]; exact Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) huNN
        have hn := rat_neg_le_neg h2u; rwa [Rat.neg_add] at hn
      have h := rat_add_le_add h1 h2; rwa [Rat.zero_add] at h
    exact rat_add_le_l 1 (Rat.le_trans h42
      (by rw [← Rat.add_assoc]; exact rat_le_of_add_nonneg (Rat.mul_nonneg huNN huNN)))
  have huEta : (1 + u64) * (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) + eta64 ≤
      4 * (((j - g0 : Nat) : Rat) + 1) * eta64 := by
    rw [Rat.add_mul 1 u64, Rat.one_mul, Rat.mul_add u64,
      Rat.mul_add 4, Rat.mul_one, Rat.add_mul]
    have h1 : u64 * (4 * ((j - g0 : Nat) : Rat) * eta64) ≤ eta64 := by
      rw [← Rat.mul_assoc u64, Rat.mul_comm u64 (4 * ((j - g0 : Nat) : Rat))]
      have h := Rat.mul_le_mul_of_nonneg_right
        (Rat.le_trans h4ku (rat_fle_i 1 4 1 (by decide) (by decide))) heNN
      rwa [Rat.one_mul] at h
    have h2 : u64 * eta64 ≤ eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right hu1 heNN; rwa [Rat.one_mul] at h
    have hre : (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) +
        (u64 * (4 * ((j - g0 : Nat) : Rat) * eta64) + u64 * eta64) + eta64 =
        4 * ((j - g0 : Nat) : Rat) * eta64 +
        (eta64 + (u64 * (4 * ((j - g0 : Nat) : Rat) * eta64) + u64 * eta64) + eta64) := by
      rw [Rat.add_assoc (4 * ((j - g0 : Nat) : Rat) * eta64),
        Rat.add_assoc (4 * ((j - g0 : Nat) : Rat) * eta64)]
    rw [hre]
    have h4e : eta64 + (u64 * (4 * ((j - g0 : Nat) : Rat) * eta64) + u64 * eta64) + eta64 ≤
        4 * eta64 := by
      have hs := rat_add_le_r eta64 (rat_add_le_l eta64 (rat_add_le_add h1 h2))
      have he4 : eta64 + (eta64 + eta64) + eta64 = 4 * eta64 := by
        have h2e : eta64 + eta64 = 2 * eta64 := by
          have x : (1 : Rat) * eta64 + 1 * eta64 = (1 + 1) * eta64 := (Rat.add_mul 1 1 eta64).symm
          rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at x
        rw [h2e, Rat.add_assoc, Rat.add_comm (2 * eta64), ← Rat.add_assoc, h2e,
          ← Rat.add_mul, rat_nadd 2 2 4 rfl]
      rwa [he4] at hs
    exact rat_add_le_l _ h4e
  have h1muNN : 0 ≤ 1 - u64 := rat_sub_nonneg_of_le hu1
  have h1puNN : 0 ≤ 1 + u64 := Rat.add_nonneg (by decide) huNN
  have hb2Lo : (1 - u64) * ratSq (β ⟨j, hj⟩) - eta64 ≤ f64ValRat b2 := by
    have h := rat_le_of_neg_le_sub hb2Err.1
    rw [Rat.sub_eq_add_neg (β ⟨j, hj⟩ * β ⟨j, hj⟩), Rat.neg_add, ← Rat.add_assoc,
      ← Rat.sub_eq_add_neg (β ⟨j, hj⟩ * β ⟨j, hj⟩), ← Rat.sub_eq_add_neg] at h
    have h1 : (1 - u64) * ratSq (β ⟨j, hj⟩) =
        β ⟨j, hj⟩ * β ⟨j, hj⟩ - u64 * (β ⟨j, hj⟩ * β ⟨j, hj⟩) := by
      unfold ratSq; rw [rat_sub_mul, Rat.one_mul]
    rwa [← h1] at h
  have hb2Ub : f64ValRat b2 ≤ (1 + u64) * ratSq (β ⟨j, hj⟩) + eta64 := by
    have h := rat_le_add_of_sub_le hb2Err.2
    rw [← Rat.add_assoc] at h
    have h1 : (1 + u64) * ratSq (β ⟨j, hj⟩) =
        β ⟨j, hj⟩ * β ⟨j, hj⟩ + u64 * (β ⟨j, hj⟩ * β ⟨j, hj⟩) := by
      unfold ratSq; rw [Rat.add_mul, Rat.one_mul]
    rwa [← h1] at h
  have haddLo : (1 - u64) * (f64ValRat bn2 + f64ValRat b2) - eta64 ≤ f64ValRat bn2' := by
    have h := rat_le_of_neg_le_sub haddErr.1
    rw [Rat.sub_eq_add_neg (f64ValRat bn2 + f64ValRat b2), Rat.neg_add, ← Rat.add_assoc,
      ← Rat.sub_eq_add_neg (f64ValRat bn2 + f64ValRat b2), ← Rat.sub_eq_add_neg] at h
    have h1 : (1 - u64) * (f64ValRat bn2 + f64ValRat b2) =
        (f64ValRat bn2 + f64ValRat b2) - u64 * (f64ValRat bn2 + f64ValRat b2) := by
      rw [rat_sub_mul, Rat.one_mul]
    rwa [← h1] at h
  have haddUb : f64ValRat bn2' ≤ (1 + u64) * (f64ValRat bn2 + f64ValRat b2) + eta64 := by
    have h := rat_le_add_of_sub_le haddErr.2
    rw [← Rat.add_assoc] at h
    have h1 : (1 + u64) * (f64ValRat bn2 + f64ValRat b2) =
        (f64ValRat bn2 + f64ValRat b2) + u64 * (f64ValRat bn2 + f64ValRat b2) := by
      rw [Rat.add_mul, Rat.one_mul]
    rwa [← h1] at h
  have hLo1 : (1 - u64) * ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c =>
      ratSq (β c)) + (1 - u64) * ratSq (β ⟨j, hj⟩)) -
      (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) - eta64 ≤ f64ValRat bn2' := by
    have hsum := rat_add_le_add hLo hb2Lo
    have hre : ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) -
        4 * ((j - g0 : Nat) : Rat) * eta64) + ((1 - u64) * ratSq (β ⟨j, hj⟩) - eta64) =
        ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
          (1 - u64) * ratSq (β ⟨j, hj⟩)) - (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) := by
      have aux : ∀ a b c d : Rat, (a - b) + (c - d) = (a + c) - (b + d) := fun a b c d => by
        rw [Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg c d, Rat.sub_eq_add_neg (a + c), Rat.neg_add,
          Rat.add_assoc a (-b), Rat.add_left_comm (-b) c (-d), ← Rat.add_assoc a c]
      exact aux _ _ _ _
    rw [hre] at hsum
    have h1 := Rat.mul_le_mul_of_nonneg_left hsum h1muNN
    rw [rat_mul_sub] at h1
    have h2 : (1 - u64) * (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) ≤
        4 * ((j - g0 : Nat) : Rat) * eta64 + eta64 := by
      have h := Rat.mul_le_mul_of_nonneg_right
        (by have x := rat_sub_le_l (1 : Rat) huNN; rwa [rat_sub_zero] at x)
        (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
          (Rat.natCast_nonneg (a := j - g0))) heNN) heNN)
      rwa [Rat.one_mul] at h
    exact Rat.le_trans (rat_sub_le_r eta64 (Rat.le_trans (rat_sub_le_l _ h2) h1)) haddLo
  have hUb1 : f64ValRat bn2' ≤
      (1 + u64) * ((1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
        (1 + u64) * ratSq (β ⟨j, hj⟩)) +
      (1 + u64) * (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) + eta64 := by
    have hsum := rat_add_le_add hUb hb2Ub
    have hre : ((1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
        4 * ((j - g0 : Nat) : Rat) * eta64) + ((1 + u64) * ratSq (β ⟨j, hj⟩) + eta64) =
        ((1 + 4 * ((j - g0 : Nat) : Rat) * u64) * rangeSum g0 j (fun c => ratSq (β c)) +
          (1 + u64) * ratSq (β ⟨j, hj⟩)) + (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) := by
      have aux : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
        rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
      exact aux _ _ _ _
    rw [hre] at hsum
    have h1 := Rat.mul_le_mul_of_nonneg_left hsum h1puNN
    rw [Rat.mul_add (1 + u64) ((1 + 4 * ((j - g0 : Nat) : Rat) * u64) *
      rangeSum g0 j (fun c => ratSq (β c)) + (1 + u64) * ratSq (β ⟨j, hj⟩))] at h1
    exact Rat.le_trans haddUb (rat_add_le_r eta64 h1)
  have hmL1 := Rat.mul_le_mul_of_nonneg_right huProd1 hS2nn
  have hmL2 := Rat.mul_le_mul_of_nonneg_right huProd4 (ratSq_nonneg (β ⟨j, hj⟩))
  have hmU1 := Rat.mul_le_mul_of_nonneg_right huProd2 hS2nn
  have hmU2 := Rat.mul_le_mul_of_nonneg_right huProd3 (ratSq_nonneg (β ⟨j, hj⟩))
  refine ⟨hb2F, hbnF', hbnNN', ?_, ?_⟩
  · rw [hstep, hsub, Rat.mul_add (1 - 4 * (((j - g0 : Nat) : Rat) + 1) * u64)]
    have h1 := rat_add_le_add hmL1 hmL2
    rw [Rat.mul_assoc (1 - u64), Rat.mul_assoc (1 - u64), ← Rat.mul_add (1 - u64)] at h1
    have he2 : 4 * ((j - g0 : Nat) : Rat) * eta64 + eta64 + eta64 ≤
        4 * (((j - g0 : Nat) : Rat) + 1) * eta64 := by
      rw [Rat.mul_add 4, Rat.mul_one, Rat.add_mul, Rat.add_assoc]
      have h2e : eta64 + eta64 ≤ 4 * eta64 := by
        have x : (1 : Rat) * eta64 + 1 * eta64 = (1 + 1) * eta64 := (Rat.add_mul 1 1 eta64).symm
        rw [Rat.one_mul, rat_nadd 1 1 2 rfl] at x
        rw [x]; exact Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) heNN
      exact rat_add_le_l _ h2e
    have hreL : (1 - u64) * ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) *
        rangeSum g0 j (fun c => ratSq (β c)) + (1 - u64) * ratSq (β ⟨j, hj⟩)) -
        (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64) - eta64 =
        (1 - u64) * ((1 - 4 * ((j - g0 : Nat) : Rat) * u64) *
          rangeSum g0 j (fun c => ratSq (β c)) + (1 - u64) * ratSq (β ⟨j, hj⟩)) -
        (4 * ((j - g0 : Nat) : Rat) * eta64 + eta64 + eta64) := by
      have aux : ∀ a b c : Rat, a - b - c = a - (b + c) := fun a b c => by
        rw [Rat.sub_eq_add_neg (a - b), Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg a (b + c),
          Rat.neg_add, Rat.add_assoc]
      exact aux _ _ _
    rw [hreL] at hLo1
    exact Rat.le_trans (rat_sub_le_sub h1 he2) hLo1
  · rw [hstep, hsub, Rat.mul_add (1 + 4 * (((j - g0 : Nat) : Rat) + 1) * u64)]
    have h1 := rat_add_le_add hmU1 hmU2
    rw [Rat.mul_assoc (1 + u64), Rat.mul_assoc (1 + u64), ← Rat.mul_add (1 + u64)] at h1
    rw [Rat.add_assoc ((1 + u64) * _)] at hUb1
    exact Rat.le_trans hUb1 (rat_add_le_add h1 huEta)

private theorem rat_le_of_mul_le_mul_left_pos {k a b : Rat} (hk : 0 < k) (h : k * a ≤ k * b) :
    a ≤ b := by
  by_cases hlt : b < a
  · exfalso
    have hpos := rat_mul_pos hk (rat_sub_pos_of_lt hlt)
    rw [rat_mul_sub] at hpos
    have hle0 : k * a - k * b ≤ 0 := by have x := rat_sub_le_r (k * b) h; rwa [Rat.sub_self] at x
    exact Rat.not_le.mpr hpos hle0
  · exact rat_le_of_not_lt hlt

private theorem rat_mul_div_sq (a b c d : Rat) :
    ratSq (a * (b / c)) * d = ratSq a * (ratSq b * (d / ratSq c)) := by
  rw [rat_sq_mul, Rat.mul_assoc (ratSq a)]
  congr 1; unfold ratSq
  rw [rat_div_mul_div, rat_div_mul_assoc, rat_mul_div_assoc]

private theorem t2_sgl_init_sc_sq_bounds {gwV bnormV sc0V S2 : Rat}
    (hS2nn : 0 ≤ S2) (hbnormPos : 0 < bnormV) (hdivNN : 0 ≤ gwV / bnormV)
    (hsc0NN : 0 ≤ sc0V) (h32u : 32 * u64 ≤ 1 / 4) (h1m54NN : 0 ≤ 1 - (5 / 4) * u64)
    (hbnSqBounds : (1 - 24 * u64) * S2 ≤ ratSq bnormV ∧ ratSq bnormV ≤ (1 + 24 * u64) * S2)
    (hscLo : (1 - (5 / 4) * u64) * (gwV / bnormV) ≤ sc0V)
    (hscUb : sc0V ≤ (1 + (5 / 4) * u64) * (gwV / bnormV)) :
    (1 - 30 * u64) * ratSq gwV ≤ ratSq sc0V * S2 ∧
    ratSq sc0V * S2 ≤ (1 + 30 * u64) * ratSq gwV := by
  have huNN := Rat.le_of_lt u64_pos
  have hbnSqPos : 0 < ratSq bnormV := rat_mul_pos hbnormPos hbnormPos
  have hbnSqNe : ratSq bnormV ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hbnSqPos)
  constructor
  · have hsq1 : ratSq ((1 - (5 / 4) * u64) * (gwV / bnormV)) ≤ ratSq sc0V :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg h1m54NN hdivNN), rat_abs_of_nn hsc0NN]; exact hscLo)
    have hm := Rat.mul_le_mul_of_nonneg_right hsq1 hS2nn
    rw [rat_mul_div_sq] at hm
    have h1p24Pos : 0 < 1 + 24 * u64 :=
      rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1)
        (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) huNN))
    have h1p24Ne : 1 + 24 * u64 ≠ 0 := fun h => Rat.lt_irrefl (h ▸ h1p24Pos)
    have hSdiv : 1 / (1 + 24 * u64) ≤ S2 / ratSq bnormV := by
      rw [rat_div_le_iff h1p24Pos]
      have h1 := rat_div_le_div_of_nonneg_right hbnSqBounds.2 hbnSqPos
      rwa [rat_div_self hbnSqNe, Rat.mul_comm (1 + 24 * u64) S2, ← rat_div_mul_assoc] at h1
    have hfrac : (1 - 30 * u64) * (1 + 24 * u64) ≤ ratSq (1 - (5 / 4) * u64) := by
      rw [rat_sub_mul 1, Rat.one_mul, Rat.mul_add (30 * u64), Rat.mul_one, rat_sq_sub,
        show ratSq (1 : Rat) = 1 from by unfold ratSq; exact Rat.mul_one 1, Rat.mul_one,
        ← Rat.mul_assoc 2, rat_i_mul_f 2 5 4 5 2 (by decide) (by decide) rfl,
        Rat.sub_eq_add_neg (1 + 24 * u64), Rat.neg_add, Rat.add_assoc 1 (24 * u64),
        ← Rat.add_assoc (24 * u64) (-(30 * u64)),
        show 24 * u64 + -(30 * u64) = -(6 * u64) from by
          have x : 24 * u64 + 6 * u64 = 30 * u64 := by rw [← Rat.add_mul, rat_nadd 24 6 30 rfl]
          rw [← x, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add],
        ← Rat.add_assoc 1 (-(6 * u64)), Rat.sub_eq_add_neg 1 ((5 / 2) * u64)]
      have h65 : -(6 * u64) ≤ -((5 / 2) * u64) :=
        rat_neg_le_neg (Rat.mul_le_mul_of_nonneg_right (rat_fle_i 5 2 6 (by decide) (by decide))
          huNN)
      have hneg : -(30 * u64 * (24 * u64)) ≤ 0 := by
        have h := rat_neg_le_neg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 30) huNN)
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 24) huNN))
        rwa [Rat.neg_zero] at h
      have hstep := rat_add_le_add (rat_add_le_l 1 h65) hneg
      rw [Rat.add_zero] at hstep
      exact Rat.le_trans hstep (rat_le_of_add_nonneg (ratSq_nonneg _))
    have hdivLe : 1 - 30 * u64 ≤ ratSq (1 - (5 / 4) * u64) * (1 / (1 + 24 * u64)) := by
      have h1 := rat_div_le_div_of_nonneg_right hfrac h1p24Pos
      rw [rat_mul_div_cancel_right h1p24Ne] at h1
      rw [rat_mul_div_assoc, Rat.mul_one]; exact h1
    have hm1 := Rat.mul_le_mul_of_nonneg_left hSdiv
      (Rat.mul_nonneg (ratSq_nonneg (1 - (5 / 4) * u64)) (ratSq_nonneg gwV))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hdivLe (ratSq_nonneg gwV)
    rw [Rat.mul_assoc (ratSq (1 - (5 / 4) * u64)),
      Rat.mul_comm (1 / (1 + 24 * u64)) (ratSq gwV)] at hm2
    rw [Rat.mul_assoc (ratSq (1 - (5 / 4) * u64)), Rat.mul_assoc (ratSq (1 - (5 / 4) * u64))] at hm1
    exact Rat.le_trans hm2 (Rat.le_trans hm1 hm)
  · have hsq1 : ratSq sc0V ≤ ratSq ((1 + (5 / 4) * u64) * (gwV / bnormV)) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hsc0NN, rat_abs_of_nn (Rat.mul_nonneg
          (Rat.add_nonneg (by decide) (Rat.mul_nonneg (rat_f_nn 5 4 (by decide)) huNN)) hdivNN)]
        exact hscUb)
    have hm := Rat.mul_le_mul_of_nonneg_right hsq1 hS2nn
    rw [rat_mul_div_sq] at hm
    have h24u : 24 * u64 ≤ 1 / 4 := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (by decide : (24 : Rat) ≤ 32) huNN) h32u
    have h1m24Pos : 0 < 1 - 24 * u64 := rat_sub_pos_of_lt (rat_lt_of_le_of_lt h24u
      (Rat.lt_iff_le_and_ne.mpr ⟨rat_fle_i 1 4 1 (by decide) (by decide), fun heq => by
        have h4 : (1 / 4 : Rat) * 4 = 1 * 4 := congrArg (· * 4) heq
        rw [rat_f_mul_i 1 4 4 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul] at h4
        exact absurd h4 (by decide)⟩))
    have h1m24Ne : 1 - 24 * u64 ≠ 0 := fun h => Rat.lt_irrefl (h ▸ h1m24Pos)
    have hSdiv : S2 / ratSq bnormV ≤ 1 / (1 - 24 * u64) := by
      rw [rat_div_le_iff hbnSqPos, rat_div_mul_assoc, Rat.one_mul]
      have h1 := rat_div_le_div_of_nonneg_right hbnSqBounds.1 h1m24Pos
      rwa [rat_mul_div_cancel_left h1m24Ne] at h1
    have hfrac : ratSq (1 + (5 / 4) * u64) ≤ (1 + 30 * u64) * (1 - 24 * u64) := by
      have h800 := u64_mul_le_one 800 10 (by decide) (by decide)
      rw [rat_sq_add, show ratSq (1 : Rat) = 1 from by unfold ratSq; exact Rat.mul_one 1,
        Rat.mul_one, rat_sq_mul, show ratSq (5 / 4 : Rat) = 25 / 16 from by
          unfold ratSq; exact rat_f_mul 5 4 5 4 25 16 (by decide) (by decide) (by decide) rfl,
        ← Rat.mul_assoc 2, rat_i_mul_f 2 5 4 5 2 (by decide) (by decide) rfl,
        Rat.add_mul 1, Rat.one_mul, rat_mul_sub (30 * u64), Rat.mul_one,
        Rat.sub_eq_add_neg 1 (24 * u64), Rat.sub_eq_add_neg (30 * u64),
        Rat.add_assoc 1 (-(24 * u64)), ← Rat.add_assoc (-(24 * u64)) (30 * u64),
        show -(24 * u64) + 30 * u64 = 6 * u64 from by
          have x : 24 * u64 + 6 * u64 = 30 * u64 := by rw [← Rat.add_mul, rat_nadd 24 6 30 rfl]
          rw [← x, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add],
        Rat.add_assoc 1 ((5 / 2) * u64)]
      have h25u : (25 / 16) * (u64 * u64) + 30 * u64 * (24 * u64) ≤ u64 := by
        rw [Rat.mul_assoc 30, rat_mul_left_comm u64 24 u64, ← Rat.mul_assoc 30 24,
          rat_nmul 30 24 720 rfl, ← Rat.add_mul]
        have hle800 : (25 / 16 : Rat) + 720 ≤ 800 := by
          have h1 := rat_add_le_r (720 : Rat) (rat_fle_i 25 16 2 (by decide) (by decide))
          rw [rat_nadd 2 720 722 rfl] at h1; exact Rat.le_trans h1 (by decide)
        have hm1 := Rat.mul_le_mul_of_nonneg_right hle800 (Rat.mul_nonneg huNN huNN)
        rw [← Rat.mul_assoc 800 u64 u64] at hm1
        have hm2 := Rat.mul_le_mul_of_nonneg_right h800 huNN; rw [Rat.one_mul] at hm2
        exact Rat.le_trans hm1 hm2
      have hstep : (5 / 2) * u64 + (25 / 16) * (u64 * u64) ≤
          6 * u64 + -(30 * u64 * (24 * u64)) := by
        have h1 : (25 / 16) * (u64 * u64) ≤ u64 - 30 * u64 * (24 * u64) := by
          have x := rat_sub_le_r (30 * u64 * (24 * u64)) h25u
          rwa [Rat.add_sub_cancel] at x
        have h2 := rat_add_le_l ((5 / 2) * u64) h1
        rw [Rat.sub_eq_add_neg u64, ← Rat.add_assoc ((5 / 2) * u64) u64] at h2
        have h72 : (5 / 2) * u64 + u64 ≤ 6 * u64 := by
          conv => lhs; rhs; rw [← Rat.one_mul u64]
          rw [← Rat.add_mul, Rat.add_comm (5 / 2 : Rat) 1,
            rat_i_add_f 1 5 2 7 2 (by decide) (by decide) rfl]
          exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 7 2 6 (by decide) (by decide)) huNN
        exact Rat.le_trans h2 (rat_add_le_r _ h72)
      exact rat_add_le_l 1 hstep
    have hdivLe : ratSq (1 + (5 / 4) * u64) * (1 / (1 - 24 * u64)) ≤ 1 + 30 * u64 := by
      have h1 := rat_div_le_div_of_nonneg_right hfrac h1m24Pos
      rw [rat_mul_div_cancel_right h1m24Ne] at h1
      rw [rat_mul_div_assoc, Rat.mul_one]; exact h1
    have hm1 := Rat.mul_le_mul_of_nonneg_left hSdiv
      (Rat.mul_nonneg (ratSq_nonneg (1 + (5 / 4) * u64)) (ratSq_nonneg gwV))
    have hm2 := Rat.mul_le_mul_of_nonneg_right hdivLe (ratSq_nonneg gwV)
    rw [Rat.mul_assoc (ratSq (1 + (5 / 4) * u64)),
      Rat.mul_comm (1 / (1 - 24 * u64)) (ratSq gwV)] at hm2
    rw [Rat.mul_assoc (ratSq (1 + (5 / 4) * u64)), Rat.mul_assoc (ratSq (1 + (5 / 4) * u64))] at hm1
    exact Rat.le_trans hm (Rat.le_trans hm1 hm2)

/-- Initial active-SGL `scale0 = gw / sqrt(bnorm2)` bounds (`<= std3`). -/
public theorem t2_sgl_act_init_scale {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {S2 : Rat} (hS2lo : pow2Z (-202) ≤ S2) (hS2hi : S2 ≤ pow2Z 240)
    {gw bn2 : BitVec 64} (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hbnF : f64IsFinite bn2 = true)
    (hbnLo : (1 - 16 * u64) * S2 - 16 * eta64 ≤ f64ValRat bn2)
    (hbnUb : f64ValRat bn2 ≤ (1 + 16 * u64) * S2 + 16 * eta64) :
    let bnorm := f64Sqrt bn2
    let sc0 := f64Div gw bnorm
    0 < f64ValRat bn2 ∧ f64IsFinite bnorm = true ∧ 0 < f64ValRat bnorm ∧
    f64IsFinite sc0 = true ∧ pow2Z (-200) ≤ f64ValRat sc0 ∧ f64ValRat sc0 ≤ pow2Z 250 ∧
    (1 - 30 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc0) * S2 ∧
    ratSq (f64ValRat sc0) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) := by
  intro bnorm sc0
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have h16eLe : 16 * eta64 ≤ u64 * S2 := by
    have h2 : pow2Z (-255) ≤ u64 * S2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hS2lo huNN
      unfold u64 at hm ⊢; rw [← pow2Z_add] at hm; exact hm
    exact Rat.le_trans (eta64_mul_le_pow2 16 4 (-255) (by decide) (by decide)) h2
  have hbnLo' : (1 - 17 * u64) * S2 ≤ f64ValRat bn2 := by
    have h1 : (1 - 17 * u64) * S2 = (1 - 16 * u64) * S2 - u64 * S2 := by
      rw [rat_sub_mul, rat_sub_mul, Rat.one_mul,
        Rat.sub_eq_add_neg (S2 - 16 * u64 * S2), Rat.sub_eq_add_neg S2, Rat.sub_eq_add_neg S2,
        Rat.add_assoc S2, ← Rat.neg_add, ← Rat.add_mul,
        show 16 * u64 + u64 = 17 * u64 from by
          conv => lhs; rhs; rw [← Rat.one_mul u64]
          rw [← Rat.add_mul, rat_nadd 16 1 17 rfl]]
    rw [h1]; exact Rat.le_trans (rat_sub_le_l _ h16eLe) hbnLo
  have hbnUb' : f64ValRat bn2 ≤ (1 + 17 * u64) * S2 := by
    have h1 : (1 + 16 * u64) * S2 + u64 * S2 = (1 + 17 * u64) * S2 := by
      rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.add_assoc S2, ← Rat.add_mul,
        show 16 * u64 + u64 = 17 * u64 from by
          conv => lhs; rhs; rw [← Rat.one_mul u64]
          rw [← Rat.add_mul, rat_nadd 16 1 17 rfl]]
    exact Rat.le_trans hbnUb (h1 ▸ rat_add_le_l _ h16eLe)
  have h32u : 32 * u64 ≤ 1 / 4 := by
    rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
    exact u64_mul_le_pow2 32 5 (-2) (by decide) (by decide)
  have h1sub14 : (1 : Rat) - 1 / 4 = 3 / 4 := by
    have hs : (3 / 4 : Rat) + 1 / 4 = 1 := by
      rw [rat_f_add 3 4 1 4 1 1 (by decide) (by decide) (by decide) rfl, rat_div_one]
    conv => lhs; lhs; rw [← hs]
    exact Rat.add_sub_cancel
  have hS2pos : 0 < S2 := rat_lt_of_lt_of_le (pow2Z_pos (-202)) hS2lo
  have hS2nn : 0 ≤ S2 := Rat.le_of_lt hS2pos
  have h17u : 17 * u64 ≤ 1 / 4 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (by decide : (17 : Rat) ≤ 32) huNN) h32u
  have h34_17 : (3 / 4 : Rat) ≤ 1 - 17 * u64 := by
    have h := rat_sub_le_l (1 : Rat) h17u; rwa [h1sub14] at h
  have hbnPos : 0 < f64ValRat bn2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h34_17 hS2nn
    exact rat_lt_of_lt_of_le (rat_mul_pos (rat_div_pos (by decide) (by decide)) hS2pos)
      (Rat.le_trans hm hbnLo')
  have hbnFsq : f64IsFinite bnorm = true := (fsqrt_finite_of_nonneg hbnF (Rat.le_of_lt hbnPos)).2
  obtain ⟨hbnNN, hdnSq, hupSq⟩ := sqrt_bracket_rat hbnF (Rat.le_of_lt hbnPos) hbnFsq
  have hnotNan := isFloatNaN_of_f64IsFinite_true hbnFsq
  have hbnAbs1000 : (f64ValRat bnorm).abs ≤ pow2Z 1000 := by
    have hbn900 : f64ValRat bn2 ≤ pow2Z 900 := by
      have h17le : 1 + 17 * u64 ≤ 2 := by
        have h := rat_add_le_l (1 : Rat)
          (Rat.le_trans h17u (rat_fle_i 1 4 1 (by decide) (by decide)))
        rwa [rat_nadd 1 1 2 rfl] at h
      have h1 := rat_mul_le_mul_nn (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) huNN))
        hS2nn h17le hS2hi
      rw [← pow2Z_add_one 240] at h1
      exact Rat.le_trans hbnUb' (Rat.le_trans h1 (pow2Z_le_of_le (by decide)))
    have hup := ivNextUp_sqrt_bound hbnF (Rat.le_of_lt hbnPos) hbn900 hbnFsq
    have hB450 : f64ValRat bn2 ≤ ratSq (pow2Z 450) := by
      unfold ratSq; rw [← pow2Z_add]; exact hbn900
    have hb := hup.2.2.2 (pow2Z 450) (Rat.le_of_lt (pow2Z_pos 450)) hB450
    have hlt := f64ValRat_lt_nextUp hbnFsq (by
      have h1 := hup.1; rwa [f64IsFinite_ivNextUp _ hnotNan] at h1)
    rw [← ivNextUp_valRat_eq_f64NextUp _ hnotNan] at hlt
    have h18le : 1 + 8 * u64 ≤ 2 := by
      have h8 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide : (8 : Rat) ≤ 32) huNN)
        (Rat.le_trans h32u (rat_fle_i 1 4 1 (by decide) (by decide)))
      have h := rat_add_le_l (1 : Rat) h8; rwa [rat_nadd 1 1 2 rfl] at h
    have h1 := Rat.mul_le_mul_of_nonneg_right h18le (Rat.le_of_lt (pow2Z_pos 450))
    rw [← pow2Z_add_one 450] at h1
    have h2 : 8 * eta64 ≤ pow2Z 451 := eta64_mul_le_pow2 8 3 451 (by decide) (by decide)
    rw [rat_abs_of_nn hbnNN]
    exact Rat.le_trans (Rat.le_of_lt hlt)
      (Rat.le_trans hb (Rat.le_trans (pow2Z_sum2_le (c := 452) rfl h1 h2)
        (pow2Z_le_of_le (by decide))))
  have hupErr := ivNextUp_finite_and_err hbnFsq hbnAbs1000
  have hdnErr := ivNextDn_finite_and_err hbnFsq hbnAbs1000
  have hupF : f64IsFinite (f64NextUp bnorm) = true := by
    have h := hupErr.1; rwa [f64IsFinite_ivNextUp _ hnotNan] at h
  have hdnF : f64IsFinite (f64NextDn bnorm) = true := by
    have h := hdnErr.1; rwa [f64IsFinite_ivNextDn _ hnotNan] at h
  have hupStep : f64ValRat (f64NextUp bnorm) ≤ (1 + 2 * u64) * f64ValRat bnorm + 2 * eta64 := by
    have h := rat_le_add_of_sub_le hupErr.2.2
    rw [ivNextUp_valRat_eq_f64NextUp _ hnotNan, rat_abs_of_nn hbnNN, ← Rat.add_assoc] at h
    rw [Rat.add_mul, Rat.one_mul]; exact h
  have hdnStep : (1 - 2 * u64) * f64ValRat bnorm - 2 * eta64 ≤ f64ValRat (f64NextDn bnorm) := by
    have h := rat_le_add_of_sub_le hdnErr.2.2
    rw [ivNextDn_valRat_eq_f64NextDn _ hnotNan, rat_abs_of_nn hbnNN] at h
    change f64ValRat bnorm ≤ f64ValRat (f64NextDn bnorm) +
      (2 * u64 * f64ValRat bnorm + 2 * eta64) at h
    have h1 := rat_sub_le_r (2 * u64 * f64ValRat bnorm + 2 * eta64) h
    rw [Rat.add_sub_cancel] at h1
    rw [rat_sub_mul, Rat.one_mul, Rat.sub_eq_add_neg (f64ValRat bnorm - _),
      Rat.sub_eq_add_neg (f64ValRat bnorm), Rat.add_assoc (f64ValRat bnorm), ← Rat.neg_add,
      ← Rat.sub_eq_add_neg]
    exact h1
  have hupNN : 0 ≤ f64ValRat (f64NextUp bnorm) := by
    have h := hupErr.2.1; rw [ivNextUp_valRat_eq_f64NextUp _ hnotNan] at h
    exact Rat.le_trans hbnNN (Rat.le_of_lt h)
  have hbnLoCoarse : pow2Z (-102) ≤ f64ValRat bnorm := by
    by_cases hle : pow2Z (-102) ≤ f64ValRat bnorm
    · exact hle
    · exfalso
      have hbnLt : f64ValRat bnorm ≤ pow2Z (-102) := Rat.le_of_lt (rat_lt_of_not_le hle)
      have hupLe : f64ValRat (f64NextUp bnorm) ≤ (3 / 2) * pow2Z (-102) := by
        have h2u : 2 * u64 ≤ 1 / 4 := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 32) huNN) h32u
        have h54 : 1 + 2 * u64 ≤ 5 / 4 := by
          have h := rat_add_le_l (1 : Rat) h2u
          rwa [rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl] at h
        have hm := rat_mul_le_mul_nn (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) huNN))
          hbnNN h54 hbnLt
        have he : 2 * eta64 ≤ (1 / 4) * pow2Z (-102) := by
          have hq : (1 / 4 : Rat) * pow2Z (-102) = pow2Z (-104) := by
            rw [← pow2Z_mul_pow2_nat 2 4 (-104) (-102) rfl rfl, ← Rat.mul_assoc,
              rat_f_mul_i 1 4 4 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
          rw [hq]; exact eta64_mul_le_pow2 2 1 (-104) (by decide) (by decide)
        have hsum := rat_add_le_add hm he
        rw [← Rat.add_mul, rat_f_add 5 4 1 4 3 2 (by decide) (by decide) (by decide) rfl] at hsum
        exact Rat.le_trans hupStep hsum
      have hsq : ratSq (f64ValRat (f64NextUp bnorm)) ≤ (9 / 4) * pow2Z (-204) := by
        have h1 : ratSq (f64ValRat (f64NextUp bnorm)) ≤ ratSq ((3 / 2) * pow2Z (-102)) :=
          rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn hupNN, rat_abs_of_nn (Rat.mul_nonneg (rat_f_nn 3 2 (by decide))
              (Rat.le_of_lt (pow2Z_pos (-102))))]
            exact hupLe)
        rw [rat_sq_mul, show ratSq (3 / 2 : Rat) = 9 / 4 from by
          unfold ratSq; exact rat_f_mul 3 2 3 2 9 4 (by decide) (by decide) (by decide) rfl,
          show ratSq (pow2Z (-102)) = pow2Z (-204) from by unfold ratSq; rw [← pow2Z_add]; rfl]
          at h1
        exact h1
      have hlow : 3 * pow2Z (-204) ≤ f64ValRat bn2 := by
        have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hS2lo (rat_f_nn 3 4 (by decide)))
          (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h34_17 hS2nn) hbnLo')
        rwa [← pow2Z_mul_pow2_nat 2 4 (-204) (-202) rfl rfl, ← Rat.mul_assoc,
          rat_f_mul_i 3 4 4 3 1 (by decide) (by decide) rfl, rat_div_one] at h1
      have hcontra := Rat.le_trans hlow (Rat.le_trans (hupSq hupF) hsq)
      have hlt93 : (9 / 4 : Rat) < 3 := by
        have h1 : (3 : Rat) - 9 / 4 = 3 / 4 := by
          have hs : (9 / 4 : Rat) + 3 / 4 = 3 := by
            rw [rat_f_add 9 4 3 4 3 1 (by decide) (by decide) (by decide) rfl, rat_div_one]
          conv => lhs; lhs; rw [← hs]
          rw [Rat.add_comm (9 / 4 : Rat) (3 / 4), Rat.add_sub_cancel]
        exact Rat.lt_iff_le_and_ne.mpr ⟨rat_fle_i 9 4 3 (by decide) (by decide), fun heq => by
          rw [heq, Rat.sub_self] at h1
          exact Rat.lt_irrefl (h1 ▸ rat_div_pos (by decide : (0 : Rat) < 3) (by decide))⟩
      have hlt2 := rat_mul_pos (rat_sub_pos_of_lt hlt93) (pow2Z_pos (-204))
      rw [rat_sub_mul] at hlt2
      have hle0 := rat_sub_le_r ((9 / 4) * pow2Z (-204)) hcontra
      rw [Rat.sub_self] at hle0
      exact Rat.not_le.mpr hlt2 hle0
  have h2eLe : 2 * eta64 ≤ (1 / 4) * u64 * f64ValRat bnorm := by
    have hq : (1 / 4 : Rat) * u64 = pow2Z (-55) := by
      unfold u64; rw [← pow2Z_mul_pow2_nat 2 4 (-55) (-53) rfl rfl, ← Rat.mul_assoc,
        rat_f_mul_i 1 4 4 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
    have hm := Rat.mul_le_mul_of_nonneg_left hbnLoCoarse (hq ▸ Rat.le_of_lt (pow2Z_pos (-55)))
    rw [hq, ← pow2Z_add] at hm
    have hm' : pow2Z (-157) ≤ (1 / 4) * u64 * f64ValRat bnorm := by rw [hq]; exact hm
    exact Rat.le_trans (eta64_mul_le_pow2 2 1 (-157) (by decide) (by decide)) hm'
  have hbnSqBounds : (1 - 24 * u64) * S2 ≤ ratSq (f64ValRat bnorm) ∧
      ratSq (f64ValRat bnorm) ≤ (1 + 24 * u64) * S2 := by
    have hupLe : f64ValRat (f64NextUp bnorm) ≤ (1 + (9 / 4) * u64) * f64ValRat bnorm := by
      have h := Rat.le_trans hupStep (rat_add_le_l _ h2eLe)
      have hre : (1 + 2 * u64) * f64ValRat bnorm + (1 / 4) * u64 * f64ValRat bnorm =
          (1 + (9 / 4) * u64) * f64ValRat bnorm := by
        rw [← Rat.add_mul, Rat.add_assoc 1, ← Rat.add_mul,
          rat_i_add_f 2 1 4 9 4 (by decide) (by decide) rfl]
      rwa [hre] at h
    have hdnGe : (1 - (9 / 4) * u64) * f64ValRat bnorm ≤ f64ValRat (f64NextDn bnorm) := by
      have h := Rat.le_trans (rat_sub_le_l _ h2eLe) hdnStep
      have hre : (1 - 2 * u64) * f64ValRat bnorm - (1 / 4) * u64 * f64ValRat bnorm =
          (1 - (9 / 4) * u64) * f64ValRat bnorm := by
        rw [← rat_sub_mul, Rat.sub_eq_add_neg (1 - 2 * u64), Rat.sub_eq_add_neg 1, Rat.add_assoc 1,
          ← Rat.neg_add, ← Rat.add_mul, rat_i_add_f 2 1 4 9 4 (by decide) (by decide) rfl,
          ← Rat.sub_eq_add_neg]
      rwa [hre] at h
    have h94u : (9 / 4) * u64 ≤ 1 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 9 4 32 (by decide) (by decide)) huNN
      exact Rat.le_trans h1 (Rat.le_trans h32u (rat_fle_i 1 4 1 (by decide) (by decide)))
    have h1m94NN : 0 ≤ 1 - (9 / 4) * u64 := rat_sub_nonneg_of_le h94u
    have hdnNN : 0 ≤ f64ValRat (f64NextDn bnorm) :=
      Rat.le_trans (Rat.mul_nonneg h1m94NN hbnNN) hdnGe
    have hsqUp : f64ValRat bn2 ≤ ratSq (1 + (9 / 4) * u64) * ratSq (f64ValRat bnorm) := by
      rw [← rat_sq_mul]
      exact Rat.le_trans (hupSq hupF) (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hupNN, rat_abs_of_nn (Rat.mul_nonneg
          (Rat.add_nonneg (by decide) (Rat.mul_nonneg (rat_f_nn 9 4 (by decide)) huNN)) hbnNN)]
        exact hupLe))
    have hsqDn : ratSq (1 - (9 / 4) * u64) * ratSq (f64ValRat bnorm) ≤ f64ValRat bn2 := by
      rw [← rat_sq_mul]
      exact Rat.le_trans (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg h1m94NN hbnNN), rat_abs_of_nn hdnNN]; exact hdnGe))
        (hdnSq hdnF hdnNN)
    have h120u : 120 * u64 ≤ 1 := u64_mul_le_one 120 7 (by decide) (by decide)
    have hu2 : (81 / 16) * (u64 * u64) ≤ (1 / 2) * u64 := by
      have h16 := u64_mul_le_one 16 4 (by decide) (by decide)
      have h81 := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (rat_fle_i 81 16 8 (by decide) (by decide)) huNN)
        (by have h := Rat.mul_le_mul_of_nonneg_left h16 (rat_f_nn 1 2 (by decide))
            rwa [Rat.mul_one, ← Rat.mul_assoc,
              rat_f_mul_i 1 2 16 8 1 (by decide) (by decide) rfl, rat_div_one] at h)
      have hm := Rat.mul_le_mul_of_nonneg_right h81 huNN
      rwa [Rat.mul_assoc (81 / 16 : Rat)] at hm
    have h1 : ratSq (1 + (9 / 4) * u64) ≤ 1 + 5 * u64 := by
      rw [rat_sq_add, show ratSq (1 : Rat) = 1 from by unfold ratSq; exact Rat.mul_one 1,
        Rat.mul_one, rat_sq_mul, show ratSq (9 / 4 : Rat) = 81 / 16 from by
          unfold ratSq; exact rat_f_mul 9 4 9 4 81 16 (by decide) (by decide) (by decide) rfl,
        ← Rat.mul_assoc 2, rat_i_mul_f 2 9 4 9 2 (by decide) (by decide) rfl, Rat.add_assoc 1]
      have h := rat_add_le_l ((9 / 2) * u64) hu2
      rw [← Rat.add_mul, rat_f_add 9 2 1 2 5 1 (by decide) (by decide) (by decide) rfl,
        rat_div_one] at h
      exact rat_add_le_l 1 h
    have h2 : 1 - 5 * u64 ≤ ratSq (1 - (9 / 4) * u64) := by
      rw [rat_sq_sub, show ratSq (1 : Rat) = 1 from by unfold ratSq; exact Rat.mul_one 1,
        Rat.mul_one, ← Rat.mul_assoc 2, rat_i_mul_f 2 9 4 9 2 (by decide) (by decide) rfl]
      have h92 : (9 / 2) * u64 ≤ 5 * u64 :=
        Rat.mul_le_mul_of_nonneg_right (rat_fle_i 9 2 5 (by decide) (by decide)) huNN
      exact Rat.le_trans (rat_sub_le_l 1 h92) (rat_le_of_add_nonneg (ratSq_nonneg _))
    have hlo : (1 - 24 * u64) * S2 ≤ ratSq (f64ValRat bnorm) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (f64ValRat bnorm))
      have hfac : (1 + 5 * u64) * (1 - 24 * u64) ≤ 1 - 17 * u64 := by
        rw [Rat.add_mul 1, Rat.one_mul, rat_mul_sub (5 * u64), Rat.mul_one,
          Rat.sub_eq_add_neg 1 (24 * u64), Rat.sub_eq_add_neg (5 * u64),
          Rat.add_assoc 1 (-(24 * u64)), ← Rat.add_assoc (-(24 * u64)) (5 * u64),
          show -(24 * u64) + 5 * u64 = -(19 * u64) from by
            have h19 : 19 * u64 + 5 * u64 = 24 * u64 := by
              rw [← Rat.add_mul, rat_nadd 19 5 24 rfl]
            rw [← h19, Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]]
        rw [← Rat.add_assoc 1 (-(19 * u64)), Rat.sub_eq_add_neg 1 (17 * u64)]
        have hneg : -(5 * u64 * (24 * u64)) ≤ 0 := by
          have h := rat_neg_le_neg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 5) huNN)
            (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 24) huNN))
          rwa [Rat.neg_zero] at h
        have h1917 : -(19 * u64) ≤ -(17 * u64) :=
          rat_neg_le_neg (Rat.mul_le_mul_of_nonneg_right (by decide : (17 : Rat) ≤ 19) huNN)
        have h := rat_add_le_add (rat_add_le_l 1 h1917) hneg; rwa [Rat.add_zero] at h
      have hle' := Rat.le_trans (by
        have h := Rat.mul_le_mul_of_nonneg_right hfac hS2nn; rwa [Rat.mul_assoc] at h)
        (Rat.le_trans hbnLo' (Rat.le_trans hsqUp hm1))
      exact rat_le_of_mul_le_mul_left_pos
        (rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1)
          (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) huNN))) hle'
    have hhi : ratSq (f64ValRat bnorm) ≤ (1 + 24 * u64) * S2 := by
      have hm2 := Rat.mul_le_mul_of_nonneg_right h2 (ratSq_nonneg (f64ValRat bnorm))
      have hfac : 1 + 17 * u64 ≤ (1 - 5 * u64) * (1 + 24 * u64) := by
        rw [rat_sub_mul 1, Rat.one_mul, Rat.mul_add (5 * u64), Rat.mul_one,
          Rat.sub_eq_add_neg (1 + 24 * u64), Rat.neg_add, Rat.add_assoc 1 (24 * u64),
          ← Rat.add_assoc (24 * u64) (-(5 * u64)),
          show 24 * u64 + -(5 * u64) = 19 * u64 from by
            have h19 : 19 * u64 + 5 * u64 = 24 * u64 := by
              rw [← Rat.add_mul, rat_nadd 19 5 24 rfl]
            rw [← h19, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
        have h120 : 5 * u64 * (24 * u64) ≤ 2 * u64 := by
          rw [Rat.mul_assoc 5, rat_mul_left_comm u64 24 u64, ← Rat.mul_assoc 5 24,
            rat_nmul 5 24 120 rfl, ← Rat.mul_assoc 120 u64 u64]
          have h := Rat.mul_le_mul_of_nonneg_right h120u huNN; rw [Rat.one_mul] at h
          exact Rat.le_trans h (by
            have x := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) huNN
            rwa [Rat.one_mul] at x)
        have hneg := rat_neg_le_neg h120
        have h17 : 17 * u64 ≤ 19 * u64 + -(5 * u64 * (24 * u64)) := by
          have h := rat_add_le_l (19 * u64) hneg
          have h17eq : 19 * u64 + -(2 * u64) = 17 * u64 := by
            have x : 17 * u64 + 2 * u64 = 19 * u64 := by
              rw [← Rat.add_mul, rat_nadd 17 2 19 rfl]
            rw [← x, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
          rwa [h17eq] at h
        exact rat_add_le_l 1 h17
      have hle' := Rat.le_trans (Rat.le_trans hm2 (Rat.le_trans hsqDn hbnUb'))
        (by have h := Rat.mul_le_mul_of_nonneg_right hfac hS2nn; rwa [Rat.mul_assoc] at h)
      have hpos : 0 < 1 - 5 * u64 := rat_sub_pos_of_lt (rat_lt_of_le_of_lt
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide : (5 : Rat) ≤ 32) huNN) h32u)
        (by have h : (1 / 4 : Rat) ≤ 1 / 2 := rat_fle 1 4 1 2 (by decide) (by decide) (by decide)
            exact Rat.lt_iff_le_and_ne.mpr ⟨rat_fle_i 1 4 1 (by decide) (by decide), fun heq => by
              have h4 : (1 / 4 : Rat) * 4 = 1 * 4 := congrArg (· * 4) heq
              rw [rat_f_mul_i 1 4 4 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
                at h4
              exact absurd h4 (by decide)⟩))
      exact rat_le_of_mul_le_mul_left_pos hpos hle'
    exact ⟨hlo, hhi⟩
  have hbnRange : pow2Z (-102) ≤ f64ValRat bnorm ∧ f64ValRat bnorm ≤ pow2Z 121 := by
    have hhi : ratSq (f64ValRat bnorm) ≤ ratSq (pow2Z 121) := by
      have hp : ratSq (pow2Z 121) = pow2Z 242 := by unfold ratSq; rw [← pow2Z_add]; rfl
      have h24 : 1 + 24 * u64 ≤ 2 := by
        have h := rat_add_le_l (1 : Rat) (Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (by decide : (24 : Rat) ≤ 32) huNN)
          (Rat.le_trans h32u (rat_fle_i 1 4 1 (by decide) (by decide))))
        rwa [rat_nadd 1 1 2 rfl] at h
      have h1 := rat_mul_le_mul_nn
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) huNN)) hS2nn h24 hS2hi
      rw [← pow2Z_add_one 240] at h1
      rw [hp]; exact Rat.le_trans hbnSqBounds.2 (Rat.le_trans h1 (pow2Z_le_of_le (by decide)))
    exact ⟨hbnLoCoarse, rat_le_of_sq_le hbnNN (Rat.le_of_lt (pow2Z_pos 121)) hhi⟩
  have hbnormPos : 0 < f64ValRat bnorm := rat_lt_of_lt_of_le (pow2Z_pos (-102)) hbnRange.1
  have hbnormNe : f64ValRat bnorm ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hbnormPos)
  have hdivRange : pow2Z (-171) ≤ f64ValRat gw / f64ValRat bnorm ∧
      f64ValRat gw / f64ValRat bnorm ≤ pow2Z 202 := by
    rw [hgwV]
    have hlo : pow2Z (-171) ≤ P.gWeight gF / f64ValRat bnorm := by
      rw [rat_le_div_iff hbnormPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hbnRange.2 (Rat.le_of_lt (pow2Z_pos (-171)))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hm hgwLo
    have hhi : P.gWeight gF / f64ValRat bnorm ≤ pow2Z 202 := by
      rw [rat_div_le_iff hbnormPos]
      have hm := Rat.mul_le_mul_of_nonneg_left hbnRange.1 (Rat.le_of_lt (pow2Z_pos 202))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hgwHi hm
    exact ⟨hlo, hhi⟩
  have hdivNN : 0 ≤ f64ValRat gw / f64ValRat bnorm :=
    Rat.le_trans (Rat.le_of_lt (pow2Z_pos (-171))) hdivRange.1
  have hdiv950 : (f64ValRat gw / f64ValRat bnorm).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hdivNN]; exact Rat.le_trans hdivRange.2 (pow2Z_le_of_le (by decide))
  obtain ⟨_, hdivNO⟩ := fdiv_nearestOrOverflow hgwF hbnFsq hbnormNe
  have hsc0F : f64IsFinite sc0 = true :=
    f64IsFinite_of_nearestOrOverflow_lt hdivNO (pow2Z_le_lt_maxFinP_1000 hdiv950 (by decide))
  have hdivErr := fdiv_mixedRnErr hgwF hbnFsq hbnormNe hsc0F
  unfold MixedRnErr at hdivErr
  rw [rat_abs_of_nn hdivNN, rat_abs_le_iff] at hdivErr
  have heDiv : eta64 ≤ (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm) := by
    have hq : (1 / 4 : Rat) * u64 = pow2Z (-55) := by
      unfold u64; rw [← pow2Z_mul_pow2_nat 2 4 (-55) (-53) rfl rfl, ← Rat.mul_assoc,
        rat_f_mul_i 1 4 4 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
    have hm := Rat.mul_le_mul_of_nonneg_left hdivRange.1 (hq ▸ Rat.le_of_lt (pow2Z_pos (-55)))
    rw [hq, ← pow2Z_add] at hm
    have hm' : pow2Z (-226) ≤ (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm) := by
      rw [hq]; exact hm
    exact Rat.le_trans (by unfold eta64; exact pow2Z_le_of_le (show (-1075 : Int) ≤ -226 by decide))
      hm'
  have hscLo : (1 - (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) ≤ f64ValRat sc0 := by
    have h := rat_le_of_neg_le_sub hdivErr.1
    have hre : (f64ValRat gw / f64ValRat bnorm) -
        (u64 * (f64ValRat gw / f64ValRat bnorm) +
          (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm)) =
        (1 - (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) := by
      rw [← Rat.add_mul u64, show u64 + (1 / 4) * u64 = (5 / 4) * u64 from by
        conv => lhs; lhs; rw [← Rat.one_mul u64]
        rw [← Rat.add_mul, rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl],
        rat_sub_mul, Rat.one_mul]
    exact hre ▸ Rat.le_trans (rat_sub_le_l _ (rat_add_le_l _ heDiv)) h
  have hscUb : f64ValRat sc0 ≤ (1 + (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) := by
    have h := rat_le_add_of_sub_le hdivErr.2
    have hre : (f64ValRat gw / f64ValRat bnorm) +
        (u64 * (f64ValRat gw / f64ValRat bnorm) +
          (1 / 4) * u64 * (f64ValRat gw / f64ValRat bnorm)) =
        (1 + (5 / 4) * u64) * (f64ValRat gw / f64ValRat bnorm) := by
      rw [← Rat.add_mul u64, show u64 + (1 / 4) * u64 = (5 / 4) * u64 from by
        conv => lhs; lhs; rw [← Rat.one_mul u64]
        rw [← Rat.add_mul, rat_i_add_f 1 1 4 5 4 (by decide) (by decide) rfl],
        Rat.add_mul, Rat.one_mul]
    exact Rat.le_trans h (hre ▸ rat_add_le_l _ (rat_add_le_l _ heDiv))
  have h54u : (5 / 4) * u64 ≤ 1 / 4 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (rat_fle_i 5 4 32 (by decide) (by decide)) huNN) h32u
  have h1m54NN : 0 ≤ 1 - (5 / 4) * u64 :=
    rat_sub_nonneg_of_le (Rat.le_trans h54u (rat_fle_i 1 4 1 (by decide) (by decide)))
  have hscRange : pow2Z (-200) ≤ f64ValRat sc0 ∧ f64ValRat sc0 ≤ pow2Z 250 := by
    have h12le : (1 / 2 : Rat) ≤ 1 - (5 / 4) * u64 := by
      have h := rat_sub_le_l (1 : Rat) h54u; rw [h1sub14] at h
      exact Rat.le_trans (rat_fle 1 2 3 4 (by decide) (by decide) (by decide)) h
    have h1 : pow2Z (-200) ≤ (1 / 2) * pow2Z (-171) := by
      rw [show (-171 : Int) = (-172) + 1 from rfl, pow2Z_add_one (-172), ← Rat.mul_assoc,
        rat_f_mul_i 1 2 2 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
      exact pow2Z_le_of_le (by decide)
    have h2le : 1 + (5 / 4) * u64 ≤ 2 := by
      have h := rat_add_le_l (1 : Rat) (Rat.le_trans h54u (rat_fle_i 1 4 1 (by decide) (by decide)))
      rwa [rat_nadd 1 1 2 rfl] at h
    have h2 : 2 * pow2Z 202 ≤ pow2Z 250 := by
      rw [← pow2Z_add_one 202]; exact pow2Z_le_of_le (by decide)
    exact ⟨Rat.le_trans h1 (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left hdivRange.1 (rat_f_nn 1 2 (by decide)))
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h12le hdivNN) hscLo)),
      Rat.le_trans hscUb (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h2le hdivNN)
        (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hdivRange.2 (by decide)) h2))⟩
  have hsc0NN : 0 ≤ f64ValRat sc0 := Rat.le_trans (Rat.le_of_lt (pow2Z_pos (-200))) hscRange.1
  have ⟨hscSqLo, hscSqUb⟩ := t2_sgl_init_sc_sq_bounds hS2nn hbnormPos (hgwV ▸ hdivNN) hsc0NN h32u
    h1m54NN hbnSqBounds (hgwV ▸ hscLo) (hgwV ▸ hscUb)
  exact ⟨hbnPos, hbnFsq, hbnormPos, hsc0F, hscRange.1, hscRange.2, hscSqLo, hscSqUb⟩

private theorem t2_sgl_usq_uj_sq_bounds {scV bjV ujV : Rat} (hu1 : u64 ≤ 1)
    (hujErr : (ujV - scV * bjV).abs ≤ u64 * (scV * bjV).abs + eta64)
    (heTiny : 4 * (scV * bjV).abs * eta64 + 8 * eta64 ≤ pow2Z (-970)) :
    (1 - (2005 / 1000) * u64) * ratSq (scV * bjV) - pow2Z (-969) ≤ ratSq ujV ∧
    ratSq ujV ≤ (1 + (2005 / 1000) * u64) * ratSq (scV * bjV) + pow2Z (-970) := by
  have huNN := Rat.le_of_lt u64_pos; have heNN := Rat.le_of_lt eta64_pos
  have hexp : ratSq ujV = ratSq (scV * bjV) + 2 * (scV * bjV) * (ujV - scV * bjV) +
      ratSq (ujV - scV * bjV) := by
    have h := rat_sq_add (scV * bjV) (ujV - scV * bjV)
    rwa [Rat.add_comm (scV * bjV), Rat.sub_add_cancel] at h
  have hcross : (2 * (scV * bjV) * (ujV - scV * bjV)).abs ≤
      2 * u64 * ratSq (scV * bjV) + 2 * (scV * bjV).abs * eta64 := by
    rw [rat_abs_mul, rat_abs_mul, rat_abs_of_nn (by decide : (0 : Rat) ≤ 2)]
    have hm := Rat.mul_le_mul_of_nonneg_left hujErr
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_abs_nonneg (scV * bjV)))
    have hsq : (scV * bjV).abs * (scV * bjV).abs = ratSq (scV * bjV) := rat_abs_sq _
    rwa [Rat.mul_add, Rat.mul_assoc 2 (scV * bjV).abs (u64 * _),
      rat_mul_left_comm (scV * bjV).abs u64, hsq, ← Rat.mul_assoc 2 u64] at hm
  have herrSq : ratSq (ujV - scV * bjV) ≤
      (5 / 1000) * u64 * ratSq (scV * bjV) + 2 * (scV * bjV).abs * eta64 + 2 * eta64 := by
    have h2 : ratSq (ujV - scV * bjV) ≤ ratSq (u64 * (scV * bjV).abs + eta64) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.add_nonneg (Rat.mul_nonneg huNN (rat_abs_nonneg _)) heNN)]
        exact hujErr)
    rw [rat_sq_add, rat_sq_mul, rat_abs_sq] at h2
    have hu2 : u64 * u64 ≤ (5 / 1000) * u64 := by
      have h200 := u64_mul_le_one 200 8 (by decide) (by decide)
      have h1 := Rat.mul_le_mul_of_nonneg_left h200 (rat_f_nn 5 1000 (by decide))
      rw [Rat.mul_one, ← Rat.mul_assoc, rat_f_mul_i 5 1000 200 1 1 (by decide) (by decide) rfl,
        rat_div_one, Rat.one_mul] at h1
      exact Rat.mul_le_mul_of_nonneg_right h1 huNN
    have hm1 := Rat.mul_le_mul_of_nonneg_right hu2 (ratSq_nonneg (scV * bjV))
    have hm2 : 2 * (u64 * (scV * bjV).abs) * eta64 ≤ 2 * (scV * bjV).abs * eta64 := by
      rw [← Rat.mul_assoc 2, Rat.mul_comm 2 u64, Rat.mul_assoc u64 2,
        Rat.mul_assoc u64 (2 * (scV * bjV).abs)]
      have h := Rat.mul_le_mul_of_nonneg_right hu1
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
          (rat_abs_nonneg (scV * bjV))) heNN)
      rwa [Rat.one_mul] at h
    have he2 : ratSq eta64 ≤ 2 * eta64 := by
      unfold ratSq
      have he1 : eta64 ≤ 2 := by
        unfold eta64; exact Rat.le_trans (pow2Z_le_of_le (show (-1075 : Int) ≤ 0 by decide))
          (by rw [pow2Z_zero]; decide)
      exact Rat.mul_le_mul_of_nonneg_right he1 heNN
    exact Rat.le_trans h2 (rat_add_le_add (rat_add_le_add hm1 hm2) he2)
  have h969 : pow2Z (-970) ≤ pow2Z (-969) := pow2Z_le_of_le (by decide)
  have h2eLe : 2 * (scV * bjV).abs * eta64 ≤ pow2Z (-970) := by
    have haeNN := Rat.mul_nonneg (rat_abs_nonneg (scV * bjV)) heNN
    have h24 : 2 * (scV * bjV).abs * eta64 ≤ 4 * (scV * bjV).abs * eta64 := by
      rw [Rat.mul_assoc 2, Rat.mul_assoc 4]
      exact Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) haeNN
    exact Rat.le_trans h24 (Rat.le_trans (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) heNN))
      heTiny)
  have h4eLe : (2 * (scV * bjV).abs * eta64) +
      (2 * (scV * bjV).abs * eta64 + 2 * eta64) ≤ pow2Z (-970) := by
    rw [← Rat.add_assoc, Rat.mul_assoc 2, ← Rat.add_mul, rat_nadd 2 2 4 rfl, ← Rat.mul_assoc 4]
    exact Rat.le_trans (rat_add_le_l _ (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 8)
      heNN)) heTiny
  rw [rat_abs_le_iff] at hcross
  constructor
  · rw [hexp]
    have h1 : ratSq (scV * bjV) - (2 * u64 * ratSq (scV * bjV) + 2 * (scV * bjV).abs * eta64) ≤
        ratSq (scV * bjV) + 2 * (scV * bjV) * (ujV - scV * bjV) := by
      rw [Rat.sub_eq_add_neg]; exact rat_add_le_l _ hcross.1
    have h2 := Rat.le_trans h1 (rat_le_of_add_nonneg (ratSq_nonneg (ujV - scV * bjV)))
    rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, ← Rat.sub_eq_add_neg,
      ← Rat.sub_eq_add_neg] at h2
    have h2le : (1 - (2005 / 1000) * u64) * ratSq (scV * bjV) ≤
        ratSq (scV * bjV) - 2 * u64 * ratSq (scV * bjV) := by
      rw [rat_sub_mul, Rat.one_mul]
      exact rat_sub_le_l _ (Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (rat_i_le_f 2 2005 1000 (by decide) (by decide)) huNN)
        (ratSq_nonneg _))
    exact Rat.le_trans (rat_sub_le_sub h2le (Rat.le_trans h2eLe h969)) h2
  · rw [hexp]
    have h1 := rat_add_le_add (rat_add_le_l (ratSq (scV * bjV)) hcross.2) herrSq
    have hre : (ratSq (scV * bjV) +
        (2 * u64 * ratSq (scV * bjV) + 2 * (scV * bjV).abs * eta64)) +
        ((5 / 1000) * u64 * ratSq (scV * bjV) + 2 * (scV * bjV).abs * eta64 + 2 * eta64) =
        (1 + (2005 / 1000) * u64) * ratSq (scV * bjV) +
        ((2 * (scV * bjV).abs * eta64) + (2 * (scV * bjV).abs * eta64 + 2 * eta64)) := by
      have aux : ∀ s a b c d : Rat, (s + (a + b)) + (c + d) = (s + (a + c)) + (b + d) :=
        fun s a b c d => by
          rw [← Rat.add_assoc s a b, Rat.add_assoc (s + a) b (c + d), Rat.add_left_comm b c d,
            ← Rat.add_assoc (s + a) c, Rat.add_assoc s a c]
      rw [Rat.add_assoc ((5 / 1000) * u64 * ratSq (scV * bjV)), aux,
        ← Rat.add_mul (2 * u64), ← Rat.add_mul 2 (5 / 1000),
        rat_i_add_f 2 5 1000 2005 1000 (by decide) (by decide) rfl, Rat.add_mul 1, Rat.one_mul]
    rw [hre] at h1
    exact Rat.le_trans h1 (rat_add_le_l _ h4eLe)

/-- Single-step `usq_hi = f64_add_hi(usq_hi, f64_mul_hi(uj, uj))` bound for active `GROUP_SGL`
(`m ≤ 4`) using tight `(31 / 10) * u64` specs (`<= std3`). -/
public theorem t2_sgl_act_usq_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {j : Nat} (hg0 : P.g0 gF ≤ j) (hj : j < P.g1 gF) (hk4 : j - P.g0 gF < 4)
    {sc bj usq : BitVec 64} (hscF : f64IsFinite sc = true)
    (hscLo : pow2Z (-250) ≤ f64ValRat sc) (_hscHi : f64ValRat sc ≤ pow2Z 250)
    (_hS2lo : pow2Z (-202) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)))
    (hScS2 : ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      ratSq (β c)) ≤ 2 * ratSq (P.gWeight gF))
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j,
      Nat.lt_of_lt_of_le hj (P.g1_le_p gF)⟩)
    (husqNN : 0 ≤ f64ValRat usq)
    (husqLo : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c =>
      ratSq (β c))) -
        ((j - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq)
    (husqUb : f64ValRat usq ≤
        (1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) *
          (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c))) +
        ((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) :
    let uj := f64Mul sc bj
    let _hjP := Nat.lt_of_lt_of_le hj (P.g1_le_p gF)
    f64IsFinite uj = true ∧
    (f64ValRat uj).abs ≤ 2 * P.gWeight gF ∧
    (f64ValRat uj * f64ValRat uj).abs ≤ pow2Z 950 ∧
    ∀ sqj : BitVec 64,
      f64ValRat uj * f64ValRat uj ≤ f64ValRat sqj →
      f64ValRat sqj ≤ f64ValRat uj * f64ValRat uj +
        (31 / 10) * u64 * (f64ValRat uj * f64ValRat uj).abs + 4 * eta64 →
      (f64ValRat usq + f64ValRat sqj).abs ≤ pow2Z 950 ∧
      ∀ usq' : BitVec 64,
        f64ValRat usq + f64ValRat sqj ≤ f64ValRat usq' →
        f64ValRat usq' ≤ f64ValRat usq + f64ValRat sqj +
          (31 / 10) * u64 * (f64ValRat usq + f64ValRat sqj).abs + 4 * eta64 →
        0 ≤ f64ValRat usq' ∧
        (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (j + 1) (fun c =>
          ratSq (β c))) -
            ((j + 1 - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq' ∧
        f64ValRat usq' ≤
            (1 + ((53 / 10) + (32 / 10) * ((j + 1 - P.g0 gF : Nat) : Rat)) * u64) *
              (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (j + 1) (fun c => ratSq (β c))) +
            ((j + 1 - P.g0 gF : Nat) : Rat) * pow2Z (-968) := by
  intro uj hjP
  have _ := hscLo
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hbjSqLe : ratSq (β ⟨j, hjP⟩) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) := by
    unfold rangeSum
    rw [← finSum_ite_eq ⟨j, hjP⟩ (ratSq (β ⟨j, hjP⟩))]
    exact finSum_le fun c => by
      by_cases hc : c = ⟨j, hjP⟩
      · subst hc; simp only [hg0, hj, and_self, ↓reduceIte]; exact Rat.le_refl
      · simp only [hc, ↓reduceIte]
        by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte]; exact ratSq_nonneg _
        · simp only [hr, ↓reduceIte]; exact Rat.le_refl
  have hprodSq : ratSq (f64ValRat sc * f64ValRat bj) ≤ 2 * ratSq (P.gWeight gF) := by
    rw [hbjV, rat_sq_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg _)) hScS2
  have hprodAbs : (f64ValRat sc * f64ValRat bj).abs ≤ (3 / 2) * P.gWeight gF := by
    have h1 : 2 * ratSq (P.gWeight gF) ≤ ratSq ((3 / 2) * P.gWeight gF) := by
      rw [rat_sq_mul, show ratSq (3 / 2 : Rat) = 9 / 4 from by
        unfold ratSq; exact rat_f_mul 3 2 3 2 9 4 (by decide) (by decide) (by decide) rfl]
      exact Rat.mul_le_mul_of_nonneg_right (rat_i_le_f 2 9 4 (by decide) (by decide))
        (ratSq_nonneg _)
    exact rat_le_of_sq_le (rat_abs_nonneg _)
      (Rat.mul_nonneg (rat_f_nn 3 2 (by decide)) (Rat.le_of_lt hgwPos))
      (by rw [rat_abs_sq]; exact Rat.le_trans hprodSq h1)
  have hprod950 : (f64ValRat sc * f64ValRat bj).abs ≤ pow2Z 950 := by
    have h1 : (3 / 2) * P.gWeight gF ≤ pow2Z 101 := by
      rw [← pow2Z_mul_pow2_nat 1 2 100 101 rfl rfl]
      exact rat_mul_le_mul_nn (rat_f_nn 3 2 (by decide)) (Rat.le_of_lt hgwPos)
        (rat_fle_i 3 2 2 (by decide) (by decide)) hgwHi
    exact Rat.le_trans hprodAbs (Rat.le_trans h1 (pow2Z_le_of_le (by decide)))
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hscF hbjF
  have hujF : f64IsFinite uj = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000 hprod950 (by decide))
  have hujErr := fmul_mixedRnErr hscF hbjF hujF
  unfold MixedRnErr at hujErr
  have hu32 : 32 * u64 ≤ 1 / 4 := by
    rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
    exact u64_mul_le_pow2 32 5 (-2) (by decide) (by decide)
  have hu1 : u64 ≤ 1 := by unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  have hu14 : u64 ≤ 1 / 4 := Rat.le_trans
    (by have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 32) huNN
        rwa [Rat.one_mul] at h) hu32
  have heTiny : 4 * (f64ValRat sc * f64ValRat bj).abs * eta64 + 8 * eta64 ≤ pow2Z (-970) := by
    have h1 : 4 * (f64ValRat sc * f64ValRat bj).abs ≤ pow2Z 103 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hprodAbs (by decide : (0 : Rat) ≤ 4)
      rw [← Rat.mul_assoc, rat_i_mul_f 4 3 2 6 1 (by decide) (by decide) rfl, rat_div_one] at hm
      have h68 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hgwHi (by decide : (0 : Rat) ≤ 6))
        (Rat.mul_le_mul_of_nonneg_right (by decide : (6 : Rat) ≤ 8) (Rat.le_of_lt (pow2Z_pos 100)))
      rw [pow2Z_mul_pow2_nat 3 8 100 103 rfl rfl] at h68
      exact Rat.le_trans hm h68
    have hm := pow2Z_mul_le_z (c := -972)
      (Rat.mul_nonneg (by decide) (rat_abs_nonneg _)) heNN h1 eta64_le_pow2Z_z (by decide)
    have h8e : 8 * eta64 ≤ pow2Z (-972) := eta64_mul_le_pow2 8 3 (-972) (by decide) (by decide)
    exact Rat.le_trans (pow2Z_sum2_le (c := -971) rfl hm h8e) (pow2Z_le_of_le (by decide))
  have hujAbs : (f64ValRat uj).abs ≤ 2 * P.gWeight gF := by
    have htri :=
      rat_abs_add_le (f64ValRat sc * f64ValRat bj) (f64ValRat uj - f64ValRat sc * f64ValRat bj)
    rw [Rat.add_comm (f64ValRat sc * f64ValRat bj), Rat.sub_add_cancel] at htri
    have hm := rat_mul_le_mul_nn huNN (rat_abs_nonneg _) hu14 hprodAbs
    rw [← Rat.mul_assoc, rat_f_mul 1 4 3 2 3 8 (by decide) (by decide) (by decide) rfl] at hm
    have he : eta64 ≤ (1 / 8) * P.gWeight gF := by
      have h1 : pow2Z (-1075) ≤ (1 / 8) * pow2Z (-50) := by
        rw [← pow2Z_mul_pow2_nat 3 8 (-53) (-50) rfl rfl, ← Rat.mul_assoc,
          rat_f_mul_i 1 8 8 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
        exact pow2Z_le_of_le (by decide)
      unfold eta64
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hgwLo (rat_f_nn 1 8 (by decide)))
    have hsum := rat_add_le_add hprodAbs (Rat.le_trans hujErr (rat_add_le_add hm he))
    rw [← Rat.add_mul, rat_f_add 3 8 1 8 1 2 (by decide) (by decide) (by decide) rfl,
      ← Rat.add_mul, rat_f_add 3 2 1 2 2 1 (by decide) (by decide) (by decide) rfl,
      rat_div_one] at hsum
    exact Rat.le_trans htri hsum
  have hujSq950 : (f64ValRat uj * f64ValRat uj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (show 0 ≤ f64ValRat uj * f64ValRat uj from ratSq_nonneg _)]
    have h1 : (f64ValRat uj).abs ≤ pow2Z 101 :=
      Rat.le_trans hujAbs (pow2Z_mul_const_le (c := 101) 1 2 rfl rfl hgwHi)
    have hsq : ratSq (f64ValRat uj) ≤ ratSq (pow2Z 101) :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 101))]; exact h1)
    have hp : ratSq (pow2Z 101) = pow2Z 202 := by unfold ratSq; rw [← pow2Z_add]; rfl
    rw [hp] at hsq; exact Rat.le_trans hsq (pow2Z_le_of_le (by decide))
  have hujSqBounds : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j,
      hjP⟩)) - pow2Z (-969) ≤ f64ValRat uj * f64ValRat uj ∧
      f64ValRat uj * f64ValRat uj ≤
        (1 + (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩)) + pow2Z (-970) := by
    rw [show ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩) = ratSq (f64ValRat sc * f64ValRat bj) from
      by rw [hbjV, rat_sq_mul]]
    exact t2_sgl_usq_uj_sq_bounds hu1 hujErr heTiny
  refine ⟨hujF, hujAbs, hujSq950, fun sqj hsqGe hsqLe => ?_⟩
  rw [rat_abs_of_nn (show 0 ≤ f64ValRat uj * f64ValRat uj from ratSq_nonneg _)] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqj := Rat.le_trans (ratSq_nonneg _) hsqGe
  have h1p31NN : 0 ≤ 1 + (31 / 10) * u64 :=
    Rat.add_nonneg (by decide) (Rat.mul_nonneg (rat_f_nn 31 10 (by decide)) huNN)
  have h31le : (31 / 10) * u64 ≤ 1 / 2 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (rat_fle_i 31 10 32 (by decide) (by decide)) huNN)
    (Rat.le_trans hu32 (rat_fle 1 4 1 2 (by decide) (by decide) (by decide)))
  have h1p31le32 : 1 + (31 / 10) * u64 ≤ 3 / 2 := by
    have h := rat_add_le_l (1 : Rat) h31le
    rwa [rat_i_add_f 1 1 2 3 2 (by decide) (by decide) rfl] at h
  have hsqUb : f64ValRat sqj ≤ (1 + (52 / 10) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j,
      hjP⟩)) + 2 * pow2Z (-970) := by
    have hsqLe' : f64ValRat sqj ≤
        (1 + (31 / 10) * u64) * (f64ValRat uj * f64ValRat uj) + 4 * eta64 :=
      by rwa [Rat.add_mul 1, Rat.one_mul]
    have hm := Rat.mul_le_mul_of_nonneg_left hujSqBounds.2 h1p31NN
    rw [Rat.mul_add (1 + (31 / 10) * u64), ← Rat.mul_assoc (1 + (31 / 10) * u64)
      (1 + (2005 / 1000) * u64)] at hm
    have hprod : (1 + (31 / 10) * u64) * (1 + (2005 / 1000) * u64) ≤ 1 + (52 / 10) * u64 := by
      have hu2 : (31 / 10) * (2005 / 1000) * (u64 * u64) ≤ (95 / 1000) * u64 := by
        have h100 := u64_mul_le_one 100 7 (by decide) (by decide)
        have h6215 : (31 / 10 : Rat) * (2005 / 1000) ≤ (95 / 1000) * 100 := by
          rw [rat_f_mul 31 10 2005 1000 12431 2000 (by decide) (by decide) (by decide) rfl,
            rat_f_mul_i 95 1000 100 19 2 (by decide) (by decide) rfl]
          exact rat_fle 12431 2000 19 2 (by decide) (by decide) (by decide)
        have h1 := Rat.mul_le_mul_of_nonneg_right h6215 huNN
        rw [Rat.mul_assoc (95 / 1000 : Rat)] at h1
        have h2 := Rat.le_trans h1 (by
          have x := Rat.mul_le_mul_of_nonneg_left h100 (rat_f_nn 95 1000 (by decide))
          rwa [Rat.mul_one] at x)
        have h3 := Rat.mul_le_mul_of_nonneg_right h2 huNN
        rwa [Rat.mul_assoc ((31 / 10) * (2005 / 1000))] at h3
      rw [Rat.add_mul 1, Rat.one_mul, Rat.mul_add ((31 / 10) * u64), Rat.mul_one,
        Rat.add_assoc 1 ((2005 / 1000) * u64), ← Rat.add_assoc ((2005 / 1000) * u64),
        ← Rat.add_mul (2005 / 1000),
        rat_f_add 2005 1000 31 10 5105 1000 (by decide) (by decide) (by decide) rfl,
        show (31 / 10 : Rat) * u64 * ((2005 / 1000) * u64) =
          (31 / 10) * (2005 / 1000) * (u64 * u64) from by
          rw [Rat.mul_assoc (31 / 10 : Rat), rat_mul_left_comm u64 (2005 / 1000),
            ← Rat.mul_assoc (31 / 10 : Rat)]]
      have h := rat_add_le_l ((5105 / 1000) * u64) hu2
      rw [← Rat.add_mul, rat_f_add 5105 1000 95 1000 52 10 (by decide) (by decide) (by decide) rfl]
        at h
      exact rat_add_le_l 1 h
    have hm1 := Rat.mul_le_mul_of_nonneg_right hprod
      (Rat.mul_nonneg (ratSq_nonneg (f64ValRat sc)) (ratSq_nonneg (β ⟨j, hjP⟩)))
    have h4e : (1 + (31 / 10) * u64) * pow2Z (-970) + 4 * eta64 ≤ 2 * pow2Z (-970) := by
      have h1 : 4 * eta64 ≤ (1 / 2) * pow2Z (-970) := by
        have h971 : (1 / 2 : Rat) * pow2Z (-970) = pow2Z (-971) := by
          rw [show (-970 : Int) = (-971) + 1 from rfl, pow2Z_add_one (-971), ← Rat.mul_assoc,
            rat_f_mul_i 1 2 2 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
        rw [h971]; exact eta64_mul_le_pow2 4 2 (-971) (by decide) (by decide)
      have h2 := Rat.mul_le_mul_of_nonneg_right h1p31le32 (Rat.le_of_lt (pow2Z_pos (-970)))
      have hsum := rat_add_le_add h2 h1
      rwa [← Rat.add_mul, rat_f_add 3 2 1 2 2 1 (by decide) (by decide) (by decide) rfl,
        rat_div_one] at hsum
    have hstep := Rat.le_trans hsqLe' (rat_add_le_r (4 * eta64) hm)
    rw [Rat.add_assoc] at hstep
    exact Rat.le_trans hstep (rat_add_le_add hm1 h4e)
  have hkLe4 : ((j - P.g0 gF : Nat) : Rat) ≤ 4 :=
    (show ((4 : Nat) : Rat) = 4 from rfl) ▸ Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk4)
  have hsum950 : (f64ValRat usq + f64ValRat sqj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.add_nonneg husqNN hsqNN)]
    have hrgLe : rangeSum (P.g0 gF) j (fun c => ratSq (β c)) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) := by
      unfold rangeSum; exact finSum_le fun c => by
        by_cases h1 : P.g0 gF ≤ c.val ∧ c.val < j
        · simp only [h1, and_self, Nat.lt_trans h1.2 hj, ↓reduceIte]; exact Rat.le_refl
        · simp only [h1, ↓reduceIte]
          by_cases h2 : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [h2, and_self, ↓reduceIte]; exact ratSq_nonneg _
          · simp only [h2, ↓reduceIte]; exact Rat.le_refl
    have hA : f64ValRat usq ≤ 4 * ratSq (P.gWeight gF) + 4 * pow2Z (-968) := by
      have hcoeffLe : (53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat) ≤ 32 := by
        have h1 := rat_add_le_l (53 / 10 : Rat)
          (Rat.mul_le_mul_of_nonneg_left hkLe4 (rat_f_nn 32 10 (by decide)))
        rw [rat_f_mul_i 32 10 4 64 5 (by decide) (by decide) rfl,
          rat_f_add 53 10 64 5 181 10 (by decide) (by decide) (by decide) rfl] at h1
        exact Rat.le_trans h1 (rat_fle_i 181 10 32 (by decide) (by decide))
      have h1 : 1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 ≤ 2 := by
        have h := rat_add_le_l (1 : Rat)
          (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcoeffLe huNN)
            (Rat.le_trans hu32 (rat_fle_i 1 4 1 (by decide) (by decide))))
        rwa [rat_nadd 1 1 2 rfl] at h
      have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrgLe (ratSq_nonneg (f64ValRat sc)))
        hScS2
      have h3 := rat_mul_le_mul_nn
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg (Rat.add_nonneg (rat_f_nn 53 10 (by decide))
          (Rat.mul_nonneg (rat_f_nn 32 10 (by decide)) Rat.natCast_nonneg)) huNN))
        (Rat.mul_nonneg (ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)) h1 h2
      rw [← Rat.mul_assoc 2 2, rat_nmul 2 2 4 rfl] at h3
      have h4 := Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos (-968)))
      exact Rat.le_trans husqUb (rat_add_le_add h3 h4)
    have hB : f64ValRat sqj ≤ 4 * ratSq (P.gWeight gF) + 2 * pow2Z (-970) := by
      have h1 : 1 + (52 / 10) * u64 ≤ 2 := by
        have h := rat_add_le_l (1 : Rat) (Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (rat_fle_i 52 10 32 (by decide) (by decide)) huNN)
          (Rat.le_trans hu32 (rat_fle_i 1 4 1 (by decide) (by decide))))
        rwa [rat_nadd 1 1 2 rfl] at h
      have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg (f64ValRat sc)))
        hScS2
      have h3 := rat_mul_le_mul_nn
        (Rat.add_nonneg (by decide) (Rat.mul_nonneg (rat_f_nn 52 10 (by decide)) huNN))
        (Rat.mul_nonneg (ratSq_nonneg _) (ratSq_nonneg _)) h1 h2
      rw [← Rat.mul_assoc 2 2, rat_nmul 2 2 4 rfl] at h3
      exact Rat.le_trans hsqUb (rat_add_le_r _ h3)
    have hgw2 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have h1 : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.le_of_lt hgwPos), rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 100))]
          exact hgwHi)
      unfold ratSq at h1 ⊢; rw [← pow2Z_add] at h1; exact h1
    have hp1 : 4 * pow2Z (-968) + 2 * pow2Z (-970) ≤ pow2Z 200 := by
      have ha : 4 * pow2Z (-968) ≤ pow2Z 199 := by
        rw [pow2Z_mul_pow2_nat 2 4 (-968) (-966) rfl rfl]; exact pow2Z_le_of_le (by decide)
      have hb : 2 * pow2Z (-970) ≤ pow2Z 199 := by
        rw [pow2Z_mul_pow2_nat 1 2 (-970) (-969) rfl rfl]; exact pow2Z_le_of_le (by decide)
      exact pow2Z_sum2_le (c := 200) rfl ha hb
    have hsum := rat_add_le_add hA hB
    have hre : (4 * ratSq (P.gWeight gF) + 4 * pow2Z (-968)) +
        (4 * ratSq (P.gWeight gF) + 2 * pow2Z (-970)) =
        8 * ratSq (P.gWeight gF) + (4 * pow2Z (-968) + 2 * pow2Z (-970)) := by
      rw [Rat.add_assoc (4 * ratSq (P.gWeight gF)),
        Rat.add_left_comm (4 * pow2Z (-968)) (4 * ratSq (P.gWeight gF)),
        ← Rat.add_assoc (4 * ratSq (P.gWeight gF)), ← Rat.add_mul, rat_nadd 4 4 8 rfl]
    rw [hre] at hsum
    have h8gw := pow2Z_mul_const_le (c := 203) 3 8 rfl rfl hgw2
    have hp203 : 4 * pow2Z (-968) + 2 * pow2Z (-970) ≤ pow2Z 203 :=
      Rat.le_trans hp1 (pow2Z_le_of_le (by decide))
    exact Rat.le_trans hsum (Rat.le_trans (pow2Z_sum2_le (c := 204) rfl h8gw hp203)
      (pow2Z_le_of_le (by decide)))
  refine ⟨hsum950, fun usq' hGe hLe => ?_⟩
  rw [rat_abs_of_nn (Rat.add_nonneg husqNN hsqNN)] at hLe
  have hstep := rangeSum_step hg0 hjP (fun c => ratSq (β c))
  have hsub : ((j + 1 - P.g0 gF : Nat) : Rat) = ((j - P.g0 gF : Nat) : Rat) + 1 := by
    rw [Nat.sub_add_comm hg0, Rat.natCast_add]; rfl
  refine ⟨Rat.le_trans (Rat.add_nonneg husqNN hsqNN) hGe, ?_, ?_⟩
  · rw [hstep, hsub, Rat.mul_add (ratSq (f64ValRat sc)), Rat.mul_add (1 - (2005 / 1000) * u64),
      Rat.add_mul ((j - P.g0 gF : Nat) : Rat) 1, Rat.one_mul]
    have h1 := rat_add_le_add husqLo (Rat.le_trans hujSqBounds.1 hsqGe)
    have hre : ((1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) *
          rangeSum (P.g0 gF) j (fun c => ratSq (β c))) -
          ((j - P.g0 gF : Nat) : Rat) * pow2Z (-969)) +
        ((1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩)) - pow2Z (-969)) =
        ((1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) *
          rangeSum (P.g0 gF) j (fun c => ratSq (β c))) +
          (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩))) -
        (((j - P.g0 gF : Nat) : Rat) * pow2Z (-969) + pow2Z (-969)) := by
      have aux : ∀ a b c d : Rat, (a - b) + (c - d) = (a + c) - (b + d) := fun a b c d => by
        rw [Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg c d, Rat.sub_eq_add_neg (a + c), Rat.neg_add,
          Rat.add_assoc a (-b), Rat.add_left_comm (-b) c (-d), ← Rat.add_assoc a c]
      exact aux _ _ _ _
    rw [hre] at h1; exact Rat.le_trans h1 hGe
  · have hS2jNN : 0 ≤ ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c)) :=
      Rat.mul_nonneg (ratSq_nonneg _) (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    have hbjNN : 0 ≤ ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩) :=
      Rat.mul_nonneg (ratSq_nonneg _) (ratSq_nonneg _)
    have h1000u := u64_mul_le_one 1000 10 (by decide) (by decide)
    have hcf1 : (1 + (31 / 10) * u64) * (1 +
        ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) ≤
        1 + ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64 := by
      have h1 : (53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat) ≤ 20 := by
        have h := rat_add_le_l (53 / 10 : Rat)
          (Rat.mul_le_mul_of_nonneg_left hkLe4 (rat_f_nn 32 10 (by decide)))
        rw [rat_f_mul_i 32 10 4 64 5 (by decide) (by decide) rfl,
          rat_f_add 53 10 64 5 181 10 (by decide) (by decide) (by decide) rfl] at h
        exact Rat.le_trans h (rat_fle_i 181 10 20 (by decide) (by decide))
      have hprod : (31 / 10) * ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 ≤
          1 / 10 := by
        have ha := Rat.mul_le_mul_of_nonneg_left h1 (rat_f_nn 31 10 (by decide))
        rw [rat_f_mul_i 31 10 20 62 1 (by decide) (by decide) rfl, rat_div_one] at ha
        have hb := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans ha (by decide : (62 : Rat) ≤ 100))
          huNN
        have hc : (100 : Rat) * u64 ≤ 1 / 10 := by
          have x := Rat.mul_le_mul_of_nonneg_left h1000u (rat_f_nn 1 10 (by decide))
          rwa [Rat.mul_one, ← Rat.mul_assoc,
            rat_f_mul_i 1 10 1000 100 1 (by decide) (by decide) rfl, rat_div_one] at x
        exact Rat.le_trans hb hc
      rw [Rat.add_mul 1, Rat.one_mul, Rat.mul_add ((31 / 10) * u64), Rat.mul_one,
        show (31 / 10 : Rat) * u64 * (((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) =
          (31 / 10) * ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 * u64 from by
          rw [Rat.mul_assoc (31 / 10 : Rat), rat_mul_left_comm u64,
            ← Rat.mul_assoc (31 / 10 : Rat), ← Rat.mul_assoc _ u64 u64],
        Rat.add_assoc 1]
      have h2 := Rat.mul_le_mul_of_nonneg_right hprod huNN
      have hsum := rat_add_le_l ((31 / 10) * u64) h2
      have h311 : (31 / 10 : Rat) * u64 + (1 / 10) * u64 = (32 / 10) * u64 := by
        rw [← Rat.add_mul, rat_f_add 31 10 1 10 32 10 (by decide) (by decide) (by decide) rfl]
      rw [h311] at hsum
      have h3 := rat_add_le_l (((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) hsum
      have h53 : ((53 / 10 : Rat) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64 +
          (32 / 10) * u64 =
          ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64 := by
        rw [← Rat.add_mul, Rat.add_assoc (53 / 10 : Rat), Rat.mul_add (32 / 10 : Rat), Rat.mul_one]
      rw [h53] at h3
      exact rat_add_le_l 1 h3
    have hcf2 : (1 + (31 / 10) * u64) * (1 + (52 / 10) * u64) ≤
        1 + ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64 := by
      have hprod : (31 / 10) * (52 / 10) * u64 ≤ 1 / 10 := by
        have h1 : (31 / 10 : Rat) * (52 / 10) ≤ 100 := by
          rw [rat_f_mul 31 10 52 10 403 25 (by decide) (by decide) (by decide) rfl]
          exact rat_fle_i 403 25 100 (by decide) (by decide)
        have h2 := Rat.mul_le_mul_of_nonneg_right h1 huNN
        have hc : (100 : Rat) * u64 ≤ 1 / 10 := by
          have x := Rat.mul_le_mul_of_nonneg_left h1000u (rat_f_nn 1 10 (by decide))
          rwa [Rat.mul_one, ← Rat.mul_assoc,
            rat_f_mul_i 1 10 1000 100 1 (by decide) (by decide) rfl, rat_div_one] at x
        exact Rat.le_trans h2 hc
      rw [Rat.add_mul 1, Rat.one_mul, Rat.mul_add ((31 / 10) * u64), Rat.mul_one,
        show (31 / 10 : Rat) * u64 * ((52 / 10) * u64) = (31 / 10) * (52 / 10) * u64 * u64 from by
          rw [Rat.mul_assoc (31 / 10 : Rat), rat_mul_left_comm u64 (52 / 10),
            ← Rat.mul_assoc (31 / 10 : Rat), ← Rat.mul_assoc _ u64 u64],
        Rat.add_assoc 1]
      have h2 := rat_add_le_l ((52 / 10) * u64)
        (rat_add_le_l ((31 / 10) * u64) (Rat.mul_le_mul_of_nonneg_right hprod huNN))
      have h84 : (52 / 10 : Rat) * u64 + ((31 / 10) * u64 + (1 / 10) * u64) = (84 / 10) * u64 := by
        rw [← Rat.add_mul (31 / 10),
          rat_f_add 31 10 1 10 32 10 (by decide) (by decide) (by decide) rfl,
          ← Rat.add_mul (52 / 10),
          rat_f_add 52 10 32 10 84 10 (by decide) (by decide) (by decide) rfl]
      rw [h84] at h2
      have h85 : (84 / 10 : Rat) ≤ (53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1) := by
        have h1 : (1 : Rat) ≤ ((j - P.g0 gF : Nat) : Rat) + 1 :=
          rat_le_of_nonneg_add Rat.natCast_nonneg
        have hm := Rat.mul_le_mul_of_nonneg_left h1 (rat_f_nn 32 10 (by decide))
        rw [Rat.mul_one] at hm
        have hs := rat_add_le_l (53 / 10 : Rat) hm
        rw [rat_f_add 53 10 32 10 85 10 (by decide) (by decide) (by decide) rfl] at hs
        exact Rat.le_trans (rat_fle 84 10 85 10 (by decide) (by decide) (by decide)) hs
      exact rat_add_le_l 1 (Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_right h85 huNN))
    have htail : (1 + (31 / 10) * u64) * (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968) +
        2 * pow2Z (-970)) + 4 * eta64 ≤ (((j - P.g0 gF : Nat) : Rat) + 1) * pow2Z (-968) := by
      have h1 : (31 / 10) * u64 * (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) ≤
          (1 / 8) * pow2Z (-968) := by
        have hm := Rat.mul_le_mul_of_nonneg_left
          (Rat.mul_le_mul_of_nonneg_right hkLe4 (Rat.le_of_lt (pow2Z_pos (-968))))
          (Rat.mul_nonneg (rat_f_nn 31 10 (by decide)) huNN)
        rw [← Rat.mul_assoc ((31 / 10) * u64) 4] at hm
        have hc : (31 / 10) * u64 * 4 ≤ 1 / 8 := by
          rw [rat_mul_right_comm (31 / 10 : Rat) u64 4,
            rat_f_mul_i 31 10 4 62 5 (by decide) (by decide) rfl]
          have ha := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 62 5 16 (by decide) (by decide)) huNN
          have hb : (16 : Rat) * u64 ≤ 1 / 8 := by
            rw [pow2Z_inv_pow2_nat 3 8 (-3) (by decide) rfl rfl]
            exact u64_mul_le_pow2 16 4 (-3) (by decide) (by decide)
          exact Rat.le_trans ha hb
        exact Rat.le_trans hm (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt (pow2Z_pos (-968))))
      have h2 : (1 + (31 / 10) * u64) * (2 * pow2Z (-970)) ≤ (3 / 4) * pow2Z (-968) := by
        have hm := Rat.mul_le_mul_of_nonneg_right h1p31le32
          (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt (pow2Z_pos (-970))))
        rw [← Rat.mul_assoc (3 / 2 : Rat), rat_f_mul_i 3 2 2 3 1 (by decide) (by decide) rfl,
          rat_div_one] at hm
        rw [← pow2Z_mul_pow2_nat 2 4 (-970) (-968) rfl rfl, ← Rat.mul_assoc (3 / 4 : Rat),
          rat_f_mul_i 3 4 4 3 1 (by decide) (by decide) rfl, rat_div_one]
        exact hm
      have h3 : 4 * eta64 ≤ (1 / 8) * pow2Z (-968) := by
        have h971 : (1 / 8 : Rat) * pow2Z (-968) = pow2Z (-971) := by
          rw [← pow2Z_mul_pow2_nat 3 8 (-971) (-968) rfl rfl, ← Rat.mul_assoc,
            rat_f_mul_i 1 8 8 1 1 (by decide) (by decide) rfl, rat_div_one, Rat.one_mul]
        rw [h971]; exact eta64_mul_le_pow2 4 2 (-971) (by decide) (by decide)
      rw [Rat.mul_add (1 + (31 / 10) * u64), Rat.add_mul 1 ((31 / 10) * u64), Rat.one_mul,
        Rat.add_assoc (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)),
        Rat.add_assoc (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)),
        Rat.add_mul ((j - P.g0 gF : Nat) : Rat) 1, Rat.one_mul]
      have hsum := rat_add_le_add (rat_add_le_add h1 h2) h3
      rw [← Rat.add_mul, rat_f_add 1 8 3 4 7 8 (by decide) (by decide) (by decide) rfl,
        ← Rat.add_mul, rat_f_add 7 8 1 8 1 1 (by decide) (by decide) (by decide) rfl,
        rat_div_one, Rat.one_mul] at hsum
      exact rat_add_le_l _ hsum
    have hLe' : f64ValRat usq' ≤ (1 + (31 / 10) * u64) * (f64ValRat usq + f64ValRat sqj) +
        4 * eta64 := by rwa [Rat.add_mul 1, Rat.one_mul]
    have hm1 := Rat.mul_le_mul_of_nonneg_left (rat_add_le_add husqUb hsqUb) h1p31NN
    have hreM : (1 + (31 / 10) * u64) *
        (((1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) *
            (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c))) +
          ((j - P.g0 gF : Nat) : Rat) * pow2Z (-968)) +
         ((1 + (52 / 10) * u64) * (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩)) +
          2 * pow2Z (-970))) + 4 * eta64 =
        ((1 + (31 / 10) * u64) * (1 + ((53 / 10) + (32 / 10) * ((j - P.g0 gF : Nat) : Rat)) * u64) *
            (ratSq (f64ValRat sc) * rangeSum (P.g0 gF) j (fun c => ratSq (β c))) +
          (1 + (31 / 10) * u64) * (1 + (52 / 10) * u64) *
            (ratSq (f64ValRat sc) * ratSq (β ⟨j, hjP⟩))) +
        ((1 + (31 / 10) * u64) * (((j - P.g0 gF : Nat) : Rat) * pow2Z (-968) + 2 * pow2Z (-970)) +
          4 * eta64) := by
      have aux : ∀ k a b c d e : Rat,
          k * ((a + b) + (c + d)) + e = (k * a + k * c) + (k * (b + d) + e) := fun k a b c d e => by
        rw [Rat.mul_add k (a + b) (c + d), Rat.mul_add k a b, Rat.mul_add k c d, Rat.mul_add k b d,
          Rat.add_assoc (k * a) (k * b), Rat.add_left_comm (k * b) (k * c),
          ← Rat.add_assoc (k * a) (k * c), Rat.add_assoc (k * a + k * c)]
      rw [aux, Rat.mul_assoc (1 + (31 / 10) * u64), Rat.mul_assoc (1 + (31 / 10) * u64)]
    have hmA := Rat.mul_le_mul_of_nonneg_right hcf1 hS2jNN
    have hmB := Rat.mul_le_mul_of_nonneg_right hcf2 hbjNN
    have hcomb := rat_add_le_add (rat_add_le_add hmA hmB) htail
    rw [← Rat.mul_add (1 + ((53 / 10) + (32 / 10) * (((j - P.g0 gF : Nat) : Rat) + 1)) * u64),
      ← Rat.mul_add (ratSq (f64ValRat sc)), ← hstep, ← hsub] at hcomb
    exact Rat.le_trans hLe' (Rat.le_trans (rat_add_le_r (4 * eta64) hm1) (hreM ▸ hcomb))


#assert_std3 t2_sgl_act_S2_bounds
#assert_std3 t2_sgl_act_bnorm2_step
#assert_std3 t2_sgl_act_init_scale
#assert_std3 t2_sgl_act_usq_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
