/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActiveExit
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp`: Active `GROUP_SGL` & Loop 12 WP Completeness

Proves WP completeness (`<= std3`, zero `maxHeartbeats` overrides) for:
- `t2_case5a_sgl_wp` (`t2Case5aSglSub`: active `GROUP_SGL` 6-try projection + `usq_chk` pass),
- `t2_case5_loop12_wp` (`t2Case5Loop12Sub`: final coordinate conjugate sum for both active
  `useBetaDir = true` and inactive `useBetaDir = false` with `sm_norm = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 0. Pure Arithmetic & Direct `GrpFlat` WP Helpers -/

private theorem rat_add_le_l (c : Rat) {a b : Rat} (h : a ≤ b) : c + a ≤ c + b :=
  Rat.add_le_add_left.mpr h

private theorem rat_add_le_r (c : Rat) {a b : Rat} (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (rat_add_le_r c h1) (rat_add_le_l b h2)

private theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a :=
  Rat.neg_le_neg h

private theorem rat_sub_le_l (c : Rat) {a b : Rat} (h : a ≤ b) : c - b ≤ c - a := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_l c (rat_neg_le_neg h)

private theorem rat_sub_le_r (c : Rat) {a b : Rat} (h : a ≤ b) : a - c ≤ b - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_r (-c) h

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  Rat.le_trans (rat_sub_le_r c h1) (rat_sub_le_l b h2)

private theorem rat_le_of_add_nonneg {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := rat_add_le_l a hb; rwa [Rat.add_zero] at h

private theorem rat_le_of_nonneg_add {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := rat_add_le_r b ha; rwa [Rat.zero_add] at h

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_lt_of_not_le {a b : Rat} (h : ¬a ≤ b) : b < a :=
  Rat.not_le.mp h

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem rat_nadd (a b c : Nat) (h : a + b = c) : (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]

private theorem rat_nmul (a b c : Nat) (h : a * b = c) : (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_mul, h]

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def]
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
  rw [h1, Rat.mul_one]

private theorem rat_f_nn (p q : Nat) (hq : 0 < q) : (0 : Rat) ≤ (p : Rat) / (q : Rat) :=
  rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_lt_natCast.mpr hq)

private theorem rat_fle_i (p q r : Nat) (hq : 0 < q) (h : p ≤ r * q) :
    (p : Rat) / (q : Rat) ≤ (r : Rat) := by
  rw [rat_div_le_iff (Rat.natCast_lt_natCast.mpr hq), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

private theorem rat_i_le_f (r p q : Nat) (hq : 0 < q) (h : r * q ≤ p) :
    (r : Rat) ≤ (p : Rat) / (q : Rat) := by
  rw [rat_le_div_iff (Rat.natCast_lt_natCast.mpr hq), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

private theorem rat_f_mul_i (p q r p' q' : Nat) (hq : 0 < q) (hq' : 0 < q')
    (h : p * r * q' = p' * q) :
    ((p : Rat) / (q : Rat)) * (r : Rat) = (p' : Rat) / (q' : Rat) := by
  have hqP : (0 : Rat) < (q : Rat) := Rat.natCast_lt_natCast.mpr hq
  have hq'P : (0 : Rat) < (q' : Rat) := Rat.natCast_lt_natCast.mpr hq'
  have hqNe : (q : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hqP)
  have hq'Ne : (q' : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq'P)
  have hn : ((p * r * q' : Nat) : Rat) = ((p' * q : Nat) : Rat) := congrArg Nat.cast h
  simp only [Rat.natCast_mul] at hn
  rw [Rat.div_def, Rat.div_def]
  have h1 : (p : Rat) * (q : Rat)⁻¹ * (r : Rat) * ((q : Rat) * (q' : Rat)) =
      (p' : Rat) * (q' : Rat)⁻¹ * ((q : Rat) * (q' : Rat)) := by
    calc (p : Rat) * (q : Rat)⁻¹ * (r : Rat) * ((q : Rat) * (q' : Rat))
        = (p : Rat) * (r : Rat) * ((q : Rat)⁻¹ * (q : Rat)) * (q' : Rat) := by
          rw [Rat.mul_assoc (p : Rat), Rat.mul_comm (q : Rat)⁻¹ (r : Rat),
            ← Rat.mul_assoc (p : Rat), ← Rat.mul_assoc ((p : Rat) * (r : Rat) * (q : Rat)⁻¹),
            Rat.mul_assoc ((p : Rat) * (r : Rat)) (q : Rat)⁻¹ (q : Rat)]
      _ = (p : Rat) * (r : Rat) * (q' : Rat) := by
          rw [Rat.inv_mul_cancel _ hqNe, Rat.mul_one]
      _ = (p' : Rat) * (q : Rat) := hn
      _ = (p' : Rat) * (q : Rat) * ((q' : Rat)⁻¹ * (q' : Rat)) := by
          rw [Rat.inv_mul_cancel _ hq'Ne, Rat.mul_one]
      _ = (p' : Rat) * (q' : Rat)⁻¹ * ((q : Rat) * (q' : Rat)) := by
          rw [← Rat.mul_assoc ((p' : Rat) * (q : Rat)),
            Rat.mul_assoc (p' : Rat) (q : Rat) (q' : Rat)⁻¹,
            Rat.mul_comm (q : Rat) (q' : Rat)⁻¹, ← Rat.mul_assoc (p' : Rat),
            Rat.mul_assoc ((p' : Rat) * (q' : Rat)⁻¹)]
  have hqqNe : (q : Rat) * (q' : Rat) ≠ 0 :=
    fun h0 => Rat.lt_irrefl (h0 ▸ rat_mul_pos hqP hq'P)
  have h2 := congrArg (· * ((q : Rat) * (q' : Rat))⁻¹) h1
  rw [Rat.mul_assoc ((p : Rat) * (q : Rat)⁻¹ * (r : Rat)), Rat.mul_inv_cancel _ hqqNe, Rat.mul_one,
    Rat.mul_assoc ((p' : Rat) * (q' : Rat)⁻¹), Rat.mul_inv_cancel _ hqqNe, Rat.mul_one] at h2
  exact h2

private theorem rat_f_add (p1 q1 p2 q2 p3 q3 : Nat) (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (h : (p1 * q2 + p2 * q1) * q3 = p3 * (q1 * q2)) :
    (p1 : Rat) / (q1 : Rat) + (p2 : Rat) / (q2 : Rat) = (p3 : Rat) / (q3 : Rat) := by
  have hq1P : (0 : Rat) < (q1 : Rat) := Rat.natCast_lt_natCast.mpr hq1
  have hq2P : (0 : Rat) < (q2 : Rat) := Rat.natCast_lt_natCast.mpr hq2
  have hq3P : (0 : Rat) < (q3 : Rat) := Rat.natCast_lt_natCast.mpr hq3
  have h1Ne : (q1 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq1P)
  have h2Ne : (q2 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq2P)
  have h3Ne : (q3 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq3P)
  have h123Ne : (q1 : Rat) * (q2 : Rat) * (q3 : Rat) ≠ 0 :=
    fun h0 => Rat.lt_irrefl (h0 ▸ rat_mul_pos (rat_mul_pos hq1P hq2P) hq3P)
  have hn : (((p1 * q2 + p2 * q1) * q3 : Nat) : Rat) = ((p3 * (q1 * q2) : Nat) : Rat) :=
    congrArg Nat.cast h
  simp only [Rat.natCast_mul, Rat.natCast_add] at hn
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have hmul : ((p1 : Rat) * (q1 : Rat)⁻¹ + (p2 : Rat) * (q2 : Rat)⁻¹) *
      ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
      (p3 : Rat) * (q3 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) := by
    have hL1 : (p1 : Rat) * (q1 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
        (p1 : Rat) * (q2 : Rat) * (q3 : Rat) := by
      rw [← Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹), ← Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹),
        Rat.mul_assoc (p1 : Rat) (q1 : Rat)⁻¹ (q1 : Rat), Rat.inv_mul_cancel _ h1Ne, Rat.mul_one]
    have hL2 : (p2 : Rat) * (q2 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
        (p2 : Rat) * (q1 : Rat) * (q3 : Rat) := by
      rw [← Rat.mul_assoc ((p2 : Rat) * (q2 : Rat)⁻¹),
        Rat.mul_comm (q1 : Rat) (q2 : Rat), ← Rat.mul_assoc ((p2 : Rat) * (q2 : Rat)⁻¹),
        Rat.mul_assoc (p2 : Rat) (q2 : Rat)⁻¹ (q2 : Rat), Rat.inv_mul_cancel _ h2Ne, Rat.mul_one]
    have hR : (p3 : Rat) * (q3 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
        (p3 : Rat) * ((q1 : Rat) * (q2 : Rat)) := by
      rw [Rat.mul_comm ((q1 : Rat) * (q2 : Rat)) (q3 : Rat),
        ← Rat.mul_assoc ((p3 : Rat) * (q3 : Rat)⁻¹),
        Rat.mul_assoc (p3 : Rat) (q3 : Rat)⁻¹ (q3 : Rat), Rat.inv_mul_cancel _ h3Ne, Rat.mul_one]
    rw [Rat.add_mul, hL1, hL2, hR, ← Rat.add_mul]; exact hn
  have h2 := congrArg (· * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat))⁻¹) hmul
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h123Ne, Rat.mul_one,
    Rat.mul_assoc, Rat.mul_inv_cancel _ h123Ne, Rat.mul_one] at h2
  exact h2

private theorem rat_f_mul (p1 q1 p2 q2 p3 q3 : Nat) (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (h : p1 * p2 * q3 = p3 * (q1 * q2)) :
    ((p1 : Rat) / (q1 : Rat)) * ((p2 : Rat) / (q2 : Rat)) = (p3 : Rat) / (q3 : Rat) := by
  have hq1P : (0 : Rat) < (q1 : Rat) := Rat.natCast_lt_natCast.mpr hq1
  have hq2P : (0 : Rat) < (q2 : Rat) := Rat.natCast_lt_natCast.mpr hq2
  have hq3P : (0 : Rat) < (q3 : Rat) := Rat.natCast_lt_natCast.mpr hq3
  have h1Ne : (q1 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq1P)
  have h2Ne : (q2 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq2P)
  have h3Ne : (q3 : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hq3P)
  have h123Ne : (q1 : Rat) * (q2 : Rat) * (q3 : Rat) ≠ 0 :=
    fun h0 => Rat.lt_irrefl (h0 ▸ rat_mul_pos (rat_mul_pos hq1P hq2P) hq3P)
  have hn : ((p1 * p2 * q3 : Nat) : Rat) = ((p3 * (q1 * q2) : Nat) : Rat) := congrArg Nat.cast h
  simp only [Rat.natCast_mul] at hn
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have hmul : (p1 : Rat) * (q1 : Rat)⁻¹ * ((p2 : Rat) * (q2 : Rat)⁻¹) *
      ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
      (p3 : Rat) * (q3 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) := by
    have hL : (p1 : Rat) * (q1 : Rat)⁻¹ * ((p2 : Rat) * (q2 : Rat)⁻¹) *
        ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) = (p1 : Rat) * (p2 : Rat) * (q3 : Rat) := by
      rw [← Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹ * ((p2 : Rat) * (q2 : Rat)⁻¹)),
        Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹) ((p2 : Rat) * (q2 : Rat)⁻¹),
        Rat.mul_comm (q1 : Rat) (q2 : Rat), ← Rat.mul_assoc ((p2 : Rat) * (q2 : Rat)⁻¹),
        Rat.mul_assoc (p2 : Rat) (q2 : Rat)⁻¹ (q2 : Rat), Rat.inv_mul_cancel _ h2Ne, Rat.mul_one,
        Rat.mul_comm (p2 : Rat) (q1 : Rat), ← Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹),
        Rat.mul_assoc (p1 : Rat) (q1 : Rat)⁻¹ (q1 : Rat), Rat.inv_mul_cancel _ h1Ne, Rat.mul_one]
    have hR : (p3 : Rat) * (q3 : Rat)⁻¹ * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat)) =
        (p3 : Rat) * ((q1 : Rat) * (q2 : Rat)) := by
      rw [Rat.mul_comm ((q1 : Rat) * (q2 : Rat)) (q3 : Rat),
        ← Rat.mul_assoc ((p3 : Rat) * (q3 : Rat)⁻¹),
        Rat.mul_assoc (p3 : Rat) (q3 : Rat)⁻¹ (q3 : Rat), Rat.inv_mul_cancel _ h3Ne, Rat.mul_one]
    rw [hL, hR]; exact hn
  have h2 := congrArg (· * ((q1 : Rat) * (q2 : Rat) * (q3 : Rat))⁻¹) hmul
  rw [Rat.mul_assoc ((p1 : Rat) * (q1 : Rat)⁻¹ * ((p2 : Rat) * (q2 : Rat)⁻¹)),
    Rat.mul_inv_cancel _ h123Ne, Rat.mul_one,
    Rat.mul_assoc ((p3 : Rat) * (q3 : Rat)⁻¹), Rat.mul_inv_cancel _ h123Ne, Rat.mul_one] at h2
  exact h2

private theorem rat_div_eq_mul_one_div (a b : Rat) : a / b = a * (1 / b) := by
  rw [Rat.div_def a b, Rat.div_def 1 b, Rat.one_mul]

private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_div_mul_assoc (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]

private theorem rat_mul_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) :
    a * (b / a) = b := by
  rw [Rat.div_def, Rat.mul_comm b a⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq
  rw [Rat.mul_assoc a b (a * b), ← Rat.mul_assoc b a b, Rat.mul_comm b a,
    Rat.mul_assoc a b b, ← Rat.mul_assoc a a (b * b)]

private theorem rat_eq_zero_of_sq_eq_zero {a : Rat} (h : ratSq a = 0) : a = 0 := by
  by_cases hne : a = 0
  · exact hne
  · exfalso
    have habsPos : 0 < a.abs := by
      rw [rat_abs_eq]
      by_cases hle : 0 ≤ a
      · simp only [hle, ↓reduceIte]
        exact Rat.lt_iff_le_and_ne.mpr ⟨hle, fun h0 => hne h0.symm⟩
      · simp only [hle, ↓reduceIte]
        have hlt : a < 0 := rat_lt_of_not_le hle
        have hneg := Rat.neg_lt_neg hlt; rwa [Rat.neg_zero] at hneg
    have hsqPos : 0 < ratSq a.abs := rat_mul_pos habsPos habsPos
    rw [rat_abs_sq, h] at hsqPos
    exact Rat.lt_irrefl hsqPos

private theorem rat_u64_mul_le_pow2 (k m : Nat) (c : Int)
    (hm : (2 ^ m : Nat) ≥ k) (hc : (m : Int) + (-53) ≤ c) :
    (k : Rat) * u64 ≤ pow2Z c := by
  have h1 : (k : Rat) ≤ pow2Z (m : Int) := by
    rw [pow2Z_nat_eq m]; exact Rat.natCast_le_natCast.mpr hm
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
  unfold u64 at h2 ⊢
  rw [← pow2Z_add] at h2
  exact Rat.le_trans h2 (pow2Z_le_of_le hc)

private theorem rat_pow2Z_inv_nat (k m : Nat) (e : Int) (hm : 0 < m)
    (hpow : (2 ^ k : Nat) = m) (he : e = -((k : Int))) :
    (1 : Rat) / (m : Rat) = pow2Z e := by
  have h1 : (m : Rat) * pow2Z e = 1 := by
    rw [← hpow, ← pow2Z_nat_eq k, ← pow2Z_add, he]
    have hz : (k : Int) + -((k : Int)) = 0 := Int.add_right_neg _
    rw [hz, pow2Z_zero]
  have hmNe : (m : Rat) ≠ 0 := fun h0 =>
    Rat.lt_irrefl (h0 ▸ (Rat.natCast_lt_natCast.mpr hm : (0 : Rat) < (m : Rat)))
  rw [Rat.div_def, Rat.one_mul]
  have h2 := congrArg ((m : Rat)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hmNe, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_u64_600_le_half : 600 * u64 ≤ 1 / 2 := by
  rw [show (1 / 2 : Rat) = (1 : Rat) / ((2 : Nat) : Rat) from rfl,
    rat_pow2Z_inv_nat 1 2 (-1) (by decide) rfl rfl]
  exact rat_u64_mul_le_pow2 600 10 (-1) (by decide) (by decide)

private theorem rat_u64_30_le_one : 30 * u64 ≤ 1 := by
  rw [← pow2Z_zero]
  exact rat_u64_mul_le_pow2 30 5 0 (by decide) (by decide)

private theorem rat_u64_le_quarter : u64 ≤ 1 / 4 := by
  unfold u64
  rw [show (1 / 4 : Rat) = (1 : Rat) / ((4 : Nat) : Rat) from rfl,
    rat_pow2Z_inv_nat 2 4 (-2) (by decide) rfl rfl]
  exact pow2Z_le_of_le (by decide)

private theorem rat_eta64_le_one : eta64 ≤ 1 := by
  unfold eta64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)

private theorem rat_div_two_mul (a b : Rat) (hb : b ≠ 0) : a / (2 * b) = (1 / 2) * (a / b) := by
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  have h2bNe : 2 * b ≠ 0 := fun h0 => by
    have h1 := congrArg ((2 : Rat)⁻¹ * ·) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 h2Ne, Rat.one_mul, Rat.mul_zero] at h1
    exact hb h1
  have hinv : (2 * b)⁻¹ = (2 : Rat)⁻¹ * b⁻¹ := by
    have h1 : (2 * b) * ((2 : Rat)⁻¹ * b⁻¹) = 1 := by
      rw [Rat.mul_assoc 2 b, ← Rat.mul_assoc b (2 : Rat)⁻¹, Rat.mul_comm b (2 : Rat)⁻¹,
        Rat.mul_assoc (2 : Rat)⁻¹ b, Rat.mul_inv_cancel b hb, Rat.mul_one,
        Rat.mul_inv_cancel 2 h2Ne]
    have h2 := congrArg ((2 * b)⁻¹ * ·) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2bNe, Rat.one_mul, Rat.mul_one] at h2
    exact h2.symm
  rw [Rat.div_def a (2 * b), hinv, Rat.div_def 1 2, Rat.one_mul, Rat.div_def a b,
    ← Rat.mul_assoc a (2 : Rat)⁻¹, Rat.mul_comm a (2 : Rat)⁻¹, Rat.mul_assoc]

private theorem rangeSum_zero {p g0 g1 : Nat} : rangeSum (p := p) g0 g1 (fun _ => 0) = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
    by_cases h : g0 ≤ k.val ∧ k.val < g1
    · simp only [h, and_self, ↓reduceIte]
    · simp only [h, ↓reduceIte]), finSum_zero]

private theorem t2_δ_conj_nonneg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hMwv0 : 0 ≤ T2.M_w_v) (hδwv0 : 0 ≤ T2.δ_w_v) : 0 ≤ T2.δ_conj_t2 := by
  unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) T2.R.hMβ) hδwv0
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt u64_pos))
    (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
      (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128)
    (Rat.add_nonneg (Rat.add_nonneg T2.R.hMβ T2.R.hMρ) (by decide : (0 : Rat) ≤ 1)))
    (Rat.le_of_lt eta64_pos)
  have h4 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.le_of_lt (pow2Z_pos (-870)))
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3) h4

private theorem t2_err_conj_nonneg {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hMwv0 : 0 ≤ T2.M_w_v) (hδwv0 : 0 ≤ T2.δ_w_v) (hMconj0 : 0 ≤ T2.M_conj_t2) :
    0 ≤ T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 :=
  Rat.add_nonneg
    (Rat.add_nonneg (t2_δ_conj_nonneg T2 hMwv0 hδwv0)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt u64_pos)) hMconj0))
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt eta64_pos))

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx8 (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv32_add1_toNat (x : BitVec 32) (hx : x.toNat < 6) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hx 1) (by decide))

private theorem eq_of_le_of_not_lt {a b : Nat} (hle : a ≤ b) (hnlt : decide (a < b) = false) :
    a = b :=
  Nat.le_antisymm hle (Nat.not_lt.mp (decide_eq_false_iff_not.mp hnlt))

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨ht, he⟩

private theorem wp_grp_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_out_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = outPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 9)
    (hv : ([outL.D_lo, outL.P_hi, outL.gap_hi, outL.rad_hi, outL.tmp_lo, outL.tmp_hi,
      outL.certified, outL.screenedCount, outL.errCode] :
        List (BitVec 64))[i]'(list_lt 9 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 9 rfl hi) (by unfold GrpFlat at hf; exact fperm% hf), hk⟩

private theorem wp_grp_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr betaPtr thetaPtr outPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hbetaNe : betaPtr ≠ 0#64)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (ha : a.val = betaPtr + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx8 betaPtr j)) ▸
      loadVal_array64 hj (by
        unfold GrpFlat at hf; simp only [hbetaNe, ↓reduceIte] at hf; exact fperm% hf), hk⟩

/-! ## 1. Sub-ASTs & Shared Case-5 Join Invariant -/

c0_subexpr! t2Case5Loop12Sub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0]

c0_subexpr! t2Case5aSglSub from case5GenSglSub at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! t2Case5aChkSub from t2Case5aSglSub at
  [to_group, body 0, to_group, body 0]

private c0_subexpr! t2Case5aTriesSub from t2Case5aSglSub at
  [to_group, body 0, to_group, entry]

private c0_subexpr! t2Case5aTryBodySub from t2Case5aTriesSub at
  [to_group, body 0, to_jnz, jnzT]

public section

/-- Join invariant between `case5a`/`case5b` and Loop 12 (`<= std3`). -/
public def T2Case5JoinInv (probPtr betaPtr thetaPtr outPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (betaWs thetaWs : List (BitVec 64)) (out0 : BwenCertOutStruct)
    (R : Mem 64 → Prop) (useBetaDir : Bool) (scaleJ : BitVec 64) (mJ : Mem 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  ∃ (outJ : BwenCertOutStruct) (u : RVec P.p),
    OutPres out0 outJ ∧
    GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight gF) ∧
    (useBetaDir = false →
      T2.sStar gF = 0 ∧
      (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        u k = 0 ∧
        (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
          2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)) ∧
    (useBetaDir = true →
      0 < T2.sStar gF ∧ f64IsFinite scaleJ = true ∧
      pow2Z (-250) ≤ f64ValRat scaleJ ∧ f64ValRat scaleJ ≤ pow2Z 250 ∧
      (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
        ratSq (f64ValRat scaleJ) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ∧
      ratSq (f64ValRat scaleJ) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
        (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
      (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        let uj := f64Mul scaleJ (betaWs.getD k.val 0#64)
        f64IsFinite uj = true ∧ u k = f64ValRat uj ∧
        (u k).abs ≤ T2.M_u ∧
        (u k - f64ValRat scaleJ * β k).abs ≤ u64 * (f64ValRat scaleJ * β k).abs + eta64))

public theorem T2Case5JoinInv.mk_inactive {probPtr betaPtr thetaPtr outPtr scaleJ : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {T2 : Tier2DualGapRegime P}
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 outJ : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hPres : OutPres out0 outJ)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outJ R mJ)
    (hs0 : T2.sStar gF = 0)
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k)
        (P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64) :
    T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF betaWs thetaWs out0 R false scaleJ
      mJ :=
  ⟨outJ, fun _ => 0, hPres, hf,
    by rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun _ _ _ => by
            unfold ratSq; exact Rat.mul_zero 0), rangeSum_zero]
       exact ratSq_nonneg _,
    fun _ => ⟨hs0, fun k hk0 hk1 => ⟨rfl, hsoft k hk0 hk1⟩⟩, fun h => by cases h⟩

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-! ## 2. Pure Soundness + Rounding Helpers for Case 5a & Loop 12 -/

private theorem t2_sgl_infconv_blockConj (P : UnifiedProb) (g : Fin P.effNg) (v u c : RVec P.p)
    (hKind : P.gKind g = .groupSgl)
    (huNorm : rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (u k)) ≤ ratSq (P.gWeight g))
    (hc : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g →
      ∀ z, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u k) * z ≤ P.penCoord k z + c k)
    {h2 : Rat} (hsum : rangeSum (P.g0 g) (P.g1 g) c ≤ h2) :
    P.BlockConjBound g v h2 := by
  intro β sβ hFeas hsNN hNormSq
  unfold UnifiedProb.blockPen; rw [hKind]
  have hcoord : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g →
      v k * β k ≤ P.penCoord k (β k) + c k + u k * β k := fun k h0 h1 => by
    have h := hc k h0 h1 (β k) (hFeas k).1 (hFeas k).2
    rw [rat_sub_mul] at h
    have h' := rat_add_le_r (u k * β k) h
    rwa [Rat.sub_add_cancel] at h'
  have h1 := rangeSum_le hcoord
  have hrhs : rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k) + c k + u k * β k) =
      rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k)) +
      rangeSum (P.g0 g) (P.g1 g) c +
      rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) := by
    unfold rangeSum; rw [← finSum_add, ← finSum_add]
    exact finSum_congr fun k => by
      by_cases h : P.g0 g ≤ k.val ∧ k.val < P.g1 g
      · simp only [h, and_self, ↓reduceIte]
      · simp only [h, ↓reduceIte, Rat.add_zero]
  have hcs : rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) ≤ P.gWeight g * sβ := by
    let uV : RVec P.p := fun k => if P.g0 g ≤ k.val ∧ k.val < P.g1 g then u k else 0
    let bV : RVec P.p := fun k => if P.g0 g ≤ k.val ∧ k.val < P.g1 g then β k else 0
    have hsq := cauchy_schwarz_sq uV bV
    have hd : dot uV bV = rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) := by
      dsimp only [uV, bV]; unfold dot rangeSum
      exact finSum_congr fun k => by
        by_cases h : P.g0 g ≤ k.val ∧ k.val < P.g1 g
        · simp only [h, and_self, ↓reduceIte]
        · simp only [h, ↓reduceIte, Rat.mul_zero]
    have hn1 : normSq uV = rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (u k)) := by
      dsimp only [uV]; unfold normSq rangeSum
      exact finSum_congr fun k => by
        by_cases h : P.g0 g ≤ k.val ∧ k.val < P.g1 g
        · simp only [h, and_self, ↓reduceIte]
        · simp only [h, ↓reduceIte]; unfold ratSq; exact Rat.mul_zero 0
    have hn2 : normSq bV = rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (β k)) := by
      dsimp only [bV]; unfold normSq rangeSum
      exact finSum_congr fun k => by
        by_cases h : P.g0 g ≤ k.val ∧ k.val < P.g1 g
        · simp only [h, and_self, ↓reduceIte]
        · simp only [h, ↓reduceIte]; unfold ratSq; exact Rat.mul_zero 0
    rw [hd, hn1, hn2] at hsq
    have hmul := rat_mul_le_mul_nn (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) huNorm hNormSq
    have hprod : ratSq (P.gWeight g) * ratSq sβ = ratSq (P.gWeight g * sβ) :=
      (rat_sq_mul (P.gWeight g) sβ).symm
    have hnn : 0 ≤ P.gWeight g * sβ := Rat.mul_nonneg (P.hgWeight g) hsNN
    by_cases hneg : rangeSum (P.g0 g) (P.g1 g) (fun k => u k * β k) ≤ 0
    · exact Rat.le_trans hneg hnn
    · exact rat_le_of_sq_le (Rat.le_of_lt (rat_lt_of_not_le hneg)) hnn
        (Rat.le_trans hsq (hprod ▸ hmul))
  rw [hrhs] at h1
  have htot := rat_add_le_add (rat_add_le_l (rangeSum (P.g0 g) (P.g1 g)
    (fun k => P.penCoord k (β k))) hsum) hcs
  rw [Rat.add_assoc (rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k))) h2,
    Rat.add_comm h2 (P.gWeight g * sβ),
    ← Rat.add_assoc (rangeSum (P.g0 g) (P.g1 g) (fun k => P.penCoord k (β k)))] at htot
  exact Rat.le_trans h1 htot

private theorem t2_sgl_inactive_zero_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n}
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - 0)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 := by
    intro k hk0 hk1
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; exact Rat.mul_zero 0
    have hle : ratSq (T2.βstar k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (T2.βstar k))]
      exact finSum_le fun c => by
        by_cases hc : c = k
        · subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · simp only [hc, ↓reduceIte]
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]; exact ratSq_nonneg _
          · simp only [hr, ↓reduceIte]; exact Rat.le_refl
    exact rat_eq_zero_of_sq_eq_zero (Rat.le_antisymm (hsq0 ▸ hle) (ratSq_nonneg _))
  have hbp0 : P.blockPen gF T2.βstar (T2.sStar gF) = 0 := by
    unfold UnifiedProb.blockPen; rw [hKind, hs0]; dsimp only
    have h0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.penCoord k (T2.βstar k)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by
        rw [hβs0 k h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
        simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero, Rat.div_def])]
      exact rangeSum_zero
    rw [h0, Rat.mul_zero, Rat.add_zero]
  have hlin0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) = 0 := by
    rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by
      rw [hβs0 k h0 h1, Rat.zero_mul])]
    exact rangeSum_zero
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρMin := T2.R.hρMinPos; have hδPos := T2.hsc.1
  have huNN := Rat.le_of_lt u64_pos; have heNN := Rat.le_of_lt eta64_pos
  let big : Rat :=
    2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64
  let eTerm : Rat := (4 * ratSq big) / T2.R.ρMin
  have hCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      T2.toBwen.conjCoord k (P.xtVec θ k - 0) ≤ eTerm := fun k hk0 hk1 => by
    rw [rat_sub_zero]
    have h1 := t2_optConjCoord_le_softSq_div_two_rho T2 k (P.xtVec θ k)
    have hdivNN : 0 ≤ T2.R.M_w * T2.R.M_β / T2.δ_sc :=
      rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos
    have h8uNN : 0 ≤ 8 * u64 := Rat.mul_nonneg (by decide) huNN
    have hbigNN : 0 ≤ big :=
      Rat.add_nonneg
        (Rat.add_nonneg (Rat.mul_nonneg (by decide) hδwv0)
          (Rat.mul_nonneg h8uNN (Rat.add_nonneg (Rat.add_nonneg hMwv0 T2.R.hMlam) hdivNN)))
        (Rat.mul_nonneg (by decide) heNN)
    have hsoftLeBig : (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤ big := by
      have h48 : 4 * u64 * (T2.M_w_v + T2.R.M_lam) ≤
          8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) := by
        have hA := Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 8) huNN)
          (Rat.add_nonneg hMwv0 T2.R.hMlam)
        have hB := Rat.mul_le_mul_of_nonneg_left
          (rat_le_of_add_nonneg (a := T2.M_w_v + T2.R.M_lam) hdivNN) h8uNN
        exact Rat.le_trans hA hB
      have he48 : 4 * eta64 ≤ 8 * eta64 :=
        Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 8) heNN
      exact Rat.le_trans (hsoft k hk0 hk1)
        (rat_add_le_add (rat_add_le_l (2 * T2.δ_w_v) h48) he48)
    have hsq : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) ≤ ratSq big :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hbigNN]; exact hsoftLeBig)
    have hsq4 : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) ≤ 4 * ratSq big := by
      have h4 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 4) (ratSq_nonneg big)
      rw [Rat.one_mul] at h4; exact Rat.le_trans hsq h4
    have h2 : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) / (2 * P.rho k) ≤
        eTerm := by
      have hdiv1 := rat_div_le_div_of_nonneg_right hsq4
        (rat_mul_pos (by decide : (0 : Rat) < 2) (T2.hρPos k))
      have h2ρ : T2.R.ρMin ≤ 2 * P.rho k := by
        have h12 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2)
          (Rat.le_of_lt (T2.hρPos k))
        rw [Rat.one_mul] at h12; exact Rat.le_trans (T2.R.hrhoLo k) h12
      have hdiv2 := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hρMin h2ρ)
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg big))
      rw [← rat_div_eq_mul_one_div, ← rat_div_eq_mul_one_div] at hdiv2
      exact Rat.le_trans hdiv1 hdiv2
    exact Rat.le_trans h1 h2
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hSumUb : rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - 0)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * eTerm := by
    rw [← rangeSum_const hg01 hg1p eTerm]; exact rangeSum_le hCoordUb
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm ≤
      T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN := t2_δ_conj_nonneg T2 hMwv0 hδwv0
    have hδ12 : T2.δ_conj_t2 ≤ 2 * T2.δ_conj_t2 := by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) hδcNN
      rwa [Rat.one_mul] at h
    have h1632 : 16 * u64 * T2.M_conj_t2 ≤ 32 * u64 * T2.M_conj_t2 := by
      rw [Rat.mul_assoc 16, Rat.mul_assoc 32]
      exact Rat.mul_le_mul_of_nonneg_right (by decide : (16 : Rat) ≤ 32)
        (Rat.mul_nonneg huNN hMconj0)
    have h464 : 4 * eta64 ≤ 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have h1 : (1 : Rat) ≤ T2.R.M_w + T2.R.M_β + 1 :=
        rat_le_of_nonneg_add (Rat.add_nonneg T2.R.hMw T2.R.hMβ)
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 64)
      rw [Rat.mul_one] at h2
      exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (by decide : (4 : Rat) ≤ 64) h2) heNN
    have hre : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm =
        T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + eTerm + 4 * eta64 := by
      rw [Rat.add_assoc (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2) (4 * eta64) eTerm,
        Rat.add_comm (4 * eta64) eTerm, ← Rat.add_assoc]
    rw [hre]
    exact rat_add_le_add (rat_add_le_r eTerm (rat_add_le_add hδ12 h1632)) h464
  have hCblkNN : 0 ≤ T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      ratSq (β j - T2.βstar j)) := by
    refine Rat.mul_nonneg ?_ (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    unfold Tier2DualGapRegime.C_blk_dual
    have h1 := rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw)
      (by decide : (0 : Rat) < 2)
    have h2 := rat_div_nonneg T2.R.hMw hδPos
    have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have h3 := rat_div_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
        (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg T2.R.M_w))
      (rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 256) (ratSq_nonneg T2.R.M_w)) hδ2))
      hρMin
    exact Rat.add_nonneg (Rat.add_nonneg h1 h2) h3
  have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
      normSq (vecSub θ (P.res β))) := by
    refine Rat.mul_nonneg ?_ (Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X))
      (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
          (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg T2.R.M_X)))) hρMin
  have hEblkNN : 0 ≤ T2.E_blk_dual_fp := by
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwMinPos := T2.R.hwMinPos; have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 :=
      Rat.add_nonneg (Rat.natCast_nonneg (a := P.p)) (by decide)
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64) hp1NN)
      huNN) (Rat.add_nonneg (Rat.add_nonneg hMh10 hMconj0) (by decide : (0 : Rat) ≤ 1))
    have h2 := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4096) (Rat.natCast_nonneg (a := P.p)))
      (Rat.natCast_nonneg (a := P.p))) huNN) T2.R.hMw)
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hδPos
    have h3 := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by decide : (0 : Rat) ≤ 64) (Rat.natCast_nonneg (a := P.p))) huNN) (ratSq_nonneg T2.R.M_w))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hρMin
    have h4 := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by decide : (0 : Rat) ≤ 2097152) huNN) (ratSq_nonneg T2.R.M_w))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (rat_mul_pos hρMin hδSqPos)
    have h5 := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 65536) hp1NN)
      (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (ratSq_nonneg T2.R.M_w) T2.R.hMw) T2.R.hMβ)
        (by decide : (0 : Rat) ≤ 1))) heNN) (rat_mul_pos (rat_mul_pos hwMinPos hρMin) hδSqPos)
    have h6 := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 65536) hp1NN)
      (Rat.add_nonneg (Rat.add_nonneg T2.R.hMw T2.R.hMβ) (by decide : (0 : Rat) ≤ 1))) heNN)
      (rat_mul_pos hwMinPos hρMin)
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3)
      h4) h5) h6
  have hmul1 := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans hEcoord (rat_le_of_nonneg_add hCglobNN))
    (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  have h2tot : h2Val ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) *
      ((T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm) := by
    rw [Rat.mul_add, Rat.add_comm]
    exact Rat.le_trans h2Ub (rat_add_le_r _ hSumUb)
  rw [hbp0, hlin0, Rat.zero_add, rat_sub_zero]
  exact Rat.le_trans (Rat.le_trans h2tot hmul1)
    (rat_le_of_add_nonneg hEblkNN |> Rat.le_trans (rat_le_of_nonneg_add hCblkNN))

/-! ## 3. Case 5a WP (`t2_case5a_chk_wp`, `t2_case5a_tries_wp`, `t2_case5a_sgl_wp`, `<= std3`) -/

private theorem rat_half_le_of_sub_600u {gw X : Rat}
    (h : (1 - 600 * u64) * ratSq gw ≤ X) : (1 / 2) * ratSq gw ≤ X := by
  have h1 : (1 / 2 : Rat) ≤ 1 - 600 * u64 := by
    have ha := rat_sub_le_l (1 : Rat) rat_u64_600_le_half
    have h12 : (1 : Rat) - 1 / 2 = 1 / 2 := by
      have hs : (1 / 2 : Rat) + 1 / 2 = 1 := by
        have h' := rat_f_add 1 2 1 2 1 1 (by decide) (by decide) (by decide) rfl
        rwa [show ((1 : Nat) : Rat) = 1 from rfl, rat_div_one] at h'
      have hsub := congrArg (· - (1 / 2 : Rat)) hs
      rw [Rat.add_sub_cancel] at hsub
      exact hsub.symm
    rwa [h12] at ha
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg gw)) h

private theorem rat_le_two_of_add_30u {gw X : Rat}
    (h : X ≤ (1 + 30 * u64) * ratSq gw) : X ≤ 2 * ratSq gw := by
  have h1 : 1 + 30 * u64 ≤ 2 := by
    have ha := rat_add_le_l (1 : Rat) rat_u64_30_le_one
    rwa [show (1 : Rat) + 1 = 2 from rat_nadd 1 1 2 rfl] at ha
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg gw))

private theorem rat_sub_600u_of_tries {t : Nat} (ht : t ≤ 6) {gw X : Rat}
    (h : (1 - (30 + 90 * (t : Rat)) * u64) * ratSq gw ≤ X) :
    (1 - 600 * u64) * ratSq gw ≤ X := by
  have ht6 : (t : Rat) ≤ 6 := Rat.natCast_le_natCast.mpr ht
  have h30 : 30 + 90 * (t : Rat) ≤ 600 := by
    have hm := Rat.mul_le_mul_of_nonneg_left ht6 (by decide : (0 : Rat) ≤ 90)
    rw [show (90 : Rat) * 6 = 540 from rat_nmul 90 6 540 rfl] at hm
    have ha := rat_add_le_l (30 : Rat) hm
    rw [show (30 : Rat) + 540 = 570 from rat_nadd 30 540 570 rfl] at ha
    exact Rat.le_trans ha (by decide)
  have hu := Rat.mul_le_mul_of_nonneg_right h30 (Rat.le_of_lt u64_pos)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (rat_sub_le_l 1 hu) (ratSq_nonneg gw)) h

private def T2Case5aBreakInv (P : UnifiedProb) (gF : Fin P.effNg)
    (betaWs : List (BitVec 64)) (scaleB : BitVec 64) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  f64IsFinite scaleB = true ∧
  pow2Z (-250) ≤ f64ValRat scaleB ∧ f64ValRat scaleB ≤ pow2Z 250 ∧
  (1 - 600 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scaleB) * S2 ∧
  ratSq (f64ValRat scaleB) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
  (f64ValRat (f64SqrtHiDet (t2SglUsqDet scaleB betaWs (P.g0 gF) (P.g1 gF - P.g0 gF))) ≤
    P.gWeight gF ∨
    ratSq (f64ValRat scaleB) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF))

private theorem t2_case5a_chk_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 scaleB : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hBrk : T2Case5aBreakInv P gF betaWs scaleB)
    (hJ5Box : BoxP (∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ)) :
    wp Γ Q X (t2Case5aChkSub betaPtr g0 g1 gw (J5, ()) scaleB) mem := by
  unfold t2Case5aChkSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  have hpM := P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  obtain ⟨_, _, _, hS2lo, _, _⟩ := t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  rcases hBrk with ⟨hscBF, hscBL, hscBH, hscBSqLo, hscBSqUb, hBrkOk⟩
  have hScBHalf : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scaleB) * S2 :=
    rat_half_le_of_sub_600u hscBSqLo
  have hScBTwo : ratSq (f64ValRat scaleB) * S2 ≤ 2 * ratSq (P.gWeight gF) :=
    rat_le_two_of_add_30u hscBSqUb
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (jC, usqChk, ()) =>
      g0.toNat ≤ jC.toNat ∧ jC.toNat ≤ g1.toNat ∧
      f64IsFinite usqChk = true ∧ 0 ≤ f64ValRat usqChk ∧
      usqChk = t2SglUsqDet scaleB betaWs (P.g0 gF) (jC.toNat - P.g0 gF) ∧
      rangeSum (P.g0 gF) jC.toNat (fun k : Fin P.p =>
        ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤
        f64ValRat usqChk ∧
      (1 - (2005 / 1000) * u64) *
          (ratSq (f64ValRat scaleB) * rangeSum (P.g0 gF) jC.toNat (fun c => ratSq (β c))) -
          ((jC.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usqChk ∧
      f64ValRat usqChk ≤
          (1 + ((53 / 10) + (32 / 10) * ((jC.toNat - P.g0 gF : Nat) : Rat)) * u64) *
            (ratSq (f64ValRat scaleB) * rangeSum (P.g0 gF) jC.toNat (fun c => ratSq (β c))) +
          ((jC.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-968))
    (fun (jC, _, ()) => g1.toNat - jC.toNat)
    (fun Jc hJc => by
      fsteps_straight
      refine hJc (g0, 0#64, ()) ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, Nat.sub_self]; rfl,
        by rw [hg0Eq, rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul,
             rat_sub_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero,
             Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl⟩)
    (fun Jc (jC, usqChk, ()) hinvC ihC => ?_)
  rcases hinvC with ⟨hjGe, hjLe, husqF, husqNN, husqDet, husqSnd, husqLo, husqUb⟩
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : jC.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jC.toNat < P.p := Nat.lt_of_lt_of_le (hg1Eq ▸ hjLt) hg1LeP
    have hjGe' : P.g0 gF ≤ jC.toNat := hg0Eq ▸ hjGe
    have hjLt' : jC.toNat < P.g1 gF := hg1Eq ▸ hjLt
    have hk4 : jC.toNat - P.g0 gF < 4 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right hjGe' hjLt') hm4
    have hjb : jC.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine wp_grp_ld_beta jC hbetaNe hf0 rfl hjb ?_
    fsteps_straight
    rename_i r hRel
    rw [getElem_eq_getD betaWs 0#64 hjb rfl] at hRel
    have hbjF := hBetaFin ⟨jC.toNat, hjp⟩
    have hrEq : r = f64Mul scaleB (betaWs.getD jC.toNat 0#64) :=
      floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hscBF hbjF).1
    have hStep := t2_sgl_act_usq_step T2 gF hKindSgl hgwPos hjGe' hjLt' hk4
      hscBF hscBL hscBH hS2lo hScBTwo hbjF rfl husqNN husqLo husqUb
    obtain ⟨hujF, _, hujSq950, hStep1⟩ := hStep
    rw [← hrEq] at hujF hujSq950 hStep1
    refine head_wp_call (vs := (r, r, ())) rfl
      (hMulHi (r, r, ()) mem _ X ⟨hujF, hujF, hujSq950, fun sqj hsqEq hsqF hsqGe hsqLe => ?_⟩)
    obtain ⟨hsum950, hStep2⟩ := hStep1 sqj hsqGe hsqLe
    fsteps_straight
    refine head_wp_call (vs := (usqChk, sqj, ())) rfl
      (hAddHi (usqChk, sqj, ()) mem _ X ⟨husqF, hsqF, hsum950,
        fun usqChk' husqEq' husqF' husqGe' husqLe' => ?_⟩)
    obtain ⟨husqNN', husqLo', husqUb'⟩ := hStep2 usqChk' husqGe' husqLe'
    fsteps_straight
    have hjBnd : jC.toNat < bwenMaxDim := Nat.lt_of_lt_of_le hjp hpM
    have hj1 : (jC + 1).toNat = jC.toNat + 1 :=
      bv64_add1_toNat jC (Nat.lt_trans (Nat.add_lt_add_right hjBnd 1) (by decide))
    have hdec : g1.toNat - (jC + 1).toNat < g1.toNat - jC.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self g1.toNat jC.toNat hjLt
    refine ihC (jC + 1, usqChk', ()) hdec ?_
    have hstepSnd := rangeSum_step (g0 := P.g0 gF) (j := jC.toNat) hjGe' hjp
      (fun k => ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64))))
    have hdet' : usqChk' = t2SglUsqDet scaleB betaWs (P.g0 gF) (jC.toNat + 1 - P.g0 gF) := by
      rw [Nat.sub_add_comm hjGe']; unfold t2SglUsqDet; dsimp only
      rw [Nat.add_sub_of_le hjGe', husqEq', husqDet, hsqEq, hrEq]
    refine ⟨hj1 ▸ Nat.le_trans hjGe (Nat.le_succ _), hj1 ▸ hjLt, husqF', husqNN',
      hj1 ▸ hdet', ?_, hj1 ▸ husqLo', hj1 ▸ husqUb'⟩
    rw [hj1]
    change rangeSum (P.g0 gF) (jC.toNat + 1) (fun k : Fin P.p =>
      ratSq (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)))) ≤ f64ValRat usqChk'
    rw [hstepSnd]
    have hsqEq' : ratSq (f64ValRat (f64Mul scaleB (betaWs.getD jC.toNat 0#64))) ≤
        f64ValRat sqj := by
      rw [← hrEq]; unfold ratSq; exact hsqGe
    exact Rat.le_trans (rat_add_le_add husqSnd hsqEq') husqGe'
  · have hjEq : jC.toNat = P.g1 gF := (eq_of_le_of_not_lt hjLe hGeB).trans hg1Eq
    rw [hjEq] at husqDet husqSnd husqLo husqUb
    fsteps_straight
    refine head_wp_call (vs := (usqChk, ())) rfl
      (hSqrtHi (usqChk, ()) mem _ X ⟨husqF, husqNN,
        (t2_sgl_act_usq_exit T2 gF hKindSgl hgwPos hm4 hS2nn hScBHalf hScBTwo husqLo husqUb).1,
        fun unormChk hunEq hunF hunNN hunSq hunUb => ?_⟩)
    have hExit :=
      t2_sgl_act_usq_exit T2 gF hKindSgl hgwPos hm4 hS2nn hScBHalf hScBTwo husqLo husqUb
    have hUnOut := hExit.2.2.2 unormChk hunNN hunSq hunUb
    have hunLeGw : f64ValRat unormChk ≤ P.gWeight gF := by
      rcases hBrkOk with hL | hR
      · rw [hunEq, husqDet]; exact hL
      · exact hUnOut.2.2.2 hR
    have hunLeCmp : fcmpLeaf .le .d unormChk gw = true :=
      (fcmpLeaf_eq_rat_le hunF hgwF).mpr (hgwV.symm ▸ hunLeGw)
    fsteps_straight
    refine wp_join_same (ts := [f64])
      (fun (scaleOut, ()) => T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R true scaleOut mem)
      (fun _ (scaleOut, ()) hSc => by
        dsimp only [Blocks.get]; fsteps_straight
        exact hJ5Box.unbox (jC, scaleOut, ()) mem (by rw [hT]; exact hSc))
      (fun Jsc hJsc => ?_)
    fsteps_straight
    fguard => _ hunNF
    · fsteps_straight
      refine wp_jnz_t hunLeCmp ?_
      fsteps_straight
      refine hJsc (scaleB, ()) ⟨out0, fun k => f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)),
        hPres0, hf0, ?_, fun h : true = false => Bool.noConfusion h,
        fun _ => ⟨hsPos, hscBF, hscBL, hscBH, hscBSqLo, hscBSqUb, fun k hk0 hk1 => ?_⟩⟩
      · exact Rat.le_trans husqSnd (Rat.le_trans hunSq (ratSq_le_of_le_nonneg hunNN hunLeGw))
      · have hbjF := hBetaFin k
        have hbjSqLe : ratSq (β k) ≤ S2 := by
          dsimp only [S2]; unfold rangeSum; rw [← finSum_ite_eq k (ratSq (β k))]
          exact finSum_le fun c => by
            by_cases hc : c = k
            · subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
            · simp only [hc, ↓reduceIte]
              by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
              · simp only [hr, and_self, ↓reduceIte]; exact ratSq_nonneg _
              · simp only [hr, ↓reduceIte]; exact Rat.le_refl
        have hprodSq : ratSq (f64ValRat scaleB * β k) ≤ 2 * ratSq (P.gWeight gF) := by
          rw [rat_sq_mul]
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg _)) hScBTwo
        have hprodAbs : (f64ValRat scaleB * β k).abs ≤ (3 / 2) * P.gWeight gF := by
          have h1 : 2 * ratSq (P.gWeight gF) ≤ ratSq ((3 / 2) * P.gWeight gF) := by
            rw [rat_sq_mul]
            have h94 : (2 : Rat) ≤ ratSq (3 / 2) := by
              unfold ratSq
              rw [show (3 / 2 : Rat) * (3 / 2) = 9 / 4 from
                rat_f_mul 3 2 3 2 9 4 (by decide) (by decide) (by decide) rfl]
              exact rat_i_le_f 2 9 4 (by decide) (by decide)
            exact Rat.mul_le_mul_of_nonneg_right h94 (ratSq_nonneg _)
          exact rat_le_of_sq_le (rat_abs_nonneg _)
            (Rat.mul_nonneg (rat_f_nn 3 2 (by decide)) (Rat.le_of_lt hgwPos))
            (by rw [rat_abs_sq]; exact Rat.le_trans hprodSq h1)
        have hgwHi : P.gWeight gF ≤ pow2Z 100 :=
          Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
        have hprod950 : (f64ValRat scaleB * β k).abs ≤ pow2Z 950 := by
          have h101 : (3 / 2 : Rat) * P.gWeight gF ≤ pow2Z 101 := by
            have ha := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 3 2 2 (by decide) (by decide))
              (Rat.le_of_lt hgwPos)
            have hb := Rat.mul_le_mul_of_nonneg_left hgwHi (by decide : (0 : Rat) ≤ 2)
            rw [← pow2Z_add_one 100] at hb
            exact Rat.le_trans ha hb
          exact Rat.le_trans hprodAbs (Rat.le_trans h101 (pow2Z_le_of_le (by decide)))
        obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow hscBF hbjF
        have hujF : f64IsFinite (f64Mul scaleB (betaWs.getD k.val 0#64)) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000 hprod950 (by decide))
        have hujErr := fmul_mixedRnErr hscBF hbjF hujF
        unfold MixedRnErr at hujErr
        have hujAbs : (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64))).abs ≤ T2.M_u := by
          have htri := rat_abs_add_le (f64ValRat scaleB * β k)
            (f64ValRat (f64Mul scaleB (betaWs.getD k.val 0#64)) - f64ValRat scaleB * β k)
          rw [Rat.add_comm (f64ValRat scaleB * β k), Rat.sub_add_cancel] at htri
          have hm := Rat.mul_le_mul_of_nonneg_right rat_u64_le_quarter
            (rat_abs_nonneg (f64ValRat scaleB * β k))
          have h1 : (f64ValRat scaleB * β k).abs +
              ((1 / 4 : Rat) * (f64ValRat scaleB * β k).abs + 1) ≤ 2 * P.gWeight gF + 1 := by
            rw [← Rat.add_assoc]
            have hcoef : (f64ValRat scaleB * β k).abs +
                (1 / 4 : Rat) * (f64ValRat scaleB * β k).abs =
                (5 / 4 : Rat) * (f64ValRat scaleB * β k).abs := by
              conv => lhs; lhs; rw [← Rat.one_mul (f64ValRat scaleB * β k).abs]
              rw [← Rat.add_mul, show (1 : Rat) + 1 / 4 = 5 / 4 from by
                have h' := rat_f_add 1 1 1 4 5 4 (by decide) (by decide) (by decide) rfl
                rwa [show ((1 : Nat) : Rat) = 1 from rfl, rat_div_one] at h']
            rw [hcoef]
            have h54 := Rat.mul_le_mul_of_nonneg_left hprodAbs (rat_f_nn 5 4 (by decide))
            have h158 : (5 / 4 : Rat) * ((3 / 2 : Rat) * P.gWeight gF) ≤ 2 * P.gWeight gF := by
              rw [← Rat.mul_assoc, show (5 / 4 : Rat) * (3 / 2) = 15 / 8 from
                rat_f_mul 5 4 3 2 15 8 (by decide) (by decide) (by decide) rfl]
              exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 15 8 2 (by decide) (by decide))
                (Rat.le_of_lt hgwPos)
            exact rat_add_le_r 1 (Rat.le_trans h54 h158)
          have hMu : 2 * P.gWeight gF + 1 ≤ T2.M_u := by
            unfold Tier2DualGapRegime.M_u
            have h1' : P.gWeight gF + 1 ≤ (P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w +
                T2.boxReg.M_dual_v + 1 := by
              have hnn1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
                (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
              rw [← Rat.mul_assoc] at hnn1
              have hA := Rat.le_trans (T2.R.hgwHi gF) (rat_le_of_nonneg_add hnn1)
              have hB := Rat.le_trans hA (rat_le_of_add_nonneg T2.boxReg.M_dual_v_nonneg)
              exact rat_add_le_r 1 hB
            have h2' := Rat.mul_le_mul_of_nonneg_left h1' (by decide : (0 : Rat) ≤ 2)
            rw [Rat.mul_add, Rat.mul_one] at h2'
            exact Rat.le_trans (rat_add_le_l (2 * P.gWeight gF) (by decide : (1 : Rat) ≤ 2)) h2'
          exact Rat.le_trans htri (Rat.le_trans
            (rat_add_le_l _ (Rat.le_trans hujErr (rat_add_le_add hm rat_eta64_le_one)))
            (Rat.le_trans h1 hMu))
        exact ⟨hujF, rfl, hujAbs, hujErr⟩
    · exact False.elim (not_iv_is_finite_false hunF hunNF)

private def T2Case5aTriesInv (P : UnifiedProb) (gF : Fin P.effNg) (betaWs : List (BitVec 64))
    (scT : BitVec 64) (tries : BitVec 32) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  tries.toNat ≤ 6 ∧ f64IsFinite scT = true ∧
  pow2Z (-250) ≤ f64ValRat scT ∧ f64ValRat scT ≤ pow2Z 250 ∧
  (1 - (30 + 90 * (tries.toNat : Rat)) * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scT) * S2 ∧
  ratSq (f64ValRat scT) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
  (1 ≤ tries.toNat → ratSq (f64ValRat scT) * S2 ≤
    (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) (tries.toNat -
      1) * P.gWeight gF)) ∧
  (tries.toNat = 6 → ratSq (f64ValRat scT) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF))

private theorem t2_case5a_try_body_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw scT : BitVec 64} {tries : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Jbrk Jtr : Cont [i64, f64, i32]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (htLt : tries.toNat < 6) (hinvTr : T2Case5aTriesInv P gF betaWs scT tries)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJbrk : ∀ xs : Tup Val [i64, f64, i32], T2Case5aBreakInv P gF betaWs xs.2.1 → Jbrk xs mem)
    (ihtr : ∀ xs : Tup Val [i64, f64, i32], 6 - xs.2.2.1.toNat < 6 - tries.toNat →
      T2Case5aTriesInv P gF betaWs xs.2.1 xs.2.2.1 → Jtr xs mem) :
    wp Γ Q X (t2Case5aTryBodySub betaPtr g0 g1 gw (Jbrk, ()) (Jtr, ()) scT tries) mem := by
  unfold t2Case5aTryBodySub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  have hpM := P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hS2nn : 0 ≤ S2 := rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  obtain ⟨_, _, _, hS2lo, _, hS2hi⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  rcases hinvTr with ⟨htrLe, hscTF, hscTL, hscTH, hscTSqLo, hscTSqUb, hscTShrink, _⟩
  have h600 : (1 - 600 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scT) * S2 :=
    rat_sub_600u_of_tries htrLe hscTSqLo
  have hScTHalf : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scT) * S2 :=
    rat_half_le_of_sub_600u h600
  have hScTTwo : ratSq (f64ValRat scT) * S2 ≤ 2 * ratSq (P.gWeight gF) :=
    rat_le_two_of_add_30u hscTSqUb
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (jI, usqI, ()) =>
      g0.toNat ≤ jI.toNat ∧ jI.toNat ≤ g1.toNat ∧
      f64IsFinite usqI = true ∧ 0 ≤ f64ValRat usqI ∧
      usqI = t2SglUsqDet scT betaWs (P.g0 gF) (jI.toNat - P.g0 gF) ∧
      (1 - (2005 / 1000) * u64) *
          (ratSq (f64ValRat scT) * rangeSum (P.g0 gF) jI.toNat (fun c => ratSq (β c))) -
          ((jI.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usqI ∧
      f64ValRat usqI ≤
          (1 + ((53 / 10) + (32 / 10) * ((jI.toNat - P.g0 gF : Nat) : Rat)) * u64) *
            (ratSq (f64ValRat scT) * rangeSum (P.g0 gF) jI.toNat (fun c => ratSq (β c))) +
          ((jI.toNat - P.g0 gF : Nat) : Rat) * pow2Z (-968))
    (fun (jI, _, ()) => g1.toNat - jI.toNat)
    (fun Ji hJi => by
      fsteps_straight
      refine hJi (g0, 0#64, ()) ⟨Nat.le_refl _, hg01, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl,
        by rw [hg0Eq, Nat.sub_self]; rfl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.zero_mul,
             rat_sub_zero]; exact Rat.le_refl,
        by rw [hg0Eq, rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero,
             Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl⟩)
    (fun Ji (jI, usqI, ()) hinvI ihI => ?_)
  rcases hinvI with ⟨hjIGe, hjILe, husqIF, husqINN, husqIDet, husqILo, husqIUb⟩
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjILt : jI.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jI.toNat < P.p := Nat.lt_of_lt_of_le (hg1Eq ▸ hjILt) hg1LeP
    have hjGe' : P.g0 gF ≤ jI.toNat := hg0Eq ▸ hjIGe
    have hjLt' : jI.toNat < P.g1 gF := hg1Eq ▸ hjILt
    have hk4 : jI.toNat - P.g0 gF < 4 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right hjGe' hjLt') hm4
    have hjb : jI.toNat < betaWs.length := hbetaLen.symm ▸ hjp
    fsteps_straight
    refine wp_grp_ld_beta jI hbetaNe hf0 rfl hjb ?_
    fsteps_straight
    rename_i r hRel
    rw [getElem_eq_getD betaWs 0#64 hjb rfl] at hRel
    have hbjF := hBetaFin ⟨jI.toNat, hjp⟩
    have hrEq : r = f64Mul scT (betaWs.getD jI.toNat 0#64) :=
      floatResultRel_eq_pack_of_res_not_nan hRel (fmul_nearestOrOverflow hscTF hbjF).1
    have hStep := t2_sgl_act_usq_step T2 gF hKindSgl hgwPos hjGe' hjLt' hk4
      hscTF hscTL hscTH hS2lo hScTTwo hbjF rfl husqINN husqILo husqIUb
    obtain ⟨hujF, _, hujSq950, hStep1⟩ := hStep
    rw [← hrEq] at hujF hujSq950 hStep1
    refine head_wp_call (vs := (r, r, ())) rfl
      (hMulHi (r, r, ()) mem _ X ⟨hujF, hujF, hujSq950, fun sqj hsqEq hsqF hsqGe hsqLe => ?_⟩)
    obtain ⟨hsum950, hStep2⟩ := hStep1 sqj hsqGe hsqLe
    fsteps_straight
    refine head_wp_call (vs := (usqI, sqj, ())) rfl
      (hAddHi (usqI, sqj, ()) mem _ X ⟨husqIF, hsqF, hsum950,
        fun usqI' husqEq' husqF' husqGe' husqLe' => ?_⟩)
    obtain ⟨husqNN', husqLo', husqUb'⟩ := hStep2 usqI' husqGe' husqLe'
    fsteps_straight
    have hjBnd : jI.toNat < bwenMaxDim := Nat.lt_of_lt_of_le hjp hpM
    have hj1 : (jI + 1).toNat = jI.toNat + 1 :=
      bv64_add1_toNat jI (Nat.lt_trans (Nat.add_lt_add_right hjBnd 1) (by decide))
    have hdec : g1.toNat - (jI + 1).toNat < g1.toNat - jI.toNat := by
      rw [hj1]; exact Nat.sub_succ_lt_self g1.toNat jI.toNat hjILt
    refine ihI (jI + 1, usqI', ()) hdec ?_
    have hdet' : usqI' = t2SglUsqDet scT betaWs (P.g0 gF) (jI.toNat + 1 - P.g0 gF) := by
      rw [Nat.sub_add_comm hjGe']; unfold t2SglUsqDet; dsimp only
      rw [Nat.add_sub_of_le hjGe', husqEq', husqIDet, hsqEq, hrEq]
    exact ⟨hj1 ▸ Nat.le_trans hjIGe (Nat.le_succ _), hj1 ▸ hjILt, husqF', husqNN',
      hj1 ▸ hdet', hj1 ▸ husqLo', hj1 ▸ husqUb'⟩
  · have hjEq : jI.toNat = P.g1 gF := (eq_of_le_of_not_lt hjILe hGeB).trans hg1Eq
    rw [hjEq] at husqIDet husqILo husqIUb
    have hExit :=
      t2_sgl_act_usq_exit T2 gF hKindSgl hgwPos hm4 hS2nn hScTHalf hScTTwo husqILo husqIUb
    fsteps_straight
    refine head_wp_call (vs := (usqI, ())) rfl
      (hSqrtHi (usqI, ()) mem _ X ⟨husqIF, husqINN, hExit.1,
        fun unormHi hunEq hunF hunNN hunSq hunUb => ?_⟩)
    have hUnOut := hExit.2.2.2 unormHi hunNN hunSq hunUb
    have hunGt0 : fcmpLeaf .gt .d unormHi 0#64 = true :=
      (fcmpLeaf_eq_rat_gt hunF f64IsFinite_zero).mpr (by rw [f64ValRat_zero]; exact hUnOut.1)
    fsteps_straight
    refine wp_join0_same (fcmpLeaf .le .d unormHi gw = false)
      (fun _ hunNotLe => ?_)
      (fun J0 hJ0 => ?_)
    · dsimp only [Blocks.get]
      have hunGtGw : f64ValRat gw < f64ValRat unormHi := by
        by_cases hle : f64ValRat unormHi ≤ f64ValRat gw
        · exfalso; have h1 := (fcmpLeaf_eq_rat_le hunF hgwF).mpr hle
          rw [h1] at hunNotLe; cases hunNotLe
        · exact rat_lt_of_not_le hle
      have hShrink := t2_sgl_act_try_shrink T2 gF hKindSgl hgwPos htLt hS2lo hS2hi hgwV
        hscTL hscTH hunGtGw (hUnOut.2.2.1 hscTSqUb) hUnOut.2.1 hscTSqLo hscTSqUb hscTShrink
      fsteps_straight
      fguard => _ hunNF
      · fsteps_straight
        refine wp_jnz_t hunGt0 ?_
        fsteps_straight
        refine head_wp_call (vs := (gw, unormHi, ())) rfl
          (hDivLo (gw, unormHi, ()) mem _ X ⟨hgwF, hunF, hShrink.1, hShrink.2.1,
            fun q hqF hqLo hqHi => ?_⟩)
        obtain ⟨h1L, h1H, h2L, h2H, hShrink1⟩ := hShrink.2.2 q hqF hqLo hqHi
        fsteps_straight
        refine head_wp_call (vs := (scT, q, ())) rfl
          (hMulLo (scT, q, ()) mem _ X ⟨hscTF, hqF, h1L, h1H, h2L, h2H,
            fun p hpF hpLo hpHi hpSh => ?_⟩)
        obtain ⟨_, hsc'F, hsc'L, hsc'H, hsc'SqLo, hsc'Sq30, hsc'Sh, hsc'5⟩ :=
          hShrink1 p hpF hpLo hpHi hpSh
        fsteps_straight
        refine head_wp_call (vs := (p, ())) rfl (hDn (p, ()) mem _ X ?_)
        dsimp only [f64NextDnSpec]
        fsteps_straight
        have ht1 : (tries + 1#32).toNat = tries.toNat + 1 := bv32_add1_toNat tries htLt
        have hdec : 6 - (tries + 1#32).toNat < 6 - tries.toNat := by
          rw [ht1]; exact Nat.sub_succ_lt_self 6 tries.toNat htLt
        refine ihtr (jI, ivNextDn p, tries + 1#32, ()) hdec ?_
        exact ⟨ht1 ▸ htLt, hsc'F, hsc'L, hsc'H, ht1 ▸ hsc'SqLo, hsc'Sq30,
          fun _ => by rw [ht1, Nat.add_sub_cancel]; exact hsc'Sh,
          fun h6 => hsc'5 (Nat.add_right_cancel (ht1 ▸ h6))⟩
      · exact False.elim (not_iv_is_finite_false hunF hunNF)
    · fsteps_straight
      fguard => _ hunNF
      · fsteps_straight
        refine wp_jnz_split (fun hunLeB => ?_) (fun hunNotLeB => ?_)
        · fsteps_straight
          have hunLe : f64ValRat unormHi ≤ P.gWeight gF := by
            rw [← hgwV]; exact (fcmpLeaf_eq_rat_le hunF hgwF).mp hunLeB
          exact hJbrk (jI, scT, tries, ())
            ⟨hscTF, hscTL, hscTH, h600, hscTSqUb, Or.inl (by rw [← husqIDet, ← hunEq]; exact hunLe)⟩
        · fsteps_straight; exact hJ0 hunNotLeB
      · exact False.elim (not_iv_is_finite_false hunF hunNF)

private theorem t2_case5a_tries_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw j0 scInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {Jbrk : Cont [i64, f64, i32]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hsc0F : f64IsFinite scInit = true)
    (hsc0L : pow2Z (-250) ≤ f64ValRat scInit) (hsc0H : f64ValRat scInit ≤ pow2Z 250)
    (hsc0SqLo : (1 - 30 * u64) * ratSq (P.gWeight gF) ≤
      ratSq (f64ValRat scInit) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
        ratSq (f64ValRat (betaWs.getD c.val 0#64))))
    (hsc0SqUb : ratSq (f64ValRat scInit) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
      ratSq (f64ValRat (betaWs.getD c.val 0#64))) ≤
      (1 + 30 * u64) * ratSq (P.gWeight gF))
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJbrk : ∀ xs : Tup Val [i64, f64, i32], T2Case5aBreakInv P gF betaWs xs.2.1 → Jbrk xs mem) :
    wp Γ Q X (t2Case5aTriesSub betaPtr g0 g1 gw j0 scInit (Jbrk, ())) mem := by
  unfold t2Case5aTriesSub
  refine wp_loop_inv_same (ts := [i64, f64, i32])
    (fun (_, scT, tries, ()) => T2Case5aTriesInv P gF betaWs scT tries)
    (fun (_, _, tries, ()) => 6 - tries.toNat)
    (fun Jtr hJtr => by
      fsteps_straight
      refine hJtr (j0, scInit, 0#32, ()) ⟨by decide, hsc0F, hsc0L, hsc0H, ?_, hsc0SqUb,
        fun h => by simp at h, fun h => by simp at h⟩
      rw [show (0#32 : BitVec 32).toNat = 0 from rfl, show ((0 : Nat) : Rat) = 0 from rfl,
        Rat.mul_zero, Rat.add_zero]
      exact hsc0SqLo)
    (fun Jtr (jT, scT, tries, ()) hinvTr ihtr => ?_)
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · exact t2_case5a_try_body_wp T2 hDn hAddHi hMulLo hMulHi hDivLo hSqrtHi hbetaNe hbetaLen
      hBetaFin hBoxFeas hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV
      (decide_eq_true_iff.mp hLtB) hinvTr hf0 hJbrk ihtr
  · fsteps_straight
    rcases hinvTr with ⟨htrLe, hscTF, hscTL, hscTH, hscTSqLo, hscTSqUb, _, hscT6⟩
    have ht6 : tries.toNat = 6 := eq_of_le_of_not_lt htrLe hGeB
    exact hJbrk (jT, scT, tries, ())
      ⟨hscTF, hscTL, hscTH, rat_sub_600u_of_tries htrLe hscTSqLo, hscTSqUb, Or.inr (hscT6 ht6)⟩

/-- Active `GROUP_SGL` (`0 < T2.sStar gF`, `m ≤ 4`) 6-try projection + `usq_chk` completeness
(`<= std3`, zero `maxHeartbeats` overrides). -/
public theorem t2_case5a_sgl_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 gw bnorm2 j0 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {J5 : Cont [i64, f64]} {mem : Mem 64}
    (hDn : Γ.Has "f64_next_dn" f64NextDnSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiTightSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoShrinkSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiTightSpec)
    (hDivLo : Γ.Has "f64_div_lo" f64DivLoCompSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiDetTightSpec)
    (hbetaNe : betaPtr ≠ 0#64) (hbetaLen : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) (hm4 : P.g1 gF - P.g0 gF ≤ 4)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hbnF : f64IsFinite bnorm2 = true)
    (hbnLo : (1 - 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
      ratSq (f64ValRat (betaWs.getD c.val 0#64))) -
        16 * eta64 ≤ f64ValRat bnorm2)
    (hbnUb : f64ValRat bnorm2 ≤
        (1 + 16 * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun c : Fin P.p =>
          ratSq (f64ValRat (betaWs.getD c.val 0#64))) +
        16 * eta64)
    (hT : fcmpLeaf .gt .d bnorm2 0#64 = true)
    (hPres0 : OutPres out0 out0)
    (hf0 : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out0 R mem)
    (hJ5 : ∀ (xs : Tup Val [i64, f64]) (mJ : Mem 64),
      T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
        betaWs thetaWs out0 R (fcmpLeaf .gt .d bnorm2 0#64) xs.2.1 mJ →
      J5 xs mJ) :
    wp Γ Q X (t2Case5aSglSub betaPtr g0 g1 gw bnorm2 j0 (J5, ())) mem := by
  unfold t2Case5aSglSub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let S2 : Rat := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  obtain ⟨_, _, _, hS2lo, _, hS2hi⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear
  have hInit := t2_sgl_act_init_scale T2 gF hKindSgl hgwPos hS2lo hS2hi hgwF hgwV hbnF hbnLo hbnUb
  have hJ5Box : BoxP _ := ⟨hJ5⟩; clear hJ5
  fsteps_straight
  refine wp_join_same (ts := [f64])
    (fun (scInit, ()) =>
      f64IsFinite scInit = true ∧
      pow2Z (-250) ≤ f64ValRat scInit ∧ f64ValRat scInit ≤ pow2Z 250 ∧
      (1 - 30 * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat scInit) * S2 ∧
      ratSq (f64ValRat scInit) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF))
    (fun _ (scInit, ()) ⟨hsc0F, hsc0L, hsc0H, hsc0SqLo, hsc0SqUb⟩ => by
      dsimp only [Blocks.get]; fsteps_straight
      refine wp_join_same (ts := [i64, f64, i32])
        (fun xs => T2Case5aBreakInv P gF betaWs xs.2.1)
        (fun _ (jB, scaleB, triesB, ()) hBrk =>
          t2_case5a_chk_wp T2 hAddHi hMulHi hSqrtHi hbetaNe hbetaLen hBetaFin hBoxFeas
            hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV hT hPres0 hf0 hBrk hJ5Box)
        (fun Jbrk hJbrk =>
          t2_case5a_tries_wp T2 hDn hAddHi hMulLo hMulHi hDivLo hSqrtHi hbetaNe hbetaLen hBetaFin
            hBoxFeas hβNear hg0Eq hg1Eq hKindSgl hgwPos hsPos hm4 hgwF hgwV hsc0F hsc0L hsc0H
            hsc0SqLo hsc0SqUb hf0 hJbrk))
    (fun Jsc hJsc => ?_)
  fsteps_straight
  rename_i hRelSq; revert r hRelSq; intro bnorm hRelSq
  have hbnEq : bnorm = f64Sqrt bnorm2 :=
    floatResultRel_eq_pack_of_res_not_nan hRelSq
      (fsqrt_finite_of_nonneg hbnF (Rat.le_of_lt hInit.1)).1
  have hgt : fcmpLeaf .gt .d bnorm 0#64 = true := by
    rw [hbnEq]
    exact (fcmpLeaf_eq_rat_gt hInit.2.1 f64IsFinite_zero).mpr
      (by rw [f64ValRat_zero]; exact hInit.2.2.1)
  refine wp_jnz_t hgt ?_
  fsteps_straight
  rename_i r hRelDiv
  rw [hbnEq] at hRelDiv
  have hscEq : r = f64Div gw (f64Sqrt bnorm2) :=
    floatResultRel_eq_pack_of_res_not_nan hRelDiv
      (fdiv_nearestOrOverflow hgwF hInit.2.1 (fun h0 => Rat.lt_irrefl (h0 ▸ hInit.2.2.1))).1
  rw [hscEq]
  exact hJsc (f64Div gw (f64Sqrt bnorm2), ())
    ⟨hInit.2.2.2.1, Rat.le_trans (pow2Z_le_of_le (by decide)) hInit.2.2.2.2.1,
      hInit.2.2.2.2.2.1, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2⟩

/-! ## 4. Loop 12 WP (`t2_case5_loop12_wp`, `<= std3`) -/

/-- Final `GROUP_SGL` coordinate conjugate loop (`t2Case5Loop12Sub`) completeness for BOTH
active (`useBetaDir = true`) and inactive (`useBetaDir = false`, `sm_norm = 0`) (`<= std3`,
zero `maxHeartbeats` overrides). -/
public theorem t2_case5_loop12_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr betaPtr thetaPtr outPtr g0 g1 etaN inv1mcHi ctHi scaleJ tauHi : BitVec 64}
    {useBetaDir : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {gF : Fin P.effNg} {betaWs thetaWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    (hVal : ValidatedProb ps pb P) (hbetaNe : betaPtr ≠ 0#64)
    (hbetaLen : betaWs.length = P.p) (hthetaL : thetaWs.length = P.n)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hBoxFeas : P.BoxFeas (fun c => f64ValRat (betaWs.getD c.val 0#64)))
    (hβNear : normSq (vecSub (fun c => f64ValRat (betaWs.getD c.val 0#64)) T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKindSgl : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hJ5 : T2Case5JoinInv probPtr betaPtr thetaPtr outPtr ps pb P T2 gF
      betaWs thetaWs out0 R useBetaDir scaleJ mJ)
    (hQ : ∀ (r : BitVec 64) (outL : BwenCertOutStruct) (ml : Mem 64),
      OutPres out0 outL →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml →
      f64IsFinite r = true →
      let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      P.BlockConjBound gF (P.xtVec θ) (f64ValRat r) →
      (f64ValRat r).abs ≤ 3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 →
      P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat r -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
        T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) *
          (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
            T2.E_coord_dual_fp) +
        T2.E_blk_dual_fp →
      Q (r, ()) ml) :
    wp Γ Q X
      (t2Case5Loop12Sub probPtr betaPtr thetaPtr outPtr ps.n g0 g1 etaN inv1mcHi ctHi
        useBetaDir scaleJ) mJ := by
  unfold t2Case5Loop12Sub
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hpM := P.hp.2
  have hg0Lt1 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1LeP := P.g1_le_p gF
  have hg01 : g0.toNat ≤ g1.toNat := hg0Eq.symm ▸ hg1Eq.symm ▸ Nat.le_of_lt hg0Lt1
  have hQBox : BoxP _ := ⟨hQ⟩; clear hQ
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, _, hδwv0, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hErrSmall := (t2_δconj_small T2).2
  have herrNN := t2_err_conj_nonneg T2 hMwv0 hδwv0 hMconj0
  rcases hJ5 with ⟨outJ, u, hPresJ, hfJ, huNorm, huFalse, huTrue⟩
  have huAbsAll : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (u k).abs ≤ T2.M_u :=
    fun k hk0 hk1 => by
    cases useBetaDir
    · rw [(huFalse rfl).2 k hk0 hk1 |>.1, show (0 : Rat).abs = 0 by decide]; exact hMu0
    · exact ((huTrue rfl).2.2.2.2.2.2 k hk0 hk1).2.2.1
  have hOneCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (T2.toBwen.conjCoord k (P.xtVec θ k - u k)).abs ≤ T2.M_conj_t2 / (P.p : Rat) :=
        fun k hk0 hk1 => by
    have hvAbs := t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2) k
    have hwAbs : (P.xtVec θ k - u k).abs ≤ T2.M_w_v := by
      have htri := rat_abs_add_le (P.xtVec θ k) (-(u k))
      rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at htri
      unfold Tier2DualGapRegime.M_w_v
      exact Rat.le_trans htri (Rat.le_trans (rat_add_le_add hvAbs (huAbsAll k hk0 hk1))
        (rat_le_of_add_nonneg (by decide : (0 : Rat) ≤ 1)))
    have hc := t2_conj_coord_abs_le T2 k hwAbs
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    rw [rat_le_div_iff hpPos]; unfold Tier2DualGapRegime.M_conj_t2
    have h1 := Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans hc (rat_le_of_add_nonneg hMh10)) (Rat.le_of_lt hpPos)
    rw [Rat.mul_comm (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1)
      (P.p : Rat)] at h1
    exact Rat.le_trans h1 (rat_le_of_add_nonneg (by decide : (0 : Rat) ≤ 1))
  fsteps_straight
  refine wp_loop_inv (ts := [i64, f64])
    (fun (jF, h2Hi, ()) ml =>
      g0.toNat ≤ jF.toNat ∧ jF.toNat ≤ g1.toNat ∧ f64IsFinite h2Hi = true ∧
      ∃ outL, OutPres out0 outL ∧
        GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R ml ∧
        (∃ c : RVec P.p,
          (∀ k : Fin P.p, g0.toNat ≤ k.val → k.val < jF.toNat →
            ∀ z,
              loSat (P.lo k) z → hiSat (P.hi k) z →
              (P.xtVec θ k - u k) * z ≤ P.penCoord k z + c k) ∧
          rangeSum g0.toNat jF.toNat c ≤ f64ValRat h2Hi) ∧
        rangeSum g0.toNat jF.toNat (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤ f64ValRat h2Hi ∧
        f64ValRat h2Hi ≤ rangeSum g0.toNat jF.toNat (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
          ((jF.toNat - g0.toNat : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
            4 * eta64))
    (fun (jF, _, ()) _ => g1.toNat - jF.toNat)
    (fun J12 hJ12 => by
      fsteps_straight
      refine hJ12 (g0, 0#64, ()) mJ ⟨Nat.le_refl _, hg01, f64IsFinite_zero, outJ, hPresJ, hfJ,
        ⟨fun _ => 0, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl⟩,
        by rw [rangeSum_empty, f64ValRat_zero]; exact Rat.le_refl,
        by rw [rangeSum_empty, Nat.sub_self, f64ValRat_zero,
             show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl⟩)
    (fun J12 (jF, h2Hi, ()) ml hinv12 ih12 => ?_)
  rcases hinv12 with ⟨hjGe, hjLe, hh2F, outL, hPresL, hfL, hSndInv, hH2Lo, hH2Ub⟩
  clear hfJ
  have hH2Abs : (f64ValRat h2Hi).abs ≤ 2 * T2.M_conj_t2 := by
    have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
    have hpNe : (P.p : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hpPos)
    have hrgAbs : (rangeSum g0.toNat jF.toNat (fun k =>
        T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤ T2.M_conj_t2 := by
      unfold rangeSum
      have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
        if g0.toNat ≤ k.val ∧
          k.val < jF.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
      unfold l1Norm at ha
      have hb : finSum (fun k : Fin P.p =>
          (if g0.toNat ≤ k.val ∧
            k.val < jF.toNat then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
          finSum (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
        refine finSum_le fun k => ?_
        by_cases hrg : g0.toNat ≤ k.val ∧ k.val < jF.toNat
        · simp only [hrg, and_self, ↓reduceIte]
          exact hOneCoordUb k (hg0Eq ▸ hrg.1) (hg1Eq ▸ Nat.lt_of_lt_of_le hrg.2 hjLe)
        · simp only [hrg, ↓reduceIte, show (0 : Rat).abs = 0 by decide]
          exact rat_div_nonneg hMconj0 hpPos
      rw [finSum_const, rat_mul_div_cancel_left hpNe] at hb
      exact Rat.le_trans ha hb
    have hszLeP : ((jF.toNat - g0.toNat : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr
        (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hjLe (hg1Eq ▸ hg1LeP)))
    have h1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hszLeP herrNN) hErrSmall
    have hhalf : T2.M_conj_t2 / 2 ≤ T2.M_conj_t2 := by
      rw [rat_div_eq_mul_one_div, Rat.mul_comm]
      have h := Rat.mul_le_mul_of_nonneg_right
        (show (1 / 2 : Rat) ≤ 1 from rat_fle_i 1 2 1 (by decide) (by decide)) hMconj0
      rwa [Rat.one_mul] at h
    have h2M : T2.M_conj_t2 ≤ 2 * T2.M_conj_t2 := by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) hMconj0
      rwa [Rat.one_mul] at h
    rw [rat_abs_le_iff] at hrgAbs ⊢
    refine ⟨Rat.le_trans (rat_neg_le_neg h2M) (Rat.le_trans hrgAbs.1 hH2Lo), ?_⟩
    have hsum := rat_add_le_add hrgAbs.2 (Rat.le_trans h1 hhalf)
    have hdbl : T2.M_conj_t2 + T2.M_conj_t2 = 2 * T2.M_conj_t2 := by
      conv => lhs; lhs; rw [← Rat.one_mul T2.M_conj_t2]
      conv => lhs; rhs; rw [← Rat.one_mul T2.M_conj_t2]
      rw [← Rat.add_mul, show (1 : Rat) + 1 = 2 from rat_nadd 1 1 2 rfl]
    exact Rat.le_trans hH2Ub (hdbl ▸ hsum)
  fsteps_straight
  refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
  · have hjLt : jF.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
    have hjp : jF.toNat < P.p := Nat.lt_of_lt_of_le (hg1Eq ▸ hjLt) hg1LeP
    let kF : Fin P.p := ⟨jF.toNat, hjp⟩
    have hk0 : P.g0 gF ≤ kF.val := hg0Eq ▸ hjGe
    have hk1 : kF.val < P.g1 gF := hg1Eq ▸ hjLt
    fsteps_straight
    refine wp_join0 (fun _ => False) (fun _ _ hF => False.elim hF) fun _ _ => ?_
    fsteps_straight
    refine wp_grp_ld_prob 3 ps.pX hfL rfl (by decide) rfl ?_
    fsteps_straight
    refine t2_iv_dot_and_norm_grp_wp T2 hDotNorm rfl hPresL hfL hVal hjp hthetaL hThetaBd
      fun out0' m0' hPres0' hf0' hsF ha2F ha2NN hS hX => ?_
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine t2_iv_norm_enclose_grp_wp T2 hEncPair hjp rfl hPres0' hf0'
      (fun i => (hThetaBd i).2) hCtx hsF ha2F ha2NN hS hX
      fun out1 m1 hPres1 hf1 hloF hhiF hloLe hhiGe hWidth => ?_
    clear hfL
    fsteps_straight
    refine wp_jnz_t rfl ?_
    fsteps_straight
    refine wp_join_same (ts := [f64])
      (fun (uj, ()) => f64IsFinite uj = true ∧ f64ValRat uj = u kF)
      (fun _ (uj, ()) ⟨hujF, hujV⟩ => ?_)
      (fun Juj hJuj => ?_)
    · dsimp only [Blocks.get]
      have hWSub := t2_w_sub_step T2 (t2_xtVec_abs_le T2 (fun i => (hThetaBd i).2) kF)
        hloLe hhiGe hWidth hujV (huAbsAll kF hk0 hk1)
      fsteps_straight
      refine wp_grp_ld_out_f64 4 out1.tmp_lo hf1 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (out1.tmp_lo, uj, ())) rfl
        (hSubLo (out1.tmp_lo, uj, ()) m1 _ X ⟨hloF, hujF, hWSub.2.1,
          fun wLo hwLoF hwLoLo hwLoLe => ?_⟩)
      fsteps_straight
      refine wp_grp_ld_out_f64 5 out1.tmp_hi hf1 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (out1.tmp_hi, uj, ())) rfl
        (hSubHi (out1.tmp_hi, uj, ()) m1 _ X ⟨hhiF, hujF, hWSub.2.2.1,
          fun wHi hwHiF hwHiGe hwHiUb => ?_⟩)
      obtain ⟨hwLoBr, hwHiBr, hwWidth⟩ := hWSub.2.2.2 wLo wHi hwLoLo hwLoLe hwHiGe hwHiUb
      fsteps_straight
      refine t2_coord_conj_gen_grp_wp T2 hCoord rfl hf1 hVal hjp hwLoF hwHiF
        (P.xtVec θ kF - u kF) hWSub.1 hwLoBr hwHiBr hwWidth
        fun cj hcjF hcjSnd hcjLo hcjUb => ?_
      have hAcc := t2_conj_acc_step T2 (j := kF) (w := P.xtVec θ kF - u kF)
        hWSub.1 hH2Abs hcjLo hcjUb
      fsteps_straight
      fguard => _ hcjNF
      · fsteps_straight
        refine head_wp_call (vs := (h2Hi, cj, ())) rfl
          (hAddHi (h2Hi, cj, ()) m1 _ X ⟨hh2F, hcjF, hAcc.1,
            fun h2Hi' hh2F' hAddGe hAddLe => ?_⟩)
        obtain ⟨hH2Lo', hH2Ub'⟩ := hAcc.2 h2Hi' hAddGe hAddLe
        fsteps_straight
        have hjBnd : jF.toNat < bwenMaxDim := Nat.lt_of_lt_of_le hjp hpM
        have hj1 : (jF + 1).toNat = jF.toNat + 1 :=
          bv64_add1_toNat jF (Nat.lt_trans (Nat.add_lt_add_right hjBnd 1) (by decide))
        have hdec : g1.toNat - (jF + 1).toNat < g1.toNat - jF.toNat := by
          rw [hj1]; exact Nat.sub_succ_lt_self g1.toNat jF.toNat hjLt
        refine ih12 (jF + 1, h2Hi', ()) m1 hdec ?_
        have hstep := rangeSum_step hjGe hjp (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k))
        have hsub : ((jF.toNat + 1 - g0.toNat : Nat) : Rat) =
            ((jF.toNat - g0.toNat : Nat) : Rat) + 1 := by
          rw [Nat.sub_add_comm hjGe, Rat.natCast_add]; rfl
        refine ⟨hj1 ▸ Nat.le_trans hjGe (Nat.le_succ _), hj1 ▸ hjLt, hh2F', out1, hPres1, hf1,
          ?_, ?_, ?_⟩
        · rw [hj1]
          exact coord_sum_step (v := fun k => P.xtVec θ k - u k) hjGe hjp
            (fun _ => hSndInv) (fun z hloZ hhiZ =>
              hcjSnd (P.xtVec θ kF - u kF) z hwLoBr hwHiBr hloZ hhiZ)
            (fun _ => ⟨hh2F, hcjF, hAddGe⟩) hh2F'
        · rw [hj1, hstep]
          exact Rat.le_trans (rat_add_le_add hH2Lo hcjLo) hH2Lo'
        · rw [hj1, hstep, hsub, Rat.add_mul, Rat.one_mul]
          have hsum := rat_add_le_add hH2Ub (Rat.le_refl (a := T2.toBwen.conjCoord kF
            (P.xtVec θ kF - u kF) + (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)))
          have hre : (rangeSum g0.toNat jF.toNat (fun k =>
                T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
                ((jF.toNat - g0.toNat : Nat) : Rat) *
                  (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) +
              (T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF) +
                (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) =
              (rangeSum g0.toNat jF.toNat (fun k =>
                T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
                T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF)) +
              (((jF.toNat - g0.toNat : Nat) : Rat) *
                (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
                (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) := by
            have aux : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
              rw [Rat.add_assoc a b, Rat.add_left_comm b c d, ← Rat.add_assoc a c]
            exact aux _ _ _ _
          have hadd := rat_add_le_r (T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF) +
            (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) hH2Ub
          rw [hre] at hadd
          have hUb' : f64ValRat h2Hi' ≤ f64ValRat h2Hi +
              (T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF) +
                (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) := by
            rwa [Rat.add_assoc (f64ValRat h2Hi), Rat.add_assoc (f64ValRat h2Hi),
              Rat.add_assoc (f64ValRat h2Hi),
              Rat.add_assoc (T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF)),
              Rat.add_assoc (T2.toBwen.conjCoord kF (P.xtVec θ kF - u kF))] at hH2Ub'
          exact Rat.le_trans hUb' hadd
      · exact False.elim (not_iv_is_finite_false hcjF hcjNF)
    · fsteps_straight
      refine wp_jnz_split (fun hUB => ?_) (fun hUB => ?_)
      · fsteps_straight
        have hjb : jF.toNat < betaWs.length := hbetaLen.symm ▸ hjp
        refine wp_grp_ld_beta jF hbetaNe hf1 rfl hjb ?_
        fsteps_straight
        rename_i r hRel
        have hTrue := huTrue hUB
        rw [getElem_eq_getD betaWs 0#64 hjb rfl] at hRel
        have hrEq := floatResultRel_eq_pack_of_res_not_nan hRel
          (fmul_nearestOrOverflow hTrue.2.1 (hBetaFin kF)).1
        have hk := hTrue.2.2.2.2.2.2 kF hk0 hk1
        exact hJuj (r, ()) (hrEq.symm ▸ ⟨hk.1, hk.2.1.symm⟩)
      · fsteps_straight
        have hFalse := huFalse hUB
        exact hJuj (0#64, ()) ⟨f64IsFinite_zero, by
          rw [f64ValRat_zero, (hFalse.2 kF hk0 hk1).1]⟩
  · -- Exit Loop 12 (`jF = g1`)
    fsteps_straight
    have hjEq : jF.toNat = g1.toNat := eq_of_le_of_not_lt hjLe hGeB
    rw [hg0Eq, hjEq, hg1Eq] at hSndInv hH2Lo hH2Ub
    rcases hSndInv with ⟨cVec, hcBd, hcSum⟩
    have hBlkSnd : P.BlockConjBound gF (P.xtVec θ) (f64ValRat h2Hi) :=
      t2_sgl_infconv_blockConj P gF (P.xtVec θ) u cVec hKindSgl huNorm
        (fun k h0 h1 => hcBd k (hg0Eq.symm ▸ h0) (hg1Eq.symm ▸ h1)) hcSum
    have hH2AbsExit : (f64ValRat h2Hi).abs ≤
        3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
      have hrgAbs : (rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k))).abs ≤
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) := by
        unfold rangeSum
        have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
          if P.g0 gF ≤ k.val ∧
            k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0)
        unfold l1Norm at ha
        have hb : finSum (fun k : Fin P.p =>
            (if P.g0 gF ≤ k.val ∧
              k.val < P.g1 gF then T2.toBwen.conjCoord k (P.xtVec θ k - u k) else 0).abs) ≤
            rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => T2.M_conj_t2 / (P.p : Rat)) := by
          unfold rangeSum; refine finSum_le fun k => ?_
          by_cases hrg : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
          · simp only [hrg, and_self, ↓reduceIte]; exact hOneCoordUb k hrg.1 hrg.2
          · simp only [hrg, ↓reduceIte, show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl
        rw [rangeSum_const (Nat.le_of_lt hg0Lt1) hg1LeP] at hb
        exact Rat.le_trans ha hb
      have herrDiv : T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 ≤
          T2.M_conj_t2 / (2 * (P.p : Rat)) := by
        rw [rat_le_div_iff (rat_mul_pos (by decide : (0 : Rat) < 2) hpPos),
          Rat.mul_comm _ (2 * (P.p : Rat)), Rat.mul_assoc 2 (P.p : Rat)]
        have h := Rat.mul_le_mul_of_nonneg_left hErrSmall (by decide : (0 : Rat) ≤ 2)
        rwa [rat_mul_div_cancel_left (by decide : (2 : Rat) ≠ 0)] at h
      have h1 := Rat.mul_le_mul_of_nonneg_left herrDiv
        (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
      have h2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) ≤
          3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
        have hterm1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) =
            (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
          rw [rat_mul_div_assoc, rat_div_mul_assoc]
        have hpNe : (P.p : Rat) ≠ 0 := fun h0 => Rat.lt_irrefl (h0 ▸ hpPos)
        have hterm2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (2 * (P.p : Rat))) =
            (1 / 2 : Rat) * ((((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2) := by
          rw [← hterm1, rat_div_two_mul T2.M_conj_t2 (P.p : Rat) hpNe,
            ← Rat.mul_assoc, Rat.mul_comm _ (1 / 2 : Rat), Rat.mul_assoc]
        have h32 : (1 : Rat) + 1 / 2 = 3 / 2 := by
          have h' := rat_f_add 1 1 1 2 3 2 (by decide) (by decide) (by decide) rfl
          rwa [show ((1 : Nat) : Rat) = 1 from rfl, rat_div_one] at h'
        rw [hterm1, hterm2]
        conv => lhs; lhs; rw [← Rat.one_mul ((((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) *
          T2.M_conj_t2)]
        rw [← Rat.add_mul, h32, ← Rat.mul_assoc (3 / 2 : Rat)]
        have hnn := Rat.mul_nonneg
          (rat_div_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) hpPos) hMconj0
        rw [Rat.mul_assoc (3 / 2 : Rat), Rat.mul_assoc 3]
        exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 3 2 3 (by decide) (by decide)) hnn
      have hnnSz := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) herrNN
      have htermLe : ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.M_conj_t2 / (P.p : Rat)) ≤
          3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 :=
        Rat.le_trans (rat_le_of_add_nonneg (Rat.le_trans hnnSz h1)) h2
      rw [rat_abs_le_iff] at hrgAbs ⊢
      exact ⟨Rat.le_trans (rat_neg_le_neg htermLe) (Rat.le_trans hrgAbs.1 hH2Lo),
        Rat.le_trans hH2Ub (Rat.le_trans (rat_add_le_add hrgAbs.2 h1) h2)⟩
    refine hQBox.unbox h2Hi outL ml hPresL hfL hh2F hBlkSnd hH2AbsExit ?_
    cases useBetaDir
    · obtain ⟨hs0, hu0⟩ := huFalse rfl
      have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          T2.toBwen.conjCoord k (P.xtVec θ k - u k)) =
            rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - 0)) :=
        rangeSum_congr fun k h0 h1 => by rw [(hu0 k h0 h1).1]
      rw [hcongr] at hH2Ub
      exact t2_sgl_inactive_zero_gap T2 gF hKindSgl hgwPos hs0 (fun k h0 h1 =>
        (hu0 k h0 h1).2) hH2Ub
    · obtain ⟨hsPos, _, hscL, _, hScSqLo, hScSqUb, huAct⟩ := huTrue rfl
      have hscPos : 0 < f64ValRat scaleJ := rat_lt_of_lt_of_le (pow2Z_pos (-250)) hscL
      exact t2_sgl_act_final_gap T2 gF hKindSgl hgwPos hsPos hBoxFeas hβNear hscPos hScSqLo
        hScSqUb (fun k h0 h1 => (huAct k h0 h1).2.2.2) hH2Ub

#assert_std3 t2_case5a_sgl_wp
#assert_std3 t2_case5_loop12_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveWp
