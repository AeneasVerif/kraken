/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualHalfCoordComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupCommon`: Shared Tier-2 `bwen_group_conj_hi` Helpers & Case 1

Provides the shared framing wrappers (`t2_iv_dot_and_norm_grp_wp`, `t2_iv_norm_enclose_grp_wp`,
`t2_coord_conj_gen_grp_wp`), shared KKT perturbation & rounding lemmas (`t2_w_sub_step`,
`t2_conj_acc_step`, `t2_coord_kkt_perturb`, `t2_optConjCoord_le_softSq_div_two_rho`,
`t2_v_err_le_ident`, `t2_vmid_err`), and Case 1 (`t2_case1_bwen_comp_wp`, `<= std3`, zero
`maxHeartbeats` overrides), reused by `Tier2GroupElitComp` and `Tier2GroupSglComp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open Float.Model

/-! ## 0. Local Private Arithmetic & Memory Micro-Lemmas -/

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

private theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := rat_add_le_r a h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1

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

private theorem rat_div_one (a : Rat) : a / 1 = a := by
  have h1 : (1 : Rat)⁻¹ = 1 := by
    have h := Rat.mul_inv_cancel (1 : Rat) (by decide); rwa [Rat.one_mul] at h
  rw [Rat.div_def, h1, Rat.mul_one]

private theorem rat_add_sub_cancel_left (a b : Rat) : (a + b) - a = b := by
  rw [Rat.add_comm, Rat.add_sub_cancel]

private theorem rat_sub_sub_eq_sub_add (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]

private theorem rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

private theorem rat_sub_neg_eq_add (a b : Rat) : a - (-b) = a + b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg]

private theorem rat_mul_div_assoc (a b c : Rat) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_div_mul_assoc (a b c : Rat) : (a / b) * c = (a * c) / b := by
  rw [Rat.div_def, Rat.div_def, rat_mul_right_comm]

private theorem rat_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : a * (b / a) = b := by
  rw [Rat.div_def, rat_mul_left_comm, Rat.mul_inv_cancel a ha, Rat.mul_one]

private theorem rat_mul_div_cancel_right {a : Rat} (ha : a ≠ 0) (b : Rat) : (b * a) / a = b := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one]

private theorem rat_mul_div_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : (a * b) / a = b := by
  rw [Rat.mul_comm a b, rat_mul_div_cancel_right ha]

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

private theorem rat_add_self (a : Rat) : a + a = 2 * a := by
  have h : (1 : Rat) * a + 1 * a = (1 + 1) * a := (Rat.add_mul 1 1 a).symm
  rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at h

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

private theorem rat_f_mul_i (a b c p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) * (OfNat.ofNat c : Rat) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  have hn : (((a * c * q : Nat) : Rat)) = ((p * b : Nat) : Rat) :=
    congrArg (fun k : Nat => (k : Rat)) h
  simp only [Rat.natCast_mul] at hn
  change (OfNat.ofNat a : Rat) * (OfNat.ofNat c : Rat) * (OfNat.ofNat q : Rat) =
    (OfNat.ofNat p : Rat) * (OfNat.ofNat b : Rat) at hn
  have h1 := congrArg (· * (OfNat.ofNat b : Rat)⁻¹ * (OfNat.ofNat q : Rat)⁻¹) hn
  rw [rat_mul_right_comm _ (OfNat.ofNat q : Rat) (OfNat.ofNat b : Rat)⁻¹,
    Rat.mul_assoc _ (OfNat.ofNat q : Rat) (OfNat.ofNat q : Rat)⁻¹,
    Rat.mul_inv_cancel _ hq, Rat.mul_one,
    Rat.mul_assoc (OfNat.ofNat p : Rat), Rat.mul_inv_cancel _ hb, Rat.mul_one] at h1
  rw [rat_div_mul_assoc, Rat.div_def, Rat.div_def]; exact h1

private theorem rat_i_mul_f (c a b p q : Nat)
    (hb : (OfNat.ofNat b : Rat) ≠ 0) (hq : (OfNat.ofNat q : Rat) ≠ 0) (h : a * c * q = p * b) :
    (OfNat.ofNat c : Rat) * ((OfNat.ofNat a : Rat) / (OfNat.ofNat b : Rat)) =
      (OfNat.ofNat p : Rat) / (OfNat.ofNat q : Rat) := by
  rw [Rat.mul_comm]; exact rat_f_mul_i a b c p q hb hq h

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

private theorem pow2Z_mul_pow2_nat (k m : Nat) (e c : Int) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) :
    (OfNat.ofNat m : Rat) * pow2Z e = pow2Z c := by
  rw [← hc, pow2Z_add, pow2Z_nat_eq k, ← hm]; rfl

private theorem pow2Z_inv_pow2_nat (k m : Nat) (e : Int) (hk : 0 < k) (hm : m = 2 ^ k)
    (he : -(k : Int) = e) :
    (1 : Rat) / (OfNat.ofNat m : Rat) = pow2Z e := by
  rw [← he, pow2Z_neg_nat_eq k hk, ← hm]; rfl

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

private theorem pow2Z_mul_const_le {x : Rat} {e c : Int} (k m : Nat) (hm : m = 2 ^ k)
    (hc : (k : Int) + e = c) (hx : x ≤ pow2Z e) :
    (OfNat.ofNat m : Rat) * x ≤ pow2Z c := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (Rat.natCast_nonneg (a := m))
  change (OfNat.ofNat m : Rat) * x ≤ (OfNat.ofNat m : Rat) * pow2Z e at h
  rwa [pow2Z_mul_pow2_nat k m e c hm hc] at h

private theorem sep3_assoc {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (P ⋆ (Q ⋆ R)) m := fperm% h

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem wp_st_cell64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a v0 : BitVec 64) {R : Mem 64 → Prop} {v : Arg Val f64} {pa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : (cell64 a v0 ⋆ R) m) (ha : pa.val = a)
    (hk : ∀ m', (cell64 a v.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v pa cont) m :=
  let ⟨hok, hst⟩ := store_cell (t := f64) v.val (by decide) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_cell64_pair {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 v10 v20 : BitVec 64} {R : Mem 64 → Prop}
    {v1 v2 : Arg Val f64} {pa1 pa2 : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (cell64 a1 v10 ⋆ cell64 a2 v20 ⋆ R) m) (ha1 : pa1.val = a1) (ha2 : pa2.val = a2)
    (hk : ∀ m', (cell64 a1 v1.val ⋆ cell64 a2 v2.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v1 pa1 (.store (t := f64) v2 pa2 cont)) m :=
  wp_st_cell64 a1 v10 (sep3_assoc hm) ha1 fun _ hm1 =>
    wp_st_cell64 a2 v20 (fperm% hm1 : (cell64 a2 v20 ⋆ (cell64 a1 v1.val ⋆ R)) _) ha2 fun _ hm2 =>
      hk _ (fperm% hm2)

/-! ## 1. Unconditional `iv_norm_enclose_pair` Tier-2 Spec, Context & Framing Helpers -/

/-- Unconditional `return true` completeness contract for `iv_norm_enclose_pair` when
`a20 + etaN ≤ 2^800` (`<= std3`). -/
@[expose] public def ivNormEnclosePairT2CompSpec : Spec [f64, f64, f64, i64, i64] [.bool] :=
  fun (inv1mcHi, ctHi, etaN, loPtr, hiPtr, ()) m Q _ =>
    ∃ (s0 a20 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 loPtr s0 ⋆ cell64 hiPtr a20 ⋆ R) m ∧
      f64IsFinite s0 = true ∧ (f64ValRat s0).abs ≤ pow2Z 880 ∧
      f64IsFinite a20 = true ∧ 0 ≤ f64ValRat a20 ∧
      f64IsFinite inv1mcHi = true ∧ 0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ 2 ∧
      f64IsFinite ctHi = true ∧ 0 ≤ f64ValRat ctHi ∧ f64ValRat ctHi ≤ pow2Z 450 ∧
      f64IsFinite etaN = true ∧ 0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ pow2Z 450 ∧
      f64ValRat a20 + f64ValRat etaN ≤ pow2Z 800 ∧
      ∀ (lo' hi' : BitVec 64) (m' : Mem 64),
        (cell64 loPtr lo' ⋆ cell64 hiPtr hi' ⋆ R) m' →
        f64IsFinite lo' = true → f64IsFinite hi' = true →
        (∃ errHi ca : BitVec 64,
          f64IsFinite errHi = true ∧ f64IsFinite ca = true ∧ 0 ≤ f64ValRat ca ∧
          f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (f64ValRat ca) ∧
          f64ValRat ctHi * f64ValRat ca + f64ValRat etaN ≤ f64ValRat errHi ∧
          f64ValRat lo' ≤ f64ValRat s0 - f64ValRat errHi ∧
          f64ValRat s0 + f64ValRat errHi ≤ f64ValRat hi') →
        (∀ Ca : Rat, 0 ≤ Ca →
          f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca →
          let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
          errBd ≤ pow2Z 880 →
          f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64 ≤
            f64ValRat lo' ∧
          f64ValRat hi' ≤ f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) +
            4 * eta64) →
        Q (true, ()) m'

/-- `iv_norm_enclose_pair` satisfies `ivNormEnclosePairT2CompSpec` (unconditionally returns `true`,
`<= std3`, zero `maxHeartbeats` overrides). -/
public theorem iv_norm_enclose_pair_t2_comp_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoCompSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiCompSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiCompSpec) :
    ∀ xs m Q X, ivNormEnclosePairT2CompSpec xs m Q X →
      Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨s0, a20, R, hm, hs0F, hs0Abs, ha20F, ha20NN, hinvF, hinvNN, hinvLe2,
      hctF, hctNN, hctBd, hetaF, hetaNN, hetaBd, ha2Eta800, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  have ha2Eta880 : f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 :=
    Rat.le_trans ha2Eta800 (pow2Z_le_of_le (by decide))
  fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (a := loPtr) (v := s0) (sep3_assoc hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (a := hiPtr) (v := a20)
    (fperm% hm : (cell64 hiPtr a20 ⋆ (cell64 loPtr s0 ⋆ R)) _)) ?_; fsteps_straight
  refine head_wp_call (vs := (a20, inv1mcHi, ctHi, etaN, ())) rfl
    (hNormErr (a20, inv1mcHi, ctHi, etaN, ()) mem _ X
      ⟨ha20F, ha20NN, hinvF, hinvNN, hinvLe2, hctF, hctNN, hctBd,
        hetaF, hetaNN, hetaBd, ha2Eta880, fun errHi herrF hErrSound hErrUb => ?_⟩)
  obtain ⟨ca, hcaF, hcaNN, hcaSq, herrGe⟩ := hErrSound
  have herrNN : 0 ≤ f64ValRat errHi :=
    Rat.le_trans (Rat.add_nonneg (Rat.mul_nonneg hctNN hcaNN) hetaNN) herrGe
  have herr900 : (f64ValRat errHi).abs ≤ pow2Z 900 := by
    have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq (pow2Z 401) := by
      have hm1 := rat_mul_le_mul_nn hinvNN (Rat.add_nonneg ha20NN hetaNN) hinvLe2 ha2Eta800
      rw [← pow2Z_add_one 800] at hm1
      have h2 : ratSq (pow2Z 401) = pow2Z 802 := by unfold ratSq; rw [← pow2Z_add]; rfl
      rw [h2]; exact Rat.le_trans hm1 (pow2Z_le_of_le (by decide))
    have hUb := hErrUb (pow2Z 401) (Rat.le_of_lt (pow2Z_pos 401)) hCaSq
    have ht1 : 2 * f64ValRat ctHi * pow2Z 401 ≤ pow2Z 852 := by
      have h1 := pow2Z_mul_le_z (c := 851) hctNN (Rat.le_of_lt (pow2Z_pos 401)) hctBd Rat.le_refl
        (by decide)
      have h2 := pow2Z_mul_const_le (c := 852) 1 2 rfl rfl h1
      rwa [← Rat.mul_assoc] at h2
    have ht2 : 2 * f64ValRat etaN ≤ pow2Z 852 :=
      Rat.le_trans (pow2Z_mul_const_le (c := 451) 1 2 rfl rfl hetaBd) (pow2Z_le_of_le (by decide))
    have ht3 : 16 * f64ValRat ctHi * pow2Z (-537) ≤ pow2Z 852 := by
      have h1 := pow2Z_mul_le_z (c := -87) hctNN (Rat.le_of_lt (pow2Z_pos (-537))) hctBd
        Rat.le_refl (by decide)
      have h2 := pow2Z_mul_const_le (c := -83) 4 16 rfl rfl h1
      rw [← Rat.mul_assoc] at h2
      exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
    have ht4 : 16 * eta64 ≤ pow2Z 852 := by
      unfold eta64; rw [pow2Z_mul_pow2_nat 4 16 (-1075) (-1071) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    rw [rat_abs_of_nn herrNN]
    exact Rat.le_trans hUb
      (Rat.le_trans (pow2Z_sum4_le (e2 := 854) rfl ht1 ht2 ht3 ht4) (pow2Z_le_of_le (by decide)))
  have hs0900 : (f64ValRat s0).abs ≤ pow2Z 900 :=
    Rat.le_trans hs0Abs (pow2Z_le_of_le (by decide))
  have hsubAbs : (f64ValRat s0 - f64ValRat errHi).abs ≤ pow2Z 950 := by
    have h1 := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
    rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
    exact Rat.le_trans h1
      (Rat.le_trans (pow2Z_sum2_le (c := 901) rfl hs0900 herr900) (pow2Z_le_of_le (by decide)))
  have haddAbs : (f64ValRat s0 + f64ValRat errHi).abs ≤ pow2Z 950 :=
    Rat.le_trans (rat_abs_add_le (f64ValRat s0) (f64ValRat errHi))
      (Rat.le_trans (pow2Z_sum2_le (c := 901) rfl hs0900 herr900) (pow2Z_le_of_le (by decide)))
  fsteps_straight
  refine head_wp_call (vs := (s0, errHi, ())) rfl
    (hSubLo (s0, errHi, ()) mem _ X ⟨hs0F, herrF, hsubAbs, fun vLo hvLoF hvLoGe hvLoLe => ?_⟩)
  fsteps_straight
  refine head_wp_call (vs := (s0, errHi, ())) rfl
    (hAddHi (s0, errHi, ()) mem _ X ⟨hs0F, herrF, haddAbs, fun vHi hvHiF hvHiGe hvHiLe => ?_⟩)
  fsteps_straight
  fguard => _ hvLoNF
  · fsteps_straight
    fguard => _ hvHiNF
    · fsteps_straight
      refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
      refine hQ vLo vHi _ hm2 hvLoF hvHiF
        ⟨errHi, ca, herrF, hcaF, hcaNN, hcaSq, herrGe, hvLoLe, hvHiGe⟩
        fun Ca hCaNN hCaSq _ => ?_
      have hUb := hErrUb Ca hCaNN hCaSq
      have h4uNN : 0 ≤ 4 * u64 := Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)
      have hsubAbsLe : (f64ValRat s0 - f64ValRat errHi).abs ≤
          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
        have htri := rat_abs_add_le (f64ValRat s0) (-f64ValRat errHi)
        rw [rat_abs_neg, rat_abs_of_nn herrNN, ← Rat.sub_eq_add_neg] at htri
        exact Rat.le_trans htri (rat_add_le_l _ hUb)
      have haddAbsLe : (f64ValRat s0 + f64ValRat errHi).abs ≤
          (f64ValRat s0).abs + (2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
            16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64) := by
        have htri := rat_abs_add_le (f64ValRat s0) (f64ValRat errHi)
        rw [rat_abs_of_nn herrNN] at htri
        exact Rat.le_trans htri (rat_add_le_l _ hUb)
      exact ⟨Rat.le_trans (rat_sub_le_r (4 * eta64)
          (rat_sub_le_sub (rat_sub_le_l (f64ValRat s0) hUb)
            (Rat.mul_le_mul_of_nonneg_left hsubAbsLe h4uNN))) hvLoGe,
        Rat.le_trans hvHiLe (rat_add_le_r (4 * eta64)
          (rat_add_le_add (rat_add_le_l (f64ValRat s0) hUb)
            (Rat.mul_le_mul_of_nonneg_left haddAbsLe h4uNN)))⟩
    · exact False.elim (((f64IsFinite_iff_expMask vHi).mp hvHiF) hvHiNF)
  · exact False.elim (((f64IsFinite_iff_expMask vLo).mp hvLoF) hvLoNF)

#assert_std3 iv_norm_enclose_pair_t2_comp_wp

public structure T2NormCtx {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (θ : RVec P.n) (tauHi etaN inv1mcHi ctHi : BitVec 64) where
  htauNN : 0 ≤ f64ValRat tauHi
  htauSqUb : ratSq (f64ValRat tauHi) ≤
    2 * (P.n : Rat) * ratSq T2.boxReg.M_rHat + 300 * (P.n : Rat) * eta64
  hinvF : f64IsFinite inv1mcHi = true
  hinvNN : 0 ≤ f64ValRat inv1mcHi
  hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2
  hetaF : f64IsFinite etaN = true
  hetaNN : 0 ≤ f64ValRat etaN
  hetaUb : f64ValRat etaN ≤ 14 * (P.n : Rat) * eta64
  heta450 : f64ValRat etaN ≤ pow2Z 450
  hctF : f64IsFinite ctHi = true
  hctNN : 0 ≤ f64ValRat ctHi
  hctUb : f64ValRat ctHi ≤ 2 * (P.n : Rat) * u64 * f64ValRat tauHi + 4 * eta64
  hct450 : f64ValRat ctHi ≤ pow2Z 450
  hNorm : NormDotCtx P.n θ inv1mcHi ctHi etaN

public theorem bwenCertOutMem_split_tmp_t2 (outPtr : BitVec 64) (s : BwenCertOutStruct) :
    BwenCertOutMem outPtr s =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi ⋆
        BwenCertOutRest outPtr s) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords BwenCertOutRest
  have h1 := array64_split_at outPtr
    [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi, s.tmp_lo, s.tmp_hi,
     s.certified, s.screenedCount, s.errCode] 4 (by simp)
  have h2 := array64_split_add outPtr
    [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode] 4 2 (by simp)
  rw [h1]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    array64 (outPtr + BitVec.ofNat 64 (8 * 4))
      [s.tmp_lo, s.tmp_hi, s.certified, s.screenedCount, s.errCode]) = _
  rw [h2]
  change (array64 outPtr [s.D_lo, s.P_hi, s.gap_hi, s.rad_hi] ⋆
    (array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] ⋆
     array64 (outPtr + 48#64) [s.certified, s.screenedCount, s.errCode])) = _
  have hpair : array64 (outPtr + 32#64) [s.tmp_lo, s.tmp_hi] =
      (cell64 (outPtr + 32#64) s.tmp_lo ⋆ cell64 (outPtr + 40#64) s.tmp_hi) := by
    simp only [array64, sep_emp, BitVec.add_assoc]; rfl
  rw [hpair]; sep_perm

public theorem bwenCertOutMem_join_tmp_t2 (outPtr : BitVec 64) (s : BwenCertOutStruct)
    (lo' hi' : BitVec 64) :
    (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆ BwenCertOutRest outPtr s) =
      BwenCertOutMem outPtr { s with tmp_lo := lo', tmp_hi := hi' } :=
  (bwenCertOutMem_split_tmp_t2 outPtr { s with tmp_lo := lo', tmp_hi := hi' }).symm

public theorem probMem_col_slice_t2 {probPtr j : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbMem probPtr ps pb ⋆ R) m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; exact hxL ▸ h1
  have haddr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hjnLe : j.toNat * P.n ≤ 1048576 * 1048576 :=
      Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hj) hpM) hnM
    have hjn64 : j.toNat * P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hjnLe (by decide)
    have hjn8 : j.toNat * P.n * 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hjnLe) (by decide)
    have h8jn : 8 * (j.toNat * P.n) < 2 ^ 64 := by rwa [Nat.mul_comm]
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn64, Nat.mod_eq_of_lt hjn8,
      Nat.mod_eq_of_lt h8jn, Nat.mul_comm 8]
  rw [haddr]; unfold ProbMem at hm
  rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
  refine ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n)))
      (pb.xWs.drop (j.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R, sep_cast hm (by sep_perm)⟩

public theorem dot_col_eq_xtVec_t2 {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs : List (BitVec 64)} (hVal : ValidatedProb ps pb P) (j : Nat) (hj : j < P.p) :
    let aVec : RVec ps.n.toNat := fun i =>
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD i.val 0#64)
    let bVec : RVec ps.n.toNat := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
    dot aVec bVec = P.xtVec θ ⟨j, hj⟩ ∧
    normSq aVec = normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ∧
    finSum (fun i : Fin ps.n.toNat => (aVec i * bVec i).abs) =
      finSum (fun i : Fin P.n => (P.X i ⟨j, hj⟩ * θ i).abs) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfit : j * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; exact hxL ▸ h1
  have htakeLen : ((pb.xWs.drop (j * P.n)).take P.n).length = P.n := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)
  have hcol : ∀ (m : Nat) (hm : m < P.n),
      f64ValRat (((pb.xWs.drop (j * P.n)).take P.n).getD m 0#64) = P.X ⟨m, hm⟩ ⟨j, hj⟩ := by
    intro m hm
    have hmIdx : j * P.n + m < pb.xWs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (j * P.n)) hfit
    rw [getD_eq_getElem _ _ _ (htakeLen.symm ▸ hm), List.getElem_take, List.getElem_drop,
      getElem_eq_getD pb.xWs 0#64 hmIdx rfl]
    exact (hX ⟨m, hm⟩ ⟨j, hj⟩).2
  have hsumEq : ∀ (f1 : Fin ps.n.toNat → Rat) (f2 : Fin P.n → Rat),
      (∀ (m : Nat) (hm1 : m < ps.n.toNat) (hm2 : m < P.n), f1 ⟨m, hm1⟩ = f2 ⟨m, hm2⟩) →
      finSum f1 = finSum f2 := fun f1 f2 hf => by
    rw [finSum_eq_foldl_range f1 (fun k => if hk : k < ps.n.toNat then f1 ⟨k, hk⟩ else 0)
      (fun i => by simp [i.isLt]),
      finSum_eq_foldl_range f2 (fun k => if hk : k < P.n then f2 ⟨k, hk⟩ else 0)
      (fun i => by simp [i.isLt])]
    have hrange : List.range ps.n.toNat = List.range P.n := congrArg List.range hPn
    rw [hrange]
    have aux : ∀ m, m ≤ P.n →
        (List.range m).foldl (fun acc k => acc + if hk : k < ps.n.toNat then f1 ⟨k, hk⟩ else 0) 0 =
        (List.range m).foldl (fun acc k => acc + if hk : k < P.n then f2 ⟨k, hk⟩ else 0) 0 := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ih =>
        have hmLt : m < P.n := hm
        have hmLt' : m < ps.n.toNat := hPn.symm ▸ hmLt
        rw [List.range_succ, List.foldl_append, List.foldl_append,
          ih (Nat.le_trans (Nat.le_succ m) hm)]
        simp only [List.foldl_cons, List.foldl_nil, hmLt, hmLt', ↓reduceDIte, hf m hmLt' hmLt]
    exact aux P.n (Nat.le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · unfold dot UnifiedProb.xtVec UnifiedProb.col
    exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]
  · unfold normSq
    exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]
  · exact hsumEq _ _ fun m _ hm2 => by dsimp only; rw [hcol m hm2]

/-- Completeness wrapper for `iv_dot_and_norm_f64` inside `bwen_group_conj_hi`: unconditionally
returns `true`! -/
public theorem t2_iv_dot_and_norm_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64CompSpec)
    {probPtr betaPtr thetaPtr outPtr j : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64, outPtr + 40#64,
      ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hthetaL : thetaWs.length = P.n)
    (hThetaBd : ∀ i : Fin P.n,
      f64IsFinite (thetaWs.getD i.val 0#64) = true ∧
      (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hk : ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      let a : RVec P.n := fun i => P.X i ⟨j.toNat, hj⟩
      f64IsFinite out'.tmp_lo = true → f64IsFinite out'.tmp_hi = true → 0 ≤ f64ValRat out'.tmp_hi →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat out'.tmp_lo - P.xtVec θ ⟨j.toNat, hj⟩).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i => (a i * θ i).abs) + c_eta * eta64) →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat out'.tmp_hi - normSq a).abs ≤
          (ratPow (1 + u64) d - 1) * normSq a + c_eta * eta64) →
      wp Γ Q X (k (true, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_and_norm_f64" args k) m := by
  have hm := mem_of_grpFlat hf; have hPn : ps.n.toNat = P.n := hVal.1
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hn1 := P.hn.1; have hnM := P.hn.2
  have hfit : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hj
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; exact hxL ▸ h1
  have htakeLen : ((pb.xWs.drop (j.toNat * P.n)).take P.n).length = P.n := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hfit)
  have hMrH422 := regime_M_rHat_le_422 T2.boxReg
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z hnM
  have hMX100 : T2.R.M_X ≤ pow2Z 100 := T2.R.hNoOverflow.1
  have hMdv870 : (ps.n.toNat : Rat) * T2.R.M_X * T2.boxReg.M_rHat ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := pow2Z_mul_le_z (c := 120) Rat.natCast_nonneg T2.R.hMX hn20 hMX100 (by decide)
    have h2 := pow2Z_mul_le_z (c := 542) (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX)
      T2.boxReg.M_rHat_nonneg h1 hMrH422 (by decide)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
  have hMxx870 : (ps.n.toNat : Rat) * T2.R.M_X * T2.R.M_X ≤ pow2Z 870 := by
    rw [hPn]
    have h1 := pow2Z_mul_le_z (c := 120) Rat.natCast_nonneg T2.R.hMX hn20 hMX100 (by decide)
    have h2 := pow2Z_mul_le_z (c := 220) (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.hMX
      h1 hMX100 (by decide)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by decide))
  have hmDot : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp_t2] at hm; exact sep_cast hm (by sep_perm)
  refine head_wp_call hargs (hDotNorm (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n, outPtr + 32#64,
    outPtr + 40#64, ()) m _ X
    ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, thetaWs,
    outL.tmp_lo, outL.tmp_hi, _, T2.R.M_X, T2.boxReg.M_rHat, hmDot, ?_,
    htakeLen.trans hPn.symm, hthetaL.trans hPn.symm, hPn.symm ▸ hn1, hPn.symm ▸ hnM,
    T2.R.hMX, T2.boxReg.M_rHat_nonneg, hMdv870, hMxx870, ?_,
      fun s' a2' m' hm' hsF ha2F ha2NN hS hX => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_col_slice_t2 (R := (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)
        (sep_cast hmR (by sep_perm)) hVal hj,
      ⟨ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        BwenCertOutRest outPtr outL ⋆ R, sep_cast hmR (by sep_perm)⟩⟩
  · intro i
    have hiP : i.val < P.n := hPn ▸ i.isLt
    have hXval := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩
    have hiIdx : j.toNat * P.n + i.val < pb.xWs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiP (j.toNat * P.n)) hfit
    have hget : ((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64 =
        pb.xWs.getD (j.toNat * P.n + i.val) 0#64 := by
      rw [getD_eq_getElem _ _ _ (htakeLen.symm ▸ hiP), List.getElem_take, List.getElem_drop,
        getElem_eq_getD pb.xWs 0#64 hiIdx rfl]
    rw [hget, hXval.2]
    exact ⟨hXval.1, T2.R.hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩,
      (hThetaBd ⟨i.val, hiP⟩).1, (hThetaBd ⟨i.val, hiP⟩).2⟩
  · let out' : BwenCertOutStruct := { outL with tmp_lo := s', tmp_hi := a2' }
    have hmRe : (ProbMem probPtr ps pb ⋆
        (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
        BwenCertOutMem outPtr out' ⋆ R) m' := by
      rw [← bwenCertOutMem_join_tmp_t2 outPtr outL s' a2']; exact sep_cast hm' (by sep_perm)
    obtain ⟨hdotEq, hnsEq, habsEq⟩ := dot_col_eq_xtVec_t2 (thetaWs := thetaWs) hVal j.toNat hj
    rw [hdotEq, habsEq, hPn] at hS; rw [hnsEq, hPn] at hX
    exact hk out' m' hPres (grpFlat_of_mem hmRe) hsF ha2F ha2NN hS hX

/-- Completeness wrapper for `iv_norm_enclose_pair` inside `bwen_group_conj_hi`: unconditionally
returns `true` with `vLo ≤ (X^T θ)_j ≤ vHi` and `vHi - vLo ≤ 2 * T2.boxReg.δ_dual_v`! -/
public theorem t2_iv_norm_enclose_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hEncPair : Γ.Has "iv_norm_enclose_pair" ivNormEnclosePairT2CompSpec)
    {probPtr betaPtr thetaPtr outPtr tauHi etaN inv1mcHi ctHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {out0 outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {j : Nat} (hj : j < P.p)
    {args : Tup (Arg Val) [f64, f64, f64, i64, i64]}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hargs : vals args = (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64, ()))
    (hPres : OutPres out0 outL)
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hThetaBd : ∀ i : Fin P.n, (f64ValRat (thetaWs.getD i.val 0#64)).abs ≤ T2.boxReg.M_rHat)
    (hCtx : T2NormCtx T2 (fun i => f64ValRat (thetaWs.getD i.val 0#64)) tauHi etaN inv1mcHi ctHi)
    (hsF : f64IsFinite outL.tmp_lo = true) (ha2F : f64IsFinite outL.tmp_hi = true)
    (ha2NN : 0 ≤ f64ValRat outL.tmp_hi)
    (hS : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_lo - P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j, hj⟩).abs ≤
        (ratPow (1 + u64) d - 1) *
          finSum (fun i =>
            (P.X i ⟨j, hj⟩ * f64ValRat (thetaWs.getD i.val 0#64)).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat outL.tmp_hi - normSq (fun i => P.X i ⟨j, hj⟩)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => P.X i ⟨j, hj⟩) + c_eta * eta64)
    (hk : ∀ (out' : BwenCertOutStruct) (m' : Mem 64),
      OutPres out0 out' →
      GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs out' R m' →
      let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
      f64IsFinite out'.tmp_lo = true → f64IsFinite out'.tmp_hi = true →
      f64ValRat out'.tmp_lo ≤ P.xtVec θ ⟨j, hj⟩ →
      P.xtVec θ ⟨j, hj⟩ ≤ f64ValRat out'.tmp_hi →
      f64ValRat out'.tmp_hi - f64ValRat out'.tmp_lo ≤ 2 * T2.boxReg.δ_dual_v →
      wp Γ Q X (k (true, ())) m') :
    wp Γ Q X (Expr.call "iv_norm_enclose_pair" args k) m := by
  have hm := mem_of_grpFlat hf
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hFP0 := grpComp_fast_path_width T2.boxReg (j := ⟨j, hj⟩) (θ := θ)
    (s0 := outL.tmp_lo) (a20 := outL.tmp_hi) (inv1mcHi := inv1mcHi) (ctHi := ctHi)
    (etaN := etaN) (tauHi := tauHi) (lo' := 0#64) (hi' := 0#64) hThetaBd hCtx.htauNN hCtx.htauSqUb
    hCtx.hinvNN hCtx.hinv32 hCtx.hetaNN hCtx.hetaUb hCtx.hctNN hCtx.hctUb ha2NN hS hX
  have ha2Eta800 : f64ValRat outL.tmp_hi + f64ValRat etaN ≤ pow2Z 800 := by
    obtain ⟨d, c_eta, hd, hc, hXerr⟩ := hX
    have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
    have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
    have h1uNN : 0 ≤ 1 + u64 := Rat.add_nonneg (by decide) huNN
    have hpow2 : ratPow (1 + u64) d ≤ 2 := by
      have aux : ∀ k : Nat,
        (k : Rat) * u64 ≤ 1 / 4 → ratPow (1 + u64) k ≤ 1 + 2 * (k : Rat) * u64 := by
        intro k; induction k with
        | zero =>
          intro _; unfold ratPow
          rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
          exact Rat.le_refl
        | succ k ih =>
          intro hk
          have hk' : (k : Rat) * u64 ≤ 1 / 4 := Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_succ k)) huNN) hk
          have hm := Rat.mul_le_mul_of_nonneg_left (ih hk') h1uNN
          have hu2 : 2 * (k : Rat) * u64 * u64 ≤ u64 := by
            have h1 := Rat.mul_le_mul_of_nonneg_left hk' (by decide : (0 : Rat) ≤ 2)
            rw [rat_i_mul_f 2 1 4 1 2 (by decide) (by decide) rfl, ← Rat.mul_assoc] at h1
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 huNN
            have h3 := Rat.mul_le_mul_of_nonneg_right
              (rat_fle_i 1 2 1 (by decide) (by decide)) huNN
            rw [Rat.one_mul] at h3
            exact Rat.le_trans h2 h3
          have hstep : ratPow (1 + u64) (k + 1) = (1 + u64) * ratPow (1 + u64) k := rfl
          have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
          rw [Rat.add_mul 1 u64 (1 + 2 * (k : Rat) * u64), Rat.one_mul, Rat.mul_add u64 1,
            Rat.mul_one, Rat.mul_comm u64 (2 * (k : Rat) * u64), ← Rat.add_assoc,
            Rat.add_assoc (1 + 2 * (k : Rat) * u64)] at hm
          rw [hstep, hcast, Rat.mul_add 2, Rat.mul_one, Rat.add_mul (2 * (k : Rat)),
            ← Rat.add_assoc, ← rat_add_self u64]
          exact Rat.le_trans hm (rat_add_le_l _ (rat_add_le_l _ hu2))
      have hdu : (d : Rat) * u64 ≤ 1 / 4 := by
        have hd20 : (d : Rat) ≤ pow2Z 20 := Rat.le_trans (Rat.natCast_le_natCast.mpr hd) hn20
        have hm := pow2Z_mul_le_z (c := -33) Rat.natCast_nonneg huNN hd20 u64_le_pow2Z_z (by decide)
        rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
        exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
      have h2du := Rat.mul_le_mul_of_nonneg_left hdu (by decide : (0 : Rat) ≤ 2)
      rw [← Rat.mul_assoc, rat_i_mul_f 2 1 4 1 2 (by decide) (by decide) rfl] at h2du
      have h12 : (1 : Rat) + 1 / 2 ≤ 2 := by
        have h := rat_add_le_l (1 : Rat) (rat_fle_i 1 2 1 (by decide) (by decide))
        rwa [rat_nadd 1 1 2 rfl] at h
      exact Rat.le_trans (aux d hdu) (Rat.le_trans (rat_add_le_l 1 h2du) h12)
    have hns : normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ≤ pow2Z 220 := by
      have h1 : normSq (fun i : Fin P.n => P.X i ⟨j, hj⟩) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold normSq; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i ⟨j, hj⟩)
      have hsq : ratSq T2.R.M_X ≤ pow2Z 200 := by
        unfold ratSq
        exact pow2Z_mul_le_z (c := 200) T2.R.hMX T2.R.hMX T2.R.hNoOverflow.1 T2.R.hNoOverflow.1
          (by decide)
      exact Rat.le_trans h1
        (pow2Z_mul_le_z (c := 220) Rat.natCast_nonneg (ratSq_nonneg _) hn20 hsq (by decide))
    have hceta : c_eta * eta64 ≤ pow2Z 220 := by
      have hrpNN : 0 ≤ ratPow (1 + u64) d := by
        have aux : ∀ k, 0 ≤ ratPow (1 + u64) k := fun k => by
          induction k with
          | zero => unfold ratPow; decide
          | succ k ih => exact Rat.mul_nonneg h1uNN ih
        exact aux d
      have h1 : c_eta ≤ 2 * pow2Z 20 := by
        have hm := rat_mul_le_mul_nn (Rat.natCast_nonneg (a := P.n)) hrpNN hn20 hpow2
        rw [Rat.mul_comm (pow2Z 20) 2] at hm
        exact Rat.le_trans hc hm
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
      have h3 : 2 * pow2Z 20 * eta64 = pow2Z (-1054) := by
        unfold eta64; rw [← pow2Z_add_one 20, ← pow2Z_add]; rfl
      exact Rat.le_trans h2 (h3 ▸ pow2Z_le_of_le (by decide))
    have h1 := (rat_abs_le_iff.mp hXerr).2
    have hm1 := Rat.mul_le_mul_of_nonneg_right
      (by have hs := rat_sub_le_r 1 hpow2; rw [← rat_nadd 1 1 2 rfl, Rat.add_sub_cancel] at hs
          exact hs)
      (normSq_nonneg (fun i : Fin P.n => P.X i ⟨j, hj⟩))
    rw [Rat.one_mul] at hm1
    have ha2Le : f64ValRat outL.tmp_hi ≤ pow2Z 222 := by
      have hle := rat_le_add_of_sub_le (Rat.le_trans h1 (rat_add_le_r _ hm1))
      rw [← Rat.add_assoc] at hle
      exact Rat.le_trans hle (pow2Z_sum3_le (e2 := 222) rfl hns hns hceta)
    have h222 : f64ValRat outL.tmp_hi ≤ pow2Z 450 :=
      Rat.le_trans ha2Le (pow2Z_le_of_le (by decide))
    exact Rat.le_trans (pow2Z_sum2_le (c := 451) rfl h222 hCtx.heta450) (pow2Z_le_of_le (by decide))
  have hmEnc : (cell64 (outPtr + 32#64) outL.tmp_lo ⋆ cell64 (outPtr + 40#64) outL.tmp_hi ⋆
      (ProbMem probPtr ps pb ⋆ (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutRest outPtr outL ⋆ R)) m := by
    rw [bwenCertOutMem_split_tmp_t2] at hm; exact sep_cast hm (by sep_perm)
  have hinvLe2 : f64ValRat inv1mcHi ≤ 2 :=
    Rat.le_trans hCtx.hinv32 (rat_fle_i 3 2 2 (by decide) (by decide))
  refine head_wp_call hargs (hEncPair (inv1mcHi, ctHi, etaN, outPtr + 32#64, outPtr + 40#64,
    ()) m _ X
    ⟨outL.tmp_lo, outL.tmp_hi, _, hmEnc,
      hsF, hFP0.1, ha2F, ha2NN, hCtx.hinvF, hCtx.hinvNN, hinvLe2,
      hCtx.hctF, hCtx.hctNN, hCtx.hct450, hCtx.hetaF, hCtx.hetaNN, hCtx.heta450, ha2Eta800,
      fun lo' hi' m' hm' hloF hhiF ⟨errHi, ca, _, hcaF, hcaNN, hcaSq, herrLe, hloLe0, hhiGe0⟩ hUb =>
        ?_⟩)
  let out' : BwenCertOutStruct := { outL with tmp_lo := lo', tmp_hi := hi' }
  have hmRe : (ProbMem probPtr ps pb ⋆
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆ array64 thetaPtr thetaWs ⋆
      BwenCertOutMem outPtr out' ⋆ R) m' := by
    rw [← bwenCertOutMem_join_tmp_t2 outPtr outL lo' hi']; exact sep_cast hm' (by sep_perm)
  have ⟨hloLe, hhiGe⟩ :=
    norm_dot_enclosure_of_ctx hCtx.hNorm hS hX ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ hloLe0 hhiGe0
  have hFP := grpComp_fast_path_width T2.boxReg (j := ⟨j, hj⟩) (θ := θ)
    (s0 := outL.tmp_lo) (a20 := outL.tmp_hi) (inv1mcHi := inv1mcHi) (ctHi := ctHi)
    (etaN := etaN) (tauHi := tauHi) (lo' := lo') (hi' := hi') hThetaBd hCtx.htauNN hCtx.htauSqUb
    hCtx.hinvNN hCtx.hinv32 hCtx.hetaNN hCtx.hetaUb hCtx.hctNN hCtx.hctUb ha2NN hS hX
  exact hk out' m' hPres (grpFlat_of_mem hmRe) hloF hhiF hloLe hhiGe (hFP.2.2 hUb)

/-- Completeness wrapper for `bwen_coord_conj_hi_p` at generalized Tier-2 bounds
`(T2.M_w_v, T2.δ_w_v)` (`<= std3`). -/
public theorem t2_coord_conj_gen_grp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (hCoord : Γ.Has "bwen_coord_conj_hi_p" bwenCoordConjHiPGenCompSpec)
    {probPtr betaPtr thetaPtr outPtr j wLo wHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {betaWs thetaWs : List (BitVec 64)} {outL : BwenCertOutStruct} {R : Mem 64 → Prop}
    {m : Mem 64} {args : Tup (Arg Val) [i64, i64, f64, f64]}
    {k : Tup Val [f64] → Expr Val Cont rs}
    (hargs : vals args = (probPtr, j, wLo, wHi, ()))
    (hf : GrpFlat probPtr betaPtr thetaPtr outPtr ps pb betaWs thetaWs outL R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p)
    (hwloF : f64IsFinite wLo = true) (hwhiF : f64IsFinite wHi = true)
    (w : Rat) (hwAbs : w.abs ≤ T2.M_w_v)
    (hwloLe : f64ValRat wLo ≤ w) (hwhiGe : w ≤ f64ValRat wHi)
    (hWidth : f64ValRat wHi - f64ValRat wLo ≤ 2 * T2.δ_w_v)
    (hk : ∀ (cj : BitVec 64),
      f64IsFinite cj = true →
      (∀ w' z : Rat, f64ValRat wLo ≤ w' → w' ≤ f64ValRat wHi →
        loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
        w' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat cj) →
      T2.toBwen.conjCoord ⟨j.toNat, hj⟩ w ≤ f64ValRat cj →
      f64ValRat cj ≤ T2.toBwen.conjCoord ⟨j.toNat, hj⟩ w + T2.δ_conj_t2 →
      wp Γ Q X (k (cj, ())) m) :
    wp Γ Q X (Expr.call "bwen_coord_conj_hi_p" args k) m := by
  have hm := mem_of_grpFlat hf
  have hpb := t2_pow2_bounds T2
  obtain ⟨_, _, _, _, _, _, hMwv0, hMwv347, hδwv0, hδwv317, _, _, _, _, _, _, _, _⟩ := hpb
  refine head_wp_call hargs (hCoord (probPtr, j, wLo, wHi, ()) m _ X
    ⟨ps, pb, P, T2.loVal, T2.hiVal, T2.hlo, T2.hhi, T2.hcurv, T2.boxReg, hj, w, T2.M_w_v, T2.δ_w_v,
      (if betaPtr = 0#64 then emp else array64 betaPtr betaWs) ⋆
        array64 thetaPtr thetaWs ⋆ BwenCertOutMem outPtr outL ⋆ R,
      sep_cast hm (by sep_perm), hVal, T2.rhoWellSep, hMwv0,
      Rat.le_trans hMwv347 (pow2Z_le_of_le (by decide)),
      hδwv0, Rat.le_trans hδwv317 (pow2Z_le_of_le (by decide)),
      hwloF, hwhiF, hwAbs, hwloLe, hwhiGe, hWidth, hk⟩)

/-! ## 2. Shared Tier-2 Pure Rounding & KKT Perturbation Lemmas -/

private theorem t2_256nu_le {P : UnifiedProb} (_T2 : Tier2DualGapRegime P) :
    256 * (P.n : Rat) * u64 ≤ pow2Z (-25) := by
  have h1 : 256 * (P.n : Rat) ≤ pow2Z 28 :=
    pow2Z_mul_const_le (c := 28) 8 256 rfl rfl (dim_le_pow2Z20_z P.hn.2)
  exact pow2Z_mul_le_z (c := -25) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.le_of_lt u64_pos) h1 u64_le_pow2Z_z (by decide)

private theorem t2_δdv_tiny_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    256 * (P.n : Rat) * (P.n : Rat) * u64 *
      ((T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537)) ≤ pow2Z (-318) ∧
    64 * (P.n : Rat) * eta64 ≤ pow2Z (-1049) := by
  obtain ⟨_, hMrH222, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hn2 : (P.n : Rat) * (P.n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le_z (c := 40) Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (by decide)
  have h256n2 : 256 * ((P.n : Rat) * (P.n : Rat)) ≤ pow2Z 48 :=
    pow2Z_mul_const_le (c := 48) 8 256 rfl rfl hn2
  have hsum : T2.R.M_X + T2.boxReg.M_rHat + 1 ≤ pow2Z 224 := by
    have h1 : (1 : Rat) ≤ pow2Z 222 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    have hX222 : T2.R.M_X ≤ pow2Z 222 :=
      Rat.le_trans T2.R.hNoOverflow.1 (pow2Z_le_of_le (by decide))
    exact pow2Z_sum3_le (e2 := 224) rfl hX222 hMrH222 h1
  have hnnA : 0 ≤ 256 * ((P.n : Rat) * (P.n : Rat)) :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have hnnB : 0 ≤ T2.R.M_X + T2.boxReg.M_rHat + 1 :=
    Rat.add_nonneg (Rat.add_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg) (by decide)
  have hm1 := pow2Z_mul_le_z (c := -5) hnnA (Rat.le_of_lt u64_pos) h256n2 u64_le_pow2Z_z (by decide)
  have hm2 := pow2Z_mul_le_z (c := -313) hnnB (Rat.le_of_lt (pow2Z_pos (-537))) hsum Rat.le_refl
    (by decide)
  have hm3 := pow2Z_mul_le_z (c := -318) (Rat.mul_nonneg hnnA (Rat.le_of_lt u64_pos))
    (Rat.mul_nonneg hnnB (Rat.le_of_lt (pow2Z_pos (-537)))) hm1 hm2 (by decide)
  have h64n : 64 * (P.n : Rat) ≤ pow2Z 26 := pow2Z_mul_const_le (c := 26) 6 64 rfl rfl hn20
  have h64e := pow2Z_mul_le_z (c := -1049) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    (Rat.le_of_lt eta64_pos) h64n eta64_le_pow2Z_z (by decide)
  rw [← Rat.mul_assoc 256 (P.n : Rat) (P.n : Rat)] at hm3
  exact ⟨hm3, h64e⟩

private theorem t2_βρ1_le_102 {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.M_β + T2.R.M_ρ + 1 ≤ pow2Z 102 := by
  have h0 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
  exact pow2Z_sum3_le (e2 := 102) rfl T2.R.hNoOverflow.2.2.1 T2.R.hNoOverflow.2.2.2.2.1 h0

public theorem t2_xtVec_abs_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {θ : RVec P.n} (hθBd : ∀ i : Fin P.n, (θ i).abs ≤ T2.boxReg.M_rHat) (j : Fin P.p) :
    (P.xtVec θ j).abs ≤ T2.boxReg.M_dual_v := by
  unfold UnifiedProb.xtVec UnifiedProb.col dot BwenBoxRegime.M_dual_v
  have h1 := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * θ i); unfold l1Norm at h1
  have h2 : finSum (fun i : Fin P.n => (P.X i j * θ i).abs) ≤
      finSum (fun _ : Fin P.n => T2.R.M_X * T2.boxReg.M_rHat) :=
    finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j) (hθBd i)
  rw [finSum_const, ← Rat.mul_assoc] at h2
  exact Rat.le_trans h1 h2

public theorem t2_δdv_le_quarter_Mdv {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.boxReg.δ_dual_v ≤ (1 / 4) * T2.boxReg.M_dual_v + 1 / 4 := by
  have h256nu : 256 * (P.n : Rat) * u64 ≤ 1 / 4 := by
    rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
    exact Rat.le_trans (t2_256nu_le T2) (pow2Z_le_of_le (by decide))
  have ht1 : 256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) ≤
      (1 / 4) * T2.boxReg.M_dual_v := by
    have heq : 256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) =
        (256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v := by
      unfold BwenBoxRegime.M_dual_v
      rw [rat_mul_right_comm (256 * (P.n : Rat)) (P.n : Rat) u64,
        Rat.mul_assoc (256 * (P.n : Rat) * u64), ← Rat.mul_assoc (P.n : Rat)]
      rfl
    rw [heq]; exact Rat.mul_le_mul_of_nonneg_right h256nu T2.boxReg.M_dual_v_nonneg
  obtain ⟨ht2z, ht3z⟩ := t2_δdv_tiny_le T2
  have ht2 : 256 * (P.n : Rat) * (P.n : Rat) * u64 *
      ((T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537)) ≤ 1 / 8 := by
    rw [pow2Z_inv_pow2_nat 3 8 (-3) (by decide) rfl rfl]
    exact Rat.le_trans ht2z (pow2Z_le_of_le (by decide))
  have ht3 : 64 * (P.n : Rat) * eta64 ≤ 1 / 8 := by
    rw [pow2Z_inv_pow2_nat 3 8 (-3) (by decide) rfl rfl]
    exact Rat.le_trans ht3z (pow2Z_le_of_le (by decide))
  unfold BwenBoxRegime.δ_dual_v
  have h1 : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤
      256 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X * T2.boxReg.M_rHat) := by
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
      (Rat.natCast_nonneg (a := P.n)))
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg))
    have h := Rat.mul_le_mul_of_nonneg_right (by decide : (64 : Rat) ≤ 256) hnn
    simpa only [Rat.mul_assoc] using h
  have h2 : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
      1) * pow2Z (-537) ≤
      256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
        1) * pow2Z (-537)) := by
    have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
      (Rat.natCast_nonneg (a := P.n)))
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.mul_nonneg (Rat.add_nonneg (Rat.add_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg)
          (by decide : (0 : Rat) ≤ 1)) (Rat.le_of_lt (pow2Z_pos (-537)))))
    have h := Rat.mul_le_mul_of_nonneg_right (by decide : (128 : Rat) ≤ 256) hnn
    simpa only [Rat.mul_assoc] using h
  have h14 : (1 / 8 : Rat) + 1 / 8 = 1 / 4 :=
    rat_f_add 1 8 1 8 1 4 (by decide) (by decide) (by decide) rfl
  have htot := rat_add_le_add (Rat.le_trans h1 ht1) (rat_add_le_add (Rat.le_trans h2 ht2) ht3)
  rwa [← Rat.add_assoc, h14] at htot

public theorem t2_δdv_le_half_Mwv {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    2 * T2.boxReg.δ_dual_v ≤ T2.M_w_v := by
  have hq := Rat.mul_le_mul_of_nonneg_left (t2_δdv_le_quarter_Mdv T2) (by decide : (0 : Rat) ≤ 2)
  rw [Rat.mul_add, ← Rat.mul_assoc,
    rat_i_mul_f 2 1 4 1 2 (by decide) (by decide) rfl] at hq
  have hMu0 := (t2_pow2_bounds T2).2.2.2.2.1
  have hMdv0 := T2.boxReg.M_dual_v_nonneg
  have hhalf1 : (1 / 2 : Rat) * T2.boxReg.M_dual_v ≤ T2.boxReg.M_dual_v := by
    have h := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 1 2 1 (by decide) (by decide)) hMdv0
    rwa [Rat.one_mul] at h
  have hhalf2 : (1 / 2 : Rat) ≤ 1 := rat_fle_i 1 2 1 (by decide) (by decide)
  unfold Tier2DualGapRegime.M_w_v
  exact Rat.le_trans hq (rat_add_le_add (Rat.le_trans hhalf1
    (by have h := rat_add_le_l T2.boxReg.M_dual_v hMu0; rwa [Rat.add_zero] at h)) hhalf2)

public theorem t2_w_sub_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {v u : Rat} {vLo vHi uBit : BitVec 64}
    (hvAbs : v.abs ≤ T2.boxReg.M_dual_v) (hvLo : f64ValRat vLo ≤ v) (hvHi : v ≤ f64ValRat vHi)
    (hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * T2.boxReg.δ_dual_v)
    (huV : f64ValRat uBit = u) (huAbs : u.abs ≤ T2.M_u) :
    (v - u).abs ≤ T2.M_w_v ∧
    (f64ValRat vLo - f64ValRat uBit).abs ≤ pow2Z 950 ∧
    (f64ValRat vHi - f64ValRat uBit).abs ≤ pow2Z 950 ∧
    ∀ wLo wHi : BitVec 64,
      f64ValRat vLo - f64ValRat uBit - 4 * u64 * (f64ValRat vLo - f64ValRat uBit).abs - 4 * eta64 ≤
        f64ValRat wLo →
      f64ValRat wLo ≤ f64ValRat vLo - f64ValRat uBit →
      f64ValRat vHi - f64ValRat uBit ≤ f64ValRat wHi →
      f64ValRat wHi ≤ f64ValRat vHi - f64ValRat uBit + 4 * u64 * (f64ValRat vHi -
        f64ValRat uBit).abs + 4 * eta64 →
      f64ValRat wLo ≤ v - u ∧ v - u ≤ f64ValRat wHi ∧
        f64ValRat wHi - f64ValRat wLo ≤ 2 * T2.δ_w_v := by
  obtain ⟨_, _, _, _, _, _, _, hMwv347, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hδLeMw := t2_δdv_le_half_Mwv T2
  have hvuAbs : (v - u).abs ≤ T2.M_w_v := by
    have h1 := rat_abs_add_le v (-u); rw [rat_abs_neg, ← Rat.sub_eq_add_neg] at h1
    unfold Tier2DualGapRegime.M_w_v
    have h2 := rat_add_le_add hvAbs huAbs
    have h3 : T2.boxReg.M_dual_v + T2.M_u ≤ T2.boxReg.M_dual_v + T2.M_u + 1 := by
      have h := rat_add_le_l (T2.boxReg.M_dual_v + T2.M_u) (by decide : (0 : Rat) ≤ 1)
      rwa [Rat.add_zero] at h
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  have hvLoAbs : (f64ValRat vLo - f64ValRat uBit).abs ≤ 2 * T2.M_w_v := by
    rw [huV]
    have h1 := rat_abs_add_le (v - u) (f64ValRat vLo - v)
    have heq : (v - u) + (f64ValRat vLo - v) = f64ValRat vLo - u := by
      rw [Rat.add_comm (v - u), Rat.sub_eq_add_neg (f64ValRat vLo), Rat.add_assoc,
        Rat.sub_eq_add_neg v u, ← Rat.add_assoc (-v) v, Rat.neg_add_cancel, Rat.zero_add,
        ← Rat.sub_eq_add_neg]
    rw [heq] at h1
    have h2 : (f64ValRat vLo - v).abs ≤ 2 * T2.boxReg.δ_dual_v := by
      rw [rat_abs_le_iff]
      have hhi : f64ValRat vLo - v ≤ 0 := by
        have h := rat_sub_le_r v hvLo; rwa [Rat.sub_self] at h
      have hδNN : 0 ≤ 2 * T2.boxReg.δ_dual_v :=
        Rat.le_trans (rat_sub_nonneg_of_le (Rat.le_trans hvLo hvHi)) hWidth
      have hlo : -(2 * T2.boxReg.δ_dual_v) ≤ f64ValRat vLo - v := by
        have hs := rat_sub_le_r (f64ValRat vLo) hvHi
        have hn := rat_neg_le_neg (Rat.le_trans hs hWidth)
        rwa [rat_neg_sub] at hn
      exact ⟨hlo, Rat.le_trans hhi hδNN⟩
    have hsum := rat_add_le_add hvuAbs (Rat.le_trans h2 hδLeMw)
    rw [rat_add_self] at hsum
    exact Rat.le_trans h1 hsum
  have hvHiAbs : (f64ValRat vHi - f64ValRat uBit).abs ≤ 2 * T2.M_w_v := by
    rw [huV]
    have h1 := rat_abs_add_le (v - u) (f64ValRat vHi - v)
    have heq : (v - u) + (f64ValRat vHi - v) = f64ValRat vHi - u := by
      rw [Rat.add_comm (v - u), Rat.sub_eq_add_neg (f64ValRat vHi), Rat.add_assoc,
        Rat.sub_eq_add_neg v u, ← Rat.add_assoc (-v) v, Rat.neg_add_cancel, Rat.zero_add,
        ← Rat.sub_eq_add_neg]
    rw [heq] at h1
    have h2 : (f64ValRat vHi - v).abs ≤ 2 * T2.boxReg.δ_dual_v := by
      rw [rat_abs_le_iff]
      have hlo : 0 ≤ f64ValRat vHi - v := rat_sub_nonneg_of_le hvHi
      have hhi : f64ValRat vHi - v ≤ 2 * T2.boxReg.δ_dual_v :=
        Rat.le_trans (rat_sub_le_l (f64ValRat vHi) hvLo) hWidth
      have hδNN : 0 ≤ 2 * T2.boxReg.δ_dual_v := Rat.le_trans hlo hhi
      exact ⟨Rat.le_trans (by have h := rat_neg_le_neg hδNN; rwa [Rat.neg_zero] at h) hlo, hhi⟩
    have hsum := rat_add_le_add hvuAbs (Rat.le_trans h2 hδLeMw)
    rw [rat_add_self] at hsum
    exact Rat.le_trans h1 hsum
  have h950 : 2 * T2.M_w_v ≤ pow2Z 950 :=
    Rat.le_trans (pow2Z_mul_const_le (c := 348) 1 2 rfl rfl hMwv347) (pow2Z_le_of_le (by decide))
  refine ⟨hvuAbs, Rat.le_trans hvLoAbs h950, Rat.le_trans hvHiAbs h950,
    fun wLo wHi hLo1 hLo2 hHi1 hHi2 => ?_⟩
  rw [huV] at hLo1 hLo2 hHi1 hHi2 hvLoAbs hvHiAbs
  have h4uNN : 0 ≤ 4 * u64 := Rat.mul_nonneg (by decide) (Rat.le_of_lt u64_pos)
  have h4lo := Rat.mul_le_mul_of_nonneg_left hvLoAbs h4uNN
  have h4hi := Rat.mul_le_mul_of_nonneg_left hvHiAbs h4uNN
  rw [← Rat.mul_assoc, rat_mul_right_comm 4 u64 2, rat_nmul 4 2 8 rfl] at h4lo h4hi
  refine ⟨Rat.le_trans hLo2 (rat_sub_le_r u hvLo), Rat.le_trans (rat_sub_le_r u hvHi) hHi1, ?_⟩
  have hdiff := rat_sub_le_sub hHi2 hLo1
  have hre : (f64ValRat vHi - u + 4 * u64 * (f64ValRat vHi - u).abs + 4 * eta64) -
      (f64ValRat vLo - u - 4 * u64 * (f64ValRat vLo - u).abs - 4 * eta64) =
      (f64ValRat vHi - f64ValRat vLo) +
      (4 * u64 * (f64ValRat vHi - u).abs + 4 * u64 * (f64ValRat vLo - u).abs) +
      (4 * eta64 + 4 * eta64) := by
    have aux : ∀ vh vl u' a b e : Rat,
        (vh - u' + a + e) - (vl - u' - b - e) = (vh - vl) + (a + b) + (e + e) :=
      fun vh vl u' a b e => by
        rw [Rat.sub_eq_add_neg (vh - u' + a + e), Rat.sub_eq_add_neg (vl - u' - b),
          Rat.sub_eq_add_neg (vl - u'), Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg,
          Rat.sub_eq_add_neg vh u', Rat.sub_eq_add_neg vl u', Rat.neg_add, Rat.neg_neg]
        rw [← Rat.add_assoc (vh + -u' + a + e), ← Rat.add_assoc (vh + -u' + a + e),
          ← Rat.add_assoc (vh + -u' + a + e), rat_add_right_comm (vh + -u' + a) e (-vl),
          rat_add_right_comm (vh + -u') a (-vl), Rat.add_assoc vh (-u') (-vl),
          Rat.add_comm (-u') (-vl), ← Rat.add_assoc vh (-vl) (-u'),
          rat_add_right_comm (vh + -vl + -u' + a) e u',
          rat_add_right_comm (vh + -vl + -u') a u', Rat.add_assoc (vh + -vl) (-u') u',
          Rat.neg_add_cancel, Rat.add_zero, rat_add_right_comm (vh + -vl + a) e b,
          Rat.add_assoc (vh + -vl) a b, Rat.add_assoc _ e e, ← Rat.sub_eq_add_neg]
    exact aux _ _ _ _ _ _
  rw [hre] at hdiff
  have h16 : 8 * u64 * T2.M_w_v + 8 * u64 * T2.M_w_v = 2 * (8 * u64 * T2.M_w_v) := rat_add_self _
  have h8e : 4 * eta64 + 4 * eta64 = 2 * (4 * eta64) := rat_add_self _
  have hle : (f64ValRat vHi - f64ValRat vLo) +
      (4 * u64 * (f64ValRat vHi - u).abs + 4 * u64 * (f64ValRat vLo - u).abs) +
      (4 * eta64 + 4 * eta64) ≤
      2 * T2.boxReg.δ_dual_v + 2 * (8 * u64 * T2.M_w_v) + 2 * (8 * eta64) := by
    have he2 : 2 * (4 * eta64) ≤ 2 * (8 * eta64) := by
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_nmul 2 4 8 rfl, rat_nmul 2 8 16 rfl]
      exact Rat.mul_le_mul_of_nonneg_right (by decide : (8 : Rat) ≤ 16) (Rat.le_of_lt eta64_pos)
    exact rat_add_le_add (rat_add_le_add hWidth (h16 ▸ rat_add_le_add h4hi h4lo)) (h8e ▸ he2)
  unfold Tier2DualGapRegime.δ_w_v
  rw [Rat.mul_add, Rat.mul_add]
  exact Rat.le_trans hdiff hle

public theorem t2_conj_coord_abs_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (j : Fin P.p) {w : Rat} (hwAbs : w.abs ≤ T2.M_w_v) :
    (T2.toBwen.conjCoord j w).abs ≤
      T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β := by
  rw [T2.conjCoord_eq_optConjCoord j w]; unfold UnifiedProb.optConjCoord
  let z := optClamp (P.lo j) (P.hi j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hzBox := optClamp_boxFeas (P.hbox j) (ratSoftAsym (P.lamPos j) (P.lamNeg j) w / P.rho j)
  have hzAbs : z.abs ≤ T2.R.M_β := by
    have hlo : T2.loVal j ≤ z := by
      have h := hzBox.1; change loSat (P.lo j) z at h; rw [T2.hlo j] at h; exact h
    have hhi : z ≤ T2.hiVal j := by
      have h := hzBox.2; change hiSat (P.hi j) z at h; rw [T2.hhi j] at h; exact h
    have ⟨hlB, hhB⟩ := T2.hboxBd j
    rw [rat_abs_le_iff] at hlB hhB ⊢
    exact ⟨Rat.le_trans hlB.1 hlo, Rat.le_trans hhi hhB.2⟩
  have hpen : 0 ≤ P.penCoord j z ∧
    P.penCoord j z ≤ T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β := by
    have hzBounds := rat_abs_le_iff.mp hzAbs
    have hpos : 0 ≤ ratPosPart z ∧ ratPosPart z ≤ T2.R.M_β := by
      unfold ratPosPart
      by_cases h0 : 0 ≤ z
      · rw [ite_eq_left h0]; exact ⟨h0, hzBounds.2⟩
      · rw [ite_eq_right h0]; exact ⟨Rat.le_refl, T2.R.hMβ⟩
    have hneg : 0 ≤ ratNegPart z ∧ ratNegPart z ≤ T2.R.M_β := by
      unfold ratNegPart
      by_cases h0 : z ≤ 0
      · rw [ite_eq_left h0]
        exact ⟨by have h := rat_neg_le_neg h0; rwa [Rat.neg_zero] at h,
          by have h := rat_neg_le_neg hzBounds.1; rwa [Rat.neg_neg] at h⟩
      · rw [ite_eq_right h0]; exact ⟨Rat.le_refl, T2.R.hMβ⟩
    have h1 := rat_mul_le_mul_nn (P.hlamPos j) hpos.1 (T2.R.hlam j).1 hpos.2
    have h2 := rat_mul_le_mul_nn (P.hlamNeg j) hneg.1 (T2.R.hlam j).2 hneg.2
    have hl1 : P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z ≤ T2.R.M_lam * T2.R.M_β := by
      unfold ratPosPart at h1 ⊢; unfold ratNegPart at h2 ⊢
      by_cases h0 : 0 ≤ z
      · by_cases h0' : z ≤ 0
        · have hz0 : z = 0 := Rat.le_antisymm h0' h0
          rw [hz0]; simp only [Rat.le_refl, ↓reduceIte, Rat.neg_zero, Rat.mul_zero, Rat.add_zero]
          exact Rat.mul_nonneg T2.R.hMlam T2.R.hMβ
        · simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.add_zero] at h1 ⊢; exact h1
      · have h0' : z ≤ 0 := Rat.le_of_lt (rat_lt_of_not_le h0)
        simp only [h0, h0', ↓reduceIte, Rat.mul_zero, Rat.zero_add] at h2 ⊢; exact h2
    have hz2 : ratSq z ≤ ratSq T2.R.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hzAbs)
    have hr := rat_mul_le_mul_nn (P.hrho j) (ratSq_nonneg z) (T2.R.hrhoHi j) hz2
    have hr2 : (P.rho j / 2) * ratSq z ≤ T2.R.M_ρ * ratSq T2.R.M_β := by
      have hhalf : P.rho j / 2 ≤ P.rho j := by
        rw [rat_div_le_iff (by decide : (0 : Rat) < 2)]
        have h := Rat.mul_le_mul_of_nonneg_left (by decide : (1 : Rat) ≤ 2) (P.hrho j)
        rwa [Rat.mul_one] at h
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hhalf (ratSq_nonneg z)) hr
    have hnn1 := Rat.mul_nonneg (P.hlamPos j) hpos.1
    have hnn2 := Rat.mul_nonneg (P.hlamNeg j) hneg.1
    have hnn3 := Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg z)
    unfold UnifiedProb.penCoord
    exact ⟨Rat.add_nonneg (Rat.add_nonneg hnn1 hnn2) hnn3, rat_add_le_add hl1 hr2⟩
  have hwz : (w * z).abs ≤ T2.R.M_β * T2.M_w_v := by
    rw [rat_abs_mul, Rat.mul_comm T2.R.M_β]
    exact rat_mul_le_mul_nn (rat_abs_nonneg w) (rat_abs_nonneg z) hwAbs hzAbs
  have htri := rat_abs_add_le (w * z) (-P.penCoord j z)
  rw [rat_abs_neg, rat_abs_of_nn hpen.1, ← Rat.sub_eq_add_neg] at htri
  change (w * z - P.penCoord j z).abs ≤ _
  have hsum := rat_add_le_add hwz hpen.2
  rw [← Rat.add_assoc, Rat.mul_comm T2.R.M_lam T2.R.M_β, ← Rat.mul_add] at hsum
  exact Rat.le_trans htri hsum

public theorem t2_δconj_small {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.δ_conj_t2 ≤ (1 / 2) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + 1) ∧
    (P.p : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) ≤ T2.M_conj_t2 / 2 := by
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, _, _, _, _, _, _, _, hMh10, _, hMconj0, _⟩ :=
    t2_pow2_bounds T2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hMdv0 := T2.boxReg.M_dual_v_nonneg
  have hMdvLe : T2.boxReg.M_dual_v + 1 ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v
    have h := rat_add_le_r (1 : Rat) (rat_add_le_l T2.boxReg.M_dual_v hMu0)
    rwa [Rat.add_zero] at h
  have hδwvQ16 : 16 * T2.δ_w_v ≤ T2.M_w_v := by
    have h256nu : 256 * (P.n : Rat) * u64 ≤ 1 / 128 := by
      rw [pow2Z_inv_pow2_nat 7 128 (-7) (by decide) rfl rfl]
      exact Rat.le_trans (t2_256nu_le T2) (pow2Z_le_of_le (by decide))
    have h8u : 128 * u64 ≤ 1 / 128 := by
      unfold u64
      rw [pow2Z_mul_pow2_nat 7 128 (-53) (-46) rfl rfl,
        pow2Z_inv_pow2_nat 7 128 (-7) (by decide) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    have h8e : 128 * eta64 ≤ 1 / 128 := by
      unfold eta64
      rw [pow2Z_mul_pow2_nat 7 128 (-1075) (-1068) rfl rfl,
        pow2Z_inv_pow2_nat 7 128 (-7) (by decide) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    have hmA := Rat.mul_le_mul_of_nonneg_right h256nu hMdv0
    have hmB := Rat.mul_le_mul_of_nonneg_right h8u hMwv0
    obtain ⟨ht2z, ht3z⟩ := t2_δdv_tiny_le T2
    have htiny : 256 * (P.n : Rat) * (P.n : Rat) * u64 *
        ((T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537)) + 64 * (P.n : Rat) * eta64 ≤
        1 / 128 := by
      have h256eq : (1 : Rat) / 256 = pow2Z (-8) :=
        pow2Z_inv_pow2_nat 8 256 (-8) (by decide) rfl rfl
      have hA : _ ≤ (1 : Rat) / 256 := h256eq ▸ Rat.le_trans ht2z (pow2Z_le_of_le (by decide))
      have hB : _ ≤ (1 : Rat) / 256 := h256eq ▸ Rat.le_trans ht3z (pow2Z_le_of_le (by decide))
      have hsum := rat_add_le_add hA hB
      rwa [rat_f_add 1 256 1 256 1 128 (by decide) (by decide) (by decide) rfl] at hsum
    unfold Tier2DualGapRegime.δ_w_v BwenBoxRegime.δ_dual_v
    have hA : 64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat ≤
        (256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v := by
      have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (Rat.natCast_nonneg (a := P.n)))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg))
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (64 : Rat) ≤ 256) hnn
      have hR : (256 * (P.n : Rat) * u64) * T2.boxReg.M_dual_v =
          256 * ((P.n : Rat) * (P.n : Rat) * (u64 * (T2.R.M_X * T2.boxReg.M_rHat))) := by
        unfold BwenBoxRegime.M_dual_v
        change (256 * (P.n : Rat) * u64) * ((P.n : Rat) * T2.R.M_X * T2.boxReg.M_rHat) = _
        rw [Rat.mul_assoc 256 (P.n : Rat) u64, Rat.mul_assoc 256,
          Rat.mul_assoc (P.n : Rat) u64, Rat.mul_assoc (P.n : Rat) T2.R.M_X,
          rat_mul_left_comm u64 (P.n : Rat) (T2.R.M_X * T2.boxReg.M_rHat),
          ← Rat.mul_assoc (P.n : Rat) (P.n : Rat)]
      rw [hR]; simpa only [Rat.mul_assoc] using h
    have hB : 128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
        1) * pow2Z (-537) ≤
        256 * (P.n : Rat) * (P.n : Rat) * u64 * ((T2.R.M_X + T2.boxReg.M_rHat +
          1) * pow2Z (-537)) := by
      have hnn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (Rat.natCast_nonneg (a := P.n)))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.add_nonneg (Rat.add_nonneg T2.R.hMX T2.boxReg.M_rHat_nonneg)
            (by decide : (0 : Rat) ≤ 1)) (Rat.le_of_lt (pow2Z_pos (-537)))))
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (128 : Rat) ≤ 256) hnn
      simpa only [Rat.mul_assoc] using h
    have h16A : 16 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat) ≤
        (1 / 8) * T2.boxReg.M_dual_v := by
      have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hA hmA) (by decide : (0 : Rat) ≤ 16)
      rwa [← Rat.mul_assoc 16 (1 / 128 : Rat),
        rat_i_mul_f 16 1 128 1 8 (by decide) (by decide) rfl] at h
    have h16B : 16 * (128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
        1) * pow2Z (-537) + 64 * (P.n : Rat) * eta64) ≤ 1 / 8 := by
      have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (rat_add_le_r _ hB) htiny)
        (by decide : (0 : Rat) ≤ 16)
      rwa [rat_i_mul_f 16 1 128 1 8 (by decide) (by decide) rfl] at h
    have h16C : 16 * (8 * u64 * T2.M_w_v + 8 * eta64) ≤ (1 / 128) * T2.M_w_v + 1 / 128 := by
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_nmul 16 8 128 rfl,
        ← Rat.mul_assoc 16 8, rat_nmul 16 8 128 rfl]
      exact rat_add_le_add hmB h8e
    have hsplit : 16 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat +
        128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537) +
        64 * (P.n : Rat) * eta64 + 8 * u64 * T2.M_w_v + 8 * eta64) =
        16 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat) +
        16 * (128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat +
          1) * pow2Z (-537) + 64 * (P.n : Rat) * eta64) +
        16 * (8 * u64 * T2.M_w_v + 8 * eta64) := by
      have aux : ∀ k a b c d e : Rat, k * (a + b + c + d + e) = k * a + k * (b + c) + k * (d + e) :=
        fun k a b c d e => by
          rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add k b c,
            Rat.mul_add k d e, Rat.add_assoc (k * a), Rat.add_assoc (k * a + (k * b + k * c))]
      exact aux _ _ _ _ _ _
    change 16 * (64 * (P.n : Rat) * (P.n : Rat) * u64 * T2.R.M_X * T2.boxReg.M_rHat +
        128 * (P.n : Rat) * (P.n : Rat) * u64 * (T2.R.M_X + T2.boxReg.M_rHat + 1) * pow2Z (-537) +
        64 * (P.n : Rat) * eta64 + 8 * u64 * T2.M_w_v + 8 * eta64) ≤ T2.M_w_v
    rw [hsplit]
    have htot := rat_add_le_add (rat_add_le_add h16A h16B) h16C
    have hMdv1 : (1 / 8 : Rat) * T2.boxReg.M_dual_v + 1 / 8 ≤ (1 / 8) * T2.M_w_v := by
      have h := Rat.mul_le_mul_of_nonneg_left hMdvLe (rat_f_nn 1 8 (by decide))
      rwa [Rat.mul_add, Rat.mul_one] at h
    have h16c2 : (1 / 128 : Rat) ≤ (1 / 128) * T2.M_w_v := by
      have h1Mw : (1 : Rat) ≤ T2.M_w_v := Rat.le_trans
        (by have h := rat_add_le_r (1 : Rat) hMdv0; rwa [Rat.zero_add] at h) hMdvLe
      have h := Rat.mul_le_mul_of_nonneg_left h1Mw (rat_f_nn 1 128 (by decide))
      rwa [Rat.mul_one] at h
    have hfin : (1 / 8 : Rat) * T2.M_w_v + ((1 / 128) * T2.M_w_v + (1 / 128) * T2.M_w_v) ≤
        T2.M_w_v := by
      rw [← Rat.add_mul, rat_f_add 1 128 1 128 1 64 (by decide) (by decide) (by decide) rfl,
        ← Rat.add_mul, rat_f_add 1 8 1 64 9 64 (by decide) (by decide) (by decide) rfl]
      have h := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 9 64 1 (by decide) (by decide)) hMwv0
      rwa [Rat.one_mul] at h
    exact Rat.le_trans htot (Rat.le_trans (rat_add_le_add hMdv1 (rat_add_le_l _ h16c2)) hfin)
  have h512u : 128 * u64 ≤ 1 / 8 := by
    unfold u64
    rw [pow2Z_mul_pow2_nat 7 128 (-53) (-46) rfl rfl,
      pow2Z_inv_pow2_nat 3 8 (-3) (by decide) rfl rfl]
    exact pow2Z_le_of_le (by decide)
  have h1024p : 1024 * (P.p : Rat) ≤ pow2Z 30 := pow2Z_mul_const_le (c := 30) 10 1024 rfl rfl hp20
  have htinyP : 128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 + 128 * pow2Z (-870) ≤
      1 / (8 * (P.p : Rat)) := by
    have hpPos : (0 : Rat) < 8 * (P.p : Rat) :=
      rat_mul_pos (by decide) (Rat.natCast_lt_natCast.mpr P.hp.1)
    rw [rat_le_div_iff hpPos]
    have hA : 1024 * (P.p : Rat) * pow2Z (-870) ≤ 1 / 2 := by
      have hm' := pow2Z_mul_le_z (c := -840) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        (Rat.le_of_lt (pow2Z_pos (-870))) h1024p Rat.le_refl (by decide)
      have h2 := pow2Z_le_of_le (show (-840 : Int) ≤ -1 by decide); rw [pow2Z_neg_one] at h2
      exact Rat.le_trans hm' h2
    have hB : 1024 * (P.p : Rat) * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 ≤ 1 / 2 := by
      have hnn1 : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1 :=
        Rat.add_nonneg (Rat.add_nonneg T2.R.hMβ T2.R.hMρ) (by decide)
      have hm1 := pow2Z_mul_le_z (c := 132) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hnn1
        h1024p (t2_βρ1_le_102 T2) (by decide)
      have hm2 := pow2Z_mul_le_z (c := -943)
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) hnn1)
        (Rat.le_of_lt eta64_pos) hm1 eta64_le_pow2Z_z (by decide)
      have h2 := pow2Z_le_of_le (show (-943 : Int) ≤ -1 by decide); rw [pow2Z_neg_one] at h2
      exact Rat.le_trans hm2 h2
    have hsum := rat_add_le_add hB hA
    rw [rat_f_add 1 2 1 2 1 1 (by decide) (by decide) (by decide) rfl, rat_div_one] at hsum
    have hre : (128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 + 128 * pow2Z (-870)) * (8 * (P.p : Rat)) =
        1024 * (P.p : Rat) * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 +
        1024 * (P.p : Rat) * pow2Z (-870) := by
      rw [Rat.add_mul,
        show 128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 * (8 * (P.p : Rat)) =
          1024 * (P.p : Rat) * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 from by
          rw [Rat.mul_assoc 128, rat_mul_right_comm 128 _ (8 * (P.p : Rat)),
            ← Rat.mul_assoc 128 8, rat_nmul 128 8 1024 rfl, ← Rat.mul_assoc],
        show 128 * pow2Z (-870) * (8 * (P.p : Rat)) = 1024 * (P.p : Rat) * pow2Z (-870) from by
          rw [rat_mul_right_comm 128 _ (8 * (P.p : Rat)), ← Rat.mul_assoc 128 8,
            rat_nmul 128 8 1024 rfl]]
    rwa [hre]
  have hnnW := Rat.mul_nonneg T2.R.hMβ hMwv0
  have hnnL := Rat.mul_nonneg T2.R.hMβ T2.R.hMlam
  have hnnR := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
  have hnnIn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β :=
    Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam)) hnnR
  have htight : T2.δ_conj_t2 ≤ (3 / 8) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
      T2.R.M_ρ * ratSq T2.R.M_β) + 1 / (8 * (P.p : Rat)) := by
    unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
    have hm1 : 4 * T2.R.M_β * T2.δ_w_v ≤ (1 / 4) * (T2.R.M_β * T2.M_w_v) := by
      have h := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left hδwvQ16 T2.R.hMβ) (rat_f_nn 1 4 (by decide))
      have h4eq : (1 / 4 : Rat) * (T2.R.M_β * (16 * T2.δ_w_v)) = 4 * T2.R.M_β * T2.δ_w_v := by
        rw [rat_mul_left_comm T2.R.M_β 16 T2.δ_w_v, ← Rat.mul_assoc (1 / 4 : Rat) 16,
          rat_f_mul_i 1 4 16 4 1 (by decide) (by decide) rfl, rat_div_one, ← Rat.mul_assoc]
      rwa [h4eq] at h
    have hm1' : 4 * T2.R.M_β * T2.δ_w_v ≤
        (1 / 4) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) := by
      have hgrow : T2.R.M_β * T2.M_w_v ≤
          T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β := by
        rw [Rat.mul_add]
        have h := rat_add_le_l (T2.R.M_β * T2.M_w_v) (Rat.add_nonneg hnnL hnnR)
        rwa [Rat.add_zero, ← Rat.add_assoc] at h
      exact Rat.le_trans hm1 (Rat.mul_le_mul_of_nonneg_left hgrow (rat_f_nn 1 4 (by decide)))
    have hm2 := Rat.mul_le_mul_of_nonneg_right h512u hnnIn
    have hsum12 := rat_add_le_add hm1' hm2
    rw [← Rat.add_mul, rat_f_add 1 4 1 8 3 8 (by decide) (by decide) (by decide) rfl] at hsum12
    have hre : 4 * T2.R.M_β * T2.δ_w_v +
        128 * u64 * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) +
        128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 + 128 * pow2Z (-870) =
        (4 * T2.R.M_β * T2.δ_w_v +
          128 * u64 * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β)) +
        (128 * (T2.R.M_β + T2.R.M_ρ + 1) * eta64 + 128 * pow2Z (-870)) := by
      rw [Rat.add_assoc]
    rw [hre]; exact rat_add_le_add hsum12 htinyP
  have h1 : T2.δ_conj_t2 ≤ (1 / 2) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
      T2.R.M_ρ * ratSq T2.R.M_β + 1) := by
    have ha := Rat.mul_le_mul_of_nonneg_right
      (rat_fle 3 8 1 2 (by decide) (by decide) (by decide)) hnnIn
    have hb : 1 / (8 * (P.p : Rat)) ≤ 1 / 2 := by
      have h8le : (2 : Rat) ≤ 8 * (P.p : Rat) := Rat.le_trans (by decide : (2 : Rat) ≤ 8)
        (by have h := Rat.mul_le_mul_of_nonneg_left hp1 (by decide : (0 : Rat) ≤ 8)
            rwa [Rat.mul_one] at h)
      exact rat_one_div_le_one_div (by decide) h8le
    rw [Rat.mul_add, Rat.mul_one]
    exact Rat.le_trans htight (rat_add_le_add ha hb)
  refine ⟨h1, ?_⟩
  have h16pu : 16 * (P.p : Rat) * u64 ≤ 1 / 16 := by
    have hA : 16 * (P.p : Rat) ≤ pow2Z 24 := pow2Z_mul_const_le (c := 24) 4 16 rfl rfl hp20
    have hm := pow2Z_mul_le_z (c := -29) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) hA u64_le_pow2Z_z (by decide)
    rw [pow2Z_inv_pow2_nat 4 16 (-4) (by decide) rfl rfl]
    exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
  have h4pe : 4 * (P.p : Rat) * eta64 ≤ 1 / 16 := by
    have hA : 4 * (P.p : Rat) ≤ pow2Z 22 := pow2Z_mul_const_le (c := 22) 2 4 rfl rfl hp20
    have hm := pow2Z_mul_le_z (c := -1053) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.le_of_lt eta64_pos) hA eta64_le_pow2Z_z (by decide)
    rw [pow2Z_inv_pow2_nat 4 16 (-4) (by decide) rfl rfl]
    exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
  have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have h := rat_add_le_r (1 : Rat) (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (Rat.add_nonneg hnnIn hMh10))
    rwa [Rat.zero_add] at h
  have hpδ : (P.p : Rat) * T2.δ_conj_t2 ≤ (3 / 8) * T2.M_conj_t2 := by
    have hm' := Rat.mul_le_mul_of_nonneg_left htight (Rat.natCast_nonneg (a := P.p))
    have hpNe : (P.p : Rat) ≠ 0 := by
      have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
      exact fun h => Rat.lt_irrefl (h ▸ hpPos)
    have hcan : (P.p : Rat) * (1 / (8 * (P.p : Rat))) = 1 / 8 := by
      have hinv : (8 * (P.p : Rat))⁻¹ = (8 : Rat)⁻¹ * (P.p : Rat)⁻¹ := by
        have h := rat_div_mul_div 1 8 1 (P.p : Rat)
        rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
          Rat.one_mul] at h
        exact h.symm
      rw [rat_mul_div_assoc, Rat.mul_one, Rat.div_def, hinv,
        rat_mul_left_comm (P.p : Rat) (8 : Rat)⁻¹ (P.p : Rat)⁻¹,
        Rat.mul_inv_cancel _ hpNe, Rat.mul_one, ← Rat.one_mul (8 : Rat)⁻¹, ← Rat.div_def]
    rw [Rat.mul_add, hcan, rat_mul_left_comm (P.p : Rat) (3 / 8 : Rat)] at hm'
    unfold Tier2DualGapRegime.M_conj_t2
    rw [Rat.mul_add (3 / 8 : Rat), Rat.mul_one]
    have hgrow : (P.p : Rat) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) ≤
        (P.p : Rat) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
          T2.M_h1) := by
      have h := rat_add_le_l (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) hMh10
      rw [Rat.add_zero] at h
      exact Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := P.p))
    exact Rat.le_trans hm' (rat_add_le_add
      (Rat.mul_le_mul_of_nonneg_left hgrow (rat_f_nn 3 8 (by decide)))
      (rat_fle 1 8 3 8 (by decide) (by decide) (by decide)))
  have hm3 := Rat.mul_le_mul_of_nonneg_right h16pu hMconj0
  have h4peM : 4 * (P.p : Rat) * eta64 ≤ (1 / 16) * T2.M_conj_t2 := by
    have h := Rat.mul_le_mul_of_nonneg_left hMconjGe1 (rat_f_nn 1 16 (by decide))
    rw [Rat.mul_one] at h; exact Rat.le_trans h4pe h
  have hd : (P.p : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) =
      (P.p : Rat) * T2.δ_conj_t2 + (16 * (P.p : Rat) * u64) * T2.M_conj_t2 +
        4 * (P.p : Rat) * eta64 := by
    rw [Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc (P.p : Rat) (16 * u64),
      ← Rat.mul_assoc (P.p : Rat) 16, Rat.mul_comm (P.p : Rat) 16,
      ← Rat.mul_assoc (P.p : Rat) 4, Rat.mul_comm (P.p : Rat) 4]
  rw [hd]
  have htot := rat_add_le_add (rat_add_le_add hpδ hm3) h4peM
  rw [← Rat.add_mul, rat_f_add 3 8 1 16 7 16 (by decide) (by decide) (by decide) rfl,
    ← Rat.add_mul, rat_f_add 7 16 1 16 1 2 (by decide) (by decide) (by decide) rfl,
    rat_div_mul_assoc, Rat.one_mul] at htot
  exact htot

public theorem t2_conj_acc_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {h2Hi cj : BitVec 64} {j : Fin P.p} {w : Rat}
    (hwAbs : w.abs ≤ T2.M_w_v)
    (hh2Abs : (f64ValRat h2Hi).abs ≤ 2 * T2.M_conj_t2)
    (hcjLo : T2.toBwen.conjCoord j w ≤ f64ValRat cj)
    (hcjUb : f64ValRat cj ≤ T2.toBwen.conjCoord j w + T2.δ_conj_t2) :
    (f64ValRat h2Hi + f64ValRat cj).abs ≤ pow2Z 950 ∧
    ∀ h2New : BitVec 64,
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2New →
      f64ValRat h2New ≤ f64ValRat h2Hi + f64ValRat cj +
        4 * u64 * (f64ValRat h2Hi + f64ValRat cj).abs + 4 * eta64 →
      f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2New ∧
      f64ValRat h2New ≤ f64ValRat h2Hi + T2.toBwen.conjCoord j w +
        T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64 := by
  obtain ⟨_, _, _, _, _, _, hMwv0, _, _, _, _, _, _, _, hMh10, _, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hnn : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
      (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10
  have hbaseLe : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + 1 ≤
      T2.M_conj_t2 := by
    unfold Tier2DualGapRegime.M_conj_t2
    have h1 : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤
        T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 := by
      have h := rat_add_le_l (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β) hMh10
      rwa [Rat.add_zero] at h
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hnn; rw [Rat.one_mul] at hm
    exact rat_add_le_r (1 : Rat) (Rat.le_trans h1 hm)
  have h1c : (T2.toBwen.conjCoord j w).abs ≤ T2.M_conj_t2 := by
    have hgrow : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β ≤
        T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + 1 := by
      have h := rat_add_le_l (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β)
        (by decide : (0 : Rat) ≤ 1)
      rwa [Rat.add_zero] at h
    exact Rat.le_trans (t2_conj_coord_abs_le T2 j hwAbs) (Rat.le_trans hgrow hbaseLe)
  have hδcLe : T2.δ_conj_t2 ≤ T2.M_conj_t2 := by
    have h1 := Rat.le_trans (t2_δconj_small T2).1
      (Rat.mul_le_mul_of_nonneg_left hbaseLe (rat_f_nn 1 2 (by decide)))
    have h2 := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 1 2 1 (by decide) (by decide)) hMconj0
    rw [Rat.one_mul] at h2; exact Rat.le_trans h1 h2
  have hcjAbs : (f64ValRat cj).abs ≤ 2 * T2.M_conj_t2 := by
    rw [rat_abs_le_iff] at h1c ⊢
    have h2m : T2.M_conj_t2 + T2.M_conj_t2 = 2 * T2.M_conj_t2 := rat_add_self _
    have hlo : -(2 * T2.M_conj_t2) ≤ -T2.M_conj_t2 :=
      rat_neg_le_neg (by rw [← h2m]; have h := rat_add_le_l T2.M_conj_t2 hMconj0
                         rwa [Rat.add_zero] at h)
    exact ⟨Rat.le_trans hlo (Rat.le_trans h1c.1 hcjLo),
      Rat.le_trans hcjUb (h2m ▸ rat_add_le_add h1c.2 hδcLe)⟩
  have hsumAbs : (f64ValRat h2Hi + f64ValRat cj).abs ≤ 4 * T2.M_conj_t2 := by
    have hsum := rat_add_le_add hh2Abs hcjAbs
    rw [← Rat.add_mul, rat_nadd 2 2 4 rfl] at hsum
    exact Rat.le_trans (rat_abs_add_le (f64ValRat h2Hi) (f64ValRat cj)) hsum
  have h950 : (f64ValRat h2Hi + f64ValRat cj).abs ≤ pow2Z 950 :=
    Rat.le_trans hsumAbs
      (Rat.le_trans (pow2Z_mul_const_le (c := 764) 2 4 rfl rfl hMconj762)
        (pow2Z_le_of_le (by decide)))
  refine ⟨h950, fun h2New hGe hLe => ⟨hGe, ?_⟩⟩
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumAbs
    (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Rat.le_of_lt u64_pos))
  rw [← Rat.mul_assoc, rat_mul_right_comm 4 u64 4, rat_nmul 4 4 16 rfl] at h4s
  have hstep := rat_add_le_r (4 * eta64) (rat_add_le_add (rat_add_le_l (f64ValRat h2Hi) hcjUb) h4s)
  rw [← Rat.add_assoc (f64ValRat h2Hi)] at hstep
  exact Rat.le_trans hLe hstep

private theorem rat_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_sq_add_le_two_sq (a b : Rat) : ratSq (a + b) ≤ 2 * ratSq a + 2 * ratSq b := by
  have hnn := ratSq_nonneg (a - b)
  have hid : ratSq (a + b) + ratSq (a - b) = 2 * ratSq a + 2 * ratSq b := by
    unfold ratSq
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, rat_sub_mul, rat_mul_sub, rat_mul_sub,
      Rat.mul_comm b a, ← rat_nadd 1 1 2 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]
    have aux : ∀ x y z : Rat, (x + y + (y + z)) + (x - y - (y - z)) = (x + x) + (z + z) :=
      fun x y z => by
        rw [Rat.sub_eq_add_neg (x - y), Rat.sub_eq_add_neg y z, Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg x y, ← Rat.add_assoc (x + -y) (-y) z,
          ← Rat.add_assoc (x + y) y z, Rat.add_comm (x + -y + -y) z,
          ← Rat.add_assoc (x + y + y + z) z, Rat.add_assoc (x + y + y) z z,
          Rat.add_assoc (x + y + y) (z + z),
          Rat.add_comm (z + z) (x + -y + -y), ← Rat.add_assoc (x + y + y) (x + -y + -y),
          ← Rat.add_assoc (x + y + y) (x + -y), ← Rat.add_assoc (x + y + y) x,
          rat_add_right_comm (x + y) y x, rat_add_right_comm x y x,
          Rat.add_assoc (x + x + y) y (-y), Rat.add_neg_cancel, Rat.add_zero,
          Rat.add_assoc (x + x) y (-y), Rat.add_neg_cancel, Rat.add_zero]
    exact aux (a * a) (a * b) (b * b)
  have h := rat_add_le_l (ratSq (a + b)) hnn
  rwa [Rat.add_zero, hid] at h

private theorem rat_sq_sub_le_two_sq (a b : Rat) : ratSq (a - b) ≤ 2 * ratSq a + 2 * ratSq b := by
  rw [Rat.sub_eq_add_neg, ← rat_sq_neg b]
  exact rat_sq_add_le_two_sq a (-b)

private theorem t2_col_normSq_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P) (j : Fin P.p) :
    normSq (P.col j) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
  unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
  exact finSum_le fun i => rat_sq_le_sq_of_abs_le
    (by rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i j)

private theorem t2_resLip_normSq {P : UnifiedProb} (T2 : Tier2DualGapRegime P) (β : RVec P.p) :
    normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
  unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
  have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
      (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
      finSum (fun _ : Fin P.n => (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
    refine finSum_le fun i => ?_
    have heq : (P.y i - finSum (fun k => P.X i k * β k)) -
        (P.y i - finSum (fun k => P.X i k * T2.βstar k)) =
        -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
      have hsub : ∀ y a b : Rat, (y - a) - (y - b) = -(a - b) := fun y a b => by
        rw [Rat.sub_eq_add_neg (y - a), Rat.sub_eq_add_neg y b, Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg y a, ← Rat.add_assoc, rat_add_right_comm y (-a) (-y),
          Rat.add_neg_cancel, Rat.zero_add, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      unfold dot vecSub
      rw [hsub, ← finSum_sub]
      congr 1; exact finSum_congr fun k => (rat_mul_sub (P.X i k) (β k) (T2.βstar k)).symm
    rw [heq, rat_sq_neg]
    have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
    have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
      unfold normSq; rw [← finSum_const (n := P.p)]
      exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i k)
    exact Rat.le_trans hcsi (Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg _))
  rw [finSum_const, ← Rat.mul_assoc, ← Rat.mul_assoc] at h1
  exact h1

/-- **Per-Coordinate Tier-2 KKT Perturbation Inequality (`<= std3`):**
Combines `tier2_kkt_stationarity` + `UnifiedProb.optConjCoord_quad_perturb` + Cauchy-Schwarz! -/
public theorem t2_coord_kkt_perturb {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (jF : Fin P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (β : RVec P.p) (θ : RVec P.n) (u_j : Rat) :
    P.penCoord jF (T2.βstar jF) + T2.toBwen.conjCoord jF (P.xtVec θ jF - u_j) -
        T2.βstar jF * P.xtVec θ jF ≤
      -(u_j * T2.βstar jF) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      ratSq (u_j - tier2KktSplit P T2.βstar T2.sStar gF jF) / T2.R.ρMin := by
  let v := P.xtVec θ jF
  let vstar := P.xtVec (P.res T2.βstar) jF
  let ustar := tier2KktSplit P T2.βstar T2.sStar gF jF
  have hkkt := tier2_kkt_stationarity P T2.hρPos T2.hsc gF jF hj0 hj1
  have hpert := P.optConjCoord_quad_perturb jF (T2.hρPos jF) (w := v - u_j) hkkt
  rw [← T2.conjCoord_eq_optConjCoord jF (v - u_j)] at hpert
  have hρMin := T2.R.hρMinPos; have hρLo := T2.R.hrhoLo jF
  have hsplit : ratSq ((v - u_j) - (vstar - ustar)) / (2 * P.rho jF) ≤
      ratSq (v - vstar) / T2.R.ρMin + ratSq (u_j - ustar) / T2.R.ρMin := by
    have hre : (v - u_j) - (vstar - ustar) = (v - vstar) - (u_j - ustar) := by
      rw [Rat.sub_eq_add_neg (v - u_j), Rat.sub_eq_add_neg vstar ustar, Rat.neg_add, Rat.neg_neg,
        Rat.sub_eq_add_neg v u_j, Rat.sub_eq_add_neg (v - vstar), Rat.sub_eq_add_neg v vstar,
        Rat.sub_eq_add_neg u_j ustar, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc v (-u_j), Rat.add_left_comm (-u_j) (-vstar) ustar,
        ← Rat.add_assoc v (-vstar)]
    have h2 : ratSq ((v - u_j) - (vstar - ustar)) ≤ 2 * ratSq (v - vstar) +
        2 * ratSq (u_j - ustar) := hre ▸ rat_sq_sub_le_two_sq (v - vstar) (u_j - ustar)
    have hdiv1 := rat_div_le_div_of_nonneg_right h2
      (rat_mul_pos (by decide : (0 : Rat) < 2) (T2.hρPos jF))
    have hdiv2 := Rat.mul_le_mul_of_nonneg_left
      (rat_one_div_le_one_div (rat_mul_pos (by decide : (0 : Rat) < 2) hρMin)
        (Rat.mul_le_mul_of_nonneg_left hρLo (by decide : (0 : Rat) ≤ 2)))
      (Rat.add_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (v - vstar)))
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (ratSq_nonneg (u_j - ustar))))
    have heq1 : (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) * (1 / (2 * P.rho jF)) =
        (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) / (2 * P.rho jF) := by
      rw [rat_mul_div_assoc, Rat.mul_one]
    have hne2 : (2 : Rat) ≠ 0 := by decide
    have h2div : ∀ x : Rat, (2 * x) * (1 / (2 * T2.R.ρMin)) = x / T2.R.ρMin := fun x => by
      have hinv : (2 * T2.R.ρMin)⁻¹ = (2 : Rat)⁻¹ * T2.R.ρMin⁻¹ := by
        have h := rat_div_mul_div 1 2 1 T2.R.ρMin
        rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
          Rat.one_mul] at h
        exact h.symm
      rw [rat_mul_div_assoc, Rat.mul_one, Rat.div_def, hinv,
        Rat.mul_assoc 2 x, rat_mul_left_comm x (2 : Rat)⁻¹ T2.R.ρMin⁻¹,
        ← Rat.mul_assoc 2 (2 : Rat)⁻¹, Rat.mul_inv_cancel 2 hne2, Rat.one_mul, ← Rat.div_def]
    have heq2 : (2 * ratSq (v - vstar) + 2 * ratSq (u_j - ustar)) * (1 / (2 * T2.R.ρMin)) =
        ratSq (v - vstar) / T2.R.ρMin + ratSq (u_j - ustar) / T2.R.ρMin := by
      rw [Rat.add_mul, h2div, h2div]
    rw [heq1, heq2] at hdiv2; exact Rat.le_trans hdiv1 hdiv2
  have hvDiff : ratSq (v - vstar) ≤
      2 * (P.n : Rat) * ratSq T2.R.M_X *
        (normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
    have hlin : v - vstar = dot (P.col jF) (vecSub θ (P.res T2.βstar)) := by
      dsimp only [v, vstar]; unfold UnifiedProb.xtVec dot vecSub
      rw [← finSum_sub]; exact finSum_congr fun i => (rat_mul_sub _ _ _).symm
    have hcs := cauchy_schwarz_sq (P.col jF) (vecSub θ (P.res T2.βstar))
    rw [← hlin] at hcs
    have hcol := t2_col_normSq_le T2 jF
    have hresTri : normSq (vecSub θ (P.res T2.βstar)) ≤
        2 * normSq (vecSub θ (P.res β)) + 2 * normSq (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold normSq vecSub; rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun i => ?_
      have heq : θ i - P.res T2.βstar i =
          (θ i - P.res β i) + (P.res β i - P.res T2.βstar i) := by
        rw [Rat.sub_eq_add_neg (θ i) (P.res β i), Rat.sub_eq_add_neg (P.res β i),
          Rat.add_assoc (θ i), ← Rat.add_assoc (-P.res β i) (P.res β i), Rat.neg_add_cancel,
          Rat.zero_add, ← Rat.sub_eq_add_neg]
      rw [heq]; exact rat_sq_add_le_two_sq _ _
    have hresLip := t2_resLip_normSq T2 β
    have hresTot : normSq (vecSub θ (P.res T2.βstar)) ≤
        2 * normSq (vecSub θ (P.res β)) +
          2 * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) :=
      Rat.le_trans hresTri (rat_add_le_l _ (Rat.mul_le_mul_of_nonneg_left hresLip (by decide)))
    have hmul := rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresTot
    have hdist : (P.n : Rat) * ratSq T2.R.M_X *
        (2 * normSq (vecSub θ (P.res β)) +
          2 * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        2 * (P.n : Rat) * ratSq T2.R.M_X *
          (normSq (vecSub θ (P.res β)) +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
      rw [← Rat.mul_add 2, rat_mul_left_comm ((P.n : Rat) * ratSq T2.R.M_X) 2,
        ← Rat.mul_assoc 2 ((P.n : Rat) * ratSq T2.R.M_X), ← Rat.mul_assoc 2 (P.n : Rat)]
    rw [hdist] at hmul; exact Rat.le_trans hcs hmul
  have hvDiv : ratSq (v - vstar) / T2.R.ρMin ≤
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by
    have h1 := rat_div_le_div_of_nonneg_right hvDiff hρMin
    have hnnA : 0 ≤ (P.n : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
    have hnnB : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have hle : 2 * (P.n : Rat) * ratSq T2.R.M_X *
        (normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) ≤
        4 * (P.n : Rat) * ratSq T2.R.M_X * (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) *
          (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by
      have ha1 : normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) ≤
          (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) *
            (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.mul_add]
        have hL : normSq (vecSub θ (P.res β)) ≤
            normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β)) := by
          have h := rat_add_le_r (normSq (vecSub θ (P.res β))) (normSq_nonneg (vecSub β T2.βstar))
          rwa [Rat.zero_add] at h
        have hR : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) ≤
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub θ (P.res β)) := by
          have h := rat_add_le_l
            ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar))
            (Rat.mul_nonneg hnnB (normSq_nonneg (vecSub θ (P.res β))))
          rwa [Rat.add_zero] at h
        exact rat_add_le_add hL hR
      have h24 : 2 * (P.n : Rat) * ratSq T2.R.M_X ≤ 4 * (P.n : Rat) * ratSq T2.R.M_X := by
        rw [Rat.mul_assoc 2, Rat.mul_assoc 4]
        exact Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 4) hnnA
      have hnnS : 0 ≤ normSq (vecSub θ (P.res β)) +
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) :=
        Rat.add_nonneg (normSq_nonneg _) (Rat.mul_nonneg hnnB (normSq_nonneg _))
      have hm := rat_mul_le_mul_nn
        (by rw [Rat.mul_assoc 2]; exact Rat.mul_nonneg (by decide) hnnA) hnnS h24 ha1
      rwa [← Rat.mul_assoc] at hm
    have h2 := rat_div_le_div_of_nonneg_right hle hρMin
    unfold Tier2DualGapRegime.C_coord_global
    rw [← rat_div_mul_assoc (4 * (P.n : Rat) * ratSq T2.R.M_X *
      (1 + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X))] at h2
    exact Rat.le_trans h1 h2
  dsimp only [v, vstar, ustar] at hpert hsplit hvDiv ⊢
  have hcomb := Rat.le_trans hpert (Rat.le_trans hsplit (rat_add_le_r _ hvDiv))
  have hsub := rat_add_le_l (-(u_j * T2.βstar jF)) hcomb
  have hreL : ∀ c p b v u ws : Rat,
      -(u * b) + (c - (ws * b - p) - b * (v - u - ws)) = p + c - b * v := fun c p b v u ws => by
    rw [rat_mul_sub b (v - u) ws, rat_mul_sub b v u, Rat.mul_comm ws b,
      Rat.sub_eq_add_neg (c - (b * ws - p)), Rat.sub_eq_add_neg c,
      Rat.sub_eq_add_neg (b * ws) p, Rat.sub_eq_add_neg (b * v - b * u),
      Rat.sub_eq_add_neg (b * v), Rat.neg_add, Rat.neg_neg, Rat.neg_add, Rat.neg_neg,
      Rat.neg_add, Rat.neg_neg, Rat.mul_comm b u, Rat.add_comm (-(u * b)),
      Rat.add_assoc (c + (-(b * ws) + p)), Rat.add_assoc (-(b * v)) (u * b) (b * ws),
      Rat.add_comm (u * b) (b * ws), ← Rat.add_assoc (-(b * v)),
      Rat.add_assoc (-(b * v) + b * ws) (u * b) (-(u * b)), Rat.add_neg_cancel, Rat.add_zero,
      Rat.add_comm (-(b * ws)) p, ← Rat.add_assoc c p (-(b * ws)),
      Rat.add_assoc (c + p) (-(b * ws)), Rat.add_comm (-(b * v)) (b * ws),
      ← Rat.add_assoc (-(b * ws)) (b * ws), Rat.neg_add_cancel, Rat.zero_add,
      Rat.add_comm c p, ← Rat.sub_eq_add_neg]
  rwa [hreL, ← Rat.add_assoc] at hsub

/-- **Universal Unconstrained Soft-Threshold Upper Bound on `conjCoord` (`<= std3`):**
For EVERY coordinate `j` and EVERY `w : Rat`, `conjCoord j w ≤ (softAsym(w))² / (2 ρ_j)`! -/
public theorem t2_optConjCoord_le_softSq_div_two_rho {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (j : Fin P.p) (w : Rat) :
    T2.toBwen.conjCoord j w ≤ ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) w) / (2 * P.rho j) := by
  rw [T2.conjCoord_eq_optConjCoord j w]; unfold UnifiedProb.optConjCoord
  let s := ratSoftAsym (P.lamPos j) (P.lamNeg j) w
  let z := optClamp (P.lo j) (P.hi j) (s / P.rho j)
  have hρ := T2.hρPos j; have hlp := P.hlamPos j; have hln := P.hlamNeg j
  have hlin : w * z - (P.lamPos j * ratPosPart z + P.lamNeg j * ratNegPart z) ≤ s.abs * z.abs := by
    have hs1 : w - P.lamPos j ≤ s.abs := by
      dsimp only [s]; unfold ratSoftAsym
      by_cases h1 : P.lamPos j < w
      · simp only [h1, ↓reduceIte]
        rw [rat_abs_of_nn (rat_sub_nonneg_of_le (Rat.le_of_lt h1))]; exact Rat.le_refl
      · have hle : w - P.lamPos j ≤ 0 := by
          have h := rat_sub_le_r (P.lamPos j) (rat_le_of_not_lt h1); rwa [Rat.sub_self] at h
        exact Rat.le_trans hle (rat_abs_nonneg _)
    have hs2 : -w - P.lamNeg j ≤ s.abs := by
      dsimp only [s]; unfold ratSoftAsym
      by_cases h1 : P.lamPos j < w
      · simp only [h1, ↓reduceIte]
        have hle : -w - P.lamNeg j ≤ 0 := by
          have h0 : 0 ≤ w + P.lamNeg j := Rat.add_nonneg (Rat.le_trans hlp (Rat.le_of_lt h1)) hln
          have hn := rat_neg_le_neg h0
          rwa [Rat.neg_zero, Rat.neg_add, ← Rat.sub_eq_add_neg] at hn
        exact Rat.le_trans hle (rat_abs_nonneg _)
      · by_cases h2 : w < -P.lamNeg j
        · simp only [h1, h2, ↓reduceIte]
          have hneg : w + P.lamNeg j ≤ 0 := by
            have h := rat_add_le_r (P.lamNeg j) (Rat.le_of_lt h2)
            rwa [Rat.neg_add_cancel] at h
          have hnneg : ¬ 0 ≤ w + P.lamNeg j := fun h0 => by
            have h0' : w + P.lamNeg j = 0 := Rat.le_antisymm hneg h0
            have hw : w = -P.lamNeg j := by
              have := congrArg (· - P.lamNeg j) h0'
              rwa [Rat.add_sub_cancel, rat_zero_sub] at this
            exact Rat.lt_irrefl (hw ▸ h2)
          rw [rat_abs_eq, ite_eq_right hnneg, Rat.neg_add, ← Rat.sub_eq_add_neg]; exact Rat.le_refl
        · simp only [h1, h2, ↓reduceIte]
          have hle : -w - P.lamNeg j ≤ 0 := by
            have h := rat_neg_le_neg (rat_le_of_not_lt h2)
            rw [Rat.neg_neg] at h
            have h' := rat_sub_le_r (P.lamNeg j) h; rwa [Rat.sub_self] at h'
          exact Rat.le_trans hle (rat_abs_nonneg _)
    unfold ratPosPart ratNegPart
    by_cases hz : 0 ≤ z
    · rw [rat_abs_of_nn hz]
      have hm := Rat.mul_le_mul_of_nonneg_right hs1 hz
      rw [rat_sub_mul, Rat.mul_comm (P.lamPos j) z] at hm
      by_cases hz0 : z ≤ 0
      · have hzEq : z = 0 := Rat.le_antisymm hz0 hz
        rw [hzEq, ite_eq_left Rat.le_refl, ite_eq_left Rat.le_refl, Rat.neg_zero,
          Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, rat_sub_zero]
        exact Rat.le_refl
      · rw [ite_eq_left hz, ite_eq_right hz0, Rat.mul_zero, Rat.add_zero]
        rwa [Rat.mul_comm z (P.lamPos j)] at hm
    · have hzNeg : z ≤ 0 := Rat.le_of_lt (rat_lt_of_not_le hz)
      rw [rat_abs_eq z, ite_eq_right hz, ite_eq_right hz, ite_eq_left hzNeg,
        Rat.mul_zero, Rat.zero_add]
      have hnz : 0 ≤ -z := by have h := rat_neg_le_neg hzNeg; rwa [Rat.neg_zero] at h
      have hm := Rat.mul_le_mul_of_nonneg_right hs2 hnz
      rw [rat_sub_mul, Rat.neg_mul, Rat.mul_neg w z, Rat.neg_neg] at hm
      exact hm
  have hquad : s.abs * z.abs - (P.rho j / 2) * ratSq z ≤ ratSq s / (2 * P.rho j) := by
    have hsq := ratSq_nonneg (s.abs - P.rho j * z.abs)
    have h2ρPos : 0 < 2 * P.rho j := rat_mul_pos (by decide) hρ
    have hdiv := rat_div_nonneg hsq h2ρPos
    have hne : 2 * P.rho j ≠ 0 := fun h => Rat.lt_irrefl (h ▸ h2ρPos)
    have hsEq : ratSq s.abs = ratSq s := rat_abs_sq s
    have hzEq : ratSq z.abs = ratSq z := rat_abs_sq z
    have hid : ratSq (s.abs - P.rho j * z.abs) / (2 * P.rho j) =
        ratSq s / (2 * P.rho j) - (s.abs * z.abs - (P.rho j / 2) * ratSq z) := by
      have hmul : ratSq (s.abs - P.rho j * z.abs) =
          (ratSq s / (2 * P.rho j) - (s.abs * z.abs - (P.rho j / 2) * ratSq z)) *
            (2 * P.rho j) := by
        rw [rat_sub_mul, rat_div_mul_assoc, rat_mul_div_cancel_right hne, rat_sub_mul,
          ← hsEq, ← hzEq]
        unfold ratSq
        have h1 : (P.rho j / 2) * (z.abs * z.abs) * (2 * P.rho j) =
            (P.rho j * z.abs) * (P.rho j * z.abs) := by
          rw [Rat.div_def, Rat.mul_assoc (P.rho j) (2 : Rat)⁻¹,
            Rat.mul_assoc (P.rho j) ((2 : Rat)⁻¹ * (z.abs * z.abs)),
            Rat.mul_assoc (2 : Rat)⁻¹ (z.abs * z.abs),
            rat_mul_left_comm (2 : Rat)⁻¹ (z.abs * z.abs) (2 * P.rho j),
            ← Rat.mul_assoc (2 : Rat)⁻¹ 2, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul,
            ← Rat.mul_assoc (P.rho j) (z.abs * z.abs), ← Rat.mul_assoc (P.rho j) z.abs z.abs,
            rat_mul_right_comm (P.rho j * z.abs) z.abs (P.rho j), Rat.mul_assoc (P.rho j * z.abs)]
        have h2 : s.abs * z.abs * (2 * P.rho j) =
            s.abs * (P.rho j * z.abs) + (P.rho j * z.abs) * s.abs := by
          rw [← rat_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul, Rat.mul_add,
            Rat.mul_assoc s.abs z.abs (P.rho j), Rat.mul_comm z.abs (P.rho j),
            Rat.mul_comm s.abs (P.rho j * z.abs), Rat.mul_comm (P.rho j * z.abs) s.abs]
        have h3 : ∀ a b c d : Rat, (a - b) - (c - d) = a - ((b + c) - d) := fun a b c d => by
          rw [Rat.sub_eq_add_neg (a - b), Rat.sub_eq_add_neg c d, Rat.neg_add, Rat.neg_neg,
            Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg a, Rat.sub_eq_add_neg (b + c),
            Rat.neg_add, Rat.neg_neg, Rat.neg_add, Rat.add_assoc a (-b), Rat.add_assoc (-b) (-c) d]
        rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, h1, h2, h3]
      rw [hmul, rat_mul_div_cancel_right hne]
    rw [hid] at hdiv; exact rat_le_of_sub_nonneg hdiv
  change w * z - P.penCoord j z ≤ _; unfold UnifiedProb.penCoord
  rw [← rat_sub_sub_eq_sub_add]
  exact Rat.le_trans (rat_sub_le_r _ hlin) hquad

/-- **Exact Identification Margin Bound on `|v_j - v*_j|` (`<= std3`):** -/
public theorem t2_v_err_le_ident {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {θ : RVec P.n}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (j : Fin P.p) :
    (P.xtVec θ j - P.xtVec (P.res T2.βstar) j).abs ≤ T2.δ_sc / 8 + T2.R.δ_drift := by
  have hδPos := T2.hsc.1
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hnpNN : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
  have hLsumNN : 0 ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
      (P.p : Rat) * T2.R.M_w + 1 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt T2.R.hLmaxPos) hnpNN)
      (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw)) (by decide)
  have hLhalfGe : T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
      (P.p : Rat) * T2.R.M_w + 1 ≤ T2.L_ident / 2 := by
    unfold Tier2DualGapRegime.L_ident
    rw [rat_mul_div_cancel_left (by decide : (2 : Rat) ≠ 0)]
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 hLsumNN
    rwa [Rat.one_mul] at hm
  have hLPos : 0 < T2.L_ident := by
    have h1 : (1 : Rat) ≤ T2.L_ident / 2 := Rat.le_trans
      (by have h := rat_add_le_r (1 : Rat)
            (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt T2.R.hLmaxPos) hnpNN)
              (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw))
          rwa [Rat.zero_add] at h) hLhalfGe
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Rat) ≤ 2)
    rw [Rat.one_mul, rat_div_mul_assoc, rat_mul_div_cancel_right (by decide : (2 : Rat) ≠ 0)] at h2
    exact rat_lt_of_lt_of_le (by decide : (0 : Rat) < 2) h2
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
        ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _
      by_cases h : ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact Rat.le_refl
    exact Rat.le_trans hβNear hmin
  have h1 : (P.xtVec θ j - P.xtVec (P.res β) j).abs ≤ T2.R.δ_drift := by
    have heq : P.xtVec θ j - P.xtVec (P.res β) j =
        finSum (fun i : Fin P.n => P.X i j * (θ i - P.res β i)) := by
      unfold UnifiedProb.xtVec UnifiedProb.col dot; rw [← finSum_sub]
      exact finSum_congr fun i => (rat_mul_sub _ _ _).symm
    rw [heq]
    have ha := finSum_abs_le_l1 (fun i : Fin P.n => P.X i j * (θ i - P.res β i))
    unfold l1Norm at ha
    have hb : finSum (fun i : Fin P.n => (P.X i j * (θ i - P.res β i)).abs) ≤
        finSum (fun _ : Fin P.n => T2.R.M_X * T2.R.δ_r0) :=
      finSum_le fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j) (hθNear i)
    rw [finSum_const, ← Rat.mul_assoc] at hb
    have hdr : T2.R.δ_r0 ≤ T2.R.δ_rMax := by
      unfold Tier2BlockRegime.δ_r0 Tier2BlockRegime.δ_rMax
      have hA := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 12)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_r_nonneg))
      have hB := Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 6)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos))
      simp only [← Rat.mul_assoc] at hA hB
      exact rat_add_le_add hA hB
    have h2 := Rat.mul_le_mul_of_nonneg_left hdr
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) T2.R.hMX)
    unfold Tier2BlockRegime.δ_drift
    exact Rat.le_trans ha (Rat.le_trans hb h2)
  have h2 : (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j).abs ≤ T2.δ_sc / 8 := by
    have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res β) (P.res T2.βstar))
    have hlin : P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j =
        dot (P.col j) (vecSub (P.res β) (P.res T2.βstar)) := by
      unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => (rat_mul_sub _ _ _).symm
    rw [← hlin] at hcs
    have hcol := t2_col_normSq_le T2 j
    have hresLip := t2_resLip_normSq T2 β
    have hcoeff : (P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤
        ratSq (T2.L_ident / 2) := by
      have hnp : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
        have hstep1 : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤
            T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
          have h := rat_add_le_r ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)
            (Rat.le_of_lt T2.R.hLmaxPos)
          rwa [Rat.zero_add] at h
        have hstep2 : T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤
            T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
              (P.p : Rat) * T2.R.M_w + 1 := by
          have h := rat_add_le_l (T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)
            (Rat.add_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw)
              (by decide : (0 : Rat) ≤ 1))
          rwa [Rat.add_zero, ← Rat.add_assoc] at h
        exact Rat.le_trans hstep1 (Rat.le_trans hstep2 hLhalfGe)
      have hnX : (P.n : Rat) * ratSq T2.R.M_X ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
        have hm := Rat.mul_le_mul_of_nonneg_right hp1
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X))
        rwa [Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm (P.p : Rat) (P.n : Rat)] at hm
      have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn hnpNN, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hLPos) (by decide))]
          exact hnp)
      have hm := Rat.mul_le_mul_of_nonneg_right hnX hnpNN
      exact Rat.le_trans hm hsq
    have hsqUb : ratSq (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j) ≤
        ratSq (T2.δ_sc / 8) := by
      have hm1 := rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip
      rw [← Rat.mul_assoc ((P.n : Rat) * ratSq T2.R.M_X)] at hm1
      have h1NN := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X)
      have hm2 := rat_mul_le_mul_nn (Rat.mul_nonneg h1NN hnpNN) (normSq_nonneg _) hcoeff hNear2
      have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
          ratSq (T2.δ_sc / 8) := by
        have hne : T2.L_ident ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hLPos)
        have hstep : (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
          rw [rat_div_mul_div, Rat.mul_comm 4 T2.L_ident, ← Rat.mul_assoc 2 T2.L_ident,
            Rat.mul_comm 2 T2.L_ident, Rat.mul_assoc T2.L_ident 2 4, rat_nmul 2 4 8 rfl,
            ← rat_div_mul_div T2.L_ident T2.L_ident T2.δ_sc 8,
            Rat.div_def T2.L_ident, Rat.mul_inv_cancel _ hne, Rat.one_mul]
        unfold ratSq
        rw [Rat.mul_assoc (T2.L_ident / 2), rat_mul_left_comm (T2.L_ident / 2) (T2.δ_sc / _),
          ← Rat.mul_assoc (T2.L_ident / 2), hstep]
      rw [hcan] at hm2
      exact Rat.le_trans hcs (Rat.le_trans hm1 hm2)
    exact rat_le_of_sq_le (rat_abs_nonneg _) (rat_div_nonneg (Rat.le_of_lt hδPos) (by decide))
      (by rw [rat_abs_sq]; exact hsqUb)
  have htri := rat_abs_add_le
    (P.xtVec θ j - P.xtVec (P.res β) j) (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j)
  have htel : (P.xtVec θ j - P.xtVec (P.res β) j) +
      (P.xtVec (P.res β) j - P.xtVec (P.res T2.βstar) j) =
      P.xtVec θ j - P.xtVec (P.res T2.βstar) j := by
    rw [Rat.sub_eq_add_neg (P.xtVec θ j), Rat.sub_eq_add_neg (P.xtVec (P.res β) j),
      Rat.add_assoc, ← Rat.add_assoc (-P.xtVec (P.res β) j), Rat.neg_add_cancel, Rat.zero_add,
      ← Rat.sub_eq_add_neg]
  rw [htel] at htri
  rw [Rat.add_comm (T2.δ_sc / 8)]
  exact Rat.le_trans htri (rat_add_le_add h1 h2)

/-- Rounding bound for `vm = 0.5 * (v_lo + v_hi)` inside Case 3 / Case 5b (`<= std3`). -/
public theorem t2_vmid_err {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {v : Rat} {vLo vHi : BitVec 64}
    (hvloF : f64IsFinite vLo = true) (hvhiF : f64IsFinite vHi = true)
    (hvAbs : v.abs ≤ T2.boxReg.M_dual_v) (hvLo : f64ValRat vLo ≤ v) (hvHi : v ≤ f64ValRat vHi)
    (hWidth : f64ValRat vHi - f64ValRat vLo ≤ 2 * T2.boxReg.δ_dual_v) :
    f64IsFinite (f64Add vLo vHi) = true ∧
    f64IsFinite (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) = true ∧
    (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v).abs ≤ T2.δ_w_v ∧
    (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi))).abs ≤ T2.M_w_v := by
  obtain ⟨_, _, _, _, hMu0, _, hMwv0, hMwv347, _, _, _, _, _, _, _, _, _, _⟩ := t2_pow2_bounds T2
  have hδLe := t2_δdv_le_half_Mwv T2
  have hMdv0 := T2.boxReg.M_dual_v_nonneg
  have hMdvLe : T2.boxReg.M_dual_v ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v
    have h := rat_add_le_l T2.boxReg.M_dual_v (Rat.add_nonneg hMu0 (by decide : (0 : Rat) ≤ 1))
    rwa [Rat.add_zero, ← Rat.add_assoc] at h
  have hMw1 : (1 : Rat) ≤ T2.M_w_v := by
    unfold Tier2DualGapRegime.M_w_v
    have h := rat_add_le_r (1 : Rat) (Rat.add_nonneg hMdv0 hMu0)
    rwa [Rat.zero_add] at h
  have hsumAbs : (f64ValRat vLo + f64ValRat vHi).abs ≤ 3 * T2.M_w_v := by
    have h1 := rat_abs_add_le (2 * v) ((f64ValRat vLo - v) + (f64ValRat vHi - v))
    have heq : 2 * v + ((f64ValRat vLo - v) + (f64ValRat vHi - v)) =
        f64ValRat vLo + f64ValRat vHi := by
      rw [← rat_nadd 1 1 2 rfl, Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg (f64ValRat vLo),
        Rat.sub_eq_add_neg (f64ValRat vHi), Rat.add_assoc v v,
        ← Rat.add_assoc v (f64ValRat vLo + -v), Rat.add_comm (f64ValRat vLo) (-v),
        ← Rat.add_assoc v (-v), Rat.add_neg_cancel, Rat.zero_add,
        Rat.add_comm (f64ValRat vHi) (-v), ← Rat.add_assoc (f64ValRat vLo) (-v),
        Rat.add_comm (f64ValRat vLo) (-v), Rat.add_assoc (-v), ← Rat.add_assoc v (-v),
        Rat.add_neg_cancel, Rat.zero_add]
    rw [heq] at h1
    have h2 : ((f64ValRat vLo - v) + (f64ValRat vHi - v)).abs ≤ 2 * T2.boxReg.δ_dual_v := by
      rw [rat_abs_le_iff]
      have hlo : -(2 * T2.boxReg.δ_dual_v) ≤ (f64ValRat vLo - v) + (f64ValRat vHi - v) := by
        have hs := rat_add_le_l (f64ValRat vLo - v) (rat_sub_nonneg_of_le hvHi)
        rw [Rat.add_zero] at hs
        have hneg := rat_neg_le_neg (Rat.le_trans (rat_sub_le_r (f64ValRat vLo) hvHi) hWidth)
        rw [rat_neg_sub] at hneg
        exact Rat.le_trans hneg hs
      have hhi : (f64ValRat vLo - v) + (f64ValRat vHi - v) ≤ 2 * T2.boxReg.δ_dual_v := by
        have hs := rat_add_le_r (f64ValRat vHi - v)
          (by have h := rat_sub_le_r v hvLo; rwa [Rat.sub_self] at h)
        rw [Rat.zero_add] at hs
        exact Rat.le_trans hs (Rat.le_trans (rat_sub_le_l (f64ValRat vHi) hvLo) hWidth)
      exact ⟨hlo, hhi⟩
    have h3 : (2 * v).abs ≤ 2 * T2.M_w_v := by
      rw [rat_abs_mul, rat_abs_of_nn (by decide : (0 : Rat) ≤ 2)]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hvAbs hMdvLe) (by decide)
    have hsum := rat_add_le_add h3 (Rat.le_trans h2 hδLe)
    rw [show 2 * T2.M_w_v + T2.M_w_v = 3 * T2.M_w_v from by
      conv => lhs; rhs; rw [← Rat.one_mul T2.M_w_v]
      rw [← Rat.add_mul, rat_nadd 2 1 3 rfl]] at hsum
    exact Rat.le_trans h1 hsum
  have h3Mw950 : 3 * T2.M_w_v ≤ pow2Z 950 := by
    have h34 : 3 * T2.M_w_v ≤ 4 * T2.M_w_v :=
      Rat.mul_le_mul_of_nonneg_right (by decide : (3 : Rat) ≤ 4) hMwv0
    exact Rat.le_trans h34
      (Rat.le_trans (pow2Z_mul_const_le (c := 349) 2 4 rfl rfl hMwv347)
        (pow2Z_le_of_le (by decide)))
  obtain ⟨_, haddNO⟩ := fadd_nearestOrOverflow hvloF hvhiF
  have haddF : f64IsFinite (f64Add vLo vHi) = true :=
    f64IsFinite_of_nearestOrOverflow_lt haddNO (pow2Z_le_lt_maxFinP_1000
      (Rat.le_trans hsumAbs h3Mw950) (by decide))
  have haddErr := fadd_mixedRnErr hvloF hvhiF haddF
  unfold MixedRnErr at haddErr
  have haddAbs : (f64ValRat (f64Add vLo vHi)).abs ≤ 4 * T2.M_w_v := by
    have htri := rat_abs_add_le (f64ValRat vLo + f64ValRat vHi)
      (f64ValRat (f64Add vLo vHi) - (f64ValRat vLo + f64ValRat vHi))
    rw [Rat.add_comm (f64ValRat vLo + f64ValRat vHi), Rat.sub_add_cancel] at htri
    have hu : u64 ≤ 1 / 4 := by
      unfold u64; rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    have he : eta64 ≤ 1 / 4 := by
      unfold eta64; rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
      exact pow2Z_le_of_le (by decide)
    have hm := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right hu (rat_abs_nonneg (f64ValRat vLo + f64ValRat vHi)))
      (Rat.mul_le_mul_of_nonneg_left hsumAbs (rat_f_nn 1 4 (by decide)))
    rw [← Rat.mul_assoc, rat_f_mul_i 1 4 3 3 4 (by decide) (by decide) rfl] at hm
    have heM : eta64 ≤ (1 / 4) * T2.M_w_v := by
      have h := Rat.mul_le_mul_of_nonneg_left hMw1 (rat_f_nn 1 4 (by decide))
      rw [Rat.mul_one] at h; exact Rat.le_trans he h
    have herr4 := Rat.le_trans haddErr (rat_add_le_add hm heM)
    rw [← Rat.add_mul, rat_f_add 3 4 1 4 1 1 (by decide) (by decide) (by decide) rfl,
      rat_div_one, Rat.one_mul] at herr4
    have htot := rat_add_le_add hsumAbs herr4
    rw [show 3 * T2.M_w_v + T2.M_w_v = 4 * T2.M_w_v from by
      conv => lhs; rhs; rw [← Rat.one_mul T2.M_w_v]
      rw [← Rat.add_mul, rat_nadd 3 1 4 rfl]] at htot
    exact Rat.le_trans htri htot
  have hhalfAbs : (f64ValRat 0x3FE0000000000000#64 * f64ValRat (f64Add vLo vHi)).abs ≤
      2 * T2.M_w_v := by
    rw [f64ValRat_half, rat_abs_mul, rat_abs_of_nn (rat_f_nn 1 2 (by decide))]
    have h := Rat.mul_le_mul_of_nonneg_left haddAbs (rat_f_nn 1 2 (by decide))
    rwa [← Rat.mul_assoc, rat_f_mul_i 1 2 4 2 1 (by decide) (by decide) rfl, rat_div_one] at h
  obtain ⟨_, hmulNO⟩ := fmul_nearestOrOverflow f64IsFinite_half haddF
  have hmulF : f64IsFinite (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hmulNO (pow2Z_le_lt_maxFinP_1000
      (Rat.le_trans hhalfAbs (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 3) hMwv0) h3Mw950)) (by decide))
  have hmulErr := fmul_mixedRnErr f64IsFinite_half haddF hmulF
  unfold MixedRnErr at hmulErr
  rw [f64ValRat_half] at hmulErr
  have herr : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v).abs ≤ T2.δ_w_v := by
    have hmid : ((1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v).abs ≤ T2.boxReg.δ_dual_v := by
      have hre : (1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v =
          (1 / 2 : Rat) * ((f64ValRat vLo - v) + (f64ValRat vHi - v)) := by
        rw [Rat.mul_add (1 / 2 : Rat) (f64ValRat vLo),
          Rat.mul_add (1 / 2 : Rat) (f64ValRat vLo - v),
          rat_mul_sub, rat_mul_sub,
          Rat.sub_eq_add_neg ((1 / 2 : Rat) * f64ValRat vLo),
          Rat.sub_eq_add_neg ((1 / 2 : Rat) * f64ValRat vHi),
          Rat.add_assoc ((1 / 2 : Rat) * f64ValRat vLo),
          Rat.add_left_comm (-((1 / 2 : Rat) * v)) ((1 / 2 : Rat) * f64ValRat vHi),
          ← Rat.add_assoc ((1 / 2 : Rat) * f64ValRat vLo),
          ← Rat.neg_add, ← Rat.add_mul,
          rat_f_add 1 2 1 2 1 1 (by decide) (by decide) (by decide) rfl,
          rat_div_one, Rat.one_mul, ← Rat.sub_eq_add_neg]
      rw [hre, rat_abs_mul, rat_abs_of_nn (rat_f_nn 1 2 (by decide))]
      have h2 : ((f64ValRat vLo - v) + (f64ValRat vHi - v)).abs ≤ 2 * T2.boxReg.δ_dual_v := by
        rw [rat_abs_le_iff]
        have hlo : -(2 * T2.boxReg.δ_dual_v) ≤ (f64ValRat vLo - v) + (f64ValRat vHi - v) := by
          have hs := rat_add_le_l (f64ValRat vLo - v) (rat_sub_nonneg_of_le hvHi)
          rw [Rat.add_zero] at hs
          have hneg := rat_neg_le_neg (Rat.le_trans (rat_sub_le_r (f64ValRat vLo) hvHi) hWidth)
          rw [rat_neg_sub] at hneg; exact Rat.le_trans hneg hs
        have hhi : (f64ValRat vLo - v) + (f64ValRat vHi - v) ≤ 2 * T2.boxReg.δ_dual_v := by
          have hs := rat_add_le_r (f64ValRat vHi - v)
            (by have h := rat_sub_le_r v hvLo; rwa [Rat.sub_self] at h)
          rw [Rat.zero_add] at hs
          exact Rat.le_trans hs (Rat.le_trans (rat_sub_le_l (f64ValRat vHi) hvLo) hWidth)
        exact ⟨hlo, hhi⟩
      have hm := Rat.mul_le_mul_of_nonneg_left h2 (rat_f_nn 1 2 (by decide))
      rwa [← Rat.mul_assoc, rat_f_mul_i 1 2 2 1 1 (by decide) (by decide) rfl, rat_div_one,
        Rat.one_mul] at hm
    have hstep1 : ((1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo +
        f64ValRat vHi)).abs ≤ 2 * u64 * T2.M_w_v + eta64 := by
      rw [← rat_mul_sub, rat_abs_mul, rat_abs_of_nn (rat_f_nn 1 2 (by decide))]
      have hm := Rat.mul_le_mul_of_nonneg_left
        (Rat.le_trans haddErr (rat_add_le_r eta64
          (Rat.mul_le_mul_of_nonneg_left hsumAbs (Rat.le_of_lt u64_pos))))
        (rat_f_nn 1 2 (by decide))
      rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, rat_mul_right_comm (1 / 2 : Rat) u64 3,
        rat_f_mul_i 1 2 3 3 2 (by decide) (by decide) rfl] at hm
      have h32 : (3 / 2 : Rat) * u64 * T2.M_w_v ≤ 2 * u64 * T2.M_w_v := by
        rw [Rat.mul_assoc (3 / 2 : Rat), Rat.mul_assoc 2]
        exact Rat.mul_le_mul_of_nonneg_right (rat_fle_i 3 2 2 (by decide) (by decide))
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMwv0)
      have he12 : (1 / 2 : Rat) * eta64 ≤ eta64 := by
        have h := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 1 2 1 (by decide) (by decide))
          (Rat.le_of_lt eta64_pos)
        rwa [Rat.one_mul] at h
      exact Rat.le_trans hm (rat_add_le_add h32 he12)
    have hstep2 : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
        (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi)).abs ≤ 2 * u64 * T2.M_w_v + eta64 := by
      rw [f64ValRat_half] at hhalfAbs
      have hm := Rat.mul_le_mul_of_nonneg_left hhalfAbs (Rat.le_of_lt u64_pos)
      rw [← Rat.mul_assoc, Rat.mul_comm u64 2] at hm
      exact Rat.le_trans hmulErr (rat_add_le_r eta64 hm)
    have ht1 := rat_abs_add_le
      (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) -
        (1 / 2 : Rat) * f64ValRat (f64Add vLo vHi))
      ((1 / 2 : Rat) * f64ValRat (f64Add vLo vHi) - (1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi))
    have ht2 := rat_abs_add_le
      (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - (1 / 2 : Rat) * (f64ValRat vLo +
        f64ValRat vHi))
      ((1 / 2 : Rat) * (f64ValRat vLo + f64ValRat vHi) - v)
    have htel : ∀ a b c : Rat, (a - b) + (b - c) = a - c := fun a b c => by
      rw [Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg b c, Rat.add_assoc,
        ← Rat.add_assoc (-b) b, Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rw [htel] at ht1 ht2
    have h12 := Rat.le_trans ht1 (rat_add_le_add hstep2 hstep1)
    have hcomb : (2 * u64 * T2.M_w_v + eta64) + (2 * u64 * T2.M_w_v + eta64) ≤
        8 * u64 * T2.M_w_v + 8 * eta64 := by
      rw [Rat.add_assoc (2 * u64 * T2.M_w_v), Rat.add_left_comm eta64 (2 * u64 * T2.M_w_v),
        ← Rat.add_assoc (2 * u64 * T2.M_w_v), Rat.mul_assoc 2 u64, ← Rat.add_mul,
        rat_nadd 2 2 4 rfl, ← Rat.mul_assoc 4, rat_add_self eta64]
      have h48 : 4 * u64 * T2.M_w_v ≤ 8 * u64 * T2.M_w_v := by
        rw [Rat.mul_assoc 4, Rat.mul_assoc 8]
        exact Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 8)
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMwv0)
      have h28 : 2 * eta64 ≤ 8 * eta64 :=
        Rat.mul_le_mul_of_nonneg_right (by decide : (2 : Rat) ≤ 8) (Rat.le_of_lt eta64_pos)
      exact rat_add_le_add h48 h28
    unfold Tier2DualGapRegime.δ_w_v
    have htot := Rat.le_trans ht2 (rat_add_le_add (Rat.le_trans h12 hcomb) hmid)
    rwa [Rat.add_comm, ← Rat.add_assoc] at htot
  have hvmAbs : (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi))).abs ≤ T2.M_w_v := by
    have htri := rat_abs_add_le v (f64ValRat (f64Mul 0x3FE0000000000000#64 (f64Add vLo vHi)) - v)
    rw [Rat.add_comm v, Rat.sub_add_cancel] at htri
    have hδ1 : T2.δ_w_v ≤ 1 + T2.M_u := by
      have h1 := t2_δdv_le_quarter_Mdv T2
      have h8u : 8 * u64 ≤ 1 / 4 := by
        unfold u64
        rw [pow2Z_mul_pow2_nat 3 8 (-53) (-50) rfl rfl,
          pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
        exact pow2Z_le_of_le (by decide)
      have h8e : 8 * eta64 ≤ 1 / 4 := by
        unfold eta64
        rw [pow2Z_mul_pow2_nat 3 8 (-1075) (-1072) rfl rfl,
          pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
        exact pow2Z_le_of_le (by decide)
      have hMuGe : T2.boxReg.M_dual_v ≤ T2.M_u := by
        unfold Tier2DualGapRegime.M_u
        have hsum1 : T2.boxReg.M_dual_v ≤ (P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w +
            T2.boxReg.M_dual_v + 1 := by
          have ha := rat_add_le_r T2.boxReg.M_dual_v (Rat.add_nonneg
            (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw) T2.R.hMβ)
            T2.R.hMw)
          rw [Rat.zero_add] at ha
          have hb := rat_add_le_l ((P.p : Rat) * T2.R.M_w * T2.R.M_β + T2.R.M_w +
            T2.boxReg.M_dual_v) (by decide : (0 : Rat) ≤ 1)
          rw [Rat.add_zero] at hb
          exact Rat.le_trans ha hb
        have h2 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) hMdv0
        rw [Rat.one_mul] at h2
        exact Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_left hsum1 (by decide : (0 : Rat) ≤ 2))
      have h2' : 8 * u64 * T2.M_w_v ≤ (1 / 4) * T2.M_w_v :=
        Rat.mul_le_mul_of_nonneg_right h8u hMwv0
      unfold Tier2DualGapRegime.δ_w_v Tier2DualGapRegime.M_w_v at h2' ⊢
      have hsum := rat_add_le_add (rat_add_le_add h1 h2') h8e
      have hre : ((1 / 4 : Rat) * T2.boxReg.M_dual_v + 1 / 4) +
          (1 / 4) * (T2.boxReg.M_dual_v + T2.M_u + 1) + 1 / 4 =
          (1 / 2) * T2.boxReg.M_dual_v + (1 / 4) * T2.M_u + 3 / 4 := by
        have aux : ∀ a b c : Rat,
            (a + c) + (a + b + c) + c = (a + a) + b + ((c + c) + c) := fun a b c => by
          rw [Rat.add_assoc a c (a + b + c), Rat.add_comm c (a + b + c),
            ← Rat.add_assoc a (a + b + c) c, ← Rat.add_assoc a (a + b) c,
            ← Rat.add_assoc a a b, Rat.add_assoc (a + a + b) c c,
            Rat.add_assoc (a + a + b) (c + c) c]
        rw [Rat.mul_add (1 / 4 : Rat), Rat.mul_add (1 / 4 : Rat), Rat.mul_one,
          aux ((1 / 4 : Rat) * T2.boxReg.M_dual_v) ((1 / 4 : Rat) * T2.M_u) (1 / 4 : Rat),
          ← Rat.add_mul, rat_f_add 1 4 1 4 1 2 (by decide) (by decide) (by decide) rfl,
          rat_f_add 1 2 1 4 3 4 (by decide) (by decide) (by decide) rfl]
      rw [hre] at hsum
      have hA : (1 / 2 : Rat) * T2.boxReg.M_dual_v + (1 / 4) * T2.M_u ≤ T2.M_u := by
        have h1' := Rat.mul_le_mul_of_nonneg_left hMuGe (rat_f_nn 1 2 (by decide))
        have hsum' := rat_add_le_r ((1 / 4 : Rat) * T2.M_u) h1'
        rw [← Rat.add_mul, rat_f_add 1 2 1 4 3 4 (by decide) (by decide) (by decide) rfl] at hsum'
        have h34 := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 3 4 1 (by decide) (by decide)) hMu0
        rw [Rat.one_mul] at h34; exact Rat.le_trans hsum' h34
      have hB : (3 / 4 : Rat) ≤ 1 := rat_fle_i 3 4 1 (by decide) (by decide)
      rw [Rat.add_comm (1 : Rat) T2.M_u]
      exact Rat.le_trans hsum (rat_add_le_add hA hB)
    unfold Tier2DualGapRegime.M_w_v
    have htot := rat_add_le_add hvAbs (Rat.le_trans herr hδ1)
    rw [Rat.add_comm (1 : Rat) T2.M_u, ← Rat.add_assoc] at htot
    exact Rat.le_trans htri htot
  exact ⟨haddF, hmulF, herr, hvmAbs⟩

/-! ## 3. Case 1 (`BWEN` or `gw = 0`) Tier-2 Completeness (`t2_case1_bwen_comp_wp`, `<= std3`) -/

public theorem rangeSum_const {p g0 g1 : Nat} (hg01 : g0 ≤ g1) (hg1p : g1 ≤ p) (c : Rat) :
    rangeSum (p := p) g0 g1 (fun _ => c) = ((g1 - g0 : Nat) : Rat) * c := by
  induction g1 with
  | zero =>
    have h0 : g0 = 0 := Nat.eq_zero_of_le_zero hg01
    rw [h0, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  | succ m ih =>
    by_cases heq : g0 = m + 1
    · rw [heq, rangeSum_empty, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    · have hle : g0 ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hg01 heq)
      have hmp : m < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hg1p
      have hsub : m + 1 - g0 = (m - g0) + 1 := Nat.sub_add_comm hle
      rw [rangeSum_step hle hmp, ih hle (Nat.le_of_lt hmp), hsub, Rat.natCast_add,
        show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul]


#assert_std3 iv_norm_enclose_pair_t2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
