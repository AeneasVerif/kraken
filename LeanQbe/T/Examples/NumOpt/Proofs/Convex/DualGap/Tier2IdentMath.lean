/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.SolverHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2IdentMath`: Pure Inactive-Zero Identification Math (`<= std3`)

Proves the pure FP-vs-strict-complementarity theorems guaranteeing exact zero identification on
the final Tier-2 sweep:
1. `vsolvScalarProxStep_eq_zero`: whenever `-ln ≤ c ≤ lp` and `lo ≤ 0 ≤ hi`,
   `vsolvScalarProxStep c a lp ln lo hi = 0#64`!
2. `t2_elitist_inactive_prox_eq_zero`: on an inactive Elitist coordinate (`β*_j = 0`),
   proximity `‖β - β*‖₂ ≤ min (δ_sc/2) (δ_sc/(4*L_ident))` + `E_ident_fp ≤ δ_sc / 4` forces
   `vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ = 0#64`!
3. `t2_sgl_inactive_singleton_prox_eq_zero`: on an inactive singleton `GROUP_SGL` block
   (`s*_g = 0`, `g1 - g0 = 1`), forces `vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ = 0#64`!
4. `t2_sgl_inactive_snorm_le_gw`: on an inactive multi-coord `GROUP_SGL` block (`s*_g = 0`),
   forces `zero_in_box = true`, exact `‖soft(Lg β_g + corr_g)‖₂ ≤ gw` (feeding
   `t2_sgl_inactive_zero_descent`!), AND FP `f64Sqrt s_sq ≤ gw` (`t_star = 0.0`, `β'_g = 0`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open Float.Model

public section

/-! ## 0. Local Private Arithmetic & Tier-2 Ident Micro-Lemmas -/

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

private theorem rat_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]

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

private theorem rat_sq_neg (a : Rat) : ratSq (-a) = ratSq a := by
  unfold ratSq; rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_sq_mul (a b : Rat) : ratSq (a * b) = ratSq a * ratSq b := by
  unfold ratSq; rw [Rat.mul_assoc a b, rat_mul_left_comm b a b, ← Rat.mul_assoc a a]

private theorem rat_sq_add (a b : Rat) : ratSq (a + b) = ratSq a + 2 * a * b + ratSq b := by
  unfold ratSq
  rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm b a, ← Rat.add_assoc,
    Rat.add_assoc (a * a), ← Rat.one_mul (a * b), ← Rat.add_mul, rat_nadd 1 1 2 rfl,
    ← Rat.mul_assoc 2 a b]

private theorem rat_eq_zero_of_sq_eq_zero {a : Rat} (h : ratSq a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · exfalso
    have hpos : 0 < a.abs := by
      rw [rat_abs_eq]
      by_cases h0 : 0 ≤ a
      · simp only [h0, ↓reduceIte]
        exact Rat.lt_iff_le_and_ne.mpr ⟨h0, fun h' => ha h'.symm⟩
      · simp only [h0, ↓reduceIte]
        have hlt : a < 0 := Rat.lt_iff_le_and_ne.mpr
          ⟨rat_le_of_not_lt (fun h' => h0 (Rat.le_of_lt h')), ha⟩
        have hneg := rat_neg_le_neg (Rat.le_of_lt hlt); rw [Rat.neg_zero] at hneg
        exact Rat.lt_iff_le_and_ne.mpr ⟨hneg, fun h' => ha (by
          have := congrArg (- ·) h'; rw [Rat.neg_zero, Rat.neg_neg] at this; exact this.symm)⟩
    have hsq : 0 < ratSq a := by rw [← rat_abs_sq]; exact rat_mul_pos hpos hpos
    exact Rat.lt_irrefl (h ▸ hsq)

private theorem rat_le_of_add_nonneg {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := rat_add_le_l a hb; rwa [Rat.add_zero] at h

private theorem rat_le_of_nonneg_add {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := rat_add_le_r b ha; rwa [Rat.zero_add] at h

private theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Rat.le_refl

private theorem rat_ident_margin_lo {A v c l d d1 d2 d3 dc dl : Rat}
    (hv : -A + d ≤ v) (h1 : v - d1 - d2 - dc ≤ c) (hl : A - d3 - dl ≤ l)
    (hm : d1 + d2 + d3 + (dc + dl) ≤ d) : -l ≤ c := by
  have hnl := rat_neg_le_neg hl
  have hne : -(A - d3 - dl) = -A + d3 + dl := by
    rw [Rat.sub_eq_add_neg (A - d3), Rat.sub_eq_add_neg A d3, Rat.neg_add, Rat.neg_add,
      Rat.neg_neg, Rat.neg_neg]
  rw [hne] at hnl
  have hmid : -A + d3 + dl ≤ -A + d - d1 - d2 - dc := by
    have hdiff := rat_sub_nonneg_of_le hm
    have hadd := rat_add_le_l (-A + d3 + dl) hdiff
    rw [Rat.add_zero] at hadd
    have hre : (-A + d3 + dl) + (d - (d1 + d2 + d3 + (dc + dl))) = -A + d - d1 - d2 - dc := by
      have aux : ∀ a d d1 d2 d3 dc dl : Rat,
          (a + d3 + dl) + (d - (d1 + d2 + d3 + (dc + dl))) = a + d - d1 - d2 - dc :=
        fun a d d1 d2 d3 dc dl => by
          rw [Rat.sub_eq_add_neg d, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add,
            Rat.sub_eq_add_neg (a + d - d1 - d2), Rat.sub_eq_add_neg (a + d - d1),
            Rat.sub_eq_add_neg (a + d), ← Rat.add_assoc (a + d3 + dl) d,
            rat_add_right_comm (a + d3) dl d, rat_add_right_comm a d3 d,
            ← Rat.add_assoc (a + d + d3 + dl), ← Rat.add_assoc (a + d + d3 + dl),
            ← Rat.add_assoc (a + d + d3 + dl), ← Rat.add_assoc (a + d + d3 + dl + -d1 + -d2 + -d3),
            rat_add_right_comm (a + d + d3 + dl + -d1) (-d2) (-d3),
            rat_add_right_comm (a + d + d3 + dl) (-d1) (-d3),
            rat_add_right_comm (a + d + d3) dl (-d3), Rat.add_assoc (a + d) d3 (-d3),
            Rat.add_neg_cancel, Rat.add_zero,
            rat_add_right_comm (a + d + dl + -d1 + -d2) (-dc) (-dl),
            rat_add_right_comm (a + d + dl + -d1) (-d2) (-dl),
            rat_add_right_comm (a + d + dl) (-d1) (-dl), Rat.add_assoc (a + d) dl (-dl),
            Rat.add_neg_cancel, Rat.add_zero]
      exact aux (-A) d d1 d2 d3 dc dl
    rwa [hre] at hadd
  have hv' : -A + d - d1 - d2 - dc ≤ v - d1 - d2 - dc :=
    rat_sub_le_r dc (rat_sub_le_r d2 (rat_sub_le_r d1 hv))
  exact Rat.le_trans hnl (Rat.le_trans hmid (Rat.le_trans hv' h1))

private theorem rat_ident_margin_hi {A v c l d d1 d2 d3 dc dl : Rat}
    (hv : v ≤ A - d) (h1 : c ≤ v + d1 + d2 + dc) (hl : A - d3 - dl ≤ l)
    (hm : d1 + d2 + d3 + (dc + dl) ≤ d) : c ≤ l := by
  have hv' : v + d1 + d2 + dc ≤ A - d + d1 + d2 + dc :=
    rat_add_le_r dc (rat_add_le_r d2 (rat_add_le_r d1 hv))
  have hmid : A - d + d1 + d2 + dc ≤ A - d3 - dl := by
    have hdiff := rat_sub_nonneg_of_le hm
    have hadd := rat_add_le_l (A - d + d1 + d2 + dc) hdiff
    rw [Rat.add_zero] at hadd
    have hre : (A - d + d1 + d2 + dc) + (d - (d1 + d2 + d3 + (dc + dl))) = A - d3 - dl := by
      have aux : ∀ a d d1 d2 d3 dc dl : Rat,
          (a - d + d1 + d2 + dc) + (d - (d1 + d2 + d3 + (dc + dl))) = a - d3 - dl :=
        fun a d d1 d2 d3 dc dl => by
          rw [Rat.sub_eq_add_neg d, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add,
            Rat.sub_eq_add_neg (a - d3), Rat.sub_eq_add_neg a d3, Rat.sub_eq_add_neg a d,
            ← Rat.add_assoc (a + -d + d1 + d2 + dc) d,
            rat_add_right_comm (a + -d + d1 + d2) dc d,
            rat_add_right_comm (a + -d + d1) d2 d, rat_add_right_comm (a + -d) d1 d,
            Rat.add_assoc a (-d) d, Rat.neg_add_cancel, Rat.add_zero,
            ← Rat.add_assoc (a + d1 + d2 + dc), ← Rat.add_assoc (a + d1 + d2 + dc),
            ← Rat.add_assoc (a + d1 + d2 + dc),
            ← Rat.add_assoc (a + d1 + d2 + dc + -d1 + -d2 + -d3),
            rat_add_right_comm (a + d1 + d2) dc (-d1), rat_add_right_comm (a + d1) d2 (-d1),
            Rat.add_assoc a d1 (-d1), Rat.add_neg_cancel, Rat.add_zero,
            rat_add_right_comm (a + d2) dc (-d2), Rat.add_assoc a d2 (-d2),
            Rat.add_neg_cancel, Rat.add_zero,
            rat_add_right_comm (a + dc) (-d3) (-dc), Rat.add_assoc a dc (-dc),
            Rat.add_neg_cancel, Rat.add_zero]
      exact aux A d d1 d2 d3 dc dl
    rwa [hre] at hadd
  exact Rat.le_trans h1 (Rat.le_trans hv' (Rat.le_trans hmid hl))

private theorem rat_decodeLo_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff : f64IsFinite w = false := Bool.eq_false_iff.mpr hf
    by_cases hi : (w == 0xFFF0000000000000#64) = true <;>
      simp only [hff, hi, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private theorem rat_decodeHi_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff : f64IsFinite w = false := Bool.eq_false_iff.mpr hf
    by_cases hi : (w == 0x7FF0000000000000#64) = true <;>
      simp only [hff, hi, Bool.false_eq_true, ↓reduceIte] at h <;> cases h

private theorem ratSoftAsym_mono_diff {lp ln x y : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln)
    (hxy : x ≤ y) :
    0 ≤ ratSoftAsym lp ln y - ratSoftAsym lp ln x ∧
    ratSoftAsym lp ln y - ratSoftAsym lp ln x ≤ y - x := by
  have hnegLn : -ln ≤ 0 := by have h := rat_neg_le_neg hln; rwa [Rat.neg_zero] at h
  have hord : -ln ≤ lp := Rat.le_trans hnegLn hlp
  unfold ratSoftAsym
  by_cases hy1 : lp < y
  · simp only [hy1, ↓reduceIte]
    by_cases hx1 : lp < x
    · simp only [hx1, ↓reduceIte]
      have heq : (y - lp) - (x - lp) = y - x := by
        rw [Rat.sub_eq_add_neg (y - lp), Rat.sub_eq_add_neg x lp, Rat.neg_add, Rat.neg_neg,
          Rat.sub_eq_add_neg y lp, Rat.add_assoc y (-lp), Rat.add_comm (-x) lp,
          ← Rat.add_assoc (-lp) lp, Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
      rw [heq]; exact ⟨rat_sub_nonneg_of_le hxy, Rat.le_refl⟩
    · have hxLe : x ≤ lp := rat_le_of_not_lt hx1
      by_cases hx2 : x < -ln
      · simp only [hx1, hx2, ↓reduceIte]
        have hyPos : 0 ≤ y - lp := rat_sub_nonneg_of_le (Rat.le_of_lt hy1)
        have hxNeg : -(x + ln) ≥ 0 := by
          have h := rat_add_le_r ln (Rat.le_of_lt hx2); rw [Rat.neg_add_cancel] at h
          have hn := rat_neg_le_neg h; rwa [Rat.neg_zero] at hn
        have hlo : 0 ≤ (y - lp) - (x + ln) := by
          rw [Rat.sub_eq_add_neg]; exact Rat.add_nonneg hyPos hxNeg
        have hhi : (y - lp) - (x + ln) ≤ y - x := by
          rw [Rat.sub_eq_add_neg (y - lp), Rat.neg_add, Rat.sub_eq_add_neg y lp,
            Rat.add_assoc y (-lp), Rat.add_left_comm (-lp) (-x), ← Rat.add_assoc y (-x),
            ← Rat.sub_eq_add_neg y x, ← Rat.neg_add]
          have hneg : -(lp + ln) ≤ 0 := by
            have h := rat_neg_le_neg (Rat.add_nonneg hlp hln); rwa [Rat.neg_zero] at h
          have h := rat_add_le_l (y - x) hneg; rwa [Rat.add_zero] at h
        exact ⟨hlo, hhi⟩
      · simp only [hx1, hx2, ↓reduceIte, rat_sub_zero]
        exact ⟨rat_sub_nonneg_of_le (Rat.le_of_lt hy1), rat_sub_le_l y hxLe⟩
  · by_cases hy2 : y < -ln
    · have hx2 : x < -ln := rat_lt_of_le_of_lt hxy hy2
      have hx1 : ¬ lp < x := fun h =>
        Rat.lt_irrefl (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt (Rat.le_of_lt h) hx2) hord)
      simp only [hy1, hy2, hx1, hx2, ↓reduceIte]
      have heq : (y + ln) - (x + ln) = y - x := by
        rw [Rat.sub_eq_add_neg (y + ln), Rat.neg_add, Rat.add_assoc y ln, Rat.add_comm (-x) (-ln),
          ← Rat.add_assoc ln (-ln), Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
      rw [heq]; exact ⟨rat_sub_nonneg_of_le hxy, Rat.le_refl⟩
    · simp only [hy1, hy2, ↓reduceIte]
      have hyGe : -ln ≤ y := rat_le_of_not_lt hy2
      have hx1 : ¬ lp < x := fun h => hy1 (rat_lt_of_lt_of_le h hxy)
      by_cases hx2 : x < -ln
      · simp only [hx1, hx2, ↓reduceIte]
        have hre : 0 - (x + ln) = (-ln) - x := by
          rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.neg_add, Rat.add_comm (-x) (-ln),
            ← Rat.sub_eq_add_neg]
        rw [hre]
        exact ⟨rat_sub_nonneg_of_le (Rat.le_of_lt hx2), rat_sub_le_r x hyGe⟩
      · simp only [hx1, hx2, ↓reduceIte, rat_sub_zero]
        exact ⟨Rat.le_refl, rat_sub_nonneg_of_le hxy⟩

private theorem ratSoftAsym_lip {lp ln x y : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x - ratSoftAsym lp ln y).abs ≤ (x - y).abs := by
  match @Rat.le_total y x with
  | Or.inl hyx =>
    obtain ⟨h0, h1⟩ := ratSoftAsym_mono_diff hlp hln hyx
    rw [rat_abs_of_nn h0, rat_abs_of_nn (rat_sub_nonneg_of_le hyx)]; exact h1
  | Or.inr hxy =>
    obtain ⟨h0, h1⟩ := ratSoftAsym_mono_diff hlp hln hxy
    rw [← rat_abs_neg (ratSoftAsym lp ln x - ratSoftAsym lp ln y), rat_neg_sub,
      ← rat_abs_neg (x - y), rat_neg_sub,
      rat_abs_of_nn h0, rat_abs_of_nn (rat_sub_nonneg_of_le hxy)]
    exact h1

/-- Whenever `-ln ≤ c ≤ lp` and `lo ≤ 0 ≤ hi` (all finite), `vsolvScalarProxStep` returns `0#64`
EXACTLY (independent of `aJ`)! -/
public theorem vsolvScalarProxStep_eq_zero {cJ aJ lpJ lnJ loJ hiJ : BitVec 64}
    (hcF : f64IsFinite cJ = true) (hlpF : f64IsFinite lpJ = true) (hlnF : f64IsFinite lnJ = true)
    (hloF : f64IsFinite loJ = true) (hhiF : f64IsFinite hiJ = true)
    (hlo0 : f64ValRat loJ ≤ 0) (hhi0 : 0 ≤ f64ValRat hiJ)
    (hcLo : -f64ValRat lnJ ≤ f64ValRat cJ) (hcHi : f64ValRat cJ ≤ f64ValRat lpJ) :
    vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ = 0#64 := by
  have hgt : fcmpLeaf .gt .d cJ lpJ = false := by
    by_cases h : fcmpLeaf .gt .d cJ lpJ = true
    · exfalso; exact Rat.not_le.mpr ((fcmpLeaf_eq_rat_gt hcF hlpF).mp h) hcHi
    · exact Bool.eq_false_iff.mpr h
  have hlnNegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
    rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
  have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by
    by_cases h : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_lt hcF hlnNegF).mp h
      rw [ivSignMask, f64ValRat_neg] at h1; exact Rat.not_le.mpr h1 hcLo
    · exact Bool.eq_false_iff.mpr h
  have h0lo : fcmpLeaf .lt .d 0#64 loJ = false := by
    by_cases h : fcmpLeaf .lt .d 0#64 loJ = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_lt f64IsFinite_zero hloF).mp h
      rw [f64ValRat_zero] at h1; exact Rat.not_le.mpr h1 hlo0
    · exact Bool.eq_false_iff.mpr h
  have h0hi : fcmpLeaf .gt .d 0#64 hiJ = false := by
    by_cases h : fcmpLeaf .gt .d 0#64 hiJ = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiF).mp h
      rw [f64ValRat_zero] at h1; exact Rat.not_le.mpr h1 hhi0
    · exact Bool.eq_false_iff.mpr h
  unfold vsolvScalarProxStep
  simp only [hgt, hlt, h0lo, h0hi, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Shared helper: `‖β - β*‖₂ ≤ min (δ_sc/2) (δ_sc/(4*L_ident))` from `obj β s - obj β* s* ≤
ε_ident`. -/
public theorem t2_near_of_obj_le_ident {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hBox : P.BoxFeas β) (hs : P.NormBounds β s)
    (hObj : P.unifiedObj β s - P.unifiedObj T2.βstar T2.sStar ≤ T2.ε_ident) :
    normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
  have hρMin := T2.R.hρMinPos
  have hρNe : T2.R.ρMin ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hρMin)
  have hDist := unifiedObj_strong_convex_dist_sq_rat P hρMin T2.R.hrhoLo hBox hs
    T2.hsc.2.1 T2.hsc.2.2.1 T2.hsc.2.2.2.1
  have h2ρPos : 0 < 2 / T2.R.ρMin := rat_div_pos (by decide) hρMin
  have h1 := Rat.mul_le_mul_of_nonneg_left hDist (Rat.le_of_lt h2ρPos)
  have he1 : (2 / T2.R.ρMin) * ((T2.R.ρMin / 2) * normSq (vecSub β T2.βstar)) =
      normSq (vecSub β T2.βstar) := by
    rw [← Rat.mul_assoc, rat_div_mul_div, Rat.mul_comm 2 T2.R.ρMin,
      Rat.div_def (T2.R.ρMin * 2),
      Rat.mul_inv_cancel (T2.R.ρMin * 2) (fun h => hρNe (by
        have := congrArg (· * (2 : Rat)⁻¹) h
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one, Rat.zero_mul] at this)),
      Rat.one_mul]
  rw [he1] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left hObj (Rat.le_of_lt h2ρPos)
  unfold Tier2DualGapRegime.ε_ident at h2
  have h3 : (2 / T2.R.ρMin) *
      ((T2.R.ρMin / 4) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) =
      (1 / 2) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
    rw [← Rat.mul_assoc, rat_div_mul_div, Rat.mul_comm 2 T2.R.ρMin,
      ← rat_div_mul_div T2.R.ρMin T2.R.ρMin 2 4, Rat.div_def T2.R.ρMin,
      Rat.mul_inv_cancel _ hρNe, Rat.one_mul,
      show (2 : Rat) / 4 = 1 / 2 from by
        have h := rat_f_mul_i 2 4 1 1 2 (by decide) (by decide) rfl; rwa [Rat.mul_one] at h]
  have hmnNN : 0 ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
    change 0 ≤ if ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) then
      ratSq (T2.δ_sc / 2) else ratSq (T2.δ_sc / (4 * T2.L_ident))
    by_cases h : ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))
    · simp only [h, ↓reduceIte]; exact ratSq_nonneg _
    · simp only [h, ↓reduceIte]; exact ratSq_nonneg _
  rw [h3] at h2
  have hhalf := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 1 2 1 (by decide) (by decide)) hmnNN
  rw [Rat.one_mul] at hhalf
  exact Rat.le_trans h1 (Rat.le_trans h2 hhalf)

private theorem t2_L_ident_half_ge {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1 ≤
      T2.L_ident / 2 := by
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hnn : 0 ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X +
      (P.p : Rat) * T2.R.M_w + 1 :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt T2.R.hLmaxPos)
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)))
      (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw)) (by decide)
  unfold Tier2DualGapRegime.L_ident
  rw [Rat.mul_comm 2, rat_mul_div_cancel_right (by decide : (2 : Rat) ≠ 0)]
  have hm := Rat.mul_le_mul_of_nonneg_right hp1 hnn
  rwa [Rat.one_mul] at hm

private theorem t2_L_ident_pos {P : UnifiedProb} (T2 : Tier2DualGapRegime P) : 0 < T2.L_ident := by
  have h1 : (1 : Rat) ≤ T2.L_ident / 2 := Rat.le_trans
    (rat_le_of_nonneg_add (Rat.add_nonneg (Rat.add_nonneg (Rat.le_of_lt T2.R.hLmaxPos)
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (Rat.natCast_nonneg (a := P.p))) (ratSq_nonneg _)))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw))) (t2_L_ident_half_ge T2)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (by decide : (0 : Rat) ≤ 2)
  rw [Rat.one_mul, rat_div_mul_assoc, rat_mul_div_cancel_right (by decide : (2 : Rat) ≠ 0)] at h2
  exact rat_lt_of_lt_of_le (by decide : (0 : Rat) < 2) h2

private theorem t2_L_ident_half_parts {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.L_max ≤ T2.L_ident / 2 ∧
    (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 ∧
    (P.p : Rat) * T2.R.M_w ≤ T2.L_ident / 2 := by
  have hhalf := t2_L_ident_half_ge T2
  have hL0 := Rat.le_of_lt T2.R.hLmaxPos
  have hnp0 : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
  have hpw0 : 0 ≤ (P.p : Rat) * T2.R.M_w := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw
  refine ⟨?_, ?_, ?_⟩
  · exact Rat.le_trans (rat_le_of_add_nonneg hnp0)
      (Rat.le_trans (rat_le_of_add_nonneg hpw0) (Rat.le_trans (rat_le_of_add_nonneg (by decide))
        hhalf))
  · exact Rat.le_trans (rat_le_of_nonneg_add hL0)
      (Rat.le_trans (rat_le_of_add_nonneg hpw0) (Rat.le_trans (rat_le_of_add_nonneg (by decide))
        hhalf))
  · exact Rat.le_trans (rat_le_of_nonneg_add (Rat.add_nonneg hL0 hnp0))
      (Rat.le_trans (rat_le_of_add_nonneg (by decide)) hhalf)

private theorem t2_ident_cancel_lin {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
  have hne : T2.L_ident ≠ 0 := fun h => Rat.lt_irrefl (h ▸ t2_L_ident_pos T2)
  rw [rat_div_mul_div, Rat.mul_comm 4 T2.L_ident, ← Rat.mul_assoc 2 T2.L_ident,
    Rat.mul_comm 2 T2.L_ident, Rat.mul_assoc T2.L_ident 2 4, rat_nmul 2 4 8 rfl,
    ← rat_div_mul_div T2.L_ident T2.L_ident T2.δ_sc 8, Rat.div_def T2.L_ident,
    Rat.mul_inv_cancel _ hne, Rat.one_mul]

private theorem t2_ident_cancel_sq {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) = ratSq (T2.δ_sc / 8) := by
  rw [← rat_sq_mul, t2_ident_cancel_lin T2]

private theorem t2_corr_diff_sq_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (β : RVec P.p) (j : Fin P.p) :
    ratSq (P.corr β j - P.corr T2.βstar j) ≤
      ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
        normSq (vecSub β T2.βstar)) := by
  have hlin : P.corr β j - P.corr T2.βstar j =
      dot (P.col j) (vecSub (P.res β) (P.res T2.βstar)) := by
    unfold UnifiedProb.corr dot vecSub; rw [← finSum_sub]
    exact finSum_congr fun i => (rat_mul_sub _ _ _).symm
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res β) (P.res T2.βstar)); rw [← hlin] at hcs
  have hcol : normSq (P.col j) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
    unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le
      (by rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i j)
  have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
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
        unfold dot vecSub; rw [hsub, ← finSum_sub]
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
  exact Rat.le_trans hcs (rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip)

private theorem t2_corr_dev_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {β : RVec P.p}
    (hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))) (jF : Fin P.p) :
    (P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc / 8 := by
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have h1 := t2_corr_diff_sq_le T2 β jF
  have hnpNN : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
  have hnX : (P.n : Rat) * ratSq T2.R.M_X ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp1
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X))
    rwa [Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm (P.p : Rat) (P.n : Rat)] at hm
  have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
    rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn hnpNN,
        rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt (t2_L_ident_pos T2)) (by decide))]
      exact (t2_L_ident_half_parts T2).2.1)
  have hcoeff : ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤
      ratSq (T2.L_ident / 2) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hnX hnpNN) hsq
  have hmul := rat_mul_le_mul_nn
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)) hnpNN)
    (normSq_nonneg _) hcoeff hNear2
  rw [t2_ident_cancel_sq T2] at hmul
  rw [← Rat.mul_assoc ((P.n : Rat) * ratSq T2.R.M_X)] at h1
  exact rat_le_of_sq_le (rat_abs_nonneg _) (rat_div_nonneg (Rat.le_of_lt T2.hsc.1) (by decide))
    (by rw [rat_abs_sq]; exact Rat.le_trans h1 hmul)

private theorem t2_colSq_beta_dev_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P) {β : RVec P.p}
    (jF : Fin P.p) (hZero : T2.βstar jF = 0)
    (hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident))) :
    (P.colSq jF * β jF).abs ≤ T2.δ_sc / 8 := by
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hcolLe : P.colSq jF ≤ T2.R.L_max := by
    have h1 : P.colSq jF ≤ (P.n : Rat) * ratSq T2.R.M_X := by
      unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.R.hMX]; exact T2.R.hX i jF)
    have h2 := Rat.mul_le_mul_of_nonneg_right hp1
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X))
    rw [Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm (P.p : Rat) (P.n : Rat)] at h2
    have hnp0 : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have h64 : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤
        64 * (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
      have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 64) hnp0
      rwa [Rat.one_mul, ← Rat.mul_assoc, ← Rat.mul_assoc] at h
    have h66 : 0 ≤ 66 * (P.p : Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    exact Rat.le_trans h1
      (Rat.le_trans h2 (Rat.le_trans h64 (Rat.le_trans (rat_le_of_add_nonneg h66) T2.R.hLmaxGe)))
  have hβjSq : ratSq (β jF) ≤ normSq (vecSub β T2.βstar) := by
    unfold normSq vecSub; rw [← finSum_ite_eq jF (ratSq (β jF))]
    exact finSum_le fun k => by
      by_cases hc : k = jF
      · subst hc; simp only [↓reduceIte, hZero, rat_sub_zero]; exact Rat.le_refl
      · simp only [hc, ↓reduceIte]; exact ratSq_nonneg _
  have hβjAbs : (β jF).abs ≤ T2.δ_sc / (4 * T2.L_ident) :=
    rat_le_of_sq_le (rat_abs_nonneg _)
      (rat_div_nonneg (Rat.le_of_lt T2.hsc.1) (rat_mul_pos (by decide) (t2_L_ident_pos T2)))
      (by rw [rat_abs_sq]; exact Rat.le_trans hβjSq hNear2)
  unfold UnifiedProb.colSq; rw [rat_abs_mul, rat_abs_of_nn (normSq_nonneg _)]
  have hm := rat_mul_le_mul_nn (normSq_nonneg _) (rat_abs_nonneg _)
    (Rat.le_trans hcolLe (t2_L_ident_half_parts T2).1) hβjAbs
  rwa [t2_ident_cancel_lin T2] at hm

private theorem t2_δc_nonneg {P : UnifiedProb} (T2 : Tier2DualGapRegime P) : 0 ≤ T2.R.δ_c := by
  unfold Tier2BlockRegime.δ_c
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hA : 0 ≤ T2.R.δ_dot := by
    unfold Tier2BlockRegime.δ_dot
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.n))))
      (Rat.mul_nonneg huNN (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2)
      (Rat.natCast_nonneg (a := P.n))) heNN
    simp only [← Rat.mul_assoc] at h1 h2
    exact Rat.add_nonneg h1 h2
  have hB : 0 ≤ T2.R.δ_drift := by
    unfold Tier2BlockRegime.δ_drift
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
  have hC : 0 ≤ T2.R.δ_diag := by
    unfold Tier2BlockRegime.δ_diag
    have h1 := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) huNN) T2.R.δ_col_nonneg) T2.R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg huNN (Rat.natCast_nonneg (a := P.n)))
      (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
    exact Rat.add_nonneg (Rat.add_nonneg h1 h2) heNN
  have hsum := Rat.add_nonneg (Rat.add_nonneg hA hB) hC
  exact Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) huNN) hsum)
    (Rat.mul_nonneg huNN T2.R.M_g_nonneg)

private theorem t2_E_ident_parts_nn {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    0 ≤ T2.R.δ_c ∧ 0 ≤ T2.R.δ_lam_elit ∧ 0 ≤ (P.p : Rat) * T2.R.δ_z ∧
    0 ≤ (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
      T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) ∧
    0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  refine ⟨t2_δc_nonneg T2, T2.R.δ_lam_elit_nonneg,
    Rat.mul_nonneg Rat.natCast_nonneg T2.R.δ_z_nonneg, ?_, ?_⟩
  · refine Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (by decide) hδwv0)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN)
        (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
          T2.R.M_g_nonneg T2.R.M_z_nonneg) hMwv0) T2.R.hMlam)
          (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ)) (by decide))))
      (Rat.mul_nonneg (by decide) heNN))
  · exact Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
        (Rat.add_nonneg Rat.natCast_nonneg (by decide))) huNN)
        (Rat.add_nonneg T2.R.hMw (by decide)))
      (Rat.mul_nonneg (by decide) heNN)

private theorem t2_δc_lam_le_ident {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.δ_c + T2.R.δ_lam_elit ≤ T2.E_ident_fp := by
  obtain ⟨_, _, h1, h2, h3⟩ := t2_E_ident_parts_nn T2
  unfold Tier2DualGapRegime.E_ident_fp
  rw [Rat.add_assoc _ (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) (64 * eta64)]
  exact Rat.le_trans (rat_le_of_add_nonneg h1)
    (Rat.le_trans (rat_le_of_add_nonneg h2) (rat_le_of_add_nonneg h3))

private theorem t2_sgl_inact_βstar_zero {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {k : Fin P.p} (hk0 : P.g0 gF ≤ k.val) (hk1 : k.val < P.g1 gF) :
    T2.βstar k = 0 := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
    rw [hscSgl.1, hs0]; unfold ratSq; rw [Rat.mul_zero]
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

/-- **Inactive Elitist Coordinate Exact-Zero Identification (`<= std3`):** -/
public theorem t2_elitist_inactive_prox_eq_zero {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    (jF : Fin P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hZero : T2.βstar jF = 0) {β : RVec P.p}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {cJ aJ lpEff lnEff loJ hiJ : BitVec 64}
    (hcF : f64IsFinite cJ = true) (hlpF : f64IsFinite lpEff = true) (hlnF : f64IsFinite lnEff =
      true)
    (hloD : decodeLoBound loJ = some (P.lo jF)) (hhiD : decodeHiBound hiJ = some (P.hi jF))
    (hcErr : (f64ValRat cJ - (P.corr β jF + P.colSq jF * β jF)).abs ≤ T2.R.δ_c)
    (hlpErr : (f64ValRat lpEff - (P.lamPos jF + P.gWeight gF * P.elitistOtherL1 gF β jF)).abs ≤
      T2.R.δ_lam_elit)
    (hlnErr : (f64ValRat lnEff - (P.lamNeg jF + P.gWeight gF * P.elitistOtherL1 gF β jF)).abs ≤
      T2.R.δ_lam_elit) :
    vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ = 0#64 := by
  have hδPos := T2.hsc.1; have hLPos := t2_L_ident_pos T2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) :=
    Rat.le_trans hβNear (rat_min_le_right _ _)
  have hloFin : f64IsFinite loJ = true ∧ f64ValRat loJ = T2.loVal jF :=
    rat_decodeLo_fin (T2.hlo jF ▸ hloD)
  have hhiFin : f64IsFinite hiJ = true ∧ f64ValRat hiJ = T2.hiVal jF :=
    rat_decodeHi_fin (T2.hhi jF ▸ hhiD)
  have hlo0 : f64ValRat loJ ≤ 0 := by
    have h := (T2.hsc.2.1 jF).1; rw [T2.hlo jF, hZero] at h; rw [hloFin.2]; exact h
  have hhi0 : 0 ≤ f64ValRat hiJ := by
    have h := (T2.hsc.2.1 jF).2; rw [T2.hhi jF, hZero] at h; rw [hhiFin.2]; exact h
  have ⟨hloV, hhiV⟩ :
      -(P.lamNeg jF + P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        (T2.βstar k).abs)) + T2.δ_sc ≤
        P.corr T2.βstar jF ∧
      P.corr T2.βstar jF ≤
        (P.lamPos jF + P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          (T2.βstar k).abs)) - T2.δ_sc := by
    rcases (T2.hsc.2.2.2.2 gF).1 hKind hgwPos jF hj0 hj1 with hAct | ⟨_, h1, h2⟩
    · exfalso; rw [hZero, show (0 : Rat).abs = 0 by decide] at hAct
      exact Rat.not_le.mpr hδPos hAct
    · exact ⟨h1, h2⟩
  have hDev1 : (P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc / 8 :=
    t2_corr_dev_le T2 hNear2 jF
  have hDev2 : (P.colSq jF * β jF).abs ≤ T2.δ_sc / 8 :=
    t2_colSq_beta_dev_le T2 jF hZero hNear2
  have hDev3 : (P.gWeight gF * P.elitistOtherL1 gF β jF -
      P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        (T2.βstar k).abs)).abs ≤ T2.δ_sc / 8 := by
    have hothEq : P.elitistOtherL1 gF T2.βstar jF = rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        (T2.βstar k).abs) := by
      unfold UnifiedProb.elitistOtherL1; refine rangeSum_congr fun k _ _ => ?_
      by_cases hc : k = jF
      · subst hc; simp only [↓reduceIte, hZero, show (0 : Rat).abs = 0 by decide]
      · simp only [hc, ↓reduceIte]
    rw [← hothEq, ← rat_mul_sub, rat_abs_mul, rat_abs_of_nn (Rat.le_of_lt hgwPos)]
    have hL1 : (P.elitistOtherL1 gF β jF - P.elitistOtherL1 gF T2.βstar jF).abs ≤
        finSum (fun k : Fin P.p => (β k - T2.βstar k).abs) := by
      unfold UnifiedProb.elitistOtherL1 rangeSum; rw [← finSum_sub]
      have ha := finSum_abs_le_l1 (fun k : Fin P.p =>
        (if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then (if k = jF then 0 else (β k).abs) else 0) -
        (if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then (if k = jF then 0 else (T2.βstar k).abs) else 0))
      unfold l1Norm at ha; refine Rat.le_trans ha (finSum_le fun k => ?_)
      by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        by_cases hk : k = jF
        · simp only [hk, ↓reduceIte, rat_sub_zero, show (0 : Rat).abs = 0 by decide]
          exact rat_abs_nonneg _
        · simp only [hk, ↓reduceIte]
          have hA := rat_abs_add_le (β k - T2.βstar k) (T2.βstar k)
          have hB := rat_abs_add_le (T2.βstar k - β k) (β k)
          rw [Rat.sub_add_cancel] at hA hB
          rw [← rat_neg_sub (β k) (T2.βstar k), rat_abs_neg] at hB
          rw [Rat.add_comm] at hA hB
          rw [rat_abs_le_iff]
          exact ⟨by have h := rat_neg_le_neg (rat_sub_le_of_le_add hB); rwa [rat_neg_sub] at h,
            rat_sub_le_of_le_add hA⟩
      · simp only [hr, ↓reduceIte, rat_sub_zero, show (0 : Rat).abs = 0 by decide]
        exact rat_abs_nonneg _
    have hcs := cauchy_schwarz_sq (fun _ : Fin P.p => (1 : Rat)) (fun k => (β k - T2.βstar k).abs)
    have hd : dot (fun _ : Fin P.p => (1 : Rat)) (fun k =>
        (β k - T2.βstar k).abs) = finSum (fun k => (β k - T2.βstar k).abs) := by
      unfold dot; exact finSum_congr fun _ => Rat.one_mul _
    have hones : normSq (fun _ : Fin P.p => (1 : Rat)) = (P.p : Rat) := by
      unfold normSq
      rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by unfold ratSq; exact Rat.mul_one 1),
        finSum_const, Rat.mul_one]
    have hns : normSq (fun k : Fin P.p => (β k - T2.βstar k).abs) = normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub; exact finSum_congr fun k => rat_abs_sq _
    rw [hd, hones, hns] at hcs
    have hgwP : P.gWeight gF * (P.p : Rat) ≤ T2.L_ident / 2 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right (T2.R.hgwHi gF) (Rat.natCast_nonneg (a := P.p))
      rw [Rat.mul_comm T2.R.M_w (P.p : Rat)] at hm1
      exact Rat.le_trans hm1 (t2_L_ident_half_parts T2).2.2
    have hsqA : ratSq (P.elitistOtherL1 gF β jF - P.elitistOtherL1 gF T2.βstar jF) ≤
        (P.p : Rat) * normSq (vecSub β T2.βstar) :=
      Rat.le_trans (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (finSum_nonneg fun _ => rat_abs_nonneg _)]; exact hL1)) hcs
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq
      have h := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p))
      rwa [Rat.one_mul] at h
    have hgw2p : ratSq (P.gWeight gF) * (P.p : Rat) ≤ ratSq (T2.L_ident / 2) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hpSq (ratSq_nonneg (P.gWeight gF))
      have h2 : ratSq (P.gWeight gF * (P.p : Rat)) ≤ ratSq (T2.L_ident / 2) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) Rat.natCast_nonneg),
            rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hLPos) (by decide))]
          exact hgwP)
      rw [rat_sq_mul] at h2; exact Rat.le_trans h1 h2
    have hsqFinal : ratSq (P.gWeight gF * (P.elitistOtherL1 gF β jF -
        P.elitistOtherL1 gF T2.βstar jF).abs) ≤ ratSq (T2.δ_sc / 8) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hsqA (ratSq_nonneg (P.gWeight gF))
      rw [← Rat.mul_assoc] at h1
      have h2 := rat_mul_le_mul_nn
        (Rat.mul_nonneg (ratSq_nonneg _) Rat.natCast_nonneg) (normSq_nonneg _) hgw2p hNear2
      rw [t2_ident_cancel_sq T2] at h2
      rw [rat_sq_mul, rat_abs_sq]; exact Rat.le_trans h1 h2
    exact rat_le_of_sq_le (Rat.mul_nonneg (Rat.le_of_lt hgwPos) (rat_abs_nonneg _))
      (rat_div_nonneg (Rat.le_of_lt hδPos) (by decide)) hsqFinal
  have hfp := Rat.le_trans (t2_δc_lam_le_ident T2) hIdentFp
  have hsumδ : T2.δ_sc / 8 + T2.δ_sc / 8 + T2.δ_sc / 8 + (T2.R.δ_c + T2.R.δ_lam_elit) ≤
      T2.δ_sc := by
    have hstep := rat_add_le_l (T2.δ_sc / 8 + T2.δ_sc / 8 + T2.δ_sc / 8) hfp
    have heq : T2.δ_sc / 8 + T2.δ_sc / 8 + T2.δ_sc / 8 + T2.δ_sc / 4 = (5 / 8) * T2.δ_sc := by
      have h8 : T2.δ_sc / 8 = (1 / 8) * T2.δ_sc := by
        rw [rat_div_mul_assoc, Rat.one_mul]
      have h4 : T2.δ_sc / 4 = (1 / 4) * T2.δ_sc := by
        rw [rat_div_mul_assoc, Rat.one_mul]
      rw [h8, h4, ← Rat.add_mul, rat_f_add 1 8 1 8 1 4 (by decide) (by decide) (by decide) rfl,
        ← Rat.add_mul, rat_f_add 1 4 1 8 3 8 (by decide) (by decide) (by decide) rfl,
        ← Rat.add_mul, rat_f_add 3 8 1 4 5 8 (by decide) (by decide) (by decide) rfl]
    have h58 := Rat.mul_le_mul_of_nonneg_right
      (rat_fle_i 5 8 1 (by decide) (by decide)) (Rat.le_of_lt hδPos)
    rw [Rat.one_mul] at h58
    exact Rat.le_trans hstep (heq ▸ h58)
  rw [rat_abs_le_iff] at hcErr hlpErr hlnErr hDev1 hDev2 hDev3
  have hcGe : P.corr T2.βstar jF - T2.δ_sc / 8 - T2.δ_sc / 8 - T2.R.δ_c ≤ f64ValRat cJ := by
    have h1 := rat_le_of_neg_le_sub hcErr.1
    have h2 := rat_le_of_neg_le_sub hDev1.1
    have hsum := rat_add_le_add h2 hDev2.1
    rw [← Rat.sub_eq_add_neg (P.corr T2.βstar jF - T2.δ_sc / 8)] at hsum
    exact Rat.le_trans (rat_sub_le_r T2.R.δ_c hsum) h1
  have hcLe : f64ValRat cJ ≤ P.corr T2.βstar jF + T2.δ_sc / 8 + T2.δ_sc / 8 + T2.R.δ_c := by
    have h1 := rat_le_add_of_sub_le hcErr.2
    have h2 := rat_le_add_of_sub_le hDev1.2
    exact Rat.le_trans h1 (rat_add_le_r T2.R.δ_c (rat_add_le_add h2 hDev2.2))
  have hlnGe : P.lamNeg jF + P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      (T2.βstar k).abs) - T2.δ_sc / 8 - T2.R.δ_lam_elit ≤ f64ValRat lnEff := by
    have h1 := rat_le_of_neg_le_sub hlnErr.1
    have h2 := rat_add_le_l (P.lamNeg jF) (rat_le_of_neg_le_sub hDev3.1)
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h2
    exact Rat.le_trans (rat_sub_le_r T2.R.δ_lam_elit h2) h1
  have hlpGe : P.lamPos jF + P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      (T2.βstar k).abs) - T2.δ_sc / 8 - T2.R.δ_lam_elit ≤ f64ValRat lpEff := by
    have h1 := rat_le_of_neg_le_sub hlpErr.1
    have h2 := rat_add_le_l (P.lamPos jF) (rat_le_of_neg_le_sub hDev3.1)
    rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h2
    exact Rat.le_trans (rat_sub_le_r T2.R.δ_lam_elit h2) h1
  exact vsolvScalarProxStep_eq_zero hcF hlpF hlnF hloFin.1 hhiFin.1 hlo0 hhi0
    (rat_ident_margin_lo hloV hcGe hlnGe hsumδ) (rat_ident_margin_hi hhiV hcLe hlpGe hsumδ)

/-- **Inactive Singleton `GROUP_SGL` (`g1 - g0 = 1`, `sStar gF = 0`) Exact-Zero Identification (`<=
std3`):** -/
public theorem t2_sgl_inactive_singleton_prox_eq_zero {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) (hsz1 : P.g1 gF - P.g0 gF = 1)
    (jF : Fin P.p) (hjEq : jF.val = P.g0 gF) {β : RVec P.p}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {cJ aJ lpEff lnEff loJ hiJ : BitVec 64}
    (hcF : f64IsFinite cJ = true) (hlpF : f64IsFinite lpEff = true) (hlnF : f64IsFinite lnEff =
      true)
    (hloD : decodeLoBound loJ = some (P.lo jF)) (hhiD : decodeHiBound hiJ = some (P.hi jF))
    (hcErr : (f64ValRat cJ - (P.corr β jF + P.colSq jF * β jF)).abs ≤ T2.R.δ_c)
    (hlpErr : (f64ValRat lpEff - (P.lamPos jF + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) +
      eta64)
    (hlnErr : (f64ValRat lnEff - (P.lamNeg jF + P.gWeight gF)).abs ≤ u64 * (T2.R.M_lam + T2.R.M_w) +
      eta64) :
    vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ = 0#64 ∧
    f64ValRat cJ ≤ f64ValRat lpEff ∧
    -f64ValRat lnEff ≤ f64ValRat cJ ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j)
      (P.colSq jF * β j + P.corr β j))) ≤ ratSq (P.gWeight gF) := by
  have hδPos := T2.hsc.1
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hj0 : P.g0 gF ≤ jF.val := Nat.le_of_eq hjEq.symm
  have hj1 : jF.val < P.g1 gF := by
    rw [hjEq]; exact P.hgPtrMono gF
  have hg1Eq : P.g1 gF = P.g0 gF + 1 := by
    have h := Nat.add_sub_cancel' hg01
    rw [Nat.add_comm, hsz1, Nat.add_comm] at h; exact h.symm
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · exfalso; rw [hs0] at hge; exact Rat.not_le.mpr hδPos hge
    · exact ⟨h1, h2⟩
  have hZero : T2.βstar jF = 0 := t2_sgl_inact_βstar_zero T2 gF hKind hgwPos hs0 hj0 hj1
  have hSoftJ : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)).abs ≤ P.gWeight gF -
      T2.δ_sc := by
    have hle : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) := by
      unfold rangeSum
      rw [← finSum_ite_eq jF
        (ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)))]
      exact finSum_le fun c => by
        by_cases hc : c = jF
        · subst hc; simp only [hj0, hj1, and_self, ↓reduceIte]; exact Rat.le_refl
        · simp only [hc, ↓reduceIte]
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]; exact ratSq_nonneg _
          · simp only [hr, ↓reduceIte]; exact Rat.le_refl
    exact rat_le_of_sq_le (rat_abs_nonneg _) (rat_sub_nonneg_of_le hδLeGw)
      (by rw [rat_abs_sq]; exact Rat.le_trans hle hSoftStar)
  have hloV : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ P.corr T2.βstar jF ∧
      P.corr T2.βstar jF ≤ (P.lamPos jF + P.gWeight gF) - T2.δ_sc := by
    unfold ratSoftAsym at hSoftJ; rw [rat_abs_le_iff] at hSoftJ
    have hlp0 := P.hlamPos jF; have hln0 := P.hlamNeg jF
    have hgwSub0 : 0 ≤ P.gWeight gF - T2.δ_sc := rat_sub_nonneg_of_le hδLeGw
    have hnegGwSub : -(P.gWeight gF - T2.δ_sc) = -P.gWeight gF + T2.δ_sc := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    by_cases h1 : P.lamPos jF < P.corr T2.βstar jF
    · simp only [h1, ↓reduceIte] at hSoftJ
      have hhi : P.corr T2.βstar jF ≤ (P.lamPos jF + P.gWeight gF) - T2.δ_sc := by
        have h := rat_le_add_of_sub_le hSoftJ.2
        rwa [Rat.sub_eq_add_neg (P.gWeight gF), ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h
      have hlo : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ P.corr T2.βstar jF := by
        have hneg : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ 0 := by
          rw [Rat.neg_add, Rat.add_assoc, ← hnegGwSub]
          have hA : -P.lamNeg jF ≤ 0 := by
            have h := rat_neg_le_neg hln0; rwa [Rat.neg_zero] at h
          have hB : -(P.gWeight gF - T2.δ_sc) ≤ 0 := by
            have h := rat_neg_le_neg hgwSub0; rwa [Rat.neg_zero] at h
          have h := rat_add_le_add hA hB; rwa [Rat.add_zero] at h
        exact Rat.le_trans hneg (Rat.le_trans hlp0 (Rat.le_of_lt h1))
      exact ⟨hlo, hhi⟩
    · have h1Le : P.corr T2.βstar jF ≤ P.lamPos jF := rat_le_of_not_lt h1
      by_cases h2 : P.corr T2.βstar jF < -P.lamNeg jF
      · simp only [h1, h2, ↓reduceIte] at hSoftJ
        have hlo : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ P.corr T2.βstar jF := by
          have h := rat_sub_le_r (P.lamNeg jF) hSoftJ.1
          rw [Rat.add_sub_cancel, hnegGwSub, Rat.sub_eq_add_neg,
            rat_add_right_comm (-P.gWeight gF) T2.δ_sc (-P.lamNeg jF),
            Rat.add_comm (-P.gWeight gF) (-P.lamNeg jF), ← Rat.neg_add] at h
          exact h
        have hhi : P.corr T2.βstar jF ≤ (P.lamPos jF + P.gWeight gF) - T2.δ_sc := by
          have h := rat_add_le_l (P.lamPos jF) hgwSub0
          rw [Rat.add_zero, Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h
          exact Rat.le_trans h1Le h
        exact ⟨hlo, hhi⟩
      · have h2Ge : -P.lamNeg jF ≤ P.corr T2.βstar jF := rat_le_of_not_lt h2
        have hlo : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ P.corr T2.βstar jF := by
          have hB : -(P.gWeight gF - T2.δ_sc) ≤ 0 := by
            have h := rat_neg_le_neg hgwSub0; rwa [Rat.neg_zero] at h
          have h := rat_add_le_l (-P.lamNeg jF) hB
          rw [Rat.add_zero, hnegGwSub, ← Rat.add_assoc, ← Rat.neg_add] at h
          exact Rat.le_trans h h2Ge
        have hhi : P.corr T2.βstar jF ≤ (P.lamPos jF + P.gWeight gF) - T2.δ_sc := by
          have h := rat_add_le_l (P.lamPos jF) hgwSub0
          rw [Rat.add_zero, Rat.sub_eq_add_neg, ← Rat.add_assoc, ← Rat.sub_eq_add_neg] at h
          exact Rat.le_trans h1Le h
        exact ⟨hlo, hhi⟩
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) :=
    Rat.le_trans hβNear (rat_min_le_right _ _)
  have hDev1 : (P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc / 8 :=
    t2_corr_dev_le T2 hNear2 jF
  have hDev2 : (P.colSq jF * β jF).abs ≤ T2.δ_sc / 8 :=
    t2_colSq_beta_dev_le T2 jF hZero hNear2
  have hFpLe : T2.R.δ_c + (u64 * (T2.R.M_lam + T2.R.M_w) + eta64) ≤ T2.E_ident_fp := by
    have huNN := Rat.le_of_lt u64_pos
    have heNN := Rat.le_of_lt eta64_pos
    obtain ⟨_, h1, h2, _, _⟩ := t2_E_ident_parts_nn T2
    have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
    have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
    have h3 : u64 * T2.R.M_lam + eta64 ≤ (P.p : Rat) * (2 * T2.δ_w_v +
        16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have hRest0 : 0 ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v :=
        Rat.add_nonneg (Rat.add_nonneg T2.R.M_g_nonneg T2.R.M_z_nonneg) hMwv0
      have hTail0 : 0 ≤ (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 :=
        Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ)
          (by decide)
      have hlamLe : T2.R.M_lam ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 := by
        rw [Rat.add_assoc (T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam)]
        exact Rat.le_trans (rat_le_of_nonneg_add hRest0) (rat_le_of_add_nonneg hTail0)
      have h16u : u64 * T2.R.M_lam ≤ 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) := by
        have ha := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 16)
          (Rat.mul_nonneg huNN T2.R.hMlam)
        rw [Rat.one_mul, ← Rat.mul_assoc] at ha
        exact Rat.le_trans ha
          (Rat.mul_le_mul_of_nonneg_left hlamLe (Rat.mul_nonneg (by decide) huNN))
      have h16e : eta64 ≤ 16 * eta64 := by
        have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 16) heNN
        rwa [Rat.one_mul] at h
      have hIn : u64 * T2.R.M_lam + eta64 ≤ 2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z +
          T2.M_w_v + T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64 :=
        rat_add_le_add (Rat.le_trans h16u (rat_le_of_nonneg_add (Rat.mul_nonneg (by decide) hδwv0)))
          h16e
      have hm1 := Rat.mul_le_mul_of_nonneg_right hp1
        (Rat.add_nonneg (Rat.mul_nonneg huNN T2.R.hMlam) heNN)
      rw [Rat.one_mul] at hm1
      exact Rat.le_trans hm1 (Rat.mul_le_mul_of_nonneg_left hIn (Rat.natCast_nonneg (a := P.p)))
    have h4 : u64 * T2.R.M_w ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      have h64ge : (1 : Rat) ≤ 64 * ((P.p : Rat) + 1) := by
        have h1p : (1 : Rat) ≤ (P.p : Rat) + 1 := rat_le_of_nonneg_add Rat.natCast_nonneg
        have h := Rat.mul_le_mul_of_nonneg_left h1p (by decide : (0 : Rat) ≤ 64)
        rw [Rat.mul_one] at h; exact Rat.le_trans (by decide : (1 : Rat) ≤ 64) h
      have hm1 := Rat.mul_le_mul_of_nonneg_right h64ge (Rat.mul_nonneg huNN T2.R.hMw)
      rw [Rat.one_mul, ← Rat.mul_assoc] at hm1
      have hm2 := Rat.mul_le_mul_of_nonneg_left
        (rat_le_of_add_nonneg (a := T2.R.M_w) (by decide : (0 : Rat) ≤ 1))
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64)
          (Rat.add_nonneg (Rat.natCast_nonneg (a := P.p)) (by decide : (0 : Rat) ≤ 1))) huNN)
      exact Rat.le_trans hm1
        (Rat.le_trans hm2 (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) heNN)))
    unfold Tier2DualGapRegime.E_ident_fp
    rw [Rat.add_assoc _ (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) (64 * eta64)]
    have hsplit : u64 * (T2.R.M_lam + T2.R.M_w) + eta64 =
        (u64 * T2.R.M_lam + eta64) + u64 * T2.R.M_w := by
      rw [Rat.mul_add, rat_add_right_comm]
    rw [hsplit, ← Rat.add_assoc]
    have hL : T2.R.δ_c + (u64 * T2.R.M_lam + eta64) ≤
        T2.R.δ_c + T2.R.δ_lam_elit + (P.p : Rat) * T2.R.δ_z +
        (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have h0 := rat_add_le_r (u64 * T2.R.M_lam + eta64)
        (Rat.le_trans (rat_le_of_add_nonneg (a := T2.R.δ_c) h1) (rat_le_of_add_nonneg h2))
      exact Rat.le_trans h0 (rat_add_le_l _ h3)
    exact rat_add_le_add hL h4
  have hloFin : f64IsFinite loJ = true ∧ f64ValRat loJ = T2.loVal jF :=
    rat_decodeLo_fin (T2.hlo jF ▸ hloD)
  have hhiFin : f64IsFinite hiJ = true ∧ f64ValRat hiJ = T2.hiVal jF :=
    rat_decodeHi_fin (T2.hhi jF ▸ hhiD)
  have hlo0 : f64ValRat loJ ≤ 0 := by
    have h := (T2.hsc.2.1 jF).1; rw [T2.hlo jF, hZero] at h; rw [hloFin.2]; exact h
  have hhi0 : 0 ≤ f64ValRat hiJ := by
    have h := (T2.hsc.2.1 jF).2; rw [T2.hhi jF, hZero] at h; rw [hhiFin.2]; exact h
  have hsumδ : T2.δ_sc / 8 + T2.δ_sc / 8 + 0 +
      (T2.R.δ_c + (u64 * (T2.R.M_lam + T2.R.M_w) + eta64)) ≤ T2.δ_sc := by
    have hstep := rat_add_le_l (T2.δ_sc / 8 + T2.δ_sc / 8 + 0) (Rat.le_trans hFpLe hIdentFp)
    have heq : T2.δ_sc / 8 + T2.δ_sc / 8 + 0 + T2.δ_sc / 4 = (1 / 2) * T2.δ_sc := by
      have h8 : T2.δ_sc / 8 = (1 / 8) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
      have h4 : T2.δ_sc / 4 = (1 / 4) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
      rw [Rat.add_zero, h8, h4, ← Rat.add_mul,
        rat_f_add 1 8 1 8 1 4 (by decide) (by decide) (by decide) rfl,
        ← Rat.add_mul, rat_f_add 1 4 1 4 1 2 (by decide) (by decide) (by decide) rfl]
    have h12 := Rat.mul_le_mul_of_nonneg_right
      (rat_fle_i 1 2 1 (by decide) (by decide)) (Rat.le_of_lt hδPos)
    rw [Rat.one_mul] at h12
    exact Rat.le_trans hstep (heq ▸ h12)
  rw [rat_abs_le_iff] at hcErr hlpErr hlnErr hDev1 hDev2
  have hcGe : P.corr T2.βstar jF - T2.δ_sc / 8 - T2.δ_sc / 8 - T2.R.δ_c ≤ f64ValRat cJ := by
    have h1 := rat_le_of_neg_le_sub hcErr.1
    have h2 := rat_le_of_neg_le_sub hDev1.1
    have hsum := rat_add_le_add h2 hDev2.1
    rw [← Rat.sub_eq_add_neg (P.corr T2.βstar jF - T2.δ_sc / 8)] at hsum
    exact Rat.le_trans (rat_sub_le_r T2.R.δ_c hsum) h1
  have hcLe : f64ValRat cJ ≤ P.corr T2.βstar jF + T2.δ_sc / 8 + T2.δ_sc / 8 + T2.R.δ_c := by
    have h1 := rat_le_add_of_sub_le hcErr.2
    have h2 := rat_le_add_of_sub_le hDev1.2
    exact Rat.le_trans h1 (rat_add_le_r T2.R.δ_c (rat_add_le_add h2 hDev2.2))
  have hlnGe : P.lamNeg jF + P.gWeight gF - 0 - (u64 * (T2.R.M_lam + T2.R.M_w) + eta64) ≤
      f64ValRat lnEff := by
    rw [rat_sub_zero]; exact rat_le_of_neg_le_sub hlnErr.1
  have hlpGe : P.lamPos jF + P.gWeight gF - 0 - (u64 * (T2.R.M_lam + T2.R.M_w) + eta64) ≤
      f64ValRat lpEff := by
    rw [rat_sub_zero]; exact rat_le_of_neg_le_sub hlpErr.1
  have hcLo := rat_ident_margin_lo hloV.1 hcGe hlnGe hsumδ
  have hcHi := rat_ident_margin_hi hloV.2 hcLe hlpGe hsumδ
  refine ⟨vsolvScalarProxStep_eq_zero hcF hlpF hlnF hloFin.1 hhiFin.1 hlo0 hhi0 hcLo hcHi,
    hcHi, hcLo, ?_⟩
  have hSing : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.colSq jF * β j + P.corr β j))) =
      ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF + P.corr β jF)) := by
    unfold rangeSum
    rw [← finSum_ite_eq jF (ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF +
      P.corr β jF)))]
    refine finSum_congr fun k => ?_
    by_cases hk : k = jF
    · subst hk; simp only [hj0, hj1, and_self, ↓reduceIte]
    · have hne : k.val ≠ jF.val := fun h => hk (Fin.ext h)
      have hnot : ¬ (P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := fun ⟨h0, h1⟩ => by
        rw [hg1Eq] at h1
        have heq : k.val = P.g0 gF := Nat.le_antisymm (Nat.le_of_lt_succ h1) h0
        exact hne (heq.trans hjEq.symm)
      simp only [hk, hnot, ↓reduceIte]
  rw [hSing]
  have hSoftNow : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF + P.corr β jF)).abs ≤
      P.gWeight gF := by
    have hlip := ratSoftAsym_lip (P.hlamPos jF) (P.hlamNeg jF)
      (x := P.colSq jF * β jF + P.corr β jF) (y := P.corr T2.βstar jF)
    have hdiff : (P.colSq jF * β jF + P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc := by
      have hre : P.colSq jF * β jF + P.corr β jF - P.corr T2.βstar jF =
          P.colSq jF * β jF + (P.corr β jF - P.corr T2.βstar jF) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]
      rw [hre]
      have htri := rat_abs_add_le (P.colSq jF * β jF) (P.corr β jF - P.corr T2.βstar jF)
      have h2 := rat_add_le_add (rat_abs_le_iff.mpr hDev2) (rat_abs_le_iff.mpr hDev1)
      have h4 : T2.δ_sc / 8 + T2.δ_sc / 8 ≤ T2.δ_sc := by
        have h8 : T2.δ_sc / 8 = (1 / 8) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
        rw [h8, ← Rat.add_mul, rat_f_add 1 8 1 8 1 4 (by decide) (by decide) (by decide) rfl]
        have h := Rat.mul_le_mul_of_nonneg_right
          (rat_fle_i 1 4 1 (by decide) (by decide)) (Rat.le_of_lt hδPos)
        rwa [Rat.one_mul] at h
      exact Rat.le_trans htri (Rat.le_trans h2 h4)
    have htri := rat_abs_add_le (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF))
      (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF + P.corr β jF) -
        ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF))
    rw [Rat.add_comm (ratSoftAsym _ _ (P.corr T2.βstar jF)), Rat.sub_add_cancel] at htri
    have hsum := rat_add_le_add hSoftJ (Rat.le_trans hlip hdiff)
    rw [Rat.sub_add_cancel] at hsum
    exact Rat.le_trans htri hsum
  exact rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn (Rat.le_of_lt hgwPos)]; exact hSoftNow)

private theorem t2_sgl_inact_sqrt_le_gw {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hδLeGw : T2.δ_sc ≤ P.gWeight gF)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4) {s : RVec P.p}
    (hSSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (s k)) ≤
      ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc))
    {sSq : BitVec 64} (hsSqF : f64IsFinite sSq = true) (hsSqNN : 0 ≤ f64ValRat sSq)
    (hsSqUb : f64ValRat sSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) *
      rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (s k)) + 16 * ((P.p : Rat) + 1) * eta64) :
    f64IsFinite (f64Sqrt sSq) = true ∧ f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF := by
  have hδPos := T2.hsc.1
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp21 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
    exact pow2Z_sum2_le (c := 21) rfl hp20 h1
  have h16p25 : 16 * ((P.p : Rat) + 1) ≤ pow2Z 25 :=
    pow2Z_mul_const_le (c := 25) 4 16 rfl rfl hp21
  have hgwMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans hgwMw T2.R.hNoOverflow.2.2.2.2.2.1
  have hTailIdent : 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 ≤ T2.E_ident_fp := by
    obtain ⟨h1, h2, h3, h4, _⟩ := t2_E_ident_parts_nn T2
    unfold Tier2DualGapRegime.E_ident_fp
    rw [Rat.add_assoc _ (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) (64 * eta64)]
    exact rat_le_of_nonneg_add (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3) h4)
  have hp1NN : 0 ≤ (P.p : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have hpuNN : 0 ≤ ((P.p : Rat) + 1) * u64 := Rat.mul_nonneg hp1NN huNN
  have hgwHalfNN : 0 ≤ P.gWeight gF - (1 / 2) * T2.δ_sc := by
    have h := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 1 2 1 (by decide) (by decide))
      (Rat.le_of_lt hδPos)
    rw [Rat.one_mul] at h
    exact rat_sub_nonneg_of_le (Rat.le_trans h hδLeGw)
  let B : Rat :=
    (1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (1 / 2) * T2.δ_sc) +
    (8 * eta64 + ((P.p : Rat) + 1) * u64)
  have h18puNN : 0 ≤ 1 + 8 * ((P.p : Rat) + 1) * u64 := by
    rw [Rat.mul_assoc 8]; exact Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) hpuNN)
  have h8ePuNN : 0 ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide) heNN) hpuNN
  have hBnn : 0 ≤ B := Rat.add_nonneg (Rat.mul_nonneg h18puNN hgwHalfNN) h8ePuNN
  have h16pe : 16 * ((P.p : Rat) + 1) * eta64 ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
    have he1 := pow2Z_mul_le_z (c := -1050) (Rat.mul_nonneg (by decide) hp1NN) heNN h16p25
      eta64_le_pow2Z_z (by decide)
    have hlo : pow2Z (-53) ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right
        (rat_le_of_nonneg_add (Rat.natCast_nonneg (a := P.p)) : (1 : Rat) ≤ (P.p : Rat) + 1) huNN
      rw [Rat.one_mul] at h1
      exact Rat.le_trans h1 (rat_le_of_nonneg_add (Rat.mul_nonneg (by decide) heNN))
    have hsq : ratSq (pow2Z (-53)) ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-53))), rat_abs_of_nn h8ePuNN]; exact hlo)
    unfold ratSq at hsq; rw [← pow2Z_add] at hsq
    exact Rat.le_trans he1 (Rat.le_trans (pow2Z_le_of_le (by decide)) hsq)
  have hsqLeB : f64ValRat sSq ≤ ratSq B := by
    have h1 : 1 + 16 * ((P.p : Rat) + 1) * u64 ≤ ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) := by
      rw [rat_sq_add, show ratSq (1 : Rat) = 1 from by unfold ratSq; exact Rat.mul_one 1,
        Rat.mul_one, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2, rat_nmul 2 8 16 rfl]
      exact rat_le_of_add_nonneg (ratSq_nonneg _)
    have h16puNN : 0 ≤ 1 + 16 * ((P.p : Rat) + 1) * u64 := by
      rw [Rat.mul_assoc 16]; exact Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) hpuNN)
    have h2 := Rat.mul_le_mul_of_nonneg_left hSSq h16puNN
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (P.gWeight gF - (1 / 2) * T2.δ_sc))
    have hcross : 0 ≤ 2 * ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF -
        (1 / 2) * T2.δ_sc)) * (8 * eta64 + ((P.p : Rat) + 1) * u64) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h18puNN hgwHalfNN)) h8ePuNN
    have hBexp : ratSq B = ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) *
        ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc) +
        2 * ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (1 / 2) * T2.δ_sc)) *
          (8 * eta64 + ((P.p : Rat) + 1) * u64) +
        ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
      dsimp only [B]; rw [rat_sq_add, rat_sq_mul]
    rw [hBexp]
    exact Rat.le_trans hsSqUb (rat_add_le_add
      (Rat.le_trans (Rat.le_trans h2 h3) (rat_le_of_add_nonneg hcross)) h16pe)
  have hBLeGw : (1 + 5 * u64) * B + 8 * eta64 ≤ P.gWeight gF := by
    have hMw1NN : 0 ≤ T2.R.M_w + 1 := Rat.add_nonneg T2.R.hMw (by decide)
    have hgwSubLeMw1 : P.gWeight gF - (1 / 2) * T2.δ_sc ≤ T2.R.M_w + 1 := by
      have h0 : P.gWeight gF - (1 / 2) * T2.δ_sc ≤ P.gWeight gF := by
        have h := rat_sub_le_l (P.gWeight gF) (Rat.mul_nonneg (rat_f_nn 1 2 (by decide))
          (Rat.le_of_lt hδPos))
        rwa [rat_sub_zero] at h
      exact Rat.le_trans h0 (Rat.le_trans hgwMw (rat_le_of_add_nonneg (by decide)))
    have hB1 : B ≤ (P.gWeight gF - (1 / 2) * T2.δ_sc) +
        9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hgwSubLeMw1
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) hpuNN)
      have hm2 := Rat.mul_le_mul_of_nonneg_left
        (rat_le_of_nonneg_add T2.R.hMw : (1 : Rat) ≤ T2.R.M_w + 1) hpuNN
      rw [Rat.mul_one] at hm2
      dsimp only [B]
      rw [Rat.add_mul 1, Rat.one_mul, Rat.mul_assoc 8 ((P.p : Rat) + 1) u64,
        Rat.add_assoc (P.gWeight gF - (1 / 2) * T2.δ_sc),
        Rat.add_comm (8 * eta64) (((P.p : Rat) + 1) * u64),
        ← Rat.add_assoc (8 * (((P.p : Rat) + 1) * u64) * _),
        ← Rat.add_assoc (P.gWeight gF - (1 / 2) * T2.δ_sc)]
      have hsum := rat_add_le_add hm hm2
      have h81 : 8 * (((P.p : Rat) + 1) * u64) * (T2.R.M_w + 1) +
          ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) =
          9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := by
        rw [Rat.mul_assoc 8, Rat.mul_assoc 9, Rat.mul_assoc 9]
        conv => lhs; rhs; rw [← Rat.one_mul (((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1))]
        rw [← Rat.add_mul, rat_nadd 8 1 9 rfl, Rat.mul_assoc ((P.p : Rat) + 1) u64]
      rw [h81] at hsum
      exact rat_add_le_r (8 * eta64) (rat_add_le_l _ hsum)
    have hpu1 : 16 * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
      have hm := pow2Z_mul_le_z (c := -28) (Rat.mul_nonneg (by decide) hp1NN) huNN h16p25
        u64_le_pow2Z_z (by decide)
      rw [pow2Z_inv_pow2_nat 2 4 (-2) (by decide) rfl rfl]
      exact Rat.le_trans hm (pow2Z_le_of_le (by decide))
    have hB2 : B ≤ 2 * (T2.R.M_w + 1) + 8 * eta64 := by
      have h9le16 : 9 * ((P.p : Rat) + 1) * u64 ≤ 1 := by
        have h9 := Rat.mul_le_mul_of_nonneg_right (by decide : (9 : Rat) ≤ 16) hpuNN
        rw [← Rat.mul_assoc, ← Rat.mul_assoc] at h9
        exact Rat.le_trans h9 (Rat.le_trans hpu1 (rat_fle_i 1 4 1 (by decide) (by decide)))
      have hm := Rat.mul_le_mul_of_nonneg_right h9le16 hMw1NN
      rw [Rat.one_mul] at hm
      have hsum := rat_add_le_r (8 * eta64) (rat_add_le_add hgwSubLeMw1 hm)
      have h2m : (T2.R.M_w + 1) + (T2.R.M_w + 1) = 2 * (T2.R.M_w + 1) := by
        have h : (1 : Rat) * (T2.R.M_w + 1) + 1 * (T2.R.M_w + 1) = (1 + 1) * (T2.R.M_w + 1) :=
          (Rat.add_mul 1 1 _).symm
        rwa [Rat.one_mul, rat_nadd 1 1 2 rfl] at h
      rw [h2m] at hsum; exact Rat.le_trans hB1 hsum
    have h5uB : 5 * u64 * B ≤ 16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hB2
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 5) huNN)
      have hdist : 5 * u64 * (2 * (T2.R.M_w + 1) + 8 * eta64) =
          10 * (u64 * (T2.R.M_w + 1)) + 5 * u64 * (8 * eta64) := by
        rw [Rat.mul_add, ← Rat.mul_assoc (5 * u64) 2, rat_mul_right_comm 5 u64 2,
          rat_nmul 5 2 10 rfl, Rat.mul_assoc 10]
      rw [hdist] at hm1
      have h10 : 10 * (u64 * (T2.R.M_w + 1)) ≤ 16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := by
        have h16ge : (10 : Rat) ≤ 16 * ((P.p : Rat) + 1) := by
          have h := Rat.mul_le_mul_of_nonneg_left
            (rat_le_of_nonneg_add (Rat.natCast_nonneg (a := P.p)) : (1 : Rat) ≤ (P.p : Rat) + 1)
            (by decide : (0 : Rat) ≤ 16)
          rw [Rat.mul_one] at h; exact Rat.le_trans (by decide : (10 : Rat) ≤ 16) h
        have hm := Rat.mul_le_mul_of_nonneg_right h16ge (Rat.mul_nonneg huNN hMw1NN)
        rwa [← Rat.mul_assoc (16 * ((P.p : Rat) + 1))] at hm
      have h5u1 : 5 * u64 ≤ 1 := by
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (rat_le_of_nonneg_add (Rat.natCast_nonneg (a := P.p)) : (1 : Rat) ≤ (P.p : Rat) + 1) huNN
        rw [Rat.one_mul] at h1
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Rat) ≤ 5)
        have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (5 : Rat) ≤ 16) hpuNN
        rw [← Rat.mul_assoc 5] at h2
        rw [← Rat.mul_assoc 5, ← Rat.mul_assoc 16] at h3
        exact Rat.le_trans h2
          (Rat.le_trans h3 (Rat.le_trans hpu1 (rat_fle_i 1 4 1 (by decide) (by decide))))
      have hm3 := Rat.mul_le_mul_of_nonneg_right h5u1
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) heNN)
      rw [Rat.one_mul] at hm3
      exact Rat.le_trans hm1 (rat_add_le_add h10 hm3)
    have hsumB : B + 5 * u64 * B + 8 * eta64 ≤
        (P.gWeight gF - (1 / 2) * T2.δ_sc) +
        (25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64) := by
      have h1 := rat_add_le_r (8 * eta64) (rat_add_le_add hB1 h5uB)
      have hre : (P.gWeight gF - (1 / 2) * T2.δ_sc + 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
          8 * eta64) + (16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64) + 8 * eta64 =
          (P.gWeight gF - (1 / 2) * T2.δ_sc) +
          (25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64) := by
        have aux : ∀ g a b c : Rat, (g + a + c) + (b + c) + c = g + ((a + b) + ((c + c) + c)) :=
          fun g a b c => by
            rw [Rat.add_assoc g a c, Rat.add_assoc g (a + c),
              Rat.add_assoc g (a + c + (b + c)) c, Rat.add_assoc (a + c) (b + c) c,
              Rat.add_assoc a c (b + c + c), Rat.add_assoc b c c,
              Rat.add_left_comm c b (c + c), ← Rat.add_assoc a b, ← Rat.add_assoc c c c]
        rw [aux,
          show 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
            16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) =
            25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) from by
            rw [Rat.mul_assoc 9, Rat.mul_assoc 9, Rat.mul_assoc 16, Rat.mul_assoc 16,
              ← Rat.add_mul, rat_nadd 9 16 25 rfl, ← Rat.mul_assoc 25, ← Rat.mul_assoc 25],
          show (8 * eta64 + 8 * eta64) + 8 * eta64 = 24 * eta64 from by
            rw [← Rat.add_mul, rat_nadd 8 8 16 rfl, ← Rat.add_mul, rat_nadd 16 8 24 rfl]]
      rwa [hre] at h1
    have h25le : 25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 24 * eta64 ≤
        (1 / 2) * T2.δ_sc := by
      have hA : 25 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) ≤
          64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) := by
        rw [Rat.mul_assoc 25, Rat.mul_assoc 25, Rat.mul_assoc 64, Rat.mul_assoc 64]
        exact Rat.mul_le_mul_of_nonneg_right (by decide : (25 : Rat) ≤ 64)
          (Rat.mul_nonneg hpuNN hMw1NN)
      have hB : 24 * eta64 ≤ 64 * eta64 :=
        Rat.mul_le_mul_of_nonneg_right (by decide : (24 : Rat) ≤ 64) heNN
      have h42 : T2.δ_sc / 4 ≤ (1 / 2) * T2.δ_sc := by
        rw [rat_div_mul_assoc, Rat.one_mul, ← Rat.one_mul T2.δ_sc, ← rat_div_mul_assoc 1 4,
          ← rat_div_mul_assoc 1 2]
        exact Rat.mul_le_mul_of_nonneg_right
          (rat_fle 1 4 1 2 (by decide) (by decide) (by decide)) (Rat.le_of_lt hδPos)
      exact Rat.le_trans (rat_add_le_add hA hB)
        (Rat.le_trans hTailIdent (Rat.le_trans hIdentFp h42))
    rw [Rat.add_mul, Rat.one_mul]
    have htot := Rat.le_trans hsumB (rat_add_le_l _ h25le)
    rwa [Rat.sub_add_cancel] at htot
  have hsSq900 : f64ValRat sSq ≤ pow2Z 900 := by
    have hBLeGw' : B ≤ P.gWeight gF := by
      have h1 : B ≤ (1 + 5 * u64) * B + 8 * eta64 := by
        rw [Rat.add_mul, Rat.one_mul]
        exact Rat.le_trans (rat_le_of_add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) huNN)
          hBnn)) (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) heNN))
      exact Rat.le_trans h1 hBLeGw
    have h1 : ratSq B ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hBnn, rat_abs_of_nn (Rat.le_of_lt hgwPos)]; exact hBLeGw')
    have h2 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have hA : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.le_of_lt hgwPos), rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 100))]
          exact hgwHi)
      unfold ratSq at hA ⊢; rw [← pow2Z_add] at hA; exact hA
    exact Rat.le_trans hsqLeB (Rat.le_trans h1 (Rat.le_trans h2 (pow2Z_le_of_le (by decide))))
  have hsqFin := (fsqrt_finite_of_nonneg hsSqF hsSqNN).2
  have hup := ivNextUp_sqrt_5u hsSqF hsSqNN hsSq900 hsqFin
  have hlt := f64ValRat_lt_nextUp hsqFin (by
    have h1 := hup.1
    rwa [f64IsFinite_ivNextUp _ (isFloatNaN_of_f64IsFinite_true hsqFin)] at h1)
  rw [← ivNextUp_valRat_eq_f64NextUp _ (isFloatNaN_of_f64IsFinite_true hsqFin)] at hlt
  have hupB := hup.2.2.2 B hBnn hsqLeB
  exact ⟨hsqFin, Rat.le_trans (Rat.le_of_lt hlt) (Rat.le_trans hupB hBLeGw)⟩

/-- **Inactive Multi-Coord `GROUP_SGL` (`sStar gF = 0`) Norm & Descent Theorem (`<= std3`):**
Proves `zero_in_box = true`, exact `‖soft(Lg β_g + corr_g)‖₂ ≤ gw` (for
`t2_sgl_inactive_zero_descent`),
AND FP `s_norm = f64Sqrt s_sq ≤ gw` (`t_star = 0.0`, `β'_g = 0`)! -/
public theorem t2_sgl_inactive_snorm_le_gw {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {Lg : Rat} (hLg0 : 0 ≤ Lg) (hLgLe : Lg ≤ T2.R.L_max)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4) :
    (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.loVal k ≤ 0 ∧ 0 ≤ T2.hiVal k) ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
      ratSq (P.gWeight gF - (3 / 4) * T2.δ_sc) ∧
    ∀ (s : RVec P.p),
      (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k)).abs ≤
          T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)) →
      rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (s k)) ≤ ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc) ∧
      ∀ sSq : BitVec 64,
        f64IsFinite sSq = true → 0 ≤ f64ValRat sSq →
        f64ValRat sSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (s k)) +
          16 * ((P.p : Rat) + 1) * eta64 →
        f64IsFinite (f64Sqrt sSq) = true ∧ f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF := by
  have hδPos := T2.hsc.1; have hLPos := t2_L_ident_pos T2
  have huNN := Rat.le_of_lt u64_pos
  have heNN := Rat.le_of_lt eta64_pos
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · exfalso; rw [hs0] at hge; exact Rat.not_le.mpr hδPos hge
    · exact ⟨h1, h2⟩
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 :=
    fun _ hk0 hk1 => t2_sgl_inact_βstar_zero T2 gF hKind hgwPos hs0 hk0 hk1
  have hZeroInBox : ∀ k : Fin P.p,
      P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.loVal k ≤ 0 ∧ 0 ≤ T2.hiVal k := fun k hk0 hk1 => by
    have h1 := (T2.hsc.2.1 k).1; have h2 := (T2.hsc.2.1 k).2
    rw [T2.hlo k, hβs0 k hk0 hk1] at h1; rw [T2.hhi k, hβs0 k hk0 hk1] at h2; exact ⟨h1, h2⟩
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) :=
    Rat.le_trans hβNear (rat_min_le_right _ _)
  have hLgSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (Lg * β k)) ≤ ratSq (T2.δ_sc / 8) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (Lg * β k)) ≤ ratSq Lg * normSq (vecSub β T2.βstar) := by
      have heq : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (Lg * β k)) =
          ratSq Lg * rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (β k - T2.βstar k)) := by
        unfold rangeSum; rw [← finSum_mul_left]
        exact finSum_congr fun k => by
          by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte, hβs0 k hr.1 hr.2, rat_sub_zero]
            exact rat_sq_mul _ _
          · simp only [hr, ↓reduceIte, Rat.mul_zero]
      have hsub : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (β k - T2.βstar k)) ≤ normSq (vecSub β T2.βstar) := by
        unfold rangeSum normSq vecSub
        exact finSum_le fun k => by
          by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]; exact Rat.le_refl
          · simp only [hr, ↓reduceIte]; exact ratSq_nonneg _
      rw [heq]; exact Rat.mul_le_mul_of_nonneg_left hsub (ratSq_nonneg _)
    have hLgHalf : Lg ≤ T2.L_ident / 2 := Rat.le_trans hLgLe (t2_L_ident_half_parts T2).1
    have hsq : ratSq Lg ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hLg0, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hLPos) (by decide))]
        exact hLgHalf)
    have hm := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsq hNear2
    rw [t2_ident_cancel_sq T2] at hm
    exact Rat.le_trans h1 hm
  have hCorrSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (P.corr β k - P.corr T2.βstar k)) ≤ ratSq (T2.δ_sc / 8) := by
    have h1 := rangeSum_le (g0 := P.g0 gF) (g1 := P.g1 gF) fun k _ _ => t2_corr_diff_sq_le T2 β k
    rw [rangeSum_const hg01 hg1p] at h1
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le _ _) hg1p)
    have hnpNN : 0 ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)
    have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hnpNN, rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hLPos) (by decide))]
        exact (t2_L_ident_half_parts T2).2.1)
    have hm1 := Rat.mul_le_mul_of_nonneg_right hszLeP
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X))
        (Rat.mul_nonneg hnpNN (normSq_nonneg (vecSub β T2.βstar))))
    have hre : (P.p : Rat) * (((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) := by
      unfold ratSq
      rw [← Rat.mul_assoc (P.p : Rat), ← Rat.mul_assoc (P.p : Rat),
        Rat.mul_comm (P.p : Rat) (P.n : Rat),
        ← Rat.mul_assoc ((P.n : Rat) * (P.p : Rat) * (T2.R.M_X * T2.R.M_X))]
    rw [hre] at hm1
    have hm2 := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsq hNear2
    rw [t2_ident_cancel_sq T2] at hm2
    exact Rat.le_trans h1 (Rat.le_trans hm1 hm2)
  have hExactSoft : rangeSum (P.g0 gF) (P.g1 gF)
      (fun k => ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
      ratSq (P.gWeight gF - (3 / 4) * T2.δ_sc) := by
    have hlip : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) -
          ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k)) ≤
        ratSq ((Lg * β k) + (P.corr β k - P.corr T2.βstar k)) := fun k _ _ => by
      have hl := ratSoftAsym_lip (P.hlamPos k) (P.hlamNeg k)
        (x := Lg * β k + P.corr β k) (y := P.corr T2.βstar k)
      rw [show Lg * β k + P.corr β k - P.corr T2.βstar k =
        Lg * β k + (P.corr β k - P.corr T2.βstar k) from by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]] at hl
      exact rat_sq_le_sq_of_abs_le hl
    have hδ8NN : 0 ≤ T2.δ_sc / 8 := rat_div_nonneg (Rat.le_of_lt hδPos) (by decide)
    have hDiffSq := Rat.le_trans (rangeSum_le hlip)
      (rat_minkowski_rangeSum hg01 hg1p hδ8NN hδ8NN hLgSq hCorrSq (fun _ _ _ => rat_abs_add_le _ _))
    have hTot := rat_minkowski_rangeSum hg01 hg1p (rat_sub_nonneg_of_le hδLeGw)
      (Rat.add_nonneg hδ8NN hδ8NN) hSoftStar hDiffSq (fun _ _ _ => rat_abs_add_le _ _)
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k) +
          (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) -
            ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) :=
      rangeSum_congr fun k _ _ => by
        congr 1; rw [Rat.add_comm, Rat.sub_add_cancel]
    have h34 : (P.gWeight gF - T2.δ_sc) + (T2.δ_sc / 8 + T2.δ_sc / 8) =
        P.gWeight gF - (3 / 4) * T2.δ_sc := by
      have h8 : T2.δ_sc / 8 = (1 / 8) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
      rw [h8, ← Rat.add_mul, rat_f_add 1 8 1 8 1 4 (by decide) (by decide) (by decide) rfl,
        Rat.sub_eq_add_neg (P.gWeight gF), Rat.sub_eq_add_neg (P.gWeight gF), Rat.add_assoc]
      congr 1
      have h1 : (-T2.δ_sc) + (1 / 4) * T2.δ_sc = -((3 / 4) * T2.δ_sc) := by
        have hsum : (3 / 4 : Rat) * T2.δ_sc + (1 / 4) * T2.δ_sc = T2.δ_sc := by
          rw [← Rat.add_mul, rat_f_add 3 4 1 4 1 1 (by decide) (by decide) (by decide) rfl,
            rat_div_one, Rat.one_mul]
        conv => lhs; lhs; rw [← hsum]
        rw [Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      exact h1
    rwa [hcongr, h34] at hTot
  refine ⟨hZeroInBox, hExactSoft, fun s hsErr => ?_⟩
  let e : Rat := T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)
  have heNN' : 0 ≤ e :=
    Rat.add_nonneg T2.R.δ_z_nonneg (Rat.mul_nonneg huNN (Rat.add_nonneg T2.R.M_z_nonneg
      T2.R.δ_z_nonneg))
  have hpeLeIdent : (P.p : Rat) * e ≤ T2.E_ident_fp := by
    obtain ⟨h1', h2', h3', h4', h5'⟩ := t2_E_ident_parts_nn T2
    have hδzLeMw : T2.R.δ_z ≤ T2.R.M_w := by
      have h1 : (P.p : Rat) * T2.R.δ_z ≤ T2.E_ident_fp := by
        unfold Tier2DualGapRegime.E_ident_fp
        rw [Rat.add_assoc _ (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) (64 * eta64)]
        exact Rat.le_trans (rat_le_of_nonneg_add (Rat.add_nonneg h1' h2'))
          (Rat.le_trans (rat_le_of_add_nonneg h4') (rat_le_of_add_nonneg h5'))
      have h2 := Rat.mul_le_mul_of_nonneg_right hp1 T2.R.δ_z_nonneg
      rw [Rat.one_mul] at h2
      have h41 : T2.δ_sc / 4 ≤ T2.δ_sc := by
        have h4 : T2.δ_sc / 4 = (1 / 4) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
        rw [h4]
        have h := Rat.mul_le_mul_of_nonneg_right
          (rat_fle_i 1 4 1 (by decide) (by decide)) (Rat.le_of_lt hδPos)
        rwa [Rat.one_mul] at h
      exact Rat.le_trans h2 (Rat.le_trans h1 (Rat.le_trans hIdentFp
        (Rat.le_trans h41 (Rat.le_trans hδLeGw (T2.R.hgwHi gF)))))
    unfold Tier2DualGapRegime.E_ident_fp
    rw [Rat.add_assoc _ (64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1)) (64 * eta64)]
    have h3 : (P.p : Rat) * (u64 * T2.R.δ_z) ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
        64 * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left hδzLeMw huNN) (Rat.natCast_nonneg (a := P.p))
      have hpLe : (P.p : Rat) ≤ 64 * ((P.p : Rat) + 1) := by
        have h1 := rat_le_of_add_nonneg (a := (P.p : Rat)) (by decide : (0 : Rat) ≤ 1)
        have h2 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 64)
          (Rat.add_nonneg (Rat.natCast_nonneg (a := P.p)) (by decide : (0 : Rat) ≤ 1))
        rw [Rat.one_mul] at h2; exact Rat.le_trans h1 h2
      have hm2 := Rat.mul_le_mul_of_nonneg_right hpLe (Rat.mul_nonneg huNN T2.R.hMw)
      rw [← Rat.mul_assoc (64 * ((P.p : Rat) + 1))] at hm2
      have hm3 := Rat.mul_le_mul_of_nonneg_left
        (rat_le_of_add_nonneg (a := T2.R.M_w) (by decide : (0 : Rat) ≤ 1))
        (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 64)
          (Rat.add_nonneg (Rat.natCast_nonneg (a := P.p)) (by decide : (0 : Rat) ≤ 1))) huNN)
      exact Rat.le_trans hm1 (Rat.le_trans hm2
        (Rat.le_trans hm3 (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) heNN))))
    have hIn : u64 * T2.R.M_z ≤ 2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
        T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64 := by
      have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have hTail0 : 0 ≤ T2.M_w_v + T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 :=
        Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg hMwv0 T2.R.hMlam)
          (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw) T2.R.hMβ)) (by decide)
      have hMzLe : T2.R.M_z ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1 := by
        have h1 := rat_le_of_nonneg_add (b := T2.R.M_z) T2.R.M_g_nonneg
        have h2 := rat_le_of_add_nonneg (a := T2.R.M_g + T2.R.M_z) hTail0
        rw [← Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc] at h2
        exact Rat.le_trans h1 h2
      have h16 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 16)
        (Rat.mul_nonneg huNN T2.R.M_z_nonneg)
      rw [Rat.one_mul, ← Rat.mul_assoc] at h16
      have h16' := Rat.le_trans h16
        (Rat.mul_le_mul_of_nonneg_left hMzLe (Rat.mul_nonneg (by decide) huNN))
      exact Rat.le_trans h16' (Rat.le_trans
        (rat_le_of_nonneg_add (Rat.mul_nonneg (by decide) hδwv0))
        (rat_le_of_add_nonneg (Rat.mul_nonneg (by decide) heNN)))
    have hm := Rat.mul_le_mul_of_nonneg_left hIn (Rat.natCast_nonneg (a := P.p))
    have hpeEq : (P.p : Rat) * e =
        (P.p : Rat) * T2.R.δ_z + (P.p : Rat) * (u64 * T2.R.M_z) +
          (P.p : Rat) * (u64 * T2.R.δ_z) := by
      dsimp only [e]; rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, ← Rat.add_assoc]
    rw [hpeEq]
    have h0 := rat_le_of_nonneg_add (b := (P.p : Rat) * T2.R.δ_z) (Rat.add_nonneg h1' h2')
    exact rat_add_le_add (rat_add_le_add h0 hm) h3
  have hErrSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
      ratSq (T2.δ_sc / 4) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => ratSq e) :=
      rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn heNN']; exact hsErr k hk0 hk1)
    rw [rangeSum_const hg01 hg1p] at h1
    have hszLeP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
      have hsz : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.sub_le (P.g1 gF) (P.g0 gF)) hg1p)
      have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
        unfold ratSq
        have h := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p))
        rwa [Rat.one_mul] at h
      exact Rat.le_trans hsz hpSq
    have hm := Rat.mul_le_mul_of_nonneg_right hszLeP2 (ratSq_nonneg e)
    have hpeSq : ratSq ((P.p : Rat) * e) ≤ ratSq (T2.δ_sc / 4) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg Rat.natCast_nonneg heNN'),
          rat_abs_of_nn (rat_div_nonneg (Rat.le_of_lt hδPos) (by decide))]
        exact Rat.le_trans hpeLeIdent hIdentFp)
    rw [← rat_sq_mul] at hm
    exact Rat.le_trans h1 (Rat.le_trans hm hpeSq)
  have hSSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (s k)) ≤ ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc) := by
    have hgw34NN : 0 ≤ P.gWeight gF - (3 / 4) * T2.δ_sc := by
      have h := Rat.mul_le_mul_of_nonneg_right (rat_fle_i 3 4 1 (by decide) (by decide))
        (Rat.le_of_lt hδPos)
      rw [Rat.one_mul] at h
      exact rat_sub_nonneg_of_le (Rat.le_trans h hδLeGw)
    have hTot := rat_minkowski_rangeSum hg01 hg1p hgw34NN
      (rat_div_nonneg (Rat.le_of_lt hδPos) (by decide)) hExactSoft hErrSq
      (fun _ _ _ => rat_abs_add_le _ _)
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) +
          (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (s k)) :=
      rangeSum_congr fun k _ _ => by congr 1; rw [Rat.add_comm, Rat.sub_add_cancel]
    have h12 : (P.gWeight gF - (3 / 4) * T2.δ_sc) + T2.δ_sc / 4 =
        P.gWeight gF - (1 / 2) * T2.δ_sc := by
      have h4 : T2.δ_sc / 4 = (1 / 4) * T2.δ_sc := by rw [rat_div_mul_assoc, Rat.one_mul]
      rw [h4, Rat.sub_eq_add_neg (P.gWeight gF), Rat.sub_eq_add_neg (P.gWeight gF), Rat.add_assoc]
      congr 1
      have hsum : (1 / 2 : Rat) * T2.δ_sc + (1 / 4) * T2.δ_sc = (3 / 4) * T2.δ_sc := by
        rw [← Rat.add_mul, rat_f_add 1 2 1 4 3 4 (by decide) (by decide) (by decide) rfl]
      rw [← hsum, Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rwa [hcongr, h12] at hTot
  exact ⟨hSSq, fun sSq hsSqF hsSqNN hsSqUb =>
    t2_sgl_inact_sqrt_le_gw T2 gF hgwPos hδLeGw hIdentFp hSSq hsSqF hsSqNN hsSqUb⟩

#assert_std3 vsolvScalarProxStep_eq_zero
#assert_std3 t2_near_of_obj_le_ident
#assert_std3 t2_elitist_inactive_prox_eq_zero
#assert_std3 t2_sgl_inactive_singleton_prox_eq_zero
#assert_std3 t2_sgl_inactive_snorm_le_gw

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
