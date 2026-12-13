/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupElitMath`: Pure Arithmetic for Elitist Case 3
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitMath

open LeanQbe.T.Examples.NumOpt.Spec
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
open Float.Model

/-! ## 1. Pure Arithmetic Helpers for Loop 3a, Loop 3b, & Elitist Block Exit -/

public theorem t2_elit_sg_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {sg bj : BitVec 64} (hsgF : f64IsFinite sg = true) (hsgNN : 0 ≤ f64ValRat sg)
    (hbjF : f64IsFinite bj = true) (hbjV : f64ValRat bj = β ⟨j, hj⟩)
    (hsgErr : (f64ValRat sg - rangeSum g0 j (fun c => (β c).abs)).abs ≤
      2 * ((j - g0 : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64)) :
    let abj := bj &&& 0x7FFFFFFFFFFFFFFF#64
    f64IsFinite (f64Add sg abj) = true ∧
    0 ≤ f64ValRat (f64Add sg abj) ∧
    (f64ValRat (f64Add sg abj) - rangeSum g0 (j + 1) (fun c => (β c).abs)).abs ≤
      2 * ((j + 1 - g0 : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64) := by
  intro abj
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  let pb := (P.p : Rat) * T2.R.M_β
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have habjF : f64IsFinite abj = true := f64IsFinite_abs_word hbjF
  have habjV : f64ValRat abj = (β ⟨j, hj⟩).abs := by dsimp only [abj]; rw [f64ValRat_abs_word, hbjV]
  have hstepEq := rangeSum_step hg0 hj (fun c => (β c).abs)
  have hrgUb : rangeSum g0 (j + 1) (fun c => (β c).abs) ≤ pb := by
    unfold rangeSum; dsimp only [pb]
    have h1 : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j + 1 then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by split; exact (t2_pen_coord_bd T2 hBox c).1; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have h2pu : 2 * (P.p : Rat) * u64 ≤ 1 / 2 := by
    have h1 : 2 * (P.p : Rat) ≤ pow2Z 21 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 20] at this; exact this
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt u64_pos)
      h1 u64_le_pow2Z_z (by omega : (21 : Int) + (-53) ≤ -32)
    have h2 := pow2Z_le_of_le (show (-32 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at h2; grind only
  have h2pe : 2 * (P.p : Rat) * eta64 ≤ 1 / 2 := by
    have h1 : 2 * (P.p : Rat) ≤ pow2Z 21 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 20] at this; exact this
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt eta64_pos)
      h1 eta64_le_pow2Z_z (by omega : (21 : Int) + (-1075) ≤ -1054)
    have h2 := pow2Z_le_of_le (show (-1054 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at h2;
      grind only
  have hjLeP : ((j - g0 : Nat) : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hsumNN : 0 ≤ f64ValRat sg + f64ValRat abj := by
    rw [habjV];
    have := rat_abs_nonneg (β ⟨j, hj⟩); grind
  have hsumUb : f64ValRat sg + f64ValRat abj ≤ (3 / 2) * pb + 1 / 2 := by
    rw [habjV]
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLeP
      (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN) (Rat.le_of_lt eta64_pos))
    have h2 := Rat.mul_le_mul_of_nonneg_right h2pu hpbNN
    rw [rat_abs_le_iff] at hsgErr; grind only
  have h950 : (f64ValRat sg + f64ValRat abj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 120 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h122 : pow2Z 122 = 4 * pow2Z 120 := by
      rw [show (122 : Int) = ((2 : Nat) : Int) + 120 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 120
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : (3 / 2) * pb + 1 / 2 ≤
      pow2Z 122) (pow2Z_le_of_le (by omega)))
  obtain ⟨_, hno⟩ := fadd_nearestOrOverflow hsgF habjF
  have hf' : f64IsFinite (f64Add sg abj) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h950 (by omega))
  have herr := fadd_mixedRnErr hsgF habjF hf'
  have hnn' : 0 ≤ f64ValRat (f64Add sg abj) := by
    have hnear := fadd_isNearestF64 hsgF habjF hf'
    by_cases hlt : f64ValRat (f64Add sg abj) < 0
    · exfalso
      have h0 := hnear.2 0#64 f64IsFinite_zero; rw [f64ValRat_zero] at h0
      rw [show (0 : Rat) - (f64ValRat sg + f64ValRat abj) =
        -(f64ValRat sg + f64ValRat abj) by grind,
        rat_abs_neg, rat_abs_of_nn hsumNN, rat_abs_le_iff] at h0; grind
    · grind
  have hsub : ((j + 1 - g0 : Nat) : Rat) = ((j - g0 : Nat) : Rat) + 1 := by
    rw [show j + 1 - g0 = (j - g0) + 1 by omega, Rat.natCast_add]; rfl
  have huSum : u64 * (f64ValRat sg + f64ValRat abj).abs ≤ 2 * u64 * pb + eta64 := by
    rw [rat_abs_of_nn hsumNN]
    have hsumUb' : f64ValRat sg + f64ValRat abj ≤ (3 / 2) * pb + 2 * (P.p : Rat) * eta64 := by
      rw [habjV]
      have h1 := Rat.mul_le_mul_of_nonneg_right hjLeP
        (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN) (Rat.le_of_lt eta64_pos))
      have h2 := Rat.mul_le_mul_of_nonneg_right h2pu hpbNN
      rw [rat_abs_le_iff] at hsgErr; grind only
    have hm' := Rat.mul_le_mul_of_nonneg_left hsumUb' (Rat.le_of_lt u64_pos)
    have he2 : u64 * (2 * (P.p : Rat) * eta64) ≤ eta64 := by
      have hm2 := Rat.mul_le_mul_of_nonneg_right h2pu (Rat.le_of_lt eta64_pos)
      have heq : u64 * (2 * (P.p : Rat) * eta64) = (2 * (P.p : Rat) * u64) * eta64 := by grind
      have := eta64_pos; rw [heq]; grind only
    have hdist : u64 * ((3 / 2) * pb + 2 * (P.p : Rat) * eta64) =
        (3 / 2) * u64 * pb + u64 * (2 * (P.p : Rat) * eta64) := by grind
    rw [hdist] at hm'; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN; grind only
  have htri := rat_abs_add_le
    (f64ValRat (f64Add sg abj) - (f64ValRat sg + f64ValRat abj))
    (f64ValRat sg - rangeSum g0 j (fun c => (β c).abs))
  have heq : (f64ValRat (f64Add sg abj) - (f64ValRat sg + f64ValRat abj)) +
      (f64ValRat sg - rangeSum g0 j (fun c => (β c).abs)) =
      f64ValRat (f64Add sg abj) - rangeSum g0 (j + 1) (fun c => (β c).abs) := by
    rw [hstepEq, habjV]; grind
  rw [heq] at htri
  unfold MixedRnErr at herr
  refine ⟨hf', hnn', ?_⟩
  rw [hsub]; grind

public theorem t2_elit_cap_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {gw sg : BitVec 64} (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hsgF : f64IsFinite sg = true) (hsgNN : 0 ≤ f64ValRat sg)
    (hsgErr : (f64ValRat sg - rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
      2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * (u64 * ((P.p : Rat) * T2.R.M_β) + eta64)) :
    let pb := (P.p : Rat) * T2.R.M_β
    let cap := f64Mul gw sg
    f64IsFinite cap = true ∧
    0 ≤ f64ValRat cap ∧
    f64ValRat cap ≤ T2.M_u ∧
    (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
  intro pb cap
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hpb120 : pb ≤ pow2Z 120 :=
    pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
    Rat.natCast_le_natCast.mpr (by have := P.g1_le_p gF; omega)
  have hL1ub : rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ pb := by
    unfold rangeSum; dsimp only [pb]
    have h1 : finSum (fun c : Fin P.p =>
      if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) ≤
        finSum (fun _ : Fin P.p => T2.R.M_β) :=
      finSum_le fun c => by split; exact (t2_pen_coord_bd T2 hBox c).1; exact T2.R.hMβ
    rwa [finSum_const] at h1
  have h2pu : 2 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have h1 : 2 * (P.p : Rat) ≤ pow2Z 21 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 20] at this; exact this
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt u64_pos)
      h1 u64_le_pow2Z_z (by omega : (21 : Int) + (-53) ≤ -32)
    have hq : pow2Z (-32) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have h2pe : 2 * (P.p : Rat) * eta64 ≤ 1 / 4 := by
    have h1 : 2 * (P.p : Rat) ≤ pow2Z 21 := by
      have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 20] at this; exact this
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt eta64_pos)
      h1 eta64_le_pow2Z_z (by omega : (21 : Int) + (-1075) ≤ -1054)
    have hq : pow2Z (-1054) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have hsgUb : f64ValRat sg ≤ (5 / 4) * pb + 2 * (P.p : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP
      (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN) (Rat.le_of_lt eta64_pos))
    have h2 := Rat.mul_le_mul_of_nonneg_right h2pu hpbNN
    rw [rat_abs_le_iff] at hsgErr; grind only
  have hprodNN : 0 ≤ f64ValRat gw * f64ValRat sg :=
    Rat.mul_nonneg (hgwV.symm ▸ Rat.le_of_lt hgwPos) hsgNN
  have hprodUb : f64ValRat gw * f64ValRat sg ≤ (5 / 4) * (T2.R.M_w * pb) +
    2 * (P.p : Rat) * T2.R.M_w * eta64 := by
    rw [hgwV]
    have h1 := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hsgNN hgwUb hsgUb; grind
  have h950 : (f64ValRat gw * f64ValRat sg).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hprodNN]
    have h1 :=
      pow2Z_mul_le_z T2.R.hMw hpbNN T2.R.hNoOverflow.2.2.2.2.2.1 hpb120 (by
      omega : (100 : Int) +
      120 ≤ 220)
    have h2 : 2 * (P.p : Rat) * T2.R.M_w * eta64 ≤ pow2Z 220 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h2pe T2.R.hMw
      have := T2.R.hNoOverflow.2.2.2.2.2.1;
        have := pow2Z_le_of_le (show (100 : Int) ≤ 220 by omega); grind
    have h222 : pow2Z 222 = 4 * pow2Z 220 := by
      rw [show (222 : Int) = ((2 : Nat) : Int) + 220 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 220
    exact Rat.le_trans hprodUb (Rat.le_trans (by
      grind only : (5 / 4) * (T2.R.M_w * pb) +
      2 * (P.p : Rat) * T2.R.M_w * eta64 ≤ pow2Z 222)
      (pow2Z_le_of_le (by omega)))
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow hgwF hsgF
  have hcapF : f64IsFinite cap = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 h950 (by omega))
  have hcapErr := fmul_mixedRnErr hgwF hsgF hcapF
  have hcapNN : 0 ≤ f64ValRat cap := by
    have hnear := fmul_isNearestF64 hgwF hsgF hcapF
    by_cases hlt : f64ValRat cap < 0
    · exfalso
      have h0 := hnear.2 0#64 f64IsFinite_zero; rw [f64ValRat_zero] at h0
      rw [show (0 : Rat) - f64ValRat gw * f64ValRat sg = -(f64ValRat gw * f64ValRat sg) by grind,
        rat_abs_neg, rat_abs_of_nn hprodNN, rat_abs_le_iff] at h0; grind
    · grind
  have herr1 : (f64ValRat gw * f64ValRat sg - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
    (β c).abs)).abs ≤
      2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * T2.R.M_w * eta64 := by
    rw [hgwV,
      show P.gWeight gF * f64ValRat sg - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs) =
        P.gWeight gF * (f64ValRat sg - rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) by grind,
      rat_abs_mul, rat_abs_of_nn (Rat.le_of_lt hgwPos)]
    have h1 := Rat.mul_le_mul_of_nonneg_right hszLeP
      (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpbNN) (Rat.le_of_lt eta64_pos))
    have hsg2 : (f64ValRat sg - rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)).abs ≤
        2 * (P.p : Rat) * (u64 * pb + eta64) := by grind
    have h2 := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) (rat_abs_nonneg _) hgwUb hsg2
    grind
  have herr2 : u64 * (f64ValRat gw * f64ValRat sg).abs + eta64 ≤
      2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 2 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    rw [rat_abs_of_nn hprodNN]
    have hm := Rat.mul_le_mul_of_nonneg_left hprodUb (Rat.le_of_lt u64_pos)
    have hu1 : u64 * ((5 / 4) * (T2.R.M_w * pb)) ≤ 2 * (P.p : Rat) * u64 * (T2.R.M_w * pb) := by
      have hA := Rat.mul_le_mul_of_nonneg_right (by grind : (5 / 4 : Rat) ≤ 2 * (P.p : Rat))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMw hpbNN))
      grind
    have hu2 : u64 * (2 * (P.p : Rat) * T2.R.M_w * eta64) ≤ T2.R.M_w * eta64 := by
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right h2pu (Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos))
      have heq : u64 * (2 * (P.p : Rat) * T2.R.M_w * eta64) =
        (2 * (P.p : Rat) * u64) * (T2.R.M_w * eta64) := by grind
      have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos); rw [heq]; grind only
    have hdist : u64 * ((5 / 4) * (T2.R.M_w * pb) + 2 * (P.p : Rat) * T2.R.M_w * eta64) =
        u64 * ((5 / 4) * (T2.R.M_w * pb)) + u64 * (2 * (P.p : Rat) * T2.R.M_w * eta64) := by grind
    have hpE := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (by
      have := T2.R.hMw;
      grind : 0 ≤ T2.R.M_w + 1) (Rat.le_of_lt eta64_pos))
    have hpeNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg (by
      have :=
      T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1) (Rat.le_of_lt eta64_pos))
    rw [hdist] at hm; grind
  have htri := rat_abs_add_le (f64ValRat cap - f64ValRat gw * f64ValRat sg)
    (f64ValRat gw * f64ValRat sg - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
  have heq : (f64ValRat cap - f64ValRat gw * f64ValRat sg) +
      (f64ValRat gw * f64ValRat sg - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
        (β c).abs)) =
      f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) := by grind
  rw [heq] at htri
  unfold MixedRnErr at hcapErr
  have hcapErrAll : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
    (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
  have hcapLeMu : f64ValRat cap ≤ T2.M_u := by
    have hbase : P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) ≤ T2.R.M_w * pb :=
      rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) (rangeSum_nonneg fun _ _ _ =>
        rat_abs_nonneg _) hgwUb hL1ub
    have h1 := Rat.mul_le_mul_of_nonneg_right h2pu (Rat.mul_nonneg T2.R.hMw hpbNN)
    have h2 := Rat.mul_le_mul_of_nonneg_right h2pe (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)
    unfold Tier2DualGapRegime.M_u; have := T2.boxReg.M_dual_v_nonneg; have := T2.R.hMlam
    rw [rat_abs_le_iff] at hcapErrAll; dsimp only [pb] at *; grind
  exact ⟨hcapF, hcapNN, hcapLeMu, hcapErrAll⟩

/-- Uniform per-coordinate KKT + inactive-clamp bound for Elitist Loop 3b (`<= std3`). -/
public theorem t2_elit_coord_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n}
    (hIdent : Tier2InactiveIdentified P T2.βstar T2.sStar β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hEident : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (jF : Fin P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    {cap uj : BitVec 64} (_hcapNN : 0 ≤ f64ValRat cap)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hujSpec :
      (0 < β jF → f64ValRat uj = f64ValRat cap) ∧
      (β jF < 0 → f64ValRat uj = -f64ValRat cap) ∧
      (β jF = 0 → ∃ vm : Rat, (vm - P.xtVec θ jF).abs ≤ T2.δ_w_v ∧
        f64ValRat uj = ratClamp (-f64ValRat cap) (f64ValRat cap) vm)) :
    let capStar := P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
    P.penCoord jF (T2.βstar jF) + T2.toBwen.conjCoord jF (P.xtVec θ jF - f64ValRat uj) -
        T2.βstar jF * P.xtVec θ jF ≤
      -(f64ValRat cap * (T2.βstar jF).abs) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      ratSq (f64ValRat cap - capStar) / T2.R.ρMin +
      (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin := by
  intro capStar
  have hδPos := T2.hsc.1
  have hscj := (T2.hsc.2.2.2.2 gF).1 hKindEl hgwPos jF hj0 hj1
  have hNear1 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / 2) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      ratSq (T2.δ_sc / 2) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hβNear hmin
  have hcoordDist : (β jF - T2.βstar jF).abs ≤ T2.δ_sc / 2 := by
    have h1 : ratSq (β jF - T2.βstar jF) ≤ normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub
      have := finSum_ite_eq jF (ratSq (β jF - T2.βstar jF))
      rw [← this]; exact finSum_le fun k => by
        split; rename_i h; subst h; exact Rat.le_refl;
        exact ratSq_nonneg _
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by
      rw [rat_abs_sq];
      exact Rat.le_trans h1 hNear1)
  have hnnExtra : 0 ≤ (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin :=
    rat_div_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg _)) T2.R.hρMinPos
  rcases hscj with hAct | ⟨hZero, hloV, hhiV⟩
  · -- Active Elitist coord (`|β*_j| ≥ δ_sc`): sign preserved!
    have hkkt := t2_coord_kkt_perturb T2 gF jF hj0 hj1 β θ (f64ValRat uj)
    by_cases hpos : 0 < T2.βstar jF
    · have hβpos : 0 < β jF := by
        rw [rat_abs_of_nn (Rat.le_of_lt hpos)] at hAct; rw [rat_abs_le_iff] at hcoordDist; grind
      have huj : f64ValRat uj = f64ValRat cap := hujSpec.1 hβpos
      have hust : tier2KktSplit P T2.βstar T2.sStar gF jF = capStar := by
        unfold tier2KktSplit; rw [hKindEl]; simp only [hgwPos, hpos, ↓reduceIte]; rfl
      rw [huj, hust] at hkkt
      rw [rat_abs_of_nn (Rat.le_of_lt hpos)]; grind only
    · have hneg : T2.βstar jF < 0 := by
        by_cases h0 : T2.βstar jF = 0
        · rw [h0, show (0 : Rat).abs = 0 by decide] at hAct; grind
        · grind
      have hβneg : β jF < 0 := by
        rw [rat_abs_eq] at hAct; simp only [show ¬(0 ≤ T2.βstar jF) by grind, ↓reduceIte] at hAct
        rw [rat_abs_le_iff] at hcoordDist; grind
      have huj : f64ValRat uj = -f64ValRat cap := hujSpec.2.1 hβneg
      have hust : tier2KktSplit P T2.βstar T2.sStar gF jF = -capStar := by
        unfold tier2KktSplit; rw [hKindEl]; simp only [hgwPos, hpos, hneg, ↓reduceIte]; rfl
      rw [huj, hust] at hkkt
      have hsqEq : ratSq (-f64ValRat cap - -capStar) = ratSq (f64ValRat cap - capStar) := by
        unfold ratSq; grind
      rw [hsqEq] at hkkt
      rw [rat_abs_eq]; simp only [show ¬(0 ≤ T2.βstar jF) by grind, ↓reduceIte]; grind only
  · -- Inactive Elitist coord (`β*_j = 0`): `β_j = 0` by `Tier2InactiveIdentified`, clamped `vmid`!
    have hβ0 : β jF = 0 := (hIdent gF).1 hKindEl hgwPos jF hj0 hj1 hZero
    obtain ⟨vm, hvmErr, hujEq⟩ := hujSpec.2.2 hβ0
    have hvErr := t2_v_err_le_ident T2 hβNear hθNear jF
    -- Bound `|cap - capStar| ≤ δ_sc / 8 + capFP`
    have hcapDiff : (f64ValRat cap - capStar).abs ≤
        T2.δ_sc / 8 + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
      have hL1diff : (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
        (β c).abs) - capStar).abs ≤
          T2.δ_sc / 8 := by
        have h1 : (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
            rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)).abs ≤
            finSum (fun c : Fin P.p => (β c - T2.βstar c).abs) := by
          unfold rangeSum; rw [← finSum_sub]
          have ha := finSum_abs_le_l1 (fun c : Fin P.p =>
            (if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) -
            (if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (T2.βstar c).abs else 0))
          unfold l1Norm at ha
          refine Rat.le_trans ha (finSum_le fun c => ?_)
          by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte]
            have hA := rat_abs_add_le (β c - T2.βstar c) (T2.βstar c)
            have hB := rat_abs_add_le (T2.βstar c - β c) (β c)
            rw [show (β c - T2.βstar c) + T2.βstar c = β c by grind] at hA
            rw [show (T2.βstar c - β c) + β c = T2.βstar c by grind,
              show T2.βstar c - β c = -(β c - T2.βstar c) by grind, rat_abs_neg] at hB
            rw [rat_abs_le_iff]; grind
          · simp only [hr, ↓reduceIte]; rw [show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind];
              exact rat_abs_nonneg _
        have hcs := cauchy_schwarz_sq (fun _ : Fin P.p => (1 : Rat)) (fun c =>
          (β c - T2.βstar c).abs)
        have hd : dot (fun _ : Fin P.p => (1 : Rat)) (fun c => (β c - T2.βstar c).abs) =
            finSum (fun c => (β c - T2.βstar c).abs) := by
          unfold dot; exact finSum_congr fun c => by grind
        have hones : normSq (fun _ : Fin P.p => (1 : Rat)) = (P.p : Rat) := by
          unfold normSq
          rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by
            unfold ratSq;
            grind), finSum_const]; grind
        have hns : normSq (fun c : Fin P.p =>
          (β c - T2.βstar c).abs) = normSq (vecSub β T2.βstar) := by
          unfold normSq vecSub; exact finSum_congr fun c => rat_abs_sq _
        rw [hd, hones, hns] at hcs
        have hLPos : 0 < T2.L_ident := by
          unfold Tier2DualGapRegime.L_ident
          have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
          have := Rat.le_of_lt T2.R.hLmaxPos
          have :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
            P.p))) (ratSq_nonneg T2.R.M_X)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
          have := Rat.mul_le_mul_of_nonneg_right hp1 (by
            grind : 0 ≤ T2.R.L_max +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1); grind
        have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
          have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
              ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
            change (if _ then _ else _) ≤ _; split <;> grind
          exact Rat.le_trans hβNear hmin
        have hgwPLe : P.gWeight gF * (P.p : Rat) ≤ T2.L_ident / 2 := by
          unfold Tier2DualGapRegime.L_ident
          have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
          have hgwU := T2.R.hgwHi gF
          have h1' := Rat.mul_le_mul_of_nonneg_right hgwU (Rat.natCast_nonneg (a := P.p))
          have := Rat.le_of_lt T2.R.hLmaxPos
          have :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
            P.p))) (ratSq_nonneg T2.R.M_X)
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
          have := Rat.mul_le_mul_of_nonneg_right hp1 (by
            grind : 0 ≤ T2.R.L_max +
            (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1); grind
        have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
        have hsqLe : ratSq (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
          (β c).abs) - capStar) ≤
            ratSq (T2.δ_sc / 8) := by
          dsimp only [capStar]
          rw [show P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
              P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs) =
              P.gWeight gF * (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
                rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)) by grind]
          have hsq1 : ratSq (P.gWeight gF * (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
              rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs))) ≤
              ratSq (P.gWeight gF) * ((P.p : Rat) * normSq (vecSub β T2.βstar)) := by
            have hA : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
                rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)) ≤
                (P.p : Rat) * normSq (vecSub β T2.βstar) := by
              have hsqA : ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) -
                  rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)) ≤
                  ratSq (finSum (fun c : Fin P.p => (β c - T2.βstar c).abs)) :=
                rat_sq_le_sq_of_abs_le (by
                  rw [rat_abs_of_nn (finSum_nonneg fun _ =>
                  rat_abs_nonneg _)]; exact h1)
              exact Rat.le_trans hsqA hcs
            have hm := Rat.mul_le_mul_of_nonneg_left hA (ratSq_nonneg (P.gWeight gF))
            unfold ratSq at hm ⊢; grind
          have hgw2p : ratSq (P.gWeight gF) * (P.p : Rat) ≤ ratSq (T2.L_ident / 2) := by
            have hle1 : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
              unfold ratSq;
                have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p)); grind
            have hm := Rat.mul_le_mul_of_nonneg_left hle1 (ratSq_nonneg (P.gWeight gF))
            have hsqB : ratSq (P.gWeight gF * (P.p : Rat)) ≤ ratSq (T2.L_ident / 2) :=
              rat_sq_le_sq_of_abs_le (by
                rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) Rat.natCast_nonneg),
                  rat_abs_of_nn (by grind)]; exact hgwPLe)
            unfold ratSq at hm hsqB ⊢; grind
          have hm2 := rat_mul_le_mul_nn (Rat.mul_nonneg (ratSq_nonneg _) Rat.natCast_nonneg)
            (normSq_nonneg _) hgw2p hNear2
          have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
            ratSq (T2.δ_sc / 8) := by
            have hne : T2.L_ident ≠ 0 := by grind
            unfold ratSq; grind
          grind only
        exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by rw [rat_abs_sq]; exact hsqLe)
      have htri := rat_abs_add_le
        (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs))
        (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) - capStar)
      rw [show (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)) +
          (P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs) - capStar) =
          f64ValRat cap - capStar by grind] at htri
      grind only
    -- Show `T2.R.δ_drift + capFP ≤ T2.E_ident_fp ≤ T2.δ_sc / 4`, hence `|v - v*| + |cap - cap*| ≤
    -- δ_sc`!
    have hfpLe : T2.R.δ_drift + 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤ T2.E_ident_fp := by
      unfold Tier2DualGapRegime.E_ident_fp
      have hδcGe : T2.R.δ_drift ≤ T2.R.δ_c := by
        unfold Tier2BlockRegime.δ_c
        have h1 : 0 ≤ T2.R.δ_dot := by
          unfold Tier2BlockRegime.δ_dot
          have :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
            P.n)))
            (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos); grind
        have h2 : 0 ≤ T2.R.δ_drift := by
          unfold Tier2BlockRegime.δ_drift
          exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
        have h3 : 0 ≤ T2.R.δ_diag := by
          unfold Tier2BlockRegime.δ_diag
          have ha := Rat.mul_nonneg (Rat.mul_nonneg (by
            have := u64_pos;
            grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
          have hb :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
            (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
          have := eta64_pos; grind
        have h4 : 0 ≤ u64 * T2.R.M_g := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
          grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
          T2.R.δ_diag)
        grind
      have h1 : 0 ≤ T2.R.δ_lam_elit := T2.R.δ_lam_elit_nonneg
      have h2 : 0 ≤ (P.p : Rat) * T2.R.δ_z := Rat.mul_nonneg Rat.natCast_nonneg T2.R.δ_z_nonneg
      have h3 : 4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) ≤
          (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
            T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
        have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
        have hnnIn : 0 ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam + 1 := by
          have := T2.R.M_g_nonneg; have := T2.R.M_z_nonneg
          have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam; grind
        have hnnB :=
          Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
        have hnnδ := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
        have hnnE := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
        have hnnU := Rat.mul_nonneg hnn hnnIn
        have hnnU2 := Rat.mul_nonneg hnn hnnB
        have hnnPδ := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hnnδ
        grind
      have h4 : 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤
        64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
        have heLu : eta64 ≤ u64 := by unfold eta64 u64; exact pow2Z_le_of_le (by omega)
        have hle1 : 4 * (P.p : Rat) * (T2.R.M_w + 1) ≤ 64 * ((P.p : Rat) + 1) * (T2.R.M_w + 1) := by
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (by
            have := T2.R.hMw;
            grind : 0 ≤ T2.R.M_w + 1)
          have := T2.R.hMw; grind
        have hm1 := rat_mul_le_mul_nn (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.p);
          grind : 0 ≤ 4 * (P.p : Rat))
          (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos) hle1 heLu
        have := eta64_pos; grind
      grind only
    have hMargin : (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs +
      (f64ValRat cap - capStar).abs ≤ T2.δ_sc := by
      grind only
    -- Check all 3 cases of `ratClamp (-cap) cap vm`!
    have hsoftBd : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)).abs ≤
      T2.δ_w_v := by
      rw [hujEq]; unfold ratClamp
      rw [rat_abs_le_iff] at hvmErr
      have hcomb1 : P.xtVec θ jF - f64ValRat cap ≤ P.lamPos jF := by
        have :=
          rat_abs_le_iff.mp (Rat.le_refl : (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs ≤ _)
        have := rat_abs_le_iff.mp (Rat.le_refl : (f64ValRat cap - capStar).abs ≤ _)
        grind only
      have hcomb2 : -P.lamNeg jF ≤ P.xtVec θ jF + f64ValRat cap := by
        have :=
          rat_abs_le_iff.mp (Rat.le_refl : (P.xtVec θ jF - P.xtVec (P.res T2.βstar) jF).abs ≤ _)
        have := rat_abs_le_iff.mp (Rat.le_refl : (f64ValRat cap - capStar).abs ≤ _)
        grind only
      have hlp := P.hlamPos jF; have hln := P.hlamNeg jF
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      split
      · -- `vm < -cap` → `uj = -cap`
        unfold ratSoftAsym; split
        · rw [rat_abs_of_nn (by grind)]; grind only
        · split
          · rw [rat_abs_eq];
              simp only [show ¬(0 ≤ P.xtVec θ jF - -f64ValRat cap + P.lamNeg jF) by grind,
              ↓reduceIte]; grind only
          · rw [show (0 : Rat).abs = 0 by decide]; exact hδwv0
      · split
        · -- `cap < vm` → `uj = cap`
          unfold ratSoftAsym; split
          · rw [rat_abs_of_nn (by grind)]; grind only
          · split
            · rw [rat_abs_eq];
                simp only [show ¬(0 ≤ P.xtVec θ jF - f64ValRat cap + P.lamNeg jF) by grind,
                ↓reduceIte]; grind only
            · rw [show (0 : Rat).abs = 0 by decide]; exact hδwv0
        · -- `-cap ≤ vm ≤ cap` → `uj = vm`
          unfold ratSoftAsym; split
          · rw [rat_abs_of_nn (by grind)]; grind only
          · split
            · rw [rat_abs_eq];
                simp only [show ¬(0 ≤ P.xtVec θ jF - vm + P.lamNeg jF) by grind, ↓reduceIte];
                grind only
            · rw [show (0 : Rat).abs = 0 by decide]; exact hδwv0
    have hconj := t2_optConjCoord_le_softSq_div_two_rho T2 jF (P.xtVec θ jF - f64ValRat uj)
    have hsqLe : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)) ≤
        4 * ratSq (2 * T2.δ_w_v) := by
      have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have h1 : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF - f64ValRat uj)) ≤
        ratSq T2.δ_w_v :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hδwv0]; exact hsoftBd)
      have h2 : ratSq T2.δ_w_v ≤ 4 * ratSq (2 * T2.δ_w_v) := by
        have := ratSq_nonneg T2.δ_w_v; unfold ratSq at this ⊢; grind
      exact Rat.le_trans h1 h2
    have hdivLe : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.xtVec θ jF -
      f64ValRat uj)) / (2 * P.rho jF) ≤
        (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin := by
      have h1 := rat_div_le_div_of_nonneg_right hsqLe (by
        have := T2.hρPos jF;
        grind : 0 < 2 * P.rho jF)
      have h2 := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div T2.R.hρMinPos (by
          have := T2.R.hrhoLo jF; have := T2.R.hρMinPos;
          grind : T2.R.ρMin ≤ 2 * P.rho jF))
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg (2 * T2.δ_w_v)))
      grind
    have hpen0 : P.penCoord jF (T2.βstar jF) = 0 := by
      rw [hZero]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
      simp only [Rat.le_refl, ↓reduceIte]; grind
    have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
      normSq (vecSub θ (P.res β))) := by
      refine Rat.mul_nonneg ?_ (Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _))
      unfold Tier2DualGapRegime.C_coord_global
      exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) Rat.natCast_nonneg) (ratSq_nonneg _))
        (by
          have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X); grind))
        T2.R.hρMinPos
    have hcapSqNN : 0 ≤ ratSq (f64ValRat cap - capStar) / T2.R.ρMin :=
      rat_div_nonneg (ratSq_nonneg _) T2.R.hρMinPos
    rw [hpen0, hZero, show (0 : Rat).abs = 0 by decide]; grind only

public theorem t2_elit_fp_blk_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF) :
    let pb := (P.p : Rat) * T2.R.M_β
    let δcap := 4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64
    28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 +
      4 * u64 * ((5 / 2) * T2.M_conj_t2) + 4 * eta64 +
      2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) + (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin ≤
      T2.E_blk_dual_fp := by
  intro pb δcap
  obtain ⟨_, _, _, _, hMu0, _, _, _, _, _, _, _, _, _, hMh10, _, hMconj0, _⟩ := t2_pow2_bounds T2
  have hwMinPos := T2.R.hwMinPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hMh1Ge : T2.R.M_w * ratSq pb ≤ 2 * T2.M_h1 := by
    unfold Tier2DualGapRegime.M_h1
    have h1 : T2.R.M_w * pb ≤ T2.M_u := by
      unfold Tier2DualGapRegime.M_u
      have := T2.boxReg.M_dual_v_nonneg; have := T2.R.hMlam
      have := Rat.mul_nonneg T2.R.hMw hpbNN; dsimp only [pb]; grind only
    have hsq : ratSq (T2.R.M_w * pb) ≤ ratSq T2.M_u :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg T2.R.hMw hpbNN),
        rat_abs_of_nn hMu0]; exact h1)
    have h2 := rat_div_le_div_of_nonneg_right hsq (by grind : 0 < 2 * T2.R.wMin)
    have h3 := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.wMin)
      (by
        have := Rat.le_trans hgwLo hgwUb;
        grind : 2 * T2.R.wMin ≤ 2 * T2.R.M_w)) (ratSq_nonneg (T2.R.M_w * pb))
    have hMpos : 0 < T2.R.M_w := by grind
    have h4 : ratSq (T2.R.M_w * pb) * (1 / (2 * T2.R.M_w)) = (1 / 2) * (T2.R.M_w * ratSq pb) := by
      have aux : ∀ x y : Rat, x ≠ 0 → (x * y) * (x * y) * (1 / (2 * x)) = (1 / 2) * (x * (y * y)) :=
        fun x y hx => by grind
      unfold ratSq; exact aux T2.R.M_w pb (by grind)
    have h5 : ratSq (T2.R.M_w * pb) * (1 / (2 * T2.R.wMin)) =
      ratSq (T2.R.M_w * pb) / (2 * T2.R.wMin) := by grind only
    rw [h4, h5] at h3; grind only
  have h2pbδ : 2 * pb * δcap ≤ 16 * (P.p : Rat) * u64 * T2.M_h1 +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 := by
    dsimp only [δcap]
    have h1 : 2 * pb * (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) =
      8 * (P.p : Rat) * u64 * (T2.R.M_w * ratSq pb) := by
      unfold ratSq; grind only
    have hm1 := Rat.mul_le_mul_of_nonneg_left hMh1Ge (Rat.mul_nonneg (by
      have :=
      Rat.natCast_nonneg (a := P.p); grind only : 0 ≤ 8 * (P.p : Rat)) (Rat.le_of_lt u64_pos))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind only : pb ≤ pb + 1)
      (Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind only : 0 ≤ 8 * (P.p : Rat)) (by
        have := T2.R.hMw;
        grind only : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos))
    grind only
  have h4p22 : 4 * (P.p : Rat) ≤ pow2Z 22 := by
    have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)
    have h22 : (4 : Rat) * pow2Z 20 = pow2Z 22 := by
      rw [show (22 : Int) = ((2 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 2]; rfl
    grind only
  have h4pu : 4 * (P.p : Rat) * u64 ≤ 1 / 4 := by
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt u64_pos)
      h4p22 u64_le_pow2Z_z (by omega : (22 : Int) + (-53) ≤ -31)
    have hq : pow2Z (-31) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have hMw1 : T2.R.M_w + 1 ≤ pow2Z 101 := by
    have h0 : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    exact pow2Z_sum_le_z (k := 100) (c :=
      101) T2.R.hNoOverflow.2.2.2.2.2.1 h0 (by omega) (by omega) (by omega)
  have h4pe : 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 ≤ 1 / 4 := by
    have hm1 := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (by have := T2.R.hMw; grind)
      h4p22 hMw1 (by omega : (22 : Int) + 101 ≤ 123)
    have hm2 := pow2Z_mul_le_z (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (by have := T2.R.hMw; grind))
      (Rat.le_of_lt eta64_pos) hm1 eta64_le_pow2Z_z (by omega : (123 : Int) + (-1075) ≤ -952)
    have hq : pow2Z (-952) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm2 hq
  have hδsqSplit : ratSq δcap ≤ 2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) +
      2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) := by
    have :=
      ratSq_nonneg (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) - 4 * (P.p : Rat) * (T2.R.M_w +
      1) * eta64)
    dsimp only [δcap]; unfold ratSq at this ⊢; grind only
  have hδsq : ratSq δcap ≤ 8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
    have hA : 2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb)) ≤
        8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb := by
      have hpuNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
      have hm := Rat.mul_le_mul_of_nonneg_right h4pu (by grind : 0 ≤ 4 * (P.p : Rat) * u64)
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : 2 * ((4 * (P.p : Rat) * u64) *
        (4 * (P.p : Rat) * u64)) ≤ 8 * (P.p : Rat) * u64)
        (Rat.mul_nonneg (ratSq_nonneg T2.R.M_w) (ratSq_nonneg pb))
      unfold ratSq at hm2 ⊢; grind
    have hB : 2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) ≤
        8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
      have hpweNN : 0 ≤ (P.p : Rat) * (T2.R.M_w + 1) * eta64 :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (by
          have := T2.R.hMw;
          grind : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right h4pe (by
        grind : 0 ≤ 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
      unfold ratSq; grind
    grind only
  have hδsqW : ratSq δcap / (2 * T2.R.wMin) ≤
      8 * (P.p : Rat) * u64 * T2.M_h1 + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin := by
    have h1 := rat_div_le_div_of_nonneg_right hδsq (by grind : 0 < 2 * T2.R.wMin)
    have hA : (8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb) / (2 * T2.R.wMin) ≤
        8 * (P.p : Rat) * u64 * T2.M_h1 := by
      unfold Tier2DualGapRegime.M_h1
      have h1' : T2.R.M_w * pb ≤ T2.M_u := by
        unfold Tier2DualGapRegime.M_u; have := T2.boxReg.M_dual_v_nonneg; have := T2.R.hMlam
        have := Rat.mul_nonneg T2.R.hMw hpbNN; dsimp only [pb]; grind only
      have hsq : ratSq (T2.R.M_w * pb) ≤ ratSq T2.M_u :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.mul_nonneg T2.R.hMw hpbNN),
          rat_abs_of_nn hMu0]; exact h1')
      have hdiv := rat_div_le_div_of_nonneg_right hsq (by grind : 0 < 2 * T2.R.wMin)
      have hm := Rat.mul_le_mul_of_nonneg_left hdiv (Rat.mul_nonneg (by
        have :=
        Rat.natCast_nonneg (a := P.p); grind : 0 ≤ 8 * (P.p : Rat)) (Rat.le_of_lt u64_pos))
      have heq : 8 * (P.p : Rat) * u64 * (ratSq (T2.R.M_w * pb) / (2 * T2.R.wMin)) =
          (8 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb) / (2 * T2.R.wMin) := by
            unfold ratSq;
            grind
      grind only
    have hB : (8 * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / (2 * T2.R.wMin) =
        4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin := by grind
    grind
  have hδsqRho : (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin ≤
      (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1)) / T2.R.ρMin +
      (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin := by
    have hp2u : (P.p : Rat) * (P.p : Rat) * u64 ≤ 1 := by
      have h1 :=
        pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hp20 hp20 (by
        omega : (20 : Int) + 20 ≤
        40)
      have hm :=
        pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)
        h1 u64_le_pow2Z_z (by omega : (40 : Int) + (-53) ≤ -13)
      rw [← pow2Z_zero]; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
    have hA : 2 * (P.p : Rat) * (2 * ratSq (4 * (P.p : Rat) * u64 * (T2.R.M_w * pb))) ≤
        64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1) := by
      have hpbSq : ratSq pb ≤ ratSq (pb + 1) :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hpbNN, rat_abs_of_nn (by grind)]; grind)
      have hm := Rat.mul_le_mul_of_nonneg_right hp2u (Rat.mul_nonneg (by
        have :=
        Rat.natCast_nonneg (a := P.p); grind : 0 ≤ 64 * (P.p : Rat))
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (ratSq_nonneg T2.R.M_w)
          (ratSq_nonneg pb))))
      have hm2 := Rat.mul_le_mul_of_nonneg_left hpbSq
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ 64 * (P.p : Rat))
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg T2.R.M_w)))
      unfold ratSq at hm hm2 ⊢; grind
    have hB : 2 * (P.p : Rat) * (2 * ratSq (4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64)) ≤
        16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
      have hpweNN : 0 ≤ (P.p : Rat) * (T2.R.M_w + 1) * eta64 :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (by
          have := T2.R.hMw;
          grind : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right h4pe (by
        grind : 0 ≤ 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : 0 ≤ 4 * (P.p : Rat))
      have hppwe : 0 ≤ (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64 := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hpweNN; grind
      unfold ratSq; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hδsqSplit (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 2 * (P.p : Rat))
    have hdiv := rat_div_le_div_of_nonneg_right (by
      grind only : 2 * (P.p : Rat) * ratSq δcap ≤
      64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq (pb + 1) +
      16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) T2.R.hρMinPos
    grind
  have hTinyEtaBlk : 4 * eta64 / T2.R.wMin + 4 * eta64 + 4 * eta64 +
      8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) * eta64 +
      4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64 / T2.R.wMin +
      (16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) * eta64) / T2.R.ρMin ≤ u64 := by
    have hpb120 : pb ≤ pow2Z 120 :=
      pow2Z_mul_le_z Rat.natCast_nonneg T2.R.hMβ hp20 T2.R.hNoOverflow.2.2.1 (by omega)
    have hpb1 : pb + 1 ≤ pow2Z 121 := by
      have h0 : (1 : Rat) ≤ pow2Z 120 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      exact pow2Z_sum_le_z (k := 120) (c := 121) hpb120 h0 (by omega) (by omega) (by omega)
    have hinvW : 1 / T2.R.wMin ≤ pow2Z 100 := by
      have h1 := rat_one_div_le_one_div (pow2Z_pos (-100))
        (Rat.le_trans (pow2Z_le_of_le (show (-100 : Int) ≤
          -50 by omega)) T2.R.hNoOverflow.2.2.2.2.2.2.2.1)
      have h2 : 1 / pow2Z (-100) = pow2Z 100 := by
        rw [← pow2Z_neg, show -(-100 : Int) = 100 by omega]
      rwa [h2] at h1
    have hinvR : 1 / T2.R.ρMin ≤ pow2Z 100 := by
      have h1 := rat_one_div_le_one_div (pow2Z_pos (-100))
        (Rat.le_trans (pow2Z_le_of_le (show (-100 : Int) ≤
          -50 by omega)) T2.R.hNoOverflow.2.2.2.2.2.2.1)
      have h2 : 1 / pow2Z (-100) = pow2Z 100 := by
        rw [← pow2Z_neg, show -(-100 : Int) = 100 by omega]
      rwa [h2] at h1
    have hC : 4 / T2.R.wMin + 8 + 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) +
        4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin +
        16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin ≤ pow2Z 300 := by
      have t1 : 4 / T2.R.wMin ≤ pow2Z 102 := by
        have := Rat.mul_le_mul_of_nonneg_left hinvW (by decide : (0 : Rat) ≤ 4)
        have h102 : (4 : Rat) * pow2Z 100 = pow2Z 102 := by
          rw [show (102 : Int) = ((2 : Nat) : Int) + 100 by omega, pow2Z_add, pow2Z_nat_eq 2]; rfl
        grind
      have t2 : (8 : Rat) ≤ pow2Z 102 := by
        rw [show (8 : Rat) = pow2Z ((3 : Nat) : Int) by rw [pow2Z_nat_eq 3]; rfl]
        exact pow2Z_le_of_le (by omega)
      have t3 : 8 * (P.p : Rat) * (T2.R.M_w + 1) * (pb + 1) ≤ pow2Z 245 := by
        have hA := pow2Z_mul_le_z Rat.natCast_nonneg (by
          have := T2.R.hMw;
          grind) hp20 hMw1 (by omega : (20 : Int) + 101 ≤ 121)
        have hB := pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg (by
          have := T2.R.hMw;
          grind)) (by grind)
          hA hpb1 (by omega : (121 : Int) + 121 ≤ 242)
        have hC' := Rat.mul_le_mul_of_nonneg_left hB (by decide : (0 : Rat) ≤ 8)
        have h245 : (8 : Rat) * pow2Z 242 = pow2Z 245 := by
          rw [show (245 : Int) = ((3 : Nat) : Int) + 242 by omega, pow2Z_add, pow2Z_nat_eq 3]; rfl
        grind
      have t4 : 4 * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.wMin ≤ pow2Z 223 := by
        have hA := pow2Z_mul_le_z Rat.natCast_nonneg (by
          have := T2.R.hMw;
          grind) hp20 hMw1 (by omega : (20 : Int) + 101 ≤ 121)
        have hB := pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg (by have := T2.R.hMw; grind))
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hwMinPos) hA hinvW (by
            omega : (121 : Int) +
            100 ≤ 221)
        have hC' := Rat.mul_le_mul_of_nonneg_left hB (by decide : (0 : Rat) ≤ 4)
        have h223 : (4 : Rat) * pow2Z 221 = pow2Z 223 := by
          rw [show (223 : Int) = ((2 : Nat) : Int) + 221 by omega, pow2Z_add, pow2Z_nat_eq 2]; rfl
        grind
      have t5 : 16 * (P.p : Rat) * (P.p : Rat) * (T2.R.M_w + 1) / T2.R.ρMin ≤ pow2Z 245 := by
        have hA :=
          pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hp20 hp20 (by
          omega : (20 : Int) +
          20 ≤ 40)
        have hB := pow2Z_mul_le_z (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (by
          have :=
          T2.R.hMw; grind)
          hA hMw1 (by omega : (40 : Int) + 101 ≤ 141)
        have hC' :=
          pow2Z_mul_le_z (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (by have := T2.R.hMw; grind))
          (rat_div_nonneg (by
            decide : (0 : Rat) ≤
            1) T2.R.hρMinPos) hB hinvR (by omega : (141 : Int) + 100 ≤ 241)
        have hD := Rat.mul_le_mul_of_nonneg_left hC' (by decide : (0 : Rat) ≤ 16)
        have h245 : (16 : Rat) * pow2Z 241 = pow2Z 245 := by
          rw [show (245 : Int) = ((4 : Nat) : Int) + 241 by omega, pow2Z_add, pow2Z_nat_eq 4]; rfl
        grind
      have h102 : pow2Z 102 ≤ pow2Z 245 := pow2Z_le_of_le (by omega)
      have h223 : pow2Z 223 ≤ pow2Z 245 := pow2Z_le_of_le (by omega)
      have h248 : pow2Z 248 = 8 * pow2Z 245 := by
        rw [show (248 : Int) = ((3 : Nat) : Int) + 245 by omega, pow2Z_add, pow2Z_nat_eq 3]; rfl
      have h248le : pow2Z 248 ≤ pow2Z 300 := pow2Z_le_of_le (by omega)
      have := pow2Z_pos 245; grind only
    have hm := Rat.mul_le_mul_of_nonneg_right hC (Rat.le_of_lt eta64_pos)
    have h300e : pow2Z 300 * eta64 ≤ u64 := by
      unfold eta64 u64; rw [← pow2Z_add]; exact pow2Z_le_of_le (by omega)
    grind
  unfold Tier2DualGapRegime.E_blk_dual_fp
  have hnnA :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
    have :=
    Rat.natCast_nonneg (a := P.p); have := Rat.mul_nonneg this this; grind :
    0 ≤
      4096 * (P.p : Rat) *
      (P.p : Rat)) (Rat.le_of_lt u64_pos)) T2.R.hMw) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β +
      1))) T2.hsc.1
  have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos T2.hsc.1 T2.hsc.1
  have hnnB := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
    have := u64_pos;
    grind : 0 ≤ 2097152 * u64)
    (ratSq_nonneg T2.R.M_w)) (ratSq_nonneg ((P.p : Rat) * T2.R.M_β +
      1))) (rat_mul_pos T2.R.hρMinPos hδ2)
  have hnnC :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
    have := Rat.natCast_nonneg (a := P.p);
    grind :
    0 ≤ 65536 * ((P.p : Rat) + 1)) (by
      have := T2.R.hMw; have := T2.R.hMβ;
      have := ratSq_nonneg T2.R.M_w; grind :
      0 ≤ ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β + 1))
    (Rat.le_of_lt eta64_pos)) (rat_mul_pos (rat_mul_pos hwMinPos T2.R.hρMinPos) hδ2)
  have hnnD :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
    have := Rat.natCast_nonneg (a := P.p);
    grind :
    0 ≤ 65536 * ((P.p : Rat) + 1)) (by
      have := T2.R.hMw; have := T2.R.hMβ;
      grind : 0 ≤ T2.R.M_w + T2.R.M_β + 1))
    (Rat.le_of_lt eta64_pos)) (rat_mul_pos hwMinPos T2.R.hρMinPos)
  have hMain : 28 * u64 * (T2.M_h1 + 1) + 4 * u64 * ((5 / 2) * T2.M_conj_t2) +
      16 * (P.p : Rat) * u64 * T2.M_h1 + 8 * (P.p : Rat) * u64 * T2.M_h1 + u64 ≤
      64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) := by
    have h0 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMh10
    have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h0
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) h1
    have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
    have := u64_pos; grind
  dsimp only [pb] at *; grind

private theorem t2_elit_exit_gap_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    {cap h1Hi h2Hi res : BitVec 64}
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hh2Gap : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) + f64ValRat h2Hi -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      -(f64ValRat cap * rangeSum (P.g0 gF) (P.g1 gF) (fun j => (T2.βstar j).abs)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
            (T2.βstar j).abs)) / T2.R.ρMin +
          (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
          T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64))
    (hh1Ub : f64ValRat h1Hi ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
      28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64)
    (hsumAbs : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤
      (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2)
    (hresLe : f64ValRat res ≤ f64ValRat h1Hi + f64ValRat h2Hi +
      4 * u64 * (f64ValRat h1Hi + f64ValRat h2Hi).abs + 4 * eta64) :
    P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat res -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hwMinPos := T2.R.hwMinPos
  have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Combine `tier2_elitist_cancellation` + cap error expansion!
  let l1β := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (β c).abs)
  let l1Star := rangeSum (P.g0 gF) (P.g1 gF) (fun c => (T2.βstar c).abs)
  let capStar := P.gWeight gF * l1Star
  let pb := (P.p : Rat) * T2.R.M_β
  let δcap := 4 * (P.p : Rat) * u64 * (T2.R.M_w * pb) + 4 * (P.p : Rat) * (T2.R.M_w + 1) * eta64
  let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
  have hcancel := tier2_elitist_cancellation (gw := P.gWeight gF) (cap := f64ValRat cap)
    (capStar := capStar) (l1Star := l1Star) hgwPos rfl
  have hL1cs : ratSq (l1β - l1Star) ≤ sz * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
    ratSq (β j - T2.βstar j)) := by
    have h1 : (l1β - l1Star).abs ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      (β j - T2.βstar j).abs) := by
      dsimp only [l1β, l1Star]; unfold rangeSum; rw [← finSum_sub]
      have ha := finSum_abs_le_l1 (fun j : Fin P.p =>
        (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j).abs else 0) -
        (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (T2.βstar j).abs else 0))
      unfold l1Norm at ha
      refine Rat.le_trans ha (finSum_le fun j => ?_)
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        have hA := rat_abs_add_le (β j - T2.βstar j) (T2.βstar j)
        have hB := rat_abs_add_le (T2.βstar j - β j) (β j)
        rw [show (β j - T2.βstar j) + T2.βstar j = β j by grind] at hA
        rw [show (T2.βstar j - β j) + β j = T2.βstar j by grind,
          show T2.βstar j - β j = -(β j - T2.βstar j) by grind, rat_abs_neg] at hB
        rw [rat_abs_le_iff]; grind
      · simp only [hr, ↓reduceIte]; rw [show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind];
          exact Rat.le_refl
    have hcs := cauchy_schwarz_sq
      (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)
      (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - T2.βstar j).abs else 0)
    have hd : dot (fun j : Fin P.p => if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)
        (fun j : Fin P.p =>
          if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - T2.βstar j).abs else 0) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β j - T2.βstar j).abs) := by
      unfold dot rangeSum; exact finSum_congr fun j => by split <;> grind
    have hones : normSq (fun j : Fin P.p =>
      if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0) = sz := by
      unfold normSq; dsimp only [sz]
      have hEq : finSum (fun j : Fin P.p =>
        ratSq (if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (1 : Rat) else 0)) =
          rangeSum (p := P.p) (P.g0 gF) (P.g1 gF) (fun _ => (1 : Rat)) := by
        unfold rangeSum; exact finSum_congr fun j => by split <;> (unfold ratSq; grind)
      rw [hEq, rangeSum_const (g0 := P.g0 gF) (g1 :=
        P.g1 gF) (Nat.le_of_lt (P.hgPtrMono gF)) (P.g1_le_p gF) (1 : Rat)]; grind
    have hns : normSq (fun j : Fin P.p =>
      if P.g0 gF ≤ j.val ∧ j.val < P.g1 gF then (β j - T2.βstar j).abs else 0) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) := by
      unfold normSq rangeSum; refine finSum_congr fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]; exact rat_abs_sq _
      · simp only [hr, ↓reduceIte]; unfold ratSq; grind
    rw [hd, hones, hns] at hcs
    have hsqA : ratSq (l1β - l1Star) ≤ ratSq (rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      (β j - T2.βstar j).abs)) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _)];
        exact h1)
    exact Rat.le_trans hsqA hcs
  -- Expand `(cap - capStar)² / (2 * gw)` using `cap - capStar = gw * (l1β - l1Star) + δ`:
  let δ := f64ValRat cap - P.gWeight gF * l1β
  have hδAbs : δ.abs ≤ δcap := hcapErr
  have hpbNN : 0 ≤ pb := Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMβ
  have hL1diffUb : (l1β - l1Star).abs ≤ 2 * pb := by
    have hA : l1β ≤ pb := by
      dsimp only [l1β, pb]; unfold rangeSum
      have := finSum_le (f := fun c : Fin P.p =>
        if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0)
        (g := fun _ => T2.R.M_β) (fun c => by
          split; exact (t2_pen_coord_bd T2 hBox c).1;
          exact T2.R.hMβ)
      rwa [finSum_const] at this
    have hB : l1Star ≤ pb := by
      dsimp only [l1Star, pb]; unfold rangeSum
      have := finSum_le (f := fun c : Fin P.p =>
        if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (T2.βstar c).abs else 0)
        (g := fun _ => T2.R.M_β) (fun c => by
          split; exact (t2_pen_coord_bd T2 T2.hsc.2.1 c).1;
          exact T2.R.hMβ)
      rwa [finSum_const] at this
    have h0A : 0 ≤ l1β := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
    have h0B : 0 ≤ l1Star := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
    rw [rat_abs_le_iff]; grind only
  have hTerm1 : ratSq (f64ValRat cap - capStar) / (2 * P.gWeight gF) ≤
      ((P.p : Rat) * T2.R.M_w / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        ratSq (β j - T2.βstar j)) +
      2 * pb * δcap + ratSq δcap / (2 * T2.R.wMin) := by
    have hexp : ratSq (f64ValRat cap - capStar) =
        ratSq (P.gWeight gF) * ratSq (l1β - l1Star) + 2 * P.gWeight gF * (l1β - l1Star) * δ +
          ratSq δ := by
      dsimp only [δ, capStar]; unfold ratSq; grind
    have hdivEq : ratSq (f64ValRat cap - capStar) / (2 * P.gWeight gF) =
        (P.gWeight gF / 2) * ratSq (l1β - l1Star) + (l1β - l1Star) * δ +
          ratSq δ / (2 * P.gWeight gF) := by
      rw [hexp]; have hne : P.gWeight gF ≠ 0 := by grind
      have hsplit : ∀ a b c d : Rat, (a + b + c) / d = a / d + b / d + c / d := fun a b c d =>
        by grind
      rw [hsplit]
      have h1 : (ratSq (P.gWeight gF) * ratSq (l1β - l1Star)) / (2 * P.gWeight gF) =
          (P.gWeight gF / 2) * ratSq (l1β - l1Star) := by
        have aux : ∀ x y : Rat, x ≠ 0 → (x * x * y) / (2 * x) = (x / 2) * y := fun x y hx =>
          by grind
        unfold ratSq; exact aux (P.gWeight gF) ((l1β - l1Star) * (l1β - l1Star)) hne
      have h2 : (2 * P.gWeight gF * (l1β - l1Star) * δ) / (2 * P.gWeight gF) =
        (l1β - l1Star) * δ := by
        have aux : ∀ x y : Rat, x ≠ 0 → (2 * x * y) / (2 * x) = y := fun x y hx => by grind
        rw [show 2 * P.gWeight gF * (l1β - l1Star) * δ =
          2 * P.gWeight gF * ((l1β - l1Star) * δ) by grind only]
        exact aux (P.gWeight gF) ((l1β - l1Star) * δ) hne
      rw [h1, h2]
    rw [hdivEq]
    have hA : (P.gWeight gF / 2) * ratSq (l1β - l1Star) ≤
        ((P.p : Rat) * T2.R.M_w / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
          ratSq (β j - T2.βstar j)) := by
      have hszLeP : sz ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by have := P.g1_le_p gF; omega)
      have h1 := Rat.mul_le_mul_of_nonneg_left hL1cs (by grind : 0 ≤ P.gWeight gF / 2)
      have h2 := rat_mul_le_mul_nn (by grind : 0 ≤ P.gWeight gF / 2) (Rat.natCast_nonneg (a :=
        P.g1 gF - P.g0 gF))
        (by grind : P.gWeight gF / 2 ≤ T2.R.M_w / 2) hszLeP
      have h3 := Rat.mul_le_mul_of_nonneg_right h2
        (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun j =>
          ratSq (β j - T2.βstar j)) fun _ _ _ => ratSq_nonneg _)
      grind
    have hB : (l1β - l1Star) * δ ≤ 2 * pb * δcap := by
      have h1 : ((l1β - l1Star) * δ).abs ≤ 2 * pb * δcap := by
        rw [rat_abs_mul];
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hL1diffUb hδAbs
      exact Rat.le_trans (rat_le_abs _) h1
    have hC : ratSq δ / (2 * P.gWeight gF) ≤ ratSq δcap / (2 * T2.R.wMin) := by
      have hδcapNN : 0 ≤ δcap := Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos))
          (Rat.mul_nonneg T2.R.hMw hpbNN))
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := P.p)))
          (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos))
      have h1 : ratSq δ ≤ ratSq δcap := rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hδcapNN];
        exact hδAbs)
      have h2 := rat_div_le_div_of_nonneg_right h1 (by grind : 0 < 2 * P.gWeight gF)
      have h3 := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.wMin) (by
          grind : 2 * T2.R.wMin ≤
          2 * P.gWeight gF))
        (ratSq_nonneg δcap)
      grind
    grind only
  have hTerm2 : sz * (ratSq (f64ValRat cap - capStar) / T2.R.ρMin) ≤
      (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin := by
    have hsq2 : ratSq (f64ValRat cap - capStar) ≤ 2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star) +
      2 * ratSq δcap := by
      have hδcapNN : 0 ≤ δcap := Rat.add_nonneg
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := P.p))) (Rat.le_of_lt u64_pos))
          (Rat.mul_nonneg T2.R.hMw hpbNN))
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
          decide : (0 : Rat) ≤
          4) (Rat.natCast_nonneg (a := P.p)))
          (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)) (Rat.le_of_lt eta64_pos))
      have h1 := ratSq_nonneg (P.gWeight gF * (l1β - l1Star) - δ)
      have h2 : ratSq δ ≤ ratSq δcap := rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn hδcapNN];
        exact hδAbs)
      dsimp only [δ, capStar] at h1 h2 ⊢; unfold ratSq at h1 h2 ⊢; grind
    have hszLeP : sz ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by have := P.g1_le_p gF; omega)
    have hgw2 : ratSq (P.gWeight gF) ≤ ratSq T2.R.M_w :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt hgwPos), rat_abs_of_nn T2.R.hMw];
        exact hgwUb)
    have hm1 := Rat.mul_le_mul_of_nonneg_left (rat_div_le_div_of_nonneg_right hsq2 T2.R.hρMinPos)
      (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
    have hA : sz * (2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star)) ≤
        4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) := by
      have h1 :=
        rat_mul_le_mul_nn (Rat.natCast_nonneg (a :=
        P.g1 gF - P.g0 gF)) (ratSq_nonneg (P.gWeight gF)) hszLeP hgw2
      have h2 :=
        rat_mul_le_mul_nn (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        2) (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.g1 gF - P.g0 gF)) (ratSq_nonneg (P.gWeight gF))))
        (ratSq_nonneg (l1β - l1Star)) (by
          have :=
          Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg T2.R.M_w); grind :
          2 * (sz * ratSq (P.gWeight gF)) ≤ 4 * (P.p : Rat) * ratSq T2.R.M_w)
        (Rat.le_trans hL1cs (Rat.mul_le_mul_of_nonneg_right hszLeP (rangeSum_nonneg fun _ _ _ =>
          ratSq_nonneg _)))
      grind
    have hB : sz * (2 * ratSq δcap) ≤ 2 * (P.p : Rat) * ratSq δcap := by
      have hm := Rat.mul_le_mul_of_nonneg_right hszLeP (by
        have := ratSq_nonneg δcap;
        grind : 0 ≤ 2 * ratSq δcap)
      grind only
    have hC :=
      rat_div_le_div_of_nonneg_right (by
      grind : sz * (2 * ratSq (P.gWeight gF) * ratSq (l1β -
      l1Star)) + sz * (2 * ratSq δcap) ≤
      4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        ratSq (β j - T2.βstar j)) +
      2 * (P.p : Rat) * ratSq δcap) T2.R.hρMinPos
    have heq : sz * ((2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star) +
      2 * ratSq δcap) / T2.R.ρMin) =
        (sz * (2 * ratSq (P.gWeight gF) * ratSq (l1β - l1Star)) +
          sz * (2 * ratSq δcap)) / T2.R.ρMin := by grind
    rw [heq] at hm1
    have heq2 : (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w *
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin =
        (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin) *
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
        (2 * (P.p : Rat) * ratSq δcap) / T2.R.ρMin := by grind
    rw [heq2] at hC; exact Rat.le_trans hm1 hC
  -- Absorb all FP terms into `T2.E_blk_dual_fp` and `sz * T2.E_coord_dual_fp`!
  have hFpCoord : (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin + T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 +
    4 * eta64 ≤
      T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
    have hδc0 : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have h1 := Rat.mul_nonneg T2.R.hMβ hδwv0
      have h2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg
        (Rat.mul_nonneg T2.R.hMβ (by
          have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam;
          grind : 0 ≤ T2.M_w_v + T2.R.M_lam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
      have h3 := Rat.mul_nonneg (by
        have := T2.R.hMβ; have := T2.R.hMρ;
        grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
      have h4 := pow2Z_pos (-870)
      grind
    have h1 : 2 * T2.δ_w_v ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
      T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 := by
      have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam
      have := rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) T2.hsc.1
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc)
      have := eta64_pos; grind
    have hsq : ratSq (2 * T2.δ_w_v) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
          8 * eta64) :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn (by grind), rat_abs_of_nn (by grind)]; exact h1)
    have hdiv :=
      rat_div_le_div_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hsq (by
      decide : (0 : Rat) ≤
      4)) T2.R.hρMinPos
    have hM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have hE := Rat.mul_nonneg (Rat.add_nonneg T2.R.hMw T2.R.hMβ) (Rat.le_of_lt eta64_pos)
    have hE1 : 64 * (T2.R.M_w + T2.R.M_β + 1) * eta64 = 64 * ((T2.R.M_w + T2.R.M_β) * eta64) +
      64 * eta64 := by grind
    rw [hE1]; have := eta64_pos; grind
  have hFpBlk := t2_elit_fp_blk_le T2 gF hKindEl hgwPos
  have hCblkLe : (P.p : Rat) * T2.R.M_w / 2 +
    4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin ≤
      T2.C_blk_dual := by
    unfold Tier2DualGapRegime.C_blk_dual
    have h1 := rat_div_nonneg T2.R.hMw T2.hsc.1
    have hδ2 : 0 < ratSq T2.δ_sc := rat_mul_pos T2.hsc.1 T2.hsc.1
    have h2 :=
      rat_div_nonneg (rat_div_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      256) (ratSq_nonneg T2.R.M_w)) hδ2) T2.R.hρMinPos
    have heq : (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w +
      256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin =
        4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin +
          (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin := by grind
    rw [heq]; grind
  have hBlkPen : P.blockPen gF T2.βstar (T2.sStar gF) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        P.penCoord j (T2.βstar j)) + (P.gWeight gF / 2) * ratSq l1Star := by
    unfold UnifiedProb.blockPen; rw [hKindEl]
  have hsumAbs52 : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ (5 / 2) * T2.M_conj_t2 := by
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos]
      have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by
        have := P.g1_le_p gF;
        omega); grind
    have hm := Rat.mul_le_mul_of_nonneg_right hszLeP hMconj0; grind
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumAbs52 (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hCblkMul := Rat.mul_le_mul_of_nonneg_right hCblkLe
    (rangeSum_nonneg (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF) (f := fun j =>
      ratSq (β j - T2.βstar j)) fun _ _ _ => ratSq_nonneg _)
  have hSzFp := Rat.mul_le_mul_of_nonneg_left hFpCoord (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  rw [hBlkPen]; dsimp only [l1Star, capStar, sz, pb, δcap] at *; grind


/-- Final Elitist exit step (`two_gw_lo`, `h1_hi = u_max² / two_gw_lo`, `res = h1_hi + h2_hi`)
combining `tier2_elitist_cancellation` with FP bounds (`<= std3`). -/
public theorem t2_elit_exit_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKindEl : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    {gw cap uMax h2Hi : BitVec 64}
    (hgwV : f64ValRat gw = P.gWeight gF)
    (hcapNN : 0 ≤ f64ValRat cap) (hcapLeMu : f64ValRat cap ≤ T2.M_u)
    (huNN : 0 ≤ f64ValRat uMax) (huLeCap : f64ValRat uMax ≤ f64ValRat cap)
    (hcapErr : (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun c =>
      (β c).abs)).abs ≤
      4 * (P.p : Rat) * u64 * (T2.R.M_w * ((P.p : Rat) * T2.R.M_β)) + 4 * (P.p : Rat) * (T2.R.M_w +
        1) * eta64)
    (hh2Abs : (f64ValRat h2Hi).abs ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
          T2.M_conj_t2 / (2 * (P.p : Rat))))
    (hh2Gap : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) + f64ValRat h2Hi -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      -(f64ValRat cap * rangeSum (P.g0 gF) (P.g1 gF) (fun j => (T2.βstar j).abs)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          ratSq (f64ValRat cap - P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
            (T2.βstar j).abs)) / T2.R.ρMin +
          (4 * ratSq (2 * T2.δ_w_v)) / T2.R.ρMin +
          T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    (2 * f64ValRat gw).abs ≤ pow2Z 950 ∧
    ∀ twoGwLo : BitVec 64,
      2 * f64ValRat gw - 4 * u64 * (2 * f64ValRat gw).abs - 4 * eta64 ≤ f64ValRat twoGwLo →
      f64ValRat twoGwLo ≤ 2 * f64ValRat gw →
      0 < f64ValRat twoGwLo ∧
      (f64ValRat uMax * f64ValRat uMax).abs ≤ pow2Z 950 ∧
      ∀ sqHi : BitVec 64,
        f64ValRat uMax * f64ValRat uMax ≤ f64ValRat sqHi →
        f64ValRat sqHi ≤ f64ValRat uMax * f64ValRat uMax +
          4 * u64 * (f64ValRat uMax * f64ValRat uMax).abs + 4 * eta64 →
        (f64ValRat sqHi / f64ValRat twoGwLo).abs ≤ pow2Z 950 ∧
        ∀ h1Hi : BitVec 64,
          f64ValRat sqHi / f64ValRat twoGwLo ≤ f64ValRat h1Hi →
          f64ValRat h1Hi ≤ f64ValRat sqHi / f64ValRat twoGwLo +
            4 * u64 * (f64ValRat sqHi / f64ValRat twoGwLo).abs + 4 * eta64 →
          (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ pow2Z 950 ∧
          ∀ res : BitVec 64,
            f64ValRat h1Hi + f64ValRat h2Hi ≤ f64ValRat res →
            f64ValRat res ≤ f64ValRat h1Hi + f64ValRat h2Hi +
              4 * u64 * (f64ValRat h1Hi + f64ValRat h2Hi).abs + 4 * eta64 →
            (f64ValRat res).abs ≤
              3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ∧
            P.blockPen gF T2.βstar (T2.sStar gF) + f64ValRat res -
                rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
              T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
              ((P.g1 gF - P.g0 gF : Nat) : Rat) *
                (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
                  T2.E_coord_dual_fp) +
              T2.E_blk_dual_fp := by
  obtain ⟨_, _, _, _, hMu0, hMu345, _, _, _, _, _, _, _, _, hMh10, hMh1740, hMconj0, hMconj762⟩ :=
    t2_pow2_bounds T2
  have hwMinPos := T2.R.hwMinPos;
    have hgwLo : T2.R.wMin ≤ P.gWeight gF := T2.hElitGwLo gF hKindEl hgwPos
  have hgwUb : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have h2gw950 : (2 * f64ValRat gw).abs ≤ pow2Z 950 := by
    rw [hgwV, rat_abs_of_nn (by grind)]
    have h1 : 2 * P.gWeight gF ≤ pow2Z 101 := by
      have :=
        Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hgwUb T2.R.hNoOverflow.2.2.2.2.2.1)
        (by decide : (0 : Rat) ≤ 2)
      rw [← pow2Z_add_one 100] at this; exact this
    exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
  refine ⟨h2gw950, fun twoGwLo h2Lo h2Le => ?_⟩
  rw [hgwV, rat_abs_of_nn (by grind)] at h2Lo; rw [hgwV] at h2Le
  have h4eLe : 4 * eta64 ≤ 4 * u64 * (2 * P.gWeight gF) := by
    have hgw2 : pow2Z (-50) ≤ P.gWeight gF := Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 hgwLo
    have h1 : 8 * u64 * pow2Z (-50) = pow2Z (-100) := by
      unfold u64
      have h8 : (8 : Rat) = pow2Z ((3 : Nat) : Int) := by rw [pow2Z_nat_eq 3]; rfl
      rw [h8, ← pow2Z_add, ← pow2Z_add]; rfl
    have h2 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64;
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
        grind
    have h3 : pow2Z (-1073) ≤ pow2Z (-100) := pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_left hgw2 (by have := u64_pos; grind : 0 ≤ 8 * u64)
    grind only
  have h16u : 16 * u64 ≤ 1 / 4 := by
    unfold u64; rw [show (16 : Rat) * pow2Z (-53) = pow2Z (-49) by
      rw [show (-49 : Int) = ((4 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 4]; grind]
    rw [show (1 : Rat) / 4 = pow2Z (-2) by
      rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have h8u : 8 * u64 ≤ 1 / 4 := by have := u64_pos; grind
  have h2gwLb : (1 - 8 * u64) * (2 * P.gWeight gF) ≤ f64ValRat twoGwLo := by grind only
  have h2gwPos : 0 < f64ValRat twoGwLo := by
    have hm :=
      Rat.mul_le_mul_of_nonneg_right (by grind : (3 / 4 : Rat) ≤ 1 - 8 * u64) (by
      grind : 0 ≤
      2 * P.gWeight gF)
    grind only
  have hu2_950 : (f64ValRat uMax * f64ValRat uMax).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.mul_nonneg huNN huNN)]
    have huMu : f64ValRat uMax ≤ pow2Z 345 := Rat.le_trans (Rat.le_trans huLeCap hcapLeMu) hMu345
    have hsq := pow2Z_mul_le_z huNN huNN huMu huMu (by omega : (345 : Int) + 345 ≤ 690)
    exact Rat.le_trans hsq (pow2Z_le_of_le (by omega))
  refine ⟨h2gwPos, hu2_950, fun sqHi hsqGe hsqLe => ?_⟩
  rw [rat_abs_of_nn (Rat.mul_nonneg huNN huNN)] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqHi := Rat.le_trans (Rat.mul_nonneg huNN huNN) hsqGe
  have hdivUb : f64ValRat sqHi / f64ValRat twoGwLo ≤
      ratSq (f64ValRat cap) / (2 * P.gWeight gF) + 20 * u64 * T2.M_h1 + 4 * eta64 / T2.R.wMin := by
    have h1 : f64ValRat uMax * f64ValRat uMax ≤ ratSq (f64ValRat cap) := by
      unfold ratSq; exact rat_mul_le_mul_nn huNN huNN huLeCap huLeCap
    have hcapSqLe : ratSq (f64ValRat cap) / (2 * P.gWeight gF) ≤ T2.M_h1 := by
      unfold Tier2DualGapRegime.M_h1
      have hA : ratSq (f64ValRat cap) ≤ ratSq T2.M_u :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hcapNN, rat_abs_of_nn hMu0]; exact hcapLeMu)
      have hB := rat_div_le_div_of_nonneg_right hA (by grind : 0 < 2 * P.gWeight gF)
      have hC := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.wMin) (by
          grind : 2 * T2.R.wMin ≤
          2 * P.gWeight gF))
        (ratSq_nonneg T2.M_u)
      grind
    have hinv : 1 / f64ValRat twoGwLo ≤ (1 + 12 * u64) * (1 / (2 * P.gWeight gF)) := by
      have hA := rat_one_div_le_one_div (by
        have :=
        Rat.mul_pos (by grind : (0 : Rat) < 1 - 8 * u64) (by grind : 0 < 2 * P.gWeight gF);
        grind) h2gwLb
      have hB : 1 / (1 - 8 * u64) ≤ 1 + 12 * u64 := by
        rw [rat_div_le_iff (by grind : 0 < 1 - 8 * u64)]
        have h1' : 96 * (u64 * u64) ≤ 4 * u64 := by
          have h12 : 24 * u64 ≤ 1 := by
            have := Rat.mul_le_mul_of_nonneg_left h8u (by decide : (0 : Rat) ≤ 3); grind
          have := Rat.mul_le_mul_of_nonneg_right h12 (Rat.le_of_lt u64_pos); grind
        grind
      have hC :=
        Rat.mul_le_mul_of_nonneg_right hB (rat_div_nonneg (by
        decide : (0 : Rat) ≤
        1) (by grind : 0 < 2 * P.gWeight gF))
      have heq : 1 / ((1 - 8 * u64) * (2 * P.gWeight gF)) =
        (1 / (1 - 8 * u64)) * (1 / (2 * P.gWeight gF)) := by grind
      rw [heq] at hA; exact Rat.le_trans hA hC
    have hm1 := rat_mul_le_mul_nn hsqNN (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) h2gwPos)
      (by
        have := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64);
        grind :
        f64ValRat sqHi ≤ (1 + 4 * u64) * ratSq (f64ValRat cap) + 4 * eta64) hinv
    have hprod : (1 + 4 * u64) * (1 + 12 * u64) ≤ 1 + 20 * u64 := by
      have h1' : 48 * (u64 * u64) ≤ 4 * u64 := by
        have h12 : 12 * u64 ≤ 1 := by
          have := Rat.mul_le_mul_of_nonneg_left h8u (by decide : (0 : Rat) ≤ 2); grind
        have := Rat.mul_le_mul_of_nonneg_right h12 (Rat.le_of_lt u64_pos); grind
      grind
    have h12u : 1 + 12 * u64 ≤ 2 := by
      have := Rat.mul_le_mul_of_nonneg_left h8u (by decide : (0 : Rat) ≤ 2); grind
    have h2e : 4 * eta64 * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) ≤ 4 * eta64 / T2.R.wMin := by
      have hA := Rat.mul_le_mul_of_nonneg_left (rat_one_div_le_one_div hwMinPos hgwLo) (by
        have :=
        eta64_pos; grind : 0 ≤ 4 * eta64)
      have hB := Rat.mul_le_mul_of_nonneg_right h12u (rat_div_nonneg (by
        have := eta64_pos;
        grind : 0 ≤ 4 * eta64) (by grind : 0 < 2 * P.gWeight gF))
      have heq1 : (4 * eta64) * (1 / T2.R.wMin) = 4 * eta64 / T2.R.wMin := by grind
      have heq2 : 2 * (4 * eta64 / (2 * P.gWeight gF)) = 4 * eta64 * (1 / P.gWeight gF) := by grind
      have heq3 : 4 * eta64 * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) =
        (1 + 12 * u64) * (4 * eta64 / (2 * P.gWeight gF)) := by grind
      grind
    have hdist : ((1 + 4 * u64) * ratSq (f64ValRat cap) +
      4 * eta64) * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) =
        ((1 + 4 * u64) * (1 + 12 * u64)) * (ratSq (f64ValRat cap) / (2 * P.gWeight gF)) +
        4 * eta64 * ((1 + 12 * u64) * (1 / (2 * P.gWeight gF))) := by grind
    rw [hdist] at hm1
    have hT :=
      Rat.mul_le_mul_of_nonneg_right hprod (rat_div_nonneg (ratSq_nonneg (f64ValRat cap))
      (by grind : 0 < 2 * P.gWeight gF))
    have h20 := Rat.mul_le_mul_of_nonneg_left hcapSqLe (by have := u64_pos; grind : 0 ≤ 20 * u64)
    have hdivEq : f64ValRat sqHi * (1 / f64ValRat twoGwLo) =
      f64ValRat sqHi / f64ValRat twoGwLo := by grind
    rw [hdivEq] at hm1; grind only
  have h4ew1 : 4 * eta64 / T2.R.wMin ≤ 1 / 8 := by
    have h1 := rat_one_div_le_one_div (pow2Z_pos (-50)) T2.R.hNoOverflow.2.2.2.2.2.2.2.1
    have h2 : 1 / pow2Z (-50) = pow2Z 50 := by rw [← pow2Z_neg, show -(-50 : Int) = 50 by omega]
    have h3 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64;
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
        grind
    have hm := Rat.mul_le_mul_of_nonneg_left (by rw [h2] at h1; exact h1) (by
      have := eta64_pos;
      grind : 0 ≤ 4 * eta64)
    have h4 : pow2Z (-1073) * pow2Z 50 = pow2Z (-1023) := by rw [← pow2Z_add]; rfl
    have h5 : pow2Z (-1023) ≤ 1 / 8 := by
      rw [show (1 : Rat) / 8 = pow2Z (-3) by
        rw [show (-3 : Int) = -((3 : Nat) : Int) by omega, pow2Z_neg_nat_eq 3 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    have hm' : 4 * eta64 / T2.R.wMin ≤ pow2Z (-1023) := by
      rw [show 4 * eta64 / T2.R.wMin = 4 * eta64 * (1 / T2.R.wMin) by grind, ← h4, ← h3]; exact hm
    exact Rat.le_trans hm' h5
  have hdivMax : f64ValRat sqHi / f64ValRat twoGwLo ≤ (5 / 4) * T2.M_h1 + 1 / 8 := by
    have hcapSqLe : ratSq (f64ValRat cap) / (2 * P.gWeight gF) ≤ T2.M_h1 := by
      unfold Tier2DualGapRegime.M_h1
      have hA : ratSq (f64ValRat cap) ≤ ratSq T2.M_u :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hcapNN, rat_abs_of_nn hMu0]; exact hcapLeMu)
      have hB := rat_div_le_div_of_nonneg_right hA (by grind : 0 < 2 * P.gWeight gF)
      have hC := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.wMin) (by
          grind : 2 * T2.R.wMin ≤
          2 * P.gWeight gF))
        (ratSq_nonneg T2.M_u)
      grind
    have h20 : 20 * u64 ≤ 1 / 4 := by
      unfold u64; rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      have h32 : 32 * pow2Z (-53) = pow2Z (-48) := by
        rw [show (-48 : Int) = ((5 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      have := pow2Z_pos (-53); have := pow2Z_le_of_le (show (-48 : Int) ≤ -2 by omega); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h20 hMh10; grind only
  have hdiv950 : (f64ValRat sqHi / f64ValRat twoGwLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (rat_div_nonneg hsqNN h2gwPos)]
    have h1 : (1 : Rat) ≤ pow2Z 740 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h742 : pow2Z 742 = 4 * pow2Z 740 := by
      rw [show (742 : Int) = ((2 : Nat) : Int) + 740 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have := pow2Z_pos 740
    exact Rat.le_trans hdivMax (Rat.le_trans (by
      grind only : (5 / 4) * T2.M_h1 + 1 / 8 ≤
      pow2Z 742) (pow2Z_le_of_le (by omega)))
  refine ⟨hdiv950, fun h1Hi hh1Ge hh1Le => ?_⟩
  rw [rat_abs_of_nn (rat_div_nonneg hsqNN h2gwPos)] at hh1Le
  have hh1NN : 0 ≤ f64ValRat h1Hi := Rat.le_trans (rat_div_nonneg hsqNN h2gwPos) hh1Ge
  have hh1Ub : f64ValRat h1Hi ≤ ratSq (f64ValRat cap) / (2 * P.gWeight gF) +
      28 * u64 * (T2.M_h1 + 1) + 4 * eta64 / T2.R.wMin + 4 * eta64 := by
    have h4 := Rat.mul_le_mul_of_nonneg_left hdivMax (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hdist : 4 * u64 * ((5 / 4) * T2.M_h1 + 1 / 8) = 5 * u64 * T2.M_h1 +
      (1 / 2) * u64 := by grind
    rw [hdist] at h4; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMh10; have := u64_pos;
      grind only
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hh1Max : f64ValRat h1Hi ≤ (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) := by
    have hcapSqLe : ratSq (f64ValRat cap) / (2 * P.gWeight gF) ≤ T2.M_h1 := by
      unfold Tier2DualGapRegime.M_h1
      have hA : ratSq (f64ValRat cap) ≤ ratSq T2.M_u :=
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hcapNN, rat_abs_of_nn hMu0]; exact hcapLeMu)
      have hB := rat_div_le_div_of_nonneg_right hA (by grind : 0 < 2 * P.gWeight gF)
      have hC := Rat.mul_le_mul_of_nonneg_left
        (rat_one_div_le_one_div (by grind : 0 < 2 * T2.R.wMin) (by
          grind : 2 * T2.R.wMin ≤
          2 * P.gWeight gF))
        (ratSq_nonneg T2.M_u)
      grind
    have h28 : 28 * u64 ≤ 1 / (16 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 16 * (P.p : Rat))]
      have h1 : 28 * u64 * (16 * (P.p : Rat)) ≤ 512 * (P.p : Rat) * u64 := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos); grind
      have h512 : 512 * (P.p : Rat) ≤ pow2Z 29 := by
        have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 512)
        have h29 : (512 : Rat) * pow2Z 20 = pow2Z 29 := by
          rw [show (29 : Int) = ((9 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 9]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)
        h512 u64_le_pow2Z_z (by omega : (29 : Int) + (-53) ≤ 0)
      rw [pow2Z_zero] at hm; grind only
    have h28_3 : 28 * u64 ≤ 1 / 3 := by
      have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
      have hdiv : 1 / (16 * (P.p : Rat)) ≤ 1 / 16 :=
        rat_one_div_le_one_div (by decide : (0 : Rat) < 16) (by grind)
      grind
    have h4e : 4 * eta64 ≤ 1 / (16 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 16 * (P.p : Rat))]
      have h64 : 64 * (P.p : Rat) ≤ pow2Z 26 := by
        have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 64)
        have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
          rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt eta64_pos)
        h64 eta64_le_pow2Z_z (by omega : (26 : Int) + (-1075) ≤ 0)
      rw [pow2Z_zero] at hm; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right h28_3 hMh10
    have h4ew1' : 4 * eta64 / T2.R.wMin ≤ 1 / (16 * (P.p : Rat)) := by
      rw [rat_le_div_iff (by grind : 0 < 16 * (P.p : Rat))]
      have h1 := rat_one_div_le_one_div (pow2Z_pos (-50)) T2.R.hNoOverflow.2.2.2.2.2.2.2.1
      have h2 : 1 / pow2Z (-50) = pow2Z 50 := by rw [← pow2Z_neg, show -(-50 : Int) = 50 by omega]
      have h64 : 64 * (P.p : Rat) ≤ pow2Z 26 := by
        have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 64)
        have h26 : (64 : Rat) * pow2Z 20 = pow2Z 26 := by
          rw [show (26 : Int) = ((6 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 6]; grind
        grind only
      have hmA := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt eta64_pos)
        h64 eta64_le_pow2Z_z (by omega : (26 : Int) + (-1075) ≤ -1049)
      have h64peNN : 0 ≤ 64 * (P.p : Rat) * eta64 :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind) (Rat.le_of_lt eta64_pos)
      have hmB := rat_mul_le_mul_nn h64peNN (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hwMinPos)
        hmA (by rw [h2] at h1; exact h1)
      rw [← pow2Z_add] at hmB
      have hle1 : pow2Z (-1049 + 50) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hdivEq : 64 * (P.p : Rat) * eta64 * (1 / T2.R.wMin) =
        4 * eta64 / T2.R.wMin * (16 * (P.p : Rat)) := by grind
      rw [hdivEq] at hmB; grind only
    have h28m : 28 * u64 * (T2.M_h1 + 1) ≤ (1 / 3) * T2.M_h1 + 1 / (16 * (P.p : Rat)) := by grind
    have h316 : 3 * (1 / (16 * (P.p : Rat))) ≤ 1 / (4 * (P.p : Rat)) := by
      have := rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hpPos
      have h1 : 1 / (16 * (P.p : Rat)) = (1 / 16) * (1 / (P.p : Rat)) := by grind
      have h2 : 1 / (4 * (P.p : Rat)) = (1 / 4) * (1 / (P.p : Rat)) := by grind
      rw [h1, h2]; grind
    grind only
  have hsumAbs : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤
      (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have htri := rat_abs_add_le (f64ValRat h1Hi) (f64ValRat h2Hi)
    rw [rat_abs_of_nn hh1NN] at htri
    have hszGe1 : (1 : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
      (show ((1 : Nat) : Rat) = 1 from rfl) ▸ Rat.natCast_le_natCast.mpr (by
        have h01 : P.g0 gF <
        P.g1 gF := P.hgPtrMono gF; omega)
    have hnnA : 0 ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β :=
      Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1
        T2.R.hMlam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg _))
    have hMconjDef : T2.M_conj_t2 = (P.p : Rat) * (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
        T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1) + 1 := rfl
    have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.add_nonneg hnnA hMh10); grind only
    have hPerCoord : (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) +
        (T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β +
          T2.M_conj_t2 / (2 * (P.p : Rat))) ≤
        (5 / 2) * (T2.M_conj_t2 / (P.p : Rat)) := by
      have hdiv : T2.R.M_β * (T2.M_w_v + T2.R.M_lam) + T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 +
        1 / (P.p : Rat) =
          T2.M_conj_t2 / (P.p : Rat) := by
        rw [hMconjDef]; have : (P.p : Rat) ≠ 0 := by grind
        grind
      have hdiv1 : 1 / (4 * (P.p : Rat)) ≤ T2.M_conj_t2 / (4 * (P.p : Rat)) :=
        rat_div_le_div_of_nonneg_right hMconjGe1 (by grind)
      have hMh1Div : T2.M_h1 ≤ T2.M_conj_t2 / (P.p : Rat) := by
        have := rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hpPos; grind
      have hdiv4 : T2.M_conj_t2 / (4 * (P.p : Rat)) =
        (1 / 4) * (T2.M_conj_t2 / (P.p : Rat)) := by grind
      have hdiv2 : T2.M_conj_t2 / (2 * (P.p : Rat)) =
        (1 / 2) * (T2.M_conj_t2 / (P.p : Rat)) := by grind
      have hdivNN : 0 ≤ T2.M_conj_t2 / (P.p : Rat) := rat_div_nonneg hMconj0 hpPos
      have h1pNN : 0 ≤ 1 / (P.p : Rat) := rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hpPos
      rw [hdiv4] at hdiv1; rw [hdiv2]; grind only
    have hh1Sz : (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) ≤
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat))) := by
      have hnn : 0 ≤ (4 / 3) * T2.M_h1 + 1 / (4 * (P.p : Rat)) :=
        Rat.add_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4 / 3) hMh10)
          (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by grind : 0 < 4 * (P.p : Rat)))
      have hm := Rat.mul_le_mul_of_nonneg_right hszGe1 hnn
      grind only
    have hmSz := Rat.mul_le_mul_of_nonneg_left hPerCoord (Rat.natCast_nonneg (a :=
      P.g1 gF - P.g0 gF))
    have heq : ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((5 / 2) * (T2.M_conj_t2 / (P.p : Rat))) =
        (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by grind
    grind
  have hsum950 : (f64ValRat h1Hi + f64ValRat h2Hi).abs ≤ pow2Z 950 := by
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat) ≤ 1 := by
      rw [rat_div_le_iff hpPos]
      have := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by
        have := P.g1_le_p gF;
        omega); grind
    have hle3 : (5 / 2) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 ≤
      4 * T2.M_conj_t2 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hszLeP hMconj0; grind
    have h4 : 4 * T2.M_conj_t2 ≤ pow2Z 764 := by
      have := Rat.mul_le_mul_of_nonneg_left hMconj762 (by decide : (0 : Rat) ≤ 4)
      have h764 : (4 : Rat) * pow2Z 762 = pow2Z 764 := by
        rw [show (764 : Int) = ((2 : Nat) : Int) + 762 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      grind only
    exact Rat.le_trans hsumAbs (Rat.le_trans hle3 (Rat.le_trans h4 (pow2Z_le_of_le (by omega))))
  refine ⟨hsum950, fun res hresGe hresLe => ?_⟩
  have hresAbs : (f64ValRat res).abs ≤
    3 * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
    have h4 := Rat.mul_le_mul_of_nonneg_left hsumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hszGe1 : (1 : Rat) ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
      (show ((1 : Nat) : Rat) = 1 from rfl) ▸ Rat.natCast_le_natCast.mpr (by
        have h01 : P.g0 gF <
        P.g1 gF := P.hgPtrMono gF; omega)
    have hMconjGe1 : (1 : Rat) ≤ T2.M_conj_t2 := by
      unfold Tier2DualGapRegime.M_conj_t2
      have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
        (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ
          (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1 T2.R.hMlam))
          (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β))) hMh10)
      grind only
    have h4e : 4 * eta64 ≤
      (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have h1 : 4 * eta64 ≤ 1 / (4 * (P.p : Rat)) := by
        rw [rat_le_div_iff (by grind : 0 < 4 * (P.p : Rat))]
        have h16 : 16 * (P.p : Rat) ≤ pow2Z 24 := by
          have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 16)
          have h24 : (16 : Rat) * pow2Z 20 = pow2Z 24 := by
            rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
          grind only
        have hm := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (Rat.le_of_lt eta64_pos)
          h16 eta64_le_pow2Z_z (by omega : (24 : Int) + (-1075) ≤ 0)
        rw [pow2Z_zero] at hm; grind
      have h2 :=
        rat_mul_le_mul_nn (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1) hszGe1 hMconjGe1
      have h3 := rat_div_le_div_of_nonneg_right h2 (by grind : 0 < 4 * (P.p : Rat))
      have heq : ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.M_conj_t2 / (4 * (P.p : Rat)) =
          (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by grind
      grind
    have h4s : 4 * u64 * ((5 / 2) * (((P.g1 gF -
      P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2) ≤
        (1 / 4) * (((P.g1 gF - P.g0 gF : Nat) : Rat) / (P.p : Rat)) * T2.M_conj_t2 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : 10 * u64 ≤ 1 / 4)
        (Rat.mul_nonneg (rat_div_nonneg (Rat.natCast_nonneg (a :=
          P.g1 gF - P.g0 gF)) hpPos) hMconj0)
      grind
    rw [rat_abs_le_iff] at hsumAbs ⊢; grind only
  exact ⟨hresAbs, t2_elit_exit_gap_bound T2 gF hKindEl hgwPos hBox hcapErr hh2Gap hh1Ub hsumAbs
    hresLe⟩

/-! ## 2. FrameCalc WP Proof for Case 3 (`ELITIST_L12`) (`<= std3`) -/

public theorem t2_elitist_gen_step {P : UnifiedProb} {g0 j : Nat} (hg0 : g0 ≤ j) (hj : j < P.p)
    {v : RVec P.p} {uMax uMax' uj h2Hi cj h2Hi' : BitVec 64}
    (huLe : f64ValRat uMax ≤ f64ValRat uMax')
    (hujBd : (f64ValRat uj).abs ≤ f64ValRat uMax')
    (hPrev : ∃ u c : RVec P.p,
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j → (u k).abs ≤ f64ValRat uMax) ∧
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u k) * z ≤ P.penCoord k z + c k) ∧
      rangeSum g0 j c ≤ f64ValRat h2Hi)
    (hCj : ∀ z : Rat, loSat (P.lo ⟨j, hj⟩) z → hiSat (P.hi ⟨j, hj⟩) z →
      (v ⟨j, hj⟩ - f64ValRat uj) * z ≤ P.penCoord ⟨j, hj⟩ z + f64ValRat cj)
    (hAdd : f64ValRat h2Hi + f64ValRat cj ≤ f64ValRat h2Hi') :
    ∃ u' c' : RVec P.p,
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 → (u' k).abs ≤ f64ValRat uMax') ∧
      (∀ k : Fin P.p, g0 ≤ k.val → k.val < j + 1 →
        ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → (v k - u' k) * z ≤ P.penCoord k z + c' k) ∧
      rangeSum g0 (j + 1) c' ≤ f64ValRat h2Hi' := by
  obtain ⟨u, c, hu, hc, hsum⟩ := hPrev
  refine ⟨fun k => if k.val = j then f64ValRat uj else u k,
    fun k => if k.val = j then f64ValRat cj else c k, ?_, ?_, ?_⟩
  · intro k hk1 hk2; by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; exact hujBd
    · simp only [hkj, ↓reduceIte]; exact Rat.le_trans (hu k hk1 (by omega)) huLe
  · intro k hk1 hk2 z hlo hhi; by_cases hkj : k.val = j
    · simp only [hkj, ↓reduceIte]; have hkeq : k = ⟨j, hj⟩ := Fin.ext hkj; rw [hkeq]
      exact hCj z (hkeq ▸ hlo) (hkeq ▸ hhi)
    · simp only [hkj, ↓reduceIte]; exact hc k hk1 (by omega) z hlo hhi
  · rw [rangeSum_update hg0 hj c (f64ValRat cj)]; grind

public theorem t2_elitist_general_blockConj (P : UnifiedProb) (g : Fin P.effNg)
    (v u c : RVec P.p) {uMax twoGwLo h1 h2 res : Rat}
    (hkind : P.gKind g = .elitist) (hgw : 0 < P.gWeight g) (huMaxNN : 0 ≤ uMax)
    (huBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g → (u j).abs ≤ uMax)
    (hcBd : ∀ j : Fin P.p, P.g0 g ≤ j.val → j.val < P.g1 g →
      ∀ z : Rat, loSat (P.lo j) z → hiSat (P.hi j) z → (v j - u j) * z ≤ P.penCoord j z + c j)
    (htwo : 0 < twoGwLo) (htwoLe : twoGwLo ≤ 2 * P.gWeight g)
    (hh1 : ratSq uMax / twoGwLo ≤ h1) (hh2 : rangeSum (P.g0 g) (P.g1 g) c ≤ h2)
    (hres : h1 + h2 ≤ res) :
    P.BlockConjBound g v res := by
  have hbase := P.blockConj_elitist g v u c hkind hgw huMaxNN huBd hcBd
  have hdivLe : ratSq uMax / (2 * P.gWeight g) ≤ ratSq uMax / twoGwLo := by
    have h1' := rat_one_div_le_one_div htwo htwoLe
    have h2' := Rat.mul_le_mul_of_nonneg_left h1' (ratSq_nonneg uMax); grind
  exact blockConjBound_mono hbase (by grind)

public theorem t2_elit_h2abs_step {k : Nat} {h2 h2' cj cEx B δ e : Rat}
    (h0 : h2.abs ≤ (k : Rat) * (B + δ + e)) (hc : cEx.abs ≤ B)
    (hlo : cEx ≤ cj) (hge : h2 + cj ≤ h2') (hub : h2' ≤ h2 + cEx + δ + e) (_hδe : 0 ≤ δ + e) :
    h2'.abs ≤ ((k + 1 : Nat) : Rat) * (B + δ + e) := by
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
  rw [rat_abs_le_iff] at h0 hc ⊢; grind


#assert_std3 t2_elit_exit_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupElitMath
