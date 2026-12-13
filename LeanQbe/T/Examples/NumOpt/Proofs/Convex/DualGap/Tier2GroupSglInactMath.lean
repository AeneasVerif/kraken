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
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglInactMath`: Pure Inactive-SGL Arithmetic
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Native.Std3Guard
open Float.Model

public section

/-- 1-Lipschitz property of `ratSoftAsym`. -/
public theorem ratSoftAsym_lipschitz {lp ln a b : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln a - ratSoftAsym lp ln b).abs ≤ (a - b).abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < a <;> by_cases h2 : a < -ln <;>
    by_cases h3 : lp < b <;> by_cases h4 : b < -ln <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;>
    (rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind)

/-- `ℓ₂` triangle inequality on `rangeSum`: `∑ x² ≤ A² ∧ ∑ y² ≤ B² → ∑ (x + y)² ≤ (A + B)²`. -/
public theorem rangeSum_l2_triangle {p g0 g1 : Nat} {x y : RVec p} {A B : Rat}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : rangeSum g0 g1 (fun k => ratSq (x k)) ≤ ratSq A)
    (hy : rangeSum g0 g1 (fun k => ratSq (y k)) ≤ ratSq B) :
    rangeSum g0 g1 (fun k => ratSq (x k + y k)) ≤ ratSq (A + B) := by
  let xV : RVec p := fun k => if g0 ≤ k.val ∧ k.val < g1 then x k else 0
  let yV : RVec p := fun k => if g0 ≤ k.val ∧ k.val < g1 then y k else 0
  have hcs := cauchy_schwarz_sq xV yV
  have hd : dot xV yV = rangeSum g0 g1 (fun k => x k * y k) := by
    dsimp only [xV, yV]; unfold dot rangeSum; exact finSum_congr fun k => by split <;> grind
  have hn1 : normSq xV = rangeSum g0 g1 (fun k => ratSq (x k)) := by
    dsimp only [xV]; unfold normSq rangeSum;
      exact finSum_congr fun k => by split <;> (try unfold ratSq) <;> grind
  have hn2 : normSq yV = rangeSum g0 g1 (fun k => ratSq (y k)) := by
    dsimp only [yV]; unfold normSq rangeSum;
      exact finSum_congr fun k => by split <;> (try unfold ratSq) <;> grind
  rw [hd, hn1, hn2] at hcs
  have hmul := rat_mul_le_mul_nn (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _) hx hy
  have hprod : ratSq A * ratSq B = ratSq (A * B) := by unfold ratSq; grind
  have hdLe : rangeSum g0 g1 (fun k => x k * y k) ≤ A * B := by
    by_cases h0 : rangeSum g0 g1 (fun k => x k * y k) ≤ 0
    · have := Rat.mul_nonneg hA hB; grind
    · exact rat_le_of_sq_le (by grind) (Rat.mul_nonneg hA hB) (by grind)
  have hexp : rangeSum g0 g1 (fun k => ratSq (x k + y k)) =
      rangeSum g0 g1 (fun k => ratSq (x k)) + rangeSum g0 g1 (fun k => ratSq (y k)) +
      2 * rangeSum g0 g1 (fun k => x k * y k) := by
    unfold rangeSum; rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
    exact finSum_congr fun k => by split <;> (try unfold ratSq) <;> grind
  rw [hexp]; unfold ratSq at *; grind

/-- Exact FP multiplication by `1.0` preserves `f64ValRat`. -/
public theorem f64Mul_one_valRat {x : BitVec 64} (hxF : f64IsFinite x = true)
    (hx950 : (f64ValRat x).abs ≤ pow2Z 950) :
    f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true ∧
    f64ValRat (f64Mul 0x3FF0000000000000#64 x) = f64ValRat x := by
  have h1F : f64IsFinite 0x3FF0000000000000#64 = true := f64IsFinite_one
  have h1V : f64ValRat 0x3FF0000000000000#64 = 1 := f64ValRat_one
  obtain ⟨_, hno⟩ := fmul_nearestOrOverflow h1F hxF
  have hpF : f64IsFinite (f64Mul 0x3FF0000000000000#64 x) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000 (by
      rw [h1V, Rat.one_mul];
      exact hx950) (by omega))
  have hnear := (fmul_isNearestF64 h1F hxF hpF).2 x hxF
  rw [h1V, Rat.one_mul, show f64ValRat x - f64ValRat x = 0 by grind,
    show (0 : Rat).abs = 0 by decide] at hnear
  have h0 : (f64ValRat (f64Mul 0x3FF0000000000000#64 x) - f64ValRat x).abs = 0 := by
    have := rat_abs_nonneg (f64ValRat (f64Mul 0x3FF0000000000000#64 x) - f64ValRat x); grind
  rw [rat_abs_eq] at h0; split at h0 <;> exact ⟨hpF, by grind⟩

/-- Per-coordinate `sm` rounding bound for inactive `GROUP_SGL` (`<= std3`). -/
public theorem t2_sgl_inact_sm_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (kF : Fin P.p) {v : Rat} {vm lp ln sm : BitVec 64}
    (hvmF : f64IsFinite vm = true) (hvmAbs : (f64ValRat vm).abs ≤ T2.M_w_v)
    (hvmErr : (f64ValRat vm - v).abs ≤ T2.δ_w_v)
    (hlpF : f64IsFinite lp = true) (hlpV : f64ValRat lp = P.lamPos kF)
    (hlnF : f64IsFinite ln = true) (hlnV : f64ValRat ln = P.lamNeg kF)
    (hsmBranch :
      (f64ValRat lp < f64ValRat vm ∧ sm = f64Sub vm lp) ∨
      (f64ValRat vm ≤ f64ValRat lp ∧ f64ValRat vm < -f64ValRat ln ∧ sm = f64Add vm ln) ∨
      (-f64ValRat ln ≤ f64ValRat vm ∧ f64ValRat vm ≤ f64ValRat lp ∧ sm = 0#64)) :
    f64IsFinite sm = true ∧
    (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v).abs ≤
      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 ∧
    (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm)).abs ≤
      2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 := by
  have hMwv347 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.1
  have hMlam100 := T2.R.hNoOverflow.2.2.2.1
  have hlp0 := P.hlamPos kF; have hln0 := P.hlamNeg kF
  have hlpBd := (T2.R.hlam kF).1; have hlnBd := (T2.R.hlam kF).2
  have hSum950 : T2.M_w_v + T2.R.M_lam ≤ pow2Z 950 := by
    have h1 :=
      pow2Z_sum_le_z (k :=
      347) hMwv347 (Rat.le_trans hMlam100 (pow2Z_le_of_le (show (100 : Int) ≤ 347 by omega)))
      (by omega) (by omega) (by omega : (347 : Int) + 1 ≤ 348)
    exact Rat.le_trans h1 (pow2Z_le_of_le (by omega))
  have hlip := ratSoftAsym_lipschitz (a := f64ValRat vm) (b := v) hlp0 hln0
  have hSoftSm : f64IsFinite sm = true ∧
      (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm)).abs ≤
        u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := by
    rcases hsmBranch with ⟨hgt, rfl⟩ | ⟨hle, hlt, rfl⟩ | ⟨hge, hle, rfl⟩
    · have habs : (f64ValRat vm - f64ValRat lp).abs ≤ T2.M_w_v + T2.R.M_lam := by
        have ht := rat_abs_add_le (f64ValRat vm) (-f64ValRat lp)
        rw [rat_abs_neg, rat_abs_of_nn (a := f64ValRat lp) (by rw [hlpV]; exact hlp0),
          show f64ValRat vm + -f64ValRat lp = f64ValRat vm - f64ValRat lp by grind] at ht
        rw [hlpV] at ht; grind
      obtain ⟨_, hno⟩ := fsub_nearestOrOverflow hvmF hlpF
      have hF : f64IsFinite (f64Sub vm lp) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000
          (Rat.le_trans habs hSum950) (by omega))
      have herr := fsub_mixedRnErr hvmF hlpF hF; unfold MixedRnErr at herr
      have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) = f64ValRat vm -
        f64ValRat lp := by
        unfold ratSoftAsym; rw [hlpV] at hgt ⊢; simp only [hgt, ↓reduceIte]
      rw [hsoft]
      have hm := Rat.mul_le_mul_of_nonneg_left habs (Rat.le_of_lt u64_pos)
      exact ⟨hF, by grind⟩
    · have habs : (f64ValRat vm + f64ValRat ln).abs ≤ T2.M_w_v + T2.R.M_lam := by
        have ht := rat_abs_add_le (f64ValRat vm) (f64ValRat ln)
        rw [rat_abs_of_nn (a := f64ValRat ln) (by rw [hlnV]; exact hln0)] at ht; rw [hlnV] at ht;
          grind
      obtain ⟨_, hno⟩ := fadd_nearestOrOverflow hvmF hlnF
      have hF : f64IsFinite (f64Add vm ln) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hno (pow2Z_le_lt_maxFinP_1000
          (Rat.le_trans habs hSum950) (by omega))
      have herr := fadd_mixedRnErr hvmF hlnF hF; unfold MixedRnErr at herr
      have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) = f64ValRat vm +
        f64ValRat ln := by
        unfold ratSoftAsym; rw [hlpV] at hle; rw [hlnV] at hlt ⊢
        simp only [show ¬(P.lamPos kF < f64ValRat vm) by grind, hlt, ↓reduceIte]
      rw [hsoft]
      have hm := Rat.mul_le_mul_of_nonneg_left habs (Rat.le_of_lt u64_pos)
      exact ⟨hF, by grind⟩
    · have hsoft : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) = 0 := by
        unfold ratSoftAsym; rw [hlpV] at hle; rw [hlnV] at hge
        simp only [show ¬(P.lamPos kF < f64ValRat vm) by grind,
          show ¬(f64ValRat vm < -P.lamNeg kF) by grind, ↓reduceIte]
      rw [hsoft, f64ValRat_zero, show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind]
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1
        T2.R.hMlam)
      have := eta64_pos; exact ⟨f64IsFinite_zero, by grind⟩
  have hErrV : (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v).abs ≤
      T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64 := by
    have ht :=
      rat_abs_add_le (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm))
      (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) -
        ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v)
    rw [show (f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm)) +
        (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (f64ValRat vm) -
          ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) =
        f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v by grind] at ht
    grind only
  have hResid : (ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm)).abs ≤
      2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64 := by
    have h0 : ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v -
      ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) = 0 := by
      unfold ratSoftAsym
      by_cases h1 : P.lamPos kF < v
      · simp only [h1, ↓reduceIte, show v - (v - P.lamPos kF) = P.lamPos kF by grind,
          show ¬(P.lamPos kF < P.lamPos kF) by grind, show ¬(P.lamPos kF < -P.lamNeg kF) by grind]
      · by_cases h2 : v < -P.lamNeg kF
        · simp only [h1, h2, ↓reduceIte, show v - (v + P.lamNeg kF) = -P.lamNeg kF by grind,
            show ¬(P.lamPos kF < -P.lamNeg kF) by grind,
              show ¬(-P.lamNeg kF < -P.lamNeg kF) by grind]
        · simp only [h1, h2, ↓reduceIte, show v - 0 = v by grind]
    have hlip2 := ratSoftAsym_lipschitz (a := v - f64ValRat sm)
      (b := v - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) hlp0 hln0
    rw [h0, show ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm) - 0 =
        ratSoftAsym (P.lamPos kF) (P.lamNeg kF) (v - f64ValRat sm) by grind,
      show (v - f64ValRat sm) - (v - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) =
        -(f64ValRat sm - ratSoftAsym (P.lamPos kF) (P.lamNeg kF) v) by grind, rat_abs_neg] at hlip2
    have hδ0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
    have h1 :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1
      T2.R.hMlam)
    have := eta64_pos; grind only
  exact ⟨hSoftSm.1, hErrV, hResid⟩

public theorem t2_sgl_inact_norm_fp_bound {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF) (hδLeGw : T2.δ_sc ≤ P.gWeight gF)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {S : Rat} (_hSnn : 0 ≤ S) (hSmSq : S ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc))
    {smSq smNorm : Rat} (_hsqNN : 0 ≤ smSq)
    (hsqUb : smSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) * S + 16 * ((P.p : Rat) + 1) * eta64)
    (hnormUb : ∀ B : Rat, 0 ≤ B → smSq ≤ ratSq B → smNorm ≤ (1 + 8 * u64) * B + 8 * eta64) :
    smSq ≤ pow2Z 900 ∧ smNorm ≤ P.gWeight gF := by
  have hδPos := T2.hsc.1
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hp1NN : (0 : Rat) ≤ (P.p : Rat) + 1 := by have := Rat.natCast_nonneg (a := P.p); grind
  have hp1U : (0 : Rat) ≤ ((P.p : Rat) + 1) * u64 := Rat.mul_nonneg hp1NN (Rat.le_of_lt u64_pos)
  have h16p25 : 16 * ((P.p : Rat) + 1) ≤ pow2Z 25 := by
    have hp121 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
      have h1' : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h21 := pow2Z_add_one 20; grind
    have h16 := Rat.mul_le_mul_of_nonneg_left hp121 (by decide : (0 : Rat) ≤ 16)
    have h25 : (16 : Rat) * pow2Z 21 = pow2Z 25 := by
      rw [show (25 : Int) = ((4 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
    grind only
  have h16pu : 16 * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
    have hm := pow2Z_mul_le_z (by grind : 0 ≤ 16 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)
      h16p25 u64_le_pow2Z_z (by omega : (25 : Int) + (-53) ≤ -28)
    have hq : pow2Z (-28) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega,
        pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans hm hq
  have h16pe : 16 * ((P.p : Rat) + 1) * eta64 ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
    have he1 : 16 * ((P.p : Rat) + 1) * eta64 ≤ pow2Z (-1049) :=
      pow2Z_mul_le_z (by
        grind : 0 ≤
        16 * ((P.p : Rat) + 1)) (Rat.le_of_lt eta64_pos) h16p25 eta64_le_pow2Z_z (by omega)
    have h2 : pow2Z (-106) ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
      have hlo : pow2Z (-53) ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 := by
        have := Rat.mul_le_mul_of_nonneg_right (by
          have := Rat.natCast_nonneg (a := P.p);
          grind : (1 : Rat) ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos)
        have := eta64_pos; unfold u64 at *; grind
      have hsq := rat_sq_le_sq_of_abs_le (a := pow2Z (-53)) (b :=
        8 * eta64 + ((P.p : Rat) + 1) * u64) (by
        rw [rat_abs_of_nn (a := pow2Z (-53)) (Rat.le_of_lt (pow2Z_pos (-53))),
          rat_abs_of_nn (a := 8 * eta64 + ((P.p : Rat) + 1) * u64) (by
            have := pow2Z_pos (-53);
            grind)]; exact hlo)
      unfold ratSq at hsq ⊢; rw [← pow2Z_add, show (-53 : Int) + (-53) = -106 by omega] at hsq;
        exact hsq
    exact Rat.le_trans he1 (Rat.le_trans (pow2Z_le_of_le (by omega)) h2)
  let B1 : Rat := (1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (5 / 8) * T2.δ_sc)
  let B2 : Rat := 8 * eta64 + ((P.p : Rat) + 1) * u64
  let B : Rat := B1 + B2
  have hB1nn : 0 ≤ B1 :=
    Rat.mul_nonneg (by grind : 0 ≤ 1 + 8 * ((P.p : Rat) + 1) * u64) (by
    grind : 0 ≤ P.gWeight gF -
    (5 / 8) * T2.δ_sc)
  have hB2nn : 0 ≤ B2 := Rat.add_nonneg (by have := eta64_pos; grind) hp1U
  have hBnn : 0 ≤ B := Rat.add_nonneg hB1nn hB2nn
  have hsqLeB : smSq ≤ ratSq B := by
    have h1 : 1 + 16 * ((P.p : Rat) + 1) * u64 ≤ ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) := by
      have := ratSq_nonneg (8 * ((P.p : Rat) + 1) * u64); unfold ratSq at this ⊢; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hSmSq (by grind : 0 ≤ 1 + 16 * ((P.p : Rat) + 1) * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (P.gWeight gF - (5 / 8) * T2.δ_sc))
    have hsq1 : ratSq B1 = ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) * ratSq (P.gWeight gF -
      (5 / 8) * T2.δ_sc) := by
      dsimp only [B1]; unfold ratSq; grind
    have hcross : 0 ≤ 2 * B1 * B2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * B1) hB2nn
    have hexp : ratSq B = ratSq B1 + 2 * B1 * B2 + ratSq B2 := by
      dsimp only [B]; unfold ratSq;
      grind
    grind only
  have hBLeGw : (1 + 8 * u64) * B + 8 * eta64 ≤ P.gWeight gF := by
    have hTailIdent : 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 ≤
      T2.E_ident_fp := by
      unfold Tier2DualGapRegime.E_ident_fp
      have h1 : 0 ≤ T2.R.δ_c := by
        unfold Tier2BlockRegime.δ_c
        have hA : 0 ≤ T2.R.δ_dot := by
          unfold Tier2BlockRegime.δ_dot
          have :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
            P.n)))
            (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos); grind
        have hB' : 0 ≤ T2.R.δ_diag := by
          unfold Tier2BlockRegime.δ_diag
          have ha := Rat.mul_nonneg (Rat.mul_nonneg (by
            have := u64_pos;
            grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
          have hb :=
            Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
            (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
          have := eta64_pos; grind
        have hDrift : 0 ≤ T2.R.δ_drift := by
          unfold Tier2BlockRegime.δ_drift
          exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
          grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
          T2.R.δ_diag)
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg; grind
      have h2 := T2.R.δ_lam_elit_nonneg
      have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.δ_z_nonneg
      have h4 : 0 ≤ (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
        refine Rat.mul_nonneg Rat.natCast_nonneg ?_
        have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1; have := T2.R.M_g_nonneg;
          have := T2.R.M_z_nonneg
        have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
          (by
            grind : 0 ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
            (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1)
        have := eta64_pos; grind
      grind
    have hgwMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
    have h8u1 : 8 * u64 ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : (1 : Rat) ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos); grind
    have hB1le : B ≤ (P.gWeight gF - (5 / 8) * T2.δ_sc) + 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w +
      1) + 8 * eta64 := by
      have hm :=
        Rat.mul_le_mul_of_nonneg_left (by grind : P.gWeight gF - (5 / 8) * T2.δ_sc ≤ T2.R.M_w + 1)
        (by grind : 0 ≤ 8 * ((P.p : Rat) + 1) * u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_left (by
        have := T2.R.hMw;
        grind : (1 : Rat) ≤ T2.R.M_w + 1) hp1U
      dsimp only [B, B1, B2]; grind
    have h8uB : 8 * u64 * B ≤ 16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hB2le : B ≤ 2 * (T2.R.M_w + 1) + 8 * eta64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right h16pu (by
          have := T2.R.hMw;
          grind : 0 ≤ T2.R.M_w + 1)
        have := T2.R.hMw; have := Rat.mul_nonneg hp1U (by
          have := T2.R.hMw;
          grind : 0 ≤ T2.R.M_w + 1); grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hB2le (by have := u64_pos; grind : 0 ≤ 8 * u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : (1 : Rat) ≤ (P.p : Rat) + 1)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1))
      have hm3 := Rat.mul_le_mul_of_nonneg_right h8u1 (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      grind
    have hpuMw : 0 ≤ ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) :=
      Rat.mul_nonneg hp1U (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)
    have := eta64_pos; grind only
  have hsq900 : smSq ≤ pow2Z 900 := by
    have hBLeGw' : B ≤ P.gWeight gF := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hBnn; have := eta64_pos; grind
    have hsq1 := rat_sq_le_sq_of_abs_le (a := B) (b := P.gWeight gF)
      (by
        rw [rat_abs_of_nn (a := B) hBnn, rat_abs_of_nn (a := P.gWeight gF) (Rat.le_of_lt hgwPos)];
        exact hBLeGw')
    have hgw200 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have h1 := rat_sq_le_sq_of_abs_le (a := P.gWeight gF) (b := pow2Z 100)
        (by
          rw [rat_abs_of_nn (a := P.gWeight gF) (Rat.le_of_lt hgwPos), rat_abs_of_nn (a :=
          pow2Z 100) (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
      unfold ratSq at h1 ⊢; rw [← pow2Z_add, show (100 : Int) + 100 = 200 by omega] at h1; exact h1
    exact Rat.le_trans hsqLeB (Rat.le_trans hsq1 (Rat.le_trans hgw200 (pow2Z_le_of_le (by omega))))
  exact ⟨hsq900, Rat.le_trans (hnormUb B hBnn hsqLeB) hBLeGw⟩

/-- Strict complementarity + `E_ident_fp ≤ δ_sc / 4` implies `‖sm_g‖₂ ≤ gw - (5/8) * δ_sc`,
every `|sm_k| ≤ gw`, and the FP sum `sm_sq` / `sm_norm = f64_sqrt_hi(sm_sq)` satisfies
`sm_norm ≤ gw` (`<= std3`)! -/
public theorem t2_sgl_inact_sm_norm_le_gw {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n}
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    (hθNear : ∀ i : Fin P.n, (θ i - P.res β i).abs ≤ T2.R.δ_r0)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    {sm : RVec P.p}
    (hsmErr : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)).abs ≤
        T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64) :
    rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (sm k)) ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) ∧
    (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF) ∧
    ∀ smSq smNorm : Rat,
      0 ≤ smSq →
      smSq ≤ (1 + 16 * ((P.p : Rat) + 1) * u64) * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (sm k)) +
        16 * ((P.p : Rat) + 1) * eta64 →
      (∀ B : Rat, 0 ≤ B → smSq ≤ ratSq B → smNorm ≤ (1 + 8 * u64) * B + 8 * eta64) →
      smSq ≤ pow2Z 900 ∧ smNorm ≤ P.gWeight gF := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hδPos := T2.hsc.1
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF)
        (fun k => ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · grind
    · exact ⟨h1, h2⟩
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hpPos : (0 : Rat) < (P.p : Rat) := Rat.natCast_lt_natCast.mpr P.hp.1
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  -- Step 1: `∑_{k ∈ g} (v_k(res β) - v_k(res β*))² ≤ (δ_sc / 8)²`!
  have hLPos : 0 < T2.L_ident := by
    unfold Tier2DualGapRegime.L_ident
    have h1 := Rat.le_of_lt T2.R.hLmaxPos
    have h2 :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
      P.p))) (ratSq_nonneg T2.R.M_X)
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
    have hm :=
      Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind : 0 ≤ T2.R.L_max +
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
    grind
  have hResSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k)) ≤
      ratSq (T2.δ_sc / 8) := by
    have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
        ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
        change (if _ then _ else _) ≤ _; split <;> grind
      exact Rat.le_trans hβNear hmin
    have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
      have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
          (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
          finSum (fun _ : Fin P.n =>
            (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
        refine finSum_le fun i => ?_
        have heq : (P.y i - finSum (fun k => P.X i k * β k)) - (P.y i - finSum (fun k =>
          P.X i k * T2.βstar k)) =
            -dot (fun k => P.X i k) (vecSub β T2.βstar) := by
          unfold dot vecSub
          rw [show (P.y i - finSum (fun k => P.X i k * β k)) - (P.y i - finSum (fun k =>
            P.X i k * T2.βstar k)) =
            -(finSum (fun k => P.X i k * β k) - finSum (fun k =>
              P.X i k * T2.βstar k)) by grind, ← finSum_sub]
          congr 1; exact finSum_congr fun k => by grind
        rw [heq, show ratSq (-dot (fun k => P.X i k) (vecSub β T2.βstar)) = ratSq (dot (fun k =>
          P.X i k) (vecSub β T2.βstar)) by unfold ratSq; grind]
        have hcsi := cauchy_schwarz_sq (fun k => P.X i k) (vecSub β T2.βstar)
        have hrow : normSq (fun k : Fin P.p => P.X i k) ≤ (P.p : Rat) * ratSq T2.R.M_X := by
          unfold normSq; rw [← finSum_const (n := P.p)]
          exact finSum_le fun k => rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn T2.R.hMX];
            exact T2.R.hX i k)
        exact Rat.le_trans hcsi (Rat.mul_le_mul_of_nonneg_right hrow (normSq_nonneg _))
      rw [finSum_const] at h1
      have hm : (P.n : Rat) * ((P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) =
          (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by grind
      unfold normSq vecSub at h1 hm; rwa [hm] at h1
    have hPer : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        ratSq (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k) ≤
          ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
            normSq (vecSub β T2.βstar)) := fun k _ _ => by
      have hlin : P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k =
        dot (P.col k) (vecSub (P.res β) (P.res T2.βstar)) := by
        unfold UnifiedProb.xtVec dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
      have hcs := cauchy_schwarz_sq (P.col k) (vecSub (P.res β) (P.res T2.βstar));
        rw [← hlin] at hcs
      have hcol : normSq (P.col k) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX];
          exact T2.R.hX i k)
      exact Rat.le_trans hcs (rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip)
    have hsum1 := rangeSum_le hPer
    rw [rangeSum_const hg01 hg1p] at hsum1
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have hnnInner : 0 ≤
      (P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
      normSq (vecSub β T2.βstar)) :=
      Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (ratSq_nonneg _)) (normSq_nonneg _))
    have hsum2 := Rat.mul_le_mul_of_nonneg_right hszLeP hnnInner
    have hnpLe : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have h1 := Rat.le_of_lt T2.R.hLmaxPos;
        have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have h3 :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hsqCoeff : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (ratSq_nonneg _)),
          rat_abs_of_nn (by grind)]; exact hnpLe)
    have hrearr : (P.p : Rat) * ((P.n : Rat) * ratSq T2.R.M_X * ((P.n : Rat) * (P.p : Rat) *
      ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) := by
          unfold ratSq; grind
    rw [hrearr] at hsum2
    have hmul := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsqCoeff hNear2
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    grind only
  -- Step 2: per-coord FP + drift error `e ≤ E_ident_fp / p ≤ δ_sc / (4 * p)`!
  let e : Rat := T2.R.δ_drift + T2.δ_w_v + u64 * (T2.M_w_v + T2.R.M_lam) + eta64
  have hδdriftNN : 0 ≤ T2.R.δ_drift := by
    unfold Tier2BlockRegime.δ_drift
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
  have heNN : 0 ≤ e := by
    have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
    have :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (t2_pow2_bounds T2).2.2.2.2.2.2.1
      T2.R.hMlam)
    have := eta64_pos; dsimp only [e]; grind
  have hpeLeIdent : (P.p : Rat) * e ≤ T2.E_ident_fp := by
    have hdriftLeZ : T2.R.δ_drift ≤ T2.R.δ_z := by
      unfold Tier2BlockRegime.δ_z
      have h1 : 0 ≤ T2.R.δ_dot := by
        unfold Tier2BlockRegime.δ_dot
        have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.n)))
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos); grind
      have h2 :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (Rat.le_of_lt T2.R.hLmaxPos) T2.R.hMβ)
      have h3 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_z_nonneg
      have h4 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        have := eta64_pos;
        grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift + u64 * T2.R.L_max * T2.R.M_β + eta64)
      have := eta64_pos; grind
    unfold Tier2DualGapRegime.E_ident_fp
    have hnn1 : 0 ≤ T2.R.δ_c := by
      unfold Tier2BlockRegime.δ_c
      have h1 : 0 ≤ T2.R.δ_dot := by
        unfold Tier2BlockRegime.δ_dot
        have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.n)))
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos); grind
      have h2 : 0 ≤ T2.R.δ_diag := by
        unfold Tier2BlockRegime.δ_diag
        have ha := Rat.mul_nonneg (Rat.mul_nonneg (by
          have := u64_pos;
          grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
        have hb :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
        have := eta64_pos; grind
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
        T2.R.δ_diag)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg; grind
    have hnn2 := T2.R.δ_lam_elit_nonneg
    have hnn3 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      have hp1 := Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg hp1 (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)
      have := eta64_pos; grind
    have hInner : e ≤ T2.R.δ_z + (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
        T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have h1 := T2.R.M_g_nonneg; have h2 := T2.R.M_z_nonneg
      have h3 := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have h4 := T2.R.hMlam
      have h5 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
      have h6 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have hm1 :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.R.M_g + T2.R.M_z +
        (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1)
      have hm2 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg h3 h4)
      have := eta64_pos; dsimp only [e]; grind
    have hmP := Rat.mul_le_mul_of_nonneg_left hInner (Rat.natCast_nonneg (a := P.p))
    grind
  -- Step 3: combine `soft(v*_g)` + `v_g(res β) - v_g(res β*)` + `e` via `rangeSum_l2_triangle`!
  have hDiffBound : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k)).abs ≤
        (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs + e := fun k hk0 hk1 => by
    have h1 := hsmErr k hk0 hk1
    have h2 := ratSoftAsym_lipschitz (a := P.xtVec θ k) (b :=
      P.xtVec (P.res T2.βstar) k) (P.hlamPos k) (P.hlamNeg k)
    have hθv : (P.xtVec θ k - P.xtVec (P.res β) k).abs ≤ T2.R.δ_drift := by
      have hlin : P.xtVec θ k - P.xtVec (P.res β) k = finSum (fun i : Fin P.n =>
        P.X i k * (θ i - P.res β i)) := by
        unfold UnifiedProb.xtVec dot UnifiedProb.col; rw [← finSum_sub];
          exact finSum_congr fun i => by grind
      rw [hlin]
      have ha := finSum_abs_le_l1 (fun i : Fin P.n => P.X i k * (θ i - P.res β i));
        unfold l1Norm at ha
      have hb : finSum (fun i : Fin P.n => (P.X i k * (θ i - P.res β i)).abs) ≤
          finSum (fun _ : Fin P.n => T2.R.M_X * T2.R.δ_r0) :=
        finSum_le fun i => by
          rw [rat_abs_mul];
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i k) (hθNear i)
      rw [finSum_const] at hb
      have hr0Le : T2.R.δ_r0 ≤ T2.R.δ_rMax := by
        unfold Tier2BlockRegime.δ_r0 Tier2BlockRegime.δ_rMax
        have :=
          Rat.mul_nonneg (Rat.natCast_nonneg (a :=
          P.p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_r_nonneg)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos); grind
      have hm := Rat.mul_le_mul_of_nonneg_left hr0Le (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.n)) T2.R.hMX)
      unfold Tier2BlockRegime.δ_drift; grind
    have ht1 := rat_abs_add_le (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k))
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) -
        ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
    have ht2 :=
      rat_abs_add_le (P.xtVec θ k - P.xtVec (P.res β) k) (P.xtVec (P.res β) k -
      P.xtVec (P.res T2.βstar) k)
    rw [show (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k)) +
        (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k) -
          ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k)) =
        sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k) by grind] at ht1
    rw [show (P.xtVec θ k - P.xtVec (P.res β) k) +
      (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k) =
        P.xtVec θ k - P.xtVec (P.res T2.βstar) k by grind] at ht2
    dsimp only [e]; grind only
  have hDiffSq : rangeSum (P.g0 gF) (P.g1 gF)
      (fun k => ratSq (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
      ratSq ((3 / 8) * T2.δ_sc) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF)
        (fun k =>
          ratSq (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq ((P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs + e)) :=
      rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.add_nonneg (rat_abs_nonneg _) heNN)]; exact hDiffBound k hk0 hk1)
    have h2 : rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => ratSq e) ≤ ratSq (T2.δ_sc / 4) := by
      rw [rangeSum_const hg01 hg1p]
      have hszLeP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
        have hsz := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega)
        have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
          unfold ratSq; have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p));
            grind
        exact Rat.le_trans hsz hpSq
      have hm := Rat.mul_le_mul_of_nonneg_right hszLeP2 (ratSq_nonneg e)
      have hpeSq : ratSq ((P.p : Rat) * e) ≤ ratSq (T2.δ_sc / 4) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.mul_nonneg Rat.natCast_nonneg heNN),
          rat_abs_of_nn (by grind)]; grind)
      have heq : ratSq (P.p : Rat) * ratSq e = ratSq ((P.p : Rat) * e) := by unfold ratSq; grind
      grind
    have htri := rangeSum_l2_triangle (g0 := P.g0 gF) (g1 := P.g1 gF)
      (x := fun k => (P.xtVec (P.res β) k - P.xtVec (P.res T2.βstar) k).abs) (y := fun _ => e)
      (A := T2.δ_sc / 8) (B := T2.δ_sc / 4) (by grind) (by grind)
      (by rwa [rangeSum_congr fun k _ _ => rat_abs_sq _]) h2
    rw [show T2.δ_sc / 8 + T2.δ_sc / 4 = (3 / 8) * T2.δ_sc by grind] at htri
    exact Rat.le_trans h1 htri
  have hSmSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (sm k)) ≤ ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) := by
    have htri := rangeSum_l2_triangle (g0 := P.g0 gF) (g1 := P.g1 gF)
      (x := fun k => ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
      (y := fun k => sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k))
      (A := P.gWeight gF - T2.δ_sc) (B := (3 / 8) * T2.δ_sc) (by grind) (by grind) hSoftStar hDiffSq
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k) +
          (sm k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec (P.res T2.βstar) k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (sm k)) :=
      rangeSum_congr fun k _ _ => by congr 1; grind
    rw [hcongr,
      show (P.gWeight gF - T2.δ_sc) + (3 / 8) * T2.δ_sc = P.gWeight gF -
      (5 / 8) * T2.δ_sc by grind] at htri
    exact htri
  have hSmCoord : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF :=
    fun k hk0 hk1 => by
    have hle : ratSq (sm k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (sm c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (sm k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have hsqGw : ratSq (P.gWeight gF - (5 / 8) * T2.δ_sc) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (by grind), rat_abs_of_nn (Rat.le_of_lt hgwPos)];
        grind)
    exact rat_le_of_sq_le (rat_abs_nonneg _) (Rat.le_of_lt hgwPos) (by
      rw [rat_abs_sq];
      exact Rat.le_trans hle (Rat.le_trans hSmSq hsqGw))
  refine ⟨hSmSq, hSmCoord, fun smSq smNorm hsqNN hsqUb hnormUb =>
    t2_sgl_inact_norm_fp_bound T2 gF hgwPos hδLeGw hIdentFp (rangeSum_nonneg fun _ _ _ =>
      ratSq_nonneg _)
      hSmSq hsqNN hsqUb hnormUb⟩

/-- Step helper for `sm_sq = f64_add_hi(sm_sq, f64_mul_hi(sm, sm))` over `m ≤ P.p` steps (`<=
std3`). -/
public theorem t2_sgl_inact_sq_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hgwPos : 0 < P.gWeight gF)
    {sm : RVec P.p} {j : Nat} (hjGe : P.g0 gF ≤ j) (hjLt : j < P.g1 gF)
    (hSmBound : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → (sm k).abs ≤ P.gWeight gF)
    {smBit sqPrev : BitVec 64} (hsmV : f64ValRat smBit = sm ⟨j,
      Nat.lt_of_lt_of_le hjLt (P.g1_le_p gF)⟩)
    (hsqNN : 0 ≤ f64ValRat sqPrev)
    (hsqLo : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ f64ValRat sqPrev)
    (hsqUb : f64ValRat sqPrev ≤ ratPow (1 + 4 * u64) (j - P.g0 gF +
      1) * rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) +
      16 * ((j - P.g0 gF : Nat) : Rat) * eta64) :
    (f64ValRat smBit * f64ValRat smBit).abs ≤ pow2Z 950 ∧
    ∀ sqj : BitVec 64,
      f64ValRat smBit * f64ValRat smBit ≤ f64ValRat sqj →
      f64ValRat sqj ≤ f64ValRat smBit * f64ValRat smBit +
        4 * u64 * (f64ValRat smBit * f64ValRat smBit).abs + 4 * eta64 →
      (f64ValRat sqPrev + f64ValRat sqj).abs ≤ pow2Z 950 ∧
      ∀ sq' : BitVec 64,
        f64ValRat sqPrev + f64ValRat sqj ≤ f64ValRat sq' →
        f64ValRat sq' ≤ f64ValRat sqPrev + f64ValRat sqj +
          4 * u64 * (f64ValRat sqPrev + f64ValRat sqj).abs + 4 * eta64 →
        0 ≤ f64ValRat sq' ∧
        rangeSum (P.g0 gF) (j + 1) (fun k => ratSq (sm k)) ≤ f64ValRat sq' ∧
        f64ValRat sq' ≤ ratPow (1 + 4 * u64) (j + 1 - P.g0 gF + 1) *
            rangeSum (P.g0 gF) (j + 1) (fun k => ratSq (sm k)) +
          16 * ((j + 1 - P.g0 gF : Nat) : Rat) * eta64 := by
  have hjP := Nat.lt_of_lt_of_le hjLt (P.g1_le_p gF)
  have hg1p := P.g1_le_p gF
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hgwSq200 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
    have h1 := rat_sq_le_sq_of_abs_le (a := P.gWeight gF) (b := pow2Z 100)
      (by
        rw [rat_abs_of_nn (a := P.gWeight gF) (Rat.le_of_lt hgwPos), rat_abs_of_nn (a :=
        pow2Z 100) (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
    unfold ratSq at h1 ⊢; rw [← pow2Z_add, show (100 : Int) + 100 = 200 by omega] at h1; exact h1
  have hsmSqLe : ratSq (sm ⟨j, hjP⟩) ≤ pow2Z 200 :=
    Rat.le_trans (rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn (Rat.le_of_lt hgwPos)];
      exact hSmBound ⟨j, hjP⟩ hjGe hjLt)) hgwSq200
  have hsmSq950 : (f64ValRat smBit * f64ValRat smBit).abs ≤ pow2Z 950 := by
    rw [hsmV, show sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ = ratSq (sm ⟨j, hjP⟩) from rfl,
      rat_abs_of_nn (ratSq_nonneg _)]
    exact Rat.le_trans hsmSqLe (pow2Z_le_of_le (by omega))
  have h4u : 4 * u64 ≤ 1 / 4 := by
    unfold u64; have h4 : (4 : Rat) * pow2Z (-53) = pow2Z (-51) := by
      rw [show (-51 : Int) = ((2 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    rw [h4, show (1 : Rat) / 4 = pow2Z (-2) by
      rw [show (-2 : Int) = -((2 : Nat) : Int) by omega,
      pow2Z_neg_nat_eq 2 (by omega)]; grind]
    exact pow2Z_le_of_le (by omega)
  have hpowLe2 : ∀ k, k ≤ P.p + 1 → ratPow (1 + 4 * u64) k ≤ 1 + 16 * (k : Rat) * u64 ∧
    ratPow (1 + 4 * u64) k ≤ 2 := by
    have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
    have h32pu : 32 * ((P.p : Rat) + 1) * u64 ≤ 1 / 2 := by
      have hp21 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_add_one 20; grind
      have h32 : 32 * ((P.p : Rat) + 1) ≤ pow2Z 26 := by
        have := Rat.mul_le_mul_of_nonneg_left hp21 (by decide : (0 : Rat) ≤ 32)
        have h26 : (32 : Rat) * pow2Z 21 = pow2Z 26 := by
          rw [show (26 : Int) = ((5 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)
        h32 u64_le_pow2Z_z (by omega : (26 : Int) + (-53) ≤ -27)
      exact Rat.le_trans hm (by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega))
    intro k hk; induction k with
    | zero => unfold ratPow; exact ⟨by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind, by decide⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hkLe : (k : Rat) ≤ (P.p : Rat) + 1 := by
        have h1 := Rat.natCast_le_natCast.mpr (show k ≤ P.p + 1 by omega)
        rw [Rat.natCast_add] at h1; exact h1
      have h16ku : 16 * (k : Rat) * u64 ≤ 1 / 4 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hkLe (Rat.le_of_lt u64_pos); grind
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add _ _
      unfold ratPow
      have hprod : (1 + 4 * u64) * ratPow (1 + 4 * u64) k ≤
        (1 + 4 * u64) * (1 + 16 * (k : Rat) * u64) :=
        Rat.mul_le_mul_of_nonneg_left ih1 (by have := u64_pos; grind)
      have hmid : (1 + 4 * u64) * (1 + 16 * (k : Rat) * u64) ≤ 1 + 16 * ((k : Rat) + 1) * u64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right h16ku (Rat.le_of_lt u64_pos); have := u64_pos;
          grind
      have hle2 : 1 + 16 * ((k : Rat) + 1) * u64 ≤ 2 := by
        have hk1Le : (k : Rat) + 1 ≤ (P.p : Rat) + 1 := by
          have := Rat.natCast_le_natCast.mpr hk; rw [Rat.natCast_add, Rat.natCast_add] at this;
            exact this
        have hm := Rat.mul_le_mul_of_nonneg_right hk1Le (Rat.le_of_lt u64_pos); grind
      rw [hcast]; exact ⟨Rat.le_trans hprod hmid, Rat.le_trans (Rat.le_trans hprod hmid) hle2⟩
  have hpowGe1 : ∀ k, 1 ≤ ratPow (1 + 4 * u64) k := fun k => by
    induction k with
    | zero => unfold ratPow; exact Rat.le_refl
    | succ k ih => unfold ratPow; have := Rat.mul_le_mul_of_nonneg_left ih (by
        have := u64_pos;
        grind : 0 ≤ 1 + 4 * u64); have := u64_pos; grind
  refine ⟨hsmSq950, fun sqj hsqjGe hsqjLe => ?_⟩
  rw [hsmV, show sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ = ratSq (sm ⟨j, hjP⟩) from rfl,
    rat_abs_of_nn (ratSq_nonneg _)] at hsqjLe
  have hsqjNN : 0 ≤ f64ValRat sqj := Rat.le_trans (ratSq_nonneg _) hsqjGe
  have hsum950 : (f64ValRat sqPrev + f64ValRat sqj).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.add_nonneg hsqNN hsqjNN)]
    have hrgLe : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ (P.p : Rat) * pow2Z 200 := by
      have h1 : rangeSum (P.g0 gF) j (fun k =>
        ratSq (sm k)) ≤ rangeSum (P.g0 gF) j (fun _ : Fin P.p => pow2Z 200) :=
        rangeSum_le fun k hk0 hk1 =>
          Rat.le_trans (rat_sq_le_sq_of_abs_le (by
            rw [rat_abs_of_nn (Rat.le_of_lt hgwPos)];
            exact hSmBound k hk0 (by omega))) hgwSq200
      rw [rangeSum_const hjGe (by omega)] at h1
      have h2 :=
        Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show j - P.g0 gF ≤
        P.p by omega)) (Rat.le_of_lt (pow2Z_pos 200))
      exact Rat.le_trans h1 h2
    have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
    have hrg220 : rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) ≤ pow2Z 220 :=
      Rat.le_trans hrgLe (pow2Z_mul_le_z Rat.natCast_nonneg (Rat.le_of_lt (pow2Z_pos 200)) hp20
        Rat.le_refl (by omega))
    have hprevBd : f64ValRat sqPrev ≤ 2 * pow2Z 220 + 16 * pow2Z 20 * eta64 := by
      have h1 := rat_mul_le_mul_nn (by have := hpowGe1 (j - P.g0 gF + 1); grind)
        (rangeSum_nonneg fun _ _ _ =>
          ratSq_nonneg _) (hpowLe2 (j - P.g0 gF + 1) (by omega)).2 hrg220
      have h2 :=
        Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.natCast_le_natCast.mpr (show j - P.g0 gF ≤
        P.p by omega)) hp20) (Rat.le_of_lt eta64_pos)
      grind
    have hsqjBd : f64ValRat sqj ≤ 2 * pow2Z 200 + 4 * eta64 := by
      have hm := rat_mul_le_mul_nn (by
        have := u64_pos;
        grind : 0 ≤ 1 + 4 * u64) (ratSq_nonneg (sm ⟨j, hjP⟩)) (by grind : 1 + 4 * u64 ≤ 2) hsmSqLe
      have hdist : sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ + 4 * u64 * (sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) =
          (1 + 4 * u64) * (sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) := by grind
      unfold ratSq at hsqjLe hm; rw [hdist] at hsqjLe; grind
    have he1 : 16 * pow2Z 20 * eta64 + 4 * eta64 ≤ pow2Z 220 := by
      have hA : 16 * pow2Z 20 = pow2Z 24 := by
        rw [show (24 : Int) = ((4 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      have hB : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64;
          rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      rw [hA, hB]; unfold eta64; rw [← pow2Z_add]
      have := pow2Z_le_of_le (show (24 : Int) + (-1075) ≤ 219 by omega)
      have := pow2Z_le_of_le (show (-1073 : Int) ≤ 219 by omega)
      have := pow2Z_add_one 219; grind
    have h200 : pow2Z 200 ≤ pow2Z 220 := pow2Z_le_of_le (by omega)
    have h223 : pow2Z 223 = 8 * pow2Z 220 := by
      rw [show (223 : Int) = ((3 : Nat) : Int) + 220 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    have := pow2Z_pos 220
    exact Rat.le_trans (by
      grind only : f64ValRat sqPrev + f64ValRat sqj ≤
      pow2Z 223) (pow2Z_le_of_le (by omega))
  refine ⟨hsum950, fun sq' hGe hLe => ?_⟩
  rw [rat_abs_of_nn (Rat.add_nonneg hsqNN hsqjNN)] at hLe
  have hstep := rangeSum_step hjGe hjP (fun k => ratSq (sm k))
  have hsub : j + 1 - P.g0 gF = (j - P.g0 gF) + 1 := by omega
  have hsubR : ((j + 1 - P.g0 gF : Nat) : Rat) = ((j - P.g0 gF : Nat) : Rat) + 1 := by
    rw [hsub, Rat.natCast_add]; rfl
  refine ⟨Rat.le_trans (Rat.add_nonneg hsqNN hsqjNN) hGe, ?_, ?_⟩
  · rw [hstep]; unfold ratSq at *; rw [hsmV] at hsqjGe; grind
  · rw [hstep, hsub]; unfold ratPow
    have hpowGe1u : 1 + 4 * u64 ≤ ratPow (1 + 4 * u64) (j - P.g0 gF + 1) := by
      unfold ratPow;
        have := Rat.mul_le_mul_of_nonneg_left (hpowGe1 (j - P.g0 gF)) (by
        have := u64_pos;
        grind : 0 ≤ 1 + 4 * u64); grind
    have hsqjPow : (1 + 4 * u64) * ratSq (sm ⟨j,
      hjP⟩) ≤ ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * ratSq (sm ⟨j, hjP⟩) :=
      Rat.mul_le_mul_of_nonneg_right hpowGe1u (ratSq_nonneg (sm ⟨j, hjP⟩))
    have hSumLe : f64ValRat sqPrev + f64ValRat sqj ≤
        ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * (rangeSum (P.g0 gF) j (fun k =>
          ratSq (sm k)) + ratSq (sm ⟨j, hjP⟩)) +
          (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) := by
      have hdist : sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩ + 4 * u64 * (sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) =
          (1 + 4 * u64) * (sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) := by grind
      have hdist2 : ratPow (1 + 4 * u64) (j - P.g0 gF + 1) *
            (rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) + sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) =
          ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * rangeSum (P.g0 gF) j (fun k => ratSq (sm k)) +
          ratPow (1 + 4 * u64) (j - P.g0 gF + 1) * (sm ⟨j, hjP⟩ * sm ⟨j, hjP⟩) := by grind
      unfold ratSq at hsqUb hsqjLe hsqjPow hdist2 ⊢; rw [hdist] at hsqjLe; rw [hdist2]; grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hSumLe (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have h3 : (1 + 4 * u64) * (16 * ((j - P.g0 gF : Nat) : Rat) * eta64 + 4 * eta64) + 4 * eta64 ≤
        16 * (((j - P.g0 gF : Nat) : Rat) + 1) * eta64 := by
      have hku : 4 * ((j - P.g0 gF : Nat) : Rat) * u64 ≤ 1 / 4 := by
        have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
        have h4p : 4 * (P.p : Rat) ≤ pow2Z 22 := by
          have := Rat.mul_le_mul_of_nonneg_left hp20 (by decide : (0 : Rat) ≤ 4)
          have h22 : (4 : Rat) * pow2Z 20 = pow2Z 22 := by
            rw [show (22 : Int) = ((2 : Nat) : Int) + 20 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
          grind only
        have hm := pow2Z_mul_le_z (by
          have := Rat.natCast_nonneg (a := P.p);
          grind) (Rat.le_of_lt u64_pos)
          h4p u64_le_pow2Z_z (by omega : (22 : Int) + (-53) ≤ -31)
        have hq : pow2Z (-31) ≤ 1 / 4 := by
          rw [show (1 : Rat) / 4 = pow2Z (-2) by
            rw [show (-2 : Int) = -((2 : Nat) : Int) by omega,
            pow2Z_neg_nat_eq 2 (by omega)]; grind]
          exact pow2Z_le_of_le (by omega)
        have hsz :=
          Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show j - P.g0 gF ≤
          P.p by omega)) (Rat.le_of_lt u64_pos)
        grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hku (Rat.le_of_lt eta64_pos)
      have hm2 := Rat.mul_le_mul_of_nonneg_right h4u (Rat.le_of_lt eta64_pos)
      have := eta64_pos; grind
    have heqR : ((j - P.g0 gF + 1 : Nat) : Rat) = ((j - P.g0 gF : Nat) : Rat) + 1 :=
      Rat.natCast_add _ _
    rw [heqR]; unfold ratPow at h1 ⊢; grind

public theorem t2_sgl_inact_pow_le {P : UnifiedProb} (m : Nat) (hm : m ≤ P.p + 1) :
    ratPow (1 + 4 * u64) m ≤ 1 + 16 * ((P.p : Rat) + 1) * u64 := by
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have h32pu : 32 * ((P.p : Rat) + 1) * u64 ≤ 1 / 2 := by
    have hp21 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
      have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 20; grind
    have h32 : 32 * ((P.p : Rat) + 1) ≤ pow2Z 26 := by
      have := Rat.mul_le_mul_of_nonneg_left hp21 (by decide : (0 : Rat) ≤ 32)
      have h26 : (32 : Rat) * pow2Z 21 = pow2Z 26 := by
        rw [show (26 : Int) = ((5 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      grind only
    have hm' := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt u64_pos)
      h32 u64_le_pow2Z_z (by omega : (26 : Int) + (-53) ≤ -27)
    exact Rat.le_trans hm' (by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega))
  have aux : ∀ k, k ≤ P.p + 1 → ratPow (1 + 4 * u64) k ≤ 1 + 16 * (k : Rat) * u64 := by
    intro k hk; induction k with
    | zero => unfold ratPow; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
    | succ k ih =>
      have hkLe : (k : Rat) ≤ (P.p : Rat) + 1 := by
        have h1 := Rat.natCast_le_natCast.mpr (show k ≤ P.p + 1 by omega)
        rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h1
      have h16ku : 16 * (k : Rat) * u64 ≤ 1 / 4 := by
        have := Rat.mul_le_mul_of_nonneg_right hkLe (Rat.le_of_lt u64_pos); grind
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add _ _
      unfold ratPow
      have h1 := Rat.mul_le_mul_of_nonneg_left (ih (by omega)) (by
        have := u64_pos;
        grind : 0 ≤ 1 + 4 * u64)
      have h2 := Rat.mul_le_mul_of_nonneg_right h16ku (Rat.le_of_lt u64_pos)
      rw [hcast]; have := u64_pos; grind
  have h1 := aux m hm
  have hmLe : (m : Rat) ≤ (P.p : Rat) + 1 := by
    have h0 := Rat.natCast_le_natCast.mpr hm
    rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h0
  have h2 := Rat.mul_le_mul_of_nonneg_right hmLe (Rat.le_of_lt u64_pos)
  grind

/-- Gap bound for inactive `GROUP_SGL` fused pass (`scale = 1.0`, `u_k = sm_k`, `<= std3`). -/
public theorem t2_sgl_inact_fused_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hs0 : T2.sStar gF = 0) {β : RVec P.p} {θ : RVec P.n} {u : RVec P.p}
    (hsoft : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)).abs ≤
        2 * T2.δ_w_v + 4 * u64 * (T2.M_w_v + T2.R.M_lam) + 4 * eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      T2.toBwen.conjCoord k (P.xtVec θ k - u k)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 := fun k hk0 hk1 =>
    by
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; grind
    have hle : ratSq (T2.βstar k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (T2.βstar k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have h0 : ratSq (T2.βstar k) = 0 := by have := ratSq_nonneg (T2.βstar k); grind
    unfold ratSq at h0; by_cases hne : T2.βstar k = 0; exact hne
    exfalso; have := rat_mul_pos (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
      (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
    have heq := rat_abs_sq (T2.βstar k); unfold ratSq at heq; grind
  have hbp0 : P.blockPen gF T2.βstar (T2.sStar gF) = 0 := by
    unfold UnifiedProb.blockPen; rw [hKind, hs0]
    have h0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.penCoord k (T2.βstar k)) = 0 := by
      rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by
        rw [hβs0 k h0 h1]; unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq; simp; grind)]
      unfold rangeSum;
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
    rw [h0]; grind
  have hlin0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) = 0 := by
    rw [rangeSum_congr (h := fun _ => (0 : Rat)) (fun k h0 h1 => by rw [hβs0 k h0 h1]; grind)]
    unfold rangeSum;
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by split <;> rfl), finSum_zero]
  have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
  have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
  have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρMin := T2.R.hρMinPos; have hδPos := T2.hsc.1
  let eTerm : Rat :=
    (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin
  have hCoordUb : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
      T2.toBwen.conjCoord k (P.xtVec θ k - u k) ≤ eTerm := fun k hk0 hk1 => by
    have h1 := t2_optConjCoord_le_softSq_div_two_rho T2 k (P.xtVec θ k - u k)
    have hbigNN : 0 ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
      T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.add_nonneg (Rat.add_nonneg hMwv0 T2.R.hMlam)
          (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos))
      have := eta64_pos; grind
    have hsq : ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)) ≤
        ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
          8 * eta64) := by
      refine rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_of_nn (a :=
        2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
        8 * eta64) hbigNN]
      refine Rat.le_trans (hsoft k hk0 hk1) ?_
      have h48 := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 4 * u64 ≤ 8 * u64) (Rat.add_nonneg hMwv0 T2.R.hMlam)
      have hB := Rat.mul_nonneg (by
        have := u64_pos;
        grind : 0 ≤ 8 * u64) (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos)
      have hdist : 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) =
          8 * u64 * (T2.M_w_v + T2.R.M_lam) + 8 * u64 * (T2.R.M_w * T2.R.M_β / T2.δ_sc) := by grind
      have := eta64_pos; grind
    have hdiv1 := rat_div_le_div_of_nonneg_right
      (by
        have :=
        ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
        T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64); grind :
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.xtVec θ k - u k)) ≤
          4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64))
      (by have := T2.hρPos k; grind : 0 < 2 * P.rho k)
    have hdiv2 := Rat.mul_le_mul_of_nonneg_left
      (rat_one_div_le_one_div hρMin (by have := T2.R.hrhoLo k; grind : T2.R.ρMin ≤ 2 * P.rho k))
      (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
        (ratSq_nonneg (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)))
    dsimp only [eTerm]; grind
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hSumUb : rangeSum (P.g0 gF) (P.g1 gF) (fun k => T2.toBwen.conjCoord k (P.xtVec θ k - u k)) ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * eTerm := by
    rw [← rangeSum_const hg01 hg1p eTerm]; exact rangeSum_le hCoordUb
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) + eTerm ≤
    T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have := Rat.mul_nonneg T2.R.hMβ hδwv0
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (by
        have :=
        T2.R.hMlam;
        grind : 0 ≤ T2.M_w_v + T2.R.M_lam)) (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
      have := Rat.mul_nonneg (by
        have := T2.R.hMβ; have := T2.R.hMρ;
        grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
      have := pow2Z_pos (-870); grind
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos); have := eta64_pos
    dsimp only [eTerm]; grind
  have hCblkNN : 0 ≤ T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
    ratSq (β j - T2.βstar j)) := by
    refine Rat.mul_nonneg ?_ (rangeSum_nonneg fun _ _ _ => ratSq_nonneg _)
    unfold Tier2DualGapRegime.C_blk_dual
    have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
      P.p)) T2.R.hMw) (by decide : (0 : Rat) < 2)
    have := rat_div_nonneg T2.R.hMw hδPos
    have := rat_div_nonneg (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_w))
      (rat_div_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        256) (ratSq_nonneg T2.R.M_w)) hδSqPos)) hρMin
    grind
  have hCglobNN : 0 ≤ T2.C_coord_global * (normSq (vecSub β T2.βstar) +
    normSq (vecSub θ (P.res β))) := by
    refine Rat.mul_nonneg ?_ (Rat.add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    unfold Tier2DualGapRegime.C_coord_global
    exact rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      4) (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X))
      (by
        have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X); grind)) hρMin
  have hEblkNN : 0 ≤ T2.E_blk_dual_fp := by
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwMinPos := T2.R.hwMinPos; have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have h1 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (by grind)
    have h2 :=
      rat_div_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      4096) (Rat.natCast_nonneg (a := P.p))) (Rat.natCast_nonneg (a :=
      P.p))) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.hMw)) (ratSq_nonneg ((P.p : Rat) *
      T2.R.M_β + 1))) hδPos
    have h3 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      64) (Rat.natCast_nonneg (a :=
      P.p))) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg T2.R.M_w)))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) hρMin
    have h4 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      decide : (0 : Rat) ≤
      2097152) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg T2.R.M_w)))
      (ratSq_nonneg ((P.p : Rat) * T2.R.M_β + 1))) (rat_mul_pos hρMin hδSqPos)
    have h5 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
      (by
        have := ratSq_nonneg T2.R.M_w; have := T2.R.hMw; have := T2.R.hMβ;
        grind : 0 ≤ ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β +
        1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos (rat_mul_pos hwMinPos hρMin) hδSqPos)
    have h6 :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 65536 * ((P.p : Rat) + 1))
      (by
        have := T2.R.hMw; have := T2.R.hMβ;
        grind : 0 ≤ T2.R.M_w + T2.R.M_β + 1)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos hwMinPos hρMin)
    have hmul2 : 4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w =
      4096 * (P.p : Rat) * (P.p : Rat) * (u64 * T2.R.M_w) := by grind
    have hmul3 : 64 * (P.p : Rat) * u64 * ratSq T2.R.M_w =
      64 * (P.p : Rat) * (u64 * ratSq T2.R.M_w) := by grind
    have hmul4 : 2097152 * u64 * ratSq T2.R.M_w = 2097152 * (u64 * ratSq T2.R.M_w) := by grind
    rw [hmul2, hmul3, hmul4]; grind
  have hmul1 :=
    Rat.mul_le_mul_of_nonneg_left (by
    grind : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
    eTerm ≤
    T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      T2.E_coord_dual_fp)
    (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF))
  rw [hbp0, hlin0]; grind only


#assert_std3 t2_sgl_inact_sm_step
#assert_std3 t2_sgl_inact_sm_norm_le_gw
#assert_std3 t2_sgl_inact_fused_gap

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglInactMath
