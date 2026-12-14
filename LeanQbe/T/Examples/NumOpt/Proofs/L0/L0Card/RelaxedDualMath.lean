/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.RelaxedSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafDualMathComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.DualLowerCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.RelaxedDualMath`: Pure Support-`K` Dual-Lower Rounding Lemmas (`<= std3`)

Pure rational & binary64 outward-rounding error envelopes (`<= std3`, zero `sorry`, zero C0
stepping) factored out of `RelaxedDualComp.lean` (`dualK_pow2_envelopes`, `dualFitK_ub`,
`lam0_sum_lo_step_K`, `conj_sum_hi_step_K`, `leaf_dual_exit_bound_K`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafDualMathComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedCoordMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure Support-`K` Dual-Lower Outward-Rounding Lemmas (`<= std3`) -/

public theorem dualK_mrHat_le_416 {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β ≤ pow2Z 416 :=
  Rat.le_trans (l0LeafMrHatK_le_card Rg hKp) (l0_card_regime_pow2_bounds Rg hpM).2.2.1

public theorem dualK_pow2_envelopes {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat}
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200) :
    let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
    let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
    let M_v := l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β
    let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
    let cj1 := Rg.M_β * (M_v + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
    let M_cj := (K : Rat) * cj1
    let M_l0 := (K : Rat) * M_lam0
    M_rh ≤ pow2Z 416 ∧ M_df ≤ pow2Z 854 ∧ cj1 ≤ pow2Z 846 ∧ M_cj ≤ pow2Z 860 ∧
    0 ≤ δ_c ∧ δ_c ≤ pow2Z 840 ∧ (K : Rat) * δ_c ≤ pow2Z 854 ∧ M_l0 ≤ pow2Z 214 ∧
    (n : Rat) ≤ pow2Z 20 ∧ (K : Rat) ≤ pow2Z 14 := by
  have hMr416 := dualK_mrHat_le_416 Rg hpM hKp
  have hMrNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hn20 : (n : Rat) ≤ pow2Z 20 := by
    have h20 : pow2Z ((20 : Nat) : Int) = pow2Z 20 := rfl
    rw [← h20, pow2Z_ofNat_eq 20]
    exact Rat.natCast_le_natCast.mpr (by have := Rg.hDims.2.1; unfold bwenMaxDim at this; omega)
  have hK14 : (K : Rat) ≤ pow2Z 14 := by
    have h14 : pow2Z ((14 : Nat) : Int) = pow2Z 14 := rfl
    rw [← h14, pow2Z_ofNat_eq 14]
    exact Rat.natCast_le_natCast.mpr (by unfold l0CardMaxP at hpM; omega)
  have hMvBds := l0CardDualMvK_pow2_bounds Rg hpM hKp
  have hMdf854 : (n : Rat) * (Rg.M_y * l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β +
      ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)) ≤ pow2Z 854 := by
    have h1 := pow2Z_mul_le Rg.hMy hMrNN Rg.hNoOverflow.2.1 hMr416 (c := 616) (by omega)
    have h2 : ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) ≤ pow2Z 832 := by
      unfold ratSq; exact pow2Z_mul_le hMrNN hMrNN hMr416 hMr416 (c := 832) (by omega)
    have h3 := pow2Z_sum_le h1 h2 (k := 832) (c := 834) (by omega) (by omega) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg
      (by have := Rat.mul_nonneg Rg.hMy hMrNN
          have := ratSq_nonneg (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β); grind) hn20 h3 (c := 854)
      (by omega)
  have hcj1_846 : Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β ≤ pow2Z 846 := by
    have h1 := pow2Z_sum_le hMvBds.2.1 Rg.hNoOverflow.2.2.2.1 (k := 644) (c := 645) (by omega)
      (by omega) (by omega)
    have h2 := pow2Z_mul_le Rg.hMβ (by have := hMvBds.1; have := Rg.hMlam; grind)
      Rg.hNoOverflow.2.2.1 h1 (c := 845) (by omega)
    have hsq : ratSq Rg.M_β ≤ pow2Z 400 := by
      unfold ratSq; exact pow2Z_mul_le Rg.hMβ Rg.hMβ Rg.hNoOverflow.2.2.1 Rg.hNoOverflow.2.2.1
        (c := 400) (by omega)
    have h3 := pow2Z_mul_le Rg.hMρ (ratSq_nonneg Rg.M_β) Rg.hNoOverflow.2.2.2.2.1 hsq (c := 600)
      (by omega)
    exact pow2Z_sum_le h2 h3 (k := 845) (c := 846) (by omega) (by omega) (by omega)
  have hcj1NN : 0 ≤ Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β :=
    Rat.add_nonneg (Rat.mul_nonneg Rg.hMβ (Rat.add_nonneg hMvBds.1 Rg.hMlam))
      (Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β))
  have hMcj860 : (K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β) ≤ pow2Z 860 :=
    pow2Z_mul_le Rat.natCast_nonneg hcj1NN hK14 hcj1_846 (c := 860) (by omega)
  have hδcNN : 0 ≤ l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ := by
    unfold l0CardDualConjDeltaK coordConjDeltaGen
    have := Rat.mul_nonneg (by have := Rg.hMβ; grind : 0 ≤ 4 * Rg.M_β) hMvBds.2.2.1
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 128 * u64) hcj1NN
    have :=
      Rat.mul_nonneg (by have := Rg.hMβ; have := Rg.hMρ; grind : 0 ≤ 128 * (Rg.M_β + Rg.M_ρ + 1))
      (Rat.le_of_lt eta64_pos)
    have := pow2Z_pos (-870); grind
  have hδc840 : l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ ≤ pow2Z 840 := by
    unfold l0CardDualConjDeltaK coordConjDeltaGen
    have h4b : 4 * Rg.M_β ≤ pow2Z 202 := by
      have h201 := pow2Z_add_one 200; have h202 := pow2Z_add_one 201
      have := Rg.hNoOverflow.2.2.1; grind
    have h1 := pow2Z_mul_le (by have := Rg.hMβ; grind) hMvBds.2.2.1 h4b hMvBds.2.2.2 (c := 818)
      (by omega)
    have h128u : 128 * u64 ≤ pow2Z (-46) := by
      unfold u64
      have : 128 * pow2Z (-53) = pow2Z (-46) := by
        rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      grind
    have h2 := pow2Z_mul_le (by have := u64_pos; grind) hcj1NN h128u hcj1_846 (c := 800) (by omega)
    have hbr : Rg.M_β + Rg.M_ρ + 1 ≤ pow2Z 202 := by
      have h1' : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h201 := pow2Z_add_one 200; have h202 := pow2Z_add_one 201
      have := Rg.hNoOverflow.2.2.1; have := Rg.hNoOverflow.2.2.2.2.1; grind
    have h128e : 128 * eta64 ≤ pow2Z (-1068) := by
      unfold eta64
      have : 128 * pow2Z (-1075) = pow2Z (-1068) := by
        rw [show (-1068 : Int) = ((7 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      grind
    have h3a : 128 * (Rg.M_β + Rg.M_ρ + 1) * eta64 ≤ pow2Z (-866) := by
      rw [show 128 * (Rg.M_β + Rg.M_ρ + 1) * eta64 = (Rg.M_β + Rg.M_ρ + 1) * (128 * eta64) by grind]
      exact pow2Z_mul_le (by have := Rg.hMβ; have := Rg.hMρ; grind) (by have := eta64_pos; grind)
        hbr h128e (c := -866) (by omega)
    have h3b : 128 * pow2Z (-870) ≤ pow2Z (-863) := by
      have : 128 * pow2Z (-870) = pow2Z (-863) := by
        rw [show (-863 : Int) = ((7 : Nat) : Int) + (-870) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      grind
    have h12 := pow2Z_sum_le h1 h2 (k := 818) (c := 820) (by omega) (by omega) (by omega)
    have h123a := pow2Z_sum_le h12 h3a (k := 820) (c := 822) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h123a h3b (k := 822) (c := 840) (by omega) (by omega) (by omega)
  have hKδ854 := pow2Z_mul_le Rat.natCast_nonneg hδcNN hK14 hδc840 (c := 854) (by omega)
  have hMl0_214 := pow2Z_mul_le Rat.natCast_nonneg hMl0NN hK14 hMl0200 (c := 214) (by omega)
  exact ⟨hMr416, hMdf854, hcj1_846, hMcj860, hδcNN, hδc840, hKδ854, hMl0_214, hn20, hK14⟩

public theorem dualFitK_ub {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {θ : RVec n}
    (hθ : ∀ i : Fin n, (θ i).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    {lo1 hi2 : BitVec 64}
    (hlo1Lo : dot B.y θ - 32 * (n : Rat) * u64 * ((n : Rat) * Rg.M_y *
        l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β) - 32 * (n : Rat) * eta64 ≤ f64ValRat lo1)
    (hlo1Hi : f64ValRat lo1 ≤ dot B.y θ)
    (hhi2Lo : normSq θ ≤ f64ValRat hi2)
    (hhi2Hi : f64ValRat hi2 ≤ normSq θ + 32 * (n : Rat) * u64 *
        ((n : Rat) * ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)) + 32 * (n : Rat) * eta64) :
    let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
    let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
    ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 ∧
    ∀ halfTt : BitVec 64,
      (1 / 2) * f64ValRat hi2 ≤ f64ValRat halfTt →
      f64ValRat halfTt ≤ (1 / 2) * f64ValRat hi2 + 4 * u64 * ((1 / 2) * f64ValRat hi2).abs + 4 *
        eta64 →
      (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 ∧
      ∀ dFit : BitVec 64,
        f64ValRat lo1 - f64ValRat halfTt - 4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs - 4 *
          eta64 ≤
          f64ValRat dFit →
        f64ValRat dFit ≤ f64ValRat lo1 - f64ValRat halfTt →
        f64ValRat dFit ≤ dot B.y θ - (1 / 2) * normSq θ ∧
        dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * M_df -
          80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dFit := by
  intro M_rh M_df
  have hEnv := dualK_pow2_envelopes Rg hpM hKp (M_lam0 := 0) Rat.le_refl
    (Rat.le_of_lt (pow2Z_pos 200))
  have hMdf854 := hEnv.2.1; have hn20 := hEnv.2.2.2.2.2.2.2.2.1
  have hMrNN : 0 ≤ M_rh := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hdotAbs : (dot B.y θ).abs ≤ (n : Rat) * Rg.M_y * M_rh := by
    unfold dot; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
    have h1 := finSum_le (f := fun i : Fin n => (B.y i * θ i).abs)
      (g := fun _ : Fin n => Rg.M_y * M_rh) fun i => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hy i) (hθ i)
    rw [finSum_const] at h1; grind
  have hnsUb : normSq θ ≤ (n : Rat) * ratSq M_rh := by
    unfold normSq; rw [← finSum_const (n := n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := θ i) (b := M_rh)
      (by rw [rat_abs_eq M_rh]; simp only [hMrNN, ↓reduceIte]; exact hθ i)
  have hnsNN : 0 ≤ normSq θ := normSq_nonneg θ
  have h32nu : 32 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h32 : (32 : Rat) = pow2Z 5 := by
      change (32 : Rat) = pow2Z ((5 : Nat) : Int); rw [pow2Z_ofNat_eq 5]; decide
    have h1 : 32 * (n : Rat) ≤ pow2Z 25 := by
      rw [h32]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 5)) Rat.natCast_nonneg Rat.le_refl hn20
        (c := 25) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := n); grind) (Rat.le_of_lt u64_pos)
      h1 (by unfold u64; exact Rat.le_refl) (c := -28) (by omega)
    have hq : pow2Z (-28) ≤ 1 / 4 := by
      have : (1 / 4 : Rat) = pow2Z (-2) := by
        rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
      rw [this]; exact pow2Z_le_of_le (by omega)
    exact Rat.le_trans h2 hq
  have h32ne : 32 * (n : Rat) * eta64 ≤ pow2Z 854 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
    have h2 : 32 * (pow2Z 20 * eta64) = pow2Z (-1050) := by
      unfold eta64
      rw [show (32 : Rat) = pow2Z 5 by
        change (32 : Rat) = pow2Z ((5 : Nat) : Int); rw [pow2Z_ofNat_eq 5]; decide]
      rw [← pow2Z_add, ← pow2Z_add]; rfl
    have h3 := pow2Z_le_of_le (show (-1050 : Int) ≤ 854 by omega); grind
  have hMdfNN : 0 ≤ M_df :=
    Rat.mul_nonneg Rat.natCast_nonneg
      (by have := Rat.mul_nonneg Rg.hMy hMrNN; have := ratSq_nonneg M_rh; grind)
  have hhalfAbsEq : (1 / 2 : Rat).abs = 1 / 2 := by
    rw [rat_abs_eq]; simp only [show (0 : Rat) ≤ 1 / 2 by grind, ↓reduceIte]
  have hhi2Abs : (f64ValRat hi2).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 := by
    have h1 : (n : Rat) * ratSq M_rh ≤ M_df := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg Rg.hMy hMrNN)
      dsimp only [M_df]; grind
    have h2 :=
      Rat.mul_le_mul_of_nonneg_right h32nu (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
        (ratSq_nonneg M_rh))
    rw [rat_abs_le_iff]; grind
  have hhalf950 : ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 := by
    rw [rat_abs_mul, hhalfAbsEq]
    have h856 : 2 * pow2Z 854 ≤ pow2Z 856 := by
      have h1 := pow2Z_add_one 854; have h2 := pow2Z_add_one 855; have := pow2Z_pos 854; grind
    have hle := pow2Z_le_of_le (show (856 : Int) ≤ 950 by omega); grind
  refine ⟨hhalf950, fun halfTt hh1 hh2 => ?_⟩
  have hlo1Abs : (f64ValRat lo1).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 := by
    have h1 : (n : Rat) * Rg.M_y * M_rh ≤ M_df := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_rh); dsimp only [M_df]
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h32nu
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) Rg.hMy) hMrNN)
    rw [rat_abs_le_iff] at hdotAbs ⊢; grind
  have hu4 : 4 * u64 ≤ 1 / 8 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have hneNN : 0 ≤ (n : Rat) * eta64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  have hhalfAbs : (f64ValRat halfTt).abs ≤ 2 * M_df + 32 * (n : Rat) * eta64 + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg ((1 / 2) * f64ValRat hi2))
    rw [rat_abs_mul, hhalfAbsEq] at hm hh2
    have hhi2NN : 0 ≤ f64ValRat hi2 := Rat.le_trans hnsNN hhi2Lo
    rw [rat_abs_eq (f64ValRat hi2), ite_eq_left hhi2NN] at hhi2Abs hm hh2
    have := eta64_pos
    rw [rat_abs_le_iff]; grind
  have hsubAbs : (f64ValRat lo1 - f64ValRat halfTt).abs ≤ 4 * M_df + 64 * (n : Rat) * eta64 + 4 *
    eta64 := by
    have ht := rat_abs_add_le (f64ValRat lo1) (-f64ValRat halfTt)
    rw [rat_abs_neg, show f64ValRat lo1 + -f64ValRat halfTt = f64ValRat lo1 -
      f64ValRat halfTt by grind] at ht
    grind
  have hsub950 : (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 := by
    have h858 : 8 * pow2Z 854 ≤ pow2Z 858 := by
      have h1 := pow2Z_add_one 854; have h2 := pow2Z_add_one 855; have h3 := pow2Z_add_one 856
      have h4 := pow2Z_add_one 857; have := pow2Z_pos 854; grind
    have h4e : 4 * eta64 ≤ pow2Z 854 := by
      have := eta64_le_pow2Z; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 850 by omega)
      have := pow2Z_add_one 850; have := pow2Z_add_one 851; have := pow2Z_add_one 852
      have := pow2Z_add_one 853; have := pow2Z_pos 850; grind
    have hle := pow2Z_le_of_le (show (858 : Int) ≤ 950 by omega); grind
  refine ⟨hsub950, fun dFit hd1 hd2 => ⟨by grind, ?_⟩⟩
  have h4uh := Rat.mul_le_mul_of_nonneg_left hhi2Abs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4us := Rat.mul_le_mul_of_nonneg_left hsubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h1n : (n : Rat) * Rg.M_y * M_rh ≤ M_df := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_rh); dsimp only [M_df]
    grind
  have h2n : (n : Rat) * ratSq M_rh ≤ M_df := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg Rg.hMy hMrNN)
    dsimp only [M_df]; grind
  have hnuNN : 0 ≤ (n : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  have hm1 := Rat.mul_le_mul_of_nonneg_left h1n (by grind : 0 ≤ 32 * (n : Rat) * u64)
  have hm2 := Rat.mul_le_mul_of_nonneg_left h2n (by grind : 0 ≤ 16 * (n : Rat) * u64)
  have hne4u : 4 * u64 * (64 * (n : Rat) * eta64 + 4 * eta64) ≤ 8 * (n : Rat) * eta64 + eta64 := by
    have := Rat.mul_le_mul_of_nonneg_right hu4
      (by have := eta64_pos; grind : 0 ≤ 64 * (n : Rat) * eta64 + 4 * eta64)
    have := eta64_pos; grind
  have hne4h : 4 * u64 * ((1 / 2) * (32 * (n : Rat) * eta64)) ≤ 2 * (n : Rat) * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_right hu4
      (by grind : 0 ≤ (1 / 2) * (32 * (n : Rat) * eta64))
    grind
  have habsH : ((1 / 2) * f64ValRat hi2).abs = (1 / 2) * (f64ValRat hi2).abs := by
    rw [rat_abs_mul, hhalfAbsEq]
  rw [habsH] at hh2
  have hnu := Rat.mul_nonneg hnuNN hMdfNN
  have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfNN
  have he := eta64_pos
  grind

public theorem lam0_sum_lo_step_K {p K c j : Nat} {M_lam0 : Rat} {f : Fin p → Rat}
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) (hcLt : c < K) (hj : j < p)
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    (hfNN : ∀ k : Fin p, 0 ≤ f k) (hfUb : rangeSum 0 j f ≤ (c : Rat) * M_lam0)
    (hfJ : f ⟨j, hj⟩ ≤ M_lam0) {flLo lW : BitVec 64}
    (hlV : f64ValRat lW = f ⟨j, hj⟩)
    (hFlHi : f64ValRat flLo ≤ rangeSum 0 j f)
    (hFlLo : rangeSum 0 j f - (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
      f64ValRat flLo) :
    (f64ValRat flLo + f64ValRat lW).abs ≤ pow2Z 950 ∧
    ∀ flN : BitVec 64,
      f64ValRat flLo + f64ValRat lW - 4 * u64 * (f64ValRat flLo + f64ValRat lW).abs - 4 * eta64 ≤
        f64ValRat flN →
      f64ValRat flN ≤ f64ValRat flLo + f64ValRat lW →
      f64ValRat flN ≤ rangeSum 0 (j + 1) f ∧
      rangeSum 0 (j + 1) f - ((c + 1 : Nat) : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
        f64ValRat flN := by
  have hK14 : (K : Rat) ≤ pow2Z 14 := by
    have h14 : pow2Z ((14 : Nat) : Int) = pow2Z 14 := rfl
    rw [← h14, pow2Z_ofNat_eq 14]
    exact Rat.natCast_le_natCast.mpr (by unfold l0CardMaxP at hpM; omega)
  have h6Ku : 6 * (K : Rat) * u64 ≤ 1 / 2 := by
    have h8 : (8 : Rat) = pow2Z 3 := by
      change (8 : Rat) = pow2Z ((3 : Nat) : Int); rw [pow2Z_ofNat_eq 3]; decide
    have h1 : 8 * (K : Rat) ≤ pow2Z 17 := by
      rw [h8]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 3)) Rat.natCast_nonneg Rat.le_refl hK14
        (c := 17) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt u64_pos)
      h1 (by unfold u64; exact Rat.le_refl) (c := -36) (by omega)
    have h3 : pow2Z (-36) ≤ 1 / 2 := by
      have : (1 / 2 : Rat) = pow2Z (-1) := by
        rw [show (-1 : Int) = -(1 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 1]; grind
      rw [this]; exact pow2Z_le_of_le (by omega)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt u64_pos); grind
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hc1LeK : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hMl0NN' : 0 ≤ (K : Rat) * M_lam0 := Rat.mul_nonneg Rat.natCast_nonneg hMl0NN
  have hSumNN : 0 ≤ rangeSum 0 j f := finSum_nonneg fun k => by
    split; exact hfNN k; exact Rat.le_refl
  have hErrLe : (c : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤
      (1 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcLeK
      (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0NN'; have := eta64_pos; grind :
        0 ≤ 6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64)
    have h2 := Rat.mul_le_mul_of_nonneg_right h6Ku hMl0NN'
    grind
  have hStep : rangeSum 0 (j + 1) f = rangeSum 0 j f + f ⟨j, hj⟩ :=
    rangeSum_step (Nat.zero_le j) hj f
  have hNextUb : rangeSum 0 (j + 1) f ≤ (K : Rat) * M_lam0 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hc1LeK hMl0NN
    rw [Rat.natCast_add] at h1; rw [hStep]; grind
  have hAbs : (f64ValRat flLo + f64ValRat lW).abs ≤
      (3 / 2) * ((K : Rat) * M_lam0) + 8 * (K : Rat) * eta64 := by
    have hfjNN := hfNN ⟨j, hj⟩
    rw [hlV, rat_abs_le_iff]; grind
  have h950 : (f64ValRat flLo + f64ValRat lW).abs ≤ pow2Z 950 := by
    have hM214 := pow2Z_mul_le Rat.natCast_nonneg hMl0NN hK14 hMl0200 (c := 214) (by omega)
    have h8Ke : 8 * (K : Rat) * eta64 ≤ pow2Z 214 := by
      have h8 : (8 : Rat) = pow2Z 3 := by
        change (8 : Rat) = pow2Z ((3 : Nat) : Int); rw [pow2Z_ofNat_eq 3]; decide
      have h1 : 8 * (K : Rat) ≤ pow2Z 17 := by
        rw [h8]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 3)) Rat.natCast_nonneg Rat.le_refl hK14
          (c := 17) (by omega)
      have h2 :=
        pow2Z_mul_le (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt eta64_pos)
        h1 eta64_le_pow2Z (c := -1058) (by omega)
      exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    have h216 : 3 * pow2Z 214 ≤ pow2Z 216 := by
      have h1 := pow2Z_add_one 214; have h2 := pow2Z_add_one 215; have := pow2Z_pos 214; grind
    have hle := pow2Z_le_of_le (show (216 : Int) ≤ 950 by omega); grind
  refine ⟨h950, fun flN hge hle => ⟨by rw [hStep, hlV] at *; grind, ?_⟩⟩
  have h4uAbs := Rat.mul_le_mul_of_nonneg_left hAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4u8Ke : 4 * u64 * (8 * (K : Rat) * eta64) ≤ 4 * eta64 := by
    have h32Ku : 32 * (K : Rat) * u64 ≤ 4 := by grind
    have := Rat.mul_le_mul_of_nonneg_right h32Ku (Rat.le_of_lt eta64_pos); grind
  rw [hStep, Rat.natCast_add]; rw [hlV] at hge; grind

public theorem conj_sum_hi_step_K {n p K c j : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) (hcLt : c < K) (hj : j < p)
    {f : Fin p → Rat}
    (hfb : ∀ k : Fin p, (f k).abs ≤
      Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β)
    (hsumAbs : (rangeSum 0 j f).abs ≤
      (c : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
        Rg.M_ρ * ratSq Rg.M_β))
    {cjHi cjW : BitVec 64}
    (hcjLo : rangeSum 0 j f ≤ f64ValRat cjHi)
    (hcjHi : f64ValRat cjHi ≤ rangeSum 0 j f + (c : Rat) *
      ((3 / 2) * l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ +
        16 * u64 * ((K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
          Rg.M_ρ * ratSq Rg.M_β)) + 16 * eta64))
    (hwLo : f ⟨j, hj⟩ ≤ f64ValRat cjW)
    (hwHi : f64ValRat cjW ≤ f ⟨j, hj⟩ +
      l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ) :
    let cj1 := Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
    let M_cj := (K : Rat) * cj1
    let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
    (f64ValRat cjHi + f64ValRat cjW).abs ≤ pow2Z 950 ∧
    ∀ cjN : BitVec 64,
      f64ValRat cjHi + f64ValRat cjW ≤ f64ValRat cjN →
      f64ValRat cjN ≤ f64ValRat cjHi + f64ValRat cjW +
        4 * u64 * (f64ValRat cjHi + f64ValRat cjW).abs + 4 * eta64 →
      rangeSum 0 (j + 1) f ≤ f64ValRat cjN ∧
      f64ValRat cjN ≤ rangeSum 0 (j + 1) f +
        ((c + 1 : Nat) : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) := by
  intro cj1 M_cj δ_c
  have hEnv := dualK_pow2_envelopes Rg hpM hKp (M_lam0 := 0) Rat.le_refl
    (Rat.le_of_lt (pow2Z_pos 200))
  have hMcj860 := hEnv.2.2.2.1; have hδcNN := hEnv.2.2.2.2.1; have hδc840 := hEnv.2.2.2.2.2.1
  have hKδ854 := hEnv.2.2.2.2.2.2.1; have hK14 := hEnv.2.2.2.2.2.2.2.2.2
  have hcj1NN : 0 ≤ cj1 := Rat.le_trans (rat_abs_nonneg _) (hfb ⟨j, hj⟩)
  have hMcjNN : 0 ≤ M_cj := Rat.mul_nonneg Rat.natCast_nonneg hcj1NN
  have hKu : (K : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hK14 (by unfold u64; exact Rat.le_refl)
      (c := -39) (by omega)
  have h16Ku : 16 * (K : Rat) * u64 ≤ 1 := by
    have h1 : 16 * pow2Z (-39) = pow2Z (-35) := by
      rw [show (-35 : Int) = ((4 : Nat) : Int) + (-39) by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have h2 := pow2Z_le_of_le (show (-35 : Int) ≤ 0 by omega); rw [pow2Z_zero] at h2; grind
  have hcLeK : (c : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hc1LeK : ((c + 1 : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hStep : rangeSum 0 (j + 1) f = rangeSum 0 j f + f ⟨j, hj⟩ :=
    rangeSum_step (Nat.zero_le j) hj f
  have hNextAbs : (rangeSum 0 (j + 1) f).abs ≤ M_cj := by
    have ht := rat_abs_add_le (rangeSum 0 j f) (f ⟨j, hj⟩)
    rw [← hStep] at ht
    have h1 := Rat.mul_le_mul_of_nonneg_right hc1LeK hcj1NN; rw [Rat.natCast_add] at h1
    have := hfb ⟨j, hj⟩; dsimp only [M_cj]; grind
  have hErrNN : 0 ≤ (3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64 := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMcjNN; have := eta64_pos; grind
  have hErrK : (c : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) ≤
      (3 / 2) * ((K : Rat) * δ_c) + M_cj + 16 * (K : Rat) * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hcLeK hErrNN
    have h2 := Rat.mul_le_mul_of_nonneg_right h16Ku hMcjNN; grind
  have hAbs : (f64ValRat cjHi + f64ValRat cjW).abs ≤
      2 * M_cj + ((3 / 2) * (K : Rat) + 1) * δ_c + 16 * (K : Rat) * eta64 := by
    rw [rat_abs_le_iff] at hNextAbs ⊢; rw [hStep] at hNextAbs; grind
  have h950 : (f64ValRat cjHi + f64ValRat cjW).abs ≤ pow2Z 950 := by
    have h16Ke : 16 * (K : Rat) * eta64 ≤ pow2Z 854 := by
      have h16 : (16 : Rat) = pow2Z 4 := by
        change (16 : Rat) = pow2Z ((4 : Nat) : Int); rw [pow2Z_ofNat_eq 4]; decide
      have h1 : 16 * (K : Rat) ≤ pow2Z 18 := by
        rw [h16]
        exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 4)) Rat.natCast_nonneg Rat.le_refl hK14
          (c := 18) (by omega)
      have h2 :=
        pow2Z_mul_le (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt eta64_pos)
        h1 eta64_le_pow2Z (c := -1057) (by omega)
      exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
    have h854 : pow2Z 854 ≤ pow2Z 860 := pow2Z_le_of_le (by omega)
    have h840 : pow2Z 840 ≤ pow2Z 860 := pow2Z_le_of_le (by omega)
    have h863 : 8 * pow2Z 860 ≤ pow2Z 863 := by
      have h1 := pow2Z_add_one 860; have h2 := pow2Z_add_one 861; have h3 := pow2Z_add_one 862
      have := pow2Z_pos 860; grind
    have hle := pow2Z_le_of_le (show (863 : Int) ≤ 950 by omega); grind
  refine ⟨h950, fun cjN hge hle => ⟨by rw [hStep]; grind, ?_⟩⟩
  have h4uAbs := Rat.mul_le_mul_of_nonneg_left hAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uδ : 4 * u64 * (((3 / 2) * (K : Rat) + 1) * δ_c) ≤ (1 / 2) * δ_c := by
    have h1 : 4 * u64 * ((3 / 2) * (K : Rat) + 1) ≤ 1 / 2 := by
      have hu4 : 4 * u64 ≤ 1 / 8 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      grind
    have := Rat.mul_le_mul_of_nonneg_right h1 hδcNN; grind
  have h4uKe : 4 * u64 * (16 * (K : Rat) * eta64) ≤ 12 * eta64 := by
    have :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 64 * (K : Rat) * u64 ≤ 4) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMcjNN
  rw [hStep, Rat.natCast_add]; grind

public theorem leaf_dual_exit_bound_K {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKp : K ≤ p) {M_lam0 : Rat}
    (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {θ : RVec n} {flSum cjSum : Rat} {dualFitLo flLo cjHi rMuHi : BitVec 64}
    (hθ : ∀ i : Fin n, (θ i).abs ≤ l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β)
    (hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ -
      80 * ((n : Rat) + 1) * u64 * ((n : Rat) * (Rg.M_y * l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β +
        ratSq (l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β))) - 80 * ((n : Rat) + 1) * eta64 ≤
      f64ValRat dualFitLo)
    (hflNN : 0 ≤ flSum) (hflUb : flSum ≤ (K : Rat) * M_lam0)
    (hflHi : f64ValRat flLo ≤ flSum)
    (hflLo : flSum - (K : Rat) * (6 * u64 * ((K : Rat) * M_lam0) + 8 * eta64) ≤ f64ValRat flLo)
    (hcjAbs : cjSum.abs ≤ (K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β +
      Rg.M_lam) +
      Rg.M_ρ * ratSq Rg.M_β))
    (hcjLo : cjSum ≤ f64ValRat cjHi)
    (hcjHi : f64ValRat cjHi ≤ cjSum + (K : Rat) *
      ((3 / 2) * l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ +
        16 * u64 * ((K : Rat) * (Rg.M_β * (l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β + Rg.M_lam) +
          Rg.M_ρ * ratSq Rg.M_β)) + 16 * eta64))
    (hrmu0 : 0 ≤ f64ValRat rMuHi) (hrmu4e : f64ValRat rMuHi ≤ 4 * eta64) :
    (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 ∧
    (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 ∧
    ∀ subHi baseLo : BitVec 64,
      f64ValRat cjHi + f64ValRat rMuHi ≤ f64ValRat subHi →
      f64ValRat subHi ≤ f64ValRat cjHi + f64ValRat rMuHi +
        4 * u64 * (f64ValRat cjHi + f64ValRat rMuHi).abs + 4 * eta64 →
      f64ValRat dualFitLo + f64ValRat flLo -
        4 * u64 * (f64ValRat dualFitLo + f64ValRat flLo).abs - 4 * eta64 ≤ f64ValRat baseLo →
      f64ValRat baseLo ≤ f64ValRat dualFitLo + f64ValRat flLo →
      (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat baseLo - f64ValRat subHi -
          4 * u64 * (f64ValRat baseLo - f64ValRat subHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat baseLo - f64ValRat subHi →
        (f64ValRat dLo).abs ≤ pow2Z 900 ∧
        (dot B.y θ - (1 / 2) * normSq θ + flSum - cjSum) -
          l0CardDualFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ≤ f64ValRat dLo := by
  let M_rh := l0LeafMrHatK K Rg.M_y Rg.M_X Rg.M_β
  let M_df := (n : Rat) * (Rg.M_y * M_rh + ratSq M_rh)
  let M_v := l0CardDualMvK n K Rg.M_X Rg.M_y Rg.M_β
  let δ_c := l0CardDualConjDeltaK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ
  let cj1 := Rg.M_β * (M_v + Rg.M_lam) + Rg.M_ρ * ratSq Rg.M_β
  let M_cj := (K : Rat) * cj1
  let M_l0 := (K : Rat) * M_lam0
  let E_df := 128 * ((n : Rat) + 1) * u64 * M_df + 128 * ((n : Rat) + 1) * eta64
  let E_l0 := (K : Rat) * (8 * u64 * M_l0 + 8 * eta64)
  let E_cj := 2 * (K : Rat) * δ_c + 64 * ((K : Rat) + 1) * u64 * M_cj + 64 * ((K : Rat) + 1) * eta64
  let M_base := M_df + E_df + M_l0 + E_l0
  have hEnv := dualK_pow2_envelopes Rg hpM hKp hMl0NN hMl0200
  have hMdf854 : M_df ≤ pow2Z 854 := hEnv.2.1
  have hMcj860 : M_cj ≤ pow2Z 860 := hEnv.2.2.2.1
  have hδcNN : 0 ≤ δ_c := hEnv.2.2.2.2.1
  have hKδ854 : (K : Rat) * δ_c ≤ pow2Z 854 := hEnv.2.2.2.2.2.2.1
  have hMl0_214 : M_l0 ≤ pow2Z 214 := hEnv.2.2.2.2.2.2.2.1
  have hn20 := hEnv.2.2.2.2.2.2.2.2.1; have hK14 := hEnv.2.2.2.2.2.2.2.2.2
  have hMrNN := l0LeafMrHatK_nonneg K Rg.hMy Rg.hMX Rg.hMβ
  have hMdfNN : 0 ≤ M_df :=
    Rat.mul_nonneg Rat.natCast_nonneg
      (by have := Rat.mul_nonneg Rg.hMy hMrNN; have := ratSq_nonneg M_rh; grind)
  have hMcjNN : 0 ≤ M_cj := Rat.le_trans (rat_abs_nonneg _) hcjAbs
  have hMl0NN' : 0 ≤ M_l0 := Rat.mul_nonneg Rat.natCast_nonneg hMl0NN
  have hu4 : 4 * u64 ≤ 1 / 8 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h16Ku : 16 * (K : Rat) * u64 ≤ 1 := by
    have hKu := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hK14
      (by unfold u64; exact Rat.le_refl) (c := -39) (by omega)
    have h1 : 16 * pow2Z (-39) = pow2Z (-35) := by
      rw [show (-35 : Int) = ((4 : Nat) : Int) + (-39) by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have h2 := pow2Z_le_of_le (show (-35 : Int) ≤ 0 by omega); rw [pow2Z_zero] at h2; grind
  have h128nu : 128 * ((n : Rat) + 1) * u64 ≤ 1 := by
    have hn1 : (n : Rat) + 1 ≤ pow2Z 21 := by
      have h1' : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 20; grind
    have h128 : (128 : Rat) = pow2Z 7 := by
      change (128 : Rat) = pow2Z ((7 : Nat) : Int); rw [pow2Z_ofNat_eq 7]; decide
    have h1 : 128 * ((n : Rat) + 1) ≤ pow2Z 28 := by
      rw [h128]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 7))
        (by have := Rat.natCast_nonneg (a := n); grind) Rat.le_refl hn1 (c := 28) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := n); grind) (Rat.le_of_lt u64_pos)
      h1 (by unfold u64; exact Rat.le_refl) (c := -25) (by omega)
    exact Rat.le_trans h2 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have h64Ku : 64 * ((K : Rat) + 1) * u64 ≤ 1 := by
    have hk1 : (K : Rat) + 1 ≤ pow2Z 15 := by
      have h1' : (1 : Rat) ≤ pow2Z 14 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 14; grind
    have h64 : (64 : Rat) = pow2Z 6 := by
      change (64 : Rat) = pow2Z ((6 : Nat) : Int); rw [pow2Z_ofNat_eq 6]; decide
    have h1 : 64 * ((K : Rat) + 1) ≤ pow2Z 21 := by
      rw [h64]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 6))
        (by have := Rat.natCast_nonneg (a := K); grind) Rat.le_refl hk1 (c := 21) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt u64_pos)
      h1 (by unfold u64; exact Rat.le_refl) (c := -32) (by omega)
    exact Rat.le_trans h2 (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega))
  have hfitAbs : (dot B.y θ - (1 / 2) * normSq θ).abs ≤ M_df := by
    have hdotA : (dot B.y θ).abs ≤ (n : Rat) * Rg.M_y * M_rh := by
      unfold dot; refine Rat.le_trans (finSum_abs_le_l1 _) ?_; unfold l1Norm
      have h1 := finSum_le (f := fun i : Fin n => (B.y i * θ i).abs)
        (g := fun _ : Fin n => Rg.M_y * M_rh) fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hy i) (hθ i)
      rw [finSum_const] at h1; grind
    have hnsUb : normSq θ ≤ (n : Rat) * ratSq M_rh := by
      have hMrNN' : 0 ≤ M_rh := hMrNN
      unfold normSq; rw [← finSum_const (n := n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (a := θ i) (b := M_rh)
        (by rw [rat_abs_eq M_rh]; simp only [hMrNN', ↓reduceIte]; exact hθ i)
    have hnsNN := normSq_nonneg θ
    rw [rat_abs_le_iff] at hdotA ⊢; dsimp only [M_df]; grind
  have hEdfNN : 0 ≤ E_df := by
    dsimp only [E_df]
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 128 *
        ((n : Rat) + 1)) (Rat.le_of_lt u64_pos)) hMdfNN
    have :=
      Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 128 * ((n : Rat) +
        1)) (Rat.le_of_lt eta64_pos); grind
  have hEl0NN : 0 ≤ E_l0 := by
    dsimp only [E_l0]
    exact Rat.mul_nonneg Rat.natCast_nonneg (by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMl0NN'; have := eta64_pos; grind)
  have hEcjNN : 0 ≤ E_cj := by
    dsimp only [E_cj]
    have := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 2 * (K : Rat)) hδcNN
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 64 *
        ((K : Rat) + 1)) (Rat.le_of_lt u64_pos)) hMcjNN
    have :=
      Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := K); grind : 0 ≤ 64 * ((K : Rat) +
        1)) (Rat.le_of_lt eta64_pos); grind
  have hMbaseNN : 0 ≤ M_base := by dsimp only [M_base]; grind
  have hdfErrLe : 80 * ((n : Rat) + 1) * u64 * M_df + 80 * ((n : Rat) + 1) * eta64 ≤ E_df := by
    dsimp only [E_df]
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤
        (n : Rat) + 1) (Rat.le_of_lt u64_pos)) hMdfNN
    have :=
      Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ (n : Rat) +
        1) (Rat.le_of_lt eta64_pos); grind
  have hbaseInAbs : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ M_base := by
    have hdfA : (f64ValRat dualFitLo).abs ≤ M_df + E_df := by
      rw [rat_abs_le_iff] at hfitAbs ⊢; grind
    have hflErrLe : (K : Rat) * (6 * u64 * M_l0 + 8 * eta64) ≤ E_l0 := by
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt u64_pos)) hMl0NN'
      dsimp only [E_l0]; grind
    have hflA : (f64ValRat flLo).abs ≤ M_l0 + E_l0 := by
      rw [rat_abs_le_iff]; grind
    have ht := rat_abs_add_le (f64ValRat dualFitLo) (f64ValRat flLo)
    dsimp only [M_base]; grind
  have hcjInAbs : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤
      M_cj + (3 / 2) * ((K : Rat) * δ_c) + 16 * (K : Rat) * u64 * M_cj + 16 * (K : Rat) * eta64 +
        4 * eta64 := by
    have h1 : 0 ≤ (K : Rat) * ((3 / 2) * δ_c + 16 * u64 * M_cj + 16 * eta64) :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMcjNN; have := eta64_pos; grind)
    rw [rat_abs_le_iff] at hcjAbs ⊢; grind
  have hne854 : 128 * ((n : Rat) + 1) * eta64 ≤ pow2Z 854 := by
    have hn1 : (n : Rat) + 1 ≤ pow2Z 21 := by
      have h1' : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 20; grind
    have h128 : (128 : Rat) = pow2Z 7 := by
      change (128 : Rat) = pow2Z ((7 : Nat) : Int); rw [pow2Z_ofNat_eq 7]; decide
    have h1 : 128 * ((n : Rat) + 1) ≤ pow2Z 28 := by
      rw [h128]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 7))
        (by have := Rat.natCast_nonneg (a := n); grind) Rat.le_refl hn1 (c := 28) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := n); grind) (Rat.le_of_lt eta64_pos)
      h1 eta64_le_pow2Z (c := -1047) (by omega)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hke854 : 64 * ((K : Rat) + 1) * eta64 ≤ pow2Z 854 := by
    have hk1 : (K : Rat) + 1 ≤ pow2Z 15 := by
      have h1' : (1 : Rat) ≤ pow2Z 14 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 14; grind
    have h64 : (64 : Rat) = pow2Z 6 := by
      change (64 : Rat) = pow2Z ((6 : Nat) : Int); rw [pow2Z_ofNat_eq 6]; decide
    have h1 : 64 * ((K : Rat) + 1) ≤ pow2Z 21 := by
      rw [h64]; exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 6))
        (by have := Rat.natCast_nonneg (a := K); grind) Rat.le_refl hk1 (c := 21) (by omega)
    have h2 := pow2Z_mul_le (by have := Rat.natCast_nonneg (a := K); grind) (Rat.le_of_lt eta64_pos)
      h1 eta64_le_pow2Z (c := -1054) (by omega)
    exact Rat.le_trans h2 (pow2Z_le_of_le (by omega))
  have hEdf856 : E_df ≤ pow2Z 856 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right h128nu hMdfNN
    have h2 : 2 * pow2Z 854 ≤ pow2Z 856 := by
      have := pow2Z_add_one 854; have := pow2Z_add_one 855; have := pow2Z_pos 854; grind
    dsimp only [E_df]; grind
  have hEl0856 : E_l0 ≤ pow2Z 856 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (by grind : 8 * (K : Rat) * u64 ≤ 1) hMl0NN'
    have h214 : pow2Z 214 ≤ pow2Z 854 := pow2Z_le_of_le (by omega)
    have h2 : 2 * pow2Z 854 ≤ pow2Z 856 := by
      have := pow2Z_add_one 854; have := pow2Z_add_one 855; have := pow2Z_pos 854; grind
    have hke := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
    have he := eta64_pos; dsimp only [E_l0]; grind
  have hMbase860 : M_base ≤ pow2Z 860 := by
    have h854 : pow2Z 854 ≤ pow2Z 856 := pow2Z_le_of_le (by omega)
    have h214 : pow2Z 214 ≤ pow2Z 856 := pow2Z_le_of_le (by omega)
    have h4 : 4 * pow2Z 856 ≤ pow2Z 860 := by
      have := pow2Z_add_one 856; have := pow2Z_add_one 857; have := pow2Z_add_one 858
      have := pow2Z_add_one 859; have := pow2Z_pos 856; grind
    dsimp only [M_base]; grind
  have hEcj863 : E_cj ≤ pow2Z 863 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right h64Ku hMcjNN
    have h854 : pow2Z 854 ≤ pow2Z 860 := pow2Z_le_of_le (by omega)
    have h4 : 4 * pow2Z 860 ≤ pow2Z 863 := by
      have := pow2Z_add_one 860; have := pow2Z_add_one 861; have := pow2Z_add_one 862
      have := pow2Z_pos 860; grind
    dsimp only [E_cj]; grind
  have hcj950 : (f64ValRat cjHi + f64ValRat rMuHi).abs ≤ pow2Z 950 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right h16Ku hMcjNN
    have h854 : pow2Z 854 ≤ pow2Z 860 := pow2Z_le_of_le (by omega)
    have h863 : 8 * pow2Z 860 ≤ pow2Z 863 := by
      have := pow2Z_add_one 860; have := pow2Z_add_one 861; have := pow2Z_add_one 862
      have := pow2Z_pos 860; grind
    have hle := pow2Z_le_of_le (show (863 : Int) ≤ 950 by omega)
    have hke := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
    have he := eta64_pos; grind
  have hbase950 : (f64ValRat dualFitLo + f64ValRat flLo).abs ≤ pow2Z 950 :=
    Rat.le_trans hbaseInAbs (Rat.le_trans hMbase860 (pow2Z_le_of_le (by omega)))
  refine ⟨hcj950, hbase950, fun subHi baseLo hsubGe hsubLe hbaseGe hbaseLe => ?_⟩
  have hsubUb : f64ValRat subHi ≤ cjSum + E_cj := by
    have hm4 := Rat.mul_le_mul_of_nonneg_left hcjInAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hδcNN; grind : 0 ≤ (3 / 2) *
        ((K : Rat) * δ_c))
    have h2 : 4 * u64 * (16 * (K : Rat) * u64 * M_cj) ≤ 8 * u64 * M_cj := by
      have h2a := Rat.mul_le_mul_of_nonneg_left h16Ku (by have := u64_pos; grind : 0 ≤ 4 * u64)
      have :=
        Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : 4 * u64 * (16 * (K : Rat) *
          u64) ≤ 8 * u64) hMcjNN
      grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hu4
      (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
          have := eta64_pos; grind :
        0 ≤ 16 * (K : Rat) * eta64 + 4 * eta64)
    have hKuM :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt u64_pos)) hMcjNN
    have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMcjNN
    have hKd := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) hδcNN
    have hKe := Rat.mul_nonneg (Rat.natCast_nonneg (a := K)) (Rat.le_of_lt eta64_pos)
    have he := eta64_pos
    dsimp only [E_cj]; grind
  have hsubAbs : (f64ValRat subHi).abs ≤ M_cj + E_cj := by
    rw [rat_abs_le_iff] at hcjAbs ⊢; grind
  have hbaseAbs : (f64ValRat baseLo).abs ≤ M_base + 4 * u64 * M_base + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hbaseInAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    rw [rat_abs_le_iff] at hbaseInAbs ⊢; grind
  have hdiffAbs : (f64ValRat baseLo - f64ValRat subHi).abs ≤
      M_base + M_cj + E_cj + 4 * u64 * M_base + 4 * eta64 := by
    have ht := rat_abs_add_le (f64ValRat baseLo) (-f64ValRat subHi)
    rw [rat_abs_neg, show f64ValRat baseLo + -f64ValRat subHi = f64ValRat baseLo -
      f64ValRat subHi by grind] at ht
    grind
  have hdiff950 : (f64ValRat baseLo - f64ValRat subHi).abs ≤ pow2Z 950 := by
    have h4uM := Rat.mul_le_mul_of_nonneg_right hu4 hMbaseNN
    have h4e : 4 * eta64 ≤ pow2Z 860 := by
      have := eta64_le_pow2Z; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 858 by omega)
      have := pow2Z_add_one 858; have := pow2Z_add_one 859; have := pow2Z_pos 858; grind
    have h860 : pow2Z 860 ≤ pow2Z 863 := pow2Z_le_of_le (by omega)
    have h866 : 8 * pow2Z 863 ≤ pow2Z 866 := by
      have := pow2Z_add_one 863; have := pow2Z_add_one 864; have := pow2Z_add_one 865
      have := pow2Z_pos 863; grind
    have hle := pow2Z_le_of_le (show (866 : Int) ≤ 950 by omega); grind
  refine ⟨hdiff950, fun dLo hdGe hdLe => ⟨?_, ?_⟩⟩
  · have h4uD :=
      Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg (f64ValRat baseLo - f64ValRat subHi))
    have h4uM := Rat.mul_le_mul_of_nonneg_right hu4 hMbaseNN
    have h4e : 4 * eta64 ≤ pow2Z 863 := by
      have := eta64_le_pow2Z; have := pow2Z_le_of_le (show (-1075 : Int) ≤ 860 by omega)
      have := pow2Z_add_one 860; have := pow2Z_add_one 861; have := pow2Z_add_one 862
      have := pow2Z_pos 860; grind
    have h860 : pow2Z 860 ≤ pow2Z 863 := pow2Z_le_of_le (by omega)
    have h867 : 16 * pow2Z 863 ≤ pow2Z 867 := by
      have := pow2Z_add_one 863; have := pow2Z_add_one 864; have := pow2Z_add_one 865
      have := pow2Z_add_one 866; have := pow2Z_pos 863; grind
    have hle := pow2Z_le_of_le (show (867 : Int) ≤ 900 by omega)
    have hdiffLe : (f64ValRat baseLo - f64ValRat subHi).abs ≤ 8 * pow2Z 863 := by
      have := pow2Z_pos 863; grind
    rw [rat_abs_le_iff] at hdiffLe ⊢; have := pow2Z_pos 863; grind
  · have h4uBase :=
      Rat.mul_le_mul_of_nonneg_left hbaseInAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h4uDiff := Rat.mul_le_mul_of_nonneg_left hdiffAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h2uL0 : 2 * u64 * M_l0 ≤ 2 * (K : Rat) * u64 * M_l0 := by
      cases K with
      | zero => dsimp only [M_l0]; grind
      | succ k' =>
        have h1 : (1 : Rat) ≤ ((k' + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_pos k')
        have := Rat.mul_le_mul_of_nonneg_right h1
          (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 * u64) hMl0NN'); grind
    have hSlack : 4 * u64 * (4 * u64 * M_base + 4 * eta64) ≤
        48 * ((n : Rat) + 1) * u64 * M_df + 48 * ((n : Rat) + 1) * eta64 +
          2 * (K : Rat) * u64 * M_l0 := by
      have h1 : E_df ≤ M_df + 128 * ((n : Rat) + 1) * eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right h128nu hMdfNN; dsimp only [E_df]; grind
      have h2 : E_l0 ≤ M_l0 + 8 * (K : Rat) * eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right (by grind : 8 * (K : Rat) * u64 ≤ 1) hMl0NN'
        dsimp only [E_l0]; grind
      have hMB : M_base ≤ 2 * M_df + 2 * M_l0 + 128 * ((n : Rat) + 1) * eta64 + 8 * (K : Rat) *
        eta64 := by
        dsimp only [M_base]; grind
      have h4uNN : 0 ≤ 4 * u64 := by have := u64_pos; grind
      have h4u2 : 4 * u64 * (4 * u64) ≤ u64 := by
        have := Rat.mul_le_mul_of_nonneg_right hu4 h4uNN; have := u64_pos; grind
      have hmA := Rat.mul_le_mul_of_nonneg_left hMB (Rat.mul_nonneg h4uNN h4uNN)
      have hm1 := Rat.mul_le_mul_of_nonneg_right h4u2 (by grind : 0 ≤ 2 * M_df + 2 * M_l0)
      have hne1 : 4 * u64 * (4 * u64 * (128 * ((n : Rat) + 1) * eta64)) ≤ 2 * ((n : Rat) + 1) *
        eta64 := by
        have hn1eNN : 0 ≤ ((n : Rat) + 1) * eta64 :=
          Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind) (Rat.le_of_lt eta64_pos)
        have h16 :=
          Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 128 * ((n : Rat) + 1) * eta64)
        have h16b := Rat.mul_le_mul_of_nonneg_left h16 h4uNN
        have h2' := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 16 * ((n : Rat) + 1) * eta64)
        grind
      have hne2 : 4 * u64 * (4 * u64 * (8 * (K : Rat) * eta64)) ≤ eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right (by grind : 16 * (K : Rat) * u64 ≤ 1)
          (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos))
        have := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.le_of_lt eta64_pos); grind
      have hne3 : 4 * u64 * (4 * eta64) ≤ eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right hu4 (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
        grind
      have hnuM :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos)) hMdfNN
      have huM := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfNN
      have hneN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      have he := eta64_pos; grind
    unfold l0CardDualFpErrK
    dsimp only [E_df, E_l0, E_cj, M_base, M_df, M_cj, M_l0, cj1, M_v, δ_c,
      M_rh] at hSlack h4uBase h4uDiff hsubUb
    grind


#assert_std3 dualK_mrHat_le_416
#assert_std3 dualK_pow2_envelopes
#assert_std3 dualFitK_ub
#assert_std3 lam0_sum_lo_step_K
#assert_std3 conj_sum_hi_step_K
#assert_std3 leaf_dual_exit_bound_K

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.RelaxedDualMath
