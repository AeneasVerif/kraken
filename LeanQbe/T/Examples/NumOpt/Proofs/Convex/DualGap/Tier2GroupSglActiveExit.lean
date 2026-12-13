/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupCommon
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2GroupSglActive
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit`: Active SGL Exit & Gap Math
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupCommon
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActive
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model

/-- Post-loop `usq_hi` & `unorm_hi = f64_sqrt_hi(usq_hi)` bounds for active `GROUP_SGL`
(`m ≤ 4`, `<= std3`). -/
public theorem t2_sgl_act_usq_exit {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hm4 : P.g1 gF - P.g0 gF ≤ 4) {S2 : Rat} (hS2nn : 0 ≤ S2) {sc usq : BitVec 64}
    (hScS2Lo : (1 / 2) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc) * S2)
    (hScS2Hi : ratSq (f64ValRat sc) * S2 ≤ 2 * ratSq (P.gWeight gF))
    (husqLo : (1 - (2005 / 1000) * u64) * (ratSq (f64ValRat sc) * S2) -
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ f64ValRat usq)
    (husqUb : f64ValRat usq ≤
        (1 + ((53 / 10) + (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat)) * u64) *
          (ratSq (f64ValRat sc) * S2) +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968)) :
    f64ValRat usq ≤ pow2Z 900 ∧
    (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ f64ValRat usq ∧
    f64ValRat usq ≤ (1 + 19 * u64) * (ratSq (f64ValRat sc) * S2) ∧
    ∀ unorm : BitVec 64,
      0 ≤ f64ValRat unorm →
      f64ValRat usq ≤ ratSq (f64ValRat unorm) →
      (∀ B : Rat, 0 ≤ B → f64ValRat usq ≤ ratSq B →
        f64ValRat unorm ≤ (1 + 5 * u64) * B + 8 * eta64) →
      0 < f64ValRat unorm ∧
      (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ ratSq (f64ValRat unorm) ∧
      (ratSq (f64ValRat sc) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) →
        f64ValRat unorm ≤ (1 + 32 * u64) * P.gWeight gF) ∧
      (ratSq (f64ValRat sc) * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF) →
        f64ValRat unorm ≤ P.gWeight gF) := by
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hgwSqLo : pow2Z (-100) ≤ ratSq (P.gWeight gF) := by
    have h1 : ratSq (pow2Z (-50)) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-50))),
        rat_abs_of_nn (Rat.le_of_lt hgwPos)]; exact hgwLo)
    unfold ratSq at h1 ⊢; rw [← pow2Z_add] at h1; exact h1
  have hgwSqHi : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
    have h1 : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt hgwPos),
        rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
    unfold ratSq at h1 ⊢; rw [← pow2Z_add] at h1; exact h1
  have hScS2Pos : pow2Z (-101) ≤ ratSq (f64ValRat sc) * S2 := by
    have h1 : pow2Z (-101) = (1 / 2) * pow2Z (-100) := by
      rw [show (-100 : Int) = (-101) + 1 by omega, pow2Z_add_one (-101)]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hgwSqLo (by grind : (0 : Rat) ≤ 1 / 2)
    grind
  have hmLe4 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 4 := Rat.natCast_le_natCast.mpr hm4
  have h968 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968) ≤
    (1 / 10) * u64 * (ratSq (f64ValRat sc) * S2) := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-968) ≤ pow2Z (-966) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hmLe4 (Rat.le_of_lt (pow2Z_pos (-968)))
      have hp : (4 : Rat) * pow2Z (-968) = pow2Z (-966) := by
        rw [show (-966 : Int) = ((2 : Nat) : Int) + (-968) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      grind
    have h2 : pow2Z (-158) ≤ (1 / 10) * u64 * (ratSq (f64ValRat sc) * S2) := by
      have hq : pow2Z (-4) ≤ (1 : Rat) / 10 := by
        rw [show (-4 : Int) = -((4 : Nat) : Int) by omega, pow2Z_neg_nat_eq 4 (by omega)]; grind
      have hu := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-4))) (Rat.le_of_lt (pow2Z_pos (-53)))
        hq (Rat.le_refl : pow2Z (-53) ≤ u64)
      rw [← pow2Z_add] at hu
      have hm :=
        rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-57))) (Rat.le_of_lt (pow2Z_pos (-101))) hu
        hScS2Pos
      rw [← pow2Z_add] at hm; exact hm
    exact Rat.le_trans h1 (Rat.le_trans (pow2Z_le_of_le (by omega)) h2)
  have h969 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤
    (5 / 1000) * u64 * (ratSq (f64ValRat sc) * S2) := by
    have h1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) * pow2Z (-969) ≤ pow2Z (-967) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hmLe4 (Rat.le_of_lt (pow2Z_pos (-969)))
      have hp : (4 : Rat) * pow2Z (-969) = pow2Z (-967) := by
        rw [show (-967 : Int) = ((2 : Nat) : Int) + (-969) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      grind
    have h2 : pow2Z (-162) ≤ (5 / 1000) * u64 * (ratSq (f64ValRat sc) * S2) := by
      have hq : pow2Z (-8) ≤ (5 : Rat) / 1000 := by
        rw [show (-8 : Int) = -((8 : Nat) : Int) by omega, pow2Z_neg_nat_eq 8 (by omega)]; grind
      have hu := rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-8))) (Rat.le_of_lt (pow2Z_pos (-53)))
        hq (Rat.le_refl : pow2Z (-53) ≤ u64)
      rw [← pow2Z_add] at hu
      have hm :=
        rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-61))) (Rat.le_of_lt (pow2Z_pos (-101))) hu
        hScS2Pos
      rw [← pow2Z_add] at hm; exact hm
    exact Rat.le_trans h1 (Rat.le_trans (pow2Z_le_of_le (by omega)) h2)
  have husqLo' : (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ f64ValRat usq := by grind
  have husqUb' : f64ValRat usq ≤ (1 + 19 * u64) * (ratSq (f64ValRat sc) * S2) := by
    have h1 : ((53 / 10) + (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat)) * u64 ≤
      (181 / 10) * u64 := by
      have :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : (53 / 10) +
        (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ 181 / 10)
        (Rat.le_of_lt u64_pos)
      grind
    have h2 := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 1 + ((53 / 10) + (32 / 10) * ((P.g1 gF - P.g0 gF : Nat) : Rat)) * u64 ≤
      1 + (181 / 10) * u64) (Rat.mul_nonneg (ratSq_nonneg (f64ValRat sc)) hS2nn)
    grind
  have husq900 : f64ValRat usq ≤ pow2Z 900 := by
    have h1 : 1 + 19 * u64 ≤ 2 := by
      unfold u64; have h32 : (32 : Rat) * pow2Z (-53) = pow2Z (-48) := by
        rw [show (-48 : Int) = ((5 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 5]; grind
      have hle := pow2Z_le_of_le (show (-48 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-53); grind
    have h2 := rat_mul_le_mul_nn (by
      have := u64_pos;
      grind : 0 ≤ 1 + 19 * u64) (Rat.mul_nonneg (ratSq_nonneg (f64ValRat sc)) hS2nn) h1 hScS2Hi
    have h3 : 4 * pow2Z 200 = pow2Z 202 := by
      rw [show (202 : Int) = ((2 : Nat) : Int) + 200 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    exact Rat.le_trans husqUb' (Rat.le_trans h2 (Rat.le_trans (by
      grind : _ ≤
      pow2Z 202) (pow2Z_le_of_le (by omega))))
  refine ⟨husq900, husqLo', husqUb', fun unorm hunNN hunSq hunUb => ?_⟩
  have hunPos : 0 < f64ValRat unorm := by
    have h1u : 0 < 1 - (201 / 100) * u64 := by
      unfold u64; have h4 : (4 : Rat) * pow2Z (-53) = pow2Z (-51) := by
        rw [show (-51 : Int) = ((2 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
      have hle := pow2Z_le_of_le (show (-51 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
      have := pow2Z_pos (-53); grind
    have h1 : 0 < (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) :=
      rat_mul_pos h1u (by have := pow2Z_pos (-101); grind)
    by_cases hz : f64ValRat unorm = 0
    · exfalso; rw [hz] at hunSq; unfold ratSq at hunSq; grind
    · grind
  refine ⟨hunPos, Rat.le_trans husqLo' hunSq, fun h30 => ?_, fun h149 => ?_⟩
  ·
      -- `usq ≤ (1 + 19*u64) * (1 + 30*u64) * gw² ≤ ratSq ((1 + 25*u64) * gw)` → `unorm ≤ (1 +
      -- 32*u64) * gw`
    have hu1000 : 1000 * u64 ≤ 1 := by
      unfold u64; have h1024 : (1024 : Rat) * pow2Z (-53) = pow2Z (-43) := by
        rw [show (-43 : Int) = ((10 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 10];
          grind
      have hle := pow2Z_le_of_le (show (-43 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
      have := pow2Z_pos (-53); grind
    have hprod : (1 + 19 * u64) * (1 + 30 * u64) ≤ ratSq (1 + 25 * u64) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hu1000 (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); unfold ratSq; grind
    have hB : f64ValRat usq ≤ ratSq ((1 + 25 * u64) * P.gWeight gF) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left h30 (by have := u64_pos; grind : 0 ≤ 1 + 19 * u64)
      have h2 := Rat.mul_le_mul_of_nonneg_right hprod (ratSq_nonneg (P.gWeight gF))
      have heq : ratSq ((1 + 25 * u64) * P.gWeight gF) =
        ratSq (1 + 25 * u64) * ratSq (P.gWeight gF) := by
        unfold ratSq; grind
      rw [heq]; grind
    have hun1 := hunUb ((1 + 25 * u64) * P.gWeight gF) (Rat.mul_nonneg (by
      have := u64_pos;
      grind) (Rat.le_of_lt hgwPos)) hB
    have h8e : 8 * eta64 ≤ u64 * P.gWeight gF := by
      have h1 : 8 * eta64 = pow2Z (-1072) := by
        unfold eta64;
          rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 3];
          grind
      have h2 : pow2Z (-103) ≤ u64 * P.gWeight gF := by
        have hm :=
          rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53))) (Rat.le_of_lt (pow2Z_pos (-50)))
          (Rat.le_refl : pow2Z (-53) ≤ u64) hgwLo
        rwa [← pow2Z_add] at hm
      exact Rat.le_trans (by rw [h1]; exact pow2Z_le_of_le (by omega)) h2
    have hcoeff : (1 + 5 * u64) * (1 + 25 * u64) + u64 ≤ 1 + 32 * u64 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hu1000 (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hcoeff (Rat.le_of_lt hgwPos)
    grind
  · exact sgl_active_unorm_le_gw_after_6 (sc := (f64ValRat sc).abs) hgwLo (rat_abs_nonneg _) hS2nn
      (by rwa [rat_abs_sq]) (by rw [rat_abs_sq]; have := eta64_pos; grind) hunUb

/-- One shrink try `scale' = f64_next_dn(f64_mul_lo(scale, f64_div_lo(gw, unorm_hi)))` for active
`GROUP_SGL` (`t < 6`, `<= std3`). After try `t = 5`, `sc'² * S2 ≤ ((1 - 14.9*u64)*gw)²`! -/
public theorem t2_sgl_act_try_shrink {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    {t : Nat} (ht : t < 6) {S2 : Rat} (hS2lo : pow2Z (-202) ≤ S2) (hS2hi : S2 ≤ pow2Z 240)
    {gw sc unorm : BitVec 64} (hgwV : f64ValRat gw = P.gWeight gF)
    (hscLo : pow2Z (-250) ≤ f64ValRat sc) (hscHi : f64ValRat sc ≤ pow2Z 250)
    (hunGt : f64ValRat gw < f64ValRat unorm)
    (hunUb : f64ValRat unorm ≤ (1 + 32 * u64) * P.gWeight gF)
    (hunSqLo : (1 - (201 / 100) * u64) * (ratSq (f64ValRat sc) * S2) ≤ ratSq (f64ValRat unorm))
    (hScSqLo : (1 - (30 + 90 * (t : Rat)) * u64) * ratSq (P.gWeight gF) ≤ ratSq (f64ValRat sc) * S2)
    (_hScSqUb : ratSq (f64ValRat sc) * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF))
    (hShrinkPrev : 1 ≤ t →
      ratSq (f64ValRat sc) * S2 ≤
        (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) (t - 1) * P.gWeight gF)) :
    f64ValRat unorm ≠ 0 ∧ (f64ValRat gw / f64ValRat unorm).abs ≤ pow2Z 950 ∧
    ∀ q : BitVec 64,
      f64IsFinite q = true →
      f64ValRat gw / f64ValRat unorm - 4 * u64 * (f64ValRat gw / f64ValRat unorm).abs - 4 * eta64 ≤
        f64ValRat q →
      f64ValRat q ≤ f64ValRat gw / f64ValRat unorm →
      pow2Z (-900) ≤ f64ValRat sc ∧ f64ValRat sc ≤ pow2Z 900 ∧
      pow2Z (-10) ≤ f64ValRat q ∧ f64ValRat q ≤ 1 - u64 ∧
      ∀ p : BitVec 64,
        f64IsFinite p = true →
        f64ValRat sc * f64ValRat q - 4 * u64 * (f64ValRat sc * f64ValRat q).abs - 4 * eta64 ≤
          f64ValRat p →
        f64ValRat p ≤ f64ValRat sc * f64ValRat q →
        f64ValRat p ≤ (1 - 2 * u64) * f64ValRat sc →
        let sc' := ivNextDn p
        (f64ValRat p).abs ≤ pow2Z 1000 ∧
        f64IsFinite sc' = true ∧
        pow2Z (-250) ≤ f64ValRat sc' ∧ f64ValRat sc' ≤ pow2Z 250 ∧
        (1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64) * ratSq (P.gWeight gF) ≤
          ratSq (f64ValRat sc') * S2 ∧
        ratSq (f64ValRat sc') * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) ∧
        ratSq (f64ValRat sc') * S2 ≤
          (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) ∧
        (t = 5 → ratSq (f64ValRat sc') * S2 ≤ ratSq ((1 - (149 / 10) * u64) * P.gWeight gF)) := by
  have hgwLo : pow2Z (-50) ≤ P.gWeight gF :=
    Rat.le_trans T2.R.hNoOverflow.2.2.2.2.2.2.2.1 (T2.R.hgwLo gF hKind hgwPos)
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans (T2.R.hgwHi gF) T2.R.hNoOverflow.2.2.2.2.2.1
  have hu10000 : 10000 * u64 ≤ 1 := by
    unfold u64; have h16384 : (16384 : Rat) * pow2Z (-53) = pow2Z (-39) := by
      rw [show (-39 : Int) = ((14 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 14]; grind
    have hle := pow2Z_le_of_le (show (-39 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-53); grind
  have hscPos : 0 < f64ValRat sc := by have := pow2Z_pos (-250); grind
  have hunPos : 0 < f64ValRat unorm := by grind
  have hS2pos : 0 < S2 := by have := pow2Z_pos (-202); grind
  have hratLt1 : f64ValRat gw / f64ValRat unorm < 1 := by
    by_cases h1 : 1 ≤ f64ValRat gw / f64ValRat unorm
    · exfalso; rw [rat_le_div_iff hunPos] at h1; grind
    · grind
  have hratGe : 1 - 32 * u64 ≤ f64ValRat gw / f64ValRat unorm := by
    rw [rat_le_div_iff hunPos, hgwV]
    have h1 : (1 - 32 * u64) * (1 + 32 * u64) ≤ 1 := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hunUb (by have := u64_pos; grind : 0 ≤ 1 - 32 * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hgwPos)
    grind
  have hratNN : 0 ≤ f64ValRat gw / f64ValRat unorm := by have := u64_pos; grind
  have hratAbs950 : (f64ValRat gw / f64ValRat unorm).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hratNN]
    exact Rat.le_trans (Rat.le_of_lt hratLt1) (by
      rw [← pow2Z_zero];
      exact pow2Z_le_of_le (by omega))
  refine ⟨by grind, hratAbs950, fun q hqF hqLo hqHi => ?_⟩
  rw [rat_abs_of_nn hratNN] at hqLo
  have hqLe1u : f64ValRat q ≤ 1 - u64 := f64_lt_one_le_one_sub_u64 hqF (by grind)
  have h4eU : 4 * eta64 ≤ u64 := by
    unfold eta64 u64; have h4 : (4 : Rat) * pow2Z (-1075) = pow2Z (-1073) := by
      rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
        grind
    rw [h4]; exact pow2Z_le_of_le (by omega)
  have hqLo37 : 1 - 37 * u64 ≤ f64ValRat q := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hratLt1) (by
      have := u64_pos;
      grind : 0 ≤ 4 * u64)
    grind
  have hqLo10 : pow2Z (-10) ≤ f64ValRat q := by
    have h1 : pow2Z (-10) ≤ 1 / 2 := by rw [← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
    have := u64_pos; grind
  have hsc900L : pow2Z (-900) ≤ f64ValRat sc := Rat.le_trans (pow2Z_le_of_le (by omega)) hscLo
  have hsc900H : f64ValRat sc ≤ pow2Z 900 := Rat.le_trans hscHi (pow2Z_le_of_le (by omega))
  refine ⟨hsc900L, hsc900H, hqLo10, hqLe1u, fun p hpF hpLo hpHi hpShrink => ?_⟩
  have hqPos : 0 < f64ValRat q := by have := pow2Z_pos (-10); grind
  have hscqPos : 0 ≤ f64ValRat sc * f64ValRat q :=
    Rat.mul_nonneg (Rat.le_of_lt hscPos) (Rat.le_of_lt hqPos)
  rw [rat_abs_of_nn hscqPos] at hpLo
  have h4eSc : 4 * eta64 ≤ u64 * f64ValRat sc := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64;
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
        grind
    have h2 : pow2Z (-303) ≤ u64 * f64ValRat sc := by
      have hm :=
        rat_mul_le_mul_nn (Rat.le_of_lt (pow2Z_pos (-53))) (Rat.le_of_lt (pow2Z_pos (-250)))
        (Rat.le_refl : pow2Z (-53) ≤ u64) hscLo
      rwa [← pow2Z_add] at hm
    exact Rat.le_trans (by rw [h1]; exact pow2Z_le_of_le (by omega)) h2
  have hpLo42 : (1 - 42 * u64) * f64ValRat sc ≤ f64ValRat p := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hqLo37 (Rat.le_of_lt hscPos)
    have h2 := Rat.mul_le_mul_of_nonneg_left (by
      have := u64_pos;
      grind : f64ValRat q ≤ 1) (Rat.le_of_lt hscPos)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hpPos : pow2Z (-900) ≤ f64ValRat p := by
    have h1 : (1 / 2) * pow2Z (-250) ≤ (1 - 42 * u64) * f64ValRat sc :=
      rat_mul_le_mul_nn (by grind) (Rat.le_of_lt (pow2Z_pos (-250))) (by
        have := u64_pos;
        grind) hscLo
    have h2 : (1 / 2) * pow2Z (-250) = pow2Z (-251) := by
      rw [show (-250 : Int) = (-251) + 1 by omega, pow2Z_add_one (-251)]; grind
    exact Rat.le_trans (pow2Z_le_of_le (show (-900 : Int) ≤ -251 by omega)) (by
      rw [← h2];
      exact Rat.le_trans h1 hpLo42)
  have hpAbs1000 : (f64ValRat p).abs ≤ pow2Z 1000 := by
    have hpNN : 0 ≤ f64ValRat p := by have := pow2Z_pos (-900); grind
    rw [rat_abs_of_nn hpNN]
    have h1 : f64ValRat p ≤ f64ValRat sc := by
      have := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 1 - 2 * u64 ≤ 1) (Rat.le_of_lt hscPos); grind
    exact Rat.le_trans h1 (Rat.le_trans hscHi (pow2Z_le_of_le (by omega)))
  have hdn := ivNextDn_finite_and_err hpF hpAbs1000
  have hdnShrink := ivNextDn_normal_shrink hpF hpPos
  let sc' := ivNextDn p
  have hsc'Lo45 : (1 - 45 * u64) * f64ValRat sc ≤ f64ValRat sc' := by
    have h1 := hdn.2.2; rw [rat_abs_of_nn (by have := pow2Z_pos (-900); grind)] at h1
    have h2 : f64ValRat p ≤ f64ValRat sc := by
      have := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : 1 - 2 * u64 ≤ 1) (Rat.le_of_lt hscPos); grind
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by have := u64_pos; grind : 0 ≤ 2 * u64)
    have h4 : 2 * eta64 ≤ u64 * f64ValRat sc := by have := eta64_pos; grind
    dsimp only [sc']; grind
  have hsc'NN : 0 ≤ f64ValRat sc' := by
    have hm := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 - 45 * u64) (Rat.le_of_lt hscPos);
      grind
  have hsc'SqLo : (1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64) * ratSq (P.gWeight gF) ≤
    ratSq (f64ValRat sc') * S2 := by
    have hsq1 : ratSq ((1 - 45 * u64) * f64ValRat sc) ≤ ratSq (f64ValRat sc') :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (by
          have := u64_pos;
          grind : 0 ≤ 1 - 45 * u64) (Rat.le_of_lt hscPos)),
          rat_abs_of_nn hsc'NN]
        exact hsc'Lo45)
    have hsq2 : (1 - 90 * u64) * ratSq (f64ValRat sc) ≤ ratSq (f64ValRat sc') := by
      have h1 : 1 - 90 * u64 ≤ ratSq (1 - 45 * u64) := by
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos); unfold ratSq; grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (f64ValRat sc))
      have heq : ratSq ((1 - 45 * u64) * f64ValRat sc) =
        ratSq (1 - 45 * u64) * ratSq (f64ValRat sc) := by
        unfold ratSq; grind
      rw [heq] at hsq1; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hsq2 (Rat.le_of_lt hS2pos)
    have hm2 := Rat.mul_le_mul_of_nonneg_left hScSqLo (by have := u64_pos; grind : 0 ≤ 1 - 90 * u64)
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := Rat.natCast_add _ _
    have hfac : 1 - (30 + 90 * ((t : Rat) + 1)) * u64 ≤
      (1 - 90 * u64) * (1 - (30 + 90 * (t : Rat)) * u64) := by
      have htNN : 0 ≤ (t : Rat) := Rat.natCast_nonneg
      have h1 :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (by
        grind : 0 ≤ 30 +
        90 * (t : Rat)) (Rat.le_of_lt u64_pos))
      grind
    have hm3 := Rat.mul_le_mul_of_nonneg_right hfac (ratSq_nonneg (P.gWeight gF))
    rw [hcast]; grind
  -- Range `[2^-250, 2^250]` follows directly from `sc'² * S2 ∈ [1/2 * gw², 2 * gw²]`!
  have hsc'250L : pow2Z (-250) ≤ f64ValRat sc' := by
    have hgwSqLo : pow2Z (-100) ≤ ratSq (P.gWeight gF) := by
      have h1 : ratSq (pow2Z (-50)) ≤ ratSq (P.gWeight gF) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-50))),
          rat_abs_of_nn (Rat.le_of_lt hgwPos)]; exact hgwLo)
      unfold ratSq at h1 ⊢; rw [← pow2Z_add] at h1; exact h1
    have htLe : ((t + 1 : Nat) : Rat) ≤ 6 :=
      (show ((6 : Nat) : Rat) = 6 from rfl) ▸ Rat.natCast_le_natCast.mpr (by omega)
    have hhalf : (1 / 2 : Rat) ≤ 1 - (30 + 90 * ((t + 1 : Nat) : Rat)) * u64 := by
      have hm :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : 30 + 90 * ((t + 1 : Nat) : Rat) ≤
        600) (Rat.le_of_lt u64_pos); grind
    have h1 := rat_mul_le_mul_nn (by grind) (Rat.le_of_lt (pow2Z_pos (-100))) hhalf hgwSqLo
    have h2 : pow2Z (-101) ≤ ratSq (f64ValRat sc') * S2 := by
      have hp : (1 / 2) * pow2Z (-100) = pow2Z (-101) := by
        rw [show (-100 : Int) = (-101) + 1 by omega, pow2Z_add_one (-101)]; grind
      grind
    have h3 : pow2Z (-500) * S2 ≤ pow2Z (-101) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hS2hi (Rat.le_of_lt (pow2Z_pos (-500)))
      rw [← pow2Z_add] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
    have h4 : ratSq (pow2Z (-250)) ≤ ratSq (f64ValRat sc') := by
      have hp : ratSq (pow2Z (-250)) = pow2Z (-500) := by unfold ratSq; rw [← pow2Z_add]; rfl
      rw [hp]
      by_cases hle : pow2Z (-500) ≤ ratSq (f64ValRat sc')
      · exact hle
      · exfalso; have := rat_mul_pos (by grind : 0 < pow2Z (-500) - ratSq (f64ValRat sc')) hS2pos;
          grind
    exact rat_le_of_sq_le (Rat.le_of_lt (pow2Z_pos (-250))) hsc'NN h4
  have hsc'250H : f64ValRat sc' ≤ pow2Z 250 := by
    have h1 : f64ValRat sc' ≤ f64ValRat sc := by
      have hA : f64ValRat p ≤ f64ValRat sc := by
        have := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : 1 - 2 * u64 ≤ 1) (Rat.le_of_lt hscPos); grind
      have hB : f64ValRat sc' ≤ f64ValRat p := Rat.le_of_lt hdn.2.1; grind
    exact Rat.le_trans h1 hscHi
  have hsc'Shrink : ratSq (f64ValRat sc') * S2 ≤
      (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) := by
    by_cases ht0 : t = 0
    · subst ht0; simp only [ratPow, Rat.one_mul]
      have hle : f64ValRat sc' ≤ (1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm)) := by
        have h1 : f64ValRat p ≤ f64ValRat sc * (P.gWeight gF / f64ValRat unorm) := by
          have hm := Rat.mul_le_mul_of_nonneg_left hqHi (Rat.le_of_lt hscPos)
          rw [hgwV] at hm; grind
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 1 - u64)
        dsimp only [sc']; grind
      have hsq1 : ratSq (f64ValRat sc') ≤
        ratSq ((1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm))) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn hsc'NN, rat_abs_of_nn (Rat.mul_nonneg (by
            have := u64_pos;
            grind : 0 ≤ 1 - u64)
            (Rat.mul_nonneg (Rat.le_of_lt hscPos) (rat_div_nonneg (Rat.le_of_lt hgwPos) hunPos)))]
          exact hle)
      have hm := Rat.mul_le_mul_of_nonneg_right hsq1 (Rat.le_of_lt hS2pos)
      have heq : ratSq ((1 - u64) * (f64ValRat sc * (P.gWeight gF / f64ValRat unorm))) * S2 =
          ratSq (1 -
            u64) * ((ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat unorm)) *
            ratSq (P.gWeight gF) := by
        unfold ratSq; grind
      rw [heq] at hm
      have hratio : (ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat unorm) ≤
        1 / (1 - (201 / 100) * u64) := by
        rw [rat_div_le_iff (show 0 < ratSq (f64ValRat unorm) from rat_mul_pos hunPos hunPos)]
        have hpos : 0 < 1 - (201 / 100) * u64 := by have := u64_pos; grind
        have h1 := rat_div_le_div_of_nonneg_right hunSqLo hpos
        have hne : 1 - (201 / 100) * u64 ≠ 0 := by grind
        grind
      have hfrac : ratSq (1 - u64) ≤ (1 + (2 / 100) * u64) * (1 - (201 / 100) * u64) := by
        have hm2 := Rat.mul_le_mul_of_nonneg_right hu10000 (Rat.le_of_lt u64_pos)
        have := u64_pos; unfold ratSq; grind
      have hdivLe : ratSq (1 - u64) * (1 / (1 - (201 / 100) * u64)) ≤ 1 + (2 / 100) * u64 := by
        have hpos : 0 < 1 - (201 / 100) * u64 := by have := u64_pos; grind
        have h1 := rat_div_le_div_of_nonneg_right hfrac hpos
        have he1 : (1 + (2 / 100) * u64) * (1 - (201 / 100) * u64) / (1 - (201 / 100) * u64) = 1 +
          (2 / 100) * u64 := by grind
        have he2 : ratSq (1 - u64) * (1 / (1 - (201 / 100) * u64)) =
          ratSq (1 - u64) / (1 - (201 / 100) * u64) := by grind
        rw [he1] at h1; rw [he2]; exact h1
      have hm1 := Rat.mul_le_mul_of_nonneg_left hratio (ratSq_nonneg (1 - u64))
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hm1 hdivLe) (ratSq_nonneg (P.gWeight gF))
      grind only
    · have ht1 : 1 ≤ t := by omega
      have hprev := hShrinkPrev ht1
      have hle : f64ValRat sc' ≤ (1 - (299 / 100) * u64) * f64ValRat sc := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hpShrink (by have := u64_pos; grind : 0 ≤ 1 - u64)
        have hfac : (1 - u64) * (1 - 2 * u64) ≤ 1 - (299 / 100) * u64 := by
          have hm := Rat.mul_le_mul_of_nonneg_right hu10000 (Rat.le_of_lt u64_pos); grind
        have h2 := Rat.mul_le_mul_of_nonneg_right hfac (Rat.le_of_lt hscPos)
        dsimp only [sc']; grind
      have hsq1 : ratSq (f64ValRat sc') ≤ ratSq ((1 - (299 / 100) * u64) * f64ValRat sc) :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn hsc'NN, rat_abs_of_nn (Rat.mul_nonneg (by
            have := u64_pos;
            grind : 0 ≤ 1 - (299 / 100) * u64) (Rat.le_of_lt hscPos))]
          exact hle)
      have hm1 := Rat.mul_le_mul_of_nonneg_right hsq1 (Rat.le_of_lt hS2pos)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hprev (ratSq_nonneg (1 - (299 / 100) * u64))
      have hpow : ratPow (1 - (299 / 100) * u64) t =
          (1 - (299 / 100) * u64) * ratPow (1 - (299 / 100) * u64) (t - 1) := by
        have he : t = (t - 1) + 1 := by omega
        conv => lhs; rw [he]
        rfl
      rw [hpow]
      have heq1 : ratSq ((1 - (299 / 100) * u64) * f64ValRat sc) * S2 =
          ratSq (1 - (299 / 100) * u64) * (ratSq (f64ValRat sc) * S2) := by unfold ratSq; grind
      have heq2 : (1 + (2 / 100) * u64) * ratSq ((1 - (299 / 100) * u64) * ratPow (1 -
        (299 / 100) * u64) (t - 1) * P.gWeight gF) =
          ratSq (1 - (299 / 100) * u64) * ((1 + (2 / 100) * u64) * ratSq (ratPow (1 -
            (299 / 100) * u64) (t - 1) * P.gWeight gF)) := by
        unfold ratSq; grind
      rw [heq1] at hm1; rw [heq2]; exact Rat.le_trans hm1 hm2
  have hsc'Sq30 : ratSq (f64ValRat sc') * S2 ≤ (1 + 30 * u64) * ratSq (P.gWeight gF) := by
    have hpowLe1 : ∀ k,
      0 ≤ ratPow (1 - (299 / 100) * u64) k ∧ ratPow (1 - (299 / 100) * u64) k ≤ 1 := by
      intro k; induction k with
      | zero => unfold ratPow; exact ⟨by decide, by decide⟩
      | succ k ih =>
        unfold ratPow
        refine ⟨Rat.mul_nonneg (by have := u64_pos; grind) ih.1, ?_⟩
        have hm := rat_mul_le_mul_nn (by have := u64_pos; grind) ih.1 (by
          have := u64_pos;
          grind : 1 - (299 / 100) * u64 ≤ 1) ih.2
        grind
    have h1 : ratSq (ratPow (1 - (299 / 100) * u64) t * P.gWeight gF) ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (hpowLe1 t).1 (Rat.le_of_lt hgwPos)),
          rat_abs_of_nn (Rat.le_of_lt hgwPos)]
        have hm := Rat.mul_le_mul_of_nonneg_right (hpowLe1 t).2 (Rat.le_of_lt hgwPos); grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by
      have := u64_pos;
      grind : 0 ≤ 1 + (2 / 100) * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right (by
      have := u64_pos;
      grind : 1 + (2 / 100) * u64 ≤ 1 + 30 * u64) (ratSq_nonneg (P.gWeight gF))
    exact Rat.le_trans hsc'Shrink (Rat.le_trans h2 h3)
  refine ⟨hpAbs1000, hdn.1, hsc'250L, hsc'250H, hsc'SqLo, hsc'Sq30, hsc'Shrink, fun ht5 => ?_⟩
  subst ht5
  -- `(1 + 0.02*u64) * (1 - 2.99*u64)^10 ≤ (1 - 14.9*u64)²`!
  have hu100k : 100000 * u64 ≤ 1 := by
    unfold u64; have h131 : (131072 : Rat) * pow2Z (-53) = pow2Z (-36) := by
      rw [show (-36 : Int) = ((17 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 17]; grind
    have hle := pow2Z_le_of_le (show (-36 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-53); grind
  have hu2 : 1000 * (u64 * u64) ≤ u64 / 100 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu100k (Rat.le_of_lt u64_pos); grind
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have hu2NN : 0 ≤ u64 * u64 := Rat.mul_nonneg huNN huNN
  have hu3NN : 0 ≤ u64 * u64 * u64 := Rat.mul_nonneg hu2NN huNN
  have hu3Le : u64 * u64 * u64 ≤ u64 * u64 := by
    have := Rat.mul_le_mul_of_nonneg_right (by have := u64_pos; grind : u64 ≤ 1) hu2NN; grind
  have hu4Le : u64 * u64 * u64 * u64 ≤ u64 * u64 := by
    have := Rat.mul_le_mul_of_nonneg_right hu3Le huNN; grind
  have hu5NN : 0 ≤ u64 * u64 * u64 * u64 * u64 := Rat.mul_nonneg (Rat.mul_nonneg hu3NN huNN) huNN
  have hp5 : ratPow (1 - (299 / 100) * u64) 5 ≤ 1 - (1494 / 100) * u64 := by
    have hexp : ratPow (1 - (299 / 100) * u64) 5 =
        1 - (1495 / 100) * u64 + 10 * ((299 / 100) * (299 / 100)) * (u64 * u64) -
          10 * ((299 / 100) * (299 / 100) * (299 / 100)) * (u64 * u64 * u64) +
          5 * ((299 / 100) * (299 / 100) * (299 / 100) * (299 / 100)) * (u64 * u64 * u64 * u64) -
          ((299 / 100) * (299 / 100) * (299 / 100) * (299 / 100) * (299 / 100)) *
            (u64 * u64 * u64 * u64 * u64) := by simp only [ratPow]; grind
    have hbound : 10 * ((299 / 100) * (299 / 100)) * (u64 * u64) +
        5 * ((299 / 100) * (299 / 100) * (299 / 100) * (299 / 100)) * (u64 * u64 * u64 * u64) ≤
          (1 / 100) * u64 := by
      have h1 : 1000 * (u64 * u64) ≤ u64 / 100 := hu2
      have h2 : 5 * ((299 / 100) * (299 / 100) * (299 / 100) * (299 / 100)) *
        (u64 * u64 * u64 * u64) ≤ 500 * (u64 * u64) := by
        have :=
          Rat.mul_le_mul_of_nonneg_left hu4Le (by
          grind : (0 : Rat) ≤
          5 * ((299 / 100) * (299 / 100) * (299 / 100) * (299 / 100)))
        have := hu2NN; grind
      have := hu2NN; grind
    grind
  have hp5NN : 0 ≤ ratPow (1 - (299 / 100) * u64) 5 := by
    have aux : ∀ k, 0 ≤ ratPow (1 - (299 / 100) * u64) k := fun k => by
      induction k with
      | zero => unfold ratPow; decide
      | succ k ih => unfold ratPow; exact Rat.mul_nonneg (by have := u64_pos; grind) ih
    exact aux 5
  have hsq5 : ratSq (ratPow (1 - (299 / 100) * u64) 5) ≤ ratSq (1 - (1494 / 100) * u64) :=
    rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn hp5NN, rat_abs_of_nn (by
        have := u64_pos;
        grind : 0 ≤ 1 - (1494 / 100) * u64)]; exact hp5)
  have hfac : (1 + (2 / 100) * u64) * ratSq (1 - (1494 / 100) * u64) ≤
    ratSq (1 - (149 / 10) * u64) := by
    have h3 : (2 / 100) * ((1494 / 100) * (1494 / 100)) * (u64 * u64 * u64) ≤ (1 / 100) * u64 := by
      have hm :=
        Rat.mul_le_mul_of_nonneg_left hu3Le (by
        grind : (0 : Rat) ≤
        (2 / 100) * ((1494 / 100) * (1494 / 100)))
      have := hu2NN; grind
    unfold ratSq; grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hsq5 (by
    have := u64_pos;
    grind : 0 ≤ 1 + (2 / 100) * u64)
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 hfac) (ratSq_nonneg (P.gWeight gF))
  have heq1 : (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) 5 * P.gWeight gF) =
      (1 + (2 / 100) * u64) * ratSq (ratPow (1 - (299 / 100) * u64) 5) * ratSq (P.gWeight gF) := by
        unfold ratSq; grind
  have heq2 : ratSq ((1 - (149 / 10) * u64) * P.gWeight gF) =
    ratSq (1 - (149 / 10) * u64) * ratSq (P.gWeight gF) := by
    unfold ratSq; grind
  rw [heq1] at hsc'Shrink; rw [heq2]; exact Rat.le_trans hsc'Shrink h2

/-- **Final Active `GROUP_SGL` Dual-Gap Bound (`<= std3`):**
Combines `tier2_sgl_active_cancel_approx`, `tier2_sgl_unit_dir_lipschitz_approx`, and
`t2_coord_kkt_perturb` at `sHat := P.gWeight gF / f64ValRat sc`! -/
public theorem t2_sgl_act_final_gap {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) (hKind : P.gKind gF = .groupSgl) (hgwPos : 0 < P.gWeight gF)
    (hsPos : 0 < T2.sStar gF) {β : RVec P.p} {θ : RVec P.n} (hBox : P.BoxFeas β)
    (hβNear : normSq (vecSub β T2.βstar) ≤
      min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))))
    {sc : BitVec 64} (hscPos : 0 < f64ValRat sc)
    (hScSqLo : (1 - 600 * u64) * ratSq (P.gWeight gF) ≤
      ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)))
    (hScSqUb : ratSq (f64ValRat sc) * rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c)) ≤
      (1 + 30 * u64) * ratSq (P.gWeight gF))
    {u : RVec P.p}
    (huErr : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (u j - f64ValRat sc * β j).abs ≤ u64 * (f64ValRat sc * β j).abs + eta64)
    {h2Val : Rat}
    (h2Ub : h2Val ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      T2.toBwen.conjCoord j (P.xtVec θ j - u j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64)) :
    P.blockPen gF T2.βstar (T2.sStar gF) + h2Val -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) ≤
      T2.C_blk_dual * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        (T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
          T2.E_coord_dual_fp) +
      T2.E_blk_dual_fp := by
  let S2 := rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (β c))
  obtain ⟨hδLeS, hsEq, hS2ge, _, hS2ub, _⟩ :=
    t2_sgl_act_S2_bounds T2 gF hKind hgwPos hsPos hBox hβNear
  have hgwLeMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hδPos := T2.hsc.1
  have hρMin := T2.R.hρMinPos
  have hu10000 : 10000 * u64 ≤ 1 := by
    unfold u64; have h16384 : (16384 : Rat) * pow2Z (-53) = pow2Z (-39) := by
      rw [show (-39 : Int) = ((14 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 14]; grind
    have hle := pow2Z_le_of_le (show (-39 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-53); grind
  let sHat : Rat := P.gWeight gF / f64ValRat sc
  have hsHatPos : 0 < sHat := rat_div_pos hgwPos hscPos
  have hscEq : f64ValRat sc = P.gWeight gF / sHat := by dsimp only [sHat]; grind
  have hscSqPos : 0 < ratSq (f64ValRat sc) := rat_mul_pos hscPos hscPos
  have hsHatSqBounds : (1 - 600 * u64) * ratSq sHat ≤ S2 ∧ S2 ≤ (1 + 30 * u64) * ratSq sHat := by
    have h1 := rat_div_le_div_of_nonneg_right hScSqLo hscSqPos
    have h2 := rat_div_le_div_of_nonneg_right hScSqUb hscSqPos
    have heq1 : ratSq (P.gWeight gF) / ratSq (f64ValRat sc) = ratSq sHat := by
      dsimp only [sHat];
      unfold ratSq; grind
    have heq2 : (ratSq (f64ValRat sc) * S2) / ratSq (f64ValRat sc) = S2 := by
      unfold ratSq at *;
      grind
    have heq3 : (1 - 600 * u64) * ratSq (P.gWeight gF) / ratSq (f64ValRat sc) =
      (1 - 600 * u64) * ratSq sHat := by
      rw [← heq1]; grind
    have heq4 : (1 + 30 * u64) * ratSq (P.gWeight gF) / ratSq (f64ValRat sc) =
      (1 + 30 * u64) * ratSq sHat := by
      rw [← heq1]; grind
    rw [heq3, heq2] at h1; rw [heq2, heq4] at h2; exact ⟨h1, h2⟩
  -- `sHat ≥ sStar / 2 ≥ δ_sc / 2` and `1 + sStar / sHat ≤ 3`!
  have hsHatGeHalf : T2.sStar gF / 2 ≤ sHat := by
    have h1 : ratSq (T2.sStar gF / 2) ≤ ratSq sHat := by
      have h916 : ratSq ((3 / 4) * T2.sStar gF) = (9 / 16) * ratSq (T2.sStar gF) := by
        unfold ratSq;
        grind
      have h14 : ratSq (T2.sStar gF / 2) = (1 / 4) * ratSq (T2.sStar gF) := by unfold ratSq; grind
      have hfac : (1 + 30 * u64) * (1 / 4) ≤ 9 / 16 := by have := u64_pos; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hfac (ratSq_nonneg (T2.sStar gF))
      have hle : (1 + 30 * u64) * ratSq (T2.sStar gF / 2) ≤ (1 + 30 * u64) * ratSq sHat := by
        have hS2le := hsHatSqBounds.2; rw [h916] at hS2ge; rw [h14]; grind
      have hpos : 0 < 1 + 30 * u64 := by have := u64_pos; grind
      by_cases hgt : ratSq sHat < ratSq (T2.sStar gF / 2)
      · exfalso; have := rat_mul_pos hpos (by grind : 0 < ratSq (T2.sStar gF / 2) - ratSq sHat);
          grind
      · grind
    exact rat_le_of_sq_le (by grind) (Rat.le_of_lt hsHatPos) h1
  have hsHatGeδ : T2.δ_sc / 2 ≤ sHat := by grind
  have hratioLe3 : 1 + T2.sStar gF / sHat ≤ 3 := by
    have h1 : T2.sStar gF / sHat ≤ 2 := by rw [rat_div_le_iff hsHatPos]; grind
    grind
  -- `Δ := 1200 * u64 * ratSq ((P.p : Rat) * T2.R.M_β + 1)` bounds `|sHat² - S2|`!
  let pb1 : Rat := (P.p : Rat) * T2.R.M_β + 1
  have hpb1NN : 0 ≤ pb1 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMβ;
    dsimp only [pb1]; grind
  let Δ : Rat := 1200 * u64 * ratSq pb1
  have hΔNN : 0 ≤ Δ := Rat.mul_nonneg (by have := u64_pos; grind) (ratSq_nonneg _)
  have hΔBd : (ratSq sHat - S2).abs ≤ Δ := by
    have hS2pb1 : S2 ≤ ratSq pb1 := by
      have h1 : ratSq ((P.p : Rat) * T2.R.M_β) ≤ ratSq pb1 :=
        rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
            P.p)) T2.R.hMβ), rat_abs_of_nn hpb1NN]
          dsimp only [pb1]; grind)
      exact Rat.le_trans hS2ub h1
    have hsHatSq2 : ratSq sHat ≤ 2 * ratSq pb1 := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (by
        have := u64_pos;
        grind : (1 / 2 : Rat) ≤ 1 - 600 * u64) (ratSq_nonneg sHat)
      grind
    rw [rat_abs_le_iff]
    have hA : 600 * u64 * ratSq sHat ≤ Δ := by
      have hm := Rat.mul_le_mul_of_nonneg_left hsHatSq2 (by have := u64_pos; grind : 0 ≤ 600 * u64)
      dsimp only [Δ]; grind
    have hB : 30 * u64 * ratSq sHat ≤ 600 * u64 * ratSq sHat := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (ratSq_nonneg sHat); grind
    grind only
  -- Apply exact rational active-SGL cancellation & unit-direction Lipschitz!
  have hCancel := tier2_sgl_active_cancel_approx (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (β := β) (βstar := T2.βstar) (Rat.le_of_lt hgwPos) hsHatPos (rat_abs_le_iff.mp hΔBd).2 hsEq
  have hLip := tier2_sgl_unit_dir_lipschitz_approx (p := P.p) (g0 := P.g0 gF) (g1 := P.g1 gF)
    (β := β) (βstar := T2.βstar) (m :=
      T2.δ_sc / 2) (Rat.le_of_lt hgwPos) (by grind) hsHatGeδ (by grind)
    hΔNN hΔBd hsEq
  -- Per-coordinate KKT + `u_j` FP rounding bound!
  have hCoord : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j - u j) -
        T2.βstar j * P.xtVec θ j ≤
        -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
        T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
        (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
          (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
        (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
        (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin := by
    intro j hj0 hj1
    have hkkt := t2_coord_kkt_perturb T2 gF j hj0 hj1 β θ (u j)
    have hsplitEq : tier2KktSplit P T2.βstar T2.sStar gF j =
      (P.gWeight gF / T2.sStar gF) * T2.βstar j := by
      unfold tier2KktSplit; rw [hKind]; simp only [hgwPos, hsPos, ↓reduceIte]
    rw [hsplitEq] at hkkt
    have hbjSqLe : ratSq (β j) ≤ S2 := by
      dsimp only [S2]; unfold rangeSum
      have := finSum_ite_eq j (ratSq (β j))
      rw [← this]; exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hj0, hj1, and_self, ↓reduceIte]; exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have hscBjAbs : (f64ValRat sc * β j).abs ≤ 2 * P.gWeight gF := by
      have hsq : ratSq (f64ValRat sc * β j) ≤ 2 * ratSq (P.gWeight gF) := by
        rw [show ratSq (f64ValRat sc * β j) = ratSq (f64ValRat sc) * ratSq (β j) by
          unfold ratSq;
          grind]
        have hm := Rat.mul_le_mul_of_nonneg_left hbjSqLe (ratSq_nonneg (f64ValRat sc))
        have h2 := Rat.mul_le_mul_of_nonneg_right (by
          have := u64_pos;
          grind : 1 + 30 * u64 ≤ 2) (ratSq_nonneg (P.gWeight gF))
        exact Rat.le_trans hm (Rat.le_trans hScSqUb h2)
      have h4 : 2 * ratSq (P.gWeight gF) ≤ ratSq (2 * P.gWeight gF) := by
        have := ratSq_nonneg (P.gWeight gF); unfold ratSq at this ⊢; grind
      exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by
        rw [rat_abs_sq];
        exact Rat.le_trans hsq h4)
    have huErrJ := huErr j hj0 hj1
    have hMwLeMu : 2 * P.gWeight gF ≤ T2.M_u := by
      unfold Tier2DualGapRegime.M_u
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
      have := T2.boxReg.M_dual_v_nonneg; grind
    have hMuLeMwv : T2.M_u ≤ T2.M_w_v := by
      unfold Tier2DualGapRegime.M_w_v;
      have := T2.boxReg.M_dual_v_nonneg; grind
    have huDiffLe : (u j - (P.gWeight gF / sHat) * β j).abs ≤ 2 * u64 * T2.M_w_v + eta64 := by
      rw [← hscEq]
      have hm :=
        Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hscBjAbs (Rat.le_trans hMwLeMu hMuLeMwv))
        (Rat.le_of_lt u64_pos)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (t2_pow2_bounds T2).2.2.2.2.2.2.1; grind
    -- Split `-(u j * β* j) = -((gw/sHat) * β* j * β j) - (u j - (gw/sHat)*β j) * β* j`:
    have hlinErr : -(u j * T2.βstar j) ≤ -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
        (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) := by
      have hβsAbs : (T2.βstar j).abs ≤ T2.R.M_β := (t2_pen_coord_bd T2 T2.hsc.2.1 j).1
      have h1 : (-(u j - (P.gWeight gF / sHat) * β j) * T2.βstar j) ≤
          (u j - (P.gWeight gF / sHat) * β j).abs * (T2.βstar j).abs := by
        have hle :=
          (rat_abs_le_iff.mp (Rat.le_refl : (-(u j -
          (P.gWeight gF / sHat) * β j) * T2.βstar j).abs ≤ _)).2
        rw [rat_abs_mul, rat_abs_neg] at hle; exact hle
      have h2 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) huDiffLe hβsAbs
      have hMβMwv : T2.R.M_β * T2.M_w_v ≤ T2.M_conj_t2 := by
        unfold Tier2DualGapRegime.M_conj_t2
        have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
        have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
        have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hinner : T2.R.M_β * T2.M_w_v ≤ T2.R.M_β * (T2.M_w_v + T2.R.M_lam) +
          T2.R.M_ρ * ratSq T2.R.M_β + T2.M_h1 := by
          have := Rat.mul_nonneg T2.R.hMβ T2.R.hMlam;
            have := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β); grind
        have hm :=
          Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_trans (Rat.mul_nonneg T2.R.hMβ hMwv0) hinner)
        grind only
      have h3 := Rat.mul_le_mul_of_nonneg_left hMβMwv (by have := u64_pos; grind : 0 ≤ 2 * u64)
      grind
    -- Split `ratSq (u j - u* j) / ρMin ≤ (2 / ρMin) * ratSq ((gw/sHat)*β j - u* j) + (2 / ρMin) *
    -- ratSq (u j - (gw/sHat)*β j)`:
    have hqSplit : ratSq (u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) / T2.R.ρMin ≤
        (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
          (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
        (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) / T2.R.ρMin := by
      have h2 : ratSq (u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) ≤
          2 * ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
          2 * ratSq (u j - (P.gWeight gF / sHat) * β j) := by
        have hsq :=
          ratSq_nonneg (((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) -
          (u j - (P.gWeight gF / sHat) * β j))
        unfold ratSq at hsq ⊢; grind
      have hsqDiff : ratSq (u j - (P.gWeight gF / sHat) * β j) ≤
          ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
            8 * eta64) := by
        have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
        have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1
        have hbigNN : 0 ≤ 2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
          T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64 := by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
            (Rat.add_nonneg (Rat.add_nonneg hMwv0 T2.R.hMlam)
              (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos))
          have := eta64_pos; grind
        have hle : 2 * u64 * T2.M_w_v + eta64 ≤
            2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
              8 * eta64 := by
          have h1 :=
            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg T2.R.hMlam
            (rat_div_nonneg (Rat.mul_nonneg T2.R.hMw T2.R.hMβ) hδPos))
          have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMwv0; have := eta64_pos; grind
        exact rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hbigNN]; exact Rat.le_trans huDiffLe hle)
      have hdiv := rat_div_le_div_of_nonneg_right (by
        have :=
        ratSq_nonneg (u j - (P.gWeight gF / sHat) * β j); grind :
        ratSq (u j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) ≤
          2 * ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
          4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam +
            T2.R.M_w * T2.R.M_β / T2.δ_sc) + 8 * eta64)) hρMin
      grind
    grind only
  -- Sum `hCoord` over `j ∈ [g0, g1)` and add `P.gWeight gF * T2.sStar gF`!
  have hSum := rangeSum_le hCoord
  have hbpEq : P.blockPen gF T2.βstar (T2.sStar gF) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
        P.penCoord j (T2.βstar j)) + P.gWeight gF * T2.sStar gF := by
    unfold UnifiedProb.blockPen; rw [hKind]
  have hLhsEq : rangeSum (P.g0 gF) (P.g1 gF)
      (fun j =>
        P.penCoord j (T2.βstar j) + T2.toBwen.conjCoord j (P.xtVec θ j - u j) -
        T2.βstar j * P.xtVec θ j) =
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.penCoord j (T2.βstar j)) +
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.toBwen.conjCoord j (P.xtVec θ j - u j)) -
      rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * P.xtVec θ j) := by
    unfold rangeSum; rw [← finSum_add, ← finSum_sub]
    exact finSum_congr fun j => by split <;> grind
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  let cConst : Rat :=
    T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
    (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
    (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
      8 * eta64)) / T2.R.ρMin
  have hRhsEq : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
      -((P.gWeight gF / sHat) * (T2.βstar j * β j)) +
      T2.C_coord_global * (normSq (vecSub β T2.βstar) + normSq (vecSub θ (P.res β))) +
      (2 / T2.R.ρMin) * ratSq ((P.gWeight gF / sHat) * β j -
        (P.gWeight gF / T2.sStar gF) * T2.βstar j) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
        8 * eta64)) / T2.R.ρMin) =
      -(P.gWeight gF / sHat) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => T2.βstar j * β j) +
      (2 / T2.R.ρMin) * rangeSum (P.g0 gF) (P.g1 gF)
        (fun j => ratSq ((P.gWeight gF / sHat) * β j - (P.gWeight gF / T2.sStar gF) * T2.βstar j)) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * cConst := by
    have hconst : rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p =>
      cConst) = ((P.g1 gF - P.g0 gF : Nat) : Rat) * cConst :=
      rangeSum_const hg01 hg1p cConst
    rw [← hconst]; unfold rangeSum;
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
    exact finSum_congr fun j => by dsimp only [cConst]; split <;> grind
  rw [hLhsEq, hRhsEq] at hSum
  -- Compare each grouped term against `C_blk_dual`, `E_coord_dual_fp`, `E_blk_dual_fp`!
  have hC1 : P.gWeight gF / (2 * sHat) ≤ T2.R.M_w / T2.δ_sc := by
    have h1 := rat_div_le_div_of_nonneg_right hgwLeMw (by grind : 0 < 2 * sHat)
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (rat_one_div_le_one_div hδPos (by grind : T2.δ_sc ≤ 2 * sHat)) T2.R.hMw
    grind
  have hC2 : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) ≤
      (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin := by
    have hgwSq : ratSq (P.gWeight gF) ≤ ratSq T2.R.M_w :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt hgwPos), rat_abs_of_nn T2.R.hMw];
        exact hgwLeMw)
    have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have heq : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) =
        (32 * ratSq (P.gWeight gF) / ratSq T2.δ_sc) / T2.R.ρMin := by unfold ratSq; grind
    rw [heq]
    have h1 := rat_div_le_div_of_nonneg_right (by
      have := ratSq_nonneg T2.R.M_w;
      grind : 32 * ratSq (P.gWeight gF) ≤ 256 * ratSq T2.R.M_w) hδSqPos
    exact rat_div_le_div_of_nonneg_right h1 hρMin
  have hCblk : P.gWeight gF / (2 * sHat) +
    (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) ≤ T2.C_blk_dual := by
    unfold Tier2DualGapRegime.C_blk_dual
    have h1 : 0 ≤ (P.p : Rat) * T2.R.M_w / 2 :=
      rat_div_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMw) (by decide)
    have h2 : 0 ≤ 4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        decide : (0 : Rat) ≤
        4) Rat.natCast_nonneg) Rat.natCast_nonneg) (ratSq_nonneg _)) hρMin
    have heq : (4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w +
      256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin =
        4 * (P.p : Rat) * (P.p : Rat) * ratSq T2.R.M_w / T2.R.ρMin +
          (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin := by grind
    rw [heq]; grind only
  have hEblk : (P.gWeight gF / (2 * sHat)) * Δ +
      (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) * (Δ * (1 +
        T2.sStar gF / sHat)) ≤
      T2.E_blk_dual_fp := by
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hpSq1 : (1 : Rat) ≤ (P.p : Rat) * (P.p : Rat) := by
      have hm := rat_mul_le_mul_nn (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1) hp1 hp1;
        grind
    have ht1 : (P.gWeight gF / (2 * sHat)) * Δ ≤
        (4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq pb1) / T2.δ_sc := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hC1 hΔNN
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right hpSq1 (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.mul_nonneg T2.R.hMw (ratSq_nonneg pb1)))
      have hle : (T2.R.M_w / T2.δ_sc) * Δ = (1200 * u64 * T2.R.M_w * ratSq pb1) / T2.δ_sc := by
        dsimp only [Δ]; grind
      have hdiv := rat_div_le_div_of_nonneg_right (by
        have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMw (ratSq_nonneg pb1)); grind :
        1200 * u64 * T2.R.M_w * ratSq pb1 ≤
          4096 * (P.p : Rat) * (P.p : Rat) * u64 * T2.R.M_w * ratSq pb1) hδPos
      grind
    have ht2 : (2 / T2.R.ρMin) * (4 * ratSq (P.gWeight gF) / ratSq (T2.δ_sc / 2)) * (Δ * (1 +
      T2.sStar gF / sHat)) ≤
        (2097152 * u64 * ratSq T2.R.M_w * ratSq pb1) / (T2.R.ρMin * ratSq T2.δ_sc) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hratioLe3 hΔNN
      have h2 := rat_mul_le_mul_nn
        (Rat.mul_nonneg (rat_div_nonneg (by decide) hρMin)
          (rat_div_nonneg (Rat.mul_nonneg (by decide) (ratSq_nonneg _)) (rat_mul_pos (by
          grind : 0 <
          T2.δ_sc / 2) (by grind))))
        (Rat.mul_nonneg hΔNN (by have := rat_div_nonneg (Rat.le_of_lt hsPos) hsHatPos; grind))
        hC2 h1
      have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
      have hdenPos : 0 < T2.R.ρMin * ratSq T2.δ_sc := rat_mul_pos hρMin hδSqPos
      have heq : (256 * ratSq T2.R.M_w / ratSq T2.δ_sc) / T2.R.ρMin * (Δ * 3) =
          (921600 * u64 * ratSq T2.R.M_w * ratSq pb1) / (T2.R.ρMin * ratSq T2.δ_sc) := by
            dsimp only [Δ]; grind
      have h3 := rat_div_le_div_of_nonneg_right
        (by
          have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg (ratSq_nonneg T2.R.M_w)
          (ratSq_nonneg pb1)); grind :
          921600 * u64 * ratSq T2.R.M_w * ratSq pb1 ≤
            2097152 * u64 * ratSq T2.R.M_w * ratSq pb1) hdenPos
      rw [heq] at h2; exact Rat.le_trans h2 h3
    unfold Tier2DualGapRegime.E_blk_dual_fp
    have hMh10 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hwMinPos := T2.R.hwMinPos
    have hδSqPos : 0 < ratSq T2.δ_sc := rat_mul_pos hδPos hδPos
    have hn1 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.M_h1 + T2.M_conj_t2 + 1) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)) (by grind)
    have hn2 : 0 ≤ (64 * (P.p : Rat) * u64 * ratSq T2.R.M_w * ratSq pb1) / T2.R.ρMin :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        have :=
        Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)) (ratSq_nonneg _)) (ratSq_nonneg _)) hρMin
    have hn3 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (ratSq T2.R.M_w + T2.R.M_w + T2.R.M_β +
      1) * eta64) / (T2.R.wMin * T2.R.ρMin * ratSq T2.δ_sc) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind)
        (by
          have := ratSq_nonneg T2.R.M_w; have := T2.R.hMw; have := T2.R.hMβ;
          grind)) (Rat.le_of_lt eta64_pos))
        (rat_mul_pos (rat_mul_pos hwMinPos hρMin) hδSqPos)
    have hn4 : 0 ≤ (65536 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β +
      1) * eta64) / (T2.R.wMin * T2.R.ρMin) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind)
        (by
          have := T2.R.hMw; have := T2.R.hMβ;
          grind)) (Rat.le_of_lt eta64_pos)) (rat_mul_pos hwMinPos hρMin)
    dsimp only [pb1] at ht1 ht2 hn2 ⊢; grind only
  have hEcoord : (T2.δ_conj_t2 + 16 * u64 * T2.M_conj_t2 + 4 * eta64) +
      (2 * u64 * T2.M_conj_t2 + T2.R.M_β * eta64) +
      (4 * ratSq (2 * T2.δ_w_v + 8 * u64 * (T2.M_w_v + T2.R.M_lam + T2.R.M_w * T2.R.M_β / T2.δ_sc) +
        8 * eta64)) / T2.R.ρMin ≤
      T2.E_coord_dual_fp := by
    unfold Tier2DualGapRegime.E_coord_dual_fp
    have hδcNN : 0 ≤ T2.δ_conj_t2 := by
      unfold Tier2DualGapRegime.δ_conj_t2 coordConjDeltaGen
      have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1;
        have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have := Rat.mul_nonneg T2.R.hMβ hδwv0
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (Rat.add_nonneg (Rat.mul_nonneg T2.R.hMβ (Rat.add_nonneg hMwv0 T2.R.hMlam))
        (Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)))
      have := Rat.mul_nonneg (by
        have := T2.R.hMβ; have := T2.R.hMρ;
        grind : 0 ≤ T2.R.M_β + T2.R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
      have := pow2Z_pos (-870); grind
    have hMconj0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconj0
    have := Rat.mul_nonneg T2.R.hMw (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg T2.R.hMβ (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hLipMul :=
    Rat.mul_le_mul_of_nonneg_left hLip (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
  have hDiffNN : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - T2.βstar j)) :=
    rangeSum_nonneg fun _ _ _ => ratSq_nonneg _
  have hCblkMul := Rat.mul_le_mul_of_nonneg_right hCblk hDiffNN
  have hEcoordMul := Rat.mul_le_mul_of_nonneg_left hEcoord (Rat.natCast_nonneg (a :=
    P.g1 gF - P.g0 gF))
  rw [hbpEq]; dsimp only [cConst] at hSum; grind only


#assert_std3 t2_sgl_act_usq_exit
#assert_std3 t2_sgl_act_try_shrink
#assert_std3 t2_sgl_act_final_gap

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2GroupSglActiveExit
