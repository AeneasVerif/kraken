/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2PrimalComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2PrimalUpperMath`: Tier-2 `P_hi` Rounding Arithmetic
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalComp
open LeanQbe.T.Examples.GrindCheckers.Common

public theorem u64_4_le_quarter : 4 * u64 ≤ 1 / 4 := by
  have h1 : 4 * u64 = pow2Z (-51) := by
    unfold u64;
      rw [show (-51 : Int) = ((2 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
  have h2 : (1 : Rat) / 4 = pow2Z (-2) := by
    rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind
  rw [h1, h2]; exact pow2Z_le_of_le (by omega)

/-! ## 1. Per-Coordinate L1 / Ridge & Final `P_hi` Arithmetic Helpers -/

public theorem t2_reg_l1_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {lamBit bBit regOld : BitVec 64}
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamBd : f64ValRat lamBit ≤ T2.R.M_lam)
    (hb0 : 0 ≤ f64ValRat bBit) (hbBd : f64ValRat bBit ≤ T2.R.M_β)
    (hregNN : 0 ≤ f64ValRat regOld) (hregUb : f64ValRat regOld ≤ (3 / 2) * (T2.M_reg_t2 + 1)) :
    (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    ∀ prod : BitVec 64,
      f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat prod →
      f64ValRat prod ≤ f64ValRat lamBit * f64ValRat bBit +
        4 * u64 * (f64ValRat lamBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 ∧
      ∀ reg1 : BitVec 64,
        f64ValRat regOld + f64ValRat prod ≤ f64ValRat reg1 →
        f64ValRat reg1 ≤ f64ValRat regOld + f64ValRat prod +
          4 * u64 * (f64ValRat regOld + f64ValRat prod).abs + 4 * eta64 →
        f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit ≤ f64ValRat reg1 ∧
        f64ValRat reg1 ≤ f64ValRat regOld + f64ValRat lamBit * f64ValRat bBit +
          20 * u64 * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64 := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLBle : T2.R.M_lam * T2.R.M_β ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 BwenBoxRegime.M_reg
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h1 := Rat.mul_nonneg T2.R.hMlam T2.R.hMβ
    have h2 := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
    have hm :=
      Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind : 0 ≤ T2.R.M_lam * T2.R.M_β +
      T2.R.M_ρ * ratSq T2.R.M_β)
    have hblk0 := hpb.2.2.2.2.2.2.2.2.2.2.1
    change _ ≤ (P.p : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) + T2.M_blk_reg
    grind only
  have hpNN := Rat.mul_nonneg hlam0 hb0
  have hpLe := rat_mul_le_mul_nn hlam0 hb0 hlamBd hbBd
  have hp950 : (f64ValRat lamBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hpNN]
    exact Rat.le_trans (Rat.le_trans hpLe hLBle) (Rat.le_trans hMreg363 (pow2Z_le_of_le (by omega)))
  refine ⟨hp950, fun prod hpGe hpLe' => ?_⟩
  rw [rat_abs_of_nn hpNN] at hpLe'
  have hu4 := u64_4_le_quarter
  have hsumNN : 0 ≤ f64ValRat regOld + f64ValRat prod := by grind only
  have hsumUb : f64ValRat regOld + f64ValRat prod ≤ 3 * (T2.M_reg_t2 + 1) + 4 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4 hpNN; grind only
  have hsum950 : (f64ValRat regOld + f64ValRat prod).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have he : 4 * eta64 ≤ pow2Z 363 := by
      unfold eta64; have h4 : 4 * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      rw [h4]; exact pow2Z_le_of_le (by omega)
    have h366 : pow2Z 366 = 8 * pow2Z 363 := by
      rw [show (366 : Int) = ((3 : Nat) : Int) + 363 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    have hpos := pow2Z_pos 363
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : 3 * (T2.M_reg_t2 + 1) + 4 * eta64 ≤
      pow2Z 366)
      (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun reg1 hrGe hrLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hrLe
  have huPos := u64_pos; have hePos := eta64_pos; have hMρ0 := T2.R.hMρ
  have h4p := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hpLe hLBle) (by grind : 0 ≤ 4 * u64)
  have h4p' : 4 * u64 * (f64ValRat lamBit * f64ValRat bBit) ≤ 4 * u64 * (T2.M_reg_t2 + 1) :=
    Rat.le_trans h4p (Rat.mul_le_mul_of_nonneg_left (by grind) (by grind : 0 ≤ 4 * u64))
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by grind : 0 ≤ 4 * u64)
  have hdist4 : 4 * u64 * (3 * (T2.M_reg_t2 + 1) + 4 * eta64) =
      12 * u64 * (T2.M_reg_t2 + 1) + 4 * u64 * (4 * eta64) := by grind
  rw [hdist4] at h4s
  have h4e : 4 * u64 * (4 * eta64) ≤ 4 * eta64 := by
    have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 4 * eta64); grind only
  have hMρE := Rat.mul_nonneg hMρ0 (Rat.le_of_lt hePos)
  have h12e : 4 * eta64 + 4 * eta64 + 4 * eta64 ≤ 12 * (T2.R.M_ρ + 1) * eta64 := by grind
  have h20u : 4 * u64 * (T2.M_reg_t2 + 1) + 12 * u64 * (T2.M_reg_t2 + 1) ≤ 20 * u64 * (T2.M_reg_t2 +
    1) := by
    have := Rat.mul_nonneg (Rat.le_of_lt huPos) (by grind : 0 ≤ T2.M_reg_t2 + 1); grind
  exact ⟨by grind only, by grind only⟩

public theorem t2_reg_rho_add_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {rhoBit bBit reg1 : BitVec 64}
    (hrho0 : 0 ≤ f64ValRat rhoBit) (hrhoBd : f64ValRat rhoBit ≤ T2.R.M_ρ)
    (hbBd : (f64ValRat bBit).abs ≤ T2.R.M_β)
    (hregNN : 0 ≤ f64ValRat reg1) (hregUb : f64ValRat reg1 ≤ 2 * (T2.M_reg_t2 + 1)) :
    (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 ∧
    ∀ b2 : BitVec 64,
      f64ValRat bBit * f64ValRat bBit ≤ f64ValRat b2 →
      f64ValRat b2 ≤ f64ValRat bBit * f64ValRat bBit +
        4 * u64 * (f64ValRat bBit * f64ValRat bBit).abs + 4 * eta64 →
      (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 ∧
      ∀ rb2 : BitVec 64,
        f64ValRat rhoBit * f64ValRat b2 ≤ f64ValRat rb2 →
        f64ValRat rb2 ≤ f64ValRat rhoBit * f64ValRat b2 +
          4 * u64 * (f64ValRat rhoBit * f64ValRat b2).abs + 4 * eta64 →
        ((1 / 2 : Rat) * f64ValRat rb2).abs ≤ pow2Z 950 ∧
        ∀ hrb2 : BitVec 64,
          (1 / 2 : Rat) * f64ValRat rb2 ≤ f64ValRat hrb2 →
          f64ValRat hrb2 ≤ (1 / 2 : Rat) * f64ValRat rb2 +
            4 * u64 * ((1 / 2 : Rat) * f64ValRat rb2).abs + 4 * eta64 →
          (f64ValRat reg1 + f64ValRat hrb2).abs ≤ pow2Z 950 ∧
          ∀ reg2 : BitVec 64,
            f64ValRat reg1 + f64ValRat hrb2 ≤ f64ValRat reg2 →
            f64ValRat reg2 ≤ f64ValRat reg1 + f64ValRat hrb2 +
              4 * u64 * (f64ValRat reg1 + f64ValRat hrb2).abs + 4 * eta64 →
            f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat reg2 ∧
            f64ValRat reg2 ≤ f64ValRat reg1 + (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) +
              28 * u64 * (T2.M_reg_t2 + 1) + 20 * (T2.R.M_ρ + 1) * eta64 := by
  have hpb := t2_pow2_bounds T2
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu4 := u64_4_le_quarter; have huPos := u64_pos; have hePos := eta64_pos
  have hRBle : T2.R.M_ρ * ratSq T2.R.M_β ≤ T2.M_reg_t2 := by
    unfold Tier2DualGapRegime.M_reg_t2 BwenBoxRegime.M_reg
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h1 := Rat.mul_nonneg T2.R.hMlam T2.R.hMβ
    have h2 := Rat.mul_nonneg T2.R.hMρ (ratSq_nonneg T2.R.M_β)
    have hm :=
      Rat.mul_le_mul_of_nonneg_right hp1 (by
      grind : 0 ≤ T2.R.M_lam * T2.R.M_β +
      T2.R.M_ρ * ratSq T2.R.M_β)
    have hblk0 := hpb.2.2.2.2.2.2.2.2.2.2.1
    change _ ≤ (P.p : Rat) * (T2.R.M_lam * T2.R.M_β + T2.R.M_ρ * ratSq T2.R.M_β) + T2.M_blk_reg
    grind only
  have hb2Le : ratSq (f64ValRat bBit) ≤ ratSq T2.R.M_β :=
    rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn T2.R.hMβ]; exact hbBd)
  have hMβ2_200 : ratSq T2.R.M_β ≤ pow2Z 200 := by
    unfold ratSq;
      exact pow2Z_mul_le_z T2.R.hMβ T2.R.hMβ T2.R.hNoOverflow.2.2.1 T2.R.hNoOverflow.2.2.1
      (by omega)
  have hb2NN : 0 ≤ f64ValRat bBit * f64ValRat bBit := ratSq_nonneg _
  have hb2_950 : (f64ValRat bBit * f64ValRat bBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hb2NN]
    exact Rat.le_trans hb2Le (Rat.le_trans hMβ2_200 (pow2Z_le_of_le (by omega)))
  refine ⟨hb2_950, fun b2 hb2Ge hb2Le' => ?_⟩
  rw [rat_abs_of_nn hb2NN] at hb2Le'
  have hb2NN' : 0 ≤ f64ValRat b2 := by grind only
  have hb2_202 : f64ValRat b2 ≤ pow2Z 202 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4 hb2NN
    have he : 4 * eta64 ≤ pow2Z 200 := by
      unfold eta64; have h4 : 4 * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      rw [h4]; exact pow2Z_le_of_le (by omega)
    have h202 : pow2Z 202 = 4 * pow2Z 200 := by
      rw [show (202 : Int) = ((2 : Nat) : Int) + 200 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have hpos := pow2Z_pos 200;
      have hb2_200 : f64ValRat bBit * f64ValRat bBit ≤ pow2Z 200 := Rat.le_trans hb2Le hMβ2_200
    grind only
  have hrb950 : (f64ValRat rhoBit * f64ValRat b2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (Rat.mul_nonneg hrho0 hb2NN')]
    have hm :=
      pow2Z_mul_le_z hrho0 hb2NN' (Rat.le_trans hrhoBd T2.R.hNoOverflow.2.2.2.2.1) hb2_202
      (by omega : (100 : Int) + 202 ≤ 302)
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  refine ⟨hrb950, fun rb2 hrbGe hrbLe => ?_⟩
  rw [rat_abs_of_nn (Rat.mul_nonneg hrho0 hb2NN')] at hrbLe
  have hrbNN : 0 ≤ f64ValRat rb2 := Rat.le_trans (Rat.mul_nonneg hrho0 hb2NN') hrbGe
  have hhalf950 : ((1 / 2 : Rat) * f64ValRat rb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn (by grind only)]
    have hm :=
      pow2Z_mul_le_z hrho0 hb2NN' (Rat.le_trans hrhoBd T2.R.hNoOverflow.2.2.2.2.1) hb2_202
      (by omega : (100 : Int) + 202 ≤ 302)
    have h1 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.mul_nonneg hrho0 hb2NN')
    have he : 4 * eta64 ≤ pow2Z 302 := by
      unfold eta64; have h4 : 4 * pow2Z (-1075) = pow2Z (-1073) := by
        rw [show (-1073 : Int) = ((2 : Nat) : Int) + (-1075) by omega, pow2Z_add, pow2Z_nat_eq 2];
          grind
      rw [h4]; exact pow2Z_le_of_le (by omega)
    have h304 : pow2Z 304 = 4 * pow2Z 302 := by
      rw [show (304 : Int) = ((2 : Nat) : Int) + 302 by omega, pow2Z_add, pow2Z_nat_eq 2]; grind
    have hpos := pow2Z_pos 302
    exact Rat.le_trans (by
      grind only : (1 / 2 : Rat) * f64ValRat rb2 ≤
      pow2Z 304) (pow2Z_le_of_le (by omega))
  refine ⟨hhalf950, fun hrb2 hGe hLe => ?_⟩
  rw [rat_abs_of_nn (by grind only : 0 ≤ (1 / 2 : Rat) * f64ValRat rb2)] at hLe
  have htermNN : 0 ≤ (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) :=
    Rat.mul_nonneg (by grind only) (ratSq_nonneg _)
  have htermLe : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ T2.M_reg_t2 := by
    have hm := rat_mul_le_mul_nn hrho0 (ratSq_nonneg _) hrhoBd hb2Le; grind only
  have hhrbUb : f64ValRat hrb2 ≤
      (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) + 13 * u64 * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64 := by
    have h1 : (f64ValRat rhoBit / 2) * f64ValRat b2 ≤
        (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
          2 * T2.R.M_ρ * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hb2Le' (by grind only : 0 ≤ f64ValRat rhoBit / 2)
      have hme :=
        Rat.mul_le_mul_of_nonneg_right (by grind only : f64ValRat rhoBit / 2 ≤ T2.R.M_ρ / 2)
        (by grind only : 0 ≤ 4 * eta64)
      unfold ratSq; grind only
    have h2 : (1 / 2 : Rat) * f64ValRat rb2 ≤
        (1 + 4 * u64) * ((f64ValRat rhoBit / 2) * f64ValRat b2) + 2 * eta64 := by grind only
    have h123 : (1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64)) ≤ 1 + 13 * u64 := by
      have h256 : 256 * u64 ≤ 1 := by
        have h1' : 256 * u64 = pow2Z (-45) := by
          unfold u64;
            rw [show (-45 : Int) = ((8 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 8];
            grind
        rw [h1', ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hu2 : 64 * (u64 * u64) ≤ u64 / 4 := by
        have := Rat.mul_le_mul_of_nonneg_right h256 (Rat.le_of_lt huPos); grind only
      have hu3 : 64 * (u64 * u64 * u64) ≤ u64 / 4 := by
        have hnn := Rat.mul_nonneg (Rat.le_of_lt huPos) (Rat.le_of_lt huPos)
        have := Rat.mul_le_mul_of_nonneg_right (by grind only : u64 ≤ 1) hnn; grind only
      have hexp : (1 + 4 * u64) * ((1 + 4 * u64) * (1 + 4 * u64)) =
          1 + 12 * u64 + 48 * (u64 * u64) + 64 * (u64 * u64 * u64) := by grind
      have hnn2 := Rat.mul_nonneg (Rat.le_of_lt huPos) (Rat.le_of_lt huPos)
      grind only
    have hs1 := Rat.mul_le_mul_of_nonneg_left h1 (by grind only : 0 ≤ 1 + 4 * u64)
    have hs2 := Rat.mul_le_mul_of_nonneg_left (by
      grind only : (1 / 2 : Rat) * f64ValRat rb2 ≤
      (1 + 4 * u64) * ((1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
        2 * T2.R.M_ρ * eta64) + 2 * eta64) (by grind only : 0 ≤ 1 + 4 * u64)
    have hmT := Rat.mul_le_mul_of_nonneg_right h123 htermNN
    have hm13 := Rat.mul_le_mul_of_nonneg_left htermLe (by grind only : 0 ≤ 13 * u64)
    have h12 : (1 + 4 * u64) * (1 + 4 * u64) ≤ 2 := by
      have := Rat.mul_le_mul_of_nonneg_right hu4 (by grind only : 0 ≤ 4 * u64); grind only
    have heA := Rat.mul_le_mul_of_nonneg_right h12 (Rat.mul_nonneg (by
      have := T2.R.hMρ;
      grind : 0 ≤ 2 * T2.R.M_ρ) (Rat.le_of_lt hePos))
    have heB :=
      Rat.mul_le_mul_of_nonneg_right (by grind only : 1 + 4 * u64 ≤ 2) (by
      grind only : 0 ≤
      2 * eta64)
    have hMρE := Rat.mul_nonneg T2.R.hMρ (Rat.le_of_lt hePos)
    have hdist : (1 +
      4 * u64) * ((1 +
      4 * u64) * ((1 + 4 * u64) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
        2 * T2.R.M_ρ * eta64) + 2 * eta64) =
        ((1 + 4 * u64) * ((1 + 4 * u64) * (1 +
          4 * u64))) * ((f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit)) +
        ((1 + 4 * u64) * (1 + 4 * u64)) * (2 * T2.R.M_ρ * eta64) +
          (1 + 4 * u64) * (2 * eta64) := by grind
    rw [hdist] at hs2; grind only
  have hsumNN : 0 ≤ f64ValRat reg1 + f64ValRat hrb2 := by
    have h1 : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat hrb2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hb2Ge hrho0; unfold ratSq; grind only
    grind only
  have hsumUb : f64ValRat reg1 + f64ValRat hrb2 ≤ (7 / 2) * (T2.M_reg_t2 + 1) +
    12 * (T2.R.M_ρ + 1) * eta64 := by
    have h13 : 13 * u64 ≤ 1 / 2 := by
      have h1 : 16 * u64 = pow2Z (-49) := by
        unfold u64;
          rw [show (-49 : Int) = ((4 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 4];
          grind
      have h2 := pow2Z_le_of_le (show (-49 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at h2;
        grind only
    have hm := Rat.mul_le_mul_of_nonneg_right h13 (by grind only : 0 ≤ T2.M_reg_t2 + 1)
    grind only
  have hsum950 : (f64ValRat reg1 + f64ValRat hrb2).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 363 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hMρ1 : 12 * (T2.R.M_ρ + 1) * eta64 ≤ pow2Z 363 := by
      have h1' : (1 : Rat) ≤ pow2Z 100 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hs := pow2Z_sum_le_z (k := 100) (c :=
        101) T2.R.hNoOverflow.2.2.2.2.1 h1' (by omega) (by omega) (by omega)
      have h12 : 12 * (T2.R.M_ρ + 1) ≤ pow2Z 105 := by
        have := Rat.mul_le_mul_of_nonneg_left hs (by decide : (0 : Rat) ≤ 12)
        have h105 : (16 : Rat) * pow2Z 101 = pow2Z 105 := by
          rw [show (105 : Int) = ((4 : Nat) : Int) + 101 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
        have hpos := pow2Z_pos 101; grind only
      exact pow2Z_mul_le_z (by
        have := T2.R.hMρ;
        grind) (Rat.le_of_lt hePos) h12 eta64_le_pow2Z_z (by omega)
    have h366 : pow2Z 366 = 8 * pow2Z 363 := by
      rw [show (366 : Int) = ((3 : Nat) : Int) + 363 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    have hpos := pow2Z_pos 363
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : (7 / 2) * (T2.M_reg_t2 + 1) +
      12 * (T2.R.M_ρ + 1) * eta64 ≤ pow2Z 366)
      (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun reg2 hrGe hrLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hrLe
  have h1 : (f64ValRat rhoBit / 2) * ratSq (f64ValRat bBit) ≤ f64ValRat hrb2 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hb2Ge hrho0; unfold ratSq; grind only
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by grind only : 0 ≤ 4 * u64)
  have hdist4 : 4 * u64 * ((7 / 2) * (T2.M_reg_t2 + 1) + 12 * (T2.R.M_ρ + 1) * eta64) =
      14 * u64 * (T2.M_reg_t2 + 1) + 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) := by grind
  rw [hdist4] at h4s
  have h4e : 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) ≤ 4 * (T2.R.M_ρ + 1) * eta64 := by
    have h1' : 48 * u64 ≤ 4 := by
      have h64 : 64 * u64 = pow2Z (-47) := by
        unfold u64;
          rw [show (-47 : Int) = ((6 : Nat) : Int) + (-53) by omega, pow2Z_add, pow2Z_nat_eq 6];
          grind
      have hle := pow2Z_le_of_le (show (-47 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind only
    have := Rat.mul_le_mul_of_nonneg_right h1' (Rat.mul_nonneg (by
      have := T2.R.hMρ;
      grind : 0 ≤ T2.R.M_ρ + 1) (Rat.le_of_lt hePos))
    have heq : 4 * u64 * (12 * (T2.R.M_ρ + 1) * eta64) =
      48 * u64 * ((T2.R.M_ρ + 1) * eta64) := by grind
    rw [heq]; grind only
  have hMρE := Rat.mul_nonneg T2.R.hMρ (Rat.le_of_lt hePos)
  have h4e' : 4 * eta64 ≤ 4 * (T2.R.M_ρ + 1) * eta64 := by grind
  have h28u : 13 * u64 * (T2.M_reg_t2 + 1) + 14 * u64 * (T2.M_reg_t2 + 1) ≤
    28 * u64 * (T2.M_reg_t2 + 1) := by
    have := Rat.mul_nonneg (Rat.le_of_lt huPos) (by grind : 0 ≤ T2.M_reg_t2 + 1); grind
  exact ⟨by grind only, by grind only⟩

public theorem t2_tight_normBounds {P : UnifiedProb} (β : RVec P.p) :
    P.NormBounds β (fun k => rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)) := fun k => by
  refine ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, ?_⟩
  have aux : ∀ m, P.g0 k ≤ m → m ≤ P.p →
      rangeSum (P.g0 k) m (fun c => ratSq (β c)) ≤ ratSq (rangeSum (P.g0 k) m (fun c =>
        (β c).abs)) := by
    intro m hle hmp; induction m with
    | zero =>
      have h0 : P.g0 k = 0 := by omega
      rw [h0, rangeSum_empty, rangeSum_empty]; unfold ratSq; grind
    | succ m ih =>
      by_cases heq : P.g0 k = m + 1
      · rw [heq, rangeSum_empty, rangeSum_empty]; unfold ratSq; grind
      · rw [rangeSum_step (by omega) (by omega), rangeSum_step (by omega) (by omega)]
        have hp := ih (by omega) (by omega)
        have h1 : 0 ≤ rangeSum (P.g0 k) m (fun c => (β c).abs) := rangeSum_nonneg fun _ _ _ =>
          rat_abs_nonneg _
        have h2 : 0 ≤ (β ⟨m, by omega⟩).abs := rat_abs_nonneg _
        have hc := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) h1) h2
        have hs : ratSq (β ⟨m, by omega⟩) = ratSq ((β ⟨m, by omega⟩).abs) := (rat_abs_sq _).symm
        unfold ratSq at hp hs ⊢; grind only
  exact aux (P.g1 k) (Nat.le_of_lt (P.hgPtrMono k)) (P.g1_le_p k)

public theorem t2_final_P_hi_step {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    {β : RVec P.p} (hBox : P.BoxFeas β) {fit_hi reg_hi : BitVec 64}
    (hFitLo : (1 / 2) * normSq (P.res β) ≤ f64ValRat fit_hi)
    (hFitUb : f64ValRat fit_hi ≤ (1 / 2) * normSq (P.res β) +
      128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
      128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) * (T2.boxReg.M_r +
        1) * eta64)
    (hRegSnd : ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
      finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) ≤ f64ValRat reg_hi)
    (hRegUb : ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
      f64ValRat reg_hi ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (s' k)) +
        (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
        (P.effNg : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
          128 * (T2.R.M_w + T2.R.M_β + 1) * eta64)) :
    (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 ∧
    ∀ pHi : BitVec 64,
      f64ValRat fit_hi + f64ValRat reg_hi ≤ f64ValRat pHi →
      f64ValRat pHi ≤ f64ValRat fit_hi + f64ValRat reg_hi +
        4 * u64 * (f64ValRat fit_hi + f64ValRat reg_hi).abs + 4 * eta64 →
      ∃ sβ : Fin P.effNg → Rat,
        P.NormBounds β sβ ∧
        P.unifiedObj β sβ ≤ f64ValRat pHi ∧
        ∀ s' : Fin P.effNg → Rat, P.NormBounds β s' →
          f64ValRat pHi ≤ P.unifiedObj β s' + T2.E_primal_t2 := by
  have hpb := t2_pow2_bounds T2
  have hMr221 := hpb.1
  have hMreg0 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMreg363 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hn.2
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hMfit462 : T2.boxReg.M_fit ≤ pow2Z 462 := by
    unfold BwenBoxRegime.M_fit
    have hsq : ratSq T2.boxReg.M_r ≤ pow2Z 442 := by
      unfold ratSq;
        exact pow2Z_mul_le_z T2.boxReg.M_r_nonneg T2.boxReg.M_r_nonneg hMr221 hMr221 (by omega)
    exact pow2Z_mul_le_z Rat.natCast_nonneg (ratSq_nonneg _) hn20 hsq (by omega)
  have hFitBd : (1 / 2) * normSq (P.res β) ≤ T2.boxReg.M_fit := by
    have hres : ∀ i : Fin P.n, (P.res β i).abs ≤ T2.boxReg.M_r := fun i => by
      have h1 := rat_abs_add_le (P.y i) (-(finSum fun j : Fin P.p => P.X i j * β j))
      rw [rat_abs_neg, show P.y i + -(finSum fun j : Fin P.p => P.X i j * β j) = P.res β i by
        unfold UnifiedProb.res UnifiedProb.matVec vecSub; grind] at h1
      have h2 : (finSum fun j : Fin P.p =>
        P.X i j * β j).abs ≤ (P.p : Rat) * T2.R.M_X * T2.R.M_β := by
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => P.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => T2.R.M_X * T2.R.M_β) :=
          finSum_le fun j => by
            rw [rat_abs_mul]
            exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) (T2.R.hX i j)
              (t2_pen_coord_bd T2 hBox j).1
        rw [finSum_const] at hb; grind
      have hy := T2.R.hy i; unfold BwenBoxRegime.M_r;
        change (P.res β i).abs ≤ T2.R.M_y + (P.p : Rat) * T2.R.M_X * T2.R.M_β; grind
    have hns : normSq (P.res β) ≤ T2.boxReg.M_fit := by
      unfold normSq BwenBoxRegime.M_fit; rw [← finSum_const (n := P.n)]
      exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn T2.boxReg.M_r_nonneg];
        exact hres i)
    have hnn := normSq_nonneg (P.res β); grind only
  have hTightNB := t2_tight_normBounds β
  have hRegBd : finSum (fun k : Fin P.effNg =>
      P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs))) ≤ T2.M_reg_t2 := by
    have h := (t2_prefix_blockPen_le_M_reg T2 hBox P.effNg).2
    have hc : finSum (fun k : Fin P.effNg => if k.val < P.effNg then
        P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)) else 0) =
        finSum (fun k : Fin P.effNg =>
          P.blockPen k β (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs))) :=
      finSum_congr fun k => by simp [k.isLt]
    rwa [hc] at h
  have heffLeP : (P.effNg : Rat) ≤ (P.p : Rat) := by
    have hle : P.effNg ≤ P.p := by
      unfold UnifiedProb.effNg; have := P.hp.1; have := P.hng;
      split <;> omega
    exact Rat.natCast_le_natCast.mpr hle
  have hsmall := t2_reg_err_small T2
  have hRegUbTight := hRegUb _ hTightNB
  have hRegMax : f64ValRat reg_hi ≤ T2.M_reg_t2 + (1 / 2) * (T2.M_reg_t2 + 1) := by
    have hm := Rat.mul_le_mul_of_nonneg_right heffLeP hsmall.1; grind only
  have h128np : 128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
    have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hs := pow2Z_sum_le_z (k := 21) (c := 22)
      (pow2Z_sum_le_z (k := 20) (c :=
        21) hn20 hp20 (by omega) (by omega) (by omega)) h1 (by omega) (by omega) (by omega)
    have h128 : 128 * ((P.n : Rat) + (P.p : Rat) + 1) ≤ pow2Z 29 := by
      have := Rat.mul_le_mul_of_nonneg_left hs (by decide : (0 : Rat) ≤ 128)
      have h29 : (128 : Rat) * pow2Z 22 = pow2Z 29 := by
        rw [show (29 : Int) = ((7 : Nat) : Int) + 22 by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
      grind only
    have hm := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.n);
      have := Rat.natCast_nonneg (a := P.p); grind)
      (Rat.le_of_lt u64_pos) h128 u64_le_pow2Z_z (by omega : (29 : Int) + (-53) ≤ -24)
    have hq : pow2Z (-24) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind only
  have hFitEta1 : 128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
      (T2.boxReg.M_r + 1) * eta64 ≤ 1 / 4 := by
    have hnp : (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 ≤ pow2Z 42 := by
      have hm :=
        pow2Z_mul_le_z Rat.natCast_nonneg Rat.natCast_nonneg hn20 hp20 (by
        omega : (20 : Int) + 20 ≤
        40)
      have h1 : (1 : Rat) ≤ pow2Z 40 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have s1 := pow2Z_sum_le_z (k := 40) (c :=
        41) hm (Rat.le_trans hn20 (pow2Z_le_of_le (a := 20) (b :=
        40) (by omega))) (by omega) (by omega) (by omega)
      have s2 := pow2Z_sum_le_z (k := 40) (c :=
        41) (Rat.le_trans hp20 (pow2Z_le_of_le (a := 20) (b :=
        40) (by omega))) h1 (by omega) (by omega) (by omega)
      have s3 := pow2Z_sum_le_z (k := 41) (c := 42) s1 s2 (by omega) (by omega) (by omega)
      grind only
    have hMr1 : T2.boxReg.M_r + 1 ≤ pow2Z 222 := by
      have h1 : (1 : Rat) ≤ pow2Z 221 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      exact pow2Z_sum_le_z (k := 221) (c := 222) hMr221 h1 (by omega) (by omega) (by omega)
    have hnn1 : 0 ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.p))
      have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind
    have hnn2 : 0 ≤ T2.boxReg.M_r + 1 := by have := T2.boxReg.M_r_nonneg; grind
    have hm1 := pow2Z_mul_le_z hnn1 hnn2 hnp hMr1 (by omega : (42 : Int) + 222 ≤ 264)
    have h128 : 128 * (((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) +
      1) * (T2.boxReg.M_r + 1)) ≤ pow2Z 271 := by
      have := Rat.mul_le_mul_of_nonneg_left hm1 (by decide : (0 : Rat) ≤ 128)
      have h271 : (128 : Rat) * pow2Z 264 = pow2Z 271 := by
        rw [show (271 : Int) = ((7 : Nat) : Int) + 264 by omega, pow2Z_add, pow2Z_nat_eq 7]; grind
      grind only
    have hfe :=
      pow2Z_mul_le_z (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 128) (Rat.mul_nonneg hnn1 hnn2))
      (Rat.le_of_lt eta64_pos) h128 eta64_le_pow2Z_z (by omega : (271 : Int) + (-1075) ≤ -804)
    have hq : pow2Z (-804) ≤ 1 / 4 := by
      rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) = -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind]
      exact pow2Z_le_of_le (by omega)
    grind only
  have hFitMax : f64ValRat fit_hi ≤ (5 / 4) * T2.boxReg.M_fit + 1 / 4 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h128np T2.boxReg.M_fit_nonneg; grind only
  obtain ⟨sβ, hsβNB, hsβLe⟩ := hRegSnd
  have hsumNN : 0 ≤ f64ValRat fit_hi + f64ValRat reg_hi := by
    have hns := normSq_nonneg (P.res β)
    have hbpNN : 0 ≤ finSum (fun k : Fin P.effNg => P.blockPen k β (sβ k)) :=
      finSum_nonneg fun k => by
        have h1 : 0 ≤ rangeSum (P.g0 k) (P.g1 k) (fun c => P.penCoord c (β c)) :=
          rangeSum_nonneg fun c _ _ => (t2_pen_coord_bd T2 hBox c).2.1
        unfold UnifiedProb.blockPen; cases P.gKind k with
        | bwen => exact h1
        | elitist =>
          have := Rat.mul_nonneg (by have := P.hgWeight k; grind : 0 ≤ P.gWeight k / 2)
            (ratSq_nonneg (rangeSum (P.g0 k) (P.g1 k) (fun c => (β c).abs)))
          grind only
        | groupSgl =>
          have := Rat.mul_nonneg (P.hgWeight k) (hsβNB k).1; grind only
    grind only
  have hsumUb : f64ValRat fit_hi + f64ValRat reg_hi ≤ 2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1) := by
    have := T2.boxReg.M_fit_nonneg; grind only
  have hsum950 : (f64ValRat fit_hi + f64ValRat reg_hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_of_nn hsumNN]
    have h1 : (1 : Rat) ≤ pow2Z 462 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h363 : T2.M_reg_t2 ≤ pow2Z 462 := Rat.le_trans hMreg363 (pow2Z_le_of_le (by omega))
    have h465 : pow2Z 465 = 8 * pow2Z 462 := by
      rw [show (465 : Int) = ((3 : Nat) : Int) + 462 by omega, pow2Z_add, pow2Z_nat_eq 3]; grind
    have hpos := pow2Z_pos 462
    exact Rat.le_trans hsumUb (Rat.le_trans (by
      grind only : 2 * (T2.boxReg.M_fit + T2.M_reg_t2 +
      1) ≤ pow2Z 465)
      (pow2Z_le_of_le (by omega)))
  refine ⟨hsum950, fun pHi hpGe hpLe => ?_⟩
  rw [rat_abs_of_nn hsumNN] at hpLe
  refine ⟨sβ, hsβNB, by unfold UnifiedProb.unifiedObj; grind only, fun s' hs'NB => ?_⟩
  have hRegS' := hRegUb s' hs'NB
  have h4s := Rat.mul_le_mul_of_nonneg_left hsumUb (by have := u64_pos; grind : 0 ≤ 4 * u64)
  unfold Tier2DualGapRegime.E_primal_t2 BwenBoxRegime.E_primal_hi UnifiedProb.unifiedObj
  have hnpNN : 0 ≤ (P.n : Rat) + (P.p : Rat) + 1 := by
    have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind
  have hnppNN : 0 ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.p))
    have := Rat.natCast_nonneg (a := P.n); have := Rat.natCast_nonneg (a := P.p); grind
  have hFitTerm : (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 * T2.boxReg.M_fit ≤
      512 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * (T2.boxReg.M_fit + T2.boxReg.M_reg) := by
    have hA : (128 * ((P.n : Rat) + (P.p : Rat) + 1) + 8) * u64 ≤ 512 * ((P.n : Rat) + (P.p : Rat) +
      1) * u64 :=
      Rat.mul_le_mul_of_nonneg_right (by
        have := Rat.natCast_nonneg (a := P.n);
        have := Rat.natCast_nonneg (a := P.p); grind) (Rat.le_of_lt u64_pos)
    have hB : T2.boxReg.M_fit ≤ T2.boxReg.M_fit + T2.boxReg.M_reg := by
      have := T2.boxReg.M_reg_nonneg; grind
    exact rat_mul_le_mul_nn (Rat.mul_nonneg (by grind) (Rat.le_of_lt u64_pos))
      T2.boxReg.M_fit_nonneg hA hB
  have hRegTerm : (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) +
    8) * u64 * (T2.M_reg_t2 + 1) ≤
      256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) := by
    have hpN := Rat.natCast_nonneg (a := P.p)
    have hpoly : 48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8 ≤
        256 * ((P.p : Rat) + 1) * ((P.p : Rat) + 1) := by
      have hsq : 0 ≤ (P.p : Rat) * (P.p : Rat) := Rat.mul_nonneg hpN hpN; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hpoly (Rat.le_of_lt u64_pos)
    exact Rat.mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ T2.M_reg_t2 + 1)
  have hEta1 : 128 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) * (T2.boxReg.M_r +
    1) * eta64 +
      (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64) ≤
      512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) *
        (T2.boxReg.M_r + T2.boxReg.M_ρ + 1) * eta64 := by
    have hA : (P.p : Rat) ≤ (P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a := P.p))
      have := Rat.natCast_nonneg (a := P.n); grind
    have hB := Rat.mul_le_mul_of_nonneg_right hA (Rat.mul_nonneg (by
      have := T2.R.hMρ;
      grind : 0 ≤ 32 * (T2.R.M_ρ + 1)) (Rat.le_of_lt eta64_pos))
    have hC : 128 * (T2.boxReg.M_r + 1) + 32 * (T2.R.M_ρ + 1) ≤ 512 * (T2.boxReg.M_r + T2.R.M_ρ +
      1) := by
      have := T2.boxReg.M_r_nonneg; have := T2.R.hMρ; grind
    have hD :=
      Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hC (Rat.le_of_lt eta64_pos))
      hnppNN
    change _ ≤ 512 * ((P.n : Rat) * (P.p : Rat) + (P.n : Rat) + (P.p : Rat) + 1) * (T2.boxReg.M_r +
      T2.R.M_ρ + 1) * eta64
    grind only
  have hEta2 : (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 4 * eta64 ≤
      256 * ((P.p : Rat) + 1) * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
    have h1 : 0 ≤ T2.R.M_w + T2.R.M_β + 1 := by have := T2.R.hMw; have := T2.R.hMβ; grind
    have h2 : 4 * eta64 ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) * eta64 := by
      have h4le : (4 : Rat) ≤ 128 * (T2.R.M_w + T2.R.M_β + 1) := by
        have := T2.R.hMw;
        have := T2.R.hMβ; grind
      exact Rat.mul_le_mul_of_nonneg_right h4le (Rat.le_of_lt eta64_pos)
    have h3 := Rat.mul_le_mul_of_nonneg_right (by
      have := Rat.natCast_nonneg (a := P.p); grind :
      128 * (P.p : Rat) + 128 ≤
        256 * ((P.p : Rat) + 1)) (Rat.mul_nonneg h1 (Rat.le_of_lt eta64_pos))
    grind only
  have hdist4 : 4 * u64 * (2 * (T2.boxReg.M_fit + T2.M_reg_t2 + 1)) =
      8 * u64 * T2.boxReg.M_fit + 8 * u64 * (T2.M_reg_t2 + 1) := by grind
  rw [hdist4] at h4s
  have heffReg := Rat.mul_le_mul_of_nonneg_right heffLeP hsmall.1
  have h128p : (P.p : Rat) * (48 * u64 * (T2.M_reg_t2 + 1) + 32 * (T2.R.M_ρ + 1) * eta64) +
      (P.p : Rat) * (128 * ((P.p : Rat) + 1) * u64 * (T2.M_reg_t2 + 1) +
        128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) + 8 * u64 * (T2.M_reg_t2 + 1) =
      (48 * (P.p : Rat) + 128 * (P.p : Rat) * ((P.p : Rat) + 1) + 8) * u64 * (T2.M_reg_t2 + 1) +
      (P.p : Rat) * (32 * (T2.R.M_ρ + 1) * eta64) +
      (P.p : Rat) * (128 * (T2.R.M_w + T2.R.M_β + 1) * eta64) := by grind
  have hFitDist : 128 * ((P.n : Rat) + (P.p : Rat) + 1) * u64 * T2.boxReg.M_fit +
      8 * u64 * T2.boxReg.M_fit = (128 * ((P.n : Rat) + (P.p : Rat) + 1) +
        8) * u64 * T2.boxReg.M_fit := by grind
  grind only


#assert_std3 t2_final_P_hi_step

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2PrimalUpperMath
