/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.DualGap.DualLowerCompMath`: Pure Bounds for `DualLowerComp` (`<= std3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure Bounds for `bwen_group_conj_hi` & `bwen_dual_lower` -/

private theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 := by
  have h51 : 4 * u64 = pow2Z (-51) := by
    unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
      show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
  have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
    rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
  rw [h51, h8]; exact pow2Z_le_of_le (by omega)

public theorem regime_M_rHat_le_422 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_rHat ≤ pow2Z 422 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind
  have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h29 : 16 * pow2Z (-33) = pow2Z (-29) := by
      rw [show (-29 : Int) = ((4 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (-29 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
    have := pow2Z_pos (-33); grind
  have hm1 := Rat.mul_le_mul_of_nonneg_right hpu R.M_r_nonneg
  have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h52 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
      rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 3]
      grind
    have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ 420 by omega)
    have := pow2Z_pos (-1055); grind
  have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
  have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
  have := pow2Z_pos 420
  unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax; grind

private theorem regime_M_conj_le_868 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_conj ≤ pow2Z 868 ∧ R.M_dfit ≤ pow2Z 866 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hMrH := regime_M_rHat_le_422 R
  have hMdv : R.M_dual_v ≤ pow2Z 642 := by
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) R.hMX hn20 R.hNoOverflow.1
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.M_rHat_nonneg h1 hMrH
    rwa [← pow2Z_add] at h2
  have hMconj : R.M_conj ≤ pow2Z 868 := by
    have hlam : R.M_lam ≤ pow2Z 642 :=
      Rat.le_trans R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega))
    have h643 : pow2Z 643 = 2 * pow2Z 642 := pow2Z_add_one 642
    have h1 := rat_mul_le_mul R.hMβ (by have := R.M_dual_v_nonneg; have := R.hMlam; grind)
      R.hNoOverflow.2.2.1 (by grind : R.M_dual_v + R.M_lam ≤ pow2Z 643)
    rw [← pow2Z_add] at h1
    have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have h2 := rat_mul_le_mul R.hMρ (ratSq_nonneg R.M_β) R.hNoOverflow.2.2.2.2.1 hB2
    rw [← pow2Z_add] at h2
    have h600 : pow2Z 600 ≤ pow2Z 843 := pow2Z_le_of_le (by omega)
    have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843
    have hIn : R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β ≤ pow2Z 844 := by grind
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := p))
      (by have := Rat.mul_nonneg R.hMβ
            (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
          have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind) hp20 hIn
    rw [← pow2Z_add] at h3
    exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  have hMdfit : R.M_dfit ≤ pow2Z 866 := by
    have h1 := rat_mul_le_mul R.hMy R.M_rHat_nonneg R.hNoOverflow.2.1 hMrH; rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul R.M_rHat_nonneg R.M_rHat_nonneg hMrH hMrH; rw [← pow2Z_add] at h2
    have h622 : pow2Z 622 ≤ pow2Z 844 := pow2Z_le_of_le (by omega)
    have h845 : pow2Z 845 = 2 * pow2Z 844 := pow2Z_add_one 844
    have hIn : R.M_y * R.M_rHat + ratSq R.M_rHat ≤ pow2Z 845 := by unfold ratSq; grind
    have h3 := rat_mul_le_mul (Rat.natCast_nonneg (a := n))
      (by have := Rat.mul_nonneg R.hMy R.M_rHat_nonneg; have :=
        ratSq_nonneg R.M_rHat; grind) hn20 hIn
    rw [← pow2Z_add] at h3
    exact Rat.le_trans h3 (pow2Z_le_of_le (by omega))
  exact ⟨hMconj, hMdfit⟩

/-- Pure square-root-free square upper bound directly from `f64SqrtHiCompSpec`! -/
private theorem f64Sqrt_sq_ub {x r : BitVec 64}
    (hxNN : 0 ≤ f64ValRat x) (hrNN : 0 ≤ f64ValRat r)
    (hSqrtUb : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) :
    ratSq (f64ValRat r) ≤ (5 / 4) * f64ValRat x + 256 * eta64 := by
  by_cases hle : ratSq (f64ValRat r) ≤ (5 / 4) * f64ValRat x + 256 * eta64
  · exact hle
  · exfalso
    let B : Rat := (15 / 16) * f64ValRat r
    have hB0 : 0 ≤ B := by dsimp only [B]; grind
    have hBsq : f64ValRat x ≤ ratSq B := by
      have heq : ratSq B = (225 / 256) * ratSq (f64ValRat r) := by
        dsimp only [B]; unfold ratSq; grind
      have := eta64_pos; rw [heq]; grind
    have hrLe := hSqrtUb B hB0 hBsq
    have hu8 : 8 * u64 ≤ (1 : Rat) / 30 := by
      have h50 : 8 * u64 = pow2Z (-50) := by
        unfold u64; rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 3]; grind
      have h32 : (1 : Rat) / 32 = pow2Z (-5) := by
        rw [show (-5 : Int) = -(5 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 5]; grind
      have hle' := pow2Z_le_of_le (show (-50 : Int) ≤ -5 by omega); rw [← h50, ← h32] at hle'; grind
    have hcoeff : (1 + 8 * u64) * (15 / 16) ≤ (31 : Rat) / 32 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right hcoeff hrNN
    have hrSmall : f64ValRat r ≤ 256 * eta64 := by dsimp only [B] at hrLe; grind
    have hsqSmall : ratSq (f64ValRat r) ≤ 256 * eta64 := by
      have h1 := rat_mul_le_mul hrNN hrNN hrSmall hrSmall
      have h256e : 256 * eta64 ≤ 1 := by
        have h1067 : 256 * eta64 = pow2Z (-1067) := by
          unfold eta64; rw [show (-1067 : Int) = ((8 : Nat) : Int) + (-1075) by omega,
            pow2Z_add, pow2Z_ofNat_eq 8]; grind
        rw [h1067, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right h256e (by have := eta64_pos; grind : 0 ≤ 256 * eta64)
      unfold ratSq; grind
    grind

/-- Pre-loop scalar chain bounds for `bwen_group_conj_hi_comp_wp`. -/
public theorem grpComp_scalar_chain {n : Nat} {M_rHat : Rat} {tauHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hMrH0 : 0 ≤ M_rHat) (hMrH422 : M_rHat ≤ pow2Z 422)
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64) :
    ((n : Rat) * u64).abs ≤ pow2Z 950 ∧
    ((n : Rat) * (2 * eta64)).abs ≤ pow2Z 950 ∧
    ∀ nuHi : BitVec 64,
      (n : Rat) * u64 ≤ f64ValRat nuHi →
      f64ValRat nuHi ≤ (n : Rat) * u64 + 4 * u64 * ((n : Rat) * u64).abs + 4 * eta64 →
      (1 - f64ValRat nuHi).abs ≤ pow2Z 950 ∧
      ∀ denomLo : BitVec 64,
        1 - f64ValRat nuHi - 4 * u64 * (1 - f64ValRat nuHi).abs - 4 * eta64 ≤ f64ValRat denomLo →
        f64ValRat denomLo ≤ 1 - f64ValRat nuHi →
        (3 : Rat) / 4 ≤ f64ValRat denomLo ∧
        (f64ValRat nuHi / f64ValRat denomLo).abs ≤ pow2Z 950 ∧
        ∀ coeffHi : BitVec 64,
          f64ValRat nuHi / f64ValRat denomLo ≤ f64ValRat coeffHi →
          f64ValRat coeffHi ≤ f64ValRat nuHi / f64ValRat denomLo +
            4 * u64 * (f64ValRat nuHi / f64ValRat denomLo).abs + 4 * eta64 →
          0 ≤ f64ValRat coeffHi ∧ f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 ∧
          (1 - f64ValRat coeffHi).abs ≤ pow2Z 950 ∧
          (f64ValRat coeffHi * f64ValRat tauHi).abs ≤ pow2Z 950 ∧
          ∀ nEtaHi : BitVec 64,
            (n : Rat) * (2 * eta64) ≤ f64ValRat nEtaHi →
            f64ValRat nEtaHi ≤ (n : Rat) * (2 * eta64) +
              4 * u64 * ((n : Rat) * (2 * eta64)).abs + 4 * eta64 →
            (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 950 ∧
            ∀ etaN : BitVec 64,
              f64ValRat nEtaHi / f64ValRat denomLo ≤ f64ValRat etaN →
              f64ValRat etaN ≤ f64ValRat nEtaHi / f64ValRat denomLo +
                4 * u64 * (f64ValRat nEtaHi / f64ValRat denomLo).abs + 4 * eta64 →
              0 ≤ f64ValRat etaN ∧ f64ValRat etaN ≤ 14 * (n : Rat) * eta64 ∧
              f64ValRat etaN ≤ pow2Z 450 ∧
              ∀ oneMcLo : BitVec 64,
                1 - f64ValRat coeffHi - 4 * u64 * (1 - f64ValRat coeffHi).abs - 4 * eta64 ≤
                  f64ValRat oneMcLo →
                f64ValRat oneMcLo ≤ 1 - f64ValRat coeffHi →
                (3 : Rat) / 4 ≤ f64ValRat oneMcLo ∧
                (1 / f64ValRat oneMcLo).abs ≤ pow2Z 950 ∧
                ∀ inv1mcHi : BitVec 64,
                  1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi →
                  f64ValRat inv1mcHi ≤ 1 / f64ValRat oneMcLo +
                    4 * u64 * (1 / f64ValRat oneMcLo).abs + 4 * eta64 →
                  0 ≤ f64ValRat inv1mcHi ∧ f64ValRat inv1mcHi ≤ (3 : Rat) / 2 ∧
                  ∀ ctHi : BitVec 64,
                    f64ValRat coeffHi * f64ValRat tauHi ≤ f64ValRat ctHi →
                    f64ValRat ctHi ≤ f64ValRat coeffHi * f64ValRat tauHi +
                      4 * u64 * (f64ValRat coeffHi * f64ValRat tauHi).abs + 4 * eta64 →
                    0 ≤ f64ValRat ctHi ∧
                    f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64 ∧
                    f64ValRat ctHi ≤ pow2Z 450 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hu4 := u64_4_le_one_div_8
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hne1054 : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
      unfold eta64; rw [show (-1054 : Int) = ((20 : Nat) : Int) + (-1074) by omega,
        pow2Z_add, show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]
    grind
  have he4Le : 4 * eta64 ≤ (1 / 16) * ((n : Rat) * u64) := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 / 16) * u64 = pow2Z (-57) := by
      unfold u64; have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
        rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
      rw [h16, ← pow2Z_add]; rfl
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -57 by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt u64_pos); grind
  have htau440 : f64ValRat tauHi ≤ pow2Z 440 := by
    by_cases h : f64ValRat tauHi ≤ pow2Z 440; · exact h
    · exfalso
      have hsqGt : pow2Z 880 < ratSq (f64ValRat tauHi) := by
        have h880 : pow2Z 880 = ratSq (pow2Z 440) := by unfold ratSq; rw [← pow2Z_add]; rfl
        rw [h880]; unfold ratSq
        have := rat_mul_pos (by grind : 0 < f64ValRat tauHi - pow2Z 440)
          (by have := pow2Z_pos 440; grind : 0 < f64ValRat tauHi + pow2Z 440)
        grind
      have hMrSq : ratSq M_rHat ≤ pow2Z 844 := by
        have hm := rat_mul_le_mul hMrH0 hMrH0 hMrH422 hMrH422; rwa [← pow2Z_add] at hm
      have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_rHat) hn20 hMrSq
      rw [← pow2Z_add] at h1
      have h2 : 300 * (n : Rat) * eta64 ≤ pow2Z 864 := by
        have hm := Rat.mul_le_mul_of_nonneg_right hne1054 (by decide : (0 : Rat) ≤ 150)
        have h300 : 150 * pow2Z (-1054) ≤ pow2Z 864 := by
          have h8 : 256 * pow2Z (-1054) = pow2Z (-1046) := by
            rw [show (-1046 : Int) = ((8 : Nat) : Int) + (-1054) by omega,
              pow2Z_add, pow2Z_ofNat_eq 8]; grind
          have hle := pow2Z_le_of_le (show (-1046 : Int) ≤ 864 by omega)
          have := pow2Z_pos (-1054); grind
        grind
      have h866 : pow2Z 866 = 4 * pow2Z 864 := by
        rw [show (866 : Int) = 865 + 1 by omega, pow2Z_add_one,
            show (865 : Int) = 864 + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (866 : Int) ≤ 880 by omega)
      have := pow2Z_pos 864; grind
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h33le : pow2Z (-33) ≤ (1 : Rat) / 16 := by
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h16]; exact pow2Z_le_of_le (by omega)
  have h33p := pow2Z_pos (-33)
  refine ⟨by rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))]
             exact Rat.le_trans hnu33 (pow2Z_le_of_le (by omega)),
          by rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
            (by have := eta64_pos; grind))]
             exact Rat.le_trans hne1054 (pow2Z_le_of_le (by omega)),
          fun nuHi hnuGe hnuLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))] at hnuLe
  have hnuNN : 0 ≤ f64ValRat nuHi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) hnuGe
  have hmNu := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
  have hnuUb : f64ValRat nuHi ≤ (19 / 16) * ((n : Rat) * u64) := by grind
  refine ⟨by rw [rat_abs_eq, ite_eq_left (by grind)]; grind, fun denomLo hdenGe hdenLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hdenGe
  have hmD := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat nuHi)
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denomLo := by grind
  have hdenPos : 0 < f64ValRat denomLo := by grind
  have hdivNN : 0 ≤ f64ValRat nuHi / f64ValRat denomLo := rat_div_nonneg hnuNN hdenPos
  have hdivUb : f64ValRat nuHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nuHi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat nuHi); grind
  refine ⟨hden34, by rw [rat_abs_eq, ite_eq_left hdivNN]; grind, fun coeffHi hcGe hcLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hdivNN] at hcLe
  have hcNN : 0 ≤ f64ValRat coeffHi := Rat.le_trans hdivNN hcGe
  have hu16 : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h51, h16]; exact pow2Z_le_of_le (by omega)
  have hmC := Rat.mul_le_mul_of_nonneg_right hu16 hdivNN
  have hcUb : f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 := by grind
  have hcTiny : f64ValRat coeffHi ≤ (1 : Rat) / 8 := by grind
  have hctProd : f64ValRat coeffHi * f64ValRat tauHi ≤ pow2Z 440 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : f64ValRat coeffHi ≤ 1) htauNN; grind
  refine ⟨hcNN, hcUb, by rw [rat_abs_eq, ite_eq_left (by grind)]; grind,
    by rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcNN htauNN)]
       exact Rat.le_trans hctProd (pow2Z_le_of_le (by omega)),
    fun nEtaHi hneGe hneLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
    (by have := eta64_pos; grind))] at hneLe
  have hneNN : 0 ≤ f64ValRat nEtaHi :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (by have := eta64_pos; grind)) hneGe
  have hmNE1 := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by have := eta64_pos; grind : 0 ≤ 2 * eta64))
  have hmNE2 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
  have hneUb : f64ValRat nEtaHi ≤ 7 * (n : Rat) * eta64 := by grind
  have heDivNN : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo := rat_div_nonneg hneNN hdenPos
  have heDivUb : f64ValRat nEtaHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nEtaHi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat nEtaHi)
    grind
  have heDiv450 : f64ValRat nEtaHi / f64ValRat denomLo ≤ pow2Z 445 := by
    have h1 : 10 * (n : Rat) * eta64 ≤ pow2Z 445 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hne1054 (by decide : (0 : Rat) ≤ 5)
      have h5 : 5 * pow2Z (-1054) ≤ pow2Z 445 := by
        have h8 : 8 * pow2Z (-1054) = pow2Z (-1051) := by
          rw [show (-1051 : Int) = ((3 : Nat) : Int) + (-1054) by omega,
            pow2Z_add, pow2Z_ofNat_eq 3]; grind
        have hle := pow2Z_le_of_le (show (-1051 : Int) ≤ 445 by omega)
        have := pow2Z_pos (-1054); grind
      grind
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos); grind
  refine ⟨by rw [rat_abs_eq,
    ite_eq_left heDivNN]; exact Rat.le_trans heDiv450 (pow2Z_le_of_le (by omega)),
    fun etaN hetaGe hetaLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left heDivNN] at hetaLe
  have hetaNN : 0 ≤ f64ValRat etaN := Rat.le_trans heDivNN hetaGe
  have hmEN := Rat.mul_le_mul_of_nonneg_right hu4 heDivNN
  have hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos); grind
  have heta450 : f64ValRat etaN ≤ pow2Z 450 := by
    have h447 : pow2Z 447 = 4 * pow2Z 445 := by
      rw [show (447 : Int) = 446 + 1 by omega, pow2Z_add_one,
          show (446 : Int) = 445 + 1 by omega, pow2Z_add_one]; grind
    have h4e : 4 * eta64 ≤ pow2Z 445 := by
      have h1 : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have hle := pow2Z_le_of_le (show (447 : Int) ≤ 450 by omega)
    have := pow2Z_pos 445; grind
  refine ⟨hetaNN, hetaUb, heta450, fun oneMcLo homcGe homcLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at homcGe
  have hmO := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat coeffHi)
  have homc34 : (3 : Rat) / 4 ≤ f64ValRat oneMcLo := by grind
  have homcPos : 0 < f64ValRat oneMcLo := by grind
  have hinvDivNN : 0 ≤ 1 / f64ValRat oneMcLo := rat_div_nonneg (by decide) homcPos
  have hinvDivUb : 1 / f64ValRat oneMcLo ≤ (4 : Rat) / 3 := by
    rw [rat_div_le_iff homcPos]; grind
  have h2le950 : (2 : Rat) ≤ pow2Z 950 := by
    rw [show (2 : Rat) =
      pow2Z 1 by rw [show (1 : Int) = 0 + 1 by omega, pow2Z_add_one, pow2Z_zero]; grind]
    exact pow2Z_le_of_le (by omega)
  refine ⟨homc34, by rw [rat_abs_eq, ite_eq_left hinvDivNN]; grind, fun inv1mcHi hinvGe hinvLe =>
    ?_⟩
  rw [rat_abs_eq, ite_eq_left hinvDivNN] at hinvLe
  have hinvNN : 0 ≤ f64ValRat inv1mcHi := Rat.le_trans hinvDivNN hinvGe
  have hmI := Rat.mul_le_mul_of_nonneg_right hu16 hinvDivNN
  have he4Le12 : 4 * eta64 ≤ (1 : Rat) / 12 := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -4 by omega); rw [← h1, ← h16] at hle; grind
  have hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2 := by grind
  refine ⟨hinvNN, hinv32, fun ctHi hctGe hctLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcNN htauNN)] at hctLe
  have hctNN : 0 ≤ f64ValRat ctHi := Rat.le_trans (Rat.mul_nonneg hcNN htauNN) hctGe
  have hmCT1 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.mul_nonneg hcNN htauNN)
  have hmCT2 := Rat.mul_le_mul_of_nonneg_right hcUb htauNN
  have hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64 := by
    have :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos)) htauNN
    grind
  have hct450 : f64ValRat ctHi ≤ pow2Z 450 := by
    have h442 : pow2Z 442 = 4 * pow2Z 440 := by
      rw [show (442 : Int) = 441 + 1 by omega, pow2Z_add_one,
          show (441 : Int) = 440 + 1 by omega, pow2Z_add_one]; grind
    have h4e : 4 * eta64 ≤ pow2Z 440 := by
      have h1 : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have hle := pow2Z_le_of_le (show (442 : Int) ≤ 450 by omega)
    have := pow2Z_pos 440; grind
  exact ⟨hctNN, hctUb, hct450⟩

private theorem grpComp_fast_path_exists_Ca {n : Nat} {M_X M_rHat : Rat}
    {a20 inv1mcHi ctHi etaN tauHi : BitVec 64}
    (hn1R : (1 : Rat) ≤ (n : Rat)) (hMX0 : 0 ≤ M_X) (hMrH0 : 0 ≤ M_rHat)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (ha2NN : 0 ≤ f64ValRat a20) (hetaNN : 0 ≤ f64ValRat etaN)
    (hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64)
    (hInvProd : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤
      2 * (n : Rat) * ratSq M_X + 24 * (n : Rat) * eta64) :
    ∃ Ca : Rat, 0 ≤ Ca ∧
      f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca ∧
      2 * f64ValRat ctHi * Ca ≤
        9 * (n : Rat) * (n : Rat) * u64 * M_X * M_rHat +
        75 * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) +
        4 * (n : Rat) * eta64 := by
  have hp537 := pow2Z_pos (-537)
  have hEtaSq : eta64 = (1 / 2) * ratSq (pow2Z (-537)) := by
    unfold ratSq eta64
    rw [← pow2Z_add, show (-537 : Int) + (-537) = -1074 by omega,
      show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
  by_cases hSmall : f64ValRat tauHi ≤ pow2Z (-537)
  · let Ca : Rat := 2 * (n : Rat) * M_X + 6 * (n : Rat) * pow2Z (-537)
    have hCa0 : 0 ≤ Ca := by
      dsimp only [Ca]; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX0
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hp537); grind
    have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca := by
      have h1 : ratSq Ca = 4 * ratSq (n : Rat) * ratSq M_X +
          24 * ratSq (n : Rat) * M_X * pow2Z (-537) +
          36 * ratSq (n : Rat) * ratSq (pow2Z (-537)) := by
        dsimp only [Ca]; unfold ratSq; grind
      have hnSq : (n : Rat) ≤ ratSq (n : Rat) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.natCast_nonneg (a := n))
        unfold ratSq; grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hnSq (ratSq_nonneg M_X)
      have hm2 := Rat.mul_le_mul_of_nonneg_right hnSq (ratSq_nonneg (pow2Z (-537)))
      have h2n := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_X)
      have h2p := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg (pow2Z (-537)))
      have hcr := Rat.mul_nonneg
        (Rat.mul_nonneg (ratSq_nonneg (n : Rat)) hMX0) (Rat.le_of_lt hp537)
      rw [h1]; rw [hEtaSq] at hInvProd; grind
    refine ⟨Ca, hCa0, hCaSq, ?_⟩
    have hctS : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * pow2Z (-537) + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hSmall
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.le_of_lt u64_pos))
      grind
    have heLeU : 8 * eta64 ≤ 2 * (n : Rat) * u64 * pow2Z (-537) := by
      have h1 : 8 * eta64 = pow2Z (-1072) := by
        unfold eta64; rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega,
          pow2Z_add, pow2Z_ofNat_eq 3]; grind
      have h2 : 2 * u64 * pow2Z (-537) = pow2Z (-589) := by
        unfold u64; rw [show (-589 : Int) = (-590) + 1 by omega, pow2Z_add_one,
          show (-590 : Int) = (-53) + (-537) by omega, pow2Z_add]; grind
      have hle := pow2Z_le_of_le (show (-1072 : Int) ≤ -589 by omega)
      have hm1 := Rat.mul_le_mul_of_nonneg_right hn1R
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 * u64) (Rat.le_of_lt hp537))
      grind
    have hctS2 : 2 * f64ValRat ctHi ≤ 6 * (n : Rat) * u64 * pow2Z (-537) := by grind
    have hm2 := Rat.mul_le_mul_of_nonneg_right hctS2 hCa0
    have hExp : 6 * (n : Rat) * u64 * pow2Z (-537) * Ca =
        12 * (n : Rat) * (n : Rat) * u64 * M_X * pow2Z (-537) +
        36 * (n : Rat) * (n : Rat) * u64 * ratSq (pow2Z (-537)) := by
      dsimp only [Ca]; unfold ratSq; grind
    have h537le1 : pow2Z (-537) ≤ 1 := by
      rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hSqLe : ratSq (pow2Z (-537)) ≤ pow2Z (-537) := by
      have hm' := Rat.mul_le_mul_of_nonneg_right h537le1 (Rat.le_of_lt hp537)
      unfold ratSq; grind
    have hnn := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
      (Rat.le_of_lt u64_pos)
    have hmSq := Rat.mul_le_mul_of_nonneg_left hSqLe hnn
    have h1NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 hMrH0)
    have h2NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 (Rat.le_of_lt hp537))
    have h3NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMrH0 (Rat.le_of_lt hp537))
    have h4NN := Rat.mul_nonneg hnn (Rat.le_of_lt hp537)
    have h5NN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  · have htauGt : pow2Z (-537) < f64ValRat tauHi := by grind
    have htauPos : 0 < f64ValRat tauHi := by grind
    let C : Rat :=
      2 * (n : Rat) * M_X * M_rHat + 18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)
    have hC0 : 0 ≤ C := by
      dsimp only [C]
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hMX0 hMrH0)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
        (Rat.mul_nonneg (by grind : 0 ≤ M_X + M_rHat + 1) (Rat.le_of_lt hp537)); grind
    let Ca : Rat := C / f64ValRat tauHi
    have hCa0 : 0 ≤ Ca := rat_div_nonneg hC0 htauPos
    have hCaSq : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca := by
      have hratSqDiv : ratSq Ca = ratSq C / ratSq (f64ValRat tauHi) := by
        dsimp only [Ca]; unfold ratSq
        have hne : f64ValRat tauHi ≠ 0 := by grind
        grind
      rw [hratSqDiv, rat_le_div_iff
        (show 0 < ratSq (f64ValRat tauHi) by unfold ratSq; exact rat_mul_pos htauPos htauPos)]
      have hLHS := rat_mul_le_mul
        (Rat.mul_nonneg hinvNN (by grind : 0 ≤ f64ValRat a20 + f64ValRat etaN))
        (ratSq_nonneg _) hInvProd htauSqUb
      have hProdExp : (2 * (n : Rat) * ratSq M_X + 24 * (n : Rat) * eta64) *
          (2 * (n : Rat) * ratSq M_rHat + 300 * (n : Rat) * eta64) =
          4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat +
          300 * ratSq (n : Rat) * ratSq M_X * ratSq (pow2Z (-537)) +
          24 * ratSq (n : Rat) * ratSq M_rHat * ratSq (pow2Z (-537)) +
          1800 * ratSq (n : Rat) * ratSq (ratSq (pow2Z (-537))) := by
        rw [hEtaSq]; unfold ratSq; grind
      have h4th : 1800 * ratSq (ratSq (pow2Z (-537))) ≤ 324 * ratSq (pow2Z (-537)) := by
        have h1074 : ratSq (pow2Z (-537)) = pow2Z (-1074) := by
          unfold ratSq; rw [← pow2Z_add]; rfl
        have h1800 : 1800 * pow2Z (-1074) ≤ 324 := by
          have h11 : 2048 * pow2Z (-1074) = pow2Z (-1063) := by
            rw [show (-1063 : Int) = ((11 : Nat) : Int) + (-1074) by omega,
              pow2Z_add, pow2Z_ofNat_eq 11]; grind
          have hle := pow2Z_le_of_le (show (-1063 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
          have := pow2Z_pos (-1074); grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1800 (ratSq_nonneg (pow2Z (-537)))
        rw [← h1074] at hm; unfold ratSq at hm ⊢; grind
      have hCsq : 4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat +
          324 * ratSq (n : Rat) * (ratSq M_X + ratSq M_rHat + 1) * ratSq (pow2Z (-537)) ≤
          ratSq C := by
        have h1 : ratSq (2 * (n : Rat) * M_X * M_rHat) +
            ratSq (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)) ≤ ratSq C := by
          have hnn1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hMX0 hMrH0)
          have hnn2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (Rat.mul_nonneg (by grind : 0 ≤ M_X + M_rHat + 1) (Rat.le_of_lt hp537))
          have hcr := Rat.mul_nonneg hnn1 hnn2
          dsimp only [C]; unfold ratSq; grind
        have h2 : ratSq M_X + ratSq M_rHat + 1 ≤ ratSq (M_X + M_rHat + 1) := by
          have := Rat.mul_nonneg hMX0 hMrH0; unfold ratSq; grind
        have hm := Rat.mul_le_mul_of_nonneg_left h2
          (Rat.mul_nonneg (by have := ratSq_nonneg (n : Rat); grind : 0 ≤ 324 * ratSq (n : Rat))
            (ratSq_nonneg (pow2Z (-537))))
        have heqA : ratSq (2 * (n : Rat) * M_X * M_rHat) =
            4 * ratSq (n : Rat) * ratSq M_X * ratSq M_rHat := by unfold ratSq; grind
        have heqB : ratSq (18 * (n : Rat) * (M_X + M_rHat + 1) * pow2Z (-537)) =
            324 * ratSq (n : Rat) * ratSq (pow2Z (-537)) * ratSq (M_X + M_rHat + 1) := by
          unfold ratSq; grind
        grind
      have hm4th := Rat.mul_le_mul_of_nonneg_left h4th (ratSq_nonneg (n : Rat))
      have hNN2 := Rat.mul_nonneg (ratSq_nonneg (n : Rat))
        (Rat.mul_nonneg (ratSq_nonneg M_X) (ratSq_nonneg (pow2Z (-537))))
      have hNN3 := Rat.mul_nonneg (ratSq_nonneg (n : Rat))
        (Rat.mul_nonneg (ratSq_nonneg M_rHat) (ratSq_nonneg (pow2Z (-537))))
      grind
    refine ⟨Ca, hCa0, hCaSq, ?_⟩
    have hCancel : 2 * (2 * (n : Rat) * u64 * f64ValRat tauHi) * Ca =
        4 * (n : Rat) * u64 * C := by
      dsimp only [Ca]
      have hne : f64ValRat tauHi ≠ 0 := by grind
      grind
    have hEtaCaTight : 8 * eta64 * Ca ≤ (1 / 8) * ((n : Rat) * u64 * C) := by
      have h1 : 8 * eta64 / f64ValRat tauHi ≤ (1 / 8) * ((n : Rat) * u64) := by
        rw [rat_div_le_iff htauPos]
        have h8e : 8 * eta64 = pow2Z (-1072) := by
          unfold eta64; rw [show (-1072 : Int) = ((3 : Nat) : Int) + (-1075) by omega,
            pow2Z_add, pow2Z_ofNat_eq 3]; grind
        have hlo : pow2Z (-593) ≤ (1 / 8) * ((n : Rat) * u64) * f64ValRat tauHi := by
          have h1' : (1 / 8) * u64 * pow2Z (-537) = pow2Z (-593) := by
            unfold u64; have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
              rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
            rw [h8, ← pow2Z_add, ← pow2Z_add]; rfl
          have hm1 := Rat.mul_le_mul_of_nonneg_right hn1R
            (by have := u64_pos; grind : 0 ≤ (1 / 8) * u64)
          have hm2 := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ (1 / 8) * u64)
            (Rat.le_of_lt hp537) (by grind : (1 / 8) * u64 ≤ (n : Rat) * ((1 / 8) * u64))
            (Rat.le_of_lt htauGt)
          grind
        have hle := pow2Z_le_of_le (show (-1072 : Int) ≤ -593 by omega); grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1 hC0
      have heq : (8 * eta64 / f64ValRat tauHi) * C = 8 * eta64 * Ca := by dsimp only [Ca]; grind
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : 2 * f64ValRat ctHi ≤
      4 * (n : Rat) * u64 * f64ValRat tauHi + 8 * eta64) hCa0
    have hExpC2 : (33 / 8) * (n : Rat) * u64 * C =
        (33 / 4) * (n : Rat) * (n : Rat) * u64 * M_X * M_rHat +
        (297 / 4) * (n : Rat) * (n : Rat) * u64 * (M_X + M_rHat + 1) * pow2Z (-537) := by
      dsimp only [C]; grind
    have hnn := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
      (Rat.le_of_lt u64_pos)
    have h1NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 hMrH0)
    have h2NN := Rat.mul_nonneg hnn
      (Rat.mul_nonneg (by grind : 0 ≤ M_X + M_rHat + 1) (Rat.le_of_lt hp537))
    have h3NN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind

/-- Fast-path error bound for `iv_dot_and_norm_f64` + `iv_norm_enclose_pair` (`hi' - lo' ≤ 2
δ_dual_v`). -/
public theorem grpComp_fast_path_width {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j : Fin p} {θ : RVec n} {s0 a20 inv1mcHi ctHi etaN tauHi lo' hi' : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (_htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqUb : ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi) (hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2)
    (hetaNN : 0 ≤ f64ValRat etaN) (hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64)
    (hctNN : 0 ≤ f64ValRat ctHi)
    (hctUb : f64ValRat ctHi ≤ 2 * (n : Rat) * u64 * f64ValRat tauHi + 4 * eta64)
    (ha2NN : 0 ≤ f64ValRat a20)
    (hS : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s0 - dot (fun i => B.X i j) θ).abs ≤
        (ratPow (1 + u64) d - 1) * finSum (fun i => (B.X i j * θ i).abs) + c_eta * eta64)
    (hX : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a20 - normSq (fun i => B.X i j)).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i => B.X i j) + c_eta * eta64) :
    (f64ValRat s0).abs ≤ pow2Z 880 ∧
    f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 ∧
    ((∀ Ca : Rat, 0 ≤ Ca → f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤ ratSq Ca →
      let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
        16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
      errBd ≤ pow2Z 880 →
      f64ValRat s0 - errBd - 4 * u64 * ((f64ValRat s0).abs + errBd) - 4 * eta64 ≤ f64ValRat lo' ∧
      f64ValRat hi' ≤ f64ValRat s0 + errBd + 4 * u64 * ((f64ValRat s0).abs + errBd) + 4 * eta64) →
      f64ValRat hi' - f64ValRat lo' ≤ 2 * R.δ_dual_v) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn1 := R.hDims.1; have hnM := R.hDims.2.1
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    grind
  have hMrH0 := R.M_rHat_nonneg; have hMrH422 := regime_M_rHat_le_422 R
  have hMX0 := R.hMX; have hMX200 := R.hNoOverflow.1
  have hAbsSum : finSum (fun i : Fin n => (B.X i j * θ i).abs) ≤ R.M_dual_v := by
    unfold BwenBoxRegime.M_dual_v
    rw [show (n : Rat) * R.M_X * R.M_rHat = (n : Rat) * (R.M_X * R.M_rHat) by grind,
      ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθBd i)
  have hNormX : normSq (fun i : Fin n => B.X i j) ≤ (n : Rat) * ratSq R.M_X := by
    unfold normSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i =>
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_X, ite_eq_left hMX0]; exact R.hX i j)
  have hDotAbs : (dot (fun i : Fin n => B.X i j) θ).abs ≤ R.M_dual_v := by
    unfold dot; have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i j * θ i)
    unfold l1Norm at h1; exact Rat.le_trans h1 hAbsSum
  have hs0Abs : (f64ValRat s0).abs ≤ 2 * R.M_dual_v + 2 * (n : Rat) * eta64 := by
    rcases hS with ⟨d, c_eta, hdLe, hcLe, hsErr⟩
    have hpow := ratPow_one_add_u64_le_5_4 (k := d) (by omega)
    have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) d - 1 ≤ 1)
      (finSum_nonneg fun (i : Fin n) => rat_abs_nonneg (B.X i j * θ i))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcLe
      (Rat.mul_le_mul_of_nonneg_left (by grind : ratPow (1 + u64) d ≤ 2) (Rat.natCast_nonneg (a :=
        n))))
      (Rat.le_of_lt eta64_pos)
    have htri := rat_abs_add_le (f64ValRat s0 - dot (fun i => B.X i j) θ) (dot (fun i => B.X i j) θ)
    rw [show f64ValRat s0 - _ + _ = f64ValRat s0 by grind] at htri; grind
  have ha2Ub : f64ValRat a20 ≤ (5 / 4) * (n : Rat) * ratSq R.M_X + 2 * (n : Rat) * eta64 := by
    rcases hX with ⟨d, c_eta, hdLe, hcLe, hxErr⟩
    have hpow := ratPow_one_add_u64_le_5_4 (k := d) (by omega)
    have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) d - 1 ≤ 1 / 4)
      (normSq_nonneg (fun i => B.X i j))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcLe
      (Rat.mul_le_mul_of_nonneg_left (by grind : ratPow (1 + u64) d ≤ 2) (Rat.natCast_nonneg (a :=
        n))))
      (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hxErr; grind
  have hMdv642 : R.M_dual_v ≤ pow2Z 642 := by
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) hMX0 hn20 hMX200; rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX0) hMrH0 h1 hMrH422
    rwa [← pow2Z_add] at h2
  have hne1055 : (n : Rat) * eta64 ≤ pow2Z (-1055) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    grind
  have hs0_880 : (f64ValRat s0).abs ≤ pow2Z 880 := by
    have h1 : 2 * (n : Rat) * eta64 ≤ pow2Z 642 := by
      have h54 : 2 * pow2Z (-1055) = pow2Z (-1054) := (pow2Z_add_one (-1055)).symm
      have hle := pow2Z_le_of_le (show (-1054 : Int) ≤ 642 by omega); grind
    have h644 : pow2Z 644 = 4 * pow2Z 642 := by
      rw [show (644 : Int) = 643 + 1 by omega, pow2Z_add_one,
          show (643 : Int) = 642 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (644 : Int) ≤ 880 by omega)
    have := pow2Z_pos 642; grind
  have ha2Eta_880 : f64ValRat a20 + f64ValRat etaN ≤ pow2Z 880 := by
    have hX2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 := by
      have h1 := rat_mul_le_mul hMX0 hMX0 hMX200 hMX200; rw [← pow2Z_add] at h1
      have h2 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X) hn20 h1
      rwa [← pow2Z_add] at h2
    have h16e : 16 * (n : Rat) * eta64 ≤ pow2Z 420 := by
      have h51 : 16 * pow2Z (-1055) = pow2Z (-1051) := by
        rw [show (-1051 : Int) = ((4 : Nat) : Int) + (-1055) by omega,
          pow2Z_add, pow2Z_ofNat_eq 4]; grind
      have hle := pow2Z_le_of_le (show (-1051 : Int) ≤ 420 by omega); grind
    have h422 : pow2Z 422 = 4 * pow2Z 420 := by
      rw [show (422 : Int) = 421 + 1 by omega, pow2Z_add_one,
          show (421 : Int) = 420 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (422 : Int) ≤ 880 by omega)
    have := pow2Z_pos 420; grind
  refine ⟨hs0_880, ha2Eta_880, fun hEnc => ?_⟩
  have hInvProd : f64ValRat inv1mcHi * (f64ValRat a20 + f64ValRat etaN) ≤
      2 * (n : Rat) * ratSq R.M_X + 24 * (n : Rat) * eta64 := by
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_right hinv32 (by grind : 0 ≤ f64ValRat a20 + f64ValRat etaN)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
    grind
  obtain ⟨Ca, hCa0, hCaSq, h2ctCa⟩ :=
    grpComp_fast_path_exists_Ca hn1R hMX0 hMrH0 htauSqUb hinvNN ha2NN hetaNN hctUb hInvProd
  let errBd := 2 * f64ValRat ctHi * Ca + 2 * f64ValRat etaN +
    16 * f64ValRat ctHi * pow2Z (-537) + 16 * eta64
  have h16ct : 16 * f64ValRat ctHi * pow2Z (-537) ≤
      49 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
      (n : Rat) * eta64 := by
    have htauLe : f64ValRat tauHi ≤
      (3 / 2) * (n : Rat) * R.M_rHat + 13 * (n : Rat) * pow2Z (-537) := by
      by_cases h : f64ValRat tauHi ≤ (3 / 2) * (n : Rat) * R.M_rHat + 13 * (n : Rat) * pow2Z (-537)
      · exact h
      · exfalso
        let T := (3 / 2) * (n : Rat) * R.M_rHat + 13 * (n : Rat) * pow2Z (-537)
        have hT0 : 0 ≤ T := by
          dsimp only [T]; have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMrH0
          have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt (pow2Z_pos (-537)))
          grind
        have hgt : ratSq T < ratSq (f64ValRat tauHi) := by
          unfold ratSq; have := rat_mul_pos (by grind : 0 < f64ValRat tauHi - T)
            (by grind : 0 < f64ValRat tauHi + T); grind
        have hTsq : 2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64 ≤ ratSq T := by
          have hnSq : (n : Rat) ≤ ratSq (n : Rat) := by
            have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.natCast_nonneg (a := n))
            unfold ratSq; grind
          have hEtaSq : eta64 = (1 / 2) * ratSq (pow2Z (-537)) := by
            unfold ratSq eta64; rw [← pow2Z_add, show (-537 : Int) + (-537) = -1074 by omega,
              show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
          have hm1 := Rat.mul_le_mul_of_nonneg_right hnSq (ratSq_nonneg R.M_rHat)
          have hm2 := Rat.mul_le_mul_of_nonneg_right hnSq (ratSq_nonneg (pow2Z (-537)))
          have h2n := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_rHat)
          have h2p := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg (pow2Z (-537)))
          have hcr := Rat.mul_nonneg (Rat.mul_nonneg (ratSq_nonneg (n : Rat)) hMrH0)
            (Rat.le_of_lt (pow2Z_pos (-537)))
          dsimp only [T]; rw [hEtaSq]; unfold ratSq at hm1 hm2 h2n h2p hcr ⊢; grind
        grind
    have hctS : f64ValRat ctHi ≤ 3 * (n : Rat) * (n : Rat) * u64 * R.M_rHat +
        26 * (n : Rat) * (n : Rat) * u64 * pow2Z (-537) + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left htauLe
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.le_of_lt u64_pos))
      grind
    have hp537 := pow2Z_pos (-537)
    have hm1 := Rat.mul_le_mul_of_nonneg_right hctS (by grind : 0 ≤ 16 * pow2Z (-537))
    have h416p : 416 * pow2Z (-537) ≤ 1 := by
      have h9 : 512 * pow2Z (-537) = pow2Z (-528) := by
        rw [show (-528 : Int) = ((9 : Nat) : Int) + (-537) by omega, pow2Z_add, pow2Z_ofNat_eq 9]
        grind
      have hle := pow2Z_le_of_le (show (-528 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hnn := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
      (Rat.le_of_lt u64_pos)
    have hm2 :=
      Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h416p (Rat.le_of_lt hp537))
      hnn
    have hm3 :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 64 * pow2Z (-537) ≤ 1) (Rat.le_of_lt eta64_pos)
    have hm4 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    have h1NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 (Rat.le_of_lt hp537))
    have h2NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMrH0 (Rat.le_of_lt hp537))
    have h3NN := Rat.mul_nonneg hnn (Rat.le_of_lt hp537)
    grind
  have herrNN : 0 ≤ errBd := by
    dsimp only [errBd]
    have := Rat.mul_nonneg (by grind : 0 ≤ 2 * f64ValRat ctHi) hCa0
    have := Rat.mul_nonneg (by grind : 0 ≤ 16 * f64ValRat ctHi) (Rat.le_of_lt (pow2Z_pos (-537)))
    have := eta64_pos; grind
  have herrUb : errBd ≤
      9 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat +
      124 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) +
      49 * (n : Rat) * eta64 := by
    have hm4 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    dsimp only [errBd]; grind
  have herrLeδ : errBd ≤ R.δ_dual_v := by
    have hnn := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
      (Rat.le_of_lt u64_pos)
    have h1 := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 hMrH0)
    have h2 := Rat.mul_nonneg hnn
      (Rat.mul_nonneg (by grind : 0 ≤ R.M_X + R.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    unfold BwenBoxRegime.δ_dual_v; grind
  have herr880 : errBd ≤ pow2Z 880 := by
    have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
      have hm :=
        rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20
      rw [← pow2Z_add] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt u64_pos)
      have hpow : pow2Z (((20 : Nat) : Int) + ((20 : Nat) : Int)) * u64 = pow2Z (-13) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have hle := pow2Z_le_of_le (show (-13 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hXM : R.M_X * R.M_rHat ≤ pow2Z 622 := by
      have hm := rat_mul_le_mul hMX0 hMrH0 hMX200 hMrH422; rwa [← pow2Z_add] at hm
    have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 := by
      have h1 : R.M_X ≤ pow2Z 422 := Rat.le_trans hMX200 (pow2Z_le_of_le (by omega))
      have h2 : (1 : Rat) ≤ pow2Z 422 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h424 : pow2Z 424 = 4 * pow2Z 422 := by
        rw [show (424 : Int) = 423 + 1 by omega, pow2Z_add_one,
            show (423 : Int) = 422 + 1 by omega, pow2Z_add_one]; grind
      have h537 : pow2Z (-537) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_left h537 (by grind : 0 ≤ R.M_X + R.M_rHat + 1)
      have hle := pow2Z_le_of_le (show (424 : Int) ≤ 622 by omega)
      have := pow2Z_pos 422; grind
    have hT1 := Rat.mul_le_mul_of_nonneg_right hnnU (Rat.mul_nonneg hMX0 hMrH0)
    have hT2 := Rat.mul_le_mul_of_nonneg_right hnnU
      (Rat.mul_nonneg (by grind : 0 ≤ R.M_X + R.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
    have hT3 : (n : Rat) * eta64 ≤ pow2Z 622 := Rat.le_trans hne1055 (pow2Z_le_of_le (by omega))
    have h630 : pow2Z 630 = 256 * pow2Z 622 := by
      rw [show (630 : Int) = ((8 : Nat) : Int) + 622 by omega, pow2Z_add, pow2Z_ofNat_eq 8]; grind
    have hle := pow2Z_le_of_le (show (630 : Int) ≤ 880 by omega)
    have := pow2Z_pos 622; unfold BwenBoxRegime.δ_dual_v at herrLeδ; grind
  have ⟨hlo, hhi⟩ := hEnc Ca hCa0 hCaSq herr880
  have hu32 : 4 * u64 ≤ (1 : Rat) / 32 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h32 : (1 : Rat) / 32 = pow2Z (-5) := by
      rw [show (-5 : Int) = -(5 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 5]; grind
    rw [h51, h32]; exact pow2Z_le_of_le (by omega)
  have hmErr := Rat.mul_le_mul_of_nonneg_right hu32 herrNN
  have hmS0 := Rat.mul_le_mul_of_nonneg_left hs0Abs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hS0A : 4 * u64 * (2 * R.M_dual_v) ≤ 8 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat := by
    have hnSq : (n : Rat) ≤ (n : Rat) * (n : Rat) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.natCast_nonneg (a := n)); grind
    have hm := Rat.mul_le_mul_of_nonneg_right hnSq
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMX0 hMrH0))
    unfold BwenBoxRegime.M_dual_v; grind
  have hS0B : 4 * u64 * (2 * (n : Rat) * eta64) ≤ (n : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu32
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
        (Rat.le_of_lt eta64_pos))
    grind
  have hm4 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
  have hnn := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
    (Rat.le_of_lt u64_pos)
  have h1NN := Rat.mul_nonneg hnn (Rat.mul_nonneg hMX0 hMrH0)
  have h2NN := Rat.mul_nonneg hnn
    (Rat.mul_nonneg (by grind : 0 ≤ R.M_X + R.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
  have h3NN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  unfold BwenBoxRegime.δ_dual_v; grind

/-! ## 2. Pure Accumulation Bounds for `bwen_group_conj_hi` & `bwen_dual_lower` -/

private theorem regime_conjCoord_abs_le {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat) (c : Fin p) :
    (B.conjCoord c (B.xtVec θ c)).abs ≤
      R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β := by
  obtain ⟨z, hzBox, hzEq⟩ := B.conjCoord_attained c (B.xtVec θ c)
  have hzAbs : z.abs ≤ R.M_β := by
    have ⟨hl, hh⟩ := R.hbox c; rw [rat_abs_le_iff] at hl hh ⊢; grind
  have hvAbs : (B.xtVec θ c).abs ≤ R.M_dual_v := by
    unfold BwenProblem.xtVec BwenProblem.col dot BwenBoxRegime.M_dual_v
    have h1 := finSum_abs_le_l1 (fun i : Fin n => B.X i c * θ i)
    unfold l1Norm at h1
    have h2 : finSum (fun i : Fin n => (B.X i c * θ i).abs) ≤
        finSum (fun _ : Fin n => R.M_X * R.M_rHat) := by
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i c) (hθBd i)
    rw [finSum_const] at h2
    have hmul : (n : Rat) * (R.M_X * R.M_rHat) = (n : Rat) * R.M_X * R.M_rHat := by grind
    grind
  have hvz : (B.xtVec θ c * z).abs ≤ R.M_β * R.M_dual_v := by
    rw [rat_abs_mul]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hvAbs hzAbs; grind
  have hpenNN : 0 ≤ B.penCoord c z := by
    have hlp := (R.hlamNN c).1; have hln := (R.hlamNN c).2; have hr := B.hrho c
    have hp : 0 ≤ ratPosPart z := by unfold ratPosPart; split <;> grind
    have hn : 0 ≤ ratNegPart z := by unfold ratNegPart; split <;> grind
    have := Rat.mul_nonneg hlp hp; have := Rat.mul_nonneg hln hn
    have := Rat.mul_nonneg (rat_div_nonneg hr (by decide : (0 : Rat) < 2)) (ratSq_nonneg z)
    unfold BwenProblem.penCoord; grind
  have hpenUb : B.penCoord c z ≤ R.M_β * R.M_lam + R.M_ρ * ratSq R.M_β := by
    have h1 := R.hlam c; have h2 := R.hlamNN c; have h3 := R.hrhoHi c; have h4 := B.hrho c
    have hp : 0 ≤ ratPosPart z ∧ ratPosPart z ≤ R.M_β := by
      unfold ratPosPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
    have hn : 0 ≤ ratNegPart z ∧ ratNegPart z ≤ R.M_β := by
      unfold ratNegPart; rw [rat_abs_le_iff] at hzAbs; split <;> grind
    have hlpB := rat_mul_le_mul h2.1 hp.1 h1.1 hp.2
    have hlnB := rat_mul_le_mul h2.2 hn.1 h1.2 hn.2
    have hl1 : B.lamPos c * ratPosPart z + B.lamNeg c * ratNegPart z ≤ R.M_lam * R.M_β := by
      unfold ratPosPart at hlpB ⊢; unfold ratNegPart at hlnB ⊢
      by_cases h0 : 0 ≤ z
      · by_cases h0' : z ≤ 0
        · have hz0 : z = 0 := by grind
          rw [hz0]; simp only [Rat.le_refl, ↓reduceIte]
          have := Rat.mul_nonneg R.hMlam R.hMβ; grind
        · simp only [h0, h0', ↓reduceIte] at hlpB ⊢; grind
      · have h0' : z ≤ 0 := by grind
        simp only [h0, h0', ↓reduceIte] at hlnB ⊢; grind
    have hz2 : ratSq z ≤ ratSq R.M_β :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq R.M_β, ite_eq_left R.hMβ]; exact hzAbs)
    have hrB := rat_mul_le_mul h4 (ratSq_nonneg z) h3 hz2
    have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β)
    unfold BwenProblem.penCoord; grind
  have htri := rat_abs_add_le (B.xtVec θ c * z) (-B.penCoord c z)
  rw [rat_abs_neg, show B.xtVec θ c * z + -B.penCoord c z =
    B.xtVec θ c * z - B.penCoord c z by grind,
    rat_abs_eq (B.penCoord c z), ite_eq_left hpenNN] at htri
  rw [hzEq]; grind

private theorem regime_δ_conj_le_860 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    0 ≤ R.δ_conj ∧ (p : Rat) * R.δ_conj ≤ pow2Z 860 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hMrH0 := R.M_rHat_nonneg; have hMrH422 := regime_M_rHat_le_422 R
  have hMX0 := R.hMX; have hMX200 := R.hNoOverflow.1
  have hMβ0 := R.hMβ; have hMβ200 := R.hNoOverflow.2.2.1
  have hMρ0 := R.hMρ; have hMρ200 := R.hNoOverflow.2.2.2.2.1
  have hMlam0 := R.hMlam; have hMlam200 := R.hNoOverflow.2.2.2.1
  have hMdv0 := R.M_dual_v_nonneg
  have hδdvNN : 0 ≤ R.δ_dual_v := R.δ_dual_v_nonneg
  have hδcNN : 0 ≤ R.δ_conj := R.δ_conj_nonneg
  have hδdv630 : R.δ_dual_v ≤ pow2Z 630 := by
    have hnnU : (n : Rat) * (n : Rat) * u64 ≤ 1 := by
      have hm :=
        rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20
      rw [← pow2Z_add] at hm
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt u64_pos)
      have hpow : pow2Z (((20 : Nat) : Int) + ((20 : Nat) : Int)) * u64 = pow2Z (-13) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have hle := pow2Z_le_of_le (show (-13 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hXM : R.M_X * R.M_rHat ≤ pow2Z 622 := by
      have hm := rat_mul_le_mul hMX0 hMrH0 hMX200 hMrH422; rwa [← pow2Z_add] at hm
    have hSum : (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤ pow2Z 622 := by
      have h1 : R.M_X ≤ pow2Z 422 := Rat.le_trans hMX200 (pow2Z_le_of_le (by omega))
      have h2 : (1 : Rat) ≤ pow2Z 422 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h424 : pow2Z 424 = 4 * pow2Z 422 := by
        rw [show (424 : Int) = 423 + 1 by omega, pow2Z_add_one,
            show (423 : Int) = 422 + 1 by omega, pow2Z_add_one]; grind
      have h537 : pow2Z (-537) ≤ 1 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_left h537 (by grind : 0 ≤ R.M_X + R.M_rHat + 1)
      have hle := pow2Z_le_of_le (show (424 : Int) ≤ 622 by omega)
      have := pow2Z_pos 422; grind
    have hT1 := Rat.mul_le_mul_of_nonneg_right hnnU (Rat.mul_nonneg hMX0 hMrH0)
    have hT2 := Rat.mul_le_mul_of_nonneg_right hnnU
      (Rat.mul_nonneg (by grind : 0 ≤ R.M_X + R.M_rHat + 1) (Rat.le_of_lt (pow2Z_pos (-537))))
    have hT3 : (n : Rat) * eta64 ≤ pow2Z 622 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      exact Rat.le_trans (hpow ▸ hm) (pow2Z_le_of_le (by omega))
    have h630 : pow2Z 630 = 256 * pow2Z 622 := by
      rw [show (630 : Int) = ((8 : Nat) : Int) + 622 by omega, pow2Z_add, pow2Z_ofNat_eq 8]; grind
    have := pow2Z_pos 622; unfold BwenBoxRegime.δ_dual_v; grind
  have hδc840 : R.δ_conj ≤ pow2Z 840 := by
    have h1 : 4 * R.M_β * R.δ_dual_v ≤ pow2Z 832 := by
      have hm := rat_mul_le_mul hMβ0 hδdvNN hMβ200 hδdv630; rw [← pow2Z_add] at hm
      have h832 : pow2Z 832 = 4 * pow2Z 830 := by
        rw [show (832 : Int) = 831 + 1 by omega, pow2Z_add_one,
            show (831 : Int) = 830 + 1 by omega, pow2Z_add_one]; grind
      grind
    have hMdv642 : R.M_dual_v ≤ pow2Z 642 := by
      have h1' := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) hMX0 hn20 hMX200
      rw [← pow2Z_add] at h1'
      have h2' :=
        rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMX0) hMrH0 h1' hMrH422
      rwa [← pow2Z_add] at h2'
    have h2 : 128 * u64 * (R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) ≤ pow2Z 832 := by
      have h128u : 128 * u64 = pow2Z (-46) := by
        unfold u64; rw [show (-46 : Int) = ((7 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hlam : R.M_lam ≤ pow2Z 642 := Rat.le_trans hMlam200 (pow2Z_le_of_le (by omega))
      have h643 : pow2Z 643 = 2 * pow2Z 642 := pow2Z_add_one 642
      have hA := rat_mul_le_mul hMβ0 (by grind : 0 ≤ R.M_dual_v + R.M_lam)
        hMβ200 (by grind : R.M_dual_v + R.M_lam ≤ pow2Z 643)
      rw [← pow2Z_add] at hA
      have hB2 : ratSq R.M_β ≤ pow2Z 400 := by
        have hm := rat_mul_le_mul hMβ0 hMβ0 hMβ200 hMβ200; rwa [← pow2Z_add] at hm
      have hB := rat_mul_le_mul hMρ0 (ratSq_nonneg R.M_β) hMρ200 hB2; rw [← pow2Z_add] at hB
      have h600 : pow2Z 600 ≤ pow2Z 843 := pow2Z_le_of_le (by omega)
      have h844 : pow2Z 844 = 2 * pow2Z 843 := pow2Z_add_one 843
      have hm := Rat.mul_le_mul_of_nonneg_left (by grind : R.M_β * (R.M_dual_v + R.M_lam) +
        R.M_ρ * ratSq R.M_β ≤ pow2Z 844) (by have := u64_pos; grind : 0 ≤ 128 * u64)
      rw [h128u, ← pow2Z_add] at hm; rw [h128u]
      exact Rat.le_trans hm (pow2Z_le_of_le (show (-46 : Int) + 844 ≤ 832 by omega))
    have h3 : 128 * (R.M_β + R.M_ρ + 1) * eta64 ≤ pow2Z 832 := by
      have h128e : 128 * eta64 = pow2Z (-1068) := by
        unfold eta64; rw [show (-1068 : Int) = ((7 : Nat) : Int) + (-1075) by omega,
          pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have h1' : (1 : Rat) ≤ pow2Z 200 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have h202 : pow2Z 202 = 4 * pow2Z 200 := by
        rw [show (202 : Int) = 201 + 1 by omega, pow2Z_add_one,
            show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
      have hm := Rat.mul_le_mul_of_nonneg_right (by grind : R.M_β + R.M_ρ + 1 ≤ pow2Z 202)
        (by have := eta64_pos; grind : 0 ≤ 128 * eta64)
      have hrew : (R.M_β + R.M_ρ + 1) * (128 * eta64) = 128 * (R.M_β + R.M_ρ + 1) * eta64 := by
        grind
      rw [hrew, h128e, ← pow2Z_add] at hm
      exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
    have h4 : 128 * pow2Z (-870) ≤ pow2Z 832 := by
      have h7 : 128 * pow2Z (-870) = pow2Z (-863) := by
        rw [show (-863 : Int) = ((7 : Nat) : Int) + (-870) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      rw [h7]; exact pow2Z_le_of_le (by omega)
    have h834 : pow2Z 834 = 4 * pow2Z 832 := by
      rw [show (834 : Int) = 833 + 1 by omega, pow2Z_add_one,
          show (833 : Int) = 832 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (834 : Int) ≤ 840 by omega)
    have := pow2Z_pos 832; unfold BwenBoxRegime.δ_conj; grind
  refine ⟨hδcNN, ?_⟩
  have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) hδcNN hp20 hδc840
  rwa [← pow2Z_add] at hm

public theorem grpComp_sum_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {j : Nat} {sumHi cj : BitVec 64}
    (hjLt : j < p)
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hSumLo : rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat sumHi)
    (hSumUb : f64ValRat sumHi ≤ rangeSum 0 j (fun c => B.conjCoord c (B.xtVec θ c)) +
      (j : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64))
    (hcjLo : B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩) ≤ f64ValRat cj)
    (hcjUb : f64ValRat cj ≤ B.conjCoord ⟨j, hjLt⟩ (B.xtVec θ ⟨j, hjLt⟩) + R.δ_conj) :
    (f64ValRat sumHi + f64ValRat cj).abs ≤ pow2Z 950 ∧
    ∀ sumHi' : BitVec 64,
      f64ValRat sumHi + f64ValRat cj ≤ f64ValRat sumHi' →
      f64ValRat sumHi' ≤ f64ValRat sumHi + f64ValRat cj +
        4 * u64 * (f64ValRat sumHi + f64ValRat cj).abs + 4 * eta64 →
      rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat sumHi' ∧
      f64ValRat sumHi' ≤ rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c)) +
        ((j + 1 : Nat) : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hpM := R.hDims.2.2.2
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have ⟨hMconj868, _⟩ := regime_M_conj_le_868 R
  have ⟨hδcNN, hpδc860⟩ := regime_δ_conj_le_860 R
  have hMconjNN : 0 ≤ R.M_conj := R.M_conj_nonneg
  have hSumAbs : (rangeSum 0 (j + 1) (fun c => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
    unfold rangeSum BwenBoxRegime.M_conj
    have h1 := finSum_abs_le_l1
      (fun c : Fin p => if 0 ≤ c.val ∧ c.val < j + 1 then B.conjCoord c (B.xtVec θ c) else 0)
    unfold l1Norm at h1
    have h2 : finSum (fun c : Fin p =>
        (if 0 ≤ c.val ∧ c.val < j + 1 then B.conjCoord c (B.xtVec θ c) else 0).abs) ≤
        finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) := by
      refine finSum_le fun c => ?_; split
      · exact regime_conjCoord_abs_le R hθBd c
      · rw [show (0 : Rat).abs = 0 from rfl]
        have h1' := Rat.mul_nonneg R.hMβ
          (by have := R.M_dual_v_nonneg; have := R.hMlam; grind : 0 ≤ R.M_dual_v + R.M_lam)
        have h2' := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
    rw [finSum_const] at h2; grind
  have hStepEq :=
    rangeSum_step (p := p) (f := fun c => B.conjCoord c (B.xtVec θ c)) (Nat.zero_le j) hjLt
  have hj1LeP : ((j + 1 : Nat) : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have h16pu : 16 * (p : Rat) * u64 ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h16 : 16 * pow2Z (-33) = pow2Z (-29) := by
      rw [show (-29 : Int) = ((4 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (-29 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
  have hSumTotAbs : (f64ValRat sumHi + f64ValRat cj).abs ≤
      R.M_conj + (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) := by
    have hjLeP : (j : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hErrNN : 0 ≤ (3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64 := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN; have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hj1LeP hErrNN
    have h2 : (j : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) + R.δ_conj ≤
        ((j + 1 : Nat) : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) := by
      rw [Rat.natCast_add]; have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
      have := eta64_pos; grind
    have h3 : (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) ≥ 0 :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hErrNN
    rw [rat_abs_le_iff] at hSumAbs ⊢; grind
  have hAbsLe2 : (f64ValRat sumHi + f64ValRat cj).abs ≤
      2 * R.M_conj + (3 / 2) * ((p : Rat) * R.δ_conj) + 16 * (p : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h16pu hMconjNN
    have hdist : (p : Rat) * ((3 / 2) * R.δ_conj + 16 * u64 * R.M_conj + 16 * eta64) =
        (3 / 2) * ((p : Rat) * R.δ_conj) + (16 * (p : Rat) * u64) * R.M_conj +
          16 * (p : Rat) * eta64 := by
      grind
    grind
  have h16pe : 16 * (p : Rat) * eta64 ≤ pow2Z 860 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h16 : 16 * pow2Z (-1055) = pow2Z (-1051) := by
      rw [show (-1051 : Int) = ((4 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 4]
      grind
    have hle := pow2Z_le_of_le (show (-1051 : Int) ≤ 860 by omega); grind
  have h950 : (f64ValRat sumHi + f64ValRat cj).abs ≤ pow2Z 950 := by
    have h860 : pow2Z 860 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h871 : pow2Z 871 = 8 * pow2Z 868 := by
      rw [show (871 : Int) = ((3 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (871 : Int) ≤ 950 by omega)
    have := pow2Z_pos 868; grind
  refine ⟨h950, fun sumHi' hGe hLe => ?_⟩
  have h4u := Rat.mul_le_mul_of_nonneg_left hAbsLe2 (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hTermδ : 4 * u64 * ((3 / 2) * ((p : Rat) * R.δ_conj)) ≤ (1 / 2) * R.δ_conj := by
    have h6pu : 6 * (p : Rat) * u64 ≤ 1 / 2 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have h8 : 8 * pow2Z (-33) = pow2Z (-30) := by
        rw [show (-30 : Int) = ((3 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 3]
        grind
      have hle := pow2Z_le_of_le (show (-30 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
      have := pow2Z_pos (-33); grind
    have hm := Rat.mul_le_mul_of_nonneg_right h6pu hδcNN
    have heq : 4 * u64 * ((3 / 2) * ((p : Rat) * R.δ_conj)) = (6 * (p : Rat) * u64) * R.δ_conj := by
      grind
    grind
  have hTermE : 4 * u64 * (16 * (p : Rat) * eta64) ≤ 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h16pu (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    have heq : 4 * u64 * (16 * (p : Rat) * eta64) = (16 * (p : Rat) * u64) * (4 * eta64) := by grind
    grind
  have hMNN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
  have hENN := eta64_pos
  rw [hStepEq, Rat.natCast_add]; grind

public theorem dualLowerComp_fit_ub {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {lo1 hi2 tauHi : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hlo1Lo : dot B.y θ - (32 * (n : Rat) * u64 * ((n : Rat) * R.M_y * R.M_rHat) +
      32 * (n : Rat) * eta64) ≤ f64ValRat lo1)
    (hlo1Hi : f64ValRat lo1 ≤ dot B.y θ)
    (hhi2Lo : normSq θ ≤ f64ValRat hi2)
    (hhi2Hi : f64ValRat hi2 ≤ normSq θ +
      (32 * (n : Rat) * u64 * ((n : Rat) * ratSq R.M_rHat) + 32 * (n : Rat) * eta64))
    (htauNN : 0 ≤ f64ValRat tauHi)
    (htauSqrtUb : ∀ Bb : Rat, 0 ≤ Bb → f64ValRat hi2 ≤ ratSq Bb →
      f64ValRat tauHi ≤ (1 + 8 * u64) * Bb + 8 * eta64) :
    ratSq (f64ValRat tauHi) ≤ 2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64 ∧
    ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 ∧
    ∀ halfTt : BitVec 64,
      (1 / 2) * f64ValRat hi2 ≤ f64ValRat halfTt →
      f64ValRat halfTt ≤ (1 / 2) * f64ValRat hi2 +
        4 * u64 * ((1 / 2) * f64ValRat hi2).abs + 4 * eta64 →
      (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 ∧
      ∀ dualFitLo : BitVec 64,
        f64ValRat lo1 - f64ValRat halfTt -
          4 * u64 * (f64ValRat lo1 - f64ValRat halfTt).abs - 4 * eta64 ≤ f64ValRat dualFitLo →
        f64ValRat dualFitLo ≤ f64ValRat lo1 - f64ValRat halfTt →
        f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ ∧
        dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
          80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo ∧
        (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hn1 := R.hDims.1; have hnM := R.hDims.2.1
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have ⟨_, hMdfit866⟩ := regime_M_conj_le_868 R
  have hMrH0 := R.M_rHat_nonneg
  have hMdfitNN : 0 ≤ R.M_dfit := by
    unfold BwenBoxRegime.M_dfit
    exact Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (by have := Rat.mul_nonneg R.hMy hMrH0; have := ratSq_nonneg R.M_rHat; grind)
  have hDotAbs : (dot B.y θ).abs ≤ (n : Rat) * R.M_y * R.M_rHat := by
    unfold dot; have h1 := finSum_abs_le_l1 (fun i : Fin n => B.y i * θ i); unfold l1Norm at h1
    have h2 : finSum (fun i : Fin n => (B.y i * θ i).abs) ≤
        finSum (fun _ : Fin n => R.M_y * R.M_rHat) := by
      refine finSum_le fun i => ?_; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθBd i)
    rw [finSum_const] at h2
    have hmul : (n : Rat) * (R.M_y * R.M_rHat) = (n : Rat) * R.M_y * R.M_rHat := by grind
    grind
  have hNormUb : normSq θ ≤ (n : Rat) * ratSq R.M_rHat := by
    unfold normSq; rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_eq R.M_rHat, ite_eq_left hMrH0]; exact hθBd i)
  have hYleDfit : (n : Rat) * R.M_y * R.M_rHat ≤ R.M_dfit := by
    unfold BwenBoxRegime.M_dfit
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_rHat); grind
  have hRleDfit : (n : Rat) * ratSq R.M_rHat ≤ R.M_dfit := by
    unfold BwenBoxRegime.M_dfit
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg R.hMy hMrH0); grind
  have h32nu : 32 * (n : Rat) * u64 ≤ 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h32 : 32 * pow2Z (-33) = pow2Z (-28) := by
      rw [show (-28 : Int) = ((5 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 5]; grind
    have hle := pow2Z_le_of_le (show (-28 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle; grind
  have hhi2NN : 0 ≤ f64ValRat hi2 := Rat.le_trans (normSq_nonneg θ) hhi2Lo
  have hhi2Bd : f64ValRat hi2 ≤
    (3 / 2) * ((n : Rat) * ratSq R.M_rHat) + 32 * (n : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h32nu
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_rHat))
    grind
  have htauSqUb : ratSq (f64ValRat tauHi) ≤
    2 * (n : Rat) * ratSq R.M_rHat + 300 * (n : Rat) * eta64 := by
    have hsq := f64Sqrt_sq_ub hhi2NN htauNN htauSqrtUb
    have hm0 := Rat.mul_le_mul_of_nonneg_left hhi2Bd (by grind : (0 : Rat) ≤ 5 / 4)
    have hm1 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    have h256 := Rat.mul_le_mul_of_nonneg_left hm1 (by decide : (0 : Rat) ≤ 256)
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_rHat)
    have hne := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    grind
  have h32ne : 32 * (n : Rat) * eta64 ≤ pow2Z 866 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h32 : 32 * pow2Z (-1055) = pow2Z (-1050) := by
      rw [show (-1050 : Int) = ((5 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 5]
      grind
    have hle := pow2Z_le_of_le (show (-1050 : Int) ≤ 866 by omega); grind
  have hhalf950 : ((1 / 2) * f64ValRat hi2).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h867 : pow2Z 867 = 2 * pow2Z 866 := pow2Z_add_one 866
    have hle := pow2Z_le_of_le (show (867 : Int) ≤ 950 by omega)
    have := pow2Z_pos 866; grind
  refine ⟨htauSqUb, hhalf950, fun halfTt hhGe hhLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hhLe
  have hu4 := u64_4_le_one_div_8
  have hhhNN : 0 ≤ f64ValRat halfTt := by grind
  have hmU1 :=
    Rat.mul_le_mul_of_nonneg_right (by grind : f64ValRat hi2 ≤
    2 * R.M_dfit + 32 * (n : Rat) * eta64)
    (by have := u64_pos; grind : 0 ≤ 2 * u64)
  have hmU2 := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos))
  have hmNuR := Rat.mul_le_mul_of_nonneg_left hRleDfit
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
  have hmNuY := Rat.mul_le_mul_of_nonneg_left hYleDfit
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos))
  have hhhUb : f64ValRat halfTt ≤ (1 / 2) * normSq θ +
      20 * ((n : Rat) + 1) * u64 * R.M_dfit + 24 * ((n : Rat) + 1) * eta64 := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfitNN
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hlo1Abs : (f64ValRat lo1).abs ≤ (3 / 2) * R.M_dfit + 32 * (n : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h32nu hMdfitNN
    rw [rat_abs_le_iff] at hDotAbs ⊢; grind
  have hhhAbs : (f64ValRat halfTt).abs ≤ (3 / 2) * R.M_dfit + 24 * ((n : Rat) + 1) * eta64 := by
    rw [rat_abs_eq, ite_eq_left hhhNN]
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have := hn1R; grind : 20 * ((n : Rat) + 1) * u64 ≤ 1) hMdfitNN
    have := normSq_nonneg θ; grind
  have hDiffAbs : (f64ValRat lo1 - f64ValRat halfTt).abs ≤
      3 * R.M_dfit + 56 * ((n : Rat) + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat lo1) (-f64ValRat halfTt)
    rw [rat_abs_neg, show f64ValRat lo1 + -f64ValRat halfTt =
      f64ValRat lo1 - f64ValRat halfTt by grind] at htri
    have := eta64_pos; grind
  have hDiff950 : (f64ValRat lo1 - f64ValRat halfTt).abs ≤ pow2Z 950 := by
    have h56e : 56 * ((n : Rat) + 1) * eta64 ≤ pow2Z 866 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
      have hm2 := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h128 : 128 * pow2Z (-1055) = pow2Z (-1048) := by
        rw [show (-1048 : Int) = ((7 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 7]
        grind
      have hle := pow2Z_le_of_le (show (-1048 : Int) ≤ 866 by omega)
      have := pow2Z_pos (-1055); grind
    have h868 : pow2Z 868 = 4 * pow2Z 866 := by
      rw [show (868 : Int) = 867 + 1 by omega, pow2Z_add_one,
          show (867 : Int) = 866 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (868 : Int) ≤ 950 by omega)
    have := pow2Z_pos 866; grind
  refine ⟨hDiff950, fun dualFitLo hdfGe hdfLe => ?_⟩
  have hm4u := Rat.mul_le_mul_of_nonneg_left hDiffAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hm4e := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by grind : 0 ≤ 56 * ((n : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have hMNN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfitNN
  have hMNNn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hMNN
  have hENN := eta64_pos
  have hENn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  have hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ := by grind
  have hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo := by grind
  have hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have hm' := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt u64_pos)
          have h1 : 80 * ((n : Rat) + 1) * u64 ≤ 1 := by
            have h2 := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
            have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
              unfold u64; rw [← pow2Z_add]; rfl
            have h256 : 256 * pow2Z (-33) = pow2Z (-25) := by
              rw [show (-25 : Int) = ((8 : Nat) : Int) + (-33) by omega,
                pow2Z_add, pow2Z_ofNat_eq 8]; grind
            have hle := pow2Z_le_of_le (show (-25 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
            have := pow2Z_pos (-33); grind
          exact h1) hMdfitNN
    have hdotN := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_rHat)
    have hnsNN := normSq_nonneg θ
    rw [rat_abs_le_iff] at hDotAbs ⊢; grind
  exact ⟨hdfUb, hdfLo, hdfAbs⟩

public theorem dualLowerComp_final_ub {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {θ : RVec n} {dualFitLo ogHi : BitVec 64}
    (hθBd : ∀ i : Fin n, (θ i).abs ≤ R.M_rHat)
    (hdfUb : f64ValRat dualFitLo ≤ dot B.y θ - (1 / 2) * normSq θ)
    (hdfLo : dot B.y θ - (1 / 2) * normSq θ - 80 * ((n : Rat) + 1) * u64 * R.M_dfit -
      80 * ((n : Rat) + 1) * eta64 ≤ f64ValRat dualFitLo)
    (hdfAbs : (f64ValRat dualFitLo).abs ≤ 4 * R.M_dfit + 80 * ((n : Rat) + 1) * eta64)
    (hogLo : finSum (fun c => B.conjCoord c (B.xtVec θ c)) ≤ f64ValRat ogHi)
    (hogUb : f64ValRat ogHi ≤ finSum (fun c => B.conjCoord c (B.xtVec θ c)) +
      (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * u64 * R.M_conj +
      16 * ((p : Rat) + 1) * eta64) :
    (0 + f64ValRat ogHi).abs ≤ pow2Z 950 ∧
    ∀ omHi : BitVec 64,
      0 + f64ValRat ogHi ≤ f64ValRat omHi →
      f64ValRat omHi ≤ 0 + f64ValRat ogHi + 4 * u64 * (0 + f64ValRat ogHi).abs + 4 * eta64 →
      (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 ∧
      ∀ dLo : BitVec 64,
        f64ValRat dualFitLo - f64ValRat omHi -
          4 * u64 * (f64ValRat dualFitLo - f64ValRat omHi).abs - 4 * eta64 ≤ f64ValRat dLo →
        f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omHi →
        B.dualObj θ - R.E_dual_lo ≤ f64ValRat dLo ∧ f64ValRat dLo ≤ B.dualObj θ := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have ⟨hMconj868, hMdfit866⟩ := regime_M_conj_le_868 R
  have ⟨hδcNN, hpδc860⟩ := regime_δ_conj_le_860 R
  have hMconjNN : 0 ≤ R.M_conj := R.M_conj_nonneg
  have hMdfitNN : 0 ≤ R.M_dfit := R.M_dfit_nonneg
  have hSumAbs : (finSum (fun c : Fin p => B.conjCoord c (B.xtVec θ c))).abs ≤ R.M_conj := by
    have h1 := finSum_abs_le_l1 (fun c : Fin p => B.conjCoord c (B.xtVec θ c)); unfold l1Norm at h1
    have h2 : finSum (fun c : Fin p => (B.conjCoord c (B.xtVec θ c)).abs) ≤
        finSum (fun _ : Fin p => R.M_β * (R.M_dual_v + R.M_lam) + R.M_ρ * ratSq R.M_β) :=
      finSum_le fun c => regime_conjCoord_abs_le R hθBd c
    rw [finSum_const] at h2; unfold BwenBoxRegime.M_conj; grind
  have h16pu : 16 * ((p : Rat) + 1) * u64 ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by unfold u64; rw [← pow2Z_add]; rfl
    have h1 : 32 * pow2Z (-33) = pow2Z (-28) := by
      rw [show (-28 : Int) = ((5 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 5]; grind
    have hle := pow2Z_le_of_le (show (-28 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have h2 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt u64_pos); grind
  have hOgAbs : (f64ValRat ogHi).abs ≤
      2 * R.M_conj + (3 / 2) * (p : Rat) * R.δ_conj + 16 * ((p : Rat) + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h16pu hMconjNN
    have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hSumAbs ⊢; grind
  have h80e : 80 * ((n : Rat) + (p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
    have h2 := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    have h3 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have h256 : 256 * pow2Z (-1055) = pow2Z (-1047) := by
      rw [show (-1047 : Int) = ((8 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 8]
      grind
    have hle := pow2Z_le_of_le (show (-1047 : Int) ≤ 866 by omega)
    have := pow2Z_pos (-1055); grind
  have hog950 : (0 + f64ValRat ogHi).abs ≤ pow2Z 950 := by
    have h1 : 16 * ((p : Rat) + 1) * eta64 ≤ pow2Z 866 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
      have := eta64_pos; grind
    have h860 : pow2Z 860 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h871 : pow2Z 871 = 8 * pow2Z 868 := by
      rw [show (871 : Int) = ((3 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (871 : Int) ≤ 950 by omega)
    have := pow2Z_pos 868; rw [show (0 : Rat) + f64ValRat ogHi = f64ValRat ogHi by grind]; grind
  refine ⟨hog950, fun omHi homGe homLe => ?_⟩
  rw [show (0 : Rat) + f64ValRat ogHi = f64ValRat ogHi by grind] at homGe homLe
  have hu4 := u64_4_le_one_div_8
  have hm4og := Rat.mul_le_mul_of_nonneg_left hOgAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hpδNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) hδcNN
  have h4uδ := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ (3 / 2) * (p : Rat) * R.δ_conj)
  have h4ue := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by grind : 0 ≤ 16 * ((p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have homUb : f64ValRat omHi ≤ finSum (fun c => B.conjCoord c (B.xtVec θ c)) +
      (14 / 8) * (p : Rat) * R.δ_conj + 24 * ((p : Rat) + 1) * u64 * R.M_conj +
      22 * ((p : Rat) + 1) * eta64 := by
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
    have :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have homAbs : (f64ValRat omHi).abs ≤
      3 * R.M_conj + 2 * (p : Rat) * R.δ_conj + 22 * ((p : Rat) + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right
      (by have h1 := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
          have h2 : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
            rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt u64_pos)
          have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
            unfold u64; rw [← pow2Z_add]; rfl
          have h64 : 64 * pow2Z (-33) = pow2Z (-27) := by
            rw [show (-27 : Int) = ((6 : Nat) : Int) + (-33) by omega,
              pow2Z_add, pow2Z_ofNat_eq 6]; grind
          have hle := pow2Z_le_of_le (show (-27 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
          have := pow2Z_pos (-33); grind : 24 * ((p : Rat) + 1) * u64 ≤ 1) hMconjNN
    have := Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)
    rw [rat_abs_le_iff] at hSumAbs ⊢; grind
  have hSubAbs : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤
      4 * R.M_dfit + 3 * R.M_conj + 2 * (p : Rat) * R.δ_conj +
      80 * ((n : Rat) + (p : Rat) + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat dualFitLo) (-f64ValRat omHi)
    rw [rat_abs_neg, show f64ValRat dualFitLo + -f64ValRat omHi =
      f64ValRat dualFitLo - f64ValRat omHi by grind] at htri
    have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have hpe1 := Rat.mul_le_mul_of_nonneg_right hp1R (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    have := eta64_pos; grind
  have hSub950 : (f64ValRat dualFitLo - f64ValRat omHi).abs ≤ pow2Z 950 := by
    have h860 : pow2Z 860 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h866 : pow2Z 866 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h872 : pow2Z 872 = 16 * pow2Z 868 := by
      rw [show (872 : Int) = ((4 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have hle := pow2Z_le_of_le (show (872 : Int) ≤ 950 by omega)
    have := pow2Z_pos 868; grind
  refine ⟨hSub950, fun dLo hdGe hdLe => ?_⟩
  have hm4sub := Rat.mul_le_mul_of_nonneg_left hSubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uδ2 := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 2 * (p : Rat) * R.δ_conj)
  have h4ue2 := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by grind : 0 ≤ 80 * ((n : Rat) + (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
  have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMdfitNN
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h1
  have h3 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMconjNN
  have h4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) h3
  have h5 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  have h6 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
  have h7 := eta64_pos
  unfold BwenProblem.dualObj BwenBoxRegime.E_dual_lo; grind


end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualLowerCompMath
