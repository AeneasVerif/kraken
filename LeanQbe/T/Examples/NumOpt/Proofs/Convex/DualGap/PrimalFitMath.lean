/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.PrimalCompMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64DotComp
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `NumOpt.Proofs.DualGap.PrimalFitMath`: Pure Bounds for Vectorized `bwen_primal_upper` (`<= std3`)

Pure rounding & overflow bounds for the AVX2/AVX-512 vectorized residual-norm path in
`bwen_primal_upper` (`iv_dot_and_norm_f64` + `PuNormCtx` + `f64_sqrt_hi` Cauchy–Schwarz fit bound),
discharging the exact `r2_hi` upper bound expected by `PrimalComp.pu_reg_comp_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitMath

open LeanQbe.T LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64DotComp
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalCompMath
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. `PuNormCtx` Scalar Chain & `inv_1mc_hi` Tight Upper Bound -/

/-- Pure bounds for the 6-step `PuNormCtx` scalar prelude in `bwen_primal_upper`:
guarantees all intermediate values stay `≤ 2^950`, `n_denom_lo ≥ 3/4`, `one_m_c_lo ≥ 3/4`,
`eta_n ≤ 14 * n * eta64`, and `inv_1mc_hi ≤ 1 + 3 * n * u64 + 13 * u64`. -/
public theorem puFit_norm_scalar_chain {n : Nat} (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) :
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
                  0 ≤ f64ValRat inv1mcHi ∧
                  f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64 := by
  have hu4 : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h51, h16]; exact pow2Z_le_of_le (by omega)
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    rw [pow2Z_20_mul_u64] at hm; exact hm
  have hne1054 : (n : Rat) * (2 * eta64) ≤ pow2Z (-1054) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    have hpow : pow2Z ((20 : Nat) : Int) * (2 * eta64) = pow2Z (-1054) := by
      unfold eta64; rw [show (-1054 : Int) = ((20 : Nat) : Int) + (-1074) by omega,
        pow2Z_add, show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]
    grind
  have he4LeU : 4 * eta64 ≤ (1 / 16) * u64 := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : (1 / 16) * u64 = pow2Z (-57) := by
      unfold u64; have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
        rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
      rw [h16, ← pow2Z_add]; rfl
    rw [h1, h2]; exact pow2Z_le_of_le (by omega)
  have he4Le : 4 * eta64 ≤ (1 / 16) * ((n : Rat) * u64) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt u64_pos); grind
  have h1le950 : (1 : Rat) ≤ pow2Z 950 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have h33le : pow2Z (-33) ≤ (1 : Rat) / 16 := by
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h16]; exact pow2Z_le_of_le (by omega)
  have h33p := pow2Z_pos (-33)
  have hnuNN0 : 0 ≤ (n : Rat) * u64 := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
  refine ⟨by rw [rat_abs_eq, ite_eq_left hnuNN0]
             exact Rat.le_trans hnu33 (pow2Z_le_of_le (by omega)),
          by rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg Rat.natCast_nonneg
               (by have := eta64_pos; grind))]
             exact Rat.le_trans hne1054 (pow2Z_le_of_le (by omega)),
          fun nuHi hnuGe hnuLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hnuNN0] at hnuLe
  have hnuNN : 0 ≤ f64ValRat nuHi := Rat.le_trans hnuNN0 hnuGe
  have hnuUb : f64ValRat nuHi ≤ (9 / 8) * ((n : Rat) * u64) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 hnuNN0; grind
  have hnuSmall : f64ValRat nuHi ≤ (1 : Rat) / 8 := by grind
  refine ⟨by rw [rat_abs_eq, ite_eq_left (by grind)]; grind, fun denomLo hdenGe hdenLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hdenGe
  have hden34 : (3 : Rat) / 4 ≤ f64ValRat denomLo := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat nuHi); grind
  have hdenPos : 0 < f64ValRat denomLo := by grind
  have hdivNN : 0 ≤ f64ValRat nuHi / f64ValRat denomLo := rat_div_nonneg hnuNN hdenPos
  have hdivLe : f64ValRat nuHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nuHi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat nuHi)
    grind
  refine ⟨hden34, by rw [rat_abs_eq, ite_eq_left hdivNN]; grind, fun coeffHi hcoeffGe hcoeffLe =>
    ?_⟩
  rw [rat_abs_eq, ite_eq_left hdivNN] at hcoeffLe
  have hcoeffNN : 0 ≤ f64ValRat coeffHi := Rat.le_trans hdivNN hcoeffGe
  have hcoeffUb : f64ValRat coeffHi ≤ (7 / 4) * (n : Rat) * u64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hdivLe (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ (4 / 3) * f64ValRat nuHi)
    grind
  have hcoeffSmall : f64ValRat coeffHi ≤ (1 : Rat) / 8 := by grind
  refine ⟨hcoeffNN, hcoeffUb, by rw [rat_abs_eq, ite_eq_left (by grind)]; grind,
    fun nEtaHi hneGe hneLe => ?_⟩
  have hne0 : 0 ≤ (n : Rat) * (2 * eta64) :=
    Rat.mul_nonneg Rat.natCast_nonneg (by have := eta64_pos; grind)
  rw [rat_abs_eq, ite_eq_left hne0] at hneLe
  have hneNN : 0 ≤ f64ValRat nEtaHi := Rat.le_trans hne0 hneGe
  have hneUb : f64ValRat nEtaHi ≤ (25 / 4) * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hu4 hne0
    have hm2 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have hneDivNN : 0 ≤ f64ValRat nEtaHi / f64ValRat denomLo := rat_div_nonneg hneNN hdenPos
  have hneDivLe : f64ValRat nEtaHi / f64ValRat denomLo ≤ (4 / 3) * f64ValRat nEtaHi := by
    rw [rat_div_le_iff hdenPos]
    have hm := Rat.mul_le_mul_of_nonneg_left hden34 (by grind : 0 ≤ (4 / 3) * f64ValRat nEtaHi)
    grind
  have hneDiv950 : (f64ValRat nEtaHi / f64ValRat denomLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hneDivNN]
    have hm1 := Rat.mul_le_mul_of_nonneg_right hne1054 (by decide : (0 : Rat) ≤ 7)
    have hle := pow2Z_le_of_le (show (-1050 : Int) ≤ 950 by omega)
    have h50 : 16 * pow2Z (-1054) = pow2Z (-1050) := by
      rw [show (-1050 : Int) = ((4 : Nat) : Int) + (-1054) by omega,
        pow2Z_add, pow2Z_ofNat_eq 4]; grind
    have := pow2Z_pos (-1054); grind
  refine ⟨hneDiv950, fun etaN hetaGe hetaLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hneDivNN] at hetaLe
  have hetaNN : 0 ≤ f64ValRat etaN := Rat.le_trans hneDivNN hetaGe
  have hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hu4 hneDivNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  refine ⟨hetaNN, hetaUb, fun oneMcLo homcGe homcLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at homcGe
  have homc34 : (3 : Rat) / 4 ≤ f64ValRat oneMcLo := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (by grind : 0 ≤ 1 - f64ValRat coeffHi); grind
  have homcPos : 0 < f64ValRat oneMcLo := by grind
  have hinvNN0 : 0 ≤ 1 / f64ValRat oneMcLo := rat_div_nonneg (by decide) homcPos
  have hinvLe43 : 1 / f64ValRat oneMcLo ≤ (4 : Rat) / 3 := by
    rw [rat_div_le_iff homcPos]; grind
  have hinv950 : (1 / f64ValRat oneMcLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hinvNN0]
    have h2 : (2 : Rat) ≤ pow2Z 950 := by
      have h1 : pow2Z ((1 : Nat) : Int) = 2 := pow2Z_ofNat_eq 1
      have hle := pow2Z_le_of_le (show ((1 : Nat) : Int) ≤ 950 by omega); grind
    grind
  refine ⟨homc34, hinv950, fun inv1mcHi hinvGe hinvLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hinvNN0] at hinvLe
  have hinvNN : 0 ≤ f64ValRat inv1mcHi := Rat.le_trans hinvNN0 hinvGe
  have homcLb : 1 - (7 / 4) * (n : Rat) * u64 - 5 * u64 ≤ f64ValRat oneMcLo := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (show 1 - f64ValRat coeffHi ≤ 1 by grind) (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  have hinvDiff : 1 / f64ValRat oneMcLo ≤ 1 + (7 / 3) * (n : Rat) * u64 + 7 * u64 := by
    rw [rat_div_le_iff homcPos]
    have hmul := Rat.mul_le_mul_of_nonneg_left homc34
      (by have := u64_pos; grind : 0 ≤ (7 / 3) * (n : Rat) * u64 + 7 * u64)
    have hexp : (1 + (7 / 3) * (n : Rat) * u64 + 7 * u64) * f64ValRat oneMcLo =
        f64ValRat oneMcLo + ((7 / 3) * (n : Rat) * u64 + 7 * u64) * f64ValRat oneMcLo := by grind
    have := u64_pos; rw [hexp]; grind
  have hinvUb : f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hinvLe43 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    grind
  exact ⟨hinvNN, hinvUb⟩

/-! ## 2. Row & Vector Norm Bounds from `PrimalResOuterComp` -/

private theorem puFit_M_r_le_421 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_r ≤ pow2Z 421 := by
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr R.hDims.2.2.2
  have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
    rwa [← pow2Z_add] at hm
  have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
  rw [← pow2Z_add] at hm
  have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
  have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
  unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind

/-- Entry & norm bounds on `r_hat` and `abs_hat` produced by `PrimalResOuterComp`, establishing
the preconditions for BOTH `iv_dot_and_norm_f64` calls AND the `normSq rVec - normSq res` bound. -/
public theorem puFit_rVec_aVec_bounds {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ c, P.lo c = some (loVal c)} {hhi : ∀ c, P.hi c = some (hiVal c)}
    {hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c}
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    {β : RVec P.p} {nnz : Nat} {rWs aWs : List (BitVec 64)}
    (hBox : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β)
    (hOut : PrimalResOuterComp P β R.M_y R.M_X R.M_β P.p nnz rWs aWs) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let rVec : RVec P.n := fun i => f64ValRat (rWs.getD i.val 0#64)
    let aVec : RVec P.n := fun i => f64ValRat (aWs.getD i.val 0#64)
    let M_ent := (5 / 4) * R.M_r + 2 * (P.p : Rat) * eta64
    0 ≤ M_ent ∧
    (P.n : Rat) * M_ent * M_ent ≤ pow2Z 870 ∧
    (∀ i : Fin P.n,
      f64IsFinite (rWs.getD i.val 0#64) = true ∧ (rVec i).abs ≤ M_ent ∧
      f64IsFinite (aWs.getD i.val 0#64) = true ∧ (aVec i).abs ≤ M_ent) ∧
    normSq rVec ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 ∧
    normSq aVec ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 ∧
    normSq rVec ≤ normSq (B.res β) +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let rVec : RVec P.n := fun i => f64ValRat (rWs.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs.getD i.val 0#64)
  let M_ent := (5 / 4) * R.M_r + 2 * (P.p : Rat) * eta64
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hp1 : 1 ≤ P.p := P.hp.1; have hnnzLe : nnz ≤ P.p := hOut.2.1
  have hMr0 := R.M_r_nonneg; have hMr421 := puFit_M_r_le_421 R
  have hn20 : (P.n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (P.p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have huSmall : u64 ≤ (1 : Rat) / 16 := by
    unfold u64; have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h16]; exact pow2Z_le_of_le (by omega)
  have hpe1055 : (P.p : Rat) * eta64 ≤ pow2Z (-1055) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    rw [pow2Z_20_mul_eta64] at hm; exact hm
  have hMent0 : 0 ≤ M_ent := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    dsimp only [M_ent]; grind
  have hMent422 : M_ent ≤ pow2Z 422 := by
    have hle := pow2Z_le_of_le (show (-1055 : Int) ≤ 418 by omega)
    have h421 : pow2Z 421 = 8 * pow2Z 418 := by
      rw [show (421 : Int) = 420 + 1 by omega, pow2Z_add_one,
          show (420 : Int) = 419 + 1 by omega, pow2Z_add_one,
          show (419 : Int) = 418 + 1 by omega, pow2Z_add_one]; grind
    have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
    have := pow2Z_pos 418; dsimp only [M_ent]; grind
  have hMentSq : (P.n : Rat) * M_ent * M_ent ≤ pow2Z 870 := by
    have h1 := rat_mul_le_mul hMent0 hMent0 hMent422 hMent422
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.natCast_nonneg (a := P.n)) (Rat.mul_nonneg hMent0 hMent0)
      hn20 h1
    rw [← pow2Z_add] at h2
    have hle := pow2Z_le_of_le (show ((20 : Nat) : Int) + (422 + 422) ≤ 870 by omega)
    grind
  have hpow54 : ratPow (1 + u64) nnz ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4 (by omega)
  have hpowDiff : ratPow (1 + u64) nnz - 1 ≤ (5 / 4) * (P.p : Rat) * u64 := by
    have hpu33 : (nnz : Rat) * u64 ≤ pow2Z (-33) := by
      have h1 : (nnz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
      have hm1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h1 hp20) (Rat.le_of_lt u64_pos)
      rw [pow2Z_20_mul_u64] at hm1; exact hm1
    have h33 : pow2Z (-33) ≤ (1 : Rat) / 8 := by
      have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
        rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
      rw [h8]; exact pow2Z_le_of_le (by omega)
    have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) nnz (by grind)
    unfold highamGamma at hgam
    have hdiv : (nnz : Rat) * u64 / (1 - (nnz : Rat) * u64) ≤ (5 / 4) * ((nnz : Rat) * u64) := by
      rw [rat_div_le_iff (by grind)]
      have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := nnz)) (Rat.le_of_lt u64_pos)
      have hm := Rat.mul_le_mul_of_nonneg_right (show (5 / 4) * (1 - (nnz : Rat) * u64) ≥ 1 by
        grind) hnn
      grind
    have hnp : (nnz : Rat) * u64 ≤ (P.p : Rat) * u64 :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hnnzLe) (Rat.le_of_lt u64_pos)
    grind
  have hRowAll : ∀ i : Fin P.n,
      f64IsFinite (rWs.getD i.val 0#64) = true ∧ (rVec i).abs ≤ M_ent ∧
      f64IsFinite (aWs.getD i.val 0#64) = true ∧ (aVec i).abs ≤ M_ent ∧
      (rVec i - B.res β i).abs ≤
        (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64 := by
    intro i
    have hRi := hOut.2.2.2.2 i
    rw [rangeSum_full] at hRi
    rcases hRi with ⟨Sp, Pabs, hrF, haF, hPnn, hSpAbs, hPbd, _, haNN, hrErr, _, haHi, hSpErr⟩
    have hPmr : Pabs ≤ (1 + u64) * R.M_r + (P.p : Rat) * eta64 := by
      have hnnzR : (nnz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
      have hTerm0 : 0 ≤ (1 + u64) * (R.M_X * R.M_β) + eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
          (Rat.mul_nonneg R.hMX R.hMβ)
        have := eta64_pos; grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hnnzR hTerm0
      have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt u64_pos) R.hMy
      unfold BwenBoxRegime.M_r; grind
    have hpow17 : ratPow (1 + u64) nnz ≤ (17 : Rat) / 16 := by
      have hpu : (P.p : Rat) * u64 ≤ pow2Z (-33) := by
        have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
        rwa [pow2Z_20_mul_u64] at hm
      have h33 : pow2Z (-33) ≤ (1 : Rat) / 32 := by
        have h5 : (1 : Rat) / 32 = pow2Z (-5) := by
          rw [show (-5 : Int) = -(5 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 5]; grind
        rw [h5]; exact pow2Z_le_of_le (by omega)
      grind
    have h17P : (17 / 16) * Pabs ≤ M_ent := by
      have hm := Rat.mul_le_mul_of_nonneg_right huSmall hMr0
      have hpe0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      dsimp only [M_ent]; grind
    have hrAbs : (rVec i).abs ≤ M_ent := by
      have htri := rat_abs_add_le (rVec i - Sp) Sp
      rw [show rVec i - Sp + Sp = rVec i by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_right hpow17 hPnn
      dsimp only [rVec]; grind
    have haAbs : (aVec i).abs ≤ M_ent := by
      dsimp only [aVec]; rw [rat_abs_eq, ite_eq_left haNN]
      have hm := Rat.mul_le_mul_of_nonneg_right hpow17 hPnn; grind
    have hdiff : (rVec i - B.res β i).abs ≤
        (5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64 := by
      have htri := rat_abs_add_le (rVec i - Sp) (Sp - B.res β i)
      rw [show rVec i - Sp + (Sp - B.res β i) = rVec i - B.res β i by grind] at htri
      have hu1 : u64 / (1 - u64) ≤ (5 / 4) * u64 := by
        rw [rat_div_le_iff (by grind)]
        have hm := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ (5 / 4) * (1 - u64) by grind)
          (Rat.le_of_lt u64_pos)
        grind
      have hnnz1 : (nnz : Rat) / (1 - u64) ≤ (5 / 4) * (P.p : Rat) := by
        rw [rat_div_le_iff (by grind)]
        have h1 : (nnz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hnnzLe
        have hm := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ (5 / 4) * (1 - u64) by grind)
          (Rat.natCast_nonneg (a := P.p))
        grind
      have hsumC : (ratPow (1 + u64) nnz - 1) + u64 / (1 - u64) ≤
          (5 / 4) * ((P.p : Rat) + 1) * u64 := by grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hsumC hPnn
      have hP16 : Pabs ≤ (17 / 16) * R.M_r + (P.p : Rat) * eta64 := by
        have := Rat.mul_le_mul_of_nonneg_right huSmall hMr0; grind
      have hm2 := Rat.mul_le_mul_of_nonneg_left hP16
        (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ (5 / 4) * ((P.p : Rat) + 1))
          (Rat.le_of_lt u64_pos))
      have hpuSmall : (5 / 4) * ((P.p : Rat) + 1) * u64 ≤ (1 : Rat) / 4 := by
        have hp21 : ((P.p : Rat) + 1) * u64 ≤ pow2Z (-32) := by
          have h1 : (P.p : Rat) + 1 ≤ 2 * pow2Z ((20 : Nat) : Int) := by
            have := pow2Z_pos ((20 : Nat) : Int)
            have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
              rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
            grind
          have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
          have h32 : 2 * pow2Z (-33) = pow2Z (-32) := (pow2Z_add_one (-33)).symm
          rw [show 2 * pow2Z ((20 : Nat) : Int) * u64 =
            2 * (pow2Z ((20 : Nat) : Int) * u64) by grind,
            pow2Z_20_mul_u64, h32] at hm
          exact hm
        have h32 : pow2Z (-32) ≤ (1 : Rat) / 8 := by
          have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
            rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
          rw [h8]; exact pow2Z_le_of_le (by omega)
        grind
      have hm3 := Rat.mul_le_mul_of_nonneg_right hpuSmall
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos))
      have hm4 := Rat.mul_le_mul_of_nonneg_right hnnz1 (Rat.le_of_lt eta64_pos)
      have hresEq : P.y i - finSum (fun c : Fin P.p => P.X i c * β c) = B.res β i := rfl
      rw [hresEq] at hSpErr
      have hpm := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind :
        0 ≤ ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) hMr0
      have hpe0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      have := eta64_pos; dsimp only [rVec]; grind
    exact ⟨hrF, hrAbs, haF, haAbs, hdiff⟩
  have hMentSqPt : ratSq M_ent ≤ (8 / 5) * ratSq R.M_r +
      6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    have hpe1 : 2 * (P.p : Rat) * eta64 ≤ 1 := by
      have h54 : 2 * pow2Z (-1055) = pow2Z (-1054) := (pow2Z_add_one (-1055)).symm
      have hle := pow2Z_le_of_le (show (-1054 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
    have hpeSq := Rat.mul_le_mul_of_nonneg_right hpe1
      (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ 2 * (P.p : Rat))
        (Rat.le_of_lt eta64_pos))
    have hMrNN2 : 0 ≤ ratSq R.M_r := ratSq_nonneg _
    have hpe0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    have hpeMr := Rat.mul_nonneg hpe0 hMr0
    have hMrE := Rat.mul_nonneg hMr0 (Rat.le_of_lt eta64_pos)
    have := eta64_pos
    dsimp only [M_ent]; unfold ratSq at hMrNN2 ⊢; grind
  have hNormBd : ∀ v : RVec P.n, (∀ i : Fin P.n, (v i).abs ≤ M_ent) →
      normSq v ≤ (8 / 5) * (P.n : Rat) * ratSq R.M_r +
        6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := fun v hv => by
    unfold normSq
    have h1 := finSum_le (f := fun i : Fin P.n => ratSq (v i))
      (g := fun _ : Fin P.n => ratSq M_ent) fun i =>
        rat_sq_le_sq_of_abs_le (by rw [rat_abs_eq M_ent, ite_eq_left hMent0]; exact hv i)
    rw [finSum_const] at h1
    have hm := Rat.mul_le_mul_of_nonneg_left hMentSqPt (Rat.natCast_nonneg (a := P.n))
    grind
  have hResDiff : normSq rVec ≤ normSq (B.res β) +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
      6 * (P.n : Rat) * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64 := by
    unfold normSq
    have hpt : ∀ i : Fin P.n, ratSq (rVec i) ≤ ratSq (B.res β i) +
        (6 * ((P.p : Rat) + 1) * u64 * ratSq R.M_r +
         6 * ((P.p : Rat) + 1) * (R.M_r + 1) * eta64) := fun i => by
      have hEx : (B.res β i).abs ≤ R.M_r := by
        unfold BwenProblem.res BwenProblem.matVec vecSub BwenBoxRegime.M_r
        have htri := rat_abs_add_le (B.y i) (-(finSum fun j : Fin P.p => B.X i j * β j))
        rw [rat_abs_neg, show B.y i + -(finSum fun j : Fin P.p => B.X i j * β j) =
          B.y i - finSum fun j : Fin P.p => B.X i j * β j by grind] at htri
        have ha := finSum_abs_le_l1 (fun j : Fin P.p => B.X i j * β j); unfold l1Norm at ha
        have hb : finSum (fun j : Fin P.p => (B.X i j * β j).abs) ≤
            finSum (fun _ : Fin P.p => R.M_X * R.M_β) := by
          refine finSum_le fun j => ?_; rw [rat_abs_mul]
          have hβj : (β j).abs ≤ R.M_β := by
            have ⟨hl, hh⟩ := hBox j; have ⟨hlB, hhB⟩ := R.hbox j
            rw [rat_abs_le_iff] at hlB hhB ⊢; grind
          exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) hβj
        rw [finSum_const] at hb
        have := R.hy i; grind
      have hrAbs := (hRowAll i).2.1
      have hdiff := (hRowAll i).2.2.2.2
      have hSqDiff : ratSq (rVec i) - ratSq (B.res β i) ≤
          (rVec i - B.res β i).abs * ((rVec i).abs + (B.res β i).abs) := by
        have h1 : ratSq (rVec i) - ratSq (B.res β i) =
            (rVec i - B.res β i) * (rVec i + B.res β i) := by unfold ratSq; grind
        have h2 : (rVec i - B.res β i) * (rVec i + B.res β i) ≤
            ((rVec i - B.res β i) * (rVec i + B.res β i)).abs :=
          (rat_abs_le_iff.mp Rat.le_refl).2
        rw [rat_abs_mul] at h2
        have htri := rat_abs_add_le (rVec i) (B.res β i)
        have hm := Rat.mul_le_mul_of_nonneg_left htri (rat_abs_nonneg (rVec i - B.res β i))
        grind
      have hsumBd : (rVec i).abs + (B.res β i).abs ≤ (9 / 4) * R.M_r + 2 * (P.p : Rat) * eta64 := by
        dsimp only [M_ent] at hrAbs; grind
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (by have := rat_abs_nonneg (rVec i); have := rat_abs_nonneg (B.res β i); grind) hdiff hsumBd
      have hpe1 : 2 * (P.p : Rat) * eta64 ≤ 1 := by
        have h54 : 2 * pow2Z (-1055) = pow2Z (-1054) := (pow2Z_add_one (-1055)).symm
        have hle := pow2Z_le_of_le (show (-1054 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle; grind
      have hpu1 : (5 / 2) * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
        have hp21 : ((P.p : Rat) + 1) * u64 ≤ pow2Z (-32) := by
          have h1 : (P.p : Rat) + 1 ≤ 2 * pow2Z ((20 : Nat) : Int) := by
            have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
              rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
            grind
          have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
          have h32 : 2 * pow2Z (-33) = pow2Z (-32) := (pow2Z_add_one (-33)).symm
          rw [show 2 * pow2Z ((20 : Nat) : Int) * u64 =
            2 * (pow2Z ((20 : Nat) : Int) * u64) by grind,
            pow2Z_20_mul_u64, h32] at hm
          exact hm
        have h32 : pow2Z (-32) ≤ (1 : Rat) / 16 := by
          have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
            rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
          rw [h16]; exact pow2Z_le_of_le (by omega)
        grind
      have hmA := Rat.mul_le_mul_of_nonneg_right hpu1
        (Rat.mul_nonneg hMr0 (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := P.p); grind :
          0 ≤ 2 * (P.p : Rat)) (Rat.le_of_lt eta64_pos)))
      have hmB := Rat.mul_le_mul_of_nonneg_right hpe1
        (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.p); grind : 0 ≤ 2 * ((P.p : Rat) + 1))
          (Rat.le_of_lt eta64_pos))
      have hp1R : (0 : Rat) ≤ (P.p : Rat) + 1 := by have := Rat.natCast_nonneg (a := P.p); grind
      have hMrSq0 := ratSq_nonneg R.M_r
      have hpe0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
      have hMrE := Rat.mul_nonneg hMr0 hpe0
      have hMrE2 := Rat.mul_nonneg hMr0 (Rat.le_of_lt eta64_pos)
      have hpe1' := Rat.mul_nonneg hp1R (Rat.le_of_lt eta64_pos)
      have hpLe : (P.p : Rat) ≤ (P.p : Rat) + 1 := by grind
      have hmP1 := Rat.mul_le_mul_of_nonneg_right hpLe hMrE2
      have hpuMr2 := Rat.mul_nonneg (Rat.mul_nonneg hp1R (Rat.le_of_lt u64_pos)) hMrSq0
      have hProdExp : ((5 / 2) * ((P.p : Rat) + 1) * u64 * R.M_r + 2 * ((P.p : Rat) + 1) * eta64) *
          ((9 / 4) * R.M_r + 2 * (P.p : Rat) * eta64) =
          (45 / 8) * (((P.p : Rat) + 1) * u64 * (R.M_r * R.M_r)) +
          ((5 / 2) * ((P.p : Rat) + 1) * u64) * (R.M_r * (2 * (P.p : Rat) * eta64)) +
          (9 / 2) * (((P.p : Rat) + 1) * (R.M_r * eta64)) +
          (2 * (P.p : Rat) * eta64) * (2 * ((P.p : Rat) + 1) * eta64) := by grind
      have := eta64_pos; have := u64_pos
      unfold ratSq at hSqDiff hMrSq0 hpuMr2 ⊢; grind
    have hsum := finSum_le hpt
    rw [finSum_add, finSum_const] at hsum; grind
  exact ⟨hMent0, hMentSq, fun i => ⟨(hRowAll i).1, (hRowAll i).2.1, (hRowAll i).2.2.1,
      (hRowAll i).2.2.2.1⟩,
    hNormBd rVec (fun i => (hRowAll i).2.1),
    hNormBd aVec (fun i => (hRowAll i).2.2.2.1), hResDiff⟩

/-! ## 3. `r2_base` / `a2_hi` Rounding & Vectorized Cauchy–Schwarz `r2_hi` Chain -/

/-- Bounds `f64_mul_hi(inv_1mc_hi, f64_add_hi(raw, eta_n))` from `iv_dot_and_norm_f64`. -/
public theorem puFit_norm_base_ub {n p : Nat} {v : RVec n} {M_r : Rat}
    {raw etaN inv1mcHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hMr0 : 0 ≤ M_r) (hMr421 : M_r ≤ pow2Z 421)
    (hNormBd : normSq v ≤ (8 / 5) * (n : Rat) * ratSq M_r +
      6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hRawNN : 0 ≤ f64ValRat raw)
    (hRawBd : ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat raw - normSq v).abs ≤ (ratPow (1 + u64) d - 1) * normSq v + c_eta * eta64)
    (hetaNN : 0 ≤ f64ValRat etaN) (hetaUb : f64ValRat etaN ≤ 14 * (n : Rat) * eta64)
    (hinvNN : 0 ≤ f64ValRat inv1mcHi)
    (hinvUb : f64ValRat inv1mcHi ≤ 1 + 3 * (n : Rat) * u64 + 13 * u64) :
    (f64ValRat raw + f64ValRat etaN).abs ≤ pow2Z 950 ∧
    ∀ sumHi : BitVec 64,
      f64ValRat raw + f64ValRat etaN ≤ f64ValRat sumHi →
      f64ValRat sumHi ≤ f64ValRat raw + f64ValRat etaN +
        4 * u64 * (f64ValRat raw + f64ValRat etaN).abs + 4 * eta64 →
      (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 ∧
      ∀ baseHi : BitVec 64,
        f64ValRat inv1mcHi * f64ValRat sumHi ≤ f64ValRat baseHi →
        f64ValRat baseHi ≤ f64ValRat inv1mcHi * f64ValRat sumHi +
          4 * u64 * (f64ValRat inv1mcHi * f64ValRat sumHi).abs + 4 * eta64 →
        0 ≤ f64ValRat baseHi ∧
        f64ValRat baseHi ≤ normSq v +
          (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
          16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
          22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 ∧
        f64ValRat baseHi ≤ pow2Z 890 := by
  have hu4 : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h51, h16]; exact pow2Z_le_of_le (by omega)
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hnu33 : (n : Rat) * u64 ≤ pow2Z (-33) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
    rwa [pow2Z_20_mul_u64] at hm
  have h33 : pow2Z (-33) ≤ (1 : Rat) / 1024 := by
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    rw [h10]; exact pow2Z_le_of_le (by omega)
  have hu1024 : u64 ≤ (1 : Rat) / 1024 := by
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    unfold u64; rw [h10]; exact pow2Z_le_of_le (by omega)
  rcases hRawBd with ⟨d, c_eta, hdLe, hcLe, hrawErr⟩
  have hpow54 : ratPow (1 + u64) d ≤ (5 : Rat) / 4 := ratPow_one_add_u64_le_5_4 (by omega)
  have hpowDiff : ratPow (1 + u64) d - 1 ≤ (5 / 4) * (n : Rat) * u64 := by
    have hdn : (d : Rat) * u64 ≤ (n : Rat) * u64 :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hdLe) (Rat.le_of_lt u64_pos)
    have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) d (by grind)
    unfold highamGamma at hgam
    have hdiv : (d : Rat) * u64 / (1 - (d : Rat) * u64) ≤ (5 / 4) * ((d : Rat) * u64) := by
      rw [rat_div_le_iff (by grind)]
      have hdnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := d)) (Rat.le_of_lt u64_pos)
      have hm := Rat.mul_le_mul_of_nonneg_right
        (show (1 : Rat) ≤ (5 / 4) * (1 - (d : Rat) * u64) by grind) hdnn
      grind
    grind
  have hnv0 := normSq_nonneg v
  rw [rat_abs_le_iff] at hrawErr
  have hcEta : c_eta * eta64 ≤ (5 / 4) * (n : Rat) * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hpow54 (Rat.natCast_nonneg (a := n))
    have hm2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hcLe hm1) (Rat.le_of_lt eta64_pos)
    grind
  have hrawLe : f64ValRat raw ≤ (1 + (5 / 4) * (n : Rat) * u64) * normSq v +
      (5 / 4) * (n : Rat) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hpowDiff hnv0; grind
  have hNorm868 : normSq v ≤ pow2Z 868 := by
    have hMrSq : ratSq M_r ≤ pow2Z 842 := by
      have hm := rat_mul_le_mul hMr0 hMr0 hMr421 hMr421; rwa [← pow2Z_add] at hm
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r) hn20 hMrSq
    rw [← pow2Z_add] at h1
    have hnp : (n : Rat) * ((p : Rat) + 1) ≤ pow2Z ((41 : Nat) : Int) := by
      have hp1' : (p : Rat) + 1 ≤ pow2Z ((21 : Nat) : Int) := by
        have h21 : pow2Z ((21 : Nat) : Int) = 2 * pow2Z ((20 : Nat) : Int) := by
          rw [pow2Z_ofNat_eq 21, pow2Z_ofNat_eq 20]; grind
        have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
          rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        grind
      have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (by grind) hn20 hp1'
      rwa [← pow2Z_add] at hm
    have hMr1 : M_r + 1 ≤ pow2Z 422 := by
      have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
      have h1l : (1 : Rat) ≤ pow2Z 421 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      grind
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (by grind))
      (by grind) hnp hMr1
    rw [← pow2Z_add] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt eta64_pos)
    have hpow : pow2Z (((41 : Nat) : Int) + 422) * eta64 = pow2Z (-612) := by
      unfold eta64; rw [← pow2Z_add]; rfl
    have hle1 : pow2Z (-612) ≤ pow2Z 862 := pow2Z_le_of_le (by omega)
    have h868 : pow2Z 868 = 64 * pow2Z 862 := by
      rw [show (868 : Int) = ((6 : Nat) : Int) + 862 by omega, pow2Z_add, pow2Z_ofNat_eq 6]; grind
    have := pow2Z_pos 862; grind
  have hne862 : (n : Rat) * eta64 ≤ pow2Z 862 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
    rw [pow2Z_20_mul_eta64] at hm
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have hsumArgLe : f64ValRat raw + f64ValRat etaN ≤
      (1 + (5 / 4) * (n : Rat) * u64) * normSq v + 16 * (n : Rat) * eta64 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos); grind
  have hsumArg950 : (f64ValRat raw + f64ValRat etaN).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have hm := Rat.mul_le_mul_of_nonneg_right (show 1 + (5 / 4) * (n : Rat) * u64 ≤ 2 by grind) hnv0
    have hle1 : pow2Z 862 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h874 : pow2Z 874 = 64 * pow2Z 868 := by
      rw [show (874 : Int) = ((6 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 6]; grind
    have hle2 : pow2Z 874 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 868; grind
  refine ⟨hsumArg950, fun sumHi hsumGe hsumLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hsumLe
  have hsumNN : 0 ≤ f64ValRat sumHi := by grind
  have hne0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt eta64_pos)
  have hsumUb : f64ValRat sumHi ≤
      (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) * normSq v + 22 * (n : Rat) * eta64 := by
    have hm1 :=
      Rat.mul_le_mul_of_nonneg_left hsumArgLe (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right
      (show (1 + 4 * u64) * (1 + (5 / 4) * (n : Rat) * u64) ≤
          1 + (5 / 4) * (n : Rat) * u64 + 5 * u64 by
        have hm3 := Rat.mul_le_mul_of_nonneg_right (show (5 / 4) * (n : Rat) * u64 ≤ 1 / 4 by grind)
          (by have := u64_pos; grind : 0 ≤ 4 * u64)
        grind) hnv0
    have hm3 := Rat.mul_le_mul_of_nonneg_right (show (1 + 4 * u64) * 16 ≤ 18 by grind) hne0
    have hm4 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have hinv32 : f64ValRat inv1mcHi ≤ (3 : Rat) / 2 := by grind
  have hmul950 : (f64ValRat inv1mcHi * f64ValRat sumHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hinvNN hsumNN)]
    have hsum875 : f64ValRat sumHi ≤ 2 * pow2Z 868 + 22 * pow2Z 862 := by
      have hm := Rat.mul_le_mul_of_nonneg_right
        (show 1 + (5 / 4) * (n : Rat) * u64 + 5 * u64 ≤ 2 by grind) hnv0
      grind
    have hm := rat_mul_le_mul hinvNN hsumNN hinv32 hsum875
    have hle1 : pow2Z 862 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h874 : pow2Z 874 = 64 * pow2Z 868 := by
      rw [show (874 : Int) = ((6 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 6]; grind
    have hle2 : pow2Z 874 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 868; grind
  refine ⟨hmul950, fun baseHi hbaseGe hbaseLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hinvNN hsumNN)] at hbaseLe
  have hbaseNN : 0 ≤ f64ValRat baseHi := Rat.le_trans (Rat.mul_nonneg hinvNN hsumNN) hbaseGe
  have hProdCoeff : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) *
      (1 + (5 / 4) * (n : Rat) * u64 + 5 * u64) ≤ 1 + 5 * (n : Rat) * u64 + 24 * u64 := by
    have hA : 3 * (n : Rat) * u64 + 13 * u64 ≤ 1 / 16 := by grind
    have hB : (5 / 4) * (n : Rat) * u64 + 5 * u64 ≤ 1 / 16 := by grind
    have hnu0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos)
    have hmA := Rat.mul_le_mul_of_nonneg_left hA (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hmB := Rat.mul_le_mul_of_nonneg_left hB (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hmAB := Rat.mul_le_mul_of_nonneg_left hB (by have := u64_pos; grind :
      0 ≤ 3 * (n : Rat) * u64 + 13 * u64)
    have hm4AB := Rat.mul_le_mul_of_nonneg_left hmAB (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have := u64_pos; grind
  have hbaseStep : f64ValRat baseHi ≤ normSq v + (5 * (n : Rat) * u64 + 24 * u64) * normSq v +
      29 * (n : Rat) * eta64 := by
    have hm1 := rat_mul_le_mul hinvNN hsumNN hinvUb hsumUb
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right hProdCoeff hnv0
    have hC2 : (1 + 4 * u64) * (1 + 3 * (n : Rat) * u64 + 13 * u64) * 22 ≤ 25 := by
      have hm := Rat.mul_le_mul_of_nonneg_right
        (show 3 * (n : Rat) * u64 + 13 * u64 ≤ 1 / 16 by grind)
        (by have := u64_pos; grind : 0 ≤ 4 * u64)
      grind
    have hm4 := Rat.mul_le_mul_of_nonneg_right hC2 hne0
    have hm5 := Rat.mul_le_mul_of_nonneg_right hn1R (Rat.le_of_lt eta64_pos)
    grind
  have hnpMrE0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind)) (by grind))
      (Rat.le_of_lt eta64_pos)
  have hExtra : (5 * (n : Rat) * u64 + 24 * u64) * normSq v ≤
      (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hcNN : 0 ≤ 5 * (n : Rat) * u64 + 24 * u64 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt u64_pos)
      have := u64_pos; grind
    have hcSmall : 5 * (n : Rat) * u64 + 24 * u64 ≤ (1 : Rat) / 16 := by grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hNormBd hcNN
    have h24 : 24 * (8 / 5) * u64 * ((n : Rat) * ratSq M_r) ≤
        20 * ((p : Rat) + 1) * (n : Rat) * u64 * ratSq M_r := by
      have hm := Rat.mul_le_mul_of_nonneg_right
        (show (24 : Rat) * (8 / 5) ≤ 20 * ((p : Rat) + 1) by grind)
        (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r)))
      grind
    have hmE := Rat.mul_le_mul_of_nonneg_right hcSmall (by grind :
      0 ≤ 6 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    grind
  have h29le : 29 * (n : Rat) * eta64 ≤ 15 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : (2 : Rat) ≤ ((p : Rat) + 1) * (M_r + 1) := by
      have hm := rat_mul_le_mul (by decide : (0 : Rat) ≤ 2) (by decide : (0 : Rat) ≤ 1)
        (by grind : (2 : Rat) ≤ (p : Rat) + 1) (by grind : (1 : Rat) ≤ M_r + 1)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 hne0
    grind
  have hBaseDiff : f64ValRat baseHi ≤ normSq v +
      (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      16 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by grind
  have hBaseTot : f64ValRat baseHi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hBigSmall : (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * u64 ≤ (1 : Rat) / 10 := by
      have hpu33 : ((p : Rat) + 1) * u64 ≤ 2 * pow2Z (-33) := by
        have h1 : (p : Rat) + 1 ≤ 2 * pow2Z ((20 : Nat) : Int) := by
          have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
            rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
          grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
        rw [show 2 * pow2Z ((20 : Nat) : Int) * u64 = 2 * (pow2Z ((20 : Nat) : Int) * u64) by grind,
          pow2Z_20_mul_u64] at hm
        exact hm
      have := pow2Z_pos (-33); grind
    have hm := Rat.mul_le_mul_of_nonneg_right hBigSmall
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r))
    have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r)
    have hrearr : (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r =
        (8 * (n : Rat) + 20 * ((p : Rat) + 1)) * u64 * ((n : Rat) * ratSq M_r) := by grind
    rw [hrearr] at hBaseDiff; grind
  have hBase890 : f64ValRat baseHi ≤ pow2Z 890 := by
    have hm :=
      Rat.mul_le_mul_of_nonneg_right (show 5 * (n : Rat) * u64 + 24 * u64 ≤ 1 by grind) hnv0
    have hle1 : pow2Z 862 ≤ pow2Z 868 := pow2Z_le_of_le (by omega)
    have h874 : pow2Z 874 = 64 * pow2Z 868 := by
      rw [show (874 : Int) = ((6 : Nat) : Int) + 868 by omega, pow2Z_add, pow2Z_ofNat_eq 6]; grind
    have hle2 : pow2Z 874 ≤ pow2Z 890 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 868; grind
  exact ⟨hbaseNN, hBaseDiff, hBaseTot, hBase890⟩

private theorem puFit_sqrt_sq_ub {x r : BitVec 64}
    (hxNN : 0 ≤ f64ValRat x) (hrNN : 0 ≤ f64ValRat r)
    (hSqrtUb : ∀ B : Rat, 0 ≤ B → f64ValRat x ≤ ratSq B →
      f64ValRat r ≤ (1 + 8 * u64) * B + 8 * eta64) :
    ratSq (f64ValRat r) ≤ (17 / 16) * f64ValRat x + 256 * eta64 := by
  by_cases hle : ratSq (f64ValRat r) ≤ (17 / 16) * f64ValRat x + 256 * eta64
  · exact hle
  · exfalso
    let B : Rat := (63 / 64) * f64ValRat r
    have hB0 : 0 ≤ B := by dsimp only [B]; grind
    have hBsq : f64ValRat x ≤ ratSq B := by
      have heq : ratSq B = (3969 / 4096) * ratSq (f64ValRat r) := by
        dsimp only [B]; unfold ratSq; grind
      have := eta64_pos; rw [heq]; grind
    have hrLe := hSqrtUb B hB0 hBsq
    have hu8 : 8 * u64 ≤ (1 : Rat) / 1024 := by
      have h50 : 8 * u64 = pow2Z (-50) := by
        unfold u64; rw [show (-50 : Int) = ((3 : Nat) : Int) + (-53) by omega,
          pow2Z_add, pow2Z_ofNat_eq 3]; grind
      have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
        rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
      rw [h50, h10]; exact pow2Z_le_of_le (by omega)
    have hcoeff : (1 + 8 * u64) * (63 / 64) ≤ (127 : Rat) / 128 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right hcoeff hrNN
    have hrSmall : f64ValRat r ≤ 1024 * eta64 := by dsimp only [B] at hrLe; grind
    have hsqSmall : ratSq (f64ValRat r) ≤ 256 * eta64 := by
      have h1 := rat_mul_le_mul hrNN hrNN hrSmall hrSmall
      have h1024e : 1024 * 1024 * eta64 ≤ 256 := by
        have h1055 : 1024 * 1024 * eta64 = pow2Z (-1055) := by
          unfold eta64; rw [show (-1055 : Int) = ((20 : Nat) : Int) + (-1075) by omega,
            pow2Z_add, pow2Z_ofNat_eq 20]; grind
        have hle' := pow2Z_le_of_le (show (-1055 : Int) ≤ 0 by omega)
        rw [pow2Z_zero] at hle'; grind
      have hm2 := Rat.mul_le_mul_of_nonneg_right h1024e (Rat.le_of_lt eta64_pos)
      unfold ratSq; grind
    grind

private theorem puFit_sqrt_le_450 {r : BitVec 64}
    (hrNN : 0 ≤ f64ValRat r) (hsq : ratSq (f64ValRat r) ≤ pow2Z 894) :
    f64ValRat r ≤ pow2Z 447 := by
  by_cases h : f64ValRat r ≤ pow2Z 447
  · exact h
  · exfalso
    have h894 : pow2Z 894 = ratSq (pow2Z 447) := by unfold ratSq; rw [← pow2Z_add]; rfl
    have hlt := rat_mul_pos (by grind : 0 < f64ValRat r - pow2Z 447)
      (by have := pow2Z_pos 447; grind : 0 < f64ValRat r + pow2Z 447)
    rw [h894] at hsq; unfold ratSq at hsq; grind

private theorem puFit_vec_cs_ub {n p : Nat} {res : RVec n} {M_r : Rat}
    {r2Base a2Hi rNormHi aNormHi sqrtNHi coeffHi etaTermHi caNorm snEta errNormHi
      rErr crossHi err2Hi ceSum r2Fin : BitVec 64}
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim) (hMr0 : 0 ≤ M_r)
    (hr2BaseDiff : f64ValRat r2Base ≤ normSq res +
      (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2BaseTot : f64ValRat r2Base ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hRnormSq : ratSq (f64ValRat rNormHi) ≤ (17 / 16) * f64ValRat r2Base + 256 * eta64)
    (hAnormSq : ratSq (f64ValRat aNormHi) ≤ (17 / 16) * f64ValRat a2Hi + 256 * eta64)
    (ha2HiTot : f64ValRat a2Hi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hSqrtNSq : ratSq (f64ValRat sqrtNHi) ≤ (3 / 2) * (n : Rat))
    (hrNormNN : 0 ≤ f64ValRat rNormHi) (haNormNN : 0 ≤ f64ValRat aNormHi)
    (hsqrtNNN : 0 ≤ f64ValRat sqrtNHi)
    (hcoeffUb : f64ValRat coeffHi ≤ (5 / 2) * ((p : Rat) + 1) * u64)
    (hetaUb : f64ValRat etaTermHi ≤ 7 * (p : Rat) * eta64)
    (hcaLe : f64ValRat caNorm ≤ f64ValRat coeffHi * f64ValRat aNormHi +
      4 * u64 * (f64ValRat coeffHi * f64ValRat aNormHi) + 4 * eta64)
    (hsnLe : f64ValRat snEta ≤ f64ValRat sqrtNHi * f64ValRat etaTermHi +
      4 * u64 * (f64ValRat sqrtNHi * f64ValRat etaTermHi) + 4 * eta64)
    (herrNN : 0 ≤ f64ValRat errNormHi)
    (herrLe : f64ValRat errNormHi ≤ f64ValRat caNorm + f64ValRat snEta +
      4 * u64 * (f64ValRat caNorm + f64ValRat snEta) + 4 * eta64)
    (hrErrLe : f64ValRat rErr ≤ f64ValRat rNormHi * f64ValRat errNormHi +
      4 * u64 * (f64ValRat rNormHi * f64ValRat errNormHi) + 4 * eta64)
    (hcrossLe : f64ValRat crossHi ≤ 2 * f64ValRat rErr + 4 * u64 * (2 * f64ValRat rErr) + 4 * eta64)
    (herr2Le : f64ValRat err2Hi ≤ f64ValRat errNormHi * f64ValRat errNormHi +
      4 * u64 * (f64ValRat errNormHi * f64ValRat errNormHi) + 4 * eta64)
    (hceLe : f64ValRat ceSum ≤ f64ValRat crossHi + f64ValRat err2Hi +
      4 * u64 * (f64ValRat crossHi + f64ValRat err2Hi) + 4 * eta64)
    (hr2FinLe : f64ValRat r2Fin ≤ f64ValRat r2Base + f64ValRat ceSum +
      4 * u64 * (f64ValRat r2Base + f64ValRat ceSum) + 4 * eta64) :
    f64ValRat r2Fin ≤ normSq res +
      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
      (n : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hu1024 : u64 ≤ (1 : Rat) / 1024 := by
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    unfold u64; rw [h10]; exact pow2Z_le_of_le (by omega)
  have hpu32 : ((p : Rat) + 1) * u64 ≤ (1 : Rat) / 4096 := by
    have h1 : (p : Rat) + 1 ≤ 2 * pow2Z ((20 : Nat) : Int) := by
      have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    have h32 : 2 * pow2Z (-33) = pow2Z (-32) := (pow2Z_add_one (-33)).symm
    rw [show 2 * pow2Z ((20 : Nat) : Int) * u64 = 2 * (pow2Z ((20 : Nat) : Int) * u64) by grind,
      pow2Z_20_mul_u64, h32] at hm
    have h12 : (1 : Rat) / 4096 = pow2Z (-12) := by
      rw [show (-12 : Int) = -(12 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 12]; grind
    have hle := pow2Z_le_of_le (show (-32 : Int) ≤ -12 by omega); grind
  have hnpMrE0 : 0 ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind)) (by grind))
      (Rat.le_of_lt eta64_pos)
  have h256le : 256 * eta64 ≤ 128 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) := by
      have hm1 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 2)
        hn1R (by grind : (2 : Rat) ≤ (p : Rat) + 1)
      have hm2 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 2) (by decide : (0 : Rat) ≤ 1)
        (by grind : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1)) (by grind : (1 : Rat) ≤ M_r + 1)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (by have := eta64_pos; grind : 0 ≤ 128 * eta64)
    grind
  have hRsqUb : ratSq (f64ValRat rNormHi) ≤ 2 * (n : Rat) * ratSq M_r +
      160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r); grind
  have hAsqUb : ratSq (f64ValRat aNormHi) ≤ 2 * (n : Rat) * ratSq M_r +
      160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r); grind
  have h1u2 : (1 + 4 * u64) * (1 + 4 * u64) ≤ (129 : Rat) / 128 := by
    have hu2048 : u64 ≤ (1 : Rat) / 2048 := by
      have h11 : (1 : Rat) / 2048 = pow2Z (-11) := by
        rw [show (-11 : Int) = -(11 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 11]; grind
      unfold u64; rw [h11]; exact pow2Z_le_of_le (by omega)
    have h9 : 1 + 4 * u64 ≤ (513 : Rat) / 512 := by grind
    have hm := rat_mul_le_mul (by have := u64_pos; grind) (by have := u64_pos; grind) h9 h9
    grind
  have herrLin : f64ValRat errNormHi ≤
      (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi +
      8 * (p : Rat) * eta64 * f64ValRat sqrtNHi + 14 * eta64 := by
    have hca1 : f64ValRat caNorm ≤ (1 + 4 * u64) * ((5 / 2) * ((p : Rat) + 1) * u64 *
        f64ValRat aNormHi) + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hcoeffUb haNormNN
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
      grind
    have hsn1 : f64ValRat snEta ≤ (1 + 4 * u64) * (7 * (p : Rat) * eta64 *
        f64ValRat sqrtNHi) + 4 * eta64 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hetaUb hsqrtNNN
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
      grind
    have hsumCS : f64ValRat caNorm + f64ValRat snEta ≤
        (1 + 4 * u64) * ((5 / 2) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi) +
        (1 + 4 * u64) * (7 * (p : Rat) * eta64 * f64ValRat sqrtNHi) + 8 * eta64 := by grind
    have hm3 := Rat.mul_le_mul_of_nonneg_left hsumCS (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hpuA0 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ ((p : Rat) + 1))
      (Rat.le_of_lt u64_pos)) haNormNN
    have hpeS0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p))
      (Rat.le_of_lt eta64_pos)) hsqrtNNN
    have hm4 := Rat.mul_le_mul_of_nonneg_right h1u2 hpuA0
    have hm5 := Rat.mul_le_mul_of_nonneg_right h1u2 hpeS0
    have h8e := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 9 / 8 by grind)
      (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
    have := eta64_pos; grind
  have hAM_RA : 2 * (f64ValRat rNormHi * f64ValRat aNormHi) ≤
      ratSq (f64ValRat rNormHi) + ratSq (f64ValRat aNormHi) := by
    have := ratSq_nonneg (f64ValRat rNormHi - f64ValRat aNormHi); unfold ratSq at *; grind
  have hAM_RS : 2 * (f64ValRat rNormHi * f64ValRat sqrtNHi) ≤
      4 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by
    have hM1p : 0 < M_r + 1 := by grind
    have hsq := ratSq_nonneg (f64ValRat rNormHi - (M_r + 1) * f64ValRat sqrtNHi)
    have h1 : 2 * ((M_r + 1) * (f64ValRat rNormHi * f64ValRat sqrtNHi)) ≤
        ratSq (f64ValRat rNormHi) + ratSq (M_r + 1) * ratSq (f64ValRat sqrtNHi) := by
      unfold ratSq at hsq ⊢; grind
    have h2 : ratSq (f64ValRat rNormHi) ≤
        (M_r + 1) * (2 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (show ratSq M_r ≤ (M_r + 1) * (M_r + 1) by
        unfold ratSq; grind) (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
      grind
    have h3 : ratSq (M_r + 1) * ratSq (f64ValRat sqrtNHi) ≤
        (M_r + 1) * (2 * (n : Rat) * (M_r + 1)) := by
      have hm := Rat.mul_le_mul_of_nonneg_left hSqrtNSq (ratSq_nonneg (M_r + 1))
      have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg (M_r + 1))
      unfold ratSq at hm hnn ⊢; grind
    have h4 : (M_r + 1) * (2 * (f64ValRat rNormHi * f64ValRat sqrtNHi)) ≤
        (M_r + 1) * (4 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64) := by
      grind
    have h5 := Rat.mul_le_mul_of_nonneg_left h4 (rat_div_nonneg (a := (1 : Rat)) (by decide) hM1p)
    have hne : M_r + 1 ≠ 0 := by grind
    have hl : (1 / (M_r + 1)) * ((M_r + 1) * (2 * (f64ValRat rNormHi * f64ValRat sqrtNHi))) =
        2 * (f64ValRat rNormHi * f64ValRat sqrtNHi) := by grind
    have hr : (1 / (M_r + 1)) * ((M_r + 1) *
        (4 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64)) =
        4 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by grind
    grind
  have hAM_R1 : 2 * f64ValRat rNormHi ≤
      3 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by
    have hM1p : 0 < M_r + 1 := by grind
    have hsq := ratSq_nonneg (f64ValRat rNormHi - (M_r + 1))
    have h1 : 2 * ((M_r + 1) * f64ValRat rNormHi) ≤
        ratSq (f64ValRat rNormHi) + ratSq (M_r + 1) := by unfold ratSq at hsq ⊢; grind
    have h2 : ratSq (f64ValRat rNormHi) ≤
        (M_r + 1) * (2 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (show ratSq M_r ≤ (M_r + 1) * (M_r + 1) by
        unfold ratSq; grind) (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
      grind
    have h3 : ratSq (M_r + 1) ≤ (M_r + 1) * ((n : Rat) * (M_r + 1)) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn1R (ratSq_nonneg (M_r + 1))
      unfold ratSq at hm ⊢; grind
    have h4 : (M_r + 1) * (2 * f64ValRat rNormHi) ≤
        (M_r + 1) * (3 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64) := by
      grind
    have h5 := Rat.mul_le_mul_of_nonneg_left h4 (rat_div_nonneg (a := (1 : Rat)) (by decide) hM1p)
    have hne : M_r + 1 ≠ 0 := by grind
    have hl : (1 / (M_r + 1)) * ((M_r + 1) * (2 * f64ValRat rNormHi)) =
        2 * f64ValRat rNormHi := by grind
    have hr : (1 / (M_r + 1)) * ((M_r + 1) *
        (3 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64)) =
        3 * (n : Rat) * (M_r + 1) + 160 * (n : Rat) * ((p : Rat) + 1) * eta64 := by grind
    grind
  have hpeSmall : 8 * (p : Rat) * eta64 ≤ (1 : Rat) / 1024 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    rw [pow2Z_20_mul_eta64] at h1
    have h52 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
      rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega,
        pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ -10 by omega)
    rw [← h52, ← h10] at hle; have := pow2Z_pos (-1055); grind
  have h2RErrUb : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤
      12 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      55 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left herrLin (by grind : 0 ≤ 2 * f64ValRat rNormHi)
    have hT1b : (11 / 4) * ((p : Rat) + 1) * u64 * (2 * (f64ValRat rNormHi * f64ValRat aNormHi)) ≤
        11 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have hc0 := Rat.mul_nonneg (by grind : 0 ≤ (11 / 4) * ((p : Rat) + 1)) (Rat.le_of_lt u64_pos)
      have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hAM_RA (by grind :
        ratSq (f64ValRat rNormHi) + ratSq (f64ValRat aNormHi) ≤
          4 * (n : Rat) * ratSq M_r + 320 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)) hc0
      have h2 := Rat.mul_le_mul_of_nonneg_right
        (show (11 / 4) * ((p : Rat) + 1) * u64 * 320 ≤ 1 / 4 by grind) hnpMrE0
      grind
    have hT2b : 8 * (p : Rat) * eta64 * (2 * (f64ValRat rNormHi * f64ValRat sqrtNHi)) ≤
        (32 + 1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hAM_RS
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 8 * (p : Rat))
          (Rat.le_of_lt eta64_pos))
      have h2 := Rat.mul_le_mul_of_nonneg_right hpeSmall
        (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 160 * (n : Rat))
          (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt eta64_pos)))
      have h3 : 8 * (p : Rat) * (4 * (n : Rat) * (M_r + 1)) * eta64 ≤
          32 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have hm' := Rat.mul_le_mul_of_nonneg_right (show (p : Rat) ≤ (p : Rat) + 1 by grind)
          (Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind :
            0 ≤ 32 * (n : Rat)) (by grind : 0 ≤ M_r + 1)) (Rat.le_of_lt eta64_pos))
        grind
      have h4 : (1 / 1024) * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) ≤
          (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have hm' := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ M_r + 1 by grind)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
        grind
      grind
    have hT3b : 14 * eta64 * (2 * f64ValRat rNormHi) ≤
        (21 + 1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hAM_R1 (by have := eta64_pos; grind : 0 ≤ 14 * eta64)
      have h2 : 42 * (n : Rat) * (M_r + 1) * eta64 ≤
          21 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have hm' := Rat.mul_le_mul_of_nonneg_right (show (2 : Rat) ≤ (p : Rat) + 1 by grind)
          (Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind :
            0 ≤ 21 * (n : Rat)) (by grind : 0 ≤ M_r + 1)) (Rat.le_of_lt eta64_pos))
        grind
      have h3 : 14 * eta64 * (160 * (n : Rat) * ((p : Rat) + 1) * eta64) ≤
          (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
        have h14e : 14 * 160 * eta64 ≤ 1 / 4 := by
          have h16 : 256 * 16 * eta64 = pow2Z (-1063) := by
            unfold eta64; rw [show (-1063 : Int) = ((12 : Nat) : Int) + (-1075) by omega,
              pow2Z_add, pow2Z_ofNat_eq 12]; grind
          have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
            rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
          have hle := pow2Z_le_of_le (show (-1063 : Int) ≤ -2 by omega)
          rw [← h16, ← h4] at hle; have := eta64_pos; grind
        have hm' := Rat.mul_le_mul_of_nonneg_right h14e
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
        have hm2 := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ M_r + 1 by grind)
          (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
            (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
        grind
      grind
    have hnpm0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
      (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
    grind
  have hErrSqUb : f64ValRat errNormHi * f64ValRat errNormHi ≤
      (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    let t1 := (11 / 4) * ((p : Rat) + 1) * u64 * f64ValRat aNormHi
    let t2 := 8 * (p : Rat) * eta64 * f64ValRat sqrtNHi
    let t3 := 14 * eta64
    have hsq3 : ratSq (t1 + t2 + t3) ≤ 3 * (ratSq t1 + ratSq t2 + ratSq t3) := by
      have h12 := ratSq_nonneg (t1 - t2); have h13 := ratSq_nonneg (t1 - t3)
      have h23 := ratSq_nonneg (t2 - t3); unfold ratSq at *; grind
    have hmul := rat_mul_le_mul herrNN herrNN herrLin herrLin
    have h3t1 : 3 * ratSq t1 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have hcsq : 3 * ratSq ((11 / 4) * ((p : Rat) + 1) * u64) ≤
          (1 / 2) * ((p : Rat) + 1) * u64 := by
        have hm := Rat.mul_le_mul_of_nonneg_right
          (show 3 * (11 / 4) * (11 / 4) * (((p : Rat) + 1) * u64) ≤ 1 / 2 by grind)
          (Rat.mul_nonneg (by grind : 0 ≤ (p : Rat) + 1) (Rat.le_of_lt u64_pos))
        unfold ratSq; grind
      have h1 :=
        Rat.mul_le_mul_of_nonneg_left hAsqUb (ratSq_nonneg ((11 / 4) * ((p : Rat) + 1) * u64))
      have h2 := Rat.mul_le_mul_of_nonneg_right hcsq
        (by have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r); grind :
          0 ≤ 2 * (n : Rat) * ratSq M_r + 160 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
      have h3 := Rat.mul_le_mul_of_nonneg_right
        (show (1 / 2) * (((p : Rat) + 1) * u64) * 160 ≤ 1 / 4 by grind) hnpMrE0
      have heq : ratSq t1 =
        ratSq ((11 / 4) * ((p : Rat) + 1) * u64) * ratSq (f64ValRat aNormHi) := by
        dsimp only [t1]; unfold ratSq; grind
      rw [heq]; grind
    have h3t2 : 3 * ratSq t2 ≤ (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have heq : ratSq t2 = ratSq (8 * (p : Rat) * eta64) * ratSq (f64ValRat sqrtNHi) := by
        dsimp only [t2]; unfold ratSq; grind
      have hsqP : 3 * ratSq (8 * (p : Rat) * eta64) * (3 / 2) ≤
        (1 / 4) * ((p : Rat) + 1) * eta64 := by
        have h1 : 3 * (3 / 2) * 8 * (8 * (p : Rat) * eta64) ≤ 1 / 4 := by grind
        have hm := Rat.mul_le_mul_of_nonneg_right h1
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos))
        have hpLe := Rat.mul_le_mul_of_nonneg_right (show (p : Rat) ≤ (p : Rat) + 1 by grind)
          (by have := eta64_pos; grind : 0 ≤ (1 / 4) * eta64)
        unfold ratSq; grind
      have h1 := Rat.mul_le_mul_of_nonneg_left hSqrtNSq (ratSq_nonneg (8 * (p : Rat) * eta64))
      have h2 := Rat.mul_le_mul_of_nonneg_right hsqP (Rat.natCast_nonneg (a := n))
      have h3 := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ M_r + 1 by grind)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
          (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt eta64_pos))
      rw [heq]; grind
    have h3t3 : 3 * ratSq t3 ≤ (1 / 4) * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h1 : 3 * 14 * 14 * eta64 ≤ 1 / 4 := by
        have h16 : 1024 * eta64 = pow2Z (-1065) := by
          unfold eta64; rw [show (-1065 : Int) = ((10 : Nat) : Int) + (-1075) by omega,
            pow2Z_add, pow2Z_ofNat_eq 10]; grind
        have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
          rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
        have hle := pow2Z_le_of_le (show (-1065 : Int) ≤ -2 by omega)
        rw [← h16, ← h4] at hle; have := eta64_pos; grind
      have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt eta64_pos)
      have hge1 : (1 : Rat) ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) := by
        have h1' := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
          hn1R (by grind : (1 : Rat) ≤ (p : Rat) + 1)
        have h2' := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 1)
          (by grind : (1 : Rat) ≤ (n : Rat) * ((p : Rat) + 1)) (by grind : (1 : Rat) ≤ M_r + 1)
        grind
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right hge1 (by have := eta64_pos; grind : 0 ≤ (1 / 4) * eta64)
      dsimp only [t3]; unfold ratSq; grind
    have hmulSq : ratSq (f64ValRat errNormHi) ≤ ratSq (t1 + t2 + t3) := hmul
    change ratSq (f64ValRat errNormHi) ≤ _; grind
  have h4eLe : 4 * eta64 ≤ 2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1) * (M_r + 1) := by
      have hm1 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) ≤ 2)
        hn1R (by grind : (2 : Rat) ≤ (p : Rat) + 1)
      have hm2 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 2) (by decide : (0 : Rat) ≤ 1)
        (by grind : (2 : Rat) ≤ (n : Rat) * ((p : Rat) + 1)) (by grind : (1 : Rat) ≤ M_r + 1)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (by have := eta64_pos; grind : 0 ≤ 2 * eta64)
    grind
  have hnpm0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
    (by grind : 0 ≤ (p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
  have hcrossUb : f64ValRat crossHi ≤
      14 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      62 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have h1 : 2 * f64ValRat rErr ≤ (1 + 4 * u64) * (2 * (f64ValRat rNormHi * f64ValRat errNormHi)) +
        8 * eta64 := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1u2 (by
      have := Rat.mul_nonneg hrNormNN herrNN
      grind : 0 ≤ 2 * (f64ValRat rNormHi * f64ValRat errNormHi))
    have h4 := Rat.mul_le_mul_of_nonneg_left h2RErrUb (by grind : (0 : Rat) ≤ 129 / 128)
    have h8e := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 9 / 8 by grind)
      (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
    have := eta64_pos; grind
  have herr2Ub : f64ValRat err2Hi ≤
      2 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      4 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hErrSqUb (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 2 by grind)
      (by grind : 0 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    grind
  have hceUb : f64ValRat ceSum ≤
      18 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      70 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hsum : f64ValRat crossHi + f64ValRat err2Hi ≤
        16 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        66 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hsum (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right (show 1 + 4 * u64 ≤ 257 / 256 by grind)
      (by grind : 0 ≤ 16 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
        66 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    have := eta64_pos; grind
  have hFinalSum : f64ValRat r2Base + f64ValRat ceSum ≤ normSq res +
      (8 * (n : Rat) + 44 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by grind
  have hFinal4u : 4 * u64 * (f64ValRat r2Base + f64ValRat ceSum) ≤
      8 * (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r +
      2 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
    have hsumTot : f64ValRat r2Base + f64ValRat ceSum ≤
        2 * (n : Rat) * ratSq M_r + 92 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
      have h18s : 18 * ((p : Rat) + 1) * u64 ≤ 3 / 10 := by grind
      have hm := Rat.mul_le_mul_of_nonneg_right h18s
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r))
      grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hsumTot (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have hm2 := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ (p : Rat) + 1 by grind)
      (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg M_r)))
    have hm3 := Rat.mul_le_mul_of_nonneg_right (show 4 * u64 * 92 ≤ 2 by grind) hnpMrE0
    grind
  have hnnSq : 0 ≤ (n : Rat) * (n : Rat) * u64 * ratSq M_r :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
  have hnpSq : 0 ≤ (n : Rat) * ((p : Rat) + 1) * u64 * ratSq M_r :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by grind))
      (Rat.le_of_lt u64_pos)) (ratSq_nonneg M_r)
  grind

/-- Complete rounding & overflow chain for the `nnz > 0` Cauchy–Schwarz fit update in
`bwen_primal_upper`, proving `r2_hi ≤ normSq res + n * (16 * n + 64 * (p + 1)) * u64 * M_r^2 +
n * 96 * (p + 1) * (M_r + 1) * eta64` (matching `pu_reg_comp_wp` verbatim!). -/
public theorem puFit_vec_cs_chain {n p : Nat} {res : RVec n} {M_r : Rat}
    {r2Base a2Hi rNormHi aNormHi sqrtNHi coeffHi etaTermHi : BitVec 64}
    (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim) (hp1 : 1 ≤ p) (hpM : p ≤ bwenMaxDim)
    (hMr0 : 0 ≤ M_r) (_hMr421 : M_r ≤ pow2Z 421)
    (hr2BaseNN : 0 ≤ f64ValRat r2Base)
    (hr2BaseDiff : f64ValRat r2Base ≤ normSq res +
      (8 * (n : Rat) + 26 * ((p : Rat) + 1)) * (n : Rat) * u64 * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2BaseTot : f64ValRat r2Base ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (hr2Base890 : f64ValRat r2Base ≤ pow2Z 890)
    (ha2HiNN : 0 ≤ f64ValRat a2Hi)
    (ha2HiTot : f64ValRat a2Hi ≤ (17 / 10) * (n : Rat) * ratSq M_r +
      22 * (n : Rat) * ((p : Rat) + 1) * (M_r + 1) * eta64)
    (ha2Hi890 : f64ValRat a2Hi ≤ pow2Z 890)
    (hrNormNN : 0 ≤ f64ValRat rNormHi)
    (hrNormUb : ∀ B : Rat, 0 ≤ B → f64ValRat r2Base ≤ ratSq B →
      f64ValRat rNormHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (haNormNN : 0 ≤ f64ValRat aNormHi)
    (haNormUb : ∀ B : Rat, 0 ≤ B → f64ValRat a2Hi ≤ ratSq B →
      f64ValRat aNormHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hsqrtNNN : 0 ≤ f64ValRat sqrtNHi)
    (hsqrtNUb : ∀ B : Rat, 0 ≤ B → (n : Rat) ≤ ratSq B →
      f64ValRat sqrtNHi ≤ (1 + 8 * u64) * B + 8 * eta64)
    (hcoeffNN : 0 ≤ f64ValRat coeffHi)
    (hcoeffUb : f64ValRat coeffHi ≤ (5 / 2) * ((p : Rat) + 1) * u64)
    (hetaNN : 0 ≤ f64ValRat etaTermHi)
    (hetaUb : f64ValRat etaTermHi ≤ 7 * (p : Rat) * eta64) :
    (f64ValRat coeffHi * f64ValRat aNormHi).abs ≤ pow2Z 950 ∧
    (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs ≤ pow2Z 950 ∧
    ∀ caNorm : BitVec 64,
      f64ValRat coeffHi * f64ValRat aNormHi ≤ f64ValRat caNorm →
      f64ValRat caNorm ≤ f64ValRat coeffHi * f64ValRat aNormHi +
        4 * u64 * (f64ValRat coeffHi * f64ValRat aNormHi).abs + 4 * eta64 →
      ∀ snEta : BitVec 64,
        f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat snEta →
        f64ValRat snEta ≤ f64ValRat sqrtNHi * f64ValRat etaTermHi +
          4 * u64 * (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs + 4 * eta64 →
        (f64ValRat caNorm + f64ValRat snEta).abs ≤ pow2Z 950 ∧
        ∀ errNormHi : BitVec 64,
          f64ValRat caNorm + f64ValRat snEta ≤ f64ValRat errNormHi →
          f64ValRat errNormHi ≤ f64ValRat caNorm + f64ValRat snEta +
            4 * u64 * (f64ValRat caNorm + f64ValRat snEta).abs + 4 * eta64 →
          (f64ValRat rNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 ∧
          (f64ValRat errNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 ∧
          ∀ rErr : BitVec 64,
            f64ValRat rNormHi * f64ValRat errNormHi ≤ f64ValRat rErr →
            f64ValRat rErr ≤ f64ValRat rNormHi * f64ValRat errNormHi +
              4 * u64 * (f64ValRat rNormHi * f64ValRat errNormHi).abs + 4 * eta64 →
            (2 * f64ValRat rErr).abs ≤ pow2Z 950 ∧
            ∀ crossHi : BitVec 64,
              2 * f64ValRat rErr ≤ f64ValRat crossHi →
              f64ValRat crossHi ≤ 2 * f64ValRat rErr +
                4 * u64 * (2 * f64ValRat rErr).abs + 4 * eta64 →
              ∀ err2Hi : BitVec 64,
                f64ValRat errNormHi * f64ValRat errNormHi ≤ f64ValRat err2Hi →
                f64ValRat err2Hi ≤ f64ValRat errNormHi * f64ValRat errNormHi +
                  4 * u64 * (f64ValRat errNormHi * f64ValRat errNormHi).abs + 4 * eta64 →
                (f64ValRat crossHi + f64ValRat err2Hi).abs ≤ pow2Z 950 ∧
                ∀ ceSum : BitVec 64,
                  f64ValRat crossHi + f64ValRat err2Hi ≤ f64ValRat ceSum →
                  f64ValRat ceSum ≤ f64ValRat crossHi + f64ValRat err2Hi +
                    4 * u64 * (f64ValRat crossHi + f64ValRat err2Hi).abs + 4 * eta64 →
                  (f64ValRat r2Base + f64ValRat ceSum).abs ≤ pow2Z 950 ∧
                  ∀ r2Fin : BitVec 64,
                    f64ValRat r2Base + f64ValRat ceSum ≤ f64ValRat r2Fin →
                    f64ValRat r2Fin ≤ f64ValRat r2Base + f64ValRat ceSum +
                      4 * u64 * (f64ValRat r2Base + f64ValRat ceSum).abs + 4 * eta64 →
                    f64ValRat r2Fin ≤ normSq res +
                      (n : Rat) * (16 * (n : Rat) + 64 * ((p : Rat) + 1)) * u64 * ratSq M_r +
                      (n : Rat) * 96 * ((p : Rat) + 1) * (M_r + 1) * eta64 := by
  have hu4 : 4 * u64 ≤ (1 : Rat) / 16 := by
    have h51 : 4 * u64 = pow2Z (-51) := by
      unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
        show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
    have h16 : (1 : Rat) / 16 = pow2Z (-4) := by
      rw [show (-4 : Int) = -(4 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 4]; grind
    rw [h51, h16]; exact pow2Z_le_of_le (by omega)
  have hn1R : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn1
  have hp1R : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hu1024 : u64 ≤ (1 : Rat) / 1024 := by
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    unfold u64; rw [h10]; exact pow2Z_le_of_le (by omega)
  have hpu32 : ((p : Rat) + 1) * u64 ≤ pow2Z (-32) := by
    have h1 : (p : Rat) + 1 ≤ 2 * pow2Z ((20 : Nat) : Int) := by
      have h1l : (1 : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
        rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      grind
    have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos)
    have h32 : 2 * pow2Z (-33) = pow2Z (-32) := (pow2Z_add_one (-33)).symm
    rw [show 2 * pow2Z ((20 : Nat) : Int) * u64 = 2 * (pow2Z ((20 : Nat) : Int) * u64) by grind,
      pow2Z_20_mul_u64, h32] at hm
    exact hm
  have h32 : pow2Z (-32) ≤ (1 : Rat) / 1024 := by
    have h10 : (1 : Rat) / 1024 = pow2Z (-10) := by
      rw [show (-10 : Int) = -(10 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 10]; grind
    rw [h10]; exact pow2Z_le_of_le (by omega)
  have hcoeffSmall : f64ValRat coeffHi ≤ (1 : Rat) / 256 := by grind
  have h256e : 256 * eta64 ≤ (1 : Rat) / 4 := by
    have h1067 : 256 * eta64 = pow2Z (-1067) := by
      unfold eta64; rw [show (-1067 : Int) = ((8 : Nat) : Int) + (-1075) by omega,
        pow2Z_add, pow2Z_ofNat_eq 8]; grind
    have h4 : (1 : Rat) / 4 = pow2Z (-2) := by
      rw [show (-2 : Int) = -(2 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 2]; grind
    rw [h1067, h4]; exact pow2Z_le_of_le (by omega)
  have hRnormSq : ratSq (f64ValRat rNormHi) ≤ (17 / 16) * f64ValRat r2Base + 256 * eta64 :=
    puFit_sqrt_sq_ub hr2BaseNN hrNormNN hrNormUb
  have hAnormSq : ratSq (f64ValRat aNormHi) ≤ (17 / 16) * f64ValRat a2Hi + 256 * eta64 :=
    puFit_sqrt_sq_ub ha2HiNN haNormNN haNormUb
  have hSqrtNSq : ratSq (f64ValRat sqrtNHi) ≤ (3 / 2) * (n : Rat) := by
    have h1 := puFit_sqrt_sq_ub (x := f64OfInt (n : Int)) (r := sqrtNHi)
      (by rw [(uitofp64_exact_lt_2_53 n (by have : bwenMaxDim = 1048576 := rfl; omega)).2]
          exact Rat.natCast_nonneg)
      hsqrtNNN (by
        rw [(uitofp64_exact_lt_2_53 n (by have : bwenMaxDim = 1048576 := rfl; omega)).2]
        exact hsqrtNUb)
    rw [(uitofp64_exact_lt_2_53 n (by have : bwenMaxDim = 1048576 := rfl; omega)).2] at h1
    grind
  have h894 : pow2Z 894 = 16 * pow2Z 890 := by
    rw [show (894 : Int) = ((4 : Nat) : Int) + 890 by omega, pow2Z_add, pow2Z_ofNat_eq 4]; grind
  have h1le890 : (1 : Rat) ≤ pow2Z 890 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hrNorm447 : f64ValRat rNormHi ≤ pow2Z 447 :=
    puFit_sqrt_le_450 hrNormNN (by have := pow2Z_pos 890; grind)
  have haNorm447 : f64ValRat aNormHi ≤ pow2Z 447 :=
    puFit_sqrt_le_450 haNormNN (by have := pow2Z_pos 890; grind)
  have hsqrtN447 : f64ValRat sqrtNHi ≤ pow2Z 447 :=
    puFit_sqrt_le_450 hsqrtNNN (by
      have hle := pow2Z_le_of_le (show ((20 : Nat) : Int) ≤ 890 by omega)
      have := pow2Z_pos 890; grind)
  have h447le950 : pow2Z 447 ≤ pow2Z 950 := pow2Z_le_of_le (by omega)
  have heta1 : f64ValRat etaTermHi ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
    rw [pow2Z_20_mul_eta64] at hm
    have h8 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
      rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega,
        pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ 0 by omega); rw [pow2Z_zero] at hle
    have := pow2Z_pos (-1055); grind
  have hca950 : (f64ValRat coeffHi * f64ValRat aNormHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcoeffNN haNormNN)]
    have hm := rat_mul_le_mul hcoeffNN haNormNN hcoeffSmall haNorm447
    have := pow2Z_pos 447; grind
  have hsn950 : (f64ValRat sqrtNHi * f64ValRat etaTermHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hsqrtNNN hetaNN)]
    have hm := rat_mul_le_mul hsqrtNNN hetaNN hsqrtN447 heta1
    have := pow2Z_pos 447; grind
  refine ⟨hca950, hsn950, fun caNorm hcaGe hcaLe snEta hsnGe hsnLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hcoeffNN haNormNN)] at hcaLe
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hsqrtNNN hetaNN)] at hsnLe
  have hcaNN : 0 ≤ f64ValRat caNorm := Rat.le_trans (Rat.mul_nonneg hcoeffNN haNormNN) hcaGe
  have hsnNN : 0 ≤ f64ValRat snEta := Rat.le_trans (Rat.mul_nonneg hsqrtNNN hetaNN) hsnGe
  have h98 : 1 + 4 * u64 ≤ (9 : Rat) / 8 := by grind
  have hca447 : f64ValRat caNorm ≤ pow2Z 447 := by
    have hm1 := rat_mul_le_mul hcoeffNN haNormNN hcoeffSmall haNorm447
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98
      (by have := pow2Z_pos 447; grind : 0 ≤ (1 / 256) * pow2Z 447)
    have h1l : (1 : Rat) ≤ pow2Z 447 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 447; have := eta64_pos; grind
  have hsn447 : f64ValRat snEta ≤ pow2Z 447 := by
    have hm1 := rat_mul_le_mul hsqrtNNN hetaNN hsqrtN447 heta1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98 (Rat.le_of_lt (pow2Z_pos 447))
    have h1l : (1 : Rat) ≤ pow2Z 447 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 447; have := eta64_pos
    -- Note `f64ValRat snEta ≤ (9/8) * pow2Z 447 + 4 * eta64 ≤ 2 * pow2Z 447` -> use `pow2Z 448`!
    -- Wait: `etaTermHi ≤ 7 * p * eta64 ≤ 1/256` is EVEN tighter!
    have hetaSmall : f64ValRat etaTermHi ≤ (1 : Rat) / 256 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
      rw [pow2Z_20_mul_eta64] at hm
      have h8 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
        rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega,
          pow2Z_add, pow2Z_ofNat_eq 3]; grind
      have h256 : (1 : Rat) / 256 = pow2Z (-8) := by
        rw [show (-8 : Int) = -(8 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 8]; grind
      have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ -8 by omega)
      rw [← h8, ← h256] at hle; have := pow2Z_pos (-1055); grind
    have hm1' := rat_mul_le_mul hsqrtNNN hetaNN hsqrtN447 hetaSmall
    have hm2' := Rat.mul_le_mul_of_nonneg_left hm1' (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3' := Rat.mul_le_mul_of_nonneg_right h98
      (by have := pow2Z_pos 447; grind : 0 ≤ pow2Z 447 * (1 / 256))
    grind
  have h449 : pow2Z 449 = 4 * pow2Z 447 := by
    rw [show (449 : Int) = 448 + 1 by omega, pow2Z_add_one,
        show (448 : Int) = 447 + 1 by omega, pow2Z_add_one]; grind
  have herrArg950 : (f64ValRat caNorm + f64ValRat snEta).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have hle := pow2Z_le_of_le (show (449 : Int) ≤ 950 by omega)
    have := pow2Z_pos 447; grind
  refine ⟨herrArg950, fun errNormHi herrGe herrLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at herrLe
  have herrNN : 0 ≤ f64ValRat errNormHi := by grind
  have herr449 : f64ValRat errNormHi ≤ pow2Z 449 := by
    have hm := Rat.mul_le_mul_of_nonneg_left (show f64ValRat caNorm + f64ValRat snEta ≤
      2 * pow2Z 447 by grind) (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98
      (by have := pow2Z_pos 447; grind : 0 ≤ 2 * pow2Z 447)
    have h1l : (1 : Rat) ≤ pow2Z 447 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 447; have := eta64_pos; grind
  have hrErr950 : (f64ValRat rNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrNormNN herrNN)]
    have hm := rat_mul_le_mul hrNormNN herrNN hrNorm447 herr449
    rw [← pow2Z_add] at hm
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have herr2_950 : (f64ValRat errNormHi * f64ValRat errNormHi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg herrNN herrNN)]
    have hm := rat_mul_le_mul herrNN herrNN herr449 herr449
    rw [← pow2Z_add] at hm
    exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  refine ⟨hrErr950, herr2_950, fun rErr hrErrGe hrErrLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrNormNN herrNN)] at hrErrLe
  have hrErrNN : 0 ≤ f64ValRat rErr := Rat.le_trans (Rat.mul_nonneg hrNormNN herrNN) hrErrGe
  have hrErr897 : f64ValRat rErr ≤ pow2Z 897 := by
    have hm1 := rat_mul_le_mul hrNormNN herrNN hrNorm447 herr449
    rw [← pow2Z_add] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98 (Rat.le_of_lt (pow2Z_pos 896))
    have h897 : pow2Z 897 = 2 * pow2Z 896 := pow2Z_add_one 896
    have h1l : (1 : Rat) ≤ pow2Z 896 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 896; have := eta64_pos; grind
  have h2rErr950 : (2 * f64ValRat rErr).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h898 : pow2Z 898 = 2 * pow2Z 897 := pow2Z_add_one 897
    have hle := pow2Z_le_of_le (show (898 : Int) ≤ 950 by omega); grind
  refine ⟨h2rErr950, fun crossHi hcrossGe hcrossLe err2Hi herr2Ge herr2Le => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hcrossLe
  rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg herrNN herrNN)] at herr2Le
  have hcrossNN : 0 ≤ f64ValRat crossHi := by grind
  have herr2NN : 0 ≤ f64ValRat err2Hi := Rat.le_trans (Rat.mul_nonneg herrNN herrNN) herr2Ge
  have hcross900 : f64ValRat crossHi ≤ pow2Z 900 := by
    have hm := Rat.mul_le_mul_of_nonneg_left (show 2 * f64ValRat rErr ≤ 2 * pow2Z 897 by grind)
      (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98
      (by have := pow2Z_pos 897; grind : 0 ≤ 2 * pow2Z 897)
    have h900 : pow2Z 900 = 8 * pow2Z 897 := by
      rw [show (900 : Int) = ((3 : Nat) : Int) + 897 by omega, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have h1l : (1 : Rat) ≤ pow2Z 897 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 897; have := eta64_pos; grind
  have herr2_900 : f64ValRat err2Hi ≤ pow2Z 900 := by
    have hm1 := rat_mul_le_mul herrNN herrNN herr449 herr449
    rw [← pow2Z_add] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98 (Rat.le_of_lt (pow2Z_pos 898))
    have h900 : pow2Z 900 = 4 * pow2Z 898 := by
      rw [show (900 : Int) = 899 + 1 by omega, pow2Z_add_one,
          show (899 : Int) = 898 + 1 by omega, pow2Z_add_one]; grind
    have h1l : (1 : Rat) ≤ pow2Z 898 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 898; have := eta64_pos; grind
  have hce950 : (f64ValRat crossHi + f64ValRat err2Hi).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h901 : pow2Z 901 = 2 * pow2Z 900 := pow2Z_add_one 900
    have hle := pow2Z_le_of_le (show (901 : Int) ≤ 950 by omega); grind
  refine ⟨hce950, fun ceSum hceGe hceLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hceLe
  have hceNN : 0 ≤ f64ValRat ceSum := by grind
  have hce902 : f64ValRat ceSum ≤ pow2Z 902 := by
    have hm := Rat.mul_le_mul_of_nonneg_left (show f64ValRat crossHi + f64ValRat err2Hi ≤
      2 * pow2Z 900 by grind) (by have := u64_pos; grind : 0 ≤ 1 + 4 * u64)
    have hm3 := Rat.mul_le_mul_of_nonneg_right h98
      (by have := pow2Z_pos 900; grind : 0 ≤ 2 * pow2Z 900)
    have h902 : pow2Z 902 = 4 * pow2Z 900 := by
      rw [show (902 : Int) = 901 + 1 by omega, pow2Z_add_one,
          show (901 : Int) = 900 + 1 by omega, pow2Z_add_one]; grind
    have h1l : (1 : Rat) ≤ pow2Z 900 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have := pow2Z_pos 900; have := eta64_pos; grind
  have hfin950 : (f64ValRat r2Base + f64ValRat ceSum).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have hle1 : pow2Z 890 ≤ pow2Z 902 := pow2Z_le_of_le (by omega)
    have h903 : pow2Z 903 = 2 * pow2Z 902 := pow2Z_add_one 902
    have hle2 : pow2Z 903 ≤ pow2Z 950 := pow2Z_le_of_le (by omega); grind
  refine ⟨hfin950, fun r2Fin _ hr2FinLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at hr2FinLe
  exact puFit_vec_cs_ub hn1 hp1 hpM hMr0 hr2BaseDiff hr2BaseTot hRnormSq hAnormSq ha2HiTot hSqrtNSq
    hrNormNN haNormNN hsqrtNNN hcoeffUb hetaUb hcaLe hsnLe herrNN herrLe hrErrLe hcrossLe
    herr2Le hceLe hr2FinLe

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.PrimalFitMath
