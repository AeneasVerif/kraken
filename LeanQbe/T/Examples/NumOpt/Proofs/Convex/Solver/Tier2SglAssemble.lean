/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglMath
import LeanQbe.T.FlatLemmas
import Init.Grind

/-!
# `NumOpt.Proofs.Solver.Tier2SglAssemble`: Singleton, Zero-`X_g`, & Main-Path SGL Assembly

Pure zero-FrameCalc assembly lemmas (`<= std3`) converting coordinatewise SGL accuracy bounds
into the unified `Tier2GroupStepOk` contract:
1. `sgl_singleton_step_pure`: fast path `g1 - g0 = 1` (`0 < gw`).
2. `sgl_zeroX_assemble_pure`: `Lg = 0` (`X_g = 0`) path (`nb_j = optClamp(0)`).
3. `sgl_main_assemble_pure`: general `0 < Lg ≤ R.L_max` path with opaque rational bisection
   bracket `(aEx, bEx)`, proving `|nb_j| ≤ R.M_β` BEFORE Loop 2 and delivering `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open Float.Model

/-! ## 1. Singleton SGL (`|g| = 1`) Pure Step -> `Tier2GroupStepOk` -/

private theorem sgl_singleton_inputs_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) {j0 : Fin P.p} (hg0 : P.g0 gF = j0.val)
    {cn2Ws betaWs rWs : List (BitVec 64)}
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g0 gF))
    {gwW rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j0)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j0)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j0)
    (hloD : decodeLoBound loJ = some (P.lo j0)) (hhiD : decodeHiBound hiJ = some (P.hi j0))
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr : (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 *
        finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD j0.val 0#64
    let lj2 := cn2Ws.getD j0.val 0#64
    let aJ := f64Add lj2 rhoJ
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let lpEff := f64Add lpJ gwW
    let lnEff := f64Add lnJ gwW
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let tJ := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF)
        (P.colSq j0 * β j0 + P.corr β j0) / (P.colSq j0 + P.rho j0))
    (UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d gwW)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d gwW)).isNaN = false ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧
    (loSat (P.lo j0) (f64ValRat newB) ∧ hiSat (P.hi j0) (f64ValRat newB)) ∧
    (f64ValRat newB - tJ).abs ≤ R.ε_blk := by
  intro β oldB lj2 aJ lj2b cJ lpEff lnEff newB tJ
  have hpow := tier2_pow2_bounds R
  have ⟨hMXb, _, hMβb, hMlamb, _, hMwb, hρMinb, _, _, _⟩ := R.hNoOverflow
  have hn20 := dim_le_pow2Z20_z P.hn.2
  have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.hMX]; exact R.hX i j0
  have ⟨hlj2F, hlj2NN, hlj2Err0⟩ := hcn2.2 j0
  have hlj2Err : (f64ValRat lj2 - P.colSq j0).abs ≤ R.δ_col := by
    unfold Tier2BlockRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := P.n)))
        (Rat.le_of_lt u64_pos))
    dsimp only [lj2]; grind
  have hρjLo := R.hrhoLo j0; have hρjHi := R.hrhoHi j0
  have hdExLe : P.colSq j0 + P.rho j0 ≤ R.c_max := by
    unfold Tier2BlockRegime.c_max; have := R.hMw; grind
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow hlj2F hrhoF
  have haJSumNN : 0 ≤ f64ValRat lj2 + f64ValRat rhoJ := by rw [hrhoV]; have := R.hρMinPos; grind
  have haJSumLe : f64ValRat lj2 + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; rw [rat_abs_le_iff] at hlj2Err; grind
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn haJSumNN]
    have hsum := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (Rat.le_trans haJSumLe hsum) (by omega)
  have haJRel := fadd_exact_subnormal_relErr hlj2F hrhoF haJF
  rw [rat_abs_of_nn haJSumNN] at haJRel
  have haJLo : R.ρMin / 2 ≤ f64ValRat aJ := by
    rw [rat_abs_le_iff] at haJRel
    have h1 : R.ρMin ≤ f64ValRat lj2 + f64ValRat rhoJ := by rw [hrhoV]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
    have h3 : (1 / 2 : Rat) * R.ρMin ≤ (1 - u64) * R.ρMin :=
      Rat.mul_le_mul_of_nonneg_right (by have := u64_le_half_z; grind) (Rat.le_of_lt R.hρMinPos)
    grind
  have haJPos : 0 < f64ValRat aJ := by have := R.hρMinPos; grind
  have haJErr : (f64ValRat aJ - (P.colSq j0 + P.rho j0)).abs ≤ R.δ_a_elit := by
    have htri := rat_abs_add_le (f64ValRat aJ - (f64ValRat lj2 + f64ValRat rhoJ))
      (f64ValRat lj2 - P.colSq j0)
    rw [show f64ValRat aJ - (f64ValRat lj2 + f64ValRat rhoJ) + (f64ValRat lj2 - P.colSq j0) =
        f64ValRat aJ - (P.colSq j0 + P.rho j0) by rw [hrhoV]; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left haJSumLe (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_a_elit
    have h1 : 0 ≤ u64 * ((1 + u64) * R.δ_col + u64 * R.c_max) :=
      Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) R.δ_col_nonneg
            have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.c_max_nonneg; grind)
    have h2 : 0 ≤ u64 * R.c_max := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.c_max_nonneg
    have h3 : 0 ≤ u64 * R.δ_col := Rat.mul_nonneg (Rat.le_of_lt u64_pos) R.δ_col_nonneg
    grind
  have holdF : f64IsFinite oldB = true := hβFin j0
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd j0
  have ⟨hlj2bNN, hlj2bNO⟩ := fmul_nearestOrOverflow hlj2F holdF
  have hlj2Le : f64ValRat lj2 ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_le_iff] at hlj2Err; grind
  have hlj2bF : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO ?_
    rw [rat_abs_mul, rat_abs_of_nn hlj2NN]
    have hMX2 := pow2Z_mul_le_z R.hMX R.hMX hMXb hMXb (c := 200) (by omega)
    have hnMX2 := pow2Z_mul_le_z (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X) hn20 hMX2
      (c := 220) (by omega)
    have h1 := pow2Z_sum_le_z hnMX2 hpow.2.2.2.2.2.2.1 (k := 220) (c := 221)
      (by omega) (by omega) (by omega)
    have h2 := pow2Z_mul_le_z hlj2NN (rat_abs_nonneg _) (Rat.le_trans hlj2Le h1)
      (Rat.le_trans holdBd hMβb) (c := 321) (by omega)
    exact pow2Z_le_lt_maxFinP_z h2 (by omega)
  have hlj2bMix := fmul_mixedRnErr hlj2F holdF hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hdiagErr : (f64ValRat lj2b - P.colSq j0 * β j0).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB)
      ((f64ValRat lj2 - P.colSq j0) * β j0)
    rw [show f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB + (f64ValRat lj2 - P.colSq j0) * β j0 =
        f64ValRat lj2b - P.colSq j0 * β j0 by dsimp only [β, oldB]; grind] at htri
    rw [rat_abs_mul] at htri hlj2bMix; rw [rat_abs_of_nn hlj2NN] at hlj2bMix
    have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd j0)
    have h2 := rat_mul_le_mul_nn hlj2NN (rat_abs_nonneg _) hlj2Le holdBd
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_diag; grind
  have hrDrift' : ∀ i : Fin P.n, (f64ValRat (rWs.getD i.val 0#64) - P.res β i).abs ≤
      tier2DriftBound R j0.val := fun i => by rw [← hg0]; exact hrDrift i
  have hdotInfo := tier2_dot_precond_corr R (j := j0) (Nat.le_of_lt j0.isLt) hβBd hrDrift'
  have hdotDrift : (f64ValRat dotJ - P.corr β j0).abs ≤ R.δ_dot + R.δ_drift := by
    have htri := rat_abs_add_le
      (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64)))
      (dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β j0)
    rw [show f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64)) +
        (dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β j0) =
        f64ValRat dotJ - P.corr β j0 by grind] at htri
    have h1 := hdotInfo.2.2.1; have h3 := Rat.le_trans hdotErr hdotInfo.2.2.2; grind
  let gEx := P.colSq j0 * β j0 + P.corr β j0
  have hgExAbs : gEx.abs ≤ R.M_g := by
    have htri := rat_abs_add_le (P.colSq j0 * β j0) (P.corr β j0)
    have hcolNN : 0 ≤ P.colSq j0 := normSq_nonneg _
    rw [rat_abs_mul, rat_abs_of_nn hcolNN] at htri
    have h1 := rat_mul_le_mul_nn hcolNN (rat_abs_nonneg _) hcolLe (hβBd j0)
    have h2 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd j0
    unfold Tier2BlockRegime.M_g Tier2BlockRegime.M_r; dsimp only [gEx]; grind
  have hcSumErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - P.corr β j0) (f64ValRat lj2b - P.colSq j0 * β j0)
    rw [show f64ValRat dotJ - P.corr β j0 + (f64ValRat lj2b - P.colSq j0 * β j0) =
        f64ValRat dotJ + f64ValRat lj2b - gEx by dsimp only [gEx]; grind] at htri
    grind
  have hcSumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ + f64ValRat lj2b - gEx) gEx
    rw [show f64ValRat dotJ + f64ValRat lj2b - gEx + gEx = f64ValRat dotJ + f64ValRat lj2b by grind]
      at htri
    grind
  have ⟨hcJNN, hcJNO⟩ := fadd_nearestOrOverflow hdotF hlj2bF
  have hcJF : f64IsFinite cJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hcJNO ?_
    have ha := pow2Z_sum_le_z hpow.2.2.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.1 (k := 314) (c := 315)
      (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le_z ha hpow.2.2.2.2.2.2.2.2.2.1 (k := 315) (c := 316)
      (by omega) (by omega) (by omega)
    have hc := pow2Z_sum_le_z hpow.2.2.2.2.1 hb (k := 344) (c := 345)
      (by omega) (by omega) (by omega)
    exact pow2Z_le_lt_maxFinP_z (by grind : (f64ValRat dotJ + f64ValRat lj2b).abs ≤ pow2Z 345)
      (by omega)
  have hcJRel := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hcJErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b))
      (f64ValRat dotJ + f64ValRat lj2b - gEx)
    rw [show f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b) +
        (f64ValRat dotJ + f64ValRat lj2b - gEx) = f64ValRat cJ - gEx by grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hcSumAbs (Rat.le_of_lt u64_pos)
    unfold Tier2BlockRegime.δ_c; grind
  have hcJAbs : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    have htri := rat_abs_add_le (f64ValRat cJ - gEx) gEx
    rw [show f64ValRat cJ - gEx + gEx = f64ValRat cJ by grind] at htri; grind
  have hgwHi := R.hgwHi gF; have hgwNN := P.hgWeight gF
  have hlpHi := (R.hlam j0).1; have hlnHi := (R.hlam j0).2
  have hlpNN := P.hlamPos j0; have hlnNN := P.hlamNeg j0
  have ⟨hlpEffNN, hlpEffNO⟩ := fadd_nearestOrOverflow hlpF hgwF
  have hlpEffF : f64IsFinite lpEff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlpEffNO ?_
    rw [hlpV, hgwV, rat_abs_of_nn (by grind : 0 ≤ P.lamPos j0 + P.gWeight gF)]
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (by grind : P.lamPos j0 + P.gWeight gF ≤ R.M_lam + R.M_w)
        (pow2Z_sum_le_z hMlamb hMwb (k := 100) (c := 101) (by omega) (by omega) (by omega)))
      (by omega)
  have hlpEffRel := fadd_exact_subnormal_relErr hlpF hgwF hlpEffF
  rw [hlpV, hgwV, rat_abs_of_nn (by grind : 0 ≤ P.lamPos j0 + P.gWeight gF)] at hlpEffRel
  have hlpEffErr : (f64ValRat lpEff - (P.lamPos j0 + P.gWeight gF)).abs ≤
      u64 * (R.M_lam + R.M_w) :=
    Rat.le_trans hlpEffRel (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt u64_pos))
  have hlpEffValNN : 0 ≤ f64ValRat lpEff := by
    rw [rat_abs_le_iff] at hlpEffRel
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
      (by grind : 0 ≤ P.lamPos j0 + P.gWeight gF); grind
  have ⟨hlnEffNN, hlnEffNO⟩ := fadd_nearestOrOverflow hlnF hgwF
  have hlnEffF : f64IsFinite lnEff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlnEffNO ?_
    rw [hlnV, hgwV, rat_abs_of_nn (by grind : 0 ≤ P.lamNeg j0 + P.gWeight gF)]
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (by grind : P.lamNeg j0 + P.gWeight gF ≤ R.M_lam + R.M_w)
        (pow2Z_sum_le_z hMlamb hMwb (k := 100) (c := 101) (by omega) (by omega) (by omega)))
      (by omega)
  have hlnEffRel := fadd_exact_subnormal_relErr hlnF hgwF hlnEffF
  rw [hlnV, hgwV, rat_abs_of_nn (by grind : 0 ≤ P.lamNeg j0 + P.gWeight gF)] at hlnEffRel
  have hlnEffErr : (f64ValRat lnEff - (P.lamNeg j0 + P.gWeight gF)).abs ≤
      u64 * (R.M_lam + R.M_w) :=
    Rat.le_trans hlnEffRel (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt u64_pos))
  have hlnEffValNN : 0 ≤ f64ValRat lnEff := by
    rw [rat_abs_le_iff] at hlnEffRel
    have := Rat.mul_nonneg (by have := u64_le_half_z; grind : 0 ≤ 1 - u64)
      (by grind : 0 ≤ P.lamNeg j0 + P.gWeight gF); grind
  have hcBd420 : (f64ValRat cJ).abs ≤ pow2Z 420 := by
    have h1 := pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.1 (k := 344) (c := 345)
      (by omega) (by omega) (by omega)
    exact Rat.le_trans hcJAbs (Rat.le_trans h1 (pow2Z_le_of_le (by omega)))
  have hdivBd800 : (1 + u64) * (f64ValRat cJ).abs / f64ValRat aJ ≤ pow2Z 800 := by
    have hρ51 : pow2Z (-51) ≤ f64ValRat aJ := by
      have h50 : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    rw [rat_div_le_iff haJPos]
    have hnum : (1 + u64) * (f64ValRat cJ).abs ≤ pow2Z 421 := by
      have h1u : 1 + u64 ≤ pow2Z (1 : Nat) := by
        rw [pow2Z_nat_eq 1]; have := u64_le_half_z; grind
      exact pow2Z_mul_le_z (by have := u64_pos; grind) (rat_abs_nonneg _) h1u hcBd420 (c := 421)
        (by omega)
    have hrhs : pow2Z 749 ≤ pow2Z 800 * f64ValRat aJ := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hρ51 (Rat.le_of_lt (pow2Z_pos 800))
      rw [← pow2Z_add] at h1; exact h1
    have hlt := pow2Z_le_of_le (show (421 : Int) ≤ 749 by omega); grind
  have hdPos : 0 < P.colSq j0 + P.rho j0 := by
    have : 0 ≤ P.colSq j0 := normSq_nonneg _; have := R.hρMinPos; have := R.hrhoLo j0; grind
  have hprox := vsolvScalarProxStep_opt_err hcJF haJF hlpEffF hlnEffF hloD hhiD (P.hbox j0)
    hlpEffValNN hlnEffValNN (by grind) haJPos hdPos
    hcJErr haJErr hlpEffErr hlnEffErr hcBd420 hdivBd800
  rcases hprox with ⟨hGood, hnewF, hnewSat, hnewErr0⟩
  have hnewErrElit : (f64ValRat newB - tJ).abs ≤ R.ε_elit := by
    let sC := ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)
    let sEx := ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF) gEx
    have hsCLe : sC.abs ≤ R.M_g + R.δ_c :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le hlpEffValNN hlnEffValNN) hcJAbs
    have hsExLe : sEx.abs ≤ R.M_g :=
      Rat.le_trans (Tier2SglMath.ratSoftAsym_abs_le (by grind) (by grind)) hgExAbs
    have hρ2Pos : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
    have hinv1 := rat_one_div_le_one_div hρ2Pos haJLo
    have hinv2 := rat_one_div_le_one_div (rat_mul_pos hρ2Pos R.hρMinPos)
      (rat_mul_le_mul_nn (Rat.le_of_lt hρ2Pos) (Rat.le_of_lt R.hρMinPos) haJLo
        (show R.ρMin ≤ P.colSq j0 + P.rho j0 by
          have : 0 ≤ P.colSq j0 := normSq_nonneg _; have := R.hrhoLo j0; grind))
    have hcomb1 : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
        (R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
          (R.ρMin / 2) := by
      have hnum : (2 + u64) * u64 * sC.abs + R.δ_c + u64 * (R.M_lam + R.M_w) ≤
          (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hsCLe
          (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64) (Rat.le_of_lt u64_pos))
        have := R.δ_lam_elit_nonneg; grind
      have h1 := rat_div_le_div_of_nonneg_right hnum haJPos
      have hnumNN : 0 ≤ (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit +
          u64 * (R.M_lam + R.M_w) := by
        have hMgdc : 0 ≤ R.M_g + R.δ_c := by have := R.M_g_nonneg; have := R.δ_c_nonneg; grind
        have hA := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 2 + u64)
          (Rat.le_of_lt u64_pos)) hMgdc
        have hB := Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (by have := R.hMlam; have := R.hMw; grind : 0 ≤ R.M_lam + R.M_w)
        have := R.δ_c_nonneg; have := R.δ_lam_elit_nonneg; grind
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv1 hnumNN
      have he1 : ∀ x y : Rat, x * (1 / y) = x / y := fun _ _ => by grind
      rw [he1, he1] at h2
      have haNe : f64ValRat aJ ≠ 0 := by grind
      have hadd : (1 + u64) * u64 * sC.abs / f64ValRat aJ + u64 * sC.abs / f64ValRat aJ +
          (R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ =
          ((2 + u64) * u64 * sC.abs + R.δ_c + u64 * (R.M_lam + R.M_w)) / f64ValRat aJ := by grind
      rw [hadd]; exact Rat.le_trans h1 h2
    have hcomb2 : sEx.abs * R.δ_a_elit / (f64ValRat aJ * (P.colSq j0 + P.rho j0)) ≤
        R.M_g * R.δ_a_elit / ((R.ρMin / 2) * R.ρMin) := by
      have h1 := rat_div_le_div_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right hsExLe R.δ_a_elit_nonneg) (rat_mul_pos haJPos hdPos)
      have h2 := Rat.mul_le_mul_of_nonneg_left hinv2 (Rat.mul_nonneg R.M_g_nonneg R.δ_a_elit_nonneg)
      have he1 : ∀ x y : Rat, x * (1 / y) = x / y := fun _ _ => by grind
      rw [he1, he1] at h2; exact Rat.le_trans h1 h2
    unfold Tier2BlockRegime.ε_elit; dsimp only [tJ, gEx, sC, sEx] at hnewErr0 hcomb1 hcomb2 ⊢
    grind
  exact ⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hGood, hnewF, hnewSat,
    Rat.le_trans hnewErrElit (sgl_ε_elit_le_blk R)⟩

/-- Pure discharge of singleton SGL (`g1 - g0 = 1`, `0 < gw`) delivering the complete
`Tier2GroupStepOk` postcondition! -/
public theorem sgl_singleton_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    {j0 : Fin P.p} (hg0 : P.g0 gF = j0.val) (hg1 : P.g1 gF = j0.val + 1)
    {cn2Ws betaWs rWs : List (BitVec 64)}
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g0 gF))
    {s : Fin P.effNg → Rat} (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1
      (fun c => f64ValRat (betaWs.getD c.val 0#64)) s)
    {gwW rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho j0)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos j0)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg j0)
    (hloD : decodeLoBound loJ = some (P.lo j0)) (hhiD : decodeHiBound hiJ = some (P.hi j0))
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr : (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 *
        finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD j0.val 0#64
    let lj2 := cn2Ws.getD j0.val 0#64
    let aJ := f64Add lj2 rhoJ
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let lpEff := f64Add lpJ gwW
    let lnEff := f64Add lnJ gwW
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let diff := f64Sub newB oldB
    let tJ := optClamp (P.lo j0) (P.hi j0)
      (ratSoftAsym (P.lamPos j0 + P.gWeight gF) (P.lamNeg j0 + P.gWeight gF)
        (P.colSq j0 * β j0 + P.corr β j0) / (P.colSq j0 + P.rho j0))
    ((UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d gwW)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d gwW)).isNaN = false ∧
     (UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false) ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧ f64IsFinite diff = true ∧
    (f64ValRat diff = 0 → f64ValRat newB = f64ValRat oldB) ∧
    (f64ValRat newB).abs ≤ R.M_β ∧
    (∀ betaWs' : List (BitVec 64),
      (∀ c : Fin P.p, c.val ≠ j0.val → betaWs'.getD c.val 0#64 = betaWs.getD c.val 0#64) →
      f64IsFinite (betaWs'.getD j0.val 0#64) = true →
      f64ValRat (betaWs'.getD j0.val 0#64) = f64ValRat newB →
      let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
      (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
      P.BoxFeas β' ∧
      let s' : Fin P.effNg → Rat := P.setNorm s gF (β' j0).abs
      let wBlk : RVec P.p := setCoord β j0 tJ
      let sw_g : Rat := tJ.abs
      P.NormBounds β' s' ∧
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
      (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
        (β' c - wBlk c).abs ≤ R.ε_blk) ∧
      (P.gKind gF = .groupSgl →
        s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
      P.unifiedObj β' s' ≤
        P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
      P.blockNormSq gF (vecSub β' β) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
        (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
      ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          βFinal c = β' c ∧ w c = wBlk c) →
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        let D_cyc := normSq (vecSub βFinal β0)
        let Δ2 := normSq (vecSub βFinal w)
        let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
        P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
          -(1 / (2 * R.ρMin)) *
            (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
             4 * ratSq R.L_max *
               (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100)) := by
  intro β oldB lj2 aJ lj2b cJ lpEff lnEff newB diff tJ
  have hMβb := R.hNoOverflow.2.2.1
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  obtain ⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hGood, hnewF, hnewSat, hnewErrBlk⟩ :=
    sgl_singleton_inputs_pure R gF hg0 hcn2 hβFin hβBd hrDrift hgwF hgwV hrhoF hrhoV hlpF hlpV
      hlnF hlnV hloD hhiD hdotF hdotErr
  have hcolLe : P.colSq j0 ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col
    rw [← finSum_const (n := P.n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_of_nn R.hMX]; exact R.hX i j0
  have hcurv : 0 < P.colSq j0 + P.rho j0 := by
    have : 0 ≤ P.colSq j0 := normSq_nonneg _; have := R.hρMinPos; have := R.hrhoLo j0; grind
  have hsing : ∀ (f : Fin P.p → Rat), rangeSum (P.g0 gF) (P.g1 gF) f = f j0 := fun f => by
    unfold rangeSum
    have hc : finSum (fun k : Fin P.p => if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then f k else 0) =
        finSum (fun k : Fin P.p => if k = j0 then f j0 else 0) :=
      finSum_congr fun k => by
        by_cases hkj : k = j0
        · subst hkj; simp [hg0, hg1]
        · have hne : k.val ≠ j0.val := fun hv => hkj (Fin.ext hv)
          have hnot : ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := by rw [hg0, hg1]; omega
          simp [hkj, hnot]
    rw [hc, finSum_ite_eq]
  have hsGeBeta : (β j0).abs ≤ s gF := by
    have ⟨hsNN, hsSq⟩ := hHead.2.1 gF
    have hsSq' : ratSq (β j0) ≤ ratSq (s gF) := by
      have h1 := hsing (fun j => ratSq (β j))
      change rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j)) ≤ ratSq (s gF) at hsSq
      rwa [h1] at hsSq
    exact rat_abs_le_of_sq_le hsNN hsSq'
  let wBlk : RVec P.p := setCoord β j0 tJ
  let sw : Fin P.effNg → Rat := P.setNorm s gF tJ.abs
  have hsetId : setCoord β j0 (β j0) = β := funext fun k => by
    unfold setCoord; by_cases hk : k = j0 <;> simp [hk]
  have hobjβLe : P.unifiedObj (setCoord β j0 (β j0)) (P.setNorm s gF (β j0).abs) ≤
      P.unifiedObj β s := by
    rw [hsetId]; unfold UnifiedProb.unifiedObj
    have hpenLe : finSum (fun g' => P.blockPen g' β (P.setNorm s gF (β j0).abs g')) ≤
        finSum (fun g' => P.blockPen g' β (s g')) := finSum_le fun g' => by
      by_cases hgg : g' = gF
      · subst hgg; unfold UnifiedProb.blockPen UnifiedProb.setNorm; simp only [hkind, ↓reduceIte]
        have := Rat.mul_le_mul_of_nonneg_left hsGeBeta (P.hgWeight g'); grind
      · unfold UnifiedProb.setNorm; simp only [hgg, ↓reduceIte]; exact Rat.le_refl
    grind
  have hexBeta := P.sgl_singleton_quadratic_excess gF hkind hg0 hg1 hcurv β s (hHead.1 j0)
  have hwObjLe : P.unifiedObj wBlk sw + ((P.colSq j0 + P.rho j0) / 2) * ratSq (β j0 - tJ) ≤
      P.unifiedObj β s := by
    dsimp only [wBlk, sw, tJ] at hexBeta ⊢; grind
  have hNormSet : ∀ (x : Rat),
      P.NormBounds (setCoord β j0 x) (P.setNorm s gF x.abs) := fun x g' => by
    by_cases hgg : g' = gF
    · subst hgg; unfold UnifiedProb.setNorm; simp only [↓reduceIte]
      refine ⟨rat_abs_nonneg x, ?_⟩
      change rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) ≤ ratSq x.abs
      rw [hsing (fun j => ratSq (setCoord β j0 x j))]; unfold setCoord; simp [rat_abs_sq]
    · unfold UnifiedProb.setNorm; simp only [hgg, ↓reduceIte]
      have hcongr : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) := by
        refine rangeSum_congr fun k hk0 hk1 => ?_
        have hkj : k ≠ j0 := by
          intro heq; subst heq
          have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
            fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
          have hne : g'.val ≠ gF.val := fun hv => hgg (Fin.ext hv)
          unfold UnifiedProb.g0 at hk0 hg0; unfold UnifiedProb.g1 at hk1 hg1
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hle g'.succ gF.castSucc (by simp; omega); omega
          · have := hle gF.succ g'.castSucc (by simp; omega); omega
        unfold setCoord; simp [hkj]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (setCoord β j0 x j)) ≤
        ratSq (s g')
      rw [hcongr]; exact hHead.2.1 g'
  have hsz1 : ((P.g1 gF - P.g0 gF : Nat) : Rat) = 1 := by
    have : P.g1 gF - P.g0 gF = 1 := by omega
    rw [this]; rfl
  have hVirtNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hwBd : ∀ c : Fin P.p, (wBlk c).abs ≤ R.M_β := by
    have hqNN := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hcurv) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j0 - tJ))
    have h1 := R.E_step_blk_nonneg
    have hwObjBd : P.unifiedObj wBlk sw ≤ (R.ρMin / 2) * ratSq R.M_β := by
      have := hHead.2.2; rw [hsz1] at this; grind
    exact P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ (hNormSet tJ) hwObjBd
  let βN : RVec P.p := setCoord β j0 (f64ValRat newB)
  let sN : Fin P.effNg → Rat := P.setNorm s gF (f64ValRat newB).abs
  have hcolLeLmax : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ R.L_max := by
    rw [hsing]
    have h1 := R.hLmaxGe
    have hpGe1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hpGe1
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg R.M_X))
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 63)
      (Rat.natCast_nonneg (a := P.n))) (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
        (ratSq_nonneg R.M_X))
    have h4 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 66) (Rat.natCast_nonneg (a := P.p))
    grind
  have hlipN := P.sgl_block_obj_lipschitz_excess gF R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw
    R.ε_blk_nonneg R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) hcolLeLmax
    (γ := βN) (w := wBlk) (sγ := sN) (sw := sw)
    (fun j hnot => by
      have hne : j ≠ j0 := fun h => by subst h; exact hnot ⟨by omega, by omega⟩
      dsimp only [βN, wBlk]; unfold setCoord; simp [hne])
    (fun g' hne => by dsimp only [sN, sw]; unfold UnifiedProb.setNorm; simp [hne])
    hwBd
    (fun j => by
      by_cases hkj : j = j0
      · rw [hkj]; dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]; exact hnewErrBlk
      · dsimp only [βN, wBlk]; unfold setCoord
        simp only [hkj, ↓reduceIte, show β j - β j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]
        exact R.ε_blk_nonneg)
    (fun _ => by
      dsimp only [sN, sw]; unfold UnifiedProb.setNorm UnifiedProb.blockL1 vecSub
      simp only [↓reduceIte]; rw [hsing (fun j => (βN j - wBlk j).abs)]
      dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]
      exact Rat.le_trans (rat_le_abs _) (rat_abs_sub_abs_le (f64ValRat newB) tJ))
  have hlipN' : P.unifiedObj βN sN - P.unifiedObj wBlk sw ≤ R.E_step_blk := by
    rw [hsz1] at hlipN
    unfold Tier2BlockRegime.E_step_blk Tier2BlockRegime.G_1 Tier2BlockRegime.M_r; grind
  have hnewAbs : (f64ValRat newB).abs ≤ R.M_β := by
    have hqNN := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hcurv) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j0 - tJ))
    have hObjN : P.unifiedObj βN sN ≤ (R.ρMin / 2) * ratSq R.M_β := by
      have h1 := hHead.2.2; have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [hsz1, hcast1] at h1; grind
    have h := P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ
      (hNormSet (f64ValRat newB)) hObjN j0
    unfold setCoord at h; simp only [↓reduceIte] at h; exact h
  have holdF : f64IsFinite oldB = true := hβFin j0
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd j0
  have ⟨hdiffNN, hdiffNO⟩ := fsub_nearestOrOverflow hnewF holdF
  have hdiffF : f64IsFinite diff = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hdiffNO ?_
    have htri := rat_abs_add_le (f64ValRat newB) (-f64ValRat oldB)
    rw [show f64ValRat newB + -f64ValRat oldB = f64ValRat newB - f64ValRat oldB by grind,
      rat_abs_neg] at htri
    exact pow2Z_le_lt_maxFinP_z
      (Rat.le_trans (by grind : (f64ValRat newB - f64ValRat oldB).abs ≤ 2 * R.M_β)
        (pow2Z_two_mul_le_z hMβb (c := 101) (by omega))) (by omega)
  have hdiffZ : f64ValRat diff = 0 → f64ValRat newB = f64ValRat oldB := by
    intro h0
    have hrel := fsub_exact_subnormal_relErr hnewF holdF hdiffF
    rw [h0, show (0 : Rat) - (f64ValRat newB - f64ValRat oldB) = -(f64ValRat newB - f64ValRat oldB)
      by grind, rat_abs_neg] at hrel
    have hpos : 0 < 1 - u64 := by have := u64_le_half_z; grind
    have habs0 : (f64ValRat newB - f64ValRat oldB).abs = 0 := by
      have hnn := rat_abs_nonneg (f64ValRat newB - f64ValRat oldB)
      by_cases hgt : 0 < (f64ValRat newB - f64ValRat oldB).abs
      · have := rat_mul_pos hpos hgt; grind
      · grind
    rw [rat_abs_eq] at habs0; split at habs0 <;> grind
  refine ⟨⟨haJNN, hlj2bNN, hcJNN, hlpEffNN, hlnEffNN, hdiffNN⟩, hGood, hnewF, hdiffF, hdiffZ,
    hnewAbs, ?_⟩
  intro betaWs' hOut hJ0F hJ0V β'
  have hβ'Eq : β' = βN := funext fun c => by
    dsimp only [β', βN, β]; unfold setCoord
    by_cases hc : c = j0
    · rw [hc]; simp only [↓reduceIte]; exact hJ0V
    · have hne : c.val ≠ j0.val := fun hv => hc (Fin.ext hv)
      simp only [hc, ↓reduceIte, hOut c hne]
  have hFin' : ∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true := fun c => by
    by_cases hc : c.val = j0.val
    · rw [hc]; exact hJ0F
    · rw [hOut c hc]; exact hβFin c
  have hBox' : P.BoxFeas β' := fun c => by
    rw [hβ'Eq]; dsimp only [βN]; unfold setCoord
    by_cases hc : c = j0
    · rw [hc]; simp only [↓reduceIte]; exact hnewSat
    · simp only [hc, ↓reduceIte]; exact hHead.1 c
  have hs'Eq : P.setNorm s gF (β' j0).abs = sN := by
    rw [hβ'Eq]; dsimp only [sN, βN]; unfold setCoord; simp only [↓reduceIte]
  refine ⟨hFin', hBox', ?_, fun g' hne => by unfold UnifiedProb.setNorm; simp [hne],
    ⟨rat_abs_nonneg tJ, by
      unfold UnifiedProb.blockNormSq; rw [hsing (fun j => ratSq (wBlk j))]
      dsimp only [wBlk]; unfold setCoord; simp [rat_abs_sq]⟩,
    fun c hc0 hc1 => by
      have hcj : c = j0 := Fin.ext (by omega)
      rw [hcj]; refine ⟨hwBd j0, ?_, ?_, ?_⟩
      · unfold setCoord; simp only [↓reduceIte]; exact (optClamp_sat (P.hbox j0) _).1
      · unfold setCoord; simp only [↓reduceIte]; exact (optClamp_sat (P.hbox j0) _).2
      · rw [hβ'Eq]; dsimp only [βN, wBlk]; unfold setCoord; simp only [↓reduceIte]
        exact hnewErrBlk,
    fun _ => by
      rw [hs'Eq, hβ'Eq]; dsimp only [sN, βN, wBlk]; unfold UnifiedProb.setNorm
      simp only [↓reduceIte]
      rw [hsing (fun j => (setCoord β j0 (f64ValRat newB) j - setCoord β j0 tJ j).abs)]
      unfold setCoord; simp only [↓reduceIte]
      exact Rat.le_trans (rat_le_abs _) (rat_abs_sub_abs_le (f64ValRat newB) tJ),
    ?_, ?_, ?_⟩
  · rw [hs'Eq, hβ'Eq]; exact hNormSet (f64ValRat newB)
  · rw [hs'Eq, hβ'Eq, hsz1]
    have hqNN := Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hcurv) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j0 - tJ))
    grind
  · rw [hs'Eq, hβ'Eq, hsz1]
    unfold UnifiedProb.blockNormSq vecSub
    rw [hsing (fun j => ratSq (βN j - β j))]; dsimp only [βN]; unfold setCoord
    simp only [↓reduceIte]
    have htri := rat_sq_add_le_two_mul (f64ValRat newB - tJ) (tJ - β j0)
    have heq1 : f64ValRat newB - tJ + (tJ - β j0) = f64ValRat newB - β j0 := by grind
    have heq2 : ratSq (tJ - β j0) = ratSq (β j0 - tJ) := by unfold ratSq; grind
    rw [heq1, heq2] at htri
    have hsqE : ratSq (f64ValRat newB - tJ) ≤ ratSq R.ε_blk :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.ε_blk_nonneg]; exact hnewErrBlk)
    have hρ2 : (R.ρMin / 2) * ratSq (β j0 - tJ) ≤ P.unifiedObj β s - P.unifiedObj wBlk sw := by
      have hm := Rat.mul_le_mul_of_nonneg_right
        (rat_div_le_div_of_nonneg_right
          (show R.ρMin ≤ P.colSq j0 + P.rho j0 by
            have : 0 ≤ P.colSq j0 := normSq_nonneg _; have := R.hrhoLo j0; grind)
          (by decide : (0 : Rat) < 2))
        (ratSq_nonneg (β j0 - tJ))
      grind
    have hρ2' : (R.ρMin / 2) * ratSq (β j0 - tJ) ≤
        (P.unifiedObj β s - P.unifiedObj βN sN) + R.E_step_blk := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hρ2'
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    have hL : (4 / R.ρMin) * ((R.ρMin / 2) * ratSq (β j0 - tJ)) = 2 * ratSq (β j0 - tJ) := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    rw [hL] at hmul
    have h4V := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos) hVirtNN
    have h4dist : (4 / R.ρMin) * ((P.unifiedObj β s - P.unifiedObj βN sN) + R.E_step_blk) =
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj βN sN) + (4 / R.ρMin) * R.E_step_blk := by
      grind
    have h1 : ratSq (f64ValRat newB - β j0) ≤ 2 * ratSq R.ε_blk + 2 * ratSq (β j0 - tJ) := by grind
    have h2 : 2 * ratSq (β j0 - tJ) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj βN sN) + (4 / R.ρMin) * R.E_step_blk := by
      grind
    change ratSq (f64ValRat newB - β j0) ≤
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj βN sN) +
      1 * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
      (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100))
    grind
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := by
      dsimp only [D_cyc]; unfold normSq vecSub; refine finSum_le fun c => ?_
      by_cases hlt : c.val < P.g0 gF
      · rw [hPre c hlt, show βFinal c - βFinal c = 0 by grind,
          show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
        exact ratSq_nonneg _
      · rw [hPost c (by omega)]; exact Rat.le_refl
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hwJ0 : w j0 = tJ := by
      have h1 := (hMatch j0 (by omega) (by omega)).2
      unfold setCoord at h1; simp only [↓reduceIte] at h1; exact h1
    have hstarNorm : (βstar j0).abs ≤ sStar gF := by
      have ⟨h0, hsq⟩ := hsStar gF
      have hsq' : ratSq (βstar j0) ≤ ratSq (sStar gF) := by
        change rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j)) ≤ ratSq (sStar gF) at hsq
        rwa [hsing (fun j => ratSq (βstar j))] at hsq
      exact rat_abs_le_of_sq_le h0 hsq'
    have hQuad :
        (P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
        P.blockPen gF βstar (sStar gF) -
        ((P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
         P.blockPen gF w tJ.abs) ≥
        (P.colSq j0 / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) - 0 := by
      unfold UnifiedProb.blockPen; rw [hkind]
      simp only [hsing, hwJ0]
      have hex :
          (((P.colSq j0 + P.rho j0) / 2) * ratSq (βstar j0) -
            (P.colSq j0 * β j0 + P.corr β j0) * βstar j0 +
            (P.lamPos j0 + P.gWeight gF) * ratPosPart (βstar j0) +
            (P.lamNeg j0 + P.gWeight gF) * ratNegPart (βstar j0)) -
          (((P.colSq j0 + P.rho j0) / 2) * ratSq tJ -
            (P.colSq j0 * β j0 + P.corr β j0) * tJ +
            (P.lamPos j0 + P.gWeight gF) * ratPosPart tJ +
            (P.lamNeg j0 + P.gWeight gF) * ratNegPart tJ) ≥
          ((P.colSq j0 + P.rho j0) / 2) * ratSq (βstar j0 - tJ) :=
        scalar_optClamped_soft_excess
          (lp := P.lamPos j0 + P.gWeight gF) (ln := P.lamNeg j0 + P.gWeight gF) hcurv
          (by have := P.hlamPos j0; have := P.hlamNeg j0; have := P.hgWeight gF; grind)
          (P.hbox j0) (hstarBox j0) (g := P.colSq j0 * β j0 + P.corr β j0)
      have habsS := rat_posPart_add_negPart (βstar j0)
      have habsT := rat_posPart_add_negPart tJ
      have hgwS := Rat.mul_le_mul_of_nonneg_left hstarNorm (P.hgWeight gF)
      have hgwEqS : P.gWeight gF * (βstar j0).abs =
          P.gWeight gF * ratPosPart (βstar j0) + P.gWeight gF * ratNegPart (βstar j0) := by
        rw [← habsS]; grind
      have hgwEqT : P.gWeight gF * tJ.abs =
          P.gWeight gF * ratPosPart tJ + P.gWeight gF * ratNegPart tJ := by
        rw [← habsT]; grind
      unfold UnifiedProb.penCoord; unfold ratSq at hex ⊢; grind
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip
      (show 0 ≤ P.colSq j0 from normSq_nonneg _) hOutG hβgDist hQuad
    have hcolLeL : P.colSq j0 ≤ R.L_max := by
      rw [← hsing (fun j => P.colSq j)]; exact hcolLeLmax
    have hcolSqLe : ratSq (P.colSq j0) ≤ ratSq R.L_max :=
      rat_sq_le_sq_of_abs_le
        (by rw [rat_abs_of_nn (show 0 ≤ P.colSq j0 from normSq_nonneg _),
                rat_abs_of_nn (Rat.le_of_lt R.hLmaxPos)]
            exact hcolLeL)
    have hinvNN : 0 ≤ 1 / (2 * R.ρMin) :=
      rat_div_nonneg (by decide) (by have := R.hρMinPos; grind)
    have hDnn : 0 ≤ D_cyc + 2 * Δ2 := by
      have := normSq_nonneg (vecSub βFinal β0); have := normSq_nonneg (vecSub βFinal w); grind
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.M_w))
    have h2 := Rat.mul_nonneg h1 hDnn
    have h3 : 4 * ratSq (P.colSq j0) *
          (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w)) ≤
        4 * ratSq R.L_max *
          (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w)) := by
      have ha : 0 ≤ P.blockNormSq gF (vecSub β' β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      have hb : 0 ≤ P.blockNormSq gF (vecSub βFinal w) :=
        rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left hcolSqLe (by decide : (0 : Rat) ≤ 4)) (by grind)
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind :
      4 * sz * ratSq R.L_corr * (D_cyc + 2 * Δ2) +
        4 * ratSq (P.colSq j0) * (P.blockNormSq gF (vecSub β' β) +
          2 * P.blockNormSq gF (vecSub βFinal w)) ≤
      4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
        4 * ratSq R.L_max * (P.blockNormSq gF (vecSub β' β) +
          2 * P.blockNormSq gF (vecSub βFinal w))) hinvNN
    have hVirt0 := hVirtNN
    dsimp only [D_cyc, Δ2, sz] at hsub hmul ⊢; grind

/-! ## 2. Zero-`X_g` (`Lg = 0`) & General Main-Path SGL Assembly (`Tier2GroupStepOk`) -/

/-- Zero-`X_g` (`Lg = 0`) pure assembly delivering `|optClamp 0| ≤ R.M_β` AND `Tier2GroupStepOk`
using an opaque rational sqrt bracket (zero `ratSqrtBracket ... 100` unfolding!). -/
public theorem sgl_zeroX_assemble_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    (hLg0 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ 0)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1 β s) :
    let wBlk : RVec P.p := P.setBlock gF β (optZeroClamp P)
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (optClamp (P.lo c) (P.hi c) 0).abs ≤ R.M_β) ∧
    (∀ β' : RVec P.p,
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → β' c = β c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        β' c = optClamp (P.lo c) (P.hi c) 0) →
      P.BoxFeas β' ∧
      ∃ sw_g : Rat,
        let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sw_g else s g'
        P.NormBounds β' s' ∧
        (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
        (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
          (β' c - wBlk c).abs ≤ R.ε_blk) ∧
        (P.gKind gF = .groupSgl →
          s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
        P.unifiedObj β' s' ≤
          P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
          2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
        P.blockNormSq gF (vecSub β' β) ≤
          (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
          (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
        ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
          (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
          (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
          (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
            βFinal c = β' c ∧ w c = wBlk c) →
          P.BoxFeas βstar → P.NormBounds βstar sStar →
          let D_cyc := normSq (vecSub βFinal β0)
          let Δ2 := normSq (vecSub βFinal w)
          let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
          P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
            rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
            -(1 / (2 * R.ρMin)) *
              (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
               4 * ratSq R.L_max *
                 (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
              2 * R.M_w * (R.T0_sgl / pow2Nat 100)) := by
  intro wBlk
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  have hclBd : ∀ c : Fin P.p, (optClamp (P.lo c) (P.hi c) 0).abs ≤ R.M_β := fun c => by
    have h1 := optClamp_zero_abs_le (P.hbox c) (u := β c)
    rw [optClamp_eq_self (hHead.1 c).1 (hHead.1 c).2] at h1; exact Rat.le_trans h1 (hβBd c)
  have hX0 : ∀ (i : Fin P.n) (j : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF → P.X i j = 0 := by
    intro i j hj0 hj1
    have hcolLe : P.colSq j ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k => P.colSq k) := by
      unfold rangeSum
      have h1 := finSum_le_of_nonneg_single (f := fun k : Fin P.p =>
          if P.g0 gF ≤ k.val ∧ k.val < P.g1 gF then P.colSq k else 0)
        (fun k => by split; exact normSq_nonneg _; decide) j
      simpa [hj0, hj1] using h1
    have hsq0 : ratSq (P.X i j) ≤ 0 := by
      have h1 := finSum_le_of_nonneg_single (f := fun r : Fin P.n => ratSq (P.X r j))
        (fun r => ratSq_nonneg _) i
      have h2 : P.colSq j = finSum (fun r : Fin P.n => ratSq (P.X r j)) := rfl
      grind
    have hnn := ratSq_nonneg (P.X i j)
    unfold ratSq at hsq0 hnn
    by_cases hz : P.X i j = 0
    · exact hz
    · exfalso; by_cases hp : 0 < P.X i j
      · have := rat_mul_pos hp hp; grind
      · have := rat_mul_pos (show 0 < -(P.X i j) by grind) (show 0 < -(P.X i j) by grind); grind
  have hL1LeT0 : P.blockL1 gF wBlk ≤ R.T0_sgl := by
    have h1 : P.blockL1 gF wBlk ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.M_β := by
      unfold UnifiedProb.blockL1; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j h0 h1 => ?_
      dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
      simp only [h0, h1, and_self, ↓reduceIte]; exact hclBd j
    have hszP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)
    have h2 := Rat.mul_le_mul_of_nonneg_right hszP R.hMβ
    have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p))
      (rat_div_nonneg R.M_z_nonneg R.hρMinPos)
    unfold Tier2BlockRegime.T0_sgl; grind
  have hSlackLe : P.gWeight gF * (P.blockL1 gF wBlk / pow2Nat 100) ≤
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have h1 := rat_mul_le_mul_nn (P.hgWeight gF)
      (rat_div_nonneg (rangeSum_nonneg fun j _ _ => rat_abs_nonneg _) (pow2Nat_pos 100))
      (R.hgwHi gF) (rat_div_le_div_of_nonneg_right hL1LeT0 (pow2Nat_pos 100))
    have h2 := Rat.mul_nonneg R.hMw (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
    unfold UnifiedProb.blockL1 at h1 ⊢; grind
  -- Generalize `k := 100` so `ratSqrtBracket ... 100` NEVER unfolds!
  have hzxGen : ∀ (k : Nat), ∃ sw_g : Rat,
      0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g ∧
      ∀ (y : RVec P.p) (sy : Rat), P.BoxFeas y → 0 ≤ sy → P.blockNormSq gF y ≤ ratSq sy →
        P.blockPen gF y sy - P.blockPen gF wBlk sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (y j - wBlk j)) ≥
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (y j - wBlk j)) -
            P.gWeight gF * (P.blockL1 gF wBlk / pow2Nat k) := fun k => by
    refine ⟨(UnifiedProb.ratSqrtBracket (P.blockNormSq gF wBlk) (P.blockL1 gF wBlk) k).2, ?_⟩
    have hbr := UnifiedProb.ratSqrtBracket_inv (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
      (rangeSum_nonneg fun j _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF wBlk) k
    rcases hbr with ⟨hlo0, hlohi, _, _, _, hhiSq⟩
    exact ⟨Rat.le_trans hlo0 hlohi, hhiSq, fun y sy hyBox hsy0 hsy =>
      (P.sgl_zeroX_quadratic_excess gF hkind hX0 β k hyBox hsy0 hsy).2.2⟩
  obtain ⟨sw_g, hsw0, hswSq, hzxAll⟩ := hzxGen 100
  refine ⟨fun c _ _ => hclBd c, fun β' hOut hIn => ?_⟩
  have hβ'Eq : β' = wBlk := funext fun c => by
    dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact hIn c hr.1 hr.2
    · simp only [hr, ↓reduceIte]; exact hOut c hr
  have hBox' : P.BoxFeas β' := fun c => by
    rw [hβ'Eq]; dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact optClamp_sat (P.hbox c) 0
    · simp only [hr, ↓reduceIte]; exact hHead.1 c
  refine ⟨hBox', sw_g, ?_⟩
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sw_g else s g'
  have hdisj : ∀ (g' : Fin P.effNg) (k : Fin P.p), g' ≠ gF →
      P.g0 g' ≤ k.val → k.val < P.g1 g' → ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := by
    intro g' k hgg hk0 hk1 hr
    have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
      fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
    have hne : g'.val ≠ gF.val := fun hv => hgg (Fin.ext hv)
    unfold UnifiedProb.g0 at hk0 hr; unfold UnifiedProb.g1 at hk1 hr
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hle g'.succ gF.castSucc (by simp; omega); omega
    · have := hle gF.succ g'.castSucc (by simp; omega); omega
  have hNorm' : P.NormBounds β' s' := fun g' => by
    rw [hβ'Eq]
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [s']; simp only [↓reduceIte]; exact ⟨hsw0, hswSq⟩
    · dsimp only [s']; simp only [hgg, ↓reduceIte]
      have hcongr : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [hdisj g' k hgg hk0 hk1]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) ≤ ratSq (s g')
      rw [hcongr]; exact hHead.2.1 g'
  have hobjDiff : P.unifiedObj β s - P.unifiedObj wBlk s' ≥
      (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) - 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have hexp := P.unifiedObj_sub_expansion β wBlk s s'
    have hmatNN : 0 ≤ (1 / 2) * normSq (vecSub (P.matVec β) (P.matVec wBlk)) :=
      Rat.mul_nonneg (rat_div_nonneg (by decide) (by decide)) (normSq_nonneg _)
    have hsum1 : finSum (fun g' : Fin P.effNg =>
          P.blockPen g' β (s g') - P.blockPen g' wBlk (s' g') -
            rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j))) =
        P.blockPen gF β (s gF) - P.blockPen gF wBlk sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) := by
      have hc : finSum (fun g' : Fin P.effNg =>
            P.blockPen g' β (s g') - P.blockPen g' wBlk (s' g') -
              rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j))) =
          finSum (fun g' : Fin P.effNg =>
            if g' = gF then P.blockPen gF β (s gF) - P.blockPen gF wBlk sw_g -
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) else 0) :=
        finSum_congr fun g' => by
          by_cases hgg : g' = gF
          · subst hgg; dsimp only [s']; simp
          · simp only [hgg, ↓reduceIte]
            have heq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → β k = wBlk k :=
              fun k hk0 hk1 => by
                dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [hdisj g' k hgg hk0 hk1]
            rw [P.blockPen_congr g' heq]
            have hs'g : s' g' = s g' := by dsimp only [s']; simp [hgg]
            rw [hs'g]
            have hc0 :
                rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr wBlk j * (β j - wBlk j)) = 0 := by
              unfold rangeSum
              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
                by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
                · simp only [hr, heq k hr.1 hr.2]; grind
                · simp [hr]), finSum_zero]
            rw [hc0]; grind
      rw [hc, finSum_ite_eq]
    have hcorr0 : ∀ (v : RVec P.p) (j : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF →
        P.corr v j = 0 := fun v j h0 h1 => by
      unfold UnifiedProb.corr dot UnifiedProb.col
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by rw [hX0 i j h0 h1]; grind),
        finSum_zero]
    have hcorrEq : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr wBlk j * (β j - wBlk j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcorr0 wBlk j h0 h1, hcorr0 β j h0 h1]
    have hρSum : (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum; rw [← finSum_mul_left]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        rw [show ratSq (wBlk j - β j) = ratSq (β j - wBlk j) by unfold ratSq; grind]
        exact Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      · simp only [hr, ↓reduceIte]; grind
    have hzxBeta := hzxAll β (s gF) hHead.1 (hHead.2.1 gF).1 (hHead.2.1 gF).2
    rw [hsum1, hcorrEq] at hexp; grind
  have hEstepNN : 0 ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk :=
    Rat.mul_nonneg Rat.natCast_nonneg R.E_step_blk_nonneg
  refine ⟨hNorm', fun g' hne => by dsimp only [s']; simp [hne], ⟨hsw0, hswSq⟩,
    fun c hc0 hc1 => by
      dsimp only [wBlk]; unfold UnifiedProb.setBlock optZeroClamp
      simp only [hc0, hc1, and_self, ↓reduceIte]
      refine ⟨hclBd c, (optClamp_sat (P.hbox c) 0).1, (optClamp_sat (P.hbox c) 0).2, ?_⟩
      rw [hIn c hc0 hc1, show optClamp (P.lo c) (P.hi c) 0 - optClamp (P.lo c) (P.hi c) 0 = 0
        by grind, rat_abs_of_nn (by decide)]
      exact R.ε_blk_nonneg,
    fun _ => by
      dsimp only [s']; simp only [↓reduceIte]
      have h0 : sw_g - sw_g = 0 := by grind
      rw [h0]; exact rangeSum_nonneg fun j _ _ => rat_abs_nonneg _,
    ?_, ?_, ?_⟩
  · rw [hβ'Eq]
    have hnn : 0 ≤ (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    grind
  · rw [hβ'Eq]
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (show (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        P.unifiedObj β s - P.unifiedObj wBlk s' + 2 * R.M_w * (R.T0_sgl / pow2Nat 100) by grind)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    have hL : (4 / R.ρMin) * ((R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β)) =
        2 * P.blockNormSq gF (vecSub wBlk β) := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    rw [hL] at hmul
    have hnn1 : 0 ≤ P.blockNormSq gF (vecSub wBlk β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
    have hnn2 : 0 ≤ ((P.g1 gF - P.g0 gF : Nat) : Rat) *
        ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
              R.E_step_blk_nonneg
            have := ratSq_nonneg R.ε_blk; grind)
    grind
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := by
      dsimp only [D_cyc]; unfold normSq vecSub; refine finSum_le fun c => ?_
      by_cases hlt : c.val < P.g0 gF
      · rw [hPre c hlt, show βFinal c - βFinal c = 0 by grind,
          show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
        exact ratSq_nonneg _
      · rw [hPost c (by omega)]; exact Rat.le_refl
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hzxStar := hzxAll βstar (sStar gF) hstarBox (hsStar gF).1 (hsStar gF).2
    have hcw : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → w j = wBlk j :=
      fun j h0 h1 => (hMatch j h0 h1).2
    have hcongrPen : P.blockPen gF w sw_g = P.blockPen gF wBlk sw_g := P.blockPen_congr gF hcw
    have hcongrCorr : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - w j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
    have hcongrRho : rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - wBlk j)) :=
      rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
    have hQuad :
        ((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
        P.blockPen gF βstar (sStar gF) -
        (((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
         P.blockPen gF w sw_g) ≥
        ((0 : Rat) / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) -
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
      have hdiffC : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - w j)) := by
        unfold rangeSum; rw [← finSum_sub]
        refine finSum_congr fun j => by split <;> grind
      rw [hcongrPen, hcongrRho]; grind
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip (by decide : (0 : Rat) ≤ 0)
      hOutG hβgDist hQuad
    have hinvNN : 0 ≤ 1 / (2 * R.ρMin) :=
      rat_div_nonneg (by decide) (by have := R.hρMinPos; grind)
    have hDnn : 0 ≤ D_cyc + 2 * Δ2 := by
      have := normSq_nonneg (vecSub βFinal β0); have := normSq_nonneg (vecSub βFinal w); grind
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.M_w))
    have h2 := Rat.mul_nonneg h1 hDnn
    have h3 : 0 ≤ 4 * ratSq R.L_max *
        (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w)) := by
      have ha : 0 ≤ P.blockNormSq gF (vecSub β' β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      have hb : 0 ≤ P.blockNormSq gF (vecSub βFinal w) :=
        rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (ratSq_nonneg R.L_max)) (by grind)
    have h0sq : ratSq (0 : Rat) = 0 := by unfold ratSq; grind
    rw [h0sq] at hsub
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind :
      4 * sz * ratSq R.L_corr * (D_cyc + 2 * Δ2) + 0 ≤
      4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
        4 * ratSq R.L_max * (P.blockNormSq gF (vecSub β' β) +
          2 * P.blockNormSq gF (vecSub βFinal w))) hinvNN
    dsimp only [D_cyc, Δ2, sz] at hsub hmul ⊢; grind

/-- Main-path (`0 < Lg ≤ R.L_max`, `0 < gw`) pure assembly taking an opaque exact rational
bisection bracket `(aEx, bEx)`: proves `∀ c ∈ gF, |nbVec c| ≤ R.M_β` BEFORE Loop 2 AND delivers
every postcondition of `Tier2GroupStepOk`! -/
public theorem sgl_main_assemble_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) (hkind : P.gKind gF = .groupSgl)
    {Lg aEx bEx : Rat} (hLgNN : 0 ≤ Lg)
    (hLgGe : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ Lg)
    (hLgLe : Lg ≤ R.L_max)
    {β : RVec P.p} {s : Fin P.effNg → Rat}
    (hHead : Tier2Headroom R (P.g1 gF - P.g0 gF) 1 β s)
    (ha0 : 0 ≤ aEx) (hab : aEx < bEx) (hdiff : bEx - aEx = R.T0_sgl / pow2Nat 100)
    (hbOk : P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx)
    (haOk : 0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx)
    {nbVec : RVec P.p}
    (hnbBox : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      loSat (P.lo c) (nbVec c) ∧ hiSat (P.hi c) (nbVec c))
    (hnbErr : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (nbVec c - P.sglProxCoord gF Lg β c bEx).abs ≤ R.ε_sgl) :
    let wBlk : RVec P.p := P.setBlock gF β (fun j => P.sglProxCoord gF Lg β j bEx)
    let β' : RVec P.p := P.setBlock gF β nbVec
    let s' : Fin P.effNg → Rat := fun g' =>
      if g' = gF then bEx + P.blockL1 gF (vecSub β' wBlk) else s g'
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF → (nbVec c).abs ≤ R.M_β) ∧
    P.BoxFeas β' ∧ P.NormBounds β' s' ∧
    (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
    (0 ≤ bEx ∧ P.blockNormSq gF wBlk ≤ ratSq bEx) ∧
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
      (β' c - wBlk c).abs ≤ R.ε_blk) ∧
    (P.gKind gF = .groupSgl →
      s' gF - bEx ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (β' j - wBlk j).abs)) ∧
    P.unifiedObj β' s' ≤
      P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
    P.blockNormSq gF (vecSub β' β) ≤
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
      (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
    ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
      (∀ c : Fin P.p, c.val < P.g0 gF → β c = βFinal c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → β c = β0 c) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        βFinal c = β' c ∧ w c = wBlk c) →
      P.BoxFeas βstar → P.NormBounds βstar sStar →
      let D_cyc := normSq (vecSub βFinal β0)
      let Δ2 := normSq (vecSub βFinal w)
      let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
      P.blockPen gF βstar (sStar gF) - P.blockPen gF w bEx -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
        -(1 / (2 * R.ρMin)) *
          (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
           4 * ratSq R.L_max *
             (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
          2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
  intro wBlk β' s'
  have hbPos : 0 < bEx := by grind
  have hApos : ∀ j : Fin P.p, 0 < Lg + P.rho j := fun j => by
    have := R.hrhoLo j; have := R.hρMinPos; grind
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hwNormEq : P.blockNormSq gF wBlk = P.sglProxNormSq gF Lg β bEx :=
    rangeSum_congr fun j h0 h1 => by dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [h0, h1]
  have hwNormLe : P.blockNormSq gF wBlk ≤ ratSq bEx := hwNormEq.symm ▸ hbOk
  let sw : Fin P.effNg → Rat := fun g' => if g' = gF then bEx else s g'
  have hdisj : ∀ (g' : Fin P.effNg) (k : Fin P.p), g' ≠ gF →
      P.g0 g' ≤ k.val → k.val < P.g1 g' → ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) := by
    intro g' k hgg hk0 hk1 hr
    have hle : ∀ u v : Fin (P.effNg + 1), u.val ≤ v.val → P.gPtr u ≤ P.gPtr v :=
      fun _ _ hab => fin_mono_of_adj P.gPtr (fun r => Nat.le_of_lt (P.hgPtrMono r)) hab
    have hne : g'.val ≠ gF.val := fun hv => hgg (Fin.ext hv)
    unfold UnifiedProb.g0 at hk0 hr; unfold UnifiedProb.g1 at hk1 hr
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hle g'.succ gF.castSucc (by simp; omega); omega
    · have := hle gF.succ g'.castSucc (by simp; omega); omega
  have hwNormB : P.NormBounds wBlk sw := fun g' => by
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [sw]; simp only [↓reduceIte]; exact ⟨Rat.le_of_lt hbPos, hwNormLe⟩
    · dsimp only [sw]; simp only [hgg, ↓reduceIte]
      have hc : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [hdisj g' k hgg hk0 hk1]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (wBlk j)) ≤ ratSq (s g')
      rw [hc]; exact hHead.2.1 g'
  have hβ'NormB : P.NormBounds β' s' := fun g' => by
    by_cases hgg : g' = gF
    · subst hgg; dsimp only [s']; simp only [↓reduceIte]
      have hL1nn : 0 ≤ P.blockL1 g' (vecSub β' wBlk) :=
        rangeSum_nonneg fun j _ _ => rat_abs_nonneg _
      refine ⟨by grind, ?_⟩
      exact rat_minkowski_rangeSum hg01 hg1p (Rat.le_of_lt hbPos) hL1nn hwNormLe
        (P.blockNormSq_le_blockL1_sq g' (vecSub β' wBlk))
        fun j _ _ => by
          have htri := rat_abs_add_le (wBlk j) (β' j - wBlk j)
          rw [show wBlk j + (β' j - wBlk j) = β' j by grind] at htri; exact htri
    · dsimp only [s']; simp only [hgg, ↓reduceIte]
      have hc : rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) =
          rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β j)) :=
        rangeSum_congr fun k hk0 hk1 => by
          dsimp only [β']; unfold UnifiedProb.setBlock; simp [hdisj g' k hgg hk0 hk1]
      change 0 ≤ s g' ∧ rangeSum (P.g0 g') (P.g1 g') (fun j => ratSq (β' j)) ≤ ratSq (s g')
      rw [hc]; exact hHead.2.1 g'
  have hBox' : P.BoxFeas β' := fun c => by
    dsimp only [β']; unfold UnifiedProb.setBlock
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact hnbBox c hr.1 hr.2
    · simp only [hr, ↓reduceIte]; exact hHead.1 c
  have hVirtLe : 2 * P.gWeight gF * (bEx - aEx) ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    rw [hdiff]
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (R.hgwHi gF) (by decide : (0 : Rat) ≤ 2))
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hwDesc : P.unifiedObj β s - P.unifiedObj wBlk sw ≥
      (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) - 2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have hexp := P.unifiedObj_sub_expansion wBlk β sw s
    have hmaj := P.sgl_majorization_quad gF hLgGe (γ := wBlk) (β := β)
      (fun j hnot => by dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [hnot])
    have hsum1 : finSum (fun g' : Fin P.effNg =>
          P.blockPen g' wBlk (sw g') - P.blockPen g' β (s g') -
            rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j))) =
        P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) := by
      have hc : finSum (fun g' : Fin P.effNg =>
            P.blockPen g' wBlk (sw g') - P.blockPen g' β (s g') -
              rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j))) =
          finSum (fun g' : Fin P.effNg =>
            if g' = gF then P.blockPen gF wBlk bEx - P.blockPen gF β (s gF) -
              rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) else 0) :=
        finSum_congr fun g' => by
          by_cases hgg : g' = gF
          · subst hgg; dsimp only [sw]; simp
          · simp only [hgg, ↓reduceIte]
            have heq : ∀ k : Fin P.p, P.g0 g' ≤ k.val → k.val < P.g1 g' → wBlk k = β k :=
              fun k hk0 hk1 => by
                dsimp only [wBlk]; unfold UnifiedProb.setBlock; simp [hdisj g' k hgg hk0 hk1]
            rw [P.blockPen_congr g' heq]; dsimp only [sw]; simp only [hgg, ↓reduceIte]
            have hc0 : rangeSum (P.g0 g') (P.g1 g') (fun j => P.corr β j * (wBlk j - β j)) = 0 := by
              unfold rangeSum
              rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
                by_cases hr : P.g0 g' ≤ k.val ∧ k.val < P.g1 g'
                · simp only [hr, heq k hr.1 hr.2]; grind
                · simp [hr]), finSum_zero]
            rw [hc0]; grind
      rw [hc, finSum_ite_eq]
    have hqEx :
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - β j)) +
        P.blockPen gF β (s gF) -
        ((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) +
         P.blockPen gF wBlk bEx) ≥
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - wBlk j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) -
        2 * P.gWeight gF * (bEx - aEx) :=
      P.sgl_virtual_target_quadratic_excess gF hkind hLgNN hApos ha0 hab β hbOk haOk
        hHead.1 (hHead.2.1 gF).1 (hHead.2.1 gF).2
    have h0sub : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - β j)) = 0 := by
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
        · simp only [hr, and_self, ↓reduceIte]; unfold ratSq; grind
        · simp [hr]), finSum_zero]
    have h0corr : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (β j - β j)) = 0 := by
      unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by split <;> grind), finSum_zero]
    have hLgNN2 : 0 ≤ (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (β j - wBlk j)) :=
      Rat.mul_nonneg (rat_div_nonneg hLgNN (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    have hρSum : (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (β j - wBlk j)) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum; rw [← finSum_mul_left]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        rw [show ratSq (wBlk j - β j) = ratSq (β j - wBlk j) by unfold ratSq; grind]
        exact Rat.mul_le_mul_of_nonneg_right
          (rat_div_le_div_of_nonneg_right (R.hrhoLo j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      · simp only [hr, ↓reduceIte]; grind
    have hmaj2 := Rat.mul_le_mul_of_nonneg_left hmaj
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
    rw [hsum1] at hexp
    rw [h0sub, h0corr] at hqEx
    have hbnEq : P.blockNormSq gF (vecSub wBlk β) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) := rfl
    rw [hbnEq] at hmaj2 hρSum ⊢
    have hhalf : (1 / 2) * (Lg * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j))) =
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) := by grind
    grind
  have hwBd : ∀ c : Fin P.p, (wBlk c).abs ≤ R.M_β := by
    have hnn : 0 ≤ (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    have hEstep := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)) R.E_step_blk_nonneg
    have hwObjBd : P.unifiedObj wBlk sw ≤ (R.ρMin / 2) * ratSq R.M_β := by
      have h1 := hHead.2.2
      have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [hcast1] at h1; grind
    exact P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ hwNormB hwObjBd
  have hlip := P.sgl_block_obj_lipschitz_excess gF R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw
    R.ε_blk_nonneg R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) (Rat.le_trans hLgGe hLgLe)
    (γ := β') (w := wBlk) (sγ := s') (sw := sw)
    (fun j hnot => by dsimp only [β', wBlk]; unfold UnifiedProb.setBlock; simp [hnot])
    (fun g' hne => by dsimp only [s', sw]; simp [hne])
    hwBd
    (fun j => by
      dsimp only [β', wBlk]; unfold UnifiedProb.setBlock
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]; exact hnbErr j hr.1 hr.2
      · simp only [hr, ↓reduceIte, show β j - β j = 0 by grind,
          rat_abs_of_nn (a := (0 : Rat)) (by decide)]
        exact R.ε_blk_nonneg)
    (fun _ => by dsimp only [s', sw]; simp only [↓reduceIte]; grind)
  have hlip' : P.unifiedObj β' s' - P.unifiedObj wBlk sw ≤
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk := by
    unfold Tier2BlockRegime.E_step_blk Tier2BlockRegime.G_1 Tier2BlockRegime.M_r; grind
  have hObj'Le : P.unifiedObj β' s' ≤
      P.unifiedObj β s + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
      2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
    have hnn : 0 ≤ (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) :=
      Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt R.hρMinPos) (by decide : (0 : Rat) < 2))
        (rangeSum_nonneg fun j _ _ => ratSq_nonneg _)
    grind
  have hβ'Bd : ∀ c : Fin P.p, (β' c).abs ≤ R.M_β :=
    P.abs_le_of_unifiedObj_le R.hρMinPos R.hrhoLo R.hMβ hβ'NormB
      (by have h1 := hHead.2.2; have hcast1 : ((1 : Nat) : Rat) = 1 := rfl
          rw [hcast1] at h1; grind)
  refine ⟨fun c h0 h1 => by
      have h := hβ'Bd c; dsimp only [β'] at h; unfold UnifiedProb.setBlock at h
      simp only [h0, h1, and_self, ↓reduceIte] at h; exact h,
    hBox', hβ'NormB, fun g' hne => by dsimp only [s']; simp [hne],
    ⟨Rat.le_of_lt hbPos, hwNormLe⟩,
    fun c h0 h1 => by
      refine ⟨hwBd c, ?_, ?_, ?_⟩
      · dsimp only [wBlk]; unfold UnifiedProb.setBlock UnifiedProb.sglProxCoord
        simp only [h0, h1, and_self, ↓reduceIte]; exact (optClamp_sat (P.hbox c) _).1
      · dsimp only [wBlk]; unfold UnifiedProb.setBlock UnifiedProb.sglProxCoord
        simp only [h0, h1, and_self, ↓reduceIte]; exact (optClamp_sat (P.hbox c) _).2
      · dsimp only [β', wBlk]; unfold UnifiedProb.setBlock; simp only [h0, h1, and_self, ↓reduceIte]
        exact hnbErr c h0 h1,
    fun _ => by dsimp only [s']; simp only [↓reduceIte]; unfold UnifiedProb.blockL1 vecSub; grind,
    hObj'Le, ?_, ?_⟩
  · have htri : P.blockNormSq gF (vecSub β' β) ≤
        2 * P.blockNormSq gF (vecSub β' wBlk) + 2 * P.blockNormSq gF (vecSub wBlk β) := by
      unfold UnifiedProb.blockNormSq vecSub rangeSum
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
      refine finSum_le fun j => ?_
      by_cases hr : P.g0 gF ≤ j.val ∧ j.val < P.g1 gF
      · simp only [hr, and_self, ↓reduceIte]
        have h := rat_sq_add_le_two_mul (β' j - wBlk j) (wBlk j - β j)
        rwa [show β' j - wBlk j + (wBlk j - β j) = β' j - β j by grind] at h
      · simp only [hr, ↓reduceIte]; grind
    have hbwSq : P.blockNormSq gF (vecSub β' wBlk) ≤
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ratSq R.ε_blk := by
      unfold UnifiedProb.blockNormSq vecSub; rw [← P.rangeSum_const_eq_size gF]
      refine rangeSum_le fun j h0 h1 => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_of_nn R.ε_blk_nonneg]; dsimp only [β', wBlk]; unfold UnifiedProb.setBlock
      simp only [h0, h1, and_self, ↓reduceIte]; exact hnbErr j h0 h1
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (show (R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β) ≤
        P.unifiedObj β s - P.unifiedObj wBlk sw + 2 * R.M_w * (R.T0_sgl / pow2Nat 100) by grind)
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    have hL : (4 / R.ρMin) * ((R.ρMin / 2) * P.blockNormSq gF (vecSub wBlk β)) =
        2 * P.blockNormSq gF (vecSub wBlk β) := by
      have : R.ρMin ≠ 0 := by have := R.hρMinPos; grind
      grind
    rw [hL] at hmul
    have h4L := Rat.mul_le_mul_of_nonneg_left hlip'
      (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos)
    grind
  · intro β0 βFinal w βstar sStar hPre hPost hMatch hstarBox hsStar D_cyc Δ2 sz
    have hβgDist : normSq (vecSub βFinal β) ≤ D_cyc := by
      dsimp only [D_cyc]; unfold normSq vecSub; refine finSum_le fun c => ?_
      by_cases hlt : c.val < P.g0 gF
      · rw [hPre c hlt, show βFinal c - βFinal c = 0 by grind,
          show ratSq (0 : Rat) = 0 by unfold ratSq; grind]
        exact ratSq_nonneg _
      · rw [hPost c (by omega)]; exact Rat.le_refl
    have hOutG : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → β' j = βFinal j :=
      fun j h0 h1 => (hMatch j h0 h1).1.symm
    have hqStar := P.sgl_virtual_target_quadratic_excess gF hkind hLgNN hApos ha0 hab β hbOk haOk
      hstarBox (hsStar gF).1 (hsStar gF).2
    have hcw : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → w j = wBlk j :=
      fun j h0 h1 => (hMatch j h0 h1).2
    have hQuad :
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - β j)) -
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (βstar j - β j)) +
        P.blockPen gF βstar (sStar gF) -
        ((Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) -
         rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) +
         P.blockPen gF w bEx) ≥
        (Lg / 2) * rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) +
        rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) -
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
      have hc1 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (wBlk j - β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc2 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (w j - β j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr β j * (wBlk j - β j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc3 : P.blockPen gF w bEx = P.blockPen gF wBlk bEx := P.blockPen_congr gF hcw
      have hc4 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - w j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => ratSq (βstar j - wBlk j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      have hc5 : rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - w j)) =
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => (P.rho j / 2) * ratSq (βstar j - wBlk j)) :=
        rangeSum_congr fun j h0 h1 => by rw [hcw j h0 h1]
      rw [hc1, hc2, hc3, hc4, hc5]; dsimp only [wBlk] at hqStar hVirtLe ⊢; grind
    have hsub := P.sgl_block_subgrad_lower gF R.hρMinPos R.hrhoLo R.hLip hLgNN
      hOutG hβgDist hQuad
    have hLgSqLe : ratSq Lg ≤ ratSq R.L_max :=
      rat_sq_le_sq_of_abs_le
        (by rw [rat_abs_of_nn hLgNN, rat_abs_of_nn (Rat.le_of_lt R.hLmaxPos)]; exact hLgLe)
    have hinvNN : 0 ≤ 1 / (2 * R.ρMin) :=
      rat_div_nonneg (by decide) (by have := R.hρMinPos; grind)
    have hDnn : 0 ≤ D_cyc + 2 * Δ2 := by
      have := normSq_nonneg (vecSub βFinal β0); have := normSq_nonneg (vecSub βFinal w); grind
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (Rat.natCast_nonneg (a := P.g1 gF - P.g0 gF)))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (ratSq_nonneg R.M_w))
    have h2 := Rat.mul_nonneg h1 hDnn
    have h3 : 4 * ratSq Lg *
          (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w)) ≤
        4 * ratSq R.L_max *
          (P.blockNormSq gF (vecSub β' β) + 2 * P.blockNormSq gF (vecSub βFinal w)) := by
      have ha : 0 ≤ P.blockNormSq gF (vecSub β' β) := rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      have hb : 0 ≤ P.blockNormSq gF (vecSub βFinal w) :=
        rangeSum_nonneg fun j _ _ => ratSq_nonneg _
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left hLgSqLe (by decide : (0 : Rat) ≤ 4)) (by grind)
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind :
      4 * sz * ratSq R.L_corr * (D_cyc + 2 * Δ2) +
        4 * ratSq Lg * (P.blockNormSq gF (vecSub β' β) +
          2 * P.blockNormSq gF (vecSub βFinal w)) ≤
      4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
        4 * ratSq R.L_max * (P.blockNormSq gF (vecSub β' β) +
          2 * P.blockNormSq gF (vecSub βFinal w))) hinvNN
    dsimp only [D_cyc, Δ2, sz] at hsub hmul ⊢; grind

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble
