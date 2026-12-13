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
    · exfalso; have := (fcmpLeaf_eq_rat_gt hcF hlpF).mp h; grind
    · exact Bool.eq_false_iff.mpr h
  have hlnNegF : f64IsFinite (lnJ ^^^ ivSignMask) = true := by
    rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
  have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by
    by_cases h : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_lt hcF hlnNegF).mp h
      rw [ivSignMask, f64ValRat_neg] at h1; grind
    · exact Bool.eq_false_iff.mpr h
  have h0lo : fcmpLeaf .lt .d 0#64 loJ = false := by
    by_cases h : fcmpLeaf .lt .d 0#64 loJ = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_lt f64IsFinite_zero hloF).mp h
      rw [f64ValRat_zero] at h1; grind
    · exact Bool.eq_false_iff.mpr h
  have h0hi : fcmpLeaf .gt .d 0#64 hiJ = false := by
    by_cases h : fcmpLeaf .gt .d 0#64 hiJ = true
    · exfalso; have h1 := (fcmpLeaf_eq_rat_gt f64IsFinite_zero hhiF).mp h
      rw [f64ValRat_zero] at h1; grind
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
  have hDist := unifiedObj_strong_convex_dist_sq_rat P hρMin T2.R.hrhoLo hBox hs
    T2.hsc.2.1 T2.hsc.2.2.1 T2.hsc.2.2.2.1
  have h1 := rat_div_le_div_of_nonneg_right hDist (by grind : 0 < T2.R.ρMin / 2)
  have he1 : (T2.R.ρMin / 2) * normSq (vecSub β T2.βstar) / (T2.R.ρMin / 2) =
    normSq (vecSub β T2.βstar) := by grind
  have he2 : (P.unifiedObj β s - P.unifiedObj T2.βstar T2.sStar) / (T2.R.ρMin / 2) =
      (2 / T2.R.ρMin) * (P.unifiedObj β s - P.unifiedObj T2.βstar T2.sStar) := by grind
  rw [he1, he2] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left hObj (rat_div_nonneg (by decide : (0 : Rat) ≤ 2) hρMin)
  unfold Tier2DualGapRegime.ε_ident at h2
  have h3 : (2 / T2.R.ρMin) *
    ((T2.R.ρMin / 4) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident)))) =
      (1 / 2) * min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by grind
  have hmnNN : 0 ≤ min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) := by
    change 0 ≤ if ratSq (T2.δ_sc / 2) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) then
      ratSq (T2.δ_sc / 2) else ratSq (T2.δ_sc / (4 * T2.L_ident))
    split <;> exact ratSq_nonneg _
  rw [h3] at h2; grind

private theorem t2_L_ident_pos {P : UnifiedProb} (T2 : Tier2DualGapRegime P) : 0 < T2.L_ident := by
  unfold Tier2DualGapRegime.L_ident
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have h1 := Rat.le_of_lt T2.R.hLmaxPos
  have h2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
    P.p))) (ratSq_nonneg T2.R.M_X)
  have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
  have hm := Rat.mul_le_mul_of_nonneg_right hp1 (by
    grind : 0 ≤ T2.R.L_max +
    (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
  grind

private theorem t2_corr_diff_sq_le {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (β : RVec P.p) (j : Fin P.p) :
    ratSq (P.corr β j - P.corr T2.βstar j) ≤
      ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
        normSq (vecSub β T2.βstar)) := by
  have hlin : P.corr β j - P.corr T2.βstar j =
    dot (P.col j) (vecSub (P.res β) (P.res T2.βstar)) := by
    unfold UnifiedProb.corr dot vecSub; rw [← finSum_sub]; exact finSum_congr fun i => by grind
  have hcs := cauchy_schwarz_sq (P.col j) (vecSub (P.res β) (P.res T2.βstar)); rw [← hlin] at hcs
  have hcol : normSq (P.col j) ≤ (P.n : Rat) * ratSq T2.R.M_X := by
    unfold normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn T2.R.hMX];
      exact T2.R.hX i j)
  have hresLip : normSq (vecSub (P.res β) (P.res T2.βstar)) ≤
      (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar) := by
    unfold normSq vecSub UnifiedProb.res UnifiedProb.matVec
    have h1 : finSum (fun i : Fin P.n => ratSq ((P.y i - finSum (fun k => P.X i k * β k)) -
        (P.y i - finSum (fun k => P.X i k * T2.βstar k)))) ≤
        finSum (fun _ : Fin P.n => (P.p : Rat) * ratSq T2.R.M_X * normSq (vecSub β T2.βstar)) := by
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
  exact Rat.le_trans hcs (rat_mul_le_mul_nn (normSq_nonneg _) (normSq_nonneg _) hcol hresLip)

private theorem t2_δc_lam_le_ident {P : UnifiedProb} (T2 : Tier2DualGapRegime P) :
    T2.R.δ_c + T2.R.δ_lam_elit ≤ T2.E_ident_fp := by
  unfold Tier2DualGapRegime.E_ident_fp
  have h1 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.δ_z_nonneg
  have h2 : 0 ≤ (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
      T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
    refine Rat.mul_nonneg Rat.natCast_nonneg ?_
    have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1; have := T2.R.M_g_nonneg; have := T2.R.M_z_nonneg
    have := (t2_pow2_bounds T2).2.2.2.2.2.2.1; have := T2.R.hMlam
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
      (by
        grind : 0 ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v + T2.R.M_lam +
        (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1)
    have := eta64_pos; grind
  have h3 : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (by
      have := T2.R.hMw;
      grind : 0 ≤ T2.R.M_w + 1)
    have := eta64_pos; grind
  grind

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
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hβNear hmin
  have hloFin : f64IsFinite loJ = true ∧ f64ValRat loJ = T2.loVal jF := by
    rw [T2.hlo jF] at hloD; unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loJ = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD; split at hloD <;> cases hloD
  have hhiFin : f64IsFinite hiJ = true ∧ f64ValRat hiJ = T2.hiVal jF := by
    rw [T2.hhi jF] at hhiD; unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiJ = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD; split at hhiD <;> cases hhiD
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
    · exfalso; rw [hZero, show (0 : Rat).abs = 0 by decide] at hAct; grind
    · exact ⟨h1, h2⟩
  -- Bound each of the 3 Lipschitz deviations by `δ_sc / 8`:
  have hDev1 : (P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc / 8 := by
    have h1 := t2_corr_diff_sq_le T2 β jF
    have hnp : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hnX : (P.n : Rat) * ratSq T2.R.M_X ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.n)) (ratSq_nonneg T2.R.M_X)); grind
    have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (ratSq_nonneg _)),
          rat_abs_of_nn (by grind)]; exact hnp)
    have hcoeff : ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤
      ratSq (T2.L_ident / 2) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hnX
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X))
      change ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) at hsq
      exact Rat.le_trans hm hsq
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    have hmul :=
      rat_mul_le_mul_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)))
        (normSq_nonneg _) hcoeff hNear2
    have hdist : ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
      normSq (vecSub β T2.βstar)) =
        (((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)) *
          normSq (vecSub β T2.βstar) := by grind
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by rw [rat_abs_sq]; grind only)
  have hDev2 : (P.colSq jF * β jF).abs ≤ T2.δ_sc / 8 := by
    have hcolLe : P.colSq jF ≤ T2.R.L_max := by
      have h1 : P.colSq jF ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX];
          exact T2.R.hX i jF)
      have h2 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.n)) (ratSq_nonneg T2.R.M_X))
      have h3 := T2.R.hLmaxGe
      have := Rat.natCast_nonneg (a := P.p);
        have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      grind
    have hLmaxLe : T2.R.L_max ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hβjSq : ratSq (β jF) ≤ normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub; rw [← finSum_ite_eq jF (ratSq (β jF))]
      exact finSum_le fun k => by
        split
        · rename_i hc; subst hc; rw [hZero, show β k - 0 = β k by grind]; exact Rat.le_refl
        · exact ratSq_nonneg _
    have hβjAbs : (β jF).abs ≤ T2.δ_sc / (4 * T2.L_ident) :=
      rat_le_of_sq_le (rat_abs_nonneg _) (rat_div_nonneg (Rat.le_of_lt hδPos) (by grind))
        (by rw [rat_abs_sq]; exact Rat.le_trans hβjSq hNear2)
    unfold UnifiedProb.colSq; rw [rat_abs_mul, rat_abs_of_nn (normSq_nonneg _)]
    have hm :=
      rat_mul_le_mul_nn (normSq_nonneg _) (rat_abs_nonneg _) (Rat.le_trans hcolLe hLmaxLe) hβjAbs
    have hcan : (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
      have : T2.L_ident ≠ 0 := by grind
      grind
    grind
  have hDev3 : (P.gWeight gF * P.elitistOtherL1 gF β jF -
      P.gWeight gF * rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        (T2.βstar k).abs)).abs ≤ T2.δ_sc / 8 := by
    have hothEq : P.elitistOtherL1 gF T2.βstar jF = rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      (T2.βstar k).abs) := by
      unfold UnifiedProb.elitistOtherL1; refine rangeSum_congr fun k _ _ => ?_
      split
      · rename_i hc; subst hc; rw [hZero, show (0 : Rat).abs = 0 by decide]
      · rfl
    rw [← hothEq,
      show P.gWeight gF * P.elitistOtherL1 gF β jF -
      P.gWeight gF * P.elitistOtherL1 gF T2.βstar jF =
        P.gWeight gF * (P.elitistOtherL1 gF β jF - P.elitistOtherL1 gF T2.βstar jF) by grind,
      rat_abs_mul, rat_abs_of_nn (Rat.le_of_lt hgwPos)]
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
        · simp only [hk, ↓reduceIte, show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind];
            exact rat_abs_nonneg _
        · simp only [hk, ↓reduceIte]
          have hA := rat_abs_add_le (β k - T2.βstar k) (T2.βstar k)
          have hB := rat_abs_add_le (T2.βstar k - β k) (β k)
          rw [show (β k - T2.βstar k) + T2.βstar k = β k by grind] at hA
          rw [show (T2.βstar k - β k) + β k = T2.βstar k by grind,
            show T2.βstar k - β k = -(β k - T2.βstar k) by grind, rat_abs_neg] at hB
          rw [rat_abs_le_iff]; grind
      · simp only [hr, ↓reduceIte, show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind];
          exact rat_abs_nonneg _
    have hcs := cauchy_schwarz_sq (fun _ : Fin P.p => (1 : Rat)) (fun k => (β k - T2.βstar k).abs)
    have hd : dot (fun _ : Fin P.p => (1 : Rat)) (fun k =>
      (β k - T2.βstar k).abs) = finSum (fun k => (β k - T2.βstar k).abs) := by
      unfold dot; exact finSum_congr fun k => by grind
    have hones : normSq (fun _ : Fin P.p => (1 : Rat)) = (P.p : Rat) := by
      unfold normSq; rw [finSum_congr (g := fun _ => (1 : Rat)) (fun _ => by
        unfold ratSq;
        grind), finSum_const]; grind
    have hns : normSq (fun k : Fin P.p => (β k - T2.βstar k).abs) = normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub; exact finSum_congr fun k => rat_abs_sq _
    rw [hd, hones, hns] at hcs
    have hgwP : P.gWeight gF * (P.p : Rat) ≤ T2.L_ident / 2 := by
      have h1 := T2.R.hgwHi gF; unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm1 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.natCast_nonneg (a := P.p))
      have hm2 := Rat.mul_le_mul_of_nonneg_right hp1 (by
        have :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw; grind :
        0 ≤ T2.R.L_max + (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind
    have hsqA : ratSq (P.elitistOtherL1 gF β jF - P.elitistOtherL1 gF T2.βstar jF) ≤
      (P.p : Rat) * normSq (vecSub β T2.βstar) :=
      Rat.le_trans (rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (finSum_nonneg fun _ =>
        rat_abs_nonneg _)]; exact hL1)) hcs
    have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
      unfold ratSq; have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p));
        grind
    have hgw2p : ratSq (P.gWeight gF) * (P.p : Rat) ≤ ratSq (T2.L_ident / 2) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hpSq (ratSq_nonneg (P.gWeight gF))
      have h2 : ratSq (P.gWeight gF * (P.p : Rat)) ≤ ratSq (T2.L_ident / 2) :=
        rat_sq_le_sq_of_abs_le
          (by
          rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.le_of_lt hgwPos) Rat.natCast_nonneg),
          rat_abs_of_nn (by grind)]; exact hgwP)
      unfold ratSq at h1 h2 ⊢; grind
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    have hsqFinal : ratSq (P.gWeight gF * (P.elitistOtherL1 gF β jF -
      P.elitistOtherL1 gF T2.βstar jF).abs) ≤ ratSq (T2.δ_sc / 8) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hsqA (ratSq_nonneg (P.gWeight gF))
      have h2 :=
        rat_mul_le_mul_nn (Rat.mul_nonneg (ratSq_nonneg _) Rat.natCast_nonneg) (normSq_nonneg _)
        hgw2p hNear2
      have heq : ratSq (P.gWeight gF * (P.elitistOtherL1 gF β jF -
        P.elitistOtherL1 gF T2.βstar jF).abs) =
          ratSq (P.gWeight gF) * ratSq (P.elitistOtherL1 gF β jF -
            P.elitistOtherL1 gF T2.βstar jF) := by
        have := rat_abs_sq (P.elitistOtherL1 gF β jF - P.elitistOtherL1 gF T2.βstar jF);
          unfold ratSq at this ⊢; grind
      rw [heq]; grind
    exact rat_le_of_sq_le (Rat.mul_nonneg (Rat.le_of_lt hgwPos) (rat_abs_nonneg _)) (by grind)
      hsqFinal
  have hfp := t2_δc_lam_le_ident T2
  rw [rat_abs_le_iff] at hcErr hlpErr hlnErr hDev1 hDev2 hDev3
  exact vsolvScalarProxStep_eq_zero hcF hlpF hlnF hloFin.1 hhiFin.1 hlo0 hhi0 (by grind only)
    (by grind only)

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
  have hδPos := T2.hsc.1; have hLPos := t2_L_ident_pos T2
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hj0 : P.g0 gF ≤ jF.val := by omega
  have hj1 : jF.val < P.g1 gF := by omega
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · grind
    · exact ⟨h1, h2⟩
  have hZero : T2.βstar jF = 0 := by
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (T2.βstar k)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; grind
    have hle : ratSq (T2.βstar jF) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (T2.βstar k)) := by
      unfold rangeSum; rw [← finSum_ite_eq jF (ratSq (T2.βstar jF))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hj0, hj1, and_self, ↓reduceIte]
          exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have h0 : ratSq (T2.βstar jF) = 0 := by have := ratSq_nonneg (T2.βstar jF); grind
    unfold ratSq at h0; by_cases hne : T2.βstar jF = 0; exact hne
    exfalso; have := rat_mul_pos (show 0 < (T2.βstar jF).abs by rw [rat_abs_eq]; split <;> grind)
      (show 0 < (T2.βstar jF).abs by rw [rat_abs_eq]; split <;> grind)
    have := rat_abs_sq (T2.βstar jF); unfold ratSq at this; grind
  have hSoftJ : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)).abs ≤ P.gWeight gF -
    T2.δ_sc := by
    have hle : ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) := by
      unfold rangeSum;
        rw [← finSum_ite_eq jF
        (ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.corr T2.βstar jF)))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hj0, hj1, and_self, ↓reduceIte]
          exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by
      rw [rat_abs_sq];
      exact Rat.le_trans hle hSoftStar)
  have hloV : -(P.lamNeg jF + P.gWeight gF) + T2.δ_sc ≤ P.corr T2.βstar jF ∧
      P.corr T2.βstar jF ≤ (P.lamPos jF + P.gWeight gF) - T2.δ_sc := by
    unfold ratSoftAsym at hSoftJ; rw [rat_abs_le_iff] at hSoftJ
    have hlp0 := P.hlamPos jF; have hln0 := P.hlamNeg jF
    by_cases h1 : P.lamPos jF < P.corr T2.βstar jF
    · simp only [h1, ↓reduceIte] at hSoftJ; grind
    · by_cases h2 : P.corr T2.βstar jF < -P.lamNeg jF
      · simp only [h1, h2, ↓reduceIte] at hSoftJ; grind
      · grind
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hβNear hmin
  have hDev1 : (P.corr β jF - P.corr T2.βstar jF).abs ≤ T2.δ_sc / 8 := by
    have h1 := t2_corr_diff_sq_le T2 β jF
    have hnp : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hnX : (P.n : Rat) * ratSq T2.R.M_X ≤ (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.n)) (ratSq_nonneg T2.R.M_X)); grind
    have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (ratSq_nonneg _)),
          rat_abs_of_nn (by grind)]; exact hnp)
    have hcoeff : ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤
      ratSq (T2.L_ident / 2) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hnX
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X))
      change ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) *
        ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) at hsq
      exact Rat.le_trans hm hsq
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    have hmul :=
      rat_mul_le_mul_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))
      (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (ratSq_nonneg _)))
        (normSq_nonneg _) hcoeff hNear2
    have hdist : ((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X *
      normSq (vecSub β T2.βstar)) =
        (((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X)) *
          normSq (vecSub β T2.βstar) := by grind
    exact rat_le_of_sq_le (rat_abs_nonneg _) (by grind) (by rw [rat_abs_sq]; grind only)
  have hDev2 : (P.colSq jF * β jF).abs ≤ T2.δ_sc / 8 := by
    have hcolLe : P.colSq jF ≤ T2.R.L_max := by
      have h1 : P.colSq jF ≤ (P.n : Rat) * ratSq T2.R.M_X := by
        unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
        exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by
          rw [rat_abs_of_nn T2.R.hMX];
          exact T2.R.hX i jF)
      have h2 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.n)) (ratSq_nonneg T2.R.M_X))
      have := T2.R.hLmaxGe; have := Rat.natCast_nonneg (a := P.p)
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X); grind
    have hLmaxLe : T2.R.L_max ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hβjSq : ratSq (β jF) ≤ normSq (vecSub β T2.βstar) := by
      unfold normSq vecSub; rw [← finSum_ite_eq jF (ratSq (β jF))]
      exact finSum_le fun k => by
        split
        · rename_i hc; subst hc
          rw [hZero, show β k - 0 = β k by grind]; exact Rat.le_refl
        · exact ratSq_nonneg _
    have hβjAbs : (β jF).abs ≤ T2.δ_sc / (4 * T2.L_ident) :=
      rat_le_of_sq_le (rat_abs_nonneg _) (rat_div_nonneg (Rat.le_of_lt hδPos) (by grind))
        (by rw [rat_abs_sq]; exact Rat.le_trans hβjSq hNear2)
    unfold UnifiedProb.colSq; rw [rat_abs_mul, rat_abs_of_nn (normSq_nonneg _)]
    have hm :=
      rat_mul_le_mul_nn (normSq_nonneg _) (rat_abs_nonneg _) (Rat.le_trans hcolLe hLmaxLe) hβjAbs
    have hcan : (T2.L_ident / 2) * (T2.δ_sc / (4 * T2.L_ident)) = T2.δ_sc / 8 := by
      have : T2.L_ident ≠ 0 := by grind
      grind
    grind
  have hFpLe : T2.R.δ_c + u64 * (T2.R.M_lam + T2.R.M_w) + eta64 ≤ T2.E_ident_fp := by
    unfold Tier2DualGapRegime.E_ident_fp
    have h1 := T2.R.δ_lam_elit_nonneg;
      have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.δ_z_nonneg
    have h3 : u64 * T2.R.M_lam + eta64 ≤ (P.p : Rat) * (2 * T2.δ_w_v +
      16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
        T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64) := by
      have hMwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.1;
        have hδwv0 := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have hMg := T2.R.M_g_nonneg; have hMz := T2.R.M_z_nonneg; have hMlam := T2.R.hMlam
      have hpb := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
      have hIn : u64 * T2.R.M_lam + eta64 ≤ 2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z +
        T2.M_w_v +
          T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64 := by
        have :=
          Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
          grind : 0 ≤ T2.R.M_g + T2.R.M_z + T2.M_w_v +
          (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1)
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hMlam; have := eta64_pos; grind
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (Rat.add_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
        hMlam) (Rat.le_of_lt eta64_pos))
      have hm2 := Rat.mul_le_mul_of_nonneg_left hIn (Rat.natCast_nonneg (a := P.p))
      grind
    have h4 : u64 * T2.R.M_w ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
      have hm :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : (1 : Rat) ≤
        64 * ((P.p : Rat) + 1)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.hMw)
      have hm2 := Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)
      have := eta64_pos; grind
    grind
  have hloFin : f64IsFinite loJ = true ∧ f64ValRat loJ = T2.loVal jF := by
    rw [T2.hlo jF] at hloD; unfold decodeLoBound at hloD
    by_cases hf : f64IsFinite loJ = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hloD; exact ⟨hf, hloD⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hloD; split at hloD <;> cases hloD
  have hhiFin : f64IsFinite hiJ = true ∧ f64ValRat hiJ = T2.hiVal jF := by
    rw [T2.hhi jF] at hhiD; unfold decodeHiBound at hhiD
    by_cases hf : f64IsFinite hiJ = true
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hhiD; exact ⟨hf, hhiD⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hhiD; split at hhiD <;> cases hhiD
  have hlo0 : f64ValRat loJ ≤ 0 := by
    have h := (T2.hsc.2.1 jF).1; rw [T2.hlo jF, hZero] at h;
    rw [hloFin.2]; exact h
  have hhi0 : 0 ≤ f64ValRat hiJ := by
    have h := (T2.hsc.2.1 jF).2; rw [T2.hhi jF, hZero] at h;
    rw [hhiFin.2]; exact h
  rw [rat_abs_le_iff] at hcErr hlpErr hlnErr hDev1 hDev2
  refine ⟨vsolvScalarProxStep_eq_zero hcF hlpF hlnF hloFin.1 hhiFin.1 hlo0 hhi0 (by grind only)
    (by grind only),
    by grind only, by grind only, ?_⟩
  -- Singleton `rangeSum g0 g1 f = f jF` and `|soft(colSq * β + corr)| ≤ gw`:
  have hSing : rangeSum (P.g0 gF) (P.g1 gF) (fun j =>
    ratSq (ratSoftAsym (P.lamPos j) (P.lamNeg j) (P.colSq jF * β j + P.corr β j))) =
      ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF + P.corr β jF)) := by
    unfold rangeSum;
      rw [← finSum_ite_eq jF (ratSq (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF +
      P.corr β jF)))]
    refine finSum_congr fun k => ?_
    by_cases hk : k = jF
    · subst hk; simp only [hj0, hj1, and_self, ↓reduceIte]
    · have hne : k.val ≠ jF.val := fun h => hk (Fin.ext h)
      simp only [hk, show ¬(P.g0 gF ≤ k.val ∧ k.val < P.g1 gF) by omega, ↓reduceIte]
  rw [hSing]
  have hSoftNow : (ratSoftAsym (P.lamPos jF) (P.lamNeg jF) (P.colSq jF * β jF + P.corr β jF)).abs ≤
    P.gWeight gF := by
    unfold ratSoftAsym; rw [rat_abs_le_iff]
    by_cases h1 : P.lamPos jF < P.colSq jF * β jF + P.corr β jF
    · simp only [h1, ↓reduceIte]; grind
    · by_cases h2 : P.colSq jF * β jF + P.corr β jF < -P.lamNeg jF
      · simp only [h1, h2, ↓reduceIte]; grind
      · simp only [h1, h2, ↓reduceIte]; grind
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
  -- `f64ValRat sSq ≤ ratSq (gw - δ_sc / 4) ≤ ratSq (gw / (1 + 2*u64))` → `f64Sqrt sSq ≤ gw`!
  have hp20 : (P.p : Rat) ≤ pow2Z 20 := dim_le_pow2Z20_z P.hp.2
  have hgwMw : P.gWeight gF ≤ T2.R.M_w := T2.R.hgwHi gF
  have hgwHi : P.gWeight gF ≤ pow2Z 100 := Rat.le_trans hgwMw T2.R.hNoOverflow.2.2.2.2.2.1
  have hTailIdent : 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 ≤ T2.E_ident_fp := by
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
      have hB : 0 ≤ T2.R.δ_drift := by
        unfold Tier2BlockRegime.δ_drift;
          exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
      have hC : 0 ≤ T2.R.δ_diag := by
        unfold Tier2BlockRegime.δ_diag
        have := Rat.mul_nonneg (Rat.mul_nonneg (by
          have := u64_pos;
          grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
        have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
        have := eta64_pos; grind
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
        T2.R.δ_diag)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg; grind
    have h2 := T2.R.δ_lam_elit_nonneg;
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
  have hpuNN : 0 ≤ ((P.p : Rat) + 1) * u64 :=
    Rat.mul_nonneg (by
      have := Rat.natCast_nonneg (a := P.p);
      grind : 0 ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos)
  let B : Rat :=
    (1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (1 / 2) * T2.δ_sc) +
    (8 * eta64 + ((P.p : Rat) + 1) * u64)
  have hBnn : 0 ≤ B := by
    have :=
      Rat.mul_nonneg (by grind : 0 ≤ 1 + 8 * ((P.p : Rat) + 1) * u64) (by
      grind : 0 ≤ P.gWeight gF -
      (1 / 2) * T2.δ_sc)
    have := eta64_pos; dsimp only [B]; grind
  have h16pe : 16 * ((P.p : Rat) + 1) * eta64 ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
    have hp21 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
      have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have := pow2Z_add_one 20; grind
    have h16 : 16 * ((P.p : Rat) + 1) ≤ pow2Z 25 := by
      have := Rat.mul_le_mul_of_nonneg_left hp21 (by decide : (0 : Rat) ≤ 16)
      have h25 : (16 : Rat) * pow2Z 21 = pow2Z 25 := by
        rw [show (25 : Int) = ((4 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
      grind only
    have he1 := pow2Z_mul_le_z (by
      have := Rat.natCast_nonneg (a := P.p);
      grind) (Rat.le_of_lt eta64_pos) h16 eta64_le_pow2Z_z (by omega : (25 : Int) + (-1075) ≤ -1050)
    have hlo : pow2Z (-53) ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 := by
      have :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : (1 : Rat) ≤ (P.p : Rat) +
        1) (Rat.le_of_lt u64_pos)
      have := eta64_pos; unfold u64 at *; grind
    have hsq : ratSq (pow2Z (-53)) ≤ ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos (-53))),
        rat_abs_of_nn (by have := pow2Z_pos (-53); grind)]; exact hlo)
    unfold ratSq at hsq; rw [← pow2Z_add] at hsq
    exact Rat.le_trans he1 (Rat.le_trans (pow2Z_le_of_le (by omega)) hsq)
  have hsqLeB : f64ValRat sSq ≤ ratSq B := by
    have h1 : 1 + 16 * ((P.p : Rat) + 1) * u64 ≤ ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) := by
      have := ratSq_nonneg (8 * ((P.p : Rat) + 1) * u64); unfold ratSq at this ⊢; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hSSq (by grind : 0 ≤ 1 + 16 * ((P.p : Rat) + 1) * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (ratSq_nonneg (P.gWeight gF - (1 / 2) * T2.δ_sc))
    have hcross : 0 ≤ 2 * ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF -
      (1 / 2) * T2.δ_sc)) * (8 * eta64 + ((P.p : Rat) + 1) * u64) := by
      have hA :=
        Rat.mul_nonneg (by grind : 0 ≤ 1 + 8 * ((P.p : Rat) + 1) * u64) (by
        grind : 0 ≤
        P.gWeight gF - (1 / 2) * T2.δ_sc)
      have hB' : 0 ≤ 8 * eta64 + ((P.p : Rat) + 1) * u64 := by have := eta64_pos; grind
      have hAB := Rat.mul_nonneg hA hB'; grind
    have hsqProd : ratSq ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (1 / 2) * T2.δ_sc)) =
        ratSq (1 + 8 * ((P.p : Rat) + 1) * u64) * ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc) := by
          unfold ratSq; grind
    have hBexp : ratSq B = ratSq ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF -
      (1 / 2) * T2.δ_sc)) +
        2 * ((1 + 8 * ((P.p : Rat) + 1) * u64) * (P.gWeight gF - (1 / 2) * T2.δ_sc)) * (8 * eta64 +
          ((P.p : Rat) + 1) * u64) +
        ratSq (8 * eta64 + ((P.p : Rat) + 1) * u64) := by dsimp only [B]; unfold ratSq; grind
    rw [hBexp, hsqProd]; grind
  have hBLeGw : (1 + 5 * u64) * B + 8 * eta64 ≤ P.gWeight gF := by
    have hB1 : B ≤ (P.gWeight gF - (1 / 2) * T2.δ_sc) + 9 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w +
      1) + 8 * eta64 := by
      have hm :=
        Rat.mul_le_mul_of_nonneg_left (by
        grind : P.gWeight gF - (1 / 2) * T2.δ_sc ≤ T2.R.M_w +
        1) hpuNN
      have hm2 := Rat.mul_le_mul_of_nonneg_left (by
        have := T2.R.hMw;
        grind : (1 : Rat) ≤ T2.R.M_w + 1) hpuNN
      dsimp only [B]; grind
    have hpu1 : 16 * ((P.p : Rat) + 1) * u64 ≤ 1 / 4 := by
      have hp21 : (P.p : Rat) + 1 ≤ pow2Z 21 := by
        have h1 : (1 : Rat) ≤ pow2Z 20 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have := pow2Z_add_one 20; grind
      have h16 : 16 * ((P.p : Rat) + 1) ≤ pow2Z 25 := by
        have := Rat.mul_le_mul_of_nonneg_left hp21 (by decide : (0 : Rat) ≤ 16)
        have h25 : (16 : Rat) * pow2Z 21 = pow2Z 25 := by
          rw [show (25 : Int) = ((4 : Nat) : Int) + 21 by omega, pow2Z_add, pow2Z_nat_eq 4]; grind
        grind only
      have hm := pow2Z_mul_le_z (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos) h16 u64_le_pow2Z_z (by omega : (25 : Int) + (-53) ≤ -28)
      exact Rat.le_trans hm (by
        rw [show (1 : Rat) / 4 = pow2Z (-2) by
        rw [show (-2 : Int) =
        -((2 : Nat) : Int) by omega, pow2Z_neg_nat_eq 2 (by omega)]; grind];
        exact pow2Z_le_of_le (by omega))
    have hB2 : B ≤ 2 * (T2.R.M_w + 1) + 8 * eta64 := by
      have := Rat.mul_le_mul_of_nonneg_right hpu1 (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)
      have := T2.R.hMw; grind
    have h5uB : 5 * u64 * B ≤ 16 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 8 * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hB2 (by have := u64_pos; grind : 0 ≤ 5 * u64)
      have hm2 :=
        Rat.mul_le_mul_of_nonneg_right (by
        grind : (1 : Rat) ≤ (P.p : Rat) +
        1) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1))
      have h5u1 : 5 * u64 ≤ 1 := by
        have :=
          Rat.mul_le_mul_of_nonneg_right (by
          grind : (1 : Rat) ≤ (P.p : Rat) +
          1) (Rat.le_of_lt u64_pos); grind
      have hm3 := Rat.mul_le_mul_of_nonneg_right h5u1 (by have := eta64_pos; grind : 0 ≤ 8 * eta64)
      have hdist : 5 * u64 * (2 * (T2.R.M_w + 1) + 8 * eta64) = 10 * (u64 * (T2.R.M_w + 1)) +
        5 * u64 * (8 * eta64) := by grind
      have hpuMw0 := Rat.mul_nonneg hpuNN (by have := T2.R.hMw; grind : 0 ≤ T2.R.M_w + 1)
      rw [hdist] at hm1; grind
    have hpuMw : 0 ≤ ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind) (Rat.le_of_lt u64_pos)) (by have := T2.R.hMw; grind)
    have := eta64_pos; grind only
  have hsSq900 : f64ValRat sSq ≤ pow2Z 900 := by
    have hBLeGw' : B ≤ P.gWeight gF := by
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hBnn; have := eta64_pos; grind
    have h1 : ratSq B ≤ ratSq (P.gWeight gF) :=
      rat_sq_le_sq_of_abs_le (by
      rw [rat_abs_of_nn hBnn, rat_abs_of_nn (Rat.le_of_lt hgwPos)];
      exact hBLeGw')
    have h2 : ratSq (P.gWeight gF) ≤ pow2Z 200 := by
      have hA : ratSq (P.gWeight gF) ≤ ratSq (pow2Z 100) :=
        rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.le_of_lt hgwPos),
        rat_abs_of_nn (Rat.le_of_lt (pow2Z_pos 100))]; exact hgwHi)
      unfold ratSq at hA ⊢; rw [← pow2Z_add] at hA; exact hA
    exact Rat.le_trans hsqLeB (Rat.le_trans h1 (Rat.le_trans h2 (pow2Z_le_of_le (by omega))))
  have hsqFin := (fsqrt_finite_of_nonneg hsSqF hsSqNN).2
  have hup := ivNextUp_sqrt_5u hsSqF hsSqNN hsSq900 hsqFin
  have hlt := f64ValRat_lt_nextUp hsqFin (by
    have h1 := hup.1;
    rwa [f64IsFinite_ivNextUp _ (isFloatNaN_of_f64IsFinite_true hsqFin)] at h1)
  rw [← ivNextUp_valRat_eq_f64NextUp _ (isFloatNaN_of_f64IsFinite_true hsqFin)] at hlt
  have hupB := hup.2.2.2 B hBnn hsqLeB
  exact ⟨hsqFin, by grind⟩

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
  have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
  have hg01 : P.g0 gF ≤ P.g1 gF := Nat.le_of_lt (P.hgPtrMono gF)
  have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hscSgl := (T2.hsc.2.2.2.2 gF).2 hKind hgwPos
  have ⟨hδLeGw, hSoftStar⟩ : T2.δ_sc ≤ P.gWeight gF ∧
      rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k))) ≤
        ratSq (P.gWeight gF - T2.δ_sc) := by
    rcases hscSgl.2 with hge | ⟨_, h1, h2⟩
    · grind
    · exact ⟨h1, h2⟩
  have hβs0 : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.βstar k = 0 := fun k hk0 hk1 =>
    by
    have hsq0 : rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) = 0 := by
      rw [hscSgl.1, hs0]; unfold ratSq; grind
    have hle : ratSq (T2.βstar k) ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun c => ratSq (T2.βstar c)) := by
      unfold rangeSum; rw [← finSum_ite_eq k (ratSq (T2.βstar k))]
      exact finSum_le fun c => by
        split
        · rename_i hc; subst hc; simp only [hk0, hk1, and_self, ↓reduceIte]
          exact Rat.le_refl
        · split; exact ratSq_nonneg _; exact Rat.le_refl
    have h0 : ratSq (T2.βstar k) = 0 := by have := ratSq_nonneg (T2.βstar k); grind
    unfold ratSq at h0; by_cases hne : T2.βstar k = 0; exact hne
    exfalso; have := rat_mul_pos (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
      (show 0 < (T2.βstar k).abs by rw [rat_abs_eq]; split <;> grind)
    have := rat_abs_sq (T2.βstar k); unfold ratSq at this; grind
  have hZeroInBox : ∀ k : Fin P.p,
    P.g0 gF ≤ k.val → k.val < P.g1 gF → T2.loVal k ≤ 0 ∧ 0 ≤ T2.hiVal k := fun k hk0 hk1 => by
    have h1 := (T2.hsc.2.1 k).1; have h2 := (T2.hsc.2.1 k).2
    rw [T2.hlo k, hβs0 k hk0 hk1] at h1; rw [T2.hhi k, hβs0 k hk0 hk1] at h2; exact ⟨h1, h2⟩
  have hNear2 : normSq (vecSub β T2.βstar) ≤ ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
    have hmin : min (ratSq (T2.δ_sc / 2)) (ratSq (T2.δ_sc / (4 * T2.L_ident))) ≤
      ratSq (T2.δ_sc / (4 * T2.L_ident)) := by
      change (if _ then _ else _) ≤ _; split <;> grind
    exact Rat.le_trans hβNear hmin
  -- Bound `‖Lg β_g‖₂ ≤ δ_sc / 8` and `‖corr(β)_g - corr(β*)_g‖₂ ≤ δ_sc / 8`:
  have hLgSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (Lg * β k)) ≤ ratSq (T2.δ_sc / 8) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (Lg * β k)) ≤ ratSq Lg * normSq (vecSub β T2.βstar) := by
      have heq : rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (Lg * β k)) =
          ratSq Lg * rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (β k - T2.βstar k)) := by
        unfold rangeSum; rw [← finSum_mul_left]
        exact finSum_congr fun k => by
          by_cases hr : P.g0 gF ≤ k.val ∧ k.val < P.g1 gF
          · simp only [hr, and_self, ↓reduceIte, hβs0 k hr.1 hr.2]; unfold ratSq; grind
          · simp only [hr, ↓reduceIte]; grind
      have hsub : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (β k - T2.βstar k)) ≤ normSq (vecSub β T2.βstar) := by
        unfold rangeSum normSq vecSub; exact finSum_le fun k => by
          split; exact Rat.le_refl;
          exact ratSq_nonneg _
      rw [heq]; exact Rat.mul_le_mul_of_nonneg_left hsub (ratSq_nonneg _)
    have hLgHalf : Lg ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hsq : ratSq Lg ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn hLg0, rat_abs_of_nn (by grind)]; exact hLgHalf)
    have hm := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsq hNear2
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    grind
  have hCorrSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (P.corr β k - P.corr T2.βstar k)) ≤ ratSq (T2.δ_sc / 8) := by
    have h1 := rangeSum_le (g0 := P.g0 gF) (g1 := P.g1 gF) fun k _ _ => t2_corr_diff_sq_le T2 β k
    rw [rangeSum_const hg01 hg1p] at h1
    have hszLeP : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ (P.p : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have hnp : (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X ≤ T2.L_ident / 2 := by
      unfold Tier2DualGapRegime.L_ident
      have := Rat.le_of_lt T2.R.hLmaxPos;
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) T2.R.hMw
      have :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.natCast_nonneg (a :=
        P.p))) (ratSq_nonneg T2.R.M_X)
      have hm :=
        Rat.mul_le_mul_of_nonneg_right hp1 (by
        grind : 0 ≤ T2.R.L_max +
        (P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X + (P.p : Rat) * T2.R.M_w + 1)
      grind only
    have hsq : ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) ≤ ratSq (T2.L_ident / 2) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
          (ratSq_nonneg _)),
          rat_abs_of_nn (by grind)]; exact hnp)
    have hm1 := Rat.mul_le_mul_of_nonneg_right hszLeP
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (ratSq_nonneg T2.R.M_X))
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
          P.n)) (Rat.natCast_nonneg (a :=
          P.p))) (ratSq_nonneg T2.R.M_X)) (normSq_nonneg (vecSub β T2.βstar))))
    have hre : (P.p : Rat) * (((P.n : Rat) * ratSq T2.R.M_X) * ((P.n : Rat) * (P.p : Rat) *
      ratSq T2.R.M_X * normSq (vecSub β T2.βstar))) =
        ratSq ((P.n : Rat) * (P.p : Rat) * ratSq T2.R.M_X) * normSq (vecSub β T2.βstar) := by
          unfold ratSq; grind
    rw [hre] at hm1
    have hm2 := rat_mul_le_mul_nn (ratSq_nonneg _) (normSq_nonneg _) hsq hNear2
    have hcan : ratSq (T2.L_ident / 2) * ratSq (T2.δ_sc / (4 * T2.L_ident)) =
      ratSq (T2.δ_sc / 8) := by
      have : T2.L_ident ≠ 0 := by grind
      unfold ratSq; grind
    grind
  -- Combine via Minkowski `rat_minkowski_rangeSum`:
  have hExactSoft : rangeSum (P.g0 gF) (P.g1 gF)
      (fun k => ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
      ratSq (P.gWeight gF - (3 / 4) * T2.δ_sc) := by
    have hlip : ∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < P.g1 gF →
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) -
          ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k)) ≤
        ratSq ((Lg * β k) + (P.corr β k - P.corr T2.βstar k)) := fun k _ _ => by
      have hl : (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) -
          ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k)).abs ≤
          ((Lg * β k + P.corr β k) - P.corr T2.βstar k).abs := by
        unfold ratSoftAsym; have := P.hlamPos k; have := P.hlamNeg k
        by_cases h1 : P.lamPos k < Lg * β k + P.corr β k <;> by_cases h2 : Lg * β k + P.corr β k <
          -P.lamNeg k <;>
          by_cases h3 : P.lamPos k < P.corr T2.βstar k <;> by_cases h4 : P.corr T2.βstar k <
            -P.lamNeg k <;>
          simp only [h1, h2, h3, h4, ↓reduceIte] <;>
            (rw [rat_abs_eq, rat_abs_eq]; split <;> split <;> grind)
      rw [show (Lg * β k + P.corr β k) - P.corr T2.βstar k = Lg * β k +
        (P.corr β k - P.corr T2.βstar k) by grind] at hl
      exact rat_sq_le_sq_of_abs_le hl
    have hDiffSq := Rat.le_trans (rangeSum_le hlip)
      (rat_minkowski_rangeSum hg01 hg1p (by grind : 0 ≤ T2.δ_sc / 8) (by
        grind : 0 ≤
        T2.δ_sc / 8) hLgSq hCorrSq
        (fun k _ _ => rat_abs_add_le _ _))
    have hTot := rat_minkowski_rangeSum hg01 hg1p (by grind : 0 ≤ P.gWeight gF - T2.δ_sc)
      (by grind : 0 ≤ T2.δ_sc / 8 + T2.δ_sc / 8) hSoftStar hDiffSq (fun k _ _ => rat_abs_add_le _ _)
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k) +
          (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) -
            ratSoftAsym (P.lamPos k) (P.lamNeg k) (P.corr T2.βstar k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
          ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) :=
      rangeSum_congr fun k _ _ => by congr 1; grind
    rw [hcongr,
      show (P.gWeight gF - T2.δ_sc) + (T2.δ_sc / 8 + T2.δ_sc / 8) = P.gWeight gF -
      (3 / 4) * T2.δ_sc by grind] at hTot
    exact hTot
  refine ⟨hZeroInBox, hExactSoft, fun s hsErr => ?_⟩
  let e : Rat := T2.R.δ_z + u64 * (T2.R.M_z + T2.R.δ_z)
  have heNN : 0 ≤ e := by
    have := T2.R.δ_z_nonneg;
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.add_nonneg T2.R.M_z_nonneg T2.R.δ_z_nonneg)
    dsimp only [e]; grind
  have hpeLeIdent : (P.p : Rat) * e ≤ T2.E_ident_fp := by
    have hδzLeMw : T2.R.δ_z ≤ T2.R.M_w := by
      have h1 : (P.p : Rat) * T2.R.δ_z ≤ T2.E_ident_fp := by
        unfold Tier2DualGapRegime.E_ident_fp
        have h1' : 0 ≤ T2.R.δ_c := by
          unfold Tier2BlockRegime.δ_c
          have hA : 0 ≤ T2.R.δ_dot := by
            unfold Tier2BlockRegime.δ_dot
            have :=
              Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a :=
              P.n)) (Rat.natCast_nonneg (a := P.n)))
              (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg T2.R.hMX T2.R.M_rHat_nonneg))
            have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) (Rat.le_of_lt eta64_pos); grind
          have hB : 0 ≤ T2.R.δ_drift := by
            unfold Tier2BlockRegime.δ_drift;
              exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
          have hC : 0 ≤ T2.R.δ_diag := by
            unfold Tier2BlockRegime.δ_diag
            have := Rat.mul_nonneg (Rat.mul_nonneg (by
              have := u64_pos;
              grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
            have :=
              Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
              (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
            have := eta64_pos; grind
          have :=
            Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
            grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
            T2.R.δ_diag)
          have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg; grind
        have h2' := T2.R.δ_lam_elit_nonneg
        have h3' : 0 ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) + 64 * eta64 := by
          have := Rat.mul_nonneg (Rat.mul_nonneg (by
            have := Rat.natCast_nonneg (a := P.p);
            grind : 0 ≤ 64 * ((P.p : Rat) + 1)) (Rat.le_of_lt u64_pos)) (by
            have := T2.R.hMw;
            grind : 0 ≤ T2.R.M_w + 1)
          have := eta64_pos; grind
        have h4' : 0 ≤ (P.p : Rat) * (2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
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
      have h2 := Rat.mul_le_mul_of_nonneg_right hp1 T2.R.δ_z_nonneg
      have h3 := T2.R.hgwHi gF; grind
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
      have hB : 0 ≤ T2.R.δ_drift := by
        unfold Tier2BlockRegime.δ_drift;
          exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg T2.R.hMX) T2.R.δ_rMax_nonneg
      have hC : 0 ≤ T2.R.δ_diag := by
        unfold Tier2BlockRegime.δ_diag
        have := Rat.mul_nonneg (Rat.mul_nonneg (by
          have := u64_pos;
          grind : 0 ≤ 1 + u64) T2.R.δ_col_nonneg) T2.R.hMβ
        have :=
          Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := P.n))) (ratSq_nonneg T2.R.M_X)) T2.R.hMβ
        have := eta64_pos; grind
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.R.δ_dot + T2.R.δ_drift +
        T2.R.δ_diag)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_g_nonneg; grind
    have h2 := T2.R.δ_lam_elit_nonneg
    have h3 : (P.p : Rat) * (u64 * T2.R.δ_z) ≤ 64 * ((P.p : Rat) + 1) * u64 * (T2.R.M_w + 1) +
      64 * eta64 := by
      have hm1 :=
        Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hδzLeMw (Rat.le_of_lt u64_pos))
        (Rat.natCast_nonneg (a := P.p))
      have hm2 := Rat.mul_nonneg (Rat.mul_nonneg (by
        have := Rat.natCast_nonneg (a := P.p);
        grind : 0 ≤ (P.p : Rat) + 1) (Rat.le_of_lt u64_pos)) (by
        have := T2.R.hMw;
        grind : 0 ≤ T2.R.M_w + 1)
      have hm3 :=
        Rat.mul_nonneg (Rat.natCast_nonneg (a :=
        P.p)) (Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.hMw)
      have hm4 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos)
      have hm5 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        have := T2.R.hMw;
        grind : 0 ≤ T2.R.M_w + 1)
      have := eta64_pos; grind
    have hIn : u64 * T2.R.M_z ≤ 2 * T2.δ_w_v + 16 * u64 * (T2.R.M_g + T2.R.M_z + T2.M_w_v +
        T2.R.M_lam + (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1) + 16 * eta64 := by
      have := T2.R.M_g_nonneg; have := T2.R.M_z_nonneg; have := (t2_pow2_bounds T2).2.2.2.2.2.2.1;
        have := T2.R.hMlam
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.mul_nonneg T2.R.hMw T2.R.hMβ)
      have := (t2_pow2_bounds T2).2.2.2.2.2.2.2.2.1
      have :=
        Rat.mul_nonneg (Rat.le_of_lt u64_pos) (by
        grind : 0 ≤ T2.R.M_g + T2.M_w_v + T2.R.M_lam +
        (P.p : Rat) * T2.R.M_w * T2.R.M_β + 1)
      have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) T2.R.M_z_nonneg; have := eta64_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hIn (Rat.natCast_nonneg (a := P.p))
    dsimp only [e]; grind
  have hErrSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
      ratSq (T2.δ_sc / 4) := by
    have h1 : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
      ratSq (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k))) ≤
        rangeSum (P.g0 gF) (P.g1 gF) (fun _ : Fin P.p => ratSq e) :=
      rangeSum_le fun k hk0 hk1 => rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn heNN];
        exact hsErr k hk0 hk1)
    rw [rangeSum_const hg01 hg1p] at h1
    have hszLeP2 : ((P.g1 gF - P.g0 gF : Nat) : Rat) ≤ ratSq (P.p : Rat) := by
      have hsz := Rat.natCast_le_natCast.mpr (show P.g1 gF - P.g0 gF ≤ P.p by omega)
      have hpSq : (P.p : Rat) ≤ ratSq (P.p : Rat) := by
        unfold ratSq;
        have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.natCast_nonneg (a := P.p)); grind
      exact Rat.le_trans hsz hpSq
    have hm := Rat.mul_le_mul_of_nonneg_right hszLeP2 (ratSq_nonneg e)
    have hpeSq : ratSq ((P.p : Rat) * e) ≤ ratSq (T2.δ_sc / 4) :=
      rat_sq_le_sq_of_abs_le (by
        rw [rat_abs_of_nn (Rat.mul_nonneg Rat.natCast_nonneg heNN),
        rat_abs_of_nn (by grind)]; grind)
    have heq : ratSq (P.p : Rat) * ratSq e = ratSq ((P.p : Rat) * e) := by unfold ratSq; grind
    grind
  have hSSq : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
    ratSq (s k)) ≤ ratSq (P.gWeight gF - (1 / 2) * T2.δ_sc) := by
    have hTot := rat_minkowski_rangeSum hg01 hg1p (by grind : 0 ≤ P.gWeight gF - (3 / 4) * T2.δ_sc)
      (by grind : 0 ≤ T2.δ_sc / 4) hExactSoft hErrSq (fun k _ _ => rat_abs_add_le _ _)
    have hcongr : rangeSum (P.g0 gF) (P.g1 gF) (fun k =>
        ratSq (ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k) +
          (s k - ratSoftAsym (P.lamPos k) (P.lamNeg k) (Lg * β k + P.corr β k)))) =
        rangeSum (P.g0 gF) (P.g1 gF) (fun k => ratSq (s k)) := rangeSum_congr fun k _ _ =>
          by congr 1; grind
    rw [hcongr,
      show (P.gWeight gF - (3 / 4) * T2.δ_sc) + T2.δ_sc / 4 = P.gWeight gF -
      (1 / 2) * T2.δ_sc by grind] at hTot
    exact hTot
  exact ⟨hSSq, fun sSq hsSqF hsSqNN hsSqUb =>
    t2_sgl_inact_sqrt_le_gw T2 gF hgwPos hδLeGw hIdentFp hSSq hsSqF hsSqNN hsSqUb⟩

#assert_std3 vsolvScalarProxStep_eq_zero
#assert_std3 t2_near_of_obj_le_ident
#assert_std3 t2_elitist_inactive_prox_eq_zero
#assert_std3 t2_sgl_inactive_singleton_prox_eq_zero
#assert_std3 t2_sgl_inactive_snorm_le_gw

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
