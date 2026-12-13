/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2IdentMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Tier2Math
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.CoreMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2ElitistRate
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.Tier2ElitIdentWp`: Inactive-Zero Identification WP for Elitist Blocks

Verifies `bwen_vsolv_update_group_elitist_ident_wp` matching
`bwenVsolvUpdateGroupElitistIdentSpec` (`<= std3`, zero `maxHeartbeats` overrides):
under `P.unifiedObj β0 sInit - P.unifiedObj β* s* + sz * E_step_blk ≤ T2.ε_ident`,
every inactive Elitist coordinate (`T2.βstar j = 0`) is set to exact `0.0` while preserving
`Tier2Headroom`, `tier2DriftBound`, and `unifiedObj` descent!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2Math
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2IdentMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Coordinate Input Error Lemmas (`cJ`, `lpEff`, `lnEff`) -/

/-- Exact FP error bound `(f64ValRat cJ - (P.corr β jF + P.colSq jF * β jF)).abs ≤ R.δ_c`
(`<= std3`), shared by Elitist and singleton SGL inactive identification! -/
public theorem t2_coord_cJ_err {P : UnifiedProb} (R : Tier2BlockRegime P)
    {cn2Ws betaWs rWs : List (BitVec 64)} (jF : Fin P.p) {kDrift : Nat} (hkDrift : kDrift ≤ P.p)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R kDrift)
    {dotJ : BitVec 64} (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64)
    (hlj2bF : f64IsFinite (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64)) = true)
    (hcJF : f64IsFinite (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64))) =
      true) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    (f64ValRat (f64Add dotJ (f64Mul (cn2Ws.getD jF.val 0#64) (betaWs.getD jF.val 0#64))) -
      (P.corr β jF + P.colSq jF * β jF)).abs ≤ R.δ_c := by
  intro β
  let lj2 := cn2Ws.getD jF.val 0#64
  let oldB := betaWs.getD jF.val 0#64
  let lj2b := f64Mul lj2 oldB
  let cJ := f64Add dotJ lj2b
  have hcolLe : P.colSq jF ≤ (P.n : Rat) * ratSq R.M_X := by
    unfold UnifiedProb.colSq normSq UnifiedProb.col; rw [← finSum_const (n := P.n)]
    exact finSum_le fun i => rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.hMX]; exact R.hX i jF)
  have hdotPre := tier2_dot_precond_corr R (j := jF) hkDrift hβBd hrDrift
  have hdotCorr : (f64ValRat dotJ - P.corr β jF).abs ≤ R.δ_dot + R.δ_drift := by
    have htri := rat_abs_add_le
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)))
      (dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β jF)
    rw [show f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) +
        (dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64)) - P.corr β jF) =
        f64ValRat dotJ - P.corr β jF by grind] at htri
    have := hdotPre.2.2.1; have := hdotPre.2.2.2; grind
  have hcn2j := hcn2.2 jF
  have hlj2F : f64IsFinite lj2 = true := hcn2j.1
  have hlj2Err : (f64ValRat lj2 - P.colSq jF).abs ≤ R.δ_col := by
    have h1 := hcn2j.2.2
    have h2 : 2 * (P.n : Rat) * u64 * P.colSq jF + 2 * (P.n : Rat) * eta64 ≤ R.δ_col := by
      unfold Tier2BlockRegime.δ_col
      have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
        (Rat.mul_nonneg (by
          have := Rat.natCast_nonneg (a := P.n);
          grind : 0 ≤ 2 * (P.n : Rat)) (Rat.le_of_lt u64_pos))
      grind
    exact Rat.le_trans h1 h2
  have hlj2bMix := fmul_mixedRnErr hlj2F (hβFin jF) hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hlj2bErr : (f64ValRat lj2b - P.colSq jF * β jF).abs ≤ R.δ_diag := by
    have h1 : (f64ValRat lj2 * f64ValRat oldB - P.colSq jF * β jF).abs ≤ R.δ_col * R.M_β := by
      rw [show f64ValRat lj2 * f64ValRat oldB - P.colSq jF * β jF =
        (f64ValRat lj2 - P.colSq jF) * β jF by grind,
        rat_abs_mul]
      exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd jF)
    have h2 : (f64ValRat lj2 * f64ValRat oldB).abs ≤ ((P.n : Rat) * ratSq R.M_X +
      R.δ_col) * R.M_β := by
      rw [rat_abs_mul]
      have hlj2Abs : (f64ValRat lj2).abs ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col := by
        rw [rat_abs_of_nn hcn2j.2.1]; rw [rat_abs_le_iff] at hlj2Err; grind
      exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Abs (hβBd jF)
    have hm := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt u64_pos)
    have htri := rat_abs_add_le (f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB)
      (f64ValRat lj2 * f64ValRat oldB - P.colSq jF * β jF)
    rw [show f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB + (f64ValRat lj2 * f64ValRat oldB -
      P.colSq jF * β jF) =
        f64ValRat lj2b - P.colSq jF * β jF by grind] at htri
    unfold Tier2BlockRegime.δ_diag; grind
  have hgExAbs : (P.corr β jF + P.colSq jF * β jF).abs ≤ R.M_g := by
    have htri := rat_abs_add_le (P.corr β jF) (P.colSq jF * β jF)
    have h1 := P.corr_abs_le_of_bounds R.hMX R.hMy R.hMβ R.hX R.hy hβBd jF
    have h2 : (P.colSq jF * β jF).abs ≤ (P.n : Rat) * ratSq R.M_X * R.M_β := by
      unfold UnifiedProb.colSq; rw [rat_abs_mul, rat_abs_of_nn (normSq_nonneg _)]
      exact rat_mul_le_mul_nn (normSq_nonneg _) (rat_abs_nonneg _) hcolLe (hβBd jF)
    unfold Tier2BlockRegime.M_g Tier2BlockRegime.M_r; grind
  have hcMix := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hsumErr : ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF)).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - P.corr β jF) (f64ValRat lj2b - P.colSq jF * β jF)
    rw [show (f64ValRat dotJ - P.corr β jF) + (f64ValRat lj2b - P.colSq jF * β jF) =
        (f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF) by grind] at htri
    grind
  have hsumAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤ R.M_g + R.δ_dot + R.δ_drift +
    R.δ_diag := by
    have htri :=
      rat_abs_add_le ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF))
      (P.corr β jF + P.colSq jF * β jF)
    rw [show ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF)) +
      (P.corr β jF + P.colSq jF * β jF) =
        f64ValRat dotJ + f64ValRat lj2b by grind] at htri
    grind
  have hm := Rat.mul_le_mul_of_nonneg_left hsumAbs (Rat.le_of_lt u64_pos)
  have htri := rat_abs_add_le (f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b))
    ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF))
  rw [show f64ValRat cJ - (f64ValRat dotJ + f64ValRat lj2b) +
      ((f64ValRat dotJ + f64ValRat lj2b) - (P.corr β jF + P.colSq jF * β jF)) =
      f64ValRat cJ - (P.corr β jF + P.colSq jF * β jF) by grind] at htri
  unfold Tier2BlockRegime.δ_c; grind

/-- Exact FP error bound for `lpEff = lp + gw * sOther` and `lnEff = ln + gw * sOther` (`<= std3`).
-/
private theorem t2_elit_lam_err {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (jF : Fin P.p) {β : RVec P.p} (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    {gw sOther lamJ : BitVec 64} {lamVal : Rat}
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF) (hgwPos : 0 < P.gWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg)
    (hlamF : f64IsFinite lamJ = true) (hlamV : f64ValRat lamJ = lamVal)
    (hlam0 : 0 ≤ lamVal) (hlamLe : lamVal ≤ R.M_lam)
    (haddF : f64IsFinite (f64Mul gw sOther) = true)
    (heffF : f64IsFinite (f64Add lamJ (f64Mul gw sOther)) = true) :
    (f64ValRat (f64Add lamJ (f64Mul gw sOther)) -
      (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF)).abs ≤ R.δ_lam_elit := by
  let addL1 := f64Mul gw sOther
  let lamEff := f64Add lamJ addL1
  have hothUb : P.elitistOtherL1 gF β jF ≤ (P.p : Rat) * R.M_β := by
    unfold UnifiedProb.elitistOtherL1 rangeSum
    have h1 : finSum (fun c : Fin P.p =>
      if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (if c = jF then 0 else (β c).abs) else 0) ≤
        finSum (fun _ : Fin P.p => R.M_β) :=
      finSum_le fun c => by split; split; exact R.hMβ; exact hβBd c; exact R.hMβ
    rwa [finSum_const] at h1
  have hothNN : 0 ≤ P.elitistOtherL1 gF β jF :=
    rangeSum_nonneg fun _ _ _ => by split; exact Rat.le_refl; exact rat_abs_nonneg _
  have hgwLe : P.gWeight gF ≤ R.M_w := R.hgwHi gF
  have hsOUb : f64ValRat sOther ≤ (P.p : Rat) * R.M_β + R.δ_sg := by
    rw [rat_abs_le_iff] at hsOErr;
    grind
  have hprodNN : 0 ≤ f64ValRat gw * f64ValRat sOther :=
    Rat.mul_nonneg (hgwV.symm ▸ Rat.le_of_lt hgwPos) hsONN
  have hprodUb : f64ValRat gw * f64ValRat sOther ≤ R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) := by
    rw [hgwV]; exact rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hsONN hgwLe hsOUb
  have haddMix := fmul_mixedRnErr hgwF hsOF haddF
  unfold MixedRnErr at haddMix; rw [rat_abs_of_nn hprodNN] at haddMix
  have haddErr : (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
      R.M_w * R.δ_sg + u64 * (R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg)) + eta64 := by
    have h1 : (f64ValRat gw * f64ValRat sOther - P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
      R.M_w * R.δ_sg := by
      rw [hgwV, show P.gWeight gF * f64ValRat sOther - P.gWeight gF * P.elitistOtherL1 gF β jF =
          P.gWeight gF * (f64ValRat sOther - P.elitistOtherL1 gF β jF) by grind,
        rat_abs_mul, rat_abs_of_nn (Rat.le_of_lt hgwPos)]
      exact rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) (rat_abs_nonneg _) hgwLe hsOErr
    have hm := Rat.mul_le_mul_of_nonneg_left hprodUb (Rat.le_of_lt u64_pos)
    have htri := rat_abs_add_le (f64ValRat addL1 - f64ValRat gw * f64ValRat sOther)
      (f64ValRat gw * f64ValRat sOther - P.gWeight gF * P.elitistOtherL1 gF β jF)
    rw [show f64ValRat addL1 - f64ValRat gw * f64ValRat sOther +
        (f64ValRat gw * f64ValRat sOther - P.gWeight gF * P.elitistOtherL1 gF β jF) =
        f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF by grind] at htri
    grind
  have heffMix := fadd_exact_subnormal_relErr hlamF haddF heffF
  have hExAbs : (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF).abs ≤
      R.M_lam + R.M_w * (P.p : Rat) * R.M_β := by
    have h1 := Rat.mul_nonneg (Rat.le_of_lt hgwPos) hothNN
    rw [rat_abs_of_nn (by grind : 0 ≤ lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF)]
    have h2 := rat_mul_le_mul_nn (Rat.le_of_lt hgwPos) hothNN hgwLe hothUb; grind
  have hsumAbs : (f64ValRat lamJ + f64ValRat addL1).abs ≤
      (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) +
        (R.M_w * R.δ_sg + u64 * (R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg)) + eta64) := by
    have htri := rat_abs_add_le (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF)
      (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF)
    rw [show (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF) +
        (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF) =
        f64ValRat lamJ + f64ValRat addL1 by rw [hlamV]; grind] at htri
    grind
  have hm := Rat.mul_le_mul_of_nonneg_left hsumAbs (Rat.le_of_lt u64_pos)
  have htri := rat_abs_add_le (f64ValRat lamEff - (f64ValRat lamJ + f64ValRat addL1))
    (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF)
  rw [show f64ValRat lamEff - (f64ValRat lamJ + f64ValRat addL1) +
      (f64ValRat addL1 - P.gWeight gF * P.elitistOtherL1 gF β jF) =
      f64ValRat lamEff - (lamVal + P.gWeight gF * P.elitistOtherL1 gF β jF) by
        rw [hlamV];
        grind] at htri
  unfold Tier2BlockRegime.δ_lam_elit; grind

/-! ## 2. FrameCalc Heap Views & C0 Subexpressions for `bwen_vsolv_update_group_elitist` -/

private def ElitIdentMem (probPtr stPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (st : BwenVsolvStateStruct) (sb : VsolvBufs) (betaWs rWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs := rWs } ⋆ R

private theorem elitIdent_view_hdr {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs rWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆ VsolvStateMem stPtr st { sb with betaWs := betaWs, rWs :=
          rWs } ⋆ R)) m := by
  unfold ElitIdentMem ProbMem BwenProbMem BwenProbStruct.toWords at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem elitIdent_view_beta {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs rWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array64 st.pBeta betaWs ⋆
      Shield (ProbMem probPtr ps pb ⋆ BwenCertOutMem stPtr st.cert ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold ElitIdentMem VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_cert] at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem elitIdent_view_loop2 {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs rWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array64 st.pBeta betaWs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem stPtr st.cert ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m := by
  unfold ElitIdentMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem at hm
  rw [bwenVsolvStateMem_split_cert] at hm
  unfold Shield; exact sep_cast hm (by sep_perm)

private theorem elitIdent_of_loop2 {probPtr stPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {betaWs' rWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
      array64 (stPtr + 72#64) [st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi,
        st.pGrpFrob, st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
      array64 st.pBeta betaWs' ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        BwenCertOutMem stPtr st.cert ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
        array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R)) m) :
    ElitIdentMem probPtr stPtr ps pb st sb betaWs' rWs R m := by
  unfold Shield at hm; unfold ElitIdentMem ProbMem BwenProbMem BwenProbStruct.toWords VsolvStateMem
  rw [bwenVsolvStateMem_split_cert]; exact sep_cast hm (by sep_perm)

private theorem col_addr_eq_ei {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2; have hpM : P.p ≤ bwenMaxDim := P.hp.2
  unfold bwenMaxDim at hnM hpM
  congr 1; apply BitVec.eq_of_toNat_eq
  have hjnLt : j.toNat * P.n < 2 ^ 41 := by
    have := Nat.mul_le_mul (show j.toNat ≤ 1048576 by omega) hnM; omega
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm 8]

private theorem col_fit_ei {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {j : BitVec 64} (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) :
    j.toNat * P.n + P.n ≤ pb.xWs.length := by
  have hxL : pb.xWs.length = P.n * P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p] at h1; omega

private theorem colSlice_getD_ei {xWs : List (BitVec 64)} {off n : Nat}
    (hb : off + n ≤ xWs.length) (i : Fin n) :
    ((xWs.drop off).take n).getD i.val 0#64 = xWs.getD (off + i.val) 0#64 := by
  rw [getD_eq_getElem _ _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
    getElem_eq_getD xWs 0#64 (by omega) rfl]

private theorem dot_elitIdent_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [f64] → Expr Val Cont [f64]}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    {args : Tup (Arg Val) [i64, i64, i64]}
    (hargs : vals args = (ps.pX + j * ps.n * 8#64, st.pR, ps.n, ()))
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (dotVal : BitVec 64),
      ((∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
       2 * finSum (fun i : Fin P.n => (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) +
         2 * (P.n : Rat) * eta64 < pow2Z 900 →
       f64IsFinite dotVal = true ∧
       (f64ValRat dotVal - dot (P.col ⟨j.toNat, hj⟩) (fun i =>
         f64ValRat (rWs.getD i.val 0#64))).abs ≤
         2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
           (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) →
      wp Γ Q X (k (dotVal, ())) m) :
    wp Γ Q X (Expr.call "bwen_vsolv_dot" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_ei hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine head_wp_call hargs ?_
  refine hDot _ m _ X ⟨(pb.xWs.drop (j.toNat * P.n)).take P.n, rWs,
    ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R, hm, ?_, ?_, ?_, ?_, fun r hAcc _ => ?_⟩
  · intro mR hmR
    refine ⟨?_, ?_⟩
    · rw [col_addr_eq_ei hVal hj]; unfold ElitIdentMem ProbMem at hmR
      rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hmR
      exact ⟨_, sep_cast hmR (by sep_perm)⟩
    · unfold ElitIdentMem VsolvStateMem at hmR
      exact ⟨_, sep_cast hmR (by sep_perm)⟩
  · simp [List.length_take, List.length_drop, hPn]; omega
  · omega
  · unfold bwenMaxDim at hnM; omega
  · refine hk r fun hrFin h900 => ?_
    have hXfin : ∀ i : Fin ps.n.toNat,
        f64IsFinite (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) = true ∧
        f64IsFinite (rWs.getD i.val 0#64) = true := fun i => by
      have hiP : i.val < P.n := hPn ▸ i.isLt
      rw [colSlice_getD_ei hfit ⟨i.val, hiP⟩]
      exact ⟨(hX ⟨i.val, hiP⟩ ⟨j.toNat, hj⟩).1, hrFin ⟨i.val, hiP⟩⟩
    have hEqAbs : finSum (fun i : Fin ps.n.toNat =>
          (f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64) *
            f64ValRat (rWs.getD i.val 0#64)).abs) =
        finSum (fun i : Fin P.n =>
          (P.X i ⟨j.toNat, hj⟩ * f64ValRat (rWs.getD i.val 0#64)).abs) := by
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only;
          rw [colSlice_getD_ei hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hEqDot : dot (fun i : Fin ps.n.toNat =>
            f64ValRat (((pb.xWs.drop (j.toNat * P.n)).take P.n).getD i.val 0#64))
          (fun i => f64ValRat (rWs.getD i.val 0#64)) =
        dot (P.col ⟨j.toNat, hj⟩) (fun i => f64ValRat (rWs.getD i.val 0#64)) := by
      unfold dot UnifiedProb.col
      have aux : ∀ (m : Nat) (hm : m = P.n) (f : Fin m → Rat) (g : Fin P.n → Rat),
          (∀ i : Fin m, f i = g ⟨i.val, hm ▸ i.isLt⟩) → finSum f = finSum g := by
        intro m hm; subst hm; intro f g h; exact finSum_congr h
      exact aux ps.n.toNat hPn _ _ fun i => by
        dsimp only;
          rw [colSlice_getD_ei hfit ⟨i.val, hPn ▸ i.isLt⟩,
          (hX ⟨i.val, hPn ▸ i.isLt⟩ ⟨j.toNat, hj⟩).2]
    have hres := hAcc (hPn.symm ▸ hnM) hXfin (by rw [hEqAbs, hPn]; exact h900)
    rw [hEqDot, hEqAbs, hPn] at hres; exact ⟨hres.1, hres.2.1⟩

private theorem axpy_elitIdent_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr j negDiff : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont [f64]}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    {args : Tup (Arg Val) [i64, i64, f64, i64]}
    (hargs : vals args = (st.pR, ps.pX + j * ps.n * 8#64, negDiff, ps.n, ()))
    (hm : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs R m)
    (hVal : ValidatedProb ps pb P) (hj : j.toNat < P.p) (hrL : rWs.length = P.n)
    (hk : ∀ (rWs' : List (BitVec 64)) (m' : Mem 64),
      rWs'.length = P.n → ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs' R m' →
      (∀ i : Fin P.n, f64IsFinite negDiff = true → f64IsFinite (rWs.getD i.val 0#64) = true →
        rWs'.getD i.val 0#64 =
          f64Fma negDiff (pb.xWs.getD (j.toNat * P.n + i.val) 0#64) (rWs.getD i.val 0#64)) →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "bwen_vsolv_axpy" args k) m := by
  have hPn : ps.n.toNat = P.n := hVal.1
  have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hfit := col_fit_ei hVal hj
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Rrest : Mem 64 → Prop :=
    BwenProbMem probPtr ps ⋆ array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n + P.n))) (pb.xWs.drop (j.toNat * P.n +
      P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆
    BwenVsolvStateMem stPtr st ⋆ array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
    array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
    array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pBetaPrev sb.betaPrevWs ⋆
    array64 st.pBetaTmp sb.betaTmpWs ⋆ array64 st.pRTmp sb.rTmpWs ⋆ R
  have hmAx : (array64 st.pR rWs ⋆
    array64 (ps.pX + j * ps.n * 8#64) ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Rrest) m := by
    rw [col_addr_eq_ei hVal hj]; unfold ElitIdentMem ProbMem VsolvStateMem at hm
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit] at hm
    dsimp only [Rrest]; exact sep_cast hm (by sep_perm)
  refine head_wp_call hargs ?_
  refine hAxpy _ m _ X ⟨rWs, (pb.xWs.drop (j.toNat * P.n)).take P.n, Rrest, hmAx,
    by omega, by simp [List.length_take, List.length_drop, hPn]; omega,
    by unfold bwenMaxDim at hnM; omega, fun rWs' m' hrL' hm' hFma => ?_⟩
  have hmRe : ElitIdentMem probPtr stPtr ps pb st sb betaWs rWs' R m' := by
    rw [col_addr_eq_ei hVal hj] at hm'; unfold ElitIdentMem ProbMem VsolvStateMem
    rw [array64_slice_out ps.pX pb.xWs (j.toNat * P.n) P.n hfit]
    dsimp only [Rrest] at hm'; exact sep_cast hm' (by sep_perm)
  refine hk rWs' m' (by omega) hmRe fun i hscF hrF => ?_
  have h1 := hFma ⟨i.val, hPn.symm ▸ i.isLt⟩ hscF (by
    rw [colSlice_getD_ei hfit i];
    exact (hX i ⟨j.toNat, hj⟩).1) hrF
  rwa [colSlice_getD_ei hfit i] at h1

private c0_subexpr! elitLoop2Sub from bwen_vsolv_update_group_elitist_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0]

private c0_subexpr! elitProxSub from elitLoop2Sub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_call "bwen_vsolv_dot", callSkip 1,
   to_group, entry]

private theorem elit_ident_prox_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {aJ cJ lpJ lnJ loJ hiJ : BitVec 64} {Jprox : Cont [f64]} {m1 : Mem 64}
    (hGood : ProxInputsOptGood cJ aJ lpJ lnJ loJ hiJ)
    (hJprox : Jprox (vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ, ()) m1) :
    wp Γ Q X (elitProxSub aJ cJ lpJ lnJ loJ hiJ (Jprox, ())) m1 := by
  unfold elitProxSub
  rcases hGood with ⟨hcF, haF, haPos, hlpF, hlnF, hloD, hhiD, hBrP, hBrN⟩
  have haGt0 : fcmpLeaf .gt .d aJ 0#64 = true := (fcmpLeaf_gt_zero_iff haF).mpr haPos
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_same_eb (ts := [f64])
          (fun (xUnc, ()) => f64IsFinite xUnc = true ∧
            xUnc = (if fcmpLeaf .gt .d cJ lpJ then f64Div (f64Sub cJ lpJ) aJ
                    else if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ) aJ
                    else 0#64))
          (fun Jx hJx => ?_) (fun _ (xUnc, ()) ⟨hxF, hxEq⟩ => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                rename_i numSub hnumSub hqPos; revert r hqPos; intro qPos hqPos
                have hgt : fcmpLeaf .gt .d cJ lpJ = true := by assumption
                have ⟨hsubNN, _, hdivNN, hqF⟩ := hBrP ((fcmpLeaf_eq_rat_gt hcF hlpF).mp hgt)
                have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumSub hsubNN
                rw [hnumEq] at hqPos
                have hqEq := floatResultRel_eq_pack_of_res_not_nan hqPos hdivNN
                rw [hqEq]; exact ⟨hqF, by simp only [hgt, ↓reduceIte]⟩
            · ftactic =>
                have hgtF : fcmpLeaf .gt .d cJ lpJ = false := by assumption
                refine wp_join_same_eb (ts := [f64])
                  (fun (xUnc2, ()) => f64IsFinite xUnc2 = true ∧
                    xUnc2 =
                      (if fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) then f64Div (f64Add cJ lnJ)
                      aJ else 0#64))
                  (fun Jx2 hJx2 => ?_) (fun _ (xUnc2, ()) ⟨hxF2, hxEq2⟩ => ?_)
                · sym =>
                    fsteps_nogrp
                    · tactic =>
                        rename_i numAdd hnumAdd hqNeg; revert r hqNeg; intro qNeg hqNeg
                        have hlt : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = true := by assumption
                        have hltR : f64ValRat cJ < -f64ValRat lnJ := by
                          rw [← f64ValRat_neg];
                            exact (fcmpLeaf_eq_rat_lt hcF (by rwa [f64IsFinite_fneg])).mp hlt
                        have ⟨haddNN, _, hdivNN, hqF⟩ := hBrN hltR
                        have hnumEq := floatResultRel_eq_pack_of_res_not_nan hnumAdd haddNN
                        rw [hnumEq] at hqNeg
                        have hqEq := floatResultRel_eq_pack_of_res_not_nan hqNeg hdivNN
                        rw [hqEq]; exact ⟨hqF, by simp only [hlt, ↓reduceIte]⟩
                    · tactic =>
                        have hltF : fcmpLeaf .lt .d cJ (lnJ ^^^ ivSignMask) = false := by assumption
                        simp only [hltF, Bool.false_eq_true, ↓reduceIte];
                          exact ⟨f64IsFinite_zero, rfl⟩
                · peel_blocks; sym =>
                    fsteps_nogrp;
                    tactic => simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; exact ⟨hxF2, hxEq2⟩
        · peel_blocks
          refine wp_join_same_eb (ts := [f64])
            (fun (cl, ()) => cl = (if fcmpLeaf .lt .d xUnc loJ then loJ
              else if fcmpLeaf .gt .d xUnc hiJ then hiJ else xUnc))
            (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
          · refine wp_join0_same_eb False (fun Jnan hJnan => ?_) (fun _ hF => False.elim hF)
            sym =>
              fsteps_nogrp
              · tactic => exact not_iv_is_nan_of_fin hxF (by assumption)
              · tactic =>
                  have hlt : fcmpLeaf .lt .d xUnc loJ = true := (by assumption);
                  simp only [hlt, ↓reduceIte]
              · tactic =>
                  have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                  have hgt : fcmpLeaf .gt .d xUnc hiJ = true := by assumption
                  simp only [hltF, hgt, Bool.false_eq_true, ↓reduceIte]
              · tactic =>
                  have hltF : fcmpLeaf .lt .d xUnc loJ = false := by assumption
                  have hgtF : fcmpLeaf .gt .d xUnc hiJ = false := by assumption
                  simp only [hltF, hgtF, Bool.false_eq_true, ↓reduceIte]
          · peel_blocks; sym =>
              fsteps_nogrp
              tactic =>
                have hv : vsolvScalarProxStep cJ aJ lpJ lnJ loJ hiJ = cl := by
                  unfold vsolvScalarProxStep;
                    simp only [haGt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hxEq, hcl]
                rw [← hv]; exact hJprox

/-! ## 3. Main Elitist Inactive-Zero Identification WP (`bwen_vsolv_update_group_elitist_ident_wp`)
-/

private structure BoxP (P : Prop) : Prop where
  unbox : P

/-- Loop 2 WP for `bwen_vsolv_update_group_elitist_ident_wp` (`<= std3`, zero `maxHeartbeats`). -/
private theorem elit_ident_loop2_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 gw sG : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (T2 : Tier2DualGapRegime P)
    (gF : Fin P.effNg) {st : BwenVsolvStateStruct} {sb : VsolvBufs}
    {R : Mem 64 → Prop} {mem : Mem 64} {sInit : Fin P.effNg → Rat} {ε0 : Rat}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P) (hbL : sb.betaWs.length = P.p)
    (hrL : sb.rWs.length = P.n) (hcn2L : sb.cn2Ws.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hKind : P.gKind gF = .elitist) (hgwPos : 0 < P.gWeight gF)
    (hgwF : f64IsFinite gw = true) (hgwV : f64ValRat gw = P.gWeight gF)
    (hcn2 : ColNorm2Tier2Ok P sb.cn2Ws)
    (hβ0Fin : ∀ c : Fin P.p, f64IsFinite (sb.betaWs.getD c.val 0#64) = true)
    (hr0Fin : ∀ i : Fin P.n, f64IsFinite (sb.rWs.getD i.val 0#64) = true)
    (hr0Drift : ∀ i : Fin P.n,
      (f64ValRat (sb.rWs.getD i.val 0#64) - P.res (fun c =>
        f64ValRat (sb.betaWs.getD c.val 0#64)) i).abs ≤
        tier2DriftBound T2.R (P.g0 gF))
    (hHead0 : Tier2Headroom T2.R (P.g1 gF - P.g0 gF) 1 (fun c =>
      f64ValRat (sb.betaWs.getD c.val 0#64)) sInit)
    (_hε0NN : 0 ≤ ε0)
    (hObj0 : P.unifiedObj (fun c => f64ValRat (sb.betaWs.getD c.val 0#64)) sInit -
      P.unifiedObj T2.βstar T2.sStar ≤ ε0)
    (hBudget : ε0 + ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk ≤ T2.ε_ident)
    (hIdentFp : T2.E_ident_fp ≤ T2.δ_sc / 4)
    (hsGF : f64IsFinite sG = true) (hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
      sgDriftBound T2.R (P.g1 gF - P.g0 gF) 0)
    (hm0 : ElitIdentMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem)
    (hQ : BoxP (∀ (md : BitVec 64) (betaWs' rWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n →
      ElitIdentMem probPtr stPtr ps pb st sb betaWs' rWs' R ml →
      let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
      let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
        betaWs'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) →
      (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) →
      P.BoxFeas β' →
      (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) →
      (∀ i : Fin P.n,
        (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound T2.R (P.g1 gF)) →
      (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF → T2.βstar j = 0 → β' j = 0) →
      (∃ s' : Fin P.effNg → Rat, P.NormBounds β' s' ∧ (∀ g', g' ≠ gF → s' g' = sInit g') ∧
        P.unifiedObj β' s' ≤ P.unifiedObj β0 sInit +
          ((P.g1 gF - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk) →
      Q (md, ()) ml)) :
    wp Γ Q X (elitLoop2Sub probPtr stPtr ps.n g0 g1 gw sG) mem := by
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;
    have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hColX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heffEq : P.elitistEffWeight gF = P.gWeight gF := by
    unfold UnifiedProb.elitistEffWeight;
    rw [hKind]; rfl
  have hgwGt0 : fcmpLeaf .gt .d gw 0#64 = true :=
    (fcmpLeaf_gt_zero_iff hgwF).mpr (hgwV.symm ▸ hgwPos)
  let β0 : RVec P.p := fun c => f64ValRat (sb.betaWs.getD c.val 0#64)
  unfold elitLoop2Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [f64, i64, f64])
        (fun (sG2, j, _, ()) ml => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
          ∃ betaWsL rWsL : List (BitVec 64),
            betaWsL.length = P.p ∧ rWsL.length = P.n ∧
            ElitIdentMem probPtr stPtr ps pb st sb betaWsL rWsL R ml ∧
            let βL : RVec P.p := fun c => f64ValRat (betaWsL.getD c.val 0#64)
            (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j.toNat) →
              betaWsL.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
            (∀ c : Fin P.p, f64IsFinite (betaWsL.getD c.val 0#64) = true) ∧
            (∀ i : Fin P.n, f64IsFinite (rWsL.getD i.val 0#64) = true) ∧
            (∀ i : Fin P.n,
              (f64ValRat (rWsL.getD i.val 0#64) - P.res βL i).abs ≤ tier2DriftBound T2.R j.toNat) ∧
            f64IsFinite sG2 = true ∧ 0 ≤ f64ValRat sG2 ∧
            (f64ValRat sG2 - P.blockL1 gF βL).abs ≤ sgDriftBound T2.R (P.g1 gF - P.g0 gF) (j.toNat -
              P.g0 gF) ∧
            (∀ k : Fin P.p, P.g0 gF ≤ k.val → k.val < j.toNat → T2.βstar k = 0 → βL k = 0) ∧
            ∃ sL : Fin P.effNg → Rat,
              (∀ g', g' ≠ gF → sL g' = sInit g') ∧
              Tier2Headroom T2.R (P.g1 gF - j.toNat) 1 βL sL ∧
              P.unifiedObj βL sL ≤ P.unifiedObj β0 sInit +
                ((j.toNat - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk)
        (fun (_, j, _, ()) _ => P.g1 gF - j.toNat)
        (fun J2 hJ2 => by
          sym =>
            fsteps
            tactic =>
              refine ⟨hg0Eq ▸ Nat.le_refl _, hg0Eq.symm ▸ Nat.le_of_lt hg01, sb.betaWs, sb.rWs, hbL,
                hrL, hm0,
                fun _ _ => rfl, hβ0Fin, hr0Fin, hg0Eq.symm ▸ hr0Drift, hsGF, hsGNN,
                by rw [hg0Eq, Nat.sub_self]; exact hsGErr, fun _ h1 h2 _ => by omega,
                sInit, fun _ _ => rfl, hg0Eq.symm ▸ hHead0, ?_⟩
              rw [hg0Eq, Nat.sub_self]; grind)
        (fun J2 (sG2, j, maxDiff, ()) ml hinv2 ih2 => ?_)
      rcases hinv2 with ⟨hjGe, hjLe, betaWsL, rWsL, hbLL, hrLL, hmL, hLoc, hβFin, hrFin, hrDrift,
        hsG2F, hsG2NN, hsG2Err, hIdentPrev, sL, hsLEq, hHeadL, hObjL⟩
      let βL : RVec P.p := fun c => f64ValRat (betaWsL.getD c.val 0#64)
      have hL2 := elitIdent_view_loop2 hmL; clear hm0
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLt : j.toNat < P.g1 gF := hg1Eq ▸ (by assumption)
            have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
            let jF : Fin P.p := ⟨j.toNat, hjp⟩
            have hβBd : ∀ c : Fin P.p, (βL c).abs ≤ T2.R.M_β := fun c =>
              tier2Headroom_abs_le hHeadL c
            have holdEq : betaWsL[j.toNat]'(by omega) = betaWsL.getD jF.val 0#64 :=
              getElem_eq_getD betaWsL 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            -- Compute `sOther = max(0.0, sG2 - |betaWsL[j]|)` (outer `gw > 0.0` already auto-taken
            -- via `hgwGt0`)
            refine wp_join_same_eb (ts := [f64])
              (fun (sOther, ()) => f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
                (f64ValRat sOther - P.elitistOtherL1 gF βL jF).abs ≤
                  sgDriftBound T2.R (P.g1 gF - P.g0 gF) (jF.val - P.g0 gF) +
                    2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * T2.R.M_β + eta64 ∧
                (f64ValRat sOther - P.elitistOtherL1 gF βL jF).abs ≤ T2.R.δ_sg)
              (fun JsO hJsO => ?_) (fun _ (sOther, ()) ⟨hsOF, hsONN, hsOErr1, hsOErr⟩ => ?_)
            · clear hL2 hmL
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i hrawRel
                  refine wp_join_same_eb (ts := [f64])
                    (fun (cl, ()) => cl = if fcmpLeaf .lt .d r 0#64 then 0#64 else r)
                    (fun Jcl hJcl => ?_) (fun _ (cl, ()) hcl => ?_)
                  · sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hlt : fcmpLeaf .lt .d r 0#64 = true := (by assumption);
                          simp only [hlt, ↓reduceIte]; rfl
                      · tactic =>
                          have hlt : fcmpLeaf .lt .d r 0#64 = false := (by assumption);
                          simp only [hlt, Bool.false_eq_true, ↓reduceIte]
                  · peel_blocks; sym =>
                      fsteps_nogrp
                      tactic =>
                        have hsub := elitist_s_other_pure T2.R gF hjGe hjLt
                          (show jF.val - P.g0 gF < P.g1 gF - P.g0 gF by dsimp only [jF]; omega)
                          hβBd hsG2F hsG2NN hsG2Err (hβFin jF) rfl
                        rw [holdEq] at hrawRel
                        have hrawEq := floatResultRel_eq_pack_of_res_not_nan hrawRel hsub.1
                        rw [hcl, hrawEq]; exact hsub.2.2
            · peel_blocks
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hcn2G : sb.cn2Ws[j.toNat]'(by omega) = sb.cn2Ws.getD jF.val 0#64 :=
                    getElem_eq_getD sb.cn2Ws 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hrhoG : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD jF.val 0#64 :=
                    getElem_eq_getD pb.rhoWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hlpG : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD jF.val 0#64 :=
                    getElem_eq_getD pb.lpWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hlnG : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD jF.val 0#64 :=
                    getElem_eq_getD pb.lnWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hloG : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD jF.val 0#64 :=
                    getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hhiG : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD jF.val 0#64 :=
                    getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  rename_i a1 ha1Rel haJRel; revert r haJRel; intro aJ haJRel
                  refine dot_elitIdent_wp hDot rfl hmL hVal hjp hrLL fun dotVal hdotSpec => ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i lj2b hlj2bRel cJ hcJRel addL1 haddL1Rel lpEff hlpEffRel hlnEffRel
                      revert r hlnEffRel; intro lnEff hlnEffRel
                      rw [hcn2G, hrhoG] at ha1Rel; rw [hcn2G, holdEq] at hlj2bRel
                      rw [hlpG] at hlpEffRel; rw [hlnG] at hlnEffRel
                      have hCj := hCoord jF
                      have hdotPre := tier2_dot_precond_corr T2.R (j :=
                        jF) (Nat.le_of_lt hjp) hβBd hrDrift
                      have ⟨hdotF, hdotErr⟩ := hdotSpec hrFin hdotPre.2.1
                      have hStep :=
                        elitist_coord_step_pure T2.R gF (Or.inr (Or.inl hKind)) jF hjGe hjLt
                        hcn2 hβFin hrFin hrDrift hHeadL hgwF (hgwV.trans heffEq.symm) hsOF hsONN
                        (fun _ =>
                          hsOErr) hCj.2.2.2.2.1 hCj.2.2.2.2.2.1 hCj.1 hCj.2.1 hCj.2.2.1 hCj.2.2.2.1
                        hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2 (fun i => hColX i jF) hdotF hdotErr
                      rcases hStep with ⟨hOps, hProxGood, hNewF, hNewBd,
                        ⟨sL', hsL'Eq, hHead', hObjStep, _⟩, hDiffStep⟩
                      have ha1Eq := floatResultRel_eq_pack_of_res_not_nan ha1Rel hOps.1
                      rw [ha1Eq] at haJRel
                      have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel hOps.2.2.1
                      have hlj2bEq := floatResultRel_eq_pack_of_res_not_nan hlj2bRel hOps.2.2.2.1
                      rw [hlj2bEq] at hcJRel
                      have hcJEq := floatResultRel_eq_pack_of_res_not_nan hcJRel hOps.2.2.2.2.2.1
                      have haddEq :=
                        floatResultRel_eq_pack_of_res_not_nan haddL1Rel hOps.2.2.2.2.2.2.1
                      rw [haddEq] at hlpEffRel hlnEffRel
                      have hlpEq :=
                        floatResultRel_eq_pack_of_res_not_nan hlpEffRel hOps.2.2.2.2.2.2.2.2.1
                      have hlnEq :=
                        floatResultRel_eq_pack_of_res_not_nan hlnEffRel hOps.2.2.2.2.2.2.2.2.2
                      let newB :=
                        vsolvScalarProxStep cJ aJ lpEff lnEff (pb.loWs.getD jF.val 0#64)
                        (pb.hiWs.getD jF.val 0#64)
                      have hNewZero : T2.βstar jF = 0 → newB = 0#64 := fun hZero => by
                        have hObjNow : P.unifiedObj βL sL - P.unifiedObj T2.βstar T2.sStar ≤
                          T2.ε_ident := by
                          have h1 : ((j.toNat - P.g0 gF : Nat) : Rat) ≤
                            ((P.g1 gF - P.g0 gF : Nat) : Rat) :=
                            Rat.natCast_le_natCast.mpr (by omega)
                          have h2 := Rat.mul_le_mul_of_nonneg_right h1 T2.R.E_step_blk_nonneg; grind
                        have hβNear := t2_near_of_obj_le_ident T2 hHeadL.1 hHeadL.2.1 hObjNow
                        have hcErr :=
                          t2_coord_cJ_err T2.R jF (Nat.le_of_lt hjp) hcn2 hβFin hβBd hrDrift hdotF
                          hdotErr
                          hOps.2.2.2.2.1 hProxGood.1
                        have hlpErr :=
                          t2_elit_lam_err T2.R gF jF hβBd hgwF hgwV hgwPos hsOF hsONN hsOErr
                          hCj.1 hCj.2.1 (P.hlamPos jF) (T2.R.hlam jF).1 hOps.2.2.2.2.2.2.2.1
                            hProxGood.2.2.2.1
                        have hlnErr :=
                          t2_elit_lam_err T2.R gF jF hβBd hgwF hgwV hgwPos hsOF hsONN hsOErr
                          hCj.2.2.1 hCj.2.2.2.1 (P.hlamNeg jF) (T2.R.hlam jF).2 hOps.2.2.2.2.2.2.2.1
                            hProxGood.2.2.2.2.1
                        dsimp only [newB]; rw [hcJEq, haJEq, hlpEq, hlnEq]
                        exact t2_elitist_inactive_prox_eq_zero T2 gF hKind hgwPos jF hjGe hjLt hZero
                          hβNear hIdentFp
                          hProxGood.1 hProxGood.2.2.2.1 hProxGood.2.2.2.2.1 hCj.2.2.2.2.2.2.1
                            hCj.2.2.2.2.2.2.2
                          hcErr hlpErr hlnErr
                      refine wp_join_same_eb (ts := [f64]) (fun (nb, ()) => nb = newB)
                        (fun Jpr hJpr => by
                          clear hL2 hmL; rw [hloG, hhiG]
                          exact elit_ident_prox_wp (hcJEq.symm ▸ haJEq.symm ▸ hlpEq.symm ▸
                            hlnEq.symm ▸ hProxGood)
                            (hJpr (newB, ()) rfl))
                        (fun _ (nb, ()) hnbEq => ?_)
                      peel_blocks; subst hnbEq
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i hdiffRel; revert r hdiffRel; intro diff hdiffRel
                          rw [holdEq] at hdiffRel
                          have hnewEq : newB = vsolvScalarProxStep
                              (f64Add dotVal (f64Mul (sb.cn2Ws.getD jF.val 0#64)
                                (betaWsL.getD jF.val 0#64)))
                              (f64Add (f64Add (sb.cn2Ws.getD jF.val 0#64)
                                (pb.rhoWs.getD jF.val 0#64)) gw)
                              (f64Add (pb.lpWs.getD jF.val 0#64) (f64Mul gw sOther))
                              (f64Add (pb.lnWs.getD jF.val 0#64) (f64Mul gw sOther))
                              (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) := by
                            dsimp only [newB]; rw [hcJEq, haJEq, hlpEq, hlnEq]
                          have hdiffEq : diff = f64Sub newB (betaWsL.getD jF.val 0#64) :=
                            floatResultRel_eq_pack_of_res_not_nan hdiffRel
                              (hnewEq.symm ▸ hDiffStep.1)
                          have hdiffF : f64IsFinite diff = true :=
                            hdiffEq.symm ▸ hnewEq.symm ▸ hDiffStep.2.1
                          have hnewF' : f64IsFinite newB = true := hnewEq.symm ▸ hNewF
                          have hnewBd' : (f64ValRat newB).abs ≤ T2.R.M_β := by
                            have := hHead'.1; exact tier2Headroom_abs_le hHead' jF |> fun h => by
                              unfold setCoord at h; simp only [↓reduceIte] at h; rwa [hnewEq]
                          have hsGUpd := elitist_sg_update_pure T2.R gF hjGe hjLt
                            (show jF.val - P.g0 gF < P.g1 gF - P.g0 gF by dsimp only [jF]; omega)
                            hβBd hsOF hsONN hsOErr1 hsOErr hnewF' hnewBd'
                          refine wp_join_group (ts := [f64, f64])
                            (fun (sG', _, ()) ml' => ∃ betaWs' rWs' : List (BitVec 64),
                              betaWs'.length = P.p ∧ rWs'.length = P.n ∧
                              ElitIdentMem probPtr stPtr ps pb st sb betaWs' rWs' R ml' ∧
                              let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
                              (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j.toNat + 1) →
                                betaWs'.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
                              (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
                              (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) ∧
                              (∀ i : Fin P.n,
                                (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤
                                tier2DriftBound T2.R (j.toNat + 1)) ∧
                              f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
                              (f64ValRat sG' - P.blockL1 gF β').abs ≤ sgDriftBound T2.R (P.g1 gF -
                                P.g0 gF) (j.toNat + 1 - P.g0 gF) ∧
                              (∀ k : Fin P.p,
                                P.g0 gF ≤ k.val → k.val < j.toNat + 1 → T2.βstar k = 0 → β' k = 0) ∧
                              ∃ sN : Fin P.effNg → Rat,
                                (∀ g', g' ≠ gF → sN g' = sInit g') ∧
                                Tier2Headroom T2.R (P.g1 gF - (j.toNat + 1)) 1 β' sN ∧
                                P.unifiedObj β' sN ≤ P.unifiedObj β0 sInit +
                                  ((j.toNat + 1 - P.g0 gF : Nat) : Rat) * T2.R.E_step_blk)
                            (fun _ (sG', _, ()) ml' ⟨b', r', hb', hr', hm', h1, h2, h3, h4, h5, h6,
                              h7, h8, h9⟩ => by
                              sym =>
                                fsteps
                                · tactic =>
                                    have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                    bv64_add1_toNat j (by omega); rw [hj1]; omega
                                · tactic =>
                                    have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                      bv64_add1_toNat j (by omega)
                                    rw [hj1];
                                      exact ⟨by omega, by omega, b', r', hb', hr', hm', h1, h2, h3,
                                      h4, h5, h6, h7, h8, h9⟩)
                            (fun Jif hJif => ?_)
                          have hcastJ : ((j.toNat + 1 - P.g0 gF : Nat) : Rat) =
                            ((j.toNat - P.g0 gF : Nat) : Rat) + 1 := by
                            rw [show j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 by omega,
                              Rat.natCast_add]; rfl
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hdiffNe : fcmpLeaf .ne .d diff 0#64 = true := by assumption
                                have hdiffNZ : f64ValRat diff ≠ 0 := fun h0 => by
                                  have heq :=
                                    (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mp hdiffNe
                                  rw [f64ValRat_zero] at heq; exact heq h0
                                rename_i pk hpk hpkLen hm1
                                have hpkEq : pk = betaWsL.set jF.val newB := hpk
                                have hm1E : ElitIdentMem probPtr stPtr ps pb st sb pk rWsL R _ :=
                                  elitIdent_of_loop2 (sep_cast hm1 (by sep_perm))
                                refine axpy_elitIdent_wp hAxpy rfl hm1E hVal hjp hrLL fun rWs' m2
                                  hrL' hm2 hFma => ?_
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_same_eb (ts := [f64])
                                      (fun (sG', ()) =>
                                        sG' = f64Add sOther (newB &&& 0x7FFFFFFFFFFFFFFF#64))
                                      (fun Jsg hJsg => by
                                        sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            exact floatResultRel_eq_pack_of_res_not_nan
                                              (by assumption) hsGUpd.1)
                                      (fun _ (sG', ()) hsG'Eq => ?_)
                                    peel_blocks; subst hsG'Eq
                                    sym =>
                                      fsteps_nogrp
                                      fjoin_same
                                      · fsteps
                                        tactic =>
                                          have hβ'Eq : (fun c : Fin P.p =>
                                            f64ValRat (pk.getD c.val 0#64)) =
                                            setCoord βL jF (f64ValRat newB) := by
                                            funext c; rw [hpkEq]; unfold setCoord;
                                              by_cases hc : c = jF
                                            · subst hc; simp only [↓reduceIte];
                                                rw [getD_set_self betaWsL jF.val newB 0#64
                                                (by omega)]
                                            · have hne : c.val ≠ jF.val := fun h => hc (Fin.ext h)
                                              simp only [hc, ↓reduceIte];
                                                rw [getD_set_ne betaWsL jF.val c.val newB 0#64 hne]
                                          have hr'Drift : ∀ i : Fin P.n,
                                            f64IsFinite (rWs'.getD i.val 0#64) = true ∧
                                              (f64ValRat (rWs'.getD i.val 0#64) - P.res (fun c =>
                                                f64ValRat (pk.getD c.val 0#64)) i).abs ≤
                                                tier2DriftBound T2.R (j.toNat + 1) := by
                                            intro i
                                            have hfma := hFma i (by
                                              dsimp only [Arg.val];
                                              rwa [f64IsFinite_fneg]) (hrFin i)
                                            have hd := hDiffStep.2.2.2 i
                                            rw [← hnewEq, ← hdiffEq] at hd;
                                              simp only [hdiffNZ, ↓reduceIte] at hd
                                            rw [hβ'Eq, hfma]; exact hd
                                          refine ⟨pk, rWs', by omega, hrL', hm2, ?_, ?_, fun i =>
                                            (hr'Drift i).1, fun i => (hr'Drift i).2,
                                            hsGUpd.2.1, hsGUpd.2.2.1, ?_, ?_, sL', fun g' hg' =>
                                              (hsL'Eq g' hg').trans (hsLEq g' hg'), ?_, ?_⟩
                                          · intro c hc;
                                              rw [hpkEq,
                                              getD_set_ne betaWsL jF.val c.val newB 0#64
                                              (by dsimp only [jF]; omega)]
                                            exact hLoc c (by omega)
                                          · intro c; rw [hpkEq]; by_cases hcj : c.val = jF.val
                                            · rw [hcj,
                                                getD_set_self betaWsL jF.val newB 0#64 (by omega)];
                                                exact hnewF'
                                            · rw [getD_set_ne betaWsL jF.val c.val newB 0#64 hcj];
                                                exact hβFin c
                                          · rw [hβ'Eq,
                                              show j.toNat + 1 - P.g0 gF = (jF.val - P.g0 gF) +
                                              1 by dsimp only [jF]; omega]; exact hsGUpd.2.2.2
                                          · intro k hk0 hk1 hkZ
                                            change (fun c : Fin P.p =>
                                              f64ValRat (pk.getD c.val 0#64)) k = 0
                                            rw [hβ'Eq]; unfold setCoord; by_cases hkj : k = jF
                                            · subst hkj;
                                                simp only [↓reduceIte, hNewZero hkZ, f64ValRat_zero]
                                            · simp only [hkj, ↓reduceIte];
                                                have hne : k.val ≠ j.toNat := fun h =>
                                                hkj (Fin.ext h)
                                              exact hIdentPrev k hk0 (by omega) hkZ
                                          · rw [hβ'Eq, hnewEq]; exact hHead'
                                          · rw [hβ'Eq, hnewEq, hcastJ]; grind
                                      · fsteps
                            · tactic =>
                                have hdiffF0 : fcmpLeaf .ne .d diff 0#64 = false := by assumption
                                have hdiffZ : f64ValRat diff = 0 := by
                                  by_cases hz : f64ValRat diff = 0
                                  · exact hz
                                  · exfalso;
                                      have hc :=
                                      (fcmpLeaf_eq_rat_ne hdiffF f64IsFinite_zero).mpr
                                      (by rw [f64ValRat_zero]; exact hz)
                                    rw [hc] at hdiffF0; cases hdiffF0
                                have hsameV : f64ValRat newB = βL jF :=
                                  (hnewEq.symm ▸ hDiffStep.2.2.1).mp (hdiffEq ▸ hdiffZ)
                                have hβ'Eq : βL = setCoord βL jF (f64ValRat newB) := by
                                  funext c; unfold setCoord; by_cases hc : c = jF; subst hc;
                                    simp [hsameV]; simp [hc]
                                have hr'Drift : ∀ i : Fin P.n,
                                  (f64ValRat (rWsL.getD i.val 0#64) - P.res βL i).abs ≤
                                  tier2DriftBound T2.R (j.toNat + 1) := by
                                  intro i; have hd := hDiffStep.2.2.2 i
                                  rw [← hnewEq, ← hdiffEq] at hd;
                                    simp only [hdiffZ, ↓reduceIte] at hd; rw [hβ'Eq]; exact hd.2
                                refine ⟨betaWsL, rWsL, hbLL, hrLL, hmL, fun c hc =>
                                  hLoc c (by omega), hβFin, hrFin, hr'Drift,
                                  hsG2F, hsG2NN,
                                    Rat.le_trans hsG2Err (sgDriftBound_mono T2.R (by omega)), ?_,
                                  sL', fun g' hg' => (hsL'Eq g' hg').trans (hsLEq g' hg'), ?_, ?_⟩
                                · intro k hk0 hk1 hkZ; by_cases hkj : k = jF
                                  · subst hkj; change βL jF = 0;
                                      rw [← hsameV, hNewZero hkZ, f64ValRat_zero]
                                  · have hne : k.val ≠ j.toNat := fun h => hkj (Fin.ext h);
                                      exact hIdentPrev k hk0 (by omega) hkZ
                                · change Tier2Headroom T2.R (P.g1 gF - (j.toNat + 1)) 1 βL sL';
                                    rw [hβ'Eq, hnewEq]; exact hHead'
                                · change P.unifiedObj βL sL' ≤ _; rw [hβ'Eq, hnewEq, hcastJ]; grind
        · tactic =>
            have hjEq : j.toNat = P.g1 gF := by
              have hnot : ¬j.toNat < g1.toNat := (by assumption);
              omega
            rw [hjEq] at hLoc hrDrift hIdentPrev hHeadL hObjL
            exact hQ.unbox maxDiff betaWsL rWsL ml hbLL hrLL hmL hLoc hβFin hHeadL.1 hrFin hrDrift
              hIdentPrev
              ⟨sL, hHeadL.2.1, hsLEq, hObjL⟩

/-- **Tier-2 Inactive-Zero Identification WP for `bwen_vsolv_update_group_elitist` (`<= std3`,
zero `maxHeartbeats` overrides).** -/
public theorem bwen_vsolv_update_group_elitist_ident_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupElitistIdentSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_elitist_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, T2, st, sb, R, hg, sInit, ε0, hm, hVal, hWf,
      hKind, hgwPos, hcn2, hβ0Fin, hr0Fin, hr0Drift, hHead0, hε0NN, hObj0, hBudget, hIdentFp, hQ⟩
  unfold Func.wp bwen_vsolv_update_group_elitist_body; dsimp only
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  have hpM := P.hp.2; have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hg01 : P.g0 gF < P.g1 gF := P.hgPtrMono gF; have hg1p : P.g1 gF ≤ P.p := P.g1_le_p gF
  have hngPos := T2.hngPos; have hPng := hVal.2.2.1
  have hngNe : ps.nGroups ≠ 0#64 := fun h => by
    have h0 : ps.nGroups.toNat = 0 := (by rw [h]; rfl);
    omega
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hQBox : BoxP _ := ⟨fun md b' r' ml hb' hr' hm' h1 h2 h3 h4 h5 h6 h7 =>
    hQ md { sb with betaWs := b', rWs := r' } ml rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbtL, hrtL⟩ hm' h1 h2 h3 h4 h5 h6 h7⟩
  clear hQ
  have hm0 : ElitIdentMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs R mem := hm
  have hHdr0 := elitIdent_view_hdr hm0; simp only [hngNe, ↓reduceIte] at hHdr0; clear hm
  have hLens := valid_grp_lens hVal hg hngNe
  have hGpos := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hngPos).2 gF
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g0 gF)
        (fun _ _ => by
          sym =>
          fsteps_nogrp;
          tactic =>
          rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat) (j :=
          g.toNat) (by omega) rfl]; exact hLens.2.2.2.2.2.2.1)
        (fun _ (g0, ()) hg0 => ?_)
      peel_blocks; dsimp only at hg0
      refine wp_join_same_eb (ts := [i64]) (fun xs => xs.1.toNat = P.g1 gF)
        (fun _ _ => by
          have hg1N : (g + 1).toNat = g.toNat + 1 := hLens.2.2.2.2.2.1
          sym =>
            fsteps_nogrp;
            tactic =>
            rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 (i := g.toNat + 1) (j :=
            g.toNat + 1) (by omega) rfl]; exact hLens.2.2.2.2.2.2.2)
        (fun _ (g1, ()) hg1 => ?_)
      peel_blocks; dsimp only at hg1
      refine wp_join_same_eb (ts := [i32]) (fun xs => xs.1 ≠ 0#32)
        (fun _ _ => by
          sym =>
            fsteps_nogrp; tactic =>
            intro h0; have hkd := hGpos.1
            rw [getElem_eq_getD pb.gKindWs 0#32 (i := g.toNat) (j := g.toNat) (by omega) rfl] at h0
            rw [h0, hKind] at hkd; simp [decodeBlockKind] at hkd)
        (fun _ (kd, ()) hkdNe => ?_)
      peel_blocks; dsimp only at hkdNe
      refine wp_join_same_eb (ts := [f64]) (fun xs =>
        f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_eb (ts := [f64]) (fun xs =>
                f64IsFinite xs.1 = true ∧ f64ValRat xs.1 = P.gWeight gF)
                (fun _ _ => by
                  sym =>
                  fsteps_nogrp;
                  tactic =>
                  rw [getElem_eq_getD pb.gWws 0#64 (i := g.toNat) (j := g.toNat) (by omega) rfl];
                  exact hGpos.2)
                (fun _ (gw, ()) hgw => by peel_blocks; sym => fsteps; tactic => exact hgw))
        (fun _ (gw, ()) ⟨hgwF, hgwV⟩ => ?_)
      peel_blocks; dsimp only at hgwF hgwV
      have hgwGt0 : fcmpLeaf .gt .d gw 0#64 = true :=
        (fcmpLeaf_gt_zero_iff hgwF).mpr (hgwV.symm ▸ hgwPos)
      have hβ0Bd : ∀ c : Fin P.p, (f64ValRat (sb.betaWs.getD c.val 0#64)).abs ≤ T2.R.M_β :=
        fun c => tier2Headroom_abs_le hHead0 c
      refine wp_join_same_eb (ts := [f64, i64])
        (fun (sG, _, ()) => f64IsFinite sG = true ∧ 0 ≤ f64ValRat sG ∧
          (f64ValRat sG - P.blockL1 gF (fun c => f64ValRat (sb.betaWs.getD c.val 0#64))).abs ≤
            sgDriftBound T2.R (P.g1 gF - P.g0 gF) 0)
        (fun Jsg1 hJsg1 => ?_) (fun _ (sG, _, ()) ⟨hsGF, hsGNN, hsGErr⟩ => ?_)
      · sym =>
          fsteps_nogrp
          ftactic =>
            have hBeta := elitIdent_view_beta hm0; clear hHdr0
            refine wp_loop_inv_same (ts := [f64, i64])
              (fun (sG1, j, ()) => P.g0 gF ≤ j.toNat ∧ j.toNat ≤ P.g1 gF ∧
                f64IsFinite sG1 = true ∧ 0 ≤ f64ValRat sG1 ∧
                (f64ValRat sG1 - rangeSum (P.g0 gF) j.toNat (fun c : Fin P.p =>
                  (f64ValRat (sb.betaWs.getD c.val 0#64)).abs)).abs ≤
                  (ratPow (1 + u64) (j.toNat - P.g0 gF) -
                    1) * (((j.toNat - P.g0 gF : Nat) : Rat) * T2.R.M_β))
              (fun (_, j, ()) => P.g1 gF - j.toNat)
              (fun J1 hJ1 => by
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨hg0 ▸ Nat.le_refl _, hg0.symm ▸ Nat.le_of_lt hg01, f64IsFinite_zero,
                      by rw [show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero]; decide, ?_⟩
                    rw [hg0, Nat.sub_self, ratPow_zero, rangeSum_empty,
                      show f64ValRat (0 : BitVec 64) = 0 from f64ValRat_zero,
                      show (0 - 0 : Rat).abs = 0 by unfold Rat.abs; grind]; grind)
              (fun J1 xs hinv1 ih1 => ?_)
            rcases xs with ⟨sG1, j, ⟨⟩⟩
            dsimp only at hinv1
            rcases hinv1 with ⟨hjGe, hjLe, hf1, hnn1, he1⟩
            sym =>
              fsteps
              · tactic =>
                  have hjLt : j.toNat < P.g1 gF := hg1 ▸ (by assumption);
                  have h1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega); rw [h1];
                  omega
              · tactic =>
                  have hjLt : j.toNat < P.g1 gF := hg1 ▸ (by assumption)
                  have h1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                  have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
                  have hbG : sb.betaWs[j.toNat]'(by omega) = sb.betaWs.getD j.toNat 0#64 :=
                    getElem_eq_getD sb.betaWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
                  have hst := elitist_loop1_step_pure T2.R (g0 := P.g0 gF) (j := j.toNat) (k :=
                    j.toNat - P.g0 gF)
                    (by omega) hjp (by omega) hβ0Bd hf1 hnn1 he1 (hβ0Fin ⟨j.toNat, hjp⟩) rfl
                  have hsG1'Rel : floatResultRel .d (UnpackedFloat.add .binary64
                    (unpackFloat .d sG1)
                      (unpackFloat .d ((sb.betaWs.getD j.toNat 0#64) &&& 0x7FFFFFFFFFFFFFFF#64)))
                        r := by
                    rw [← hbG]; exact (by assumption)
                  have hsG1'Eq := floatResultRel_eq_pack_of_res_not_nan hsG1'Rel hst.1
                  rw [h1, hsG1'Eq, show j.toNat + 1 - P.g0 gF = (j.toNat - P.g0 gF) + 1 by omega]
                  exact ⟨by omega, by omega, hst.2⟩
              · tactic =>
                  have hjEq : j.toNat = P.g1 gF := by
                    have hnot : ¬j.toNat < g1.toNat := (by assumption); omega
                  rw [hjEq] at he1
                  exact ⟨hf1, hnn1,
                    Rat.le_trans he1 (elitist_loop1_to_sgDrift T2.R (P.blockSize_le_p gF))⟩
      · peel_blocks; dsimp only
        exact elit_ident_loop2_wp T2 gF hDot hAxpy hVal hbL hrL hcn2L hg0 hg1 hKind hgwPos hgwF hgwV
          hcn2 hβ0Fin hr0Fin hr0Drift hHead0 hε0NN hObj0 hBudget hIdentFp hsGF hsGNN hsGErr hm0
            hQBox

#assert_std3 t2_coord_cJ_err
#assert_std3 bwen_vsolv_update_group_elitist_ident_wp

end

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Tier2ElitIdentWp
