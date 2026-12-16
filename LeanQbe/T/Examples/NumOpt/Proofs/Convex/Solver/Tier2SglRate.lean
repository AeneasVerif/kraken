/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2SglBisectRate
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.Tier2SglRate`: Rate-Refined WP for `bwen_vsolv_update_group_sgl` (`<= std3`)

Refines `bwen_vsolv_update_group_sgl` (`bwen_verified_solver.h:658-765`, `<= std3`) to deliver
the unified `Tier2GroupStepOk` postcondition for all `GROUP_SGL` blocks (`gw = 0`, singleton
`g1 - g0 = 1`, zero-`X_g` `Lg = 0`, closed-form `uniform_unb`, `zero_in_box ∧ s_norm ≤ gw`, and
general 52-step bisection `t_star`). Re-exports `Tier2SglBisectRate`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.VerifiedSolveCore
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglAssemble
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBisectMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglBranchMath
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglTStarMath
open LeanQbe.T.Examples.GrindCheckers.Common
open Float.Model
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Loop-1 / Loop-2 Invariants & Four-Branch Assembly Helpers -/

private def sglLoop2NbWord (pb : ProbBufs) (LgW gwW : BitVec 64) (unif : Bool)
    (scale tStar : BitVec 64) (betaWs0 gradWs : List (BitVec 64)) (j : Nat) : BitVec 64 :=
  if unif then
    f64Mul scale (sglSoftFl (sglZjWord LgW betaWs0 gradWs j)
      (pb.lpWs.getD j 0#64) (pb.lnWs.getD j 0#64))
  else if fcmpLeaf .gt .d tStar 0#64 then
    sglXFlWord pb LgW gwW tStar betaWs0 gradWs j
  else
    ivClamp0 (pb.loWs.getD j 0#64) (pb.hiWs.getD j 0#64)

private def SglStepPre (P : UnifiedProb) (gF : Fin P.effNg) (R : Tier2BlockRegime P)
    (sInit : Fin P.effNg → Rat) (cn2Ws gfrobWs betaWs0 rWs0 : List (BitVec 64)) : Prop :=
  P.gKind gF = .groupSgl ∧ 0 < P.gWeight gF ∧ 2 ≤ P.g1 gF - P.g0 gF ∧
  ColNorm2Tier2Ok P cn2Ws ∧ GrpFrobOk P R.M_X gfrobWs ∧
  (∀ c : Fin P.p, f64IsFinite (betaWs0.getD c.val 0#64) = true) ∧
  (∀ i : Fin P.n, f64IsFinite (rWs0.getD i.val 0#64) = true) ∧
  (∀ i : Fin P.n, (f64ValRat (rWs0.getD i.val 0#64) -
    P.res (fun c => f64ValRat (betaWs0.getD c.val 0#64)) i).abs ≤
    tier2DriftBound R (P.g0 gF)) ∧
  Tier2Headroom R (P.g1 gF - P.g0 gF) 1 (fun c => f64ValRat (betaWs0.getD c.val 0#64)) sInit

/-- Unified postcondition for `Tier2GroupStepOk` body (matching `Tier2RateHelpers`). -/
private def Tier2GroupStepTail (P : UnifiedProb) (gF : Fin P.effNg) (R : Tier2BlockRegime P)
    (s : Fin P.effNg → Rat) (betaWs betaWs' rWs' : List (BitVec 64)) : Prop :=
  let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
  let β' : RVec P.p := fun c => f64ValRat (betaWs'.getD c.val 0#64)
  (∀ c : Fin P.p, f64IsFinite (betaWs'.getD c.val 0#64) = true) ∧
  P.BoxFeas β' ∧
  (∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true) ∧
  (∀ i : Fin P.n, (f64ValRat (rWs'.getD i.val 0#64) - P.res β' i).abs ≤
    tier2DriftBound R (P.g1 gF)) ∧
  ∃ (s' : Fin P.effNg → Rat) (wBlk : RVec P.p) (sw_g : Rat),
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
          2 * R.M_w * (R.T0_sgl / pow2Nat 100)

/-- Per-coordinate safety & non-NaN precondition for Loop 2 at index `j`. -/
private def SglLoop2CoordReady (pb : ProbBufs) (LgW gwW : BitVec 64) (unif : Bool)
    (scale tStar : BitVec 64) (betaWs0 gradWs : List (BitVec 64)) (j : Nat) : Prop :=
  let zj := sglZjWord LgW betaWs0 gradWs j
  let lpJ := pb.lpWs.getD j 0#64
  let lnJ := pb.lnWs.getD j 0#64
  let rhoJ := pb.rhoWs.getD j 0#64
  let loJ := pb.loWs.getD j 0#64
  let hiJ := pb.hiWs.getD j 0#64
  (unif = true →
    (UnpackedFloat.mul .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (betaWs0.getD j 0#64))).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Mul LgW (betaWs0.getD j 0#64)))
      (unpackFloat .d (gradWs.getD j 0#64))).isNaN = false ∧
    f64IsFinite zj = true ∧
    (f64ValRat lpJ < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpJ)).isNaN = false) ∧
    (f64ValRat zj < -f64ValRat lnJ →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnJ)).isNaN = false) ∧
    (UnpackedFloat.mul .binary64 (unpackFloat .d scale)
      (unpackFloat .d (sglSoftFl zj lpJ lnJ))).isNaN = false) ∧
  (unif = false → fcmpLeaf .gt .d tStar 0#64 = true →
    (UnpackedFloat.mul .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (betaWs0.getD j 0#64))).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Mul LgW (betaWs0.getD j 0#64)))
      (unpackFloat .d (gradWs.getD j 0#64))).isNaN = false ∧
    (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d tStar)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rhoJ)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d (f64Add LgW rhoJ))
      (unpackFloat .d (f64Div gwW tStar))).isNaN = false ∧
    ProxInputsOptGoodOrInf zj
      (f64Add (f64Add LgW rhoJ) (f64Div gwW tStar)) lpJ lnJ loJ hiJ)

/-- Complete pre-Loop-2 bridge: proves `|nbW j| ≤ R.M_β` AND `Tier2GroupStepTail` for any Loop 2
output agreeing with `nbW` on `[g0, g1)`. -/
private def SglLoop2Ready (P : UnifiedProb) (gF : Fin P.effNg) (pb : ProbBufs)
    (cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64))
    (LgW gwW : BitVec 64) (unif : Bool) (scale tStar : BitVec 64) : Prop :=
  let nbW := sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs
  ∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
    SglStepPre P gF R sInit cn2Ws gfrobWs betaWs0 rWs0 →
    (∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      f64IsFinite (nbW j.val) = true ∧ (f64ValRat (nbW j.val)).abs ≤ R.M_β ∧
      SglLoop2CoordReady pb LgW gwW unif scale tStar betaWs0 gradWs j.val) ∧
    (∀ betaEnd rEnd : List (BitVec 64),
      (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
        betaEnd.getD c.val 0#64 = betaWs0.getD c.val 0#64) →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        f64IsFinite (betaEnd.getD c.val 0#64) = true ∧
        f64ValRat (betaEnd.getD c.val 0#64) = f64ValRat (nbW c.val)) →
      (∀ i : Fin P.n, f64IsFinite (rEnd.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, (f64ValRat (rEnd.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaEnd.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g1 gF)) →
      Tier2GroupStepTail P gF R sInit betaWs0 betaEnd rEnd)

/-- Loop-1 mathematical invariant on `[g0, hi)` whenever `Lg > 0`. -/
private def SglLoop1MathInv (P : UnifiedProb) (gF : Fin P.effNg) (pb : ProbBufs)
    (cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64))
    (LgW sSq tHiSq : BitVec 64) (hi : Nat) : Prop :=
  ∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
    SglStepPre P gF R sInit cn2Ws gfrobWs betaWs0 rWs0 →
    fcmpLeaf .gt .d LgW 0#64 = true →
    let Lg := f64ValRat LgW
    let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
    let k := hi - P.g0 gF
    let sjVec : Fin P.p → BitVec 64 := fun c =>
      sglSoftFl (sglZjWord LgW betaWs0 gradWs c.val)
        (pb.lpWs.getD c.val 0#64) (pb.lnWs.getD c.val 0#64)
    let xInfVec : Fin P.p → BitVec 64 := fun c =>
      sglXInfWord pb LgW betaWs0 gradWs c.val
    let Ss := rangeSum (P.g0 gF) hi (fun c => ratSq (f64ValRat (sjVec c)))
    let St := rangeSum (P.g0 gF) hi (fun c => ratSq (f64ValRat (xInfVec c)))
    SglGradOk R gF LgW Lg betaWs0 gradWs hi ∧
    (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < hi →
      let zj := sglZjWord LgW betaWs0 gradWs c.val
      (f64ValRat (pb.lpWs.getD c.val 0#64) < f64ValRat zj →
        (UnpackedFloat.sub .binary64 (unpackFloat .d zj)
          (unpackFloat .d (pb.lpWs.getD c.val 0#64))).isNaN = false) ∧
      (f64ValRat zj < -f64ValRat (pb.lnWs.getD c.val 0#64) →
        (UnpackedFloat.add .binary64 (unpackFloat .d zj)
          (unpackFloat .d (pb.lnWs.getD c.val 0#64))).isNaN = false) ∧
      f64IsFinite (sjVec c) = true ∧
      (f64ValRat (sjVec c) -
        ratSoftAsym (P.lamPos c) (P.lamNeg c) (Lg * β c + P.corr β c)).abs ≤
        R.δ_z + u64 * (R.M_z + R.δ_z) ∧
      (f64ValRat (sjVec c)).abs ≤ (1 + u64) * (R.M_z + R.δ_z) ∧
      (f64ValRat (xInfVec c) - P.sglProxInfCoord Lg β c).abs ≤
        (R.δ_z + 12 * u64 * (R.M_z + R.δ_z)) / R.ρMin + eta64) ∧
    f64IsFinite sSq = true ∧ 0 ≤ f64ValRat sSq ∧
    0 ≤ Ss ∧ Ss ≤ (k : Rat) * pow2Z 920 ∧
    ratPow (1 - u64) (k + 1) * Ss - (k : Rat) * eta64 ≤ f64ValRat sSq ∧
    f64ValRat sSq ≤ ratPow (1 + u64) (k + 1) * Ss + (k : Rat) * (2 * eta64) ∧
    f64IsFinite tHiSq = true ∧ 0 ≤ f64ValRat tHiSq ∧
    0 ≤ St ∧ St ≤ (k : Rat) * pow2Z 920 ∧
    ratPow (1 - u64) (k + 1) * St - (k : Rat) * eta64 ≤ f64ValRat tHiSq ∧
    f64ValRat tHiSq ≤ ratPow (1 + u64) (k + 1) * St + (k : Rat) * (2 * eta64)

private theorem sgl_lg_bounds {P : UnifiedProb} {R : Tier2BlockRegime P} {gF : Fin P.effNg}
    {gfrobWs : List (BitVec 64)} (hgfrob : GrpFrobOk P R.M_X gfrobWs) :
    let LgW := gfrobWs.getD gF.val 0#64
    f64IsFinite LgW = true ∧ 0 ≤ f64ValRat LgW ∧
    rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ f64ValRat LgW ∧
    f64ValRat LgW ≤ R.L_max := by
  have ⟨hF, hGe, hLe⟩ := hgfrob.2 gF
  have hnn : 0 ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) :=
    rangeSum_nonneg fun j _ _ => normSq_nonneg (P.col j)
  exact ⟨hF, Rat.le_trans hnn hGe, hGe, Rat.le_trans hLe R.hLmaxGe⟩

/-- Branch A (`Lg == 0.0`): discharges `SglLoop2Ready` via `sgl_zeroX_assemble_pure`. -/
private theorem sgl_ready_zeroX {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64)} {scale : BitVec 64}
    (hLgNotGt : fcmpLeaf .gt .d (gfrobWs.getD gF.val 0#64) 0#64 = false) :
    SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64) false scale 0#64 := by
  intro R sInit hPre
  rcases hPre with ⟨hkind, _, _, _, hgfrob, hβ0Fin, _, _, hHead0⟩
  have ⟨hLgF, hLgNN, hLgGe, _⟩ := sgl_lg_bounds (gF := gF) hgfrob
  have hLg0 : f64ValRat (gfrobWs.getD gF.val 0#64) = 0 := by
    by_cases h0 : f64ValRat (gfrobWs.getD gF.val 0#64) = 0
    · exact h0
    · exfalso
      have hgt := (fcmpLeaf_gt_zero_iff hLgF).mpr (by grind)
      rw [hgt] at hLgNotGt; cases hLgNotGt
  have hzero0 : fcmpLeaf .gt .d (0#64 : BitVec 64) 0#64 = false := by decide
  have hasm := sgl_zeroX_assemble_pure R gF hkind (by rw [hLg0] at hLgGe; exact hLgGe) hHead0
  refine ⟨fun j hj0 hj1 => ?_, fun betaEnd rEnd hLoc hAg hrFin hrDrift => ?_⟩
  · have ⟨hclF, hclV⟩ := ivClamp0_valRat_eq_unifiedZeroClamp hVal j
    have heq : sglLoop2NbWord pb (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64)
        false scale 0#64 betaWs0 gradWs j.val =
        ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64) := by
      unfold sglLoop2NbWord; simp only [Bool.false_eq_true, hzero0, ↓reduceIte]
    rw [heq, hclV, ← optClamp_eq_unifiedZeroClamp P j]
    exact ⟨hclF, hasm.1 j hj0 hj1, ⟨(fun h => nomatch h), fun _ h => by rw [hzero0] at h; cases h⟩⟩
  · have hβEndFin : ∀ c : Fin P.p, f64IsFinite (betaEnd.getD c.val 0#64) = true := fun c => by
      by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
      · exact (hAg c hr.1 hr.2).1
      · rw [hLoc c hr]; exact hβ0Fin c
    have hLocV : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
        f64ValRat (betaEnd.getD c.val 0#64) = f64ValRat (betaWs0.getD c.val 0#64) :=
      fun c hc => congrArg f64ValRat (hLoc c hc)
    have hAgV : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        f64ValRat (betaEnd.getD c.val 0#64) = optClamp (P.lo c) (P.hi c) 0 := fun c hc0 hc1 => by
      have ⟨_, hv⟩ := hAg c hc0 hc1
      have heq : sglLoop2NbWord pb (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64)
          false scale 0#64 betaWs0 gradWs c.val =
          ivClamp0 (pb.loWs.getD c.val 0#64) (pb.hiWs.getD c.val 0#64) := by
        unfold sglLoop2NbWord; simp only [Bool.false_eq_true, hzero0, ↓reduceIte]
      rw [heq] at hv
      rw [hv, (ivClamp0_valRat_eq_unifiedZeroClamp hVal c).2, optClamp_eq_unifiedZeroClamp]
    have ⟨hBox, sw_g, hnb, hsEq, hsw, hwP, hsD, hObj, hDesc, hOpt⟩ :=
      hasm.2 (fun c => f64ValRat (betaEnd.getD c.val 0#64)) hLocV hAgV
    exact ⟨hβEndFin, hBox, hrFin, hrDrift,
      fun g' => if g' = gF then sw_g else sInit g',
      P.setBlock gF (fun c => f64ValRat (betaWs0.getD c.val 0#64)) (optZeroClamp P),
      sw_g, hnb, hsEq, hsw, hwP, hsD, hObj, hDesc, hOpt⟩

/-- Helper turning per-coordinate `nbW` box-feasibility + `≤ R.ε_sgl` accuracy into
`SglLoop2Ready` via `sgl_main_assemble_pure`. -/
private theorem sgl_ready_of_coord_err {P : UnifiedProb} (gF : Fin P.effNg) (pb : ProbBufs)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64)}
    {LgW gwW : BitVec 64} {unif : Bool} {scale tStar : BitVec 64}
    (hMain : ∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
      SglStepPre P gF R sInit cn2Ws gfrobWs betaWs0 rWs0 →
      let Lg := f64ValRat LgW
      let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
      let nbW := sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs
      0 ≤ Lg ∧ rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.colSq j) ≤ Lg ∧ Lg ≤ R.L_max ∧
      ∃ aEx bEx : Rat,
        0 ≤ aEx ∧ aEx < bEx ∧ bEx - aEx = R.T0_sgl / pow2Nat 100 ∧
        P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx ∧
        (0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx) ∧
        ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
          f64IsFinite (nbW j.val) = true ∧
          (loSat (P.lo j) (f64ValRat (nbW j.val)) ∧ hiSat (P.hi j) (f64ValRat (nbW j.val))) ∧
          (f64ValRat (nbW j.val) - P.sglProxCoord gF Lg β j bEx).abs ≤ R.ε_sgl ∧
          SglLoop2CoordReady pb LgW gwW unif scale tStar betaWs0 gradWs j.val) :
    SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs LgW gwW unif scale tStar := by
  intro R sInit hPre
  have hM := hMain R sInit hPre
  rcases hPre with ⟨hkind, _, _, _, _, hβ0Fin, _, _, hHead0⟩
  rcases hM with ⟨hLgNN, hLgGe, hLgLe, aEx, bEx, ha0, hab, hdiff, hbOk, haOk, hCoord⟩
  let Lg := f64ValRat LgW
  let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  let nbW := sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs
  let nbVec : RVec P.p := fun c => f64ValRat (nbW c.val)
  have hasm := sgl_main_assemble_pure R gF hkind hLgNN hLgGe hLgLe hHead0
    ha0 hab hdiff hbOk haOk (nbVec := nbVec)
    (fun c hc0 hc1 => (hCoord c hc0 hc1).2.1) (fun c hc0 hc1 => (hCoord c hc0 hc1).2.2.1)
  rcases hasm with ⟨hnbBd, hBox', hnb', hs'Eq, hsw, hwP, hsD, hObj, hDesc, hOpt⟩
  refine ⟨fun j hj0 hj1 =>
    ⟨(hCoord j hj0 hj1).1, hnbBd j hj0 hj1, (hCoord j hj0 hj1).2.2.2⟩,
    fun betaEnd rEnd hLoc hAg hrFin hrDrift => ?_⟩
  have hβEndFin : ∀ c : Fin P.p, f64IsFinite (betaEnd.getD c.val 0#64) = true := fun c => by
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · exact (hAg c hr.1 hr.2).1
    · rw [hLoc c hr]; exact hβ0Fin c
  have hβEndEq : (fun c : Fin P.p => f64ValRat (betaEnd.getD c.val 0#64)) =
      P.setBlock gF β nbVec := by
    funext c; unfold UnifiedProb.setBlock
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < P.g1 gF
    · simp only [hr, and_self, ↓reduceIte]; exact (hAg c hr.1 hr.2).2
    · simp only [hr, ↓reduceIte]; exact congrArg f64ValRat (hLoc c hr)
  have hβEndAt : ∀ c : Fin P.p, f64ValRat (betaEnd.getD c.val 0#64) = P.setBlock gF β nbVec c :=
    fun c => congrFun hβEndEq c
  unfold Tier2GroupStepTail; dsimp only
  simp only [hβEndAt] at hrDrift ⊢
  exact ⟨hβEndFin, hBox', hrFin, hrDrift, _, _, bEx, hnb', hs'Eq, hsw, hwP, hsD, hObj, hDesc, hOpt⟩

private theorem valid_ng_ne_of_gwPos {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {gF : Fin P.effNg} (hVal : ValidatedProb ps pb P) (hgwPos : 0 < P.gWeight gF) :
    ps.nGroups ≠ 0#64 ∧
    f64IsFinite (pb.gWws.getD gF.val 0#64) = true ∧
    f64ValRat (pb.gWws.getD gF.val 0#64) = P.gWeight gF := by
  have hPng : ps.nGroups.toNat = P.ng := hVal.2.2.1
  have hne : ps.nGroups ≠ 0#64 := fun h0 => by
    have hP0 : P.ng = 0 := by rw [← hPng, h0]; rfl
    have h := ((hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hP0).2.2 gF).2
    grind
  have hPpos : P.ng > 0 := by
    cases h : P.ng with
    | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)) hne
    | succ _ => exact Nat.succ_pos _
  have hGpos := (hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hPpos).2 gF
  exact ⟨hne, hGpos.2.1, hGpos.2.2⟩

/-- Branch B1 (`uniform_unb = true`): discharges `SglLoop2Ready` via `sgl_unb_coord_err_pure`. -/
private theorem sgl_ready_unb {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64)} {sSq tHiSq sNorm scale tStar : BitVec 64}
    (hLgGt : fcmpLeaf .gt .d (gfrobWs.getD gF.val 0#64) 0#64 = true)
    (hUnb : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      P.rho j = P.rho ⟨P.g0 gF, Nat.lt_of_lt_of_le (P.hgPtrMono gF) (P.g1_le_p gF)⟩ ∧
      P.lo j = none ∧ P.hi j = none)
    (hLoop1 : SglLoop1MathInv P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) sSq tHiSq (P.g1 gF))
    (hsNormRel : floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d sSq)) sNorm)
    (hScale :
      let gwW := pb.gWws.getD gF.val 0#64
      let LgW := gfrobWs.getD gF.val 0#64
      let rho0W := pb.rhoWs.getD (P.g0 gF) 0#64
      (fcmpLeaf .gt .d sNorm gwW = true →
        (UnpackedFloat.div .binary64 (unpackFloat .d gwW) (unpackFloat .d sNorm)).isNaN = false →
        (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
          (unpackFloat .d (f64Div gwW sNorm))).isNaN = false →
        (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0W)).isNaN = false →
        (UnpackedFloat.div .binary64
          (unpackFloat .d (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)))
          (unpackFloat .d (f64Add LgW rho0W))).isNaN = false →
        scale = f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gwW sNorm)) (f64Add LgW rho0W)) ∧
      (fcmpLeaf .gt .d sNorm gwW = false → scale = 0#64)) :
    SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64) true scale tStar := by
  refine sgl_ready_of_coord_err gF pb fun R sInit hPre => ?_
  have hL1 := hLoop1 R sInit hPre hLgGt
  rcases hPre with ⟨hkind, hgwPos, hsz2, _, hgfrob, _, _, _, hHead0⟩
  have ⟨hLgF, hLgNN, hLgGe, hLgLe⟩ := sgl_lg_bounds (gF := gF) hgfrob
  have ⟨_, hgwF, hgwV⟩ := valid_ng_ne_of_gwPos hVal hgwPos
  have hg0p : P.g0 gF < P.p := Nat.lt_of_lt_of_le (P.hgPtrMono gF) (P.g1_le_p gF)
  have hC0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨P.g0 gF, hg0p⟩
  let LgW := gfrobWs.getD gF.val 0#64
  let Lg := f64ValRat LgW
  let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead0 c
  have hT0 := (sgl_T0_top_ok R gF hLgNN hLgLe hHead0.1 hβBd).2.2
  obtain ⟨aEx, bEx, ha0, hab, hbT0, hdiff, hbOk, haOk⟩ :=
    sgl_ratBisect_exists P gF (Lg := Lg) (T0 := R.T0_sgl) β R.T0_sgl_pos hT0 100
  rcases hL1 with ⟨hGrad, hCoords, hsSqF, hsSqNN, hSsNN, hSsBd, hSsLo, hSsHi, _⟩
  have hsSqLe : f64ValRat sSq ≤ pow2Z 1020 :=
    sumSq_le_pow2Z1020 (Nat.le_trans (P.blockSize_le_p gF) P.hp.2) hSsNN hSsBd hSsHi
  have hsNormEq : sNorm = f64Sqrt sSq :=
    floatResultRel_eq_pack_of_res_not_nan hsNormRel (fsqrt_finite_of_nonneg hsSqF hsSqNN).1
  have hu := sgl_unb_coord_err_pure R gF hkind hgwPos hsz2 hLgF rfl hLgNN hLgLe hgwF hgwV
    hC0.2.2.2.2.1 hC0.2.2.2.2.2.1 hUnb hHead0.1 hβBd ha0 hab hdiff hbOk haOk
    hsSqF hsSqNN hsSqLe
    (fun j hj0 hj1 => (hCoords j hj0 hj1).2.2.1)
    (fun j hj0 hj1 => (hCoords j hj0 hj1).2.2.2.2.1)
    (fun j hj0 hj1 => (hCoords j hj0 hj1).2.2.2.1) hSsLo hSsHi
  have hscEq : scale = if fcmpLeaf .gt .d (f64Sqrt sSq) (pb.gWws.getD gF.val 0#64) then
      f64Div (f64Sub 0x3FF0000000000000#64 (f64Div (pb.gWws.getD gF.val 0#64) (f64Sqrt sSq)))
        (f64Add LgW (pb.rhoWs.getD (P.g0 gF) 0#64)) else 0#64 := by
    rw [hsNormEq] at hScale
    by_cases hgt : fcmpLeaf .gt .d (f64Sqrt sSq) (pb.gWws.getD gF.val 0#64) = true
    · simp only [hgt, ↓reduceIte]
      have ⟨h1, h2, h3, h4⟩ := hu.2.1 hgt
      exact hScale.1 hgt h1 h2 h3 h4
    · have hf := Bool.eq_false_iff.mpr hgt
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hScale.2 hf
  refine ⟨hLgNN, hLgGe, hLgLe, aEx, bEx, ha0, hab, hdiff, hbOk, haOk, fun j hj0 hj1 => ?_⟩
  have huj := hu.2.2.2 j hj0 hj1
  have hGj := hGrad j hj0 hj1
  have hCj := hCoords j hj0 hj1
  have hnbEq :
      sglLoop2NbWord pb LgW (pb.gWws.getD gF.val 0#64) true scale tStar betaWs0 gradWs j.val =
      f64Mul scale (sglSoftFl (sglZjWord LgW betaWs0 gradWs j.val)
        (pb.lpWs.getD j.val 0#64) (pb.lnWs.getD j.val 0#64)) := rfl
  rw [hnbEq, hscEq]
  exact ⟨huj.2.1, huj.2.2.1, huj.2.2.2,
    fun _ => ⟨hGj.2.2.1, hGj.2.2.2.1, hGj.2.2.2.2.1, hCj.1, hCj.2.1, hscEq ▸ huj.1⟩,
    fun h => nomatch h⟩

/-- Branch B2 (`!uniform_unb`, `Lg > 0`, `zero_in_box ∧ s_norm ≤ gw`, `tStar = 0`). -/
private theorem sgl_ready_zeroBox {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64)} {sSq tHiSq sNorm scale : BitVec 64}
    (hLgGt : fcmpLeaf .gt .d (gfrobWs.getD gF.val 0#64) 0#64 = true)
    (hZeroBox : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0)
    (hLoop1 : SglLoop1MathInv P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) sSq tHiSq (P.g1 gF))
    (hsNormRel : floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d sSq)) sNorm)
    (hsLeGw : fcmpLeaf .le .d sNorm (pb.gWws.getD gF.val 0#64) = true) :
    SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64) false scale 0#64 := by
  refine sgl_ready_of_coord_err gF pb fun R sInit hPre => ?_
  have hL1 := hLoop1 R sInit hPre hLgGt
  rcases hPre with ⟨hkind, hgwPos, hsz2, _, hgfrob, _, _, _, hHead0⟩
  have ⟨_, hLgNN, hLgGe, hLgLe⟩ := sgl_lg_bounds (gF := gF) hgfrob
  have ⟨_, hgwF, hgwV⟩ := valid_ng_ne_of_gwPos hVal hgwPos
  let LgW := gfrobWs.getD gF.val 0#64
  let Lg := f64ValRat LgW
  let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead0 c
  have hT0 := (sgl_T0_top_ok R gF hLgNN hLgLe hHead0.1 hβBd).2.2
  obtain ⟨aEx, bEx, ha0, hab, _, hdiff, hbOk, haOk⟩ :=
    sgl_ratBisect_exists P gF (Lg := Lg) (T0 := R.T0_sgl) β R.T0_sgl_pos hT0 100
  rcases hL1 with ⟨_, hCoords, hsSqF, hsSqNN, hSsNN, hSsBd, hSsLo, hSsHi, _⟩
  have hsSqLe : f64ValRat sSq ≤ pow2Z 1020 :=
    sumSq_le_pow2Z1020 (Nat.le_trans (P.blockSize_le_p gF) P.hp.2) hSsNN hSsBd hSsHi
  have ⟨hsrtNN, hsrtF⟩ := fsqrt_finite_of_nonneg hsSqF hsSqNN
  have hsNormEq : sNorm = f64Sqrt sSq := floatResultRel_eq_pack_of_res_not_nan hsNormRel hsrtNN
  rw [hsNormEq] at hsLeGw
  have hsLeGwR : f64ValRat (f64Sqrt sSq) ≤ P.gWeight gF :=
    hgwV ▸ (fcmpLeaf_eq_rat_le hsrtF hgwF).mp hsLeGw
  have hzero0 : fcmpLeaf .gt .d (0#64 : BitVec 64) 0#64 = false := by decide
  refine ⟨hLgNN, hLgGe, hLgLe, aEx, bEx, ha0, hab, hdiff, hbOk, haOk, fun j hj0 hj1 => ?_⟩
  have hzb := sgl_zeroBox_coord_err_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hHead0.1 hβBd
    hZeroBox ha0 hab hdiff haOk hsSqF hsSqNN hsSqLe
    (fun c hc0 hc1 => (hCoords c hc0 hc1).2.2.2.1) hSsLo hSsHi hsLeGwR j hj0 hj1
  have ⟨hclF, hclV⟩ := ivClamp0_valRat_eq_unifiedZeroClamp hVal j
  have hnbEq :
      sglLoop2NbWord pb LgW (pb.gWws.getD gF.val 0#64) false scale 0#64 betaWs0 gradWs j.val =
      ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64) := by
    unfold sglLoop2NbWord; simp only [Bool.false_eq_true, hzero0, ↓reduceIte]
  rw [hnbEq, hclV, ← optClamp_eq_unifiedZeroClamp P j, hzb.1]
  exact ⟨hclF, hZeroBox j hj0 hj1, hzb.2,
    ⟨(fun h => nomatch h), fun _ h => by rw [hzero0] at h; cases h⟩⟩

/-- Branch B3 (`!uniform_unb`, `Lg > 0`, general `tStar` from bisection or `tHi == 0`). -/
private theorem sgl_ready_tStar {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs : List (BitVec 64)}
    {sSq tHiSq tHi scale tStar : BitVec 64}
    (hLgGt : fcmpLeaf .gt .d (gfrobWs.getD gF.val 0#64) 0#64 = true)
    (hLoop1 : SglLoop1MathInv P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) sSq tHiSq (P.g1 gF))
    (htHiRel : floatResultRel .d (UnpackedFloat.sqrt .binary64 (unpackFloat .d tHiSq)) tHi)
    (hResAll : ∀ (R : Tier2BlockRegime P) (Lg aEx bEx : Rat),
      P.gKind gF = .groupSgl → 0 < P.gWeight gF → 2 ≤ P.g1 gF - P.g0 gF →
      f64IsFinite (gfrobWs.getD gF.val 0#64) = true →
      f64ValRat (gfrobWs.getD gF.val 0#64) = Lg → 0 ≤ Lg → Lg ≤ R.L_max →
      f64IsFinite tHi = true → 0 ≤ f64ValRat tHi → f64ValRat tHi ≤ pow2Z 480 →
      (R.γ_sgl_rel < 1 →
        f64ValRat tHi ≤ (101 / 100) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin) * R.γ_sgl_rel ∧
        aEx ≤ f64ValRat tHi + ((1 / 2) * R.T0_sgl + (1 / 2) * (R.M_w / R.ρMin)) * R.γ_sgl_rel) →
      let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
      P.BoxFeas β → (∀ c : Fin P.p, (β c).abs ≤ R.M_β) →
      0 ≤ aEx → aEx < bEx → bEx ≤ R.T0_sgl → bEx - aEx = R.T0_sgl / pow2Nat 100 →
      P.sglProxNormSq gF Lg β bEx ≤ ratSq bEx →
      (0 < aEx → ratSq aEx < P.sglProxNormSq gF Lg β aEx) →
      SglGradOk R gF (gfrobWs.getD gF.val 0#64) Lg betaWs0 gradWs (P.g1 gF) →
      SglBisectRes R gF pb (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64) tHi
        betaWs0 gradWs aEx bEx tStar) :
    SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs
      (gfrobWs.getD gF.val 0#64) (pb.gWws.getD gF.val 0#64) false scale tStar := by
  refine sgl_ready_of_coord_err gF pb fun R sInit hPre => ?_
  have hL1 := hLoop1 R sInit hPre hLgGt
  rcases hPre with ⟨hkind, hgwPos, hsz2, _, hgfrob, _, _, _, hHead0⟩
  have ⟨hLgF, hLgNN, hLgGe, hLgLe⟩ := sgl_lg_bounds (gF := gF) hgfrob
  have ⟨_, hgwF, hgwV⟩ := valid_ng_ne_of_gwPos hVal hgwPos
  let LgW := gfrobWs.getD gF.val 0#64
  let Lg := f64ValRat LgW
  let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead0 c
  have hT0 := (sgl_T0_top_ok R gF hLgNN hLgLe hHead0.1 hβBd).2.2
  obtain ⟨aEx, bEx, ha0, hab, hbT0, hdiff, hbOk, haOk⟩ :=
    sgl_ratBisect_exists P gF (Lg := Lg) (T0 := R.T0_sgl) β R.T0_sgl_pos hT0 100
  rcases hL1 with ⟨hGrad, hCoords, _, _, _, _, _, _, htSqF, htSqNN, hStNN, hStBd, hStLo, hStHi⟩
  have htSqLe : f64ValRat tHiSq ≤ pow2Z 1020 :=
    sumSq_le_pow2Z1020 (Nat.le_trans (P.blockSize_le_p gF) P.hp.2) hStNN hStBd hStHi
  have htHiEq : tHi = f64Sqrt tHiSq :=
    floatResultRel_eq_pack_of_res_not_nan htHiRel (fsqrt_finite_of_nonneg htSqF htSqNN).1
  have htHiBds := sgl_tHi_bounds_pure R gF hkind hgwPos hsz2 hLgNN hLgLe hHead0.1 hβBd
    ha0 haOk htSqF htSqNN htSqLe (fun j hj0 hj1 => (hCoords j hj0 hj1).2.2.2.2.2) hStLo hStHi
  rcases htHiBds with ⟨htHiF, htHiNN, htHi480, hxInfCoord, htHiγ⟩
  rw [← htHiEq] at htHiF htHiNN htHi480 hxInfCoord htHiγ
  have hRes := hResAll R Lg aEx bEx hkind hgwPos hsz2 hLgF rfl hLgNN hLgLe
    htHiF htHiNN htHi480 htHiγ hHead0.1 hβBd ha0 hab hbT0 hdiff hbOk haOk hGrad
  refine ⟨hLgNN, hLgGe, hLgLe, aEx, bEx, ha0, hab, hdiff, hbOk, haOk, fun j hj0 hj1 => ?_⟩
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
  have hGj := hGrad j hj0 hj1
  have hts := sgl_tStar_coord_err_pure R gF hkind hgwPos hsz2 pb hLgF rfl hLgNN hLgLe hgwF hgwV
    hHead0.1 hβBd ha0 hab hdiff hRes j hj0 hj1
    hGj.2.2.2.2.1 hGj.2.2.2.2.2.1 hGj.2.2.2.2.2.2.1 hGj.2.2.2.2.2.2.2
    hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2 (hxInfCoord j hj0 hj1)
  have hnbEq :
      sglLoop2NbWord pb LgW (pb.gWws.getD gF.val 0#64) false scale tStar betaWs0 gradWs j.val =
      if fcmpLeaf .gt .d tStar 0#64 then
        sglXFlWord pb LgW (pb.gWws.getD gF.val 0#64) tStar betaWs0 gradWs j.val
      else ivClamp0 (pb.loWs.getD j.val 0#64) (pb.hiWs.getD j.val 0#64) := rfl
  rw [hnbEq]
  refine ⟨hts.2.1, hts.2.2.1, hts.2.2.2, ⟨(fun h => nomatch h), fun _ hgt => ?_⟩⟩
  have ⟨h1, h2, h3, h4⟩ := hts.1 hgt
  exact ⟨hGj.2.2.1, hGj.2.2.2.1, h1, h2, h3, h4⟩

/-! ## 2. Pure Step Lemmas for Loop 1, Loop 2 & Singleton Fast Path -/

private theorem sgl_loop1_step_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs gradWs' : List (BitVec 64)}
    {LgW sSq tHiSq gj p1 zj sj sqS sSq' a1 xInf sqT tHiSq' : BitVec 64} {jF : Fin P.p}
    (hLgW : LgW = gfrobWs.getD gF.val 0#64)
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hInv : SglLoop1MathInv P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs LgW sSq tHiSq jF.val)
    (hGradUpd : ∀ k : Nat, gradWs'.getD k 0#64 = if k = jF.val then gj else gradWs.getD k 0#64)
    (hDot : fcmpLeaf .gt .d LgW 0#64 = true →
      (∀ i : Fin P.n, f64IsFinite (rWs0.getD i.val 0#64) = true) →
      2 * finSum (fun i : Fin P.n => (P.X i jF * f64ValRat (rWs0.getD i.val 0#64)).abs) +
        2 * (P.n : Rat) * eta64 < pow2Z 900 →
      f64IsFinite gj = true ∧
      (f64ValRat gj - dot (P.col jF) (fun i => f64ValRat (rWs0.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 *
          finSum (fun i : Fin P.n => (P.X i jF * f64ValRat (rWs0.getD i.val 0#64)).abs) +
        2 * (P.n : Rat) * eta64)
    (hp1Rel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (betaWs0.getD jF.val 0#64))) p1)
    (hzjRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d p1)
      (unpackFloat .d gj)) zj)
    (hsjEq : f64IsFinite zj = true →
      (f64ValRat (pb.lpWs.getD jF.val 0#64) < f64ValRat zj →
        (UnpackedFloat.sub .binary64 (unpackFloat .d zj)
          (unpackFloat .d (pb.lpWs.getD jF.val 0#64))).isNaN = false) →
      (f64ValRat zj < -f64ValRat (pb.lnWs.getD jF.val 0#64) →
        (UnpackedFloat.add .binary64 (unpackFloat .d zj)
          (unpackFloat .d (pb.lnWs.getD jF.val 0#64))).isNaN = false) →
      sj = sglSoftFl zj (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64))
    (hsqSRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d sj)
      (unpackFloat .d sj)) sqS)
    (hsSqRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sSq)
      (unpackFloat .d sqS)) sSq')
    (ha1Rel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d LgW)
      (unpackFloat .d (pb.rhoWs.getD jF.val 0#64))) a1)
    (hProx : ProxInputsOptGoodOrInf zj a1 (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64)
      (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64) →
      xInf = vsolvScalarProxStep zj a1 (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64)
        (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
    (hsqTRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d xInf)
      (unpackFloat .d xInf)) sqT)
    (htHiSqRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d tHiSq)
      (unpackFloat .d sqT)) tHiSq') :
    SglLoop1MathInv P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs' LgW sSq' tHiSq' (jF.val + 1) := by
  intro R sInit hPre hLgGt
  have hPrev := hInv R sInit hPre hLgGt
  rcases hPre with ⟨_, _, _, _, hgfrob, hβ0Fin, hr0Fin, hr0Drift, hHead0⟩
  rcases hPrev with ⟨hGradP, hCoordP, hsSqF, hsSqNN, hSsNN, hSsBd, hSsLo, hSsHi,
    htSqF, htSqNN, hStNN, hStBd, hStLo, hStHi⟩
  have ⟨hLgF, hLgNN, _, hLgLe⟩ := sgl_lg_bounds (gF := gF) hgfrob
  rw [← hLgW] at hLgF hLgNN hLgLe
  let β : RVec P.p := fun c => f64ValRat (betaWs0.getD c.val 0#64)
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead0 c
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hdotPre := tier2_dot_precond_corr R (j := jF)
    (Nat.le_of_lt (Nat.lt_of_lt_of_le (P.hgPtrMono gF) (P.g1_le_p gF))) hβBd hr0Drift
  have ⟨hgjF, hgjDot⟩ := hDot hLgGt hr0Fin hdotPre.2.1
  have hgjErr : (f64ValRat gj - P.corr β jF).abs ≤ R.δ_dot + R.δ_drift := by
    have htri := rat_abs_add_le
      (f64ValRat gj - dot (P.col jF) (fun i => f64ValRat (rWs0.getD i.val 0#64)))
      (dot (P.col jF) (fun i => f64ValRat (rWs0.getD i.val 0#64)) - P.corr β jF)
    rw [show f64ValRat gj - dot (P.col jF) (fun i => f64ValRat (rWs0.getD i.val 0#64)) +
        (dot (P.col jF) (fun i => f64ValRat (rWs0.getD i.val 0#64)) - P.corr β jF) =
        f64ValRat gj - P.corr β jF by grind] at htri
    have := hdotPre.2.2.1; have := hdotPre.2.2.2; grind
  have hzs := sgl_zj_sj_pure R hLgF hLgNN hLgLe (hβ0Fin jF) rfl hβBd hgjF hgjErr
    hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
  rcases hzs with ⟨hp1NN, _, hzjNN, hzjF, hzjErr, hzjAbs, hzj403, hlpNN, hlnNN,
    hsjF, _, hsjErr, hsjAbs, hsj460⟩
  have hp1Eq : p1 = f64Mul LgW (betaWs0.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
  rw [hp1Eq] at hzjRel
  have hzjEq : zj = f64Add (f64Mul LgW (betaWs0.getD jF.val 0#64)) gj :=
    floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
  have hzjWordEq : sglZjWord LgW betaWs0 gradWs' jF.val = zj := by
    unfold sglZjWord; rw [hGradUpd jF.val, ite_eq_left rfl, hzjEq]
  have hsjW : sj = sglSoftFl zj (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64) :=
    hsjEq (hzjEq ▸ hzjF) (hzjEq ▸ hlpNN) (hzjEq ▸ hlnNN)
  have hxi := sgl_xinf_pure R hLgF hLgNN hLgLe hHead0.1 hβBd
    (hzjWordEq.symm ▸ hzjEq ▸ hzjF) (hzjWordEq.symm ▸ hzjEq ▸ hzjErr)
    (hzjWordEq.symm ▸ hzjEq ▸ hzjAbs) (hzjWordEq.symm ▸ hzjEq ▸ hzj403)
    hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2
  rcases hxi with ⟨ha1NN, _, _, hGood, hxInfF, _, hxInfErr, hxInf460⟩
  have ha1Eq : a1 = f64Add LgW (pb.rhoWs.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan ha1Rel ha1NN
  have hxInfW : xInf = sglXInfWord pb LgW betaWs0 gradWs' jF.val := by
    unfold sglXInfWord; rw [hzjWordEq, ← ha1Eq]
    exact hProx (by rw [ha1Eq, ← hzjWordEq]; exact Or.inl hGood)
  have hkLt : jF.val - P.g0 gF < bwenMaxDim :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le jF.isLt P.hp.2)
  have hssS := sgl_sumSq_step_pure hkLt hsSqF hsSqNN (hsjW ▸ hzjEq ▸ hsjF) (hsjW ▸ hzjEq ▸ hsj460)
    hSsNN hSsBd hSsLo hSsHi
  have hsqSEq := floatResultRel_eq_pack_of_res_not_nan hsqSRel hssS.1
  rw [hsqSEq] at hsSqRel
  have hsSq'Eq := floatResultRel_eq_pack_of_res_not_nan hsSqRel hssS.2.2.2.1
  have hssT := sgl_sumSq_step_pure (v := xInf) hkLt htSqF htSqNN (by rw [hxInfW]; exact hxInfF)
    (by rw [hxInfW]; exact hxInf460) hStNN hStBd hStLo hStHi
  have hsqTEq := floatResultRel_eq_pack_of_res_not_nan hsqTRel hssT.1
  rw [hsqTEq] at htHiSqRel
  have htHiSq'Eq := floatResultRel_eq_pack_of_res_not_nan htHiSqRel hssT.2.2.2.1
  have hGradPres : ∀ c : Fin P.p, c.val < jF.val →
      gradWs'.getD c.val 0#64 = gradWs.getD c.val 0#64 :=
    fun c hc => by rw [hGradUpd c.val, ite_eq_right (Nat.ne_of_lt hc)]
  have hZjPres : ∀ c : Fin P.p, c.val < jF.val →
      sglZjWord LgW betaWs0 gradWs' c.val = sglZjWord LgW betaWs0 gradWs c.val :=
    fun c hc => by unfold sglZjWord; rw [hGradPres c hc]
  have hXInfPres : ∀ c : Fin P.p, c.val < jF.val →
      sglXInfWord pb LgW betaWs0 gradWs' c.val = sglXInfWord pb LgW betaWs0 gradWs c.val :=
    fun c hc => by unfold sglXInfWord; rw [hZjPres c hc]
  have hkEq : jF.val + 1 - P.g0 gF = (jF.val - P.g0 gF) + 1 := Nat.sub_add_comm hj0
  have hSsEq : rangeSum (P.g0 gF) (jF.val + 1) (fun c : Fin P.p =>
        ratSq (f64ValRat (sglSoftFl (sglZjWord LgW betaWs0 gradWs' c.val)
          (pb.lpWs.getD c.val 0#64) (pb.lnWs.getD c.val 0#64)))) =
      rangeSum (P.g0 gF) jF.val (fun c : Fin P.p =>
        ratSq (f64ValRat (sglSoftFl (sglZjWord LgW betaWs0 gradWs c.val)
          (pb.lpWs.getD c.val 0#64) (pb.lnWs.getD c.val 0#64)))) +
        ratSq (f64ValRat sj) := by
    rw [rangeSum_step_succ _ hj0 jF.isLt, rangeSum_congr (fun c _ hc1 => by rw [hZjPres c hc1]),
      hzjWordEq, hsjW]
  have hStEq : rangeSum (P.g0 gF) (jF.val + 1) (fun c : Fin P.p =>
        ratSq (f64ValRat (sglXInfWord pb LgW betaWs0 gradWs' c.val))) =
      rangeSum (P.g0 gF) jF.val (fun c : Fin P.p =>
        ratSq (f64ValRat (sglXInfWord pb LgW betaWs0 gradWs c.val))) +
        ratSq (f64ValRat xInf) := by
    rw [rangeSum_step_succ _ hj0 jF.isLt, rangeSum_congr (fun c _ hc1 => by rw [hXInfPres c hc1]),
      ← hxInfW]
  refine ⟨fun c hc0 hc1 => ?_, fun c hc0 hc1 => ?_,
    hsSq'Eq ▸ hssS.2.2.2.2.1, hsSq'Eq ▸ hssS.2.2.2.2.2.1,
    hSsEq ▸ hssS.2.2.2.2.2.2.1, hkEq ▸ hSsEq ▸ hssS.2.2.2.2.2.2.2.1,
    hkEq ▸ hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.1,
    hkEq ▸ hSsEq ▸ hsSq'Eq ▸ hssS.2.2.2.2.2.2.2.2.2,
    htHiSq'Eq ▸ hssT.2.2.2.2.1, htHiSq'Eq ▸ hssT.2.2.2.2.2.1,
    hStEq ▸ hssT.2.2.2.2.2.2.1, hkEq ▸ hStEq ▸ hssT.2.2.2.2.2.2.2.1,
    hkEq ▸ hStEq ▸ htHiSq'Eq ▸ hssT.2.2.2.2.2.2.2.2.1,
    hkEq ▸ hStEq ▸ htHiSq'Eq ▸ hssT.2.2.2.2.2.2.2.2.2⟩
  · by_cases hcj : c = jF
    · subst hcj; rw [hGradUpd c.val, ite_eq_left rfl, hzjWordEq, hzjEq]
      exact ⟨hβ0Fin c, hgjF, hp1NN, hzjNN, hzjF, hzjErr, hzjAbs, hzj403⟩
    · have hlt : c.val < jF.val :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1) (fun h => hcj (Fin.ext h))
      rw [hGradPres c hlt, hZjPres c hlt]; exact hGradP c hc0 hlt
  · by_cases hcj : c = jF
    · subst hcj; dsimp only
      exact ⟨by rw [hzjWordEq, hzjEq]; exact hlpNN, by rw [hzjWordEq, hzjEq]; exact hlnNN,
        by rw [hzjWordEq, hzjEq]; exact hsjF, by rw [hzjWordEq, hzjEq]; exact hsjErr,
        by rw [hzjWordEq, hzjEq]; exact hsjAbs, hxInfErr⟩
    · have hlt : c.val < jF.val :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1) (fun h => hcj (Fin.ext h))
      dsimp only; rw [hZjPres c hlt, hXInfPres c hlt]; exact hCoordP c hc0 hlt

/-- Loop-2 per-coordinate update step preserving locality, agreement with `nbW`, and residual
drift `tier2DriftBound R (j2 + 1)`. -/
private theorem sgl_loop2_step_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg)
    {cn2Ws gfrobWs betaWs0 rWs0 gradWs b2 r2 b3 r3 : List (BitVec 64)}
    {LgW gwW : BitVec 64} {unif : Bool} {scale tStar nb diff : BitVec 64} {jF : Fin P.p}
    (hb2L : b2.length = P.p) (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hReady : SglLoop2Ready P gF pb cn2Ws gfrobWs betaWs0 rWs0 gradWs LgW gwW unif scale tStar)
    (hLoc : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < jF.val) →
      b2.getD c.val 0#64 = betaWs0.getD c.val 0#64)
    (hAg : ∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
      SglStepPre P gF R sInit cn2Ws gfrobWs betaWs0 rWs0 →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val →
        f64IsFinite (b2.getD c.val 0#64) = true ∧
        f64ValRat (b2.getD c.val 0#64) =
          f64ValRat (sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs c.val)) ∧
      (∀ i : Fin P.n, f64IsFinite (r2.getD i.val 0#64) = true ∧
        (f64ValRat (r2.getD i.val 0#64) -
          P.res (fun c => f64ValRat (b2.getD c.val 0#64)) i).abs ≤ tier2DriftBound R jF.val))
    (hnb : SglLoop2CoordReady pb LgW gwW unif scale tStar betaWs0 gradWs jF.val →
      nb = sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs jF.val)
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d nb)
      (unpackFloat .d (b2.getD jF.val 0#64))) diff)
    (hBetaUpd : (fcmpLeaf .ne .d diff 0#64 = true → b3 = b2.set jF.val nb) ∧
                (fcmpLeaf .ne .d diff 0#64 = false → b3 = b2))
    (hResUpd : (fcmpLeaf .ne .d diff 0#64 = true →
      ∀ i : Fin P.n, f64IsFinite (diff ^^^ ivSignMask) = true →
        f64IsFinite (r2.getD i.val 0#64) = true →
        r3.getD i.val 0#64 = f64Fma (diff ^^^ ivSignMask)
          (pb.xWs.getD (jF.val * P.n + i.val) 0#64) (r2.getD i.val 0#64)) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → r3 = r2)) :
    (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < jF.val + 1) →
      b3.getD c.val 0#64 = betaWs0.getD c.val 0#64) ∧
    (∀ (R : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
      SglStepPre P gF R sInit cn2Ws gfrobWs betaWs0 rWs0 →
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val + 1 →
        f64IsFinite (b3.getD c.val 0#64) = true ∧
        f64ValRat (b3.getD c.val 0#64) =
          f64ValRat (sglLoop2NbWord pb LgW gwW unif scale tStar betaWs0 gradWs c.val)) ∧
      (∀ i : Fin P.n, f64IsFinite (r3.getD i.val 0#64) = true ∧
        (f64ValRat (r3.getD i.val 0#64) -
          P.res (fun c => f64ValRat (b3.getD c.val 0#64)) i).abs ≤
          tier2DriftBound R (jF.val + 1))) := by
  have hLoc' : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < jF.val + 1) →
      b3.getD c.val 0#64 = betaWs0.getD c.val 0#64 := fun c hc => by
    have hne : c.val ≠ jF.val := fun h => hc ⟨h ▸ hj0, h ▸ Nat.lt_succ_self _⟩
    have hp := hLoc c fun h => hc ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd, getD_set_ne b2 jF.val c.val nb 0#64 hne, hp]
    · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd), hp]
  refine ⟨hLoc', fun R sInit hPre => ?_⟩
  have ⟨hCoordsR, _⟩ := hReady R sInit hPre
  have ⟨hnbF, hnbBd, hCoordR⟩ := hCoordsR jF hj0 hj1
  have hnbEq := hnb hCoordR
  have ⟨hAgPrev, hrPrev⟩ := hAg R sInit hPre
  rcases hPre with ⟨_, _, _, _, _, hβ0Fin, _, _, hHead0⟩
  have hβ2Bd : ∀ c : Fin P.p, (f64ValRat (b2.getD c.val 0#64)).abs ≤ R.M_β := fun c => by
    by_cases hr : P.g0 gF ≤ c.val ∧ c.val < jF.val
    · rw [(hAgPrev c hr.1 hr.2).2]; exact (hCoordsR c hr.1 (Nat.lt_trans hr.2 hj1)).2.1
    · rw [hLoc c hr]; exact tier2Headroom_abs_le hHead0 c
  have holdEq : b2.getD jF.val 0#64 = betaWs0.getD jF.val 0#64 :=
    hLoc jF fun h => Nat.lt_irrefl _ h.2
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hax := tier2_axpy_drift_step R (β := fun c => f64ValRat (b2.getD c.val 0#64)) (rWs := r2)
    (oldB := b2.getD jF.val 0#64) (newB := nb)
    (xCol := fun i => pb.xWs.getD (jF.val * P.n + i.val) 0#64)
    jF hβ2Bd (holdEq ▸ hβ0Fin jF) rfl (hnbEq ▸ hnbF) (hnbEq ▸ hnbBd)
    (fun i => (hrPrev i).1) (fun i => (hrPrev i).2) (fun i => hX i jF)
  rcases hax with ⟨hdiffNN, hdiffF, hdiffZ, hAxStep⟩
  have hdiffEq : diff = f64Sub nb (b2.getD jF.val 0#64) :=
    floatResultRel_eq_pack_of_res_not_nan hdiffRel hdiffNN
  have hdiffF' : f64IsFinite diff = true := hdiffEq ▸ hdiffF
  have hβ3Eq : (fun c : Fin P.p => f64ValRat (b3.getD c.val 0#64)) =
      setCoord (fun c => f64ValRat (b2.getD c.val 0#64)) jF (f64ValRat nb) := by
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd]; exact setCoord_of_getD_update b2 jF nb hb2L
    · have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      have heqVal : f64ValRat nb = f64ValRat (b2.getD jF.val 0#64) := hdiffZ.mp (hdiffEq ▸ hd0)
      rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]
      funext c; unfold setCoord
      by_cases hc : c = jF
      · subst hc; simp only [↓reduceIte]; exact heqVal.symm
      · simp only [hc, ↓reduceIte]
  refine ⟨fun c hc0 hc1 => ?_, fun i => ?_⟩
  · by_cases hcj : c = jF
    · subst hcj
      by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
      · rw [hBetaUpd.1 hd, getD_set_self b2 c.val nb 0#64 (hb2L.symm ▸ c.isLt), hnbEq]
        exact ⟨hnbF, rfl⟩
      · have hd0 : f64ValRat diff = 0 := by
          by_cases hz : f64ValRat diff = 0
          · exact hz
          · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
        have heqVal : f64ValRat nb = f64ValRat (b2.getD c.val 0#64) := hdiffZ.mp (hdiffEq ▸ hd0)
        rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd), holdEq]
        exact ⟨hβ0Fin c, by rw [← holdEq, ← heqVal, hnbEq]⟩
    · have hne : c.val ≠ jF.val := fun h => hcj (Fin.ext h)
      have hlt : c.val < jF.val := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc1) hne
      by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
      · rw [hBetaUpd.1 hd, getD_set_ne b2 jF.val c.val nb 0#64 hne]; exact hAgPrev c hc0 hlt
      · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]; exact hAgPrev c hc0 hlt
  · rw [hβ3Eq]; have hri := hAxStep i
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · have hdNe0 : f64ValRat diff ≠ 0 := (fcmpLeaf_ne_zero_iff hdiffF').mp hd
      have hnegF : f64IsFinite (diff ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hdiffF'
      rw [hResUpd.1 hd i hnegF (hrPrev i).1, hdiffEq]
      rw [hdiffEq] at hdNe0; simp only [hdNe0, ↓reduceIte] at hri; exact hri
    · have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      rw [hResUpd.2 (Bool.eq_false_iff.mpr hd)]
      rw [hdiffEq] at hd0; simp only [hd0, ↓reduceIte] at hri; exact hri

/-- Pure discharge of singleton SGL (`g1 - g0 = 1`) into `Tier2GroupStepOk`. -/
private theorem sgl_singleton_discharge_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg) {j0 : Fin P.p}
    (hg0 : P.g0 gF = j0.val) (hg1 : P.g1 gF = j0.val + 1)
    {cn2Ws gfrobWs betaWs rWs betaWs' rWs' : List (BitVec 64)}
    {gwW dotJ aJ lj2b cJ lpEff lnEff newB diff : BitVec 64}
    (hbL : betaWs.length = P.p)
    (hgwF : f64IsFinite gwW = true) (hgwV : f64ValRat gwW = P.gWeight gF)
    (hDot : (∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
      2 * finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
        2 * (P.n : Rat) * eta64 < pow2Z 900 →
      f64IsFinite dotJ = true ∧
      (f64ValRat dotJ - dot (P.col j0) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 *
          finSum (fun i : Fin P.n => (P.X i j0 * f64ValRat (rWs.getD i.val 0#64)).abs) +
        2 * (P.n : Rat) * eta64)
    (haJRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (cn2Ws.getD j0.val 0#64)) (unpackFloat .d (pb.rhoWs.getD j0.val 0#64))) aJ)
    (hlj2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d (cn2Ws.getD j0.val 0#64)) (unpackFloat .d (betaWs.getD j0.val 0#64))) lj2b)
    (hcJRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d dotJ)
      (unpackFloat .d lj2b)) cJ)
    (hlpRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lpWs.getD j0.val 0#64)) (unpackFloat .d gwW)) lpEff)
    (hlnRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d (pb.lnWs.getD j0.val 0#64)) (unpackFloat .d gwW)) lnEff)
    (hProx : ProxInputsOptGoodOrInf cJ aJ lpEff lnEff
      (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) →
      newB = vsolvScalarProxStep cJ aJ lpEff lnEff
        (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64))
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64 (unpackFloat .d newB)
      (unpackFloat .d (betaWs.getD j0.val 0#64))) diff)
    (hBetaUpd : (fcmpLeaf .ne .d diff 0#64 = true → betaWs' = betaWs.set j0.val newB) ∧
                (fcmpLeaf .ne .d diff 0#64 = false → betaWs' = betaWs))
    (hResUpd : (fcmpLeaf .ne .d diff 0#64 = true →
      ∀ i : Fin P.n, f64IsFinite (diff ^^^ ivSignMask) = true →
        f64IsFinite (rWs.getD i.val 0#64) = true →
        rWs'.getD i.val 0#64 = f64Fma (diff ^^^ ivSignMask)
          (pb.xWs.getD (j0.val * P.n + i.val) 0#64) (rWs.getD i.val 0#64)) ∧
      (fcmpLeaf .ne .d diff 0#64 = false → rWs' = rWs))
    (hkind : P.gKind gF = .groupSgl) :
    Tier2GroupStepOk P gF cn2Ws gfrobWs betaWs rWs betaWs' rWs' := by
  have hLoc : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) →
      betaWs'.getD c.val 0#64 = betaWs.getD c.val 0#64 := fun c hc => by
    have hne : c.val ≠ j0.val := fun h =>
      hc ⟨hg0 ▸ Nat.le_of_eq h.symm, hg1 ▸ h ▸ Nat.lt_succ_self _⟩
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd, getD_set_ne betaWs j0.val c.val newB 0#64 hne]
    · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]
  refine ⟨hLoc, fun R sInit hcn2 _ hβ0Fin hr0Fin hr0Drift hHead0 => ?_⟩
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j0
  have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β :=
    fun c => tier2Headroom_abs_le hHead0 c
  have hdotPre := tier2_dot_precond_corr R (j := j0) (Nat.le_of_lt j0.isLt) hβBd (hg0 ▸ hr0Drift)
  have ⟨hdotF, hdotErr⟩ := hDot hr0Fin hdotPre.2.1
  have hsng := sgl_singleton_step_pure R gF hkind hg0 hg1 hcn2 hβ0Fin hr0Drift hHead0
    hgwF hgwV hC.2.2.2.2.1 hC.2.2.2.2.2.1 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2 hdotF hdotErr
  rcases hsng with ⟨⟨haJNN, hlj2bNN, hcJNN, hlpNN, hlnNN, hdiffNN⟩,
    hGood, hnewF, hdiffF, hdiffZ, hnewBd, hPost⟩
  have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel haJNN
  have hlj2bEq := floatResultRel_eq_pack_of_res_not_nan hlj2bRel hlj2bNN
  rw [hlj2bEq] at hcJRel
  have hcJEq := floatResultRel_eq_pack_of_res_not_nan hcJRel hcJNN
  have hlpEq := floatResultRel_eq_pack_of_res_not_nan hlpRel hlpNN
  have hlnEq := floatResultRel_eq_pack_of_res_not_nan hlnRel hlnNN
  have hnewEq : newB = vsolvScalarProxStep
      (f64Add dotJ (f64Mul (cn2Ws.getD j0.val 0#64) (betaWs.getD j0.val 0#64)))
      (f64Add (cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64))
      (f64Add (pb.lpWs.getD j0.val 0#64) gwW) (f64Add (pb.lnWs.getD j0.val 0#64) gwW)
      (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) := by
    rw [hcJEq, haJEq, hlpEq, hlnEq] at hProx; exact hProx (Or.inl hGood)
  rw [hnewEq] at hdiffRel
  have hdiffEq := floatResultRel_eq_pack_of_res_not_nan hdiffRel hdiffNN
  have hdiffF' : f64IsFinite diff = true := hdiffEq ▸ hdiffF
  have hax := tier2_axpy_drift_step R
    (β := fun c => f64ValRat (betaWs.getD c.val 0#64)) (rWs := rWs)
    (oldB := betaWs.getD j0.val 0#64) (newB := newB)
    (xCol := fun i => pb.xWs.getD (j0.val * P.n + i.val) 0#64)
    j0 hβBd (hβ0Fin j0) rfl (hnewEq ▸ hnewF) (hnewEq ▸ hnewBd) hr0Fin (hg0 ▸ hr0Drift)
    (fun i => hX i j0)
  have hβ'Eq : (fun c : Fin P.p => f64ValRat (betaWs'.getD c.val 0#64)) =
      setCoord (fun c => f64ValRat (betaWs.getD c.val 0#64)) j0 (f64ValRat newB) := by
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd]; exact setCoord_of_getD_update betaWs j0 newB hbL
    · have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      have heqVal : f64ValRat newB = f64ValRat (betaWs.getD j0.val 0#64) := by
        rw [hnewEq]; exact hdiffZ (by unfold f64Sub; rw [← hdiffEq]; exact hd0)
      rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]
      funext c; unfold setCoord
      by_cases hc : c = j0
      · subst hc; simp only [↓reduceIte]; exact heqVal.symm
      · simp only [hc, ↓reduceIte]
  have hrAll : ∀ i : Fin P.n, f64IsFinite (rWs'.getD i.val 0#64) = true ∧
      (f64ValRat (rWs'.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs'.getD c.val 0#64)) i).abs ≤
        tier2DriftBound R (P.g1 gF) := fun i => by
    rw [hβ'Eq, hg1]; have hri := hax.2.2.2 i
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · have hdNe0 : f64ValRat diff ≠ 0 := (fcmpLeaf_ne_zero_iff hdiffF').mp hd
      have hnegF : f64IsFinite (diff ^^^ ivSignMask) = true := by
        rw [ivSignMask, f64IsFinite_fneg]; exact hdiffF'
      rw [hResUpd.1 hd i hnegF (hr0Fin i), hdiffEq, ← hnewEq]
      rw [hdiffEq, ← hnewEq] at hdNe0; simp only [hdNe0, ↓reduceIte] at hri; exact hri
    · have hd0 : f64ValRat diff = 0 := by
        by_cases hz : f64ValRat diff = 0
        · exact hz
        · exact absurd ((fcmpLeaf_ne_zero_iff hdiffF').mpr hz) hd
      rw [hResUpd.2 (Bool.eq_false_iff.mpr hd)]
      rw [hdiffEq, ← hnewEq] at hd0; simp only [hd0, ↓reduceIte] at hri; exact hri
  have hJ0F : f64IsFinite (betaWs'.getD j0.val 0#64) = true := by
    by_cases hd : fcmpLeaf .ne .d diff 0#64 = true
    · rw [hBetaUpd.1 hd, getD_set_self betaWs j0.val newB 0#64 (hbL.symm ▸ j0.isLt), hnewEq]
      exact hnewF
    · rw [hBetaUpd.2 (Bool.eq_false_iff.mpr hd)]; exact hβ0Fin j0
  have hJ0V : f64ValRat (betaWs'.getD j0.val 0#64) = f64ValRat
      (vsolvScalarProxStep (f64Add dotJ (f64Mul (cn2Ws.getD j0.val 0#64) (betaWs.getD j0.val 0#64)))
        (f64Add (cn2Ws.getD j0.val 0#64) (pb.rhoWs.getD j0.val 0#64))
        (f64Add (pb.lpWs.getD j0.val 0#64) gwW) (f64Add (pb.lnWs.getD j0.val 0#64) gwW)
        (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64)) := by
    have h := congrFun hβ'Eq j0; unfold setCoord at h; simp only [↓reduceIte] at h; rw [h, hnewEq]
  have hP := hPost betaWs' (fun c hc => hLoc c fun h =>
    hc (Nat.le_antisymm (Nat.lt_succ_iff.mp (by rw [hg1] at h; exact h.2))
      (by rw [hg0] at h; exact h.1))) hJ0F hJ0V
  exact ⟨hP.1, hP.2.1, fun i => (hrAll i).1, fun i => (hrAll i).2, _, _, _, hP.2.2⟩

/-! ## 3. FrameCalc WP Proofs for `bwen_vsolv_update_group_sgl` (`<= std3`) -/

private c0_subexpr! sglMainSub from bwen_vsolv_update_group_sgl_body at
  [to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! sglLoop2Sub from sglMainSub at
  [to_jnz, jnzT, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]

private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) :=
  congrArg (base + ·) (by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm])

private theorem bv64_addr_off_sub (base g0 j : BitVec 64) :
    base + g0 * 8#64 + (j - g0) * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := by
  have hsub : g0 + (j - g0) = j := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [BitVec.add_assoc, ← BitVec.add_mul, hsub, bv64_addr_idx]

private theorem store_array64_f64 {a : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m f64 (a + BitVec.ofNat 64 (8 * i)) ∧
      (array64 a (xs.set i v) ⋆ R) (storeMem m f64 (a + BitVec.ofNat 64 (8 * i)) v) :=
  store_array64 v hi h

private theorem sglMem_view {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} :
    SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        (if ps.nGroups = 0#64 then emp
         else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
              array (t := i32) ps.pGroupKind pb.gKindWs ⋆
              array64 ps.pGroupW pb.gWws) ⋆
        array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
          st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
          st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
          st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] ⋆
        array64 st.pBeta betaWs ⋆ array64 st.pTheta sb.thetaWs ⋆
        array (t := i8) st.pScreen sb.scrBs ⋆ array64 st.pColNorm2 sb.cn2Ws ⋆
        array64 st.pColNormHi sb.cnhWs ⋆ array64 st.pGrpFrob sb.gfrobWs ⋆
        array64 st.pR rWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
        array64 st.pBetaPrev sb.betaPrevWs ⋆ array64 st.pBetaTmp betaTmpWs ⋆
        array64 st.pRTmp sb.rTmpWs ⋆ R) m := by
  unfold SglMem ProbMem BwenProbMem BwenProbStruct.toWords
    VsolvStateMem BwenVsolvStateMem BwenVsolvStateStruct.toWords BwenCertOutStruct.toWords
  dsimp only [List.cons_append, List.nil_append]
  exact ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem wp_sgl_ld_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ([ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
      ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] :
        List (BitVec 64))[i]'(list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 13 rfl hi) (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_st {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 21)
    (hv : ([st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi, st.cert.tmp_lo,
      st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st.pBeta, st.pTheta, st.pScreen, st.pColNorm2, st.pColNormHi, st.pGrpFrob,
      st.pR, st.pWork2n, st.pBetaPrev, st.pBetaTmp, st.pRTmp, st.iters] :
        List (BitVec 64))[i]'(list_lt 21 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 (list_lt 21 rfl hi) (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : wp Γ Q X (k (betaWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pBeta j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_st_beta {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBeta + j * 8#64) (hj : j.toNat < betaWs.length)
    (hk : ∀ m', SglMem probPtr stPtr ps pb st sb (betaWs.set j.toNat v.val) rWs betaTmpWs R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_idx st.pBeta j)
  let ⟨hok, hst⟩ := store_array64_f64 (a := st.pBeta) v.val hj (fperm% (sglMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (sglMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_sgl_ld_cn2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pColNorm2 + j * 8#64) (hj : j.toNat < sb.cn2Ws.length)
    (hk : wp Γ Q X (k (sb.cn2Ws[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨sb.cn2Ws[j.toNat]'hj,
    (ha.trans (bv64_addr_idx st.pColNorm2 j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_gfrob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (g : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pGrpFrob + g * 8#64) (hg : g.toNat < sb.gfrobWs.length)
    (hk : wp Γ Q X (k (sb.gfrobWs[g.toNat]'hg)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨sb.gfrobWs[g.toNat]'hg,
    (ha.trans (bv64_addr_idx st.pGrpFrob g)) ▸ loadVal_array64 hg (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_betaTmp_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (g0 j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBetaTmp + g0 * 8#64 + (j - g0) * 8#64) (hj : j.toNat < betaTmpWs.length)
    (hk : wp Γ Q X (k (betaTmpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨betaTmpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_off_sub st.pBetaTmp g0 j)) ▸
      loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_st_betaTmp_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (g0 j : BitVec 64) {v : Arg Val f64} {a : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = st.pBetaTmp + g0 * 8#64 + (j - g0) * 8#64) (hj : j.toNat < betaTmpWs.length)
    (hk : ∀ m', SglMem probPtr stPtr ps pb st sb betaWs rWs (betaTmpWs.set j.toNat v.val) R m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let haddr := ha.trans (bv64_addr_off_sub st.pBetaTmp g0 j)
  let ⟨hok, hst⟩ := store_array64_f64 (a := st.pBetaTmp) v.val hj (fperm% (sglMem_view.mp hm))
  ⟨haddr ▸ hok, hk _ (sglMem_view.mpr (fperm% (haddr ▸ hst)))⟩

private theorem wp_sgl_ld_lp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamPos + j * 8#64) (hj : j.toNat < pb.lpWs.length)
    (hk : wp Γ Q X (k (pb.lpWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lpWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamPos j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_ln {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLamNeg + j * 8#64) (hj : j.toNat < pb.lnWs.length)
    (hk : wp Γ Q X (k (pb.lnWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.lnWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLamNeg j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_rho {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pRho + j * 8#64) (hj : j.toNat < pb.rhoWs.length)
    (hk : wp Γ Q X (k (pb.rhoWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.rhoWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pRho j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_lo {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pLo + j * 8#64) (hj : j.toNat < pb.loWs.length)
    (hk : wp Γ Q X (k (pb.loWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.loWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pLo j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_sgl_ld_hi {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {betaWs rWs betaTmpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} (j : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : SglMem probPtr stPtr ps pb st sb betaWs rWs betaTmpWs R m)
    (ha : a.val = ps.pHi + j * 8#64) (hj : j.toNat < pb.hiWs.length)
    (hk : wp Γ Q X (k (pb.hiWs[j.toNat]'hj)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨pb.hiWs[j.toNat]'hj,
    (ha.trans (bv64_addr_idx ps.pHi j)) ▸ loadVal_array64 hj (fperm% (sglMem_view.mp hm)), hk⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X t m) (he : c.val = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨ht, he⟩

private theorem eq_of_le_of_not_ult {j g1 : BitVec 64}
    (hjLe : j.toNat ≤ g1.toNat) (hF : decide (j.toNat < g1.toNat) = false) :
    j.toNat = g1.toNat :=
  Nat.le_antisymm hjLe (Nat.not_lt.mp (decide_eq_false_iff_not.mp hF))

private theorem sgl_soft_lt_pure {zj lnW rAdd : BitVec 64}
    (hlnF : f64IsFinite lnW = true) (hzjF : f64IsFinite zj = true)
    (hlt : fcmpLeaf .lt .d zj (lnW ^^^ ivSignMask) = true)
    (hAddRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d zj) (unpackFloat .d lnW)) rAdd)
    (hlnNN : f64ValRat zj < -f64ValRat lnW →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnW)).isNaN = false) :
    rAdd = (if fcmpLeaf .lt .d zj (lnW ^^^ ivSignMask) then f64Add zj lnW else 0#64) := by
  have hnegF : f64IsFinite (lnW ^^^ ivSignMask) = true := by
    rw [ivSignMask, f64IsFinite_fneg]; exact hlnF
  have hltR : f64ValRat zj < -f64ValRat lnW := by
    have := (fcmpLeaf_eq_rat_lt hzjF hnegF).mp hlt; rwa [ivSignMask, f64ValRat_neg] at this
  rw [hlt]; simp only [↓reduceIte]
  exact floatResultRel_eq_pack_of_res_not_nan hAddRel (hlnNN hltR)

private def SglScaleOk (sNorm gw LgW rho0 scale : BitVec 64) : Prop :=
  (fcmpLeaf .gt .d sNorm gw = true →
    (UnpackedFloat.div .binary64 (unpackFloat .d gw) (unpackFloat .d sNorm)).isNaN = false →
    (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
      (unpackFloat .d (f64Div gw sNorm))).isNaN = false →
    (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0)).isNaN = false →
    (UnpackedFloat.div .binary64
      (unpackFloat .d (f64Sub 0x3FF0000000000000#64 (f64Div gw sNorm)))
      (unpackFloat .d (f64Add LgW rho0))).isNaN = false →
    scale = f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gw sNorm)) (f64Add LgW rho0)) ∧
  (fcmpLeaf .gt .d sNorm gw = false → scale = 0#64)

private def SglDotOk (P : UnifiedProb) (rWs : List (BitVec 64)) (LgW : BitVec 64)
    (jF : Fin P.p) (gj : BitVec 64) : Prop :=
  fcmpLeaf .gt .d LgW 0#64 = true →
    (∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true) →
    2 * finSum (fun i : Fin P.n => (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64 < pow2Z 900 →
    f64IsFinite gj = true ∧
    (f64ValRat gj - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
      2 * (P.n : Rat) * u64 *
        finSum (fun i : Fin P.n => (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) +
      2 * (P.n : Rat) * eta64

private def SglSoftOk (zj lpW lnW sj : BitVec 64) : Prop :=
  f64IsFinite zj = true →
    (f64ValRat lpW < f64ValRat zj →
      (UnpackedFloat.sub .binary64 (unpackFloat .d zj) (unpackFloat .d lpW)).isNaN = false) →
    (f64ValRat zj < -f64ValRat lnW →
      (UnpackedFloat.add .binary64 (unpackFloat .d zj) (unpackFloat .d lnW)).isNaN = false) →
    sj = sglSoftFl zj lpW lnW

private theorem sgl_loop2_rate_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g0 g1 gw lg scale tStar : BitVec 64} {unif : Bool}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (gF : Fin P.effNg)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop}
    {btL : List (BitVec 64)} {ml : Mem 64}
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hVal : ValidatedProb ps pb P)
    (hbL : sb.betaWs.length = P.p) (hrL : sb.rWs.length = P.n) (hbtLL : btL.length = P.p)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hg01 : g0.toNat < g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (hgwPos : 0 < P.gWeight gF) (_hgwEq : gw = pb.gWws.getD gF.val 0#64)
    (_hLgEq : lg = sb.gfrobWs.getD gF.val 0#64)
    (hReady : SglLoop2Ready P gF pb sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs btL
      lg gw unif scale tStar)
    (hmL : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml)
    (hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R m' →
      (P.gKind gF = .groupSgl →
        Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs betaWs' rWs') →
      Q (md, ()) m') :
    wp Γ Q X (sglLoop2Sub probPtr stPtr ps.n g0 g1 gw lg
      (st.pBetaTmp + g0 * 8#64) unif scale tStar) ml := by
  unfold sglLoop2Sub
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_straight
  refine wp_loop_inv (ts := [i64, f64])
    (fun (j2, _, ()) ml2 =>
      g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
      ∃ b2 r2 : List (BitVec 64),
        b2.length = P.p ∧ r2.length = P.n ∧
        SglMem probPtr stPtr ps pb st sb b2 r2 btL R ml2 ∧
        (∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < j2.toNat) →
          b2.getD c.val 0#64 = sb.betaWs.getD c.val 0#64) ∧
        (∀ (Reg : Tier2BlockRegime P) (sInit : Fin P.effNg → Rat),
          SglStepPre P gF Reg sInit sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs →
          (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j2.toNat →
            f64IsFinite (b2.getD c.val 0#64) = true ∧
            f64ValRat (b2.getD c.val 0#64) =
              f64ValRat (sglLoop2NbWord pb lg gw unif scale tStar sb.betaWs btL c.val)) ∧
          (∀ i : Fin P.n, f64IsFinite (r2.getD i.val 0#64) = true ∧
            (f64ValRat (r2.getD i.val 0#64) -
              P.res (fun c => f64ValRat (b2.getD c.val 0#64)) i).abs ≤
              tier2DriftBound Reg j2.toNat)))
    (fun (j2, _, ()) _ => g1.toNat - j2.toNat)
    (fun J2 hJ2 => ?_)
    (fun J2 (j2, maxDiff, ()) ml2 hinv2 ih2 => ?_)
  · fsteps_straight
    refine hJ2 (g0, 0#64, ()) ml ⟨Nat.le_refl _, Nat.le_of_lt hg01, sb.betaWs, sb.rWs,
      hbL, hrL, hmL, fun _ _ => rfl, fun Reg sInit hPre => ?_⟩
    rw [hg0Eq]
    exact ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
      fun i => ⟨hPre.2.2.2.2.2.2.1 i, hPre.2.2.2.2.2.2.2.1 i⟩⟩
  · clear hmL
    rcases hinv2 with ⟨hg0j2, hj2g1, b2, r2, hb2L, hr2L, hm2, hLoc2, hAg2⟩
    fsteps_straight
    refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
    · -- Loop 2 body (`j2 < g1`)
      clear hQsgl
      have hj2Lt : j2.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
      have hj2p : j2.toNat < P.p := Nat.lt_of_lt_of_le hj2Lt hg1p
      let jF : Fin P.p := ⟨j2.toNat, hj2p⟩
      have hjb2 : j2.toNat < b2.length := hb2L.symm ▸ hj2p
      have hjbt : j2.toNat < btL.length := hbtLL.symm ▸ hj2p
      have hjrho : j2.toNat < pb.rhoWs.length := hrhoL.symm ▸ hj2p
      have hjlp : j2.toNat < pb.lpWs.length := hlpL.symm ▸ hj2p
      have hjln : j2.toNat < pb.lnWs.length := hlnL.symm ▸ hj2p
      have hjlo : j2.toNat < pb.loWs.length := hloL.symm ▸ hj2p
      have hjhi : j2.toNat < pb.hiWs.length := hhiL.symm ▸ hj2p
      have holdG : b2[j2.toNat]'hjb2 = b2.getD jF.val 0#64 := getElem_eq_getD b2 0#64 hjb2 rfl
      have holdEq0 : b2.getD jF.val 0#64 = sb.betaWs.getD jF.val 0#64 :=
        hLoc2 jF (fun h => Nat.lt_irrefl j2.toNat h.2)
      have hbtG : btL[j2.toNat]'hjbt = btL.getD jF.val 0#64 := getElem_eq_getD btL 0#64 hjbt rfl
      have hrhoG : pb.rhoWs[j2.toNat]'hjrho = pb.rhoWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.rhoWs 0#64 hjrho rfl
      have hlpG : pb.lpWs[j2.toNat]'hjlp = pb.lpWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.lpWs 0#64 hjlp rfl
      have hlnG : pb.lnWs[j2.toNat]'hjln = pb.lnWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.lnWs 0#64 hjln rfl
      have hloG : pb.loWs[j2.toNat]'hjlo = pb.loWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.loWs 0#64 hjlo rfl
      have hhiG : pb.hiWs[j2.toNat]'hjhi = pb.hiWs.getD jF.val 0#64 :=
        getElem_eq_getD pb.hiWs 0#64 hjhi rfl
      have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
      fsteps_straight
      refine wp_sgl_ld_st 9 st.pBeta hm2 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_beta j2 hm2 rfl hjb2 ?_
      fsteps_straight
      refine wp_join_same (ts := [f64])
        (fun (nb, ()) =>
          SglLoop2CoordReady pb lg gw unif scale tStar sb.betaWs btL jF.val →
            nb = sglLoop2NbWord pb lg gw unif scale tStar sb.betaWs btL jF.val)
        (fun _ (nb, ()) hnb => ?_) (fun Jnb hJnb => ?_)
      · -- After computing `nb`: `diff = nb - old_b; if (diff != 0.0) ...`
        fsteps_straight
        rename_i hdiffRel
        revert r hdiffRel; intro diff hdiffRel
        rw [holdG] at hdiffRel
        refine wp_join_group (ts := [f64])
          (fun _ ml3 =>
            ∃ b3 r3 : List (BitVec 64),
              b3.length = P.p ∧ r3.length = P.n ∧
              SglMem probPtr stPtr ps pb st sb b3 r3 btL R ml3 ∧
              (fcmpLeaf .ne .d diff 0#64 = true → b3 = b2.set jF.val nb) ∧
              (fcmpLeaf .ne .d diff 0#64 = false → b3 = b2) ∧
              (fcmpLeaf .ne .d diff 0#64 = true →
                ∀ i : Fin P.n, f64IsFinite (diff ^^^ ivSignMask) = true →
                  f64IsFinite (r2.getD i.val 0#64) = true →
                  r3.getD i.val 0#64 = f64Fma (diff ^^^ ivSignMask)
                    (pb.xWs.getD (jF.val * P.n + i.val) 0#64) (r2.getD i.val 0#64)) ∧
              (fcmpLeaf .ne .d diff 0#64 = false → r3 = r2))
          (fun _ (md3, ()) ml3 ⟨b3, r3, hb3, hr3, hm3, hB1, hB2, hR1, hR2⟩ => ?_)
          (fun J3 hJ3 => ?_)
        · fsteps_straight
          have hst := bv64_step_le hj2Lt hg1p hpM
          have hstep := sgl_loop2_step_pure hVal gF hb2L
            (hg0Eq ▸ hg0j2) (hg1Eq ▸ hj2Lt)
            hReady hLoc2 hAg2 hnb hdiffRel ⟨hB1, hB2⟩ ⟨hR1, hR2⟩
          refine ih2 (j2 + 1, md3, ()) ml3 hst.2.1 ?_
          dsimp only; rw [hst.1]
          exact ⟨Nat.le_trans hg0j2 (Nat.le_succ _), hst.1 ▸ hst.2.2,
            b3, r3, hb3, hr3, hm3, hstep.1, hstep.2⟩
        · fsteps_straight
          refine wp_jnz_split (fun hdT => ?_) (fun hdF => ?_)
          · -- `diff != 0.0`: store `st->beta[j2]`, call `axpy`, update `max_diff`
            dsimp only [Arg.val] at hdT
            fsteps_straight
            refine wp_sgl_ld_st 9 st.pBeta hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_st_beta j2 hm2 rfl hjb2 fun m3 hm3 => ?_
            fsteps_straight
            refine wp_sgl_ld_st 15 st.pR hm3 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_prob 3 ps.pX hm3 rfl (by decide) rfl ?_
            fsteps_straight
            refine axpy_sgl_wp hAxpy rfl hm3 hVal hj2p hr2L fun r3 m4 hr3L hm4 hFma => ?_
            fsteps_straight
            refine wp_join_same (ts := [f64]) (fun _ => True)
              (fun _ (md3, ()) _ => by
                fsteps_straight
                exact hJ3 (md3, ()) m4 ⟨b2.set j2.toNat nb, r3, (List.length_set).trans hb2L,
                  hr3L, hm4, fun _ => rfl, fun hf => Bool.noConfusion (hdT.symm.trans hf),
                  fun _ => hFma, fun hf => Bool.noConfusion (hdT.symm.trans hf)⟩)
              (fun Jmd hJmd => by
                fsteps_straight
                exact wp_jnz_split (fun _ => by fsteps_straight; exact hJmd _ trivial)
                  (fun _ => by fsteps_straight; exact hJmd _ trivial))
          · dsimp only [Arg.val] at hdF
            fsteps_straight
            exact hJ3 (maxDiff, ()) ml2 ⟨b2, r2, hb2L, hr2L, hm2,
              fun ht => Bool.noConfusion (hdF.symm.trans ht), fun _ => rfl,
              fun ht => Bool.noConfusion (hdF.symm.trans ht), fun _ => rfl⟩
      · -- Entry of `if (uniform_unb) ... else if (t_star > 0.0) ... else iv_clamp`
        fsteps_straight
        refine wp_jnz_split (fun hunifT => ?_) (fun hunifF => ?_)
        · -- `uniform_unb = true`
          dsimp only [Arg.val] at hunifT
          fsteps_straight
          refine wp_sgl_ld_betaTmp_off g0 j2 hm2 rfl hjbt ?_
          fsteps_straight
          rename_i p1 hp1Rel hzjRel
          revert r hzjRel; intro zj hzjRel
          rw [holdG, holdEq0] at hp1Rel; rw [hbtG] at hzjRel
          refine wp_join_same (ts := [f64])
            (fun (sj, ()) =>
              SglLoop2CoordReady pb lg gw unif scale tStar sb.betaWs btL jF.val →
                sj = sglSoftFl (sglZjWord lg sb.betaWs btL jF.val)
                  (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64))
            (fun _ (sj, ()) hsj => ?_) (fun Jsj hJsj => ?_)
          · fsteps_straight
            rename_i hnbRel
            revert r hnbRel; intro nbW hnbRel
            refine hJnb (nbW, ()) fun hCR => ?_
            have ⟨_, _, _, _, _, hmulNN⟩ := hCR.1 hunifT
            rw [hsj hCR] at hnbRel
            have heq := floatResultRel_eq_pack_of_res_not_nan hnbRel hmulNN
            unfold sglLoop2NbWord; simp only [hunifT, ↓reduceIte]; exact heq
          · fsteps_straight
            refine wp_sgl_ld_prob 5 ps.pLamPos hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_lp j2 hm2 rfl hjlp ?_
            fsteps_straight
            refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
            · dsimp only [Arg.val] at hgt
              fsteps_straight
              refine wp_sgl_ld_prob 5 ps.pLamPos hm2 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_sgl_ld_lp j2 hm2 rfl hjlp ?_
              fsteps_straight
              rename_i hSubRel
              revert r hSubRel; intro rSub hSubRel
              refine hJsj (rSub, ()) fun hCR => ?_
              have ⟨hp1NN, hzjNN, hzjF, hlpNN, _, _⟩ := hCR.1 hunifT
              rw [hlpG] at hgt hSubRel
              have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
              rw [hp1Eq] at hzjRel
              have hzjEq : zj = sglZjWord lg sb.betaWs btL jF.val :=
                floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
              rw [hzjEq] at hgt hSubRel
              have hltR := (fcmpLeaf_eq_rat_gt hzjF hC.1).mp hgt
              unfold sglSoftFl; rw [hgt]; simp only [↓reduceIte]
              exact floatResultRel_eq_pack_of_res_not_nan hSubRel (hlpNN hltR)
            · dsimp only [Arg.val] at hgtF
              rw [hlpG] at hgtF
              fsteps_straight
              refine wp_join_same (ts := [f64])
                (fun (sj2, ()) =>
                  SglLoop2CoordReady pb lg gw unif scale tStar sb.betaWs btL jF.val →
                    sj2 = (if fcmpLeaf .lt .d (sglZjWord lg sb.betaWs btL jF.val)
                        (pb.lnWs.getD jF.val 0#64 ^^^ ivSignMask) then
                      f64Add (sglZjWord lg sb.betaWs btL jF.val) (pb.lnWs.getD jF.val 0#64)
                      else 0#64))
                (fun _ (sj2, ()) hsj2 => by
                  fsteps_straight
                  refine hJsj (sj2, ()) fun hCR => ?_
                  have ⟨hp1NN, hzjNN, _, _, _, _⟩ := hCR.1 hunifT
                  have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
                  rw [hp1Eq] at hzjRel
                  have hzjEq : zj = sglZjWord lg sb.betaWs btL jF.val :=
                    floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
                  rw [hzjEq] at hgtF
                  unfold sglSoftFl; rw [hgtF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hsj2 hCR)
                (fun Jsj2 hJsj2 => ?_)
              fsteps_straight
              refine wp_sgl_ld_prob 6 ps.pLamNeg hm2 rfl (by decide) rfl ?_
              fsteps_straight
              refine wp_sgl_ld_ln j2 hm2 rfl hjln ?_
              fsteps_straight
              refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
              · change fcmpLeaf .lt .d zj (pb.lnWs[j2.toNat]'hjln ^^^ ivSignMask) = true at hlt
                fsteps_straight
                refine wp_sgl_ld_prob 6 ps.pLamNeg hm2 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_sgl_ld_ln j2 hm2 rfl hjln ?_
                fsteps_straight
                rename_i hAddRel
                revert r hAddRel; intro rAdd hAddRel
                refine hJsj2 (rAdd, ()) fun hCR => ?_
                have ⟨hp1NN, hzjNN, hzjF, _, hlnNN, _⟩ := hCR.1 hunifT
                rw [hlnG] at hlt hAddRel
                have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
                rw [hp1Eq] at hzjRel
                have hzjEq : zj = sglZjWord lg sb.betaWs btL jF.val :=
                  floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
                rw [hzjEq] at hlt hAddRel
                exact sgl_soft_lt_pure hC.2.2.1 hzjF hlt hAddRel hlnNN
              · change fcmpLeaf .lt .d zj (pb.lnWs[j2.toNat]'hjln ^^^ ivSignMask) = false at hltF
                fsteps_straight
                refine hJsj2 (0#64, ()) fun hCR => ?_
                have ⟨hp1NN, hzjNN, _, _, _, _⟩ := hCR.1 hunifT
                rw [hlnG] at hltF
                have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
                rw [hp1Eq] at hzjRel
                have hzjEq : zj = sglZjWord lg sb.betaWs btL jF.val :=
                  floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
                rw [hzjEq] at hltF
                rw [hltF]; simp only [Bool.false_eq_true, ↓reduceIte]
        · -- `uniform_unb = false`: `if (t_star > 0.0)`
          dsimp only [Arg.val] at hunifF
          fsteps_straight
          refine wp_join_same (ts := [f64])
            (fun (nb2, ()) =>
              SglLoop2CoordReady pb lg gw unif scale tStar sb.betaWs btL jF.val →
                nb2 = sglLoop2NbWord pb lg gw unif scale tStar sb.betaWs btL jF.val)
            (fun _ (nb2, ()) hnb2 => by fsteps_straight; exact hJnb (nb2, ()) hnb2)
            (fun Jnb2 hJnb2 => ?_)
          fsteps_straight
          refine wp_jnz_split (fun htsGt => ?_) (fun htsNg => ?_)
          · -- `t_star > 0.0`: `bwen_vsolv_scalar_prox_step`
            change fcmpLeaf .gt .d tStar 0#64 = true at htsGt
            fsteps_straight
            refine wp_sgl_ld_betaTmp_off g0 j2 hm2 rfl hjbt ?_
            fsteps_straight
            rename_i p1 hp1Rel hzjRel
            revert r hzjRel; intro zj hzjRel
            refine wp_sgl_ld_prob 7 ps.pRho hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_rho j2 hm2 rfl hjrho ?_
            fsteps_straight
            rename_i a1 ha1Rel qW hqRel haJRel
            revert r haJRel; intro aJ haJRel
            refine wp_sgl_ld_prob 5 ps.pLamPos hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_lp j2 hm2 rfl hjlp ?_
            fsteps_straight
            refine wp_sgl_ld_prob 6 ps.pLamNeg hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_ln j2 hm2 rfl hjln ?_
            fsteps_straight
            refine wp_sgl_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_lo j2 hm2 rfl hjlo ?_
            fsteps_straight
            refine wp_sgl_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_hi j2 hm2 rfl hjhi ?_
            fsteps_straight
            rw [holdG, holdEq0] at hp1Rel; rw [hbtG] at hzjRel; rw [hrhoG] at ha1Rel
            refine wp_join_same (ts := [f64])
              (fun (xjV, ()) =>
                ProxInputsOptGoodOrInf zj aJ (pb.lpWs.getD jF.val 0#64)
                  (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                  (pb.hiWs.getD jF.val 0#64) →
                  xjV = vsolvScalarProxStep zj aJ (pb.lpWs.getD jF.val 0#64)
                    (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                    (pb.hiWs.getD jF.val 0#64))
              (fun _ (xjV, ()) hProx => by
                fsteps_straight
                refine hJnb2 (xjV, ()) fun hCR => ?_
                have ⟨hp1NN, hzjNN, hqNN, ha1NN, haJNN, hGood⟩ := hCR.2 hunifF htsGt
                have hp1Eq := floatResultRel_eq_pack_of_res_not_nan hp1Rel hp1NN
                rw [hp1Eq] at hzjRel
                have hzjEq : zj = sglZjWord lg sb.betaWs btL jF.val :=
                  floatResultRel_eq_pack_of_res_not_nan hzjRel hzjNN
                have hqEq := floatResultRel_eq_pack_of_res_not_nan hqRel hqNN
                have ha1Eq := floatResultRel_eq_pack_of_res_not_nan ha1Rel ha1NN
                rw [ha1Eq, hqEq] at haJRel
                have haJEq := floatResultRel_eq_pack_of_res_not_nan haJRel haJNN
                unfold sglLoop2NbWord
                simp only [hunifF, Bool.false_eq_true, htsGt, ↓reduceIte]
                rw [hzjEq, haJEq] at hProx
                exact hProx hGood)
              (fun Jprox hJprox => by
                rw [hlpG, hlnG, hloG, hhiG]; exact sgl_prox_entry_wp hJprox)
          · -- `!(t_star > 0.0)`: `iv_clamp(0.0, lo[j2], hi[j2])`
            change fcmpLeaf .gt .d tStar 0#64 = false at htsNg
            have hloN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.loWs[j2.toNat]'hjlo &&& 9223372036854775807#64).toNat) :=
              hloG ▸ decodeLoBound_not_nan hC.2.2.2.2.2.2.1
            have hhiN' :
                ¬((9218868437227405312#64 : BitVec 64).toNat <
                  (pb.hiWs[j2.toNat]'hjhi &&& 9223372036854775807#64).toNat) :=
              hhiG ▸ decodeHiBound_not_nan hC.2.2.2.2.2.2.2
            fsteps_straight
            refine wp_sgl_ld_prob 8 ps.pLo hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_lo j2 hm2 rfl hjlo ?_
            fsteps_straight
            refine wp_sgl_ld_prob 9 ps.pHi hm2 rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_sgl_ld_hi j2 hm2 rfl hjhi ?_
            fsteps_straight
            refine wp_join_same (ts := [f64])
              (fun (cl, ()) => cl = ivClamp0 (pb.loWs.getD jF.val 0#64) (pb.hiWs.getD jF.val 0#64))
              (fun _ (cl, ()) hcl => by
                fsteps_straight
                refine hJnb2 (cl, ()) fun _ => ?_
                unfold sglLoop2NbWord
                simp only [hunifF, Bool.false_eq_true, htsNg, ↓reduceIte]; exact hcl)
              (fun Jcl hJcl => ?_)
            refine wp_join0_same False (fun _ hF => False.elim hF) (fun Jnan hJnan => ?_)
            fsteps_straight
            refine wp_jnz_f (by decide) ?_
            fsteps_straight
            refine wp_jnz_f (decide_eq_false_iff_not.mpr hloN') ?_
            fsteps_straight
            refine wp_jnz_f (decide_eq_false_iff_not.mpr hhiN') ?_
            fsteps_straight
            refine wp_jnz_split (fun hltT => ?_) (fun hltF => ?_)
            · fsteps_straight; apply hJcl
              have hltT' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64) = true := hloG ▸ hltT
              dsimp only [ivClamp0]; rw [hltT']; simp only [↓reduceIte]; exact hloG
            · fsteps_straight
              refine wp_jnz_split (fun hgtT => ?_) (fun hgtF => ?_)
              · fsteps_straight; apply hJcl
                have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64) = false := hloG ▸ hltF
                have hgtT' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD jF.val 0#64) = true := hhiG ▸ hgtT
                dsimp only [ivClamp0]; rw [hltF', hgtT']
                simp only [Bool.false_eq_true, ↓reduceIte]; exact hhiG
              · fsteps_straight; apply hJcl
                have hltF' : fcmpLeaf .lt .d 0#64 (pb.loWs.getD jF.val 0#64) = false := hloG ▸ hltF
                have hgtF' : fcmpLeaf .gt .d 0#64 (pb.hiWs.getD jF.val 0#64) = false := hhiG ▸ hgtF
                dsimp only [ivClamp0]; rw [hltF', hgtF']; rfl
    · -- Loop 2 exit (`!(j2 < g1)`)
      fsteps_straight
      have hjEq : j2.toNat = P.g1 gF := hg1Eq ▸ eq_of_le_of_not_ult hj2g1 hGeB
      rw [hjEq] at hLoc2 hAg2
      refine hQsgl maxDiff b2 r2 btL ml2 hb2L hr2L hbtLL hm2 fun hkind => ?_
      refine ⟨hLoc2, fun Reg sInit hcn2 hgfrobF hβ0Fin hr0Fin hr0Drift hHead0 => ?_⟩
      have hPre : SglStepPre P gF Reg sInit sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs :=
        ⟨hkind, hgwPos, hsz2, hcn2, hgfrobF hkind hgwPos, hβ0Fin, hr0Fin, hr0Drift, hHead0⟩
      have ⟨hAgE, hrE⟩ := hAg2 Reg sInit hPre
      exact (hReady Reg sInit hPre).2 b2 r2 hLoc2 hAgE (fun i => (hrE i).1) (fun i => (hrE i).2)

private theorem sgl_unif_step_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg) {hg0p : P.g0 gF < P.p} {jF : Fin P.p}
    (hPrev : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val →
      P.rho c = P.rho ⟨P.g0 gF, hg0p⟩ ∧ P.lo c = none ∧ P.hi c = none)
    (hneF : fcmpLeaf .ne .d (pb.rhoWs.getD jF.val 0#64) (pb.rhoWs.getD (P.g0 gF) 0#64) = false)
    (hloInf : (pb.loWs.getD jF.val 0#64 &&& 9218868437227405312#64) = 9218868437227405312#64)
    (hhiInf : (pb.hiWs.getD jF.val 0#64 &&& 9218868437227405312#64) = 9218868437227405312#64) :
    ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val + 1 →
      P.rho c = P.rho ⟨P.g0 gF, hg0p⟩ ∧ P.lo c = none ∧ P.hi c = none := by
  have hC0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨P.g0 gF, hg0p⟩
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  have hrhoEq : P.rho jF = P.rho ⟨P.g0 gF, hg0p⟩ := by
    rw [← hC.2.2.2.2.2.1, ← hC0.2.2.2.2.2.1]
    exact fcmp_ne_false_valRat_eq hC.2.2.2.2.1 hC0.2.2.2.2.1 hneF
  have hloNF : f64IsFinite (pb.loWs.getD jF.val 0#64) = false :=
    Bool.eq_false_iff.mpr fun hf => (f64IsFinite_iff_le_expMask _).mp hf hloInf
  have hhiNF : f64IsFinite (pb.hiWs.getD jF.val 0#64) = false :=
    Bool.eq_false_iff.mpr fun hf => (f64IsFinite_iff_le_expMask _).mp hf hhiInf
  intro c hc0 hc1
  by_cases hcj : c = jF
  · subst hcj
    exact ⟨hrhoEq, decodeLoBound_none_of_not_fin hC.2.2.2.2.2.2.1 hloNF,
      decodeHiBound_none_of_not_fin hC.2.2.2.2.2.2.2 hhiNF⟩
  · exact hPrev c hc0 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc1) fun h => hcj (Fin.ext h))

private theorem sgl_zbox_step_pure {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) (gF : Fin P.effNg) {jF : Fin P.p}
    (hPrev : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val →
      loSat (P.lo c) 0 ∧ hiSat (P.hi c) 0)
    (hloNG : fcmpLeaf .gt .d (pb.loWs.getD jF.val 0#64) 0#64 = false)
    (hhiNL : fcmpLeaf .lt .d (pb.hiWs.getD jF.val 0#64) 0#64 = false) :
    ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val + 1 →
      loSat (P.lo c) 0 ∧ hiSat (P.hi c) 0 := by
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  intro c hc0 hc1
  by_cases hcj : c = jF
  · subst hcj
    exact ⟨loSat_zero_of_not_gt hC.2.2.2.2.2.2.1 hloNG,
      hiSat_zero_of_not_lt hC.2.2.2.2.2.2.2 hhiNL⟩
  · exact hPrev c hc0 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc1) fun h => hcj (Fin.ext h))

private theorem sgl_scale_pos_pure {sNorm gw LgW rho0 q1 sub1 add1 sc1 : BitVec 64}
    (hgt : fcmpLeaf .gt .d sNorm gw = true)
    (hq1 : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d gw) (unpackFloat .d sNorm)) q1)
    (hsub1 : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d 0x3FF0000000000000#64) (unpackFloat .d q1)) sub1)
    (hadd1 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d LgW) (unpackFloat .d rho0)) add1)
    (hsc1 : floatResultRel .d (UnpackedFloat.div .binary64
      (unpackFloat .d sub1) (unpackFloat .d add1)) sc1) :
    (fcmpLeaf .gt .d sNorm gw = true →
      (UnpackedFloat.div .binary64 (unpackFloat .d gw) (unpackFloat .d sNorm)).isNaN = false →
      (UnpackedFloat.sub .binary64 (unpackFloat .d 0x3FF0000000000000#64)
        (unpackFloat .d (f64Div gw sNorm))).isNaN = false →
      (UnpackedFloat.add .binary64 (unpackFloat .d LgW) (unpackFloat .d rho0)).isNaN = false →
      (UnpackedFloat.div .binary64
        (unpackFloat .d (f64Sub 0x3FF0000000000000#64 (f64Div gw sNorm)))
        (unpackFloat .d (f64Add LgW rho0))).isNaN = false →
      sc1 = f64Div (f64Sub 0x3FF0000000000000#64 (f64Div gw sNorm)) (f64Add LgW rho0)) ∧
    (fcmpLeaf .gt .d sNorm gw = false → sc1 = 0#64) := by
  refine ⟨fun _ h1 h2 h3 h4 => ?_, fun hf => by rw [hgt] at hf; cases hf⟩
  have hq1E := floatResultRel_eq_pack_of_res_not_nan hq1 h1
  rw [hq1E] at hsub1
  have hsub1E := floatResultRel_eq_pack_of_res_not_nan hsub1 h2
  have hadd1E := floatResultRel_eq_pack_of_res_not_nan hadd1 h3
  rw [hsub1E, hadd1E] at hsc1
  exact floatResultRel_eq_pack_of_res_not_nan hsc1 h4

private theorem sgl_tStar_zero_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (pb : ProbBufs) {LgW gwW tHi : BitVec 64} {betaWs gradWs : List (BitVec 64)} {aEx bEx : Rat}
    (htHiF : f64IsFinite tHi = true) (htHiNN : 0 ≤ f64ValRat tHi)
    (htHiNG : fcmpLeaf .gt .d tHi 0#64 = false) :
    SglBisectRes R gF pb LgW gwW tHi betaWs gradWs aEx bEx 0#64 := by
  have htHi0 : f64ValRat tHi = 0 := by
    by_cases h0 : f64ValRat tHi = 0
    · exact h0
    · exfalso
      have h := (fcmpLeaf_gt_zero_iff htHiF).mpr (by grind)
      rw [h] at htHiNG; cases htHiNG
  have h0v : f64ValRat 0#64 = 0 := f64ValRat_zero
  refine ⟨f64IsFinite_zero, by rw [h0v]; decide,
    by rw [h0v]; exact Rat.le_of_lt (pow2Z_pos 481),
    Or.inr (Or.inr ⟨0, by rw [h0v]; have := eta64_pos; grind, pow2Z_pos (-398),
      Or.inl ⟨by rw [htHi0]; exact pow2Z_pos (-398), by rw [htHi0]; exact Rat.le_refl⟩⟩)⟩

private theorem sgl_guard_lt0_imp {P : UnifiedProb} {gF : Fin P.effNg} {g : BitVec 64}
    {sb : VsolvBufs} (hgltEff : g.toNat < sb.gfrobWs.length)
    (hLgG : sb.gfrobWs[g.toNat]'hgltEff = sb.gfrobWs.getD gF.val 0#64)
    (hgwPos : 0 < P.gWeight gF)
    (hLt : fcmpLeaf .lt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = true) :
    P.gKind gF = .groupSgl →
    Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs sb.betaWs sb.rWs := by
  intro hkind
  refine ⟨fun _ _ => rfl, fun Reg _ _ hgf _ _ _ _ => ?_⟩
  have ⟨hLgF, hLgNN, _, _⟩ := sgl_lg_bounds (gF := gF) (hgf hkind hgwPos)
  have hlt := (fcmpLeaf_eq_rat_lt (hLgG ▸ hLgF) f64IsFinite_zero).mp hLt
  rw [hLgG, f64ValRat_zero] at hlt
  exact False.elim (by grind)

private theorem sgl_guard_nonfin_imp {P : UnifiedProb} {gF : Fin P.effNg} {g : BitVec 64}
    {sb : VsolvBufs} (hgltEff : g.toNat < sb.gfrobWs.length)
    (hLgG : sb.gfrobWs[g.toNat]'hgltEff = sb.gfrobWs.getD gF.val 0#64)
    (hgwPos : 0 < P.gWeight gF)
    (hNf : (sb.gfrobWs[g.toNat]'hgltEff &&& 9218868437227405312#64) = 9218868437227405312#64) :
    P.gKind gF = .groupSgl →
    Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs sb.betaWs sb.rWs := by
  intro hkind
  refine ⟨fun _ _ => rfl, fun Reg _ _ hgf _ _ _ _ => ?_⟩
  have ⟨hLgF, _, _, _⟩ := sgl_lg_bounds (gF := gF) (hgf hkind hgwPos)
  exact False.elim (((f64IsFinite_iff_expMask _).mp (hLgG ▸ hLgF)) hNf)

private theorem sgl_main_rate_wp {Γ : Env} {Q : Post [f64]} {X : XPost}
    {probPtr stPtr g g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} (gF : Fin P.effNg)
    {st : BwenVsolvStateStruct} {sb : VsolvBufs} {R : Mem 64 → Prop} {mem : Mem 64}
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTRateSpec)
    (hVal : ValidatedProb ps pb P) (hWf : VsolvBufsWf P.n P.p P.ng st sb)
    (hg : g.toNat < P.effNg) (hgEq : gF = ⟨g.toNat, hg⟩)
    (hg0Eq : g0.toNat = P.g0 gF) (hg1Eq : g1.toNat = P.g1 gF)
    (hg01 : g0.toNat < g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hsz2 : 2 ≤ P.g1 gF - P.g0 gF)
    (hgwPos : 0 < P.gWeight gF) (hgwEq : gw = pb.gWws.getD gF.val 0#64)
    (hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem)
    (hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (m' : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R m' →
      (P.gKind gF = .groupSgl →
        Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs betaWs' rWs') →
      Q (md, ()) m') :
    wp Γ Q X (sglMainSub probPtr stPtr g ps.n g0 g1 gw) mem := by
  unfold sglMainSub
  have hpM := P.hp.2
  have hg0p : P.g0 gF < P.p := Nat.lt_of_lt_of_le (P.hgPtrMono gF) (P.g1_le_p gF)
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hWfMk : ∀ (b r bt : List (BitVec 64)), b.length = P.p → r.length = P.n → bt.length = P.p →
      VsolvBufsWf P.n P.p P.ng st { sb with betaWs := b, rWs := r, betaTmpWs := bt } :=
    fun _ _ _ hb' hr' hbt' => ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩
  have hgltEff : g.toNat < sb.gfrobWs.length := hgfL.symm ▸ hg
  have hLgG : sb.gfrobWs[g.toNat]'hgltEff = sb.gfrobWs.getD gF.val 0#64 :=
    hgEq ▸ getElem_eq_getD sb.gfrobWs 0#64 hgltEff rfl
  have hrho0Idx : g0.toNat < pb.rhoWs.length := hrhoL.symm ▸ hg0Eq.symm ▸ hg0p
  have hrho0G : pb.rhoWs[g0.toNat]'hrho0Idx = pb.rhoWs.getD (P.g0 gF) 0#64 :=
    getElem_eq_getD pb.rhoWs 0#64 hrho0Idx hg0Eq
  fsteps_straight
  refine wp_sgl_ld_st 14 st.pGrpFrob hm0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_sgl_ld_gfrob g hm0 rfl hgltEff ?_
  fsteps_straight
  refine wp_jnz_split (fun _ => ?_) (fun hNfB => ?_)
  · fsteps_straight
    refine wp_jnz_split (fun hLt0 => ?_) (fun _ => ?_)
    · fsteps_straight
      exact hQsgl 0#64 sb.betaWs sb.rWs sb.betaTmpWs mem hbL hrL hbtL hm0
        (sgl_guard_lt0_imp hgltEff hLgG hgwPos hLt0)
    · clear hgfL; let LgW := sb.gfrobWs.getD gF.val 0#64
      fsteps_straight
      refine wp_sgl_ld_prob 7 ps.pRho hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_rho g0 hm0 rfl hrho0Idx ?_
      fsteps_straight
      refine wp_sgl_ld_st 18 st.pBetaTmp hm0 rfl (by decide) rfl ?_
      fsteps_straight
      -- Loop 1: `while (j < g1)` (mutates only `betaTmpWs`)
      refine wp_loop_inv (ts := [.bool, .bool, f64, f64, i64])
        (fun (unif, zbox, sSq, tHiSq, j, ()) ml =>
          g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
          (unif = true → fcmpLeaf .gt .d LgW 0#64 = true ∧
            ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j.toNat →
              P.rho c = P.rho ⟨P.g0 gF, hg0p⟩ ∧ P.lo c = none ∧ P.hi c = none) ∧
          (zbox = true → ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < j.toNat →
            loSat (P.lo c) 0 ∧ hiSat (P.hi c) 0) ∧
          ∃ btL : List (BitVec 64), btL.length = P.p ∧
            SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs btL R ml ∧
            SglLoop1MathInv P gF pb sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs btL LgW sSq tHiSq j.toNat)
        (fun (_, _, _, _, j, ()) _ => g1.toNat - j.toNat)
        (fun J1 hJ1 => ?_)
        (fun J1 (unif, zbox, sSq, tHiSq, j, ()) ml hinv1 ih1 => ?_)
      · fsteps_straight
        refine hJ1 _ mem ⟨Nat.le_refl _, Nat.le_of_lt hg01,
          fun h => ⟨by dsimp only [LgW]; rw [← hLgG]; exact h,
            fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hg0Eq ▸ h2)) (Nat.lt_irrefl _)⟩,
          fun _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (hg0Eq ▸ h2)) (Nat.lt_irrefl _),
          sb.betaTmpWs, hbtL, hm0, fun Reg sInit _ _ => ?_⟩
        dsimp only [SglLoop1MathInv]
        have h0v : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        rw [hg0Eq, Nat.sub_self, rangeSum_empty _, rangeSum_empty _, h0v]
        exact ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
          f64IsFinite_zero, by grind, Rat.le_refl, by grind, by grind, by grind,
          f64IsFinite_zero, by grind, Rat.le_refl, by grind, by grind, by grind⟩
      · clear hm0
        rcases hinv1 with ⟨hg0j, hjg1, hUnifI, hZboxI, btL, hbtLL, hmL, hMath1⟩
        fsteps_straight
        refine wp_jnz_split (fun hLtB => ?_) (fun hGeB => ?_)
        · -- Loop 1 body (`j < g1`)
          clear hBisect hQsgl
          have hjLt : j.toNat < g1.toNat := decide_eq_true_iff.mp hLtB
          have hjp : j.toNat < P.p := Nat.lt_of_lt_of_le hjLt hg1p
          let jF : Fin P.p := ⟨j.toNat, hjp⟩
          have hjrho : j.toNat < pb.rhoWs.length := hrhoL.symm ▸ hjp
          have hjlo : j.toNat < pb.loWs.length := hloL.symm ▸ hjp
          have hjhi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjp
          have hjlp : j.toNat < pb.lpWs.length := hlpL.symm ▸ hjp
          have hjln : j.toNat < pb.lnWs.length := hlnL.symm ▸ hjp
          have hjb : j.toNat < sb.betaWs.length := hbL.symm ▸ hjp
          have hjbt : j.toNat < btL.length := hbtLL.symm ▸ hjp
          have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
          have hrhoG : pb.rhoWs[j.toNat]'hjrho = pb.rhoWs.getD jF.val 0#64 :=
            getElem_eq_getD pb.rhoWs 0#64 hjrho rfl
          have hloG : pb.loWs[j.toNat]'hjlo = pb.loWs.getD jF.val 0#64 :=
            getElem_eq_getD pb.loWs 0#64 hjlo rfl
          have hhiG : pb.hiWs[j.toNat]'hjhi = pb.hiWs.getD jF.val 0#64 :=
            getElem_eq_getD pb.hiWs 0#64 hjhi rfl
          have hlpG : pb.lpWs[j.toNat]'hjlp = pb.lpWs.getD jF.val 0#64 :=
            getElem_eq_getD pb.lpWs 0#64 hjlp rfl
          have hlnG : pb.lnWs[j.toNat]'hjln = pb.lnWs.getD jF.val 0#64 :=
            getElem_eq_getD pb.lnWs 0#64 hjln rfl
          have hbG : sb.betaWs[j.toNat]'hjb = sb.betaWs.getD jF.val 0#64 :=
            getElem_eq_getD sb.betaWs 0#64 hjb rfl
          fsteps_straight
          refine wp_join_same (ts := [.bool])
            (fun (unif', ()) =>
              unif' = true → fcmpLeaf .gt .d LgW 0#64 = true ∧
                ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val + 1 →
                  P.rho c = P.rho ⟨P.g0 gF, hg0p⟩ ∧ P.lo c = none ∧ P.hi c = none)
            (fun _ (unif', ()) hUnif' => ?_) (fun Junif hJunif => ?_)
          · fsteps_straight
            refine wp_join_same (ts := [.bool])
              (fun (zbox', ()) =>
                zbox' = true → ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < jF.val + 1 →
                  loSat (P.lo c) 0 ∧ hiSat (P.hi c) 0)
              (fun _ (zbox', ()) hZbox' => ?_) (fun Jzb hJzb => ?_)
            · fsteps_straight
              refine wp_join_same (ts := [f64]) (fun (gj, ()) => SglDotOk P sb.rWs LgW jF gj)
                (fun _ (gj, ()) hgjDot => ?_) (fun Jgj hJgj => ?_)
              · fsteps_straight
                refine wp_sgl_st_betaTmp_off g0 j hmL rfl hjbt fun m1 hm1 => ?_
                clear hmL; fsteps_straight
                refine wp_sgl_ld_st 9 st.pBeta hm1 rfl (by decide) rfl ?_
                fsteps_straight
                refine wp_sgl_ld_beta j hm1 rfl hjb ?_
                fsteps_straight
                rename_i p1 hp1Rel hzjRel; revert r hzjRel; intro zj hzjRel
                rw [hLgG, hbG] at hp1Rel
                refine wp_join_same (ts := [f64])
                  (fun (sj, ()) =>
                    SglSoftOk zj (pb.lpWs.getD jF.val 0#64) (pb.lnWs.getD jF.val 0#64) sj)
                  (fun _ (sj, ()) hsjEq => ?_) (fun Jsj hJsj => ?_)
                · fsteps_straight
                  rename_i sqS hsqSRel hsSqRel; revert r hsSqRel; intro sSq' hsSqRel
                  refine wp_sgl_ld_prob 7 ps.pRho hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_rho j hm1 rfl hjrho ?_
                  fsteps_straight; rename_i ha1Rel; revert r ha1Rel; intro a1 ha1Rel
                  refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_lp j hm1 rfl hjlp ?_
                  fsteps_straight; refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_ln j hm1 rfl hjln ?_
                  fsteps_straight; refine wp_sgl_ld_prob 8 ps.pLo hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_lo j hm1 rfl hjlo ?_
                  fsteps_straight; refine wp_sgl_ld_prob 9 ps.pHi hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_hi j hm1 rfl hjhi ?_
                  fsteps_straight; rw [hLgG, hrhoG] at ha1Rel
                  refine wp_join_same (ts := [f64])
                    (fun (xInf, ()) =>
                      ProxInputsOptGoodOrInf zj a1 (pb.lpWs.getD jF.val 0#64)
                        (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                        (pb.hiWs.getD jF.val 0#64) →
                        xInf = vsolvScalarProxStep zj a1 (pb.lpWs.getD jF.val 0#64)
                          (pb.lnWs.getD jF.val 0#64) (pb.loWs.getD jF.val 0#64)
                          (pb.hiWs.getD jF.val 0#64))
                    (fun _ (xInf, ()) hProx => ?_)
                    (fun Jxi hJxi => by
                      rw [hlpG, hlnG, hloG, hhiG]; exact sgl_prox_entry_wp hJxi)
                  fsteps_straight
                  rename_i sqT hsqTRel htHiSqRel; revert r htHiSqRel; intro tHiSq' htHiSqRel
                  have hst := bv64_step_le hjLt hg1p hpM
                  have hGradUpd : ∀ k : Nat, (btL.set j.toNat gj).getD k 0#64 =
                      if k = jF.val then gj else btL.getD k 0#64 := fun k => by
                    by_cases hkj : k = jF.val
                    · rw [hkj, getD_set_self btL jF.val gj 0#64 hjbt]; simp only [↓reduceIte]
                    · rw [getD_set_ne btL jF.val k gj 0#64 hkj]; simp only [hkj, ↓reduceIte]
                  refine ih1 (unif', zbox', sSq', tHiSq', j + 1, ()) m1 hst.2.1 ?_
                  dsimp only; rw [hst.1]
                  exact ⟨Nat.le_trans hg0j (Nat.le_succ _), hst.1 ▸ hst.2.2,
                    hUnif', hZbox', btL.set j.toNat gj, (List.length_set).trans hbtLL, hm1,
                    sgl_loop1_step_pure hVal gF rfl (hg0Eq ▸ hg0j) (hg1Eq ▸ hjLt)
                      hMath1 hGradUpd hgjDot hp1Rel hzjRel hsjEq
                      hsqSRel hsSqRel ha1Rel hProx hsqTRel htHiSqRel⟩
                · -- Soft-threshold entry for `sj`
                  fsteps_straight
                  refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_lp j hm1 rfl hjlp ?_
                  fsteps_straight; refine wp_jnz_split (fun hgt => ?_) (fun hgtF => ?_)
                  · dsimp only [Arg.val] at hgt; fsteps_straight
                    refine wp_sgl_ld_prob 5 ps.pLamPos hm1 rfl (by decide) rfl ?_
                    fsteps_straight; refine wp_sgl_ld_lp j hm1 rfl hjlp ?_
                    fsteps_straight; rename_i hSubRel; revert r hSubRel; intro rSub hSubRel
                    refine hJsj (rSub, ()) fun hzjF hlpNN _ => ?_
                    rw [hlpG] at hgt hSubRel
                    have hltR := (fcmpLeaf_eq_rat_gt hzjF hC.1).mp hgt
                    unfold sglSoftFl; rw [hgt]; simp only [↓reduceIte]
                    exact floatResultRel_eq_pack_of_res_not_nan hSubRel (hlpNN hltR)
                  · dsimp only [Arg.val] at hgtF; rw [hlpG] at hgtF; fsteps_straight
                    refine wp_join_same (ts := [f64])
                      (fun (sj2, ()) =>
                        f64IsFinite zj = true →
                          (f64ValRat zj < -f64ValRat (pb.lnWs.getD jF.val 0#64) →
                            (UnpackedFloat.add .binary64 (unpackFloat .d zj)
                              (unpackFloat .d (pb.lnWs.getD jF.val 0#64))).isNaN = false) →
                          sj2 = (if fcmpLeaf .lt .d zj (pb.lnWs.getD jF.val 0#64 ^^^ ivSignMask)
                            then f64Add zj (pb.lnWs.getD jF.val 0#64) else 0#64))
                      (fun _ (sj2, ()) hsj2 => by
                        fsteps_straight
                        refine hJsj (sj2, ()) fun hzjF _ hlnNN => ?_
                        unfold sglSoftFl; rw [hgtF]; simp only [Bool.false_eq_true, ↓reduceIte]
                        exact hsj2 hzjF hlnNN)
                      (fun Jsj2 hJsj2 => ?_)
                    fsteps_straight
                    refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_
                    fsteps_straight; refine wp_sgl_ld_ln j hm1 rfl hjln ?_
                    fsteps_straight; refine wp_jnz_split (fun hlt => ?_) (fun hltF => ?_)
                    · change fcmpLeaf .lt .d zj (pb.lnWs[j.toNat]'hjln ^^^ ivSignMask) = true at hlt
                      fsteps_straight
                      refine wp_sgl_ld_prob 6 ps.pLamNeg hm1 rfl (by decide) rfl ?_
                      fsteps_straight; refine wp_sgl_ld_ln j hm1 rfl hjln ?_
                      fsteps_straight; rename_i hAddRel; revert r hAddRel; intro rAdd hAddRel
                      refine hJsj2 (rAdd, ()) fun hzjF hlnNN => ?_
                      rw [hlnG] at hlt hAddRel
                      exact sgl_soft_lt_pure hC.2.2.1 hzjF hlt hAddRel hlnNN
                    · change fcmpLeaf .lt .d zj
                        (pb.lnWs[j.toNat]'hjln ^^^ ivSignMask) = false at hltF
                      fsteps_straight
                      refine hJsj2 (0#64, ()) fun _ _ => ?_
                      rw [hlnG] at hltF; rw [hltF]; simp only [Bool.false_eq_true, ↓reduceIte]
              · -- `gj = (Lg > 0) ? dot(...) : 0.0`
                fsteps_straight; refine wp_jnz_split (fun _ => ?_) (fun hNg => ?_)
                · fsteps_straight
                  refine wp_sgl_ld_prob 3 ps.pX hmL rfl (by decide) rfl ?_
                  fsteps_straight; refine wp_sgl_ld_st 15 st.pR hmL rfl (by decide) rfl ?_
                  fsteps_straight
                  refine dot_sgl_wp hDot rfl hmL hVal hjp hrL fun dotVal hD => ?_
                  fsteps_straight; exact hJgj (dotVal, ()) fun _ => hD
                · change fcmpLeaf .gt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = false at hNg
                  fsteps_straight
                  refine hJgj (0#64, ()) fun hgt => ?_
                  exact Bool.noConfusion ((hLgG ▸ hNg).symm.trans hgt)
            · -- `zero_in_box` check
              fsteps_straight; refine wp_sgl_ld_prob 8 ps.pLo hmL rfl (by decide) rfl ?_
              fsteps_straight; refine wp_sgl_ld_lo j hmL rfl hjlo ?_
              fsteps_straight
              refine wp_jnz_split
                (fun _ => by fsteps_straight; exact hJzb (false, ()) (fun h => nomatch h))
                (fun hloNG => ?_)
              fsteps_straight; refine wp_sgl_ld_prob 9 ps.pHi hmL rfl (by decide) rfl ?_
              fsteps_straight; refine wp_sgl_ld_hi j hmL rfl hjhi ?_
              fsteps_straight
              refine wp_jnz_split
                (fun _ => by fsteps_straight; exact hJzb (false, ()) (fun h => nomatch h))
                (fun hhiNL => ?_)
              dsimp only [Arg.val] at hloNG hhiNL; fsteps_straight
              refine hJzb (zbox, ()) fun hzbT => ?_
              rw [hloG] at hloNG; rw [hhiG] at hhiNL
              exact sgl_zbox_step_pure hVal gF (hZboxI hzbT) hloNG hhiNL
          · -- `uniform_unb` check
            fsteps_straight; refine wp_sgl_ld_prob 7 ps.pRho hmL rfl (by decide) rfl ?_
            fsteps_straight; refine wp_sgl_ld_rho j hmL rfl hjrho ?_
            fsteps_straight
            refine wp_jnz_split
              (fun _ => by fsteps_straight; exact hJunif (false, ()) (fun h => nomatch h))
              (fun hneF => ?_)
            fsteps_straight; refine wp_sgl_ld_prob 8 ps.pLo hmL rfl (by decide) rfl ?_
            fsteps_straight; refine wp_sgl_ld_lo j hmL rfl hjlo ?_
            fsteps_straight
            refine wp_jnz_split
              (fun _ => by fsteps_straight; exact hJunif (false, ()) (fun h => nomatch h))
              (fun hloInfB => ?_)
            fsteps_straight; refine wp_sgl_ld_prob 9 ps.pHi hmL rfl (by decide) rfl ?_
            fsteps_straight; refine wp_sgl_ld_hi j hmL rfl hjhi ?_
            fsteps_straight
            refine wp_jnz_split
              (fun _ => by fsteps_straight; exact hJunif (false, ()) (fun h => nomatch h))
              (fun hhiInfB => ?_)
            dsimp only [Arg.val] at hneF hloInfB hhiInfB; fsteps_straight
            refine hJunif (unif, ()) fun huT => ?_
            have ⟨hLgGt, hPrev⟩ := hUnifI huT
            have hloInf : (pb.loWs[j.toNat]'hjlo &&& 9218868437227405312#64) =
                9218868437227405312#64 := bne_eq_false_iff_eq.mp hloInfB
            have hhiInf : (pb.hiWs[j.toNat]'hjhi &&& 9218868437227405312#64) =
                9218868437227405312#64 := bne_eq_false_iff_eq.mp hhiInfB
            rw [hrhoG, hrho0G] at hneF; rw [hloG] at hloInf; rw [hhiG] at hhiInf
            exact ⟨hLgGt, sgl_unif_step_pure hVal gF hPrev hneF hloInf hhiInf⟩
        · -- Loop 1 exit (`!(j < g1)`): `s_norm, t_hi`, `if/else if` (bisect), Loop 2
          have hjEq : j.toNat = P.g1 gF := hg1Eq ▸ eq_of_le_of_not_ult hjg1 hGeB
          rw [hjEq] at hUnifI hZboxI hMath1
          fsteps_straight
          rename_i sNorm hsNormRel htHiRel; revert r htHiRel; intro tHi htHiRel
          refine wp_join_same (ts := [f64, f64])
            (fun (scale, tStar, ()) =>
              SglLoop2Ready P gF pb sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs btL
                LgW gw unif scale tStar)
            (fun _ (scale, tStar, ()) hReady => ?_) (fun Jbr hJbr => ?_)
          · dsimp only at hReady ⊢
            have hReady' : SglLoop2Ready P gF pb sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs btL
                (sb.gfrobWs[g.toNat]'hgltEff) gw unif scale tStar := hLgG.symm ▸ hReady
            fsplit_wp (sgl_loop2_rate_wp gF hAxpy hVal hbL hrL hbtLL hg0Eq hg1Eq hg01 hg1p
              hsz2 hgwPos hgwEq hLgG hReady' hmL hQsgl)
          · fsteps_straight
            refine wp_jnz_split (fun hunifT => ?_) (fun hunifF => ?_)
            · -- `unif = true`: compute `scale`
              dsimp only [Arg.val] at hunifT
              have ⟨hLgGt, hUnb⟩ := hUnifI hunifT; fsteps_straight
              refine wp_join_same (ts := [f64])
                (fun (scale, ()) =>
                  SglScaleOk sNorm (pb.gWws.getD gF.val 0#64) LgW (pb.rhoWs.getD (P.g0 gF) 0#64)
                    scale)
                (fun _ (scale, ()) hSc => by
                  fsteps_straight
                  exact hJbr (scale, 0#64, ()) (by
                    rw [hunifT, hgwEq]
                    exact sgl_ready_unb hVal gF hLgGt hUnb hMath1 hsNormRel hSc))
                (fun Jsc hJsc => ?_)
              fsteps_straight; refine wp_jnz_split (fun hgt => ?_) (fun hf => ?_)
              · dsimp only [Arg.val] at hgt; fsteps_straight
                rename_i q1 hq1 sub1 hsub1 add1 hadd1 hsc1; revert r hsc1; intro sc1 hsc1
                rw [hgwEq] at hgt hq1; rw [hLgG, hrho0G] at hadd1
                exact hJsc (sc1, ()) (sgl_scale_pos_pure hgt hq1 hsub1 hadd1 hsc1)
              · dsimp only [Arg.val] at hf; fsteps_straight; rw [hgwEq] at hf
                exact hJsc (0#64, ()) ⟨(fun ht => by rw [hf] at ht; cases ht), fun _ => rfl⟩
            · -- `unif = false`: `if (Lg > 0 && !(zbox && s_norm <= gw) && t_hi > 0)`
              dsimp only [Arg.val] at hunifF; fsteps_straight
              refine wp_join_same (ts := [f64])
                (fun (tSt, ()) =>
                  SglLoop2Ready P gF pb sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs btL
                    LgW gw false 0#64 tSt)
                (fun _ (tSt, ()) hR => by
                  fsteps_straight; exact hJbr (0#64, tSt, ()) (by rw [hunifF]; exact hR))
                (fun Jts hJts => ?_)
              fsteps_straight
              refine wp_jnz_split (fun hLgGtB => ?_) (fun hLgNGB => ?_)
              · change fcmpLeaf .gt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = true at hLgGtB
                have hLgGt : fcmpLeaf .gt .d LgW 0#64 = true := by
                  dsimp only [LgW]; rw [← hLgG]; exact hLgGtB
                fsteps_straight
                refine wp_join0_same (zbox = false ∨ fcmpLeaf .le .d sNorm gw = false)
                  (fun _ _ => ?_) (fun Jnbz hJnbz => ?_)
                · fsteps_straight
                  refine wp_jnz_split (fun htHiGt => ?_) (fun htHiNG => ?_)
                  · dsimp only [Arg.val] at htHiGt; fsteps_straight
                    have hWfL := hWfMk sb.betaWs sb.rWs btL hbL hrL hbtLL
                    refine bisect_sgl_rate_wp hBisect rfl hmL hVal hWfL hg fun tSt hRes => ?_
                    fsteps_straight; refine hJts (tSt, ()) ?_; rw [hgwEq]
                    refine sgl_ready_tStar hVal gF hLgGt hMath1 htHiRel ?_
                    intro Reg Lg aEx bEx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
                      h11 β h12 h13 h14 h15 h16 h17 h18 h19 h20
                    have htHiPos : 0 < f64ValRat tHi := (fcmpLeaf_gt_zero_iff h8).mp htHiGt
                    subst hgEq; rw [← hLgG]
                    exact hRes Reg Lg aEx bEx h1 h2 h3 (hLgG.symm ▸ h4) (hLgG.symm ▸ h5) h6 h7 h8
                      htHiPos h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 (hLgG.symm ▸ h20)
                  · dsimp only [Arg.val] at htHiNG; fsteps_straight
                    refine hJts (0#64, ()) ?_; rw [hgwEq]
                    refine sgl_ready_tStar hVal gF hLgGt hMath1 htHiRel ?_
                    intro Reg _ _ _ _ _ _ _ _ _ _ htHiF htHiNN _ _ _ _ _ _ _ _ _ _ _ _
                    exact sgl_tStar_zero_pure Reg gF pb htHiF htHiNN htHiNG
                · fsteps_straight
                  refine wp_jnz_split (fun hzbT => ?_)
                    (fun hzbF => by fsteps_straight; exact hJnbz (Or.inl hzbF))
                  fsteps_straight
                  refine wp_jnz_split (fun hsLe => ?_)
                    (fun hsGt => by fsteps_straight; exact hJnbz (Or.inr hsGt))
                  dsimp only [Arg.val] at hzbT hsLe; fsteps_straight
                  refine hJts (0#64, ()) ?_; rw [hgwEq]
                  exact sgl_ready_zeroBox hVal gF hLgGt (hZboxI hzbT) hMath1 hsNormRel
                    (hgwEq ▸ hsLe)
              · change fcmpLeaf .gt .d (sb.gfrobWs[g.toNat]'hgltEff) 0#64 = false at hLgNGB
                fsteps_straight
                have hLgNG : fcmpLeaf .gt .d LgW 0#64 = false := by
                  dsimp only [LgW]; rw [← hLgG]; exact hLgNGB
                exact hJts (0#64, ()) (by rw [hgwEq]; exact sgl_ready_zeroX hVal gF hLgNG)
  · fsteps_straight
    exact hQsgl 0#64 sb.betaWs sb.rWs sb.betaTmpWs mem hbL hrL hbtL hm0
      (sgl_guard_nonfin_imp hgltEff hLgG hgwPos (bne_eq_false_iff_eq.mp hNfB))

/-- `bwen_vsolv_update_group_sgl` satisfies `bwenVsolvUpdateGroupSglRateSpec` (`<= std3`). -/
public theorem bwen_vsolv_update_group_sgl_rate_wp (Γ : Env)
    (hDot : Γ.Has "bwen_vsolv_dot" bwenVsolvDotSpec)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec)
    (hElit : Γ.Has "bwen_vsolv_update_group_elitist" bwenVsolvUpdateGroupElitistRateSpec)
    (hBisect : Γ.Has "bwen_vsolv_sgl_bisect_t" bwenVsolvSglBisectTRateSpec) :
    ∀ xs m Q X, bwenVsolvUpdateGroupSglRateSpec xs m Q X →
      Func.wp Γ bwen_vsolv_update_group_sgl_body xs m Q X := by
  rintro ⟨probPtr, stPtr, g, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, st, sb, R, hm, hVal, hWf, hg, hQ⟩
  let gF : Fin P.effNg := ⟨g.toNat, hg⟩
  unfold Func.wp bwen_vsolv_update_group_sgl_body
  dsimp only
  have hlpL : pb.lpWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL : pb.lnWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL : pb.rhoWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL : pb.loWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL : pb.hiWs.length = P.p := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWf0 := hWf
  rcases hWf with ⟨hbL, hthL, hscL, hcn2L, hcnhL, hgfL, hrL, hw2nL, hbpL, hbtL, hrtL⟩
  have hgBd := gPtr_bounds P g.toNat hg
  have hWfMk : ∀ (b r bt : List (BitVec 64)),
      b.length = P.p → r.length = P.n → bt.length = P.p →
      VsolvBufsWf P.n P.p P.ng st { sb with betaWs := b, rWs := r, betaTmpWs := bt } :=
    fun _ _ _ hb' hr' hbt' =>
      ⟨hb', hthL, hscL, hcn2L, hcnhL, hgfL, hr', hw2nL, hbpL, hbt', hrtL⟩
  have hQsgl : ∀ (md : BitVec 64) (betaWs' rWs' betaTmpWs' : List (BitVec 64)) (ml : Mem 64),
      betaWs'.length = P.p → rWs'.length = P.n → betaTmpWs'.length = P.p →
      SglMem probPtr stPtr ps pb st sb betaWs' rWs' betaTmpWs' R ml →
      (P.gKind gF = .groupSgl →
        Tier2GroupStepOk P gF sb.cn2Ws sb.gfrobWs sb.betaWs sb.rWs betaWs' rWs') →
      Q (md, ()) ml := by
    intro md betaWs' rWs' betaTmpWs' ml hbL' hrL' hbtL' hml hStep
    exact hQ md { sb with betaWs := betaWs', rWs := rWs', betaTmpWs := betaTmpWs' } ml
      rfl rfl rfl rfl rfl rfl rfl rfl (hWfMk _ _ _ hbL' hrL' hbtL') hml hStep
  clear hthL hscL hcnhL hw2nL hbpL hrtL
  have hm0 : SglMem probPtr stPtr ps pb st sb sb.betaWs sb.rWs sb.betaTmpWs R mem := hm
  clear hm
  fsteps_straight
  refine wp_sgl_ld_prob 0 ps.n hm0 (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_bwen_grp_start hm0 hVal hg fun _ g0 hg0 => ?_
  fsteps_straight
  refine wp_bwen_grp_end hm0 hVal hg fun _ g1 hg1 => ?_
  fsteps_straight
  refine wp_bwen_grp_weight hm0 hVal hg fun _ gw hgwF hgwV hgwEq => ?_
  have hg01 : g0.toNat < g1.toNat := hg0.symm ▸ hg1.symm ▸ hgBd.1
  have hg1p : g1.toNat ≤ P.p := hg1.symm ▸ hgBd.2
  have hg0p : g0.toNat < P.p := Nat.lt_of_lt_of_le hg01 hg1p
  clear hgBd
  fsteps_straight
  refine wp_jnz_split (fun hgwZ => ?_) (fun hgwNE => ?_)
  · -- Fast path 1: `gw == 0.0` -> `bwen_vsolv_update_group_elitist(prob, st, g)`
    have hgw0 : P.gWeight gF = 0 := by
      rw [← hgwV]; exact ((fcmpLeaf_eq_rat_eq hgwF f64IsFinite_zero).mp hgwZ).trans f64ValRat_zero
    fsteps_straight
    refine head_wp_call rfl (hElit _ mem _ X ⟨ps, pb, P, st, sb, R, hm0, hVal, hWf0, hg, ?_⟩)
    intro md sb' m' h1 h2 h3 h4 h5 h6 h7 _ h9 hWf' hm' hElitStep
    fsteps_straight
    exact hQ md sb' m' h1 h2 h3 h4 h5 h6 h7 h9 hWf' hm' (fun _ => hElitStep (Or.inr (Or.inr hgw0)))
  · fsteps_straight
    refine wp_jnz_split (fun hsub1B => ?_) (fun hsubNeB => ?_)
    · -- Fast path 2: `!(gw == 0.0)` and `g1 - g0 == 1ULL`
      clear hQ hWf0 hWfMk hElit hBisect hgfL
      have hsub1 : (g1 - g0) = 1#64 := beq_iff_eq.mp hsub1B
      have h1Eq : g1.toNat = g0.toNat + 1 := by
        have h := BitVec.toNat_sub_of_le (Nat.le_of_lt hg01)
        rw [hsub1] at h
        rw [← Nat.sub_add_cancel (Nat.le_of_lt hg01), ← h, Nat.add_comm]; rfl
      let j0 : Fin P.p := ⟨g0.toNat, hg0p⟩
      have hcn20 : g0.toNat < sb.cn2Ws.length := hcn2L.symm ▸ hg0p
      have hb0 : g0.toNat < sb.betaWs.length := hbL.symm ▸ hg0p
      have hrho0 : g0.toNat < pb.rhoWs.length := hrhoL.symm ▸ hg0p
      have hlp0 : g0.toNat < pb.lpWs.length := hlpL.symm ▸ hg0p
      have hln0 : g0.toNat < pb.lnWs.length := hlnL.symm ▸ hg0p
      have hlo0 : g0.toNat < pb.loWs.length := hloL.symm ▸ hg0p
      have hhi0 : g0.toNat < pb.hiWs.length := hhiL.symm ▸ hg0p
      have hcn2G : sb.cn2Ws[g0.toNat]'hcn20 = sb.cn2Ws.getD j0.val 0#64 :=
        getElem_eq_getD sb.cn2Ws 0#64 hcn20 rfl
      have hbG : sb.betaWs[g0.toNat]'hb0 = sb.betaWs.getD j0.val 0#64 :=
        getElem_eq_getD sb.betaWs 0#64 hb0 rfl
      have hrhoG : pb.rhoWs[g0.toNat]'hrho0 = pb.rhoWs.getD j0.val 0#64 :=
        getElem_eq_getD pb.rhoWs 0#64 hrho0 rfl
      have hlpG : pb.lpWs[g0.toNat]'hlp0 = pb.lpWs.getD j0.val 0#64 :=
        getElem_eq_getD pb.lpWs 0#64 hlp0 rfl
      have hlnG : pb.lnWs[g0.toNat]'hln0 = pb.lnWs.getD j0.val 0#64 :=
        getElem_eq_getD pb.lnWs 0#64 hln0 rfl
      have hloG : pb.loWs[g0.toNat]'hlo0 = pb.loWs.getD j0.val 0#64 :=
        getElem_eq_getD pb.loWs 0#64 hlo0 rfl
      have hhiG : pb.hiWs[g0.toNat]'hhi0 = pb.hiWs.getD j0.val 0#64 :=
        getElem_eq_getD pb.hiWs 0#64 hhi0 rfl
      fsteps_straight
      refine wp_sgl_ld_prob 3 ps.pX hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_st 9 st.pBeta hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_beta g0 hm0 rfl hb0 ?_
      fsteps_straight
      refine wp_sgl_ld_st 12 st.pColNorm2 hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_cn2 g0 hm0 rfl hcn20 ?_
      fsteps_straight
      refine wp_sgl_ld_prob 7 ps.pRho hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_rho g0 hm0 rfl hrho0 ?_
      fsteps_straight
      rename_i haJRel
      revert r haJRel; intro aJ haJRel
      rw [hcn2G, hrhoG] at haJRel
      refine wp_sgl_ld_st 15 st.pR hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine dot_sgl_wp hDot rfl hm0 hVal hg0p hrL fun dotVal hDotRes => ?_
      fsteps_straight
      rename_i lj2b hlj2bRel hcJRel
      revert r hcJRel; intro cJ hcJRel
      refine wp_sgl_ld_prob 5 ps.pLamPos hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_lp g0 hm0 rfl hlp0 ?_
      fsteps_straight
      rename_i hlpRel
      revert r hlpRel; intro lpEff hlpRel
      refine wp_sgl_ld_prob 6 ps.pLamNeg hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_ln g0 hm0 rfl hln0 ?_
      fsteps_straight
      rename_i hlnRel
      revert r hlnRel; intro lnEff hlnRel
      refine wp_sgl_ld_prob 8 ps.pLo hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_lo g0 hm0 rfl hlo0 ?_
      fsteps_straight
      refine wp_sgl_ld_prob 9 ps.pHi hm0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_sgl_ld_hi g0 hm0 rfl hhi0 ?_
      fsteps_straight
      rw [hcn2G, hbG] at hlj2bRel; rw [hlpG] at hlpRel; rw [hlnG] at hlnRel
      refine wp_join_same (ts := [f64])
        (fun (newB, ()) =>
          ProxInputsOptGoodOrInf cJ aJ lpEff lnEff
            (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64) →
            newB = vsolvScalarProxStep cJ aJ lpEff lnEff
              (pb.loWs.getD j0.val 0#64) (pb.hiWs.getD j0.val 0#64))
        (fun _ (newB, ()) hProx => ?_)
        (fun Jprox hJprox => by rw [hloG, hhiG]; exact sgl_prox_entry_wp hJprox)
      fsteps_straight
      rename_i hdiffRel
      revert r hdiffRel; intro diff hdiffRel
      rw [hbG] at hdiffRel
      refine wp_join0
        (fun ml' => ∃ b' r' : List (BitVec 64),
          b'.length = P.p ∧ r'.length = P.n ∧
          SglMem probPtr stPtr ps pb st sb b' r' sb.betaTmpWs R ml' ∧
          (fcmpLeaf .ne .d diff 0#64 = true → b' = sb.betaWs.set j0.val newB) ∧
          (fcmpLeaf .ne .d diff 0#64 = false → b' = sb.betaWs) ∧
          (fcmpLeaf .ne .d diff 0#64 = true →
            ∀ i : Fin P.n, f64IsFinite (diff ^^^ ivSignMask) = true →
              f64IsFinite (sb.rWs.getD i.val 0#64) = true →
              r'.getD i.val 0#64 = f64Fma (diff ^^^ ivSignMask)
                (pb.xWs.getD (j0.val * P.n + i.val) 0#64) (sb.rWs.getD i.val 0#64)) ∧
          (fcmpLeaf .ne .d diff 0#64 = false → r' = sb.rWs))
        (fun _ ml' ⟨b', r', hb', hr', hm', hB1, hB2, hR1, hR2⟩ => by
          fsteps_straight
          exact hQsgl _ b' r' sb.betaTmpWs ml' hb' hr' hbtL hm'
            (sgl_singleton_discharge_pure hVal gF hg0.symm
              (hg1.symm.trans h1Eq) hbL hgwF hgwV hDotRes haJRel hlj2bRel
              hcJRel hlpRel hlnRel hProx hdiffRel ⟨hB1, hB2⟩ ⟨hR1, hR2⟩))
        (fun J0 hJ0 => ?_)
      fsteps_straight
      refine wp_jnz_split (fun hdT => ?_) (fun hdF => ?_)
      · dsimp only [Arg.val] at hdT
        fsteps_straight
        refine wp_sgl_ld_st 9 st.pBeta hm0 rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_sgl_st_beta g0 hm0 rfl hb0 fun m1 hm1 => ?_
        fsteps_straight
        refine wp_sgl_ld_st 15 st.pR hm1 rfl (by decide) rfl ?_
        fsteps_straight
        refine axpy_sgl_wp hAxpy rfl hm1 hVal hg0p hrL fun rWs' m2 hrL' hm2 hFma => ?_
        fsteps_straight
        exact hJ0 m2 ⟨sb.betaWs.set g0.toNat newB, rWs', (List.length_set).trans hbL, hrL', hm2,
          fun _ => rfl, fun hf => Bool.noConfusion (hdT.symm.trans hf),
          fun _ => hFma, fun hf => Bool.noConfusion (hdT.symm.trans hf)⟩
      · dsimp only [Arg.val] at hdF
        fsteps_straight
        exact hJ0 mem ⟨sb.betaWs, sb.rWs, hbL, hrL, hm0,
          fun ht => Bool.noConfusion (hdF.symm.trans ht), fun _ => rfl,
          fun ht => Bool.noConfusion (hdF.symm.trans ht), fun _ => rfl⟩
    · -- Main path: `gw != 0.0` and `g1 - g0 != 1` (`2 ≤ g1 - g0`)
      have hsubNe : (g1 - g0) ≠ 1#64 := beq_eq_false_iff_ne.mp hsubNeB
      have hgwPos : 0 < P.gWeight gF := by
        have hnn := P.hgWeight gF
        by_cases h0 : P.gWeight gF = 0
        · exfalso
          have heq := (fcmpLeaf_eq_rat_eq hgwF f64IsFinite_zero).mpr
            (by rw [hgwV, h0, f64ValRat_zero])
          exact Bool.noConfusion (hgwNE.symm.trans heq)
        · exact Rat.lt_of_le_of_ne hnn (Ne.symm h0)
      have hsz2 : 2 ≤ P.g1 gF - P.g0 gF := by
        by_cases h1 : g1.toNat - g0.toNat = 1
        · exfalso
          have h := BitVec.toNat_sub_of_le (Nat.le_of_lt hg01)
          exact hsubNe (BitVec.eq_of_toNat_eq (by rw [h, h1]; rfl))
        · have hg0F : g0.toNat = P.g0 gF := hg0
          have hg1F : g1.toNat = P.g1 gF := hg1
          rw [← hg0F, ← hg1F]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.sub_pos_of_lt hg01) (Ne.symm h1))
      dsimp only
      fsplit_wp (sgl_main_rate_wp gF hDot hAxpy hBisect hVal hWf0 hg rfl hg0 hg1
        hg01 hg1p hsz2 hgwPos (hgwEq hgwPos) hm0 hQsgl)

#assert_std3 bwen_vsolv_update_group_sgl_rate_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2SglRate
