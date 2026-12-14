/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafCertify`: WP Proof for `bwen_l0_vsolv_leaf_certify`

Verifies function 12 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`) against
`bwenL0VsolvLeafCertifySpec`:
1. Calls `bwen_l0_vsolv_leaf_ccd` for `leaf_iters` sweeps on the leaf support.
2. Evaluates `bwen_l0_vsolv_leaf_primal_upper` and updates incumbent `(best_P_hi, beta_best)` if
   strictly improved (preserving box feasibility & `unifiedL0Obj ≤ best_P_hi`).
3. Evaluates `bwen_l0_vsolv_leaf_dual_lower` and outward-rounded gap
   `gap_hi = f64_next_up(best_P_hi - D_lo)`:
   - Soundness (`ok = true`): certifies `L0NodeDualCert` with `best_P_hi - D_lo ≤ tol`.
   - Completeness (`L0CompleteRegime` at any leaf with `l0LeafFpFloor < tol` and
     `l0LeafIterBound ≤ leaf_iters`): guarantees `ok = true` via `Spec.l0_leaf_gap_closes`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCertify

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Regime & Objective Bridge Helpers (`<= std3`) -/

private theorem lc_state_split_cert (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) :
    BwenL0VsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
           st.nodesExplored]) := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).drop 9 = [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

private def LcFlatMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
      st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
      st.cert.errCode, st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo,
      st.maxGapHi, st.nodesExplored] ⋆
    array64 st.pBetaBest sb.betaBestWs ⋆ array64 st.pBetaCand sb.betaCandWs ⋆
    array64 st.pThetaCand sb.thetaCandWs ⋆ array64 st.pRCand sb.rCandWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array (t := i8) st.pCurAssign sb.curAssignBs ⋆
    array (t := i8) st.pStackBuf sb.stackBs ⋆
    (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp
       else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 lam0Ptr lam0Ws ⋆ R)

private theorem lc_flat_iff {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st sb R m0 := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords L0VsolvStateMem BwenL0VsolvStateMem
    BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords LcFlatMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)

private def LcPtEq (st st0 : BwenL0VsolvStateStruct) : Prop :=
  st.pBetaBest = st0.pBetaBest ∧ st.pBetaCand = st0.pBetaCand ∧
  st.pThetaCand = st0.pThetaCand ∧ st.pRCand = st0.pRCand ∧
  st.pWork2n = st0.pWork2n ∧ st.pCurAssign = st0.pCurAssign ∧
  st.pStackBuf = st0.pStackBuf ∧ st.nodesExplored = st0.nodesExplored

private theorem unifiedL0Obj_eq_primalL0Obj {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    (hl0 : L0ValidProb P lam0)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) (β : RVec P.p) :
    unifiedL0Obj P lam0 β =
      (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv).primalL0Obj β := by
  unfold unifiedL0Obj L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord toL0BwenProb
    UnifiedProb.toBwenProblem BwenProblem.res UnifiedProb.res vecSub
    BwenProblem.matVec UnifiedProb.matVec BwenProblem.penCoord UnifiedProb.penCoord
  have hf : (finSum fun j : Fin P.p =>
      (if β j = 0 then 0 else lam0 j) +
        (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
          P.rho j / 2 * ratSq (β j))) =
    (finSum fun j : Fin P.p =>
      (P.lamPos j * ratPosPart (β j) + P.lamNeg j * ratNegPart (β j) +
          P.rho j / 2 * ratSq (β j)) +
        if β j = 0 then 0 else lam0 j) :=
    finSum_congr fun j => by split <;> grind
  rw [hf]

private theorem unifiedL0Obj_nonneg {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0 : L0ValidProb P lam0) (β : RVec P.p) : 0 ≤ unifiedL0Obj P lam0 β := by
  unfold unifiedL0Obj
  have h1 : 0 ≤ (1 / 2) * normSq (P.res β) :=
    Rat.mul_nonneg (by grind) (normSq_nonneg _)
  have h2 : 0 ≤ finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) :=
    finSum_nonneg fun j => by
      have hl0 : 0 ≤ (if β j = 0 then 0 else lam0 j) := by
        split; exact Rat.le_refl; exact (hL0.2.2.2 j).2.2
      unfold UnifiedProb.penCoord ratPosPart ratNegPart
      have hp : 0 ≤ P.lamPos j * (if 0 ≤ β j then β j else 0) :=
        Rat.mul_nonneg (P.hlamPos j) (by split <;> grind)
      have hn : 0 ≤ P.lamNeg j * (if β j ≤ 0 then -β j else 0) :=
        Rat.mul_nonneg (P.hlamNeg j) (by split <;> grind)
      have hr : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
        Rat.mul_nonneg (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
      grind
  grind

private theorem leafBoxFeas_imp_unifiedBoxFeas {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {a : Fin P.p → NodeState} {β : RVec P.p}
    (hβ : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β) :
    P.BoxFeas β := by
  intro j
  have hlo0 : loVal j ≤ 0 := by have h := (hl0.2.2.2 j).1; rw [hlo j] at h; exact h
  have hhi0 : 0 ≤ hiVal j := by have h := (hl0.2.2.2 j).2.1; rw [hhi j] at h; exact h
  have hj := hβ j
  dsimp only [leafBwenProb, toL0BwenProb, UnifiedProb.toBwenProblem] at hj
  unfold loSat hiSat; rw [hlo j, hhi j]
  by_cases ha0 : a j = .fixed0
  · simp only [ha0, ↓reduceIte] at hj; grind
  · simp only [ha0, ↓reduceIte] at hj; exact hj

private theorem lc_theta_abs_le_mrHat {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {a : Fin P.p → NodeState} {β : RVec P.p} {θ : RVec P.n}
    (hβ : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β)
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).res β i).abs ≤
        l0LeafDeltaR0 Rg) :
    ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat Rg := by
  let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
  let B_a := leafBwenProb Pl0 a
  let R_a := leafRegimeOf Pl0 Rg a
  intro i
  have hres : (B_a.res β i).abs ≤ Rg.M_r := by
    have hsum : finSum (fun j : Fin P.p => (B_a.X i j * β j).abs) ≤
        (P.p : Rat) * Rg.M_X * Rg.M_β := by
      have hc : (P.p : Rat) * Rg.M_X * Rg.M_β = (P.p : Rat) * (Rg.M_X * Rg.M_β) := by grind
      rw [hc, ← finSum_const (n := P.p)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R_a.hX i j)
        (R_a.boxFeas_abs_le hβ j)
    unfold BwenProblem.res vecSub BwenProblem.matVec
    have ht := rat_abs_add_le (B_a.y i) (-(finSum fun j => B_a.X i j * β j))
    rw [rat_abs_neg, show B_a.y i + -(finSum fun j => B_a.X i j * β j) =
      B_a.y i - finSum (fun j => B_a.X i j * β j) by grind] at ht
    have hl1 := finSum_abs_le (fun j : Fin P.p => B_a.X i j * β j)
    have hy : (B_a.y i).abs ≤ Rg.M_y := R_a.hy i
    unfold BwenBoxRegime.M_r; grind
  have htri := rat_abs_add_le (θ i - B_a.res β i) (B_a.res β i)
  rw [show θ i - B_a.res β i + B_a.res β i = θ i by grind] at htri
  have hδ : l0LeafDeltaR0 Rg ≤ l0LeafDeltaRMax Rg := by
    unfold l0LeafDeltaR0 l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt u64_pos))
      Rg.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) (Rat.le_of_lt eta64_pos)
    grind
  have he := hθErr i
  unfold l0LeafMrHat; grind

private theorem lc_primal_upper_le_pow2_1018 {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    {β : RVec P.p} (hβBox : P.BoxFeas β) :
    unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0 ≤ pow2Z 1018 := by
  have hBds := l0_regime_pow2_bounds Rg hL0.2.2.1
  have hMr413 := hBds.1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hp12 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  have hβBoxB : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β := fun j => by
    have hj := hβBox j; unfold loSat hiSat at hj; rw [hlo j, hhi j] at hj; exact hj
  have hresMr : ∀ i : Fin P.n, (P.res β i).abs ≤ Rg.M_r := fun i => by
    have hsum : finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤
        (P.p : Rat) * Rg.M_X * Rg.M_β := by
      have hc : (P.p : Rat) * Rg.M_X * Rg.M_β = (P.p : Rat) * (Rg.M_X * Rg.M_β) := by grind
      rw [hc, ← finSum_const (n := P.p)]
      refine finSum_le fun j => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (Rg.hX i j)
        (Rg.boxFeas_abs_le hβBoxB j)
    unfold UnifiedProb.res vecSub UnifiedProb.matVec
    have ht := rat_abs_add_le (P.y i) (-(finSum fun j => P.X i j * β j))
    rw [rat_abs_neg, show P.y i + -(finSum fun j => P.X i j * β j) =
      P.y i - finSum (fun j => P.X i j * β j) by grind] at ht
    have hl1 := finSum_abs_le (fun j : Fin P.p => P.X i j * β j)
    have hy : (P.y i).abs ≤ Rg.M_y := Rg.hy i
    unfold BwenBoxRegime.M_r; grind
  have hfitLe : (1 / 2) * normSq (P.res β) ≤ pow2Z 846 := by
    have hns : normSq (P.res β) ≤ (P.n : Rat) * ratSq Rg.M_r := by
      unfold normSq; rw [← finSum_const (n := P.n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
      rw [rat_abs_eq Rg.M_r, ite_eq_left Rg.M_r_nonneg]; exact hresMr i
    have hMr2 := pow2Z_mul_le Rg.M_r_nonneg Rg.M_r_nonneg hMr413 hMr413 (c := 826) (by omega)
    have hnMr2 := pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hn20 hMr2 (c := 846) (by omega)
    have hnsNN := normSq_nonneg (P.res β)
    grind
  have hMpen1 : l0LeafCoordPenMax Rg M_lam0 ≤ pow2Z 602 := by
    unfold l0LeafCoordPenMax
    have h1 := pow2Z_mul_le Rg.hMlam Rg.hMβ Rg.hNoOverflow.2.2.2.1 Rg.hNoOverflow.2.2.1
      (c := 400) (by omega)
    have h2a := pow2Z_mul_le Rg.hMβ Rg.hMβ Rg.hNoOverflow.2.2.1 Rg.hNoOverflow.2.2.1
      (c := 400) (by omega)
    have h2b := pow2Z_mul_le Rg.hMρ (ratSq_nonneg _) Rg.hNoOverflow.2.2.2.2.1 h2a
      (c := 600) (by omega)
    have h2 : (1 / 2) * Rg.M_ρ * ratSq Rg.M_β ≤ pow2Z 600 := by
      have := Rat.mul_nonneg Rg.hMρ (ratSq_nonneg Rg.M_β); grind
    have h12 := pow2Z_sum_le h1 h2 (k := 600) (c := 601) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h12 hReg.2.1 (k := 601) (c := 602) (by omega) (by omega) (by omega)
  have hpenLe : finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) ≤
      pow2Z 614 := by
    have h1 : finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) ≤
        finSum (fun _ : Fin P.p => l0LeafCoordPenMax Rg M_lam0) := by
      refine finSum_le fun j => ?_
      have hβa := Rg.boxFeas_abs_le hβBoxB j
      have hl0 : (if β j = 0 then 0 else lam0 j) ≤ M_lam0 := by
        split; exact hReg.1; exact hReg.2.2 j
      unfold UnifiedProb.penCoord ratPosPart ratNegPart l0LeafCoordPenMax
      have hlin : P.lamPos j * (if 0 ≤ β j then β j else 0) +
          P.lamNeg j * (if β j ≤ 0 then -β j else 0) ≤ Rg.M_lam * Rg.M_β := by
        rw [rat_abs_le_iff] at hβa
        by_cases h0 : 0 ≤ β j
        · have h1 : P.lamPos j * β j ≤ Rg.M_lam * Rg.M_β :=
            rat_mul_le_mul (Rg.hlamNN j).1 h0 (Rg.hlam j).1 hβa.2
          have hneg : (if β j ≤ 0 then -β j else 0) = 0 := by split <;> grind
          rw [ite_eq_left h0, hneg]; grind
        · have h1 : P.lamNeg j * (-β j) ≤ Rg.M_lam * Rg.M_β :=
            rat_mul_le_mul (Rg.hlamNN j).2 (by grind : 0 ≤ -β j) (Rg.hlam j).2
              (by grind : -β j ≤ Rg.M_β)
          rw [ite_eq_right h0, ite_eq_left (by grind : β j ≤ 0)]; grind
      have hq : (P.rho j / 2) * ratSq (β j) ≤ (1 / 2) * Rg.M_ρ * ratSq Rg.M_β := by
        have hsq : ratSq (β j) ≤ ratSq Rg.M_β := by
          refine rat_sq_le_sq_of_abs_le ?_
          rw [rat_abs_eq Rg.M_β, ite_eq_left Rg.hMβ]; exact hβa
        have h2 := rat_mul_le_mul (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg _) (rat_div_le_div_of_nonneg_right (Rg.hrhoHi j) (by decide)) hsq
        grind
      grind
    rw [finSum_const] at h1
    have hMpenNN : 0 ≤ l0LeafCoordPenMax Rg M_lam0 := by
      unfold l0LeafCoordPenMax
      have := Rat.mul_nonneg Rg.hMlam Rg.hMβ
      have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) Rg.hMρ)
        (ratSq_nonneg Rg.M_β)
      have := hReg.1; grind
    exact Rat.le_trans h1
      (pow2Z_mul_le Rat.natCast_nonneg hMpenNN hp12 hMpen1 (c := 614) (by omega))
  -- Now bound `l0LeafPrimalFpErr Rg M_lam0 ≤ pow2Z 900`:
  have hFp900 : l0LeafPrimalFpErr Rg M_lam0 ≤ pow2Z 900 := by
    unfold l0LeafPrimalFpErr
    have hΔr : l0LeafPrimalResErr Rg ≤ pow2Z 378 := by
      unfold l0LeafPrimalResErr
      have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
      have ha := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
        (c := -48) (by omega)
      have hb := pow2Z_mul_le (by have := u64_pos; grind) Rg.M_r_nonneg ha hMr413
        (c := 365) (by omega)
      have hc := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
        eta64_le_pow2Z (c := -1070) (by omega)
      have hd := pow2Z_sum_le hb hc (k := 365) (c := 366) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ 20 * u64 * Rg.M_r + 20 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Rg.M_r_nonneg
        have := eta64_pos; grind
      exact pow2Z_mul_le Rat.natCast_nonneg hnn hp12 hd (c := 378) (by omega)
    have hΔrNN : 0 ≤ l0LeafPrimalResErr Rg := by
      unfold l0LeafPrimalResErr
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) Rg.M_r_nonneg
      have := eta64_pos; exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    have hrSum414 := pow2Z_sum_le hMr413 hΔr (k := 413) (c := 414) (by omega) (by omega) (by omega)
    have hr2_828 : ratSq (Rg.M_r + l0LeafPrimalResErr Rg) ≤ pow2Z 828 :=
      pow2Z_mul_le (by have := Rg.M_r_nonneg; grind) (by have := Rg.M_r_nonneg; grind)
        hrSum414 hrSum414 (c := 828) (by omega)
    have hfr831 : 2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
        4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64 ≤ pow2Z 831 := by
      have ha := pow2Z_mul_le Rg.M_r_nonneg hΔrNN hMr413 hΔr (c := 791) (by omega)
      have h2a := pow2Z_two_mul_le ha (c := 792) (by omega)
      have hb := pow2Z_mul_le hΔrNN hΔrNN hΔr hΔr (c := 756) (by omega)
      have h4uEq : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
      have h4eEq : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
      have hc := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg)) h4uEq hr2_828 (c := 777) (by omega)
      have h12 : 2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) ≤ pow2Z 793 :=
        pow2Z_sum_le (by grind : 2 * Rg.M_r * l0LeafPrimalResErr Rg ≤ pow2Z 792) hb
          (k := 792) (c := 793) (by omega) (by omega) (by omega)
      have h34 : 4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64 ≤ pow2Z 778 :=
        pow2Z_sum_le hc h4eEq (k := 777) (c := 778) (by omega) (by omega) (by omega)
      have h1234 := pow2Z_sum_le h12 h34 (k := 793) (c := 794) (by omega) (by omega) (by omega)
      have h794 : pow2Z 794 ≤ pow2Z 831 := pow2Z_le_of_le (by omega)
      grind
    have hfs853 : (P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg +
        ratSq (l0LeafPrimalResErr Rg) +
        4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
        (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64) ≤ pow2Z 853 := by
      have hfrNN : 0 ≤ 2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
          4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64 := by
        have := Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ 2 * Rg.M_r) hΔrNN
        have := ratSq_nonneg (l0LeafPrimalResErr Rg)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg))
        have := eta64_pos; grind
      have h1 := pow2Z_mul_le Rat.natCast_nonneg hfrNN hn20 hfr831 (c := 851) (by omega)
      have hnr2 := pow2Z_mul_le Rat.natCast_nonneg
        (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg)) hn20 hr2_828 (c := 848) (by omega)
      have h8u : 8 * u64 ≤ pow2Z (-50) := by
        have h := pow2Z_two_mul_le (by rw [four_u64_eq]; exact Rat.le_refl : 4 * u64 ≤ pow2Z (-51))
          (c := -50) (by omega)
        grind
      have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
        have h := pow2Z_two_mul_le
          (by rw [four_eta64_eq]; exact Rat.le_refl : 4 * eta64 ≤ pow2Z (-1073))
          (c := -1072) (by omega)
        grind
      have h2a := pow2Z_mul_le (by have := u64_pos; grind)
        (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)) h8u hnr2 (c := 798) (by omega)
      have h2b := pow2Z_sum_le h2a h8e (k := 798) (c := 799) (by omega) (by omega) (by omega)
      have h2NN : 0 ≤ 8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
            (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg)))
        have := eta64_pos; grind
      have h2 := pow2Z_mul_le Rat.natCast_nonneg h2NN hn20 h2b (c := 819) (by omega)
      exact pow2Z_sum_le h1 h2 (k := 851) (c := 853) (by omega) (by omega) (by omega)
    have hMfit855 : (P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
        ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
          4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
         (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64)) ≤ pow2Z 855 := by
      have hnr2 := pow2Z_mul_le Rat.natCast_nonneg
        (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg)) hn20 hr2_828 (c := 848) (by omega)
      exact pow2Z_sum_le hnr2 hfs853 (k := 853) (c := 855) (by omega) (by omega) (by omega)
    have hhf856 : (1 / 2) * ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg +
          ratSq (l0LeafPrimalResErr Rg) + 4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
          4 * eta64) +
        (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64)) +
        4 * u64 * ((1 / 2) * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
          ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
            4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
           (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64)))) + 4 * eta64 ≤ pow2Z 856 := by
      have h4u : 4 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have h4e : 4 * eta64 ≤ pow2Z 854 :=
        Rat.le_trans (by rw [four_eta64_eq]; exact Rat.le_refl) (pow2Z_le_of_le (by omega))
      have h856 : pow2Z 856 = 2 * pow2Z 855 := by rw [← pow2Z_add_one]; rfl
      have h855 : pow2Z 855 = 2 * pow2Z 854 := by rw [← pow2Z_add_one]; rfl
      have hfsNN : 0 ≤ (P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg +
          ratSq (l0LeafPrimalResErr Rg) + 4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
          4 * eta64) +
        (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64) := by
        have h1 : 0 ≤ 2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
            4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64 := by
          have := Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ 2 * Rg.M_r) hΔrNN
          have := ratSq_nonneg (l0LeafPrimalResErr Rg)
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
            (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg))
          have := eta64_pos; grind
        have h2 : 0 ≤ 8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64 := by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
            (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
              (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg)))
          have := eta64_pos; grind
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) h1
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) h2; grind
      have hMfitNN : 0 ≤ (P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
          ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
            4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
           (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64)) := by
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
          (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg))
        grind
      have hm := Rat.mul_le_mul_of_nonneg_right h4u
        (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) hMfitNN)
      have h53 : pow2Z 853 ≤ pow2Z 854 := pow2Z_le_of_le (by omega)
      grind
    have hMpenNN : 0 ≤ l0LeafCoordPenMax Rg M_lam0 := by
      unfold l0LeafCoordPenMax
      have := Rat.mul_nonneg Rg.hMlam Rg.hMβ
      have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) Rg.hMρ)
        (ratSq_nonneg Rg.M_β)
      have := hReg.1; grind
    have hpMpen614 := pow2Z_mul_le Rat.natCast_nonneg hMpenNN hp12 hMpen1 (c := 614) (by omega)
    have hps630 : (P.p : Rat) * ((32 * u64 * l0LeafCoordPenMax Rg M_lam0 +
        (32 + 4 * Rg.M_ρ) * eta64) + 16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) +
        16 * eta64) ≤ pow2Z 630 := by
      have h32u : 32 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; grind
      have h16u : 16 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have h1 := Rat.mul_le_mul_of_nonneg_right h32u hMpenNN
      have h2 := Rat.mul_le_mul_of_nonneg_right h16u
        (Rat.mul_nonneg (a := (P.p : Rat)) Rat.natCast_nonneg hMpenNN)
      have h3 : (32 + 4 * Rg.M_ρ) * eta64 + 16 * eta64 ≤ pow2Z 614 := by
        have h4le : (4 : Rat) ≤ pow2Z 2 := by rw [pow2Z_2_eq]; exact Rat.le_refl
        have h4r := pow2Z_mul_le (by decide : (0 : Rat) ≤ 4) Rg.hMρ h4le
          Rg.hNoOverflow.2.2.2.2.1 (c := 202) (by omega)
        have h48 : (48 : Rat) ≤ pow2Z 6 := by rw [pow2Z_6_eq]; decide
        have hsum := pow2Z_sum_le h48 h4r (k := 202) (c := 203) (by omega) (by omega) (by omega)
        have hm := pow2Z_mul_le (by have := Rg.hMρ; grind : 0 ≤ 48 + 4 * Rg.M_ρ)
          (Rat.le_of_lt eta64_pos) hsum eta64_le_pow2Z (c := -872) (by omega)
        exact Rat.le_trans (by grind) (Rat.le_trans hm (pow2Z_le_of_le (by omega)))
      have hinLe : (32 * u64 * l0LeafCoordPenMax Rg M_lam0 + (32 + 4 * Rg.M_ρ) * eta64) +
          16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64 ≤ pow2Z 616 := by
        have h602 : pow2Z 602 ≤ pow2Z 614 := pow2Z_le_of_le (by omega)
        have h615 : pow2Z 615 = 2 * pow2Z 614 := by rw [← pow2Z_add_one]; rfl
        have h616 : pow2Z 616 = 2 * pow2Z 615 := by rw [← pow2Z_add_one]; rfl
        have := pow2Z_pos 614; grind
      have hinNN : 0 ≤ (32 * u64 * l0LeafCoordPenMax Rg M_lam0 + (32 + 4 * Rg.M_ρ) * eta64) +
          16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpenNN
        have := Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 32 + 4 * Rg.M_ρ)
          (Rat.le_of_lt eta64_pos)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64)
          (Rat.mul_nonneg (a := (P.p : Rat)) Rat.natCast_nonneg hMpenNN)
        have := eta64_pos; grind
      exact Rat.le_trans (pow2Z_mul_le Rat.natCast_nonneg hinNN hp12 hinLe (c := 628) (by omega))
        (pow2Z_le_of_le (by omega))
    have h4u1 : 4 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have h4e1 : 4 * eta64 ≤ pow2Z 856 :=
      Rat.le_trans (by rw [four_eta64_eq]; exact Rat.le_refl) (pow2Z_le_of_le (by omega))
    have h614 : pow2Z 614 ≤ pow2Z 856 := pow2Z_le_of_le (by omega)
    have h630 : pow2Z 630 ≤ pow2Z 856 := pow2Z_le_of_le (by omega)
    have h855 : pow2Z 855 ≤ pow2Z 856 := pow2Z_le_of_le (by omega)
    have h856_900 : 16 * pow2Z 856 ≤ pow2Z 900 := by
      have h16le : (16 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; exact Rat.le_refl
      have := pow2Z_mul_le (by decide : (0 : Rat) ≤ 16) (Rat.le_of_lt (pow2Z_pos 856))
        h16le Rat.le_refl (c := 860) (by omega)
      exact Rat.le_trans this (pow2Z_le_of_le (by omega))
    dsimp only
    have hMtotNN : 0 ≤ (1 / 2) * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
        ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
          4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
         (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
          8 * eta64))) + (P.p : Rat) * l0LeafCoordPenMax Rg M_lam0 +
        ((1 / 2) * ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg +
            ratSq (l0LeafPrimalResErr Rg) + 4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
            4 * eta64) +
          (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64)) +
          4 * u64 * ((1 / 2) * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
            ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
              4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
             (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
              8 * eta64)))) + 4 * eta64) +
        (P.p : Rat) * ((32 * u64 * l0LeafCoordPenMax Rg M_lam0 + (32 + 4 * Rg.M_ρ) * eta64) +
          16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64) := by
      have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMpenNN
      have h3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n))
        (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg))
      have hfr0 : 0 ≤ 2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
          4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64 := by
        have := Rat.mul_nonneg (by have := Rg.M_r_nonneg; grind : 0 ≤ 2 * Rg.M_r) hΔrNN
        have := ratSq_nonneg (l0LeafPrimalResErr Rg)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
          (ratSq_nonneg (Rg.M_r + l0LeafPrimalResErr Rg))
        have := eta64_pos; grind
      have hfs0 : 0 ≤ (P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg +
            ratSq (l0LeafPrimalResErr Rg) + 4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
            4 * eta64) +
          (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64) := by
        have ha := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) hfr0
        have hb0 : 0 ≤ 8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64 := by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) h3
          have := eta64_pos; grind
        have hb := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.n)) hb0
        grind
      have hpc0 : 0 ≤ (32 * u64 * l0LeafCoordPenMax Rg M_lam0 + (32 + 4 * Rg.M_ρ) * eta64) +
          16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hMpenNN
        have := Rat.mul_nonneg (by have := Rg.hMρ; grind : 0 ≤ 32 + 4 * Rg.M_ρ)
          (Rat.le_of_lt eta64_pos)
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 16 * u64) h2
        have := eta64_pos; grind
      have hps0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hpc0
      have hhf0 : 0 ≤ 4 * u64 * ((1 / 2) * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) +
          ((P.n : Rat) * (2 * Rg.M_r * l0LeafPrimalResErr Rg + ratSq (l0LeafPrimalResErr Rg) +
            4 * u64 * ratSq (Rg.M_r + l0LeafPrimalResErr Rg) + 4 * eta64) +
           (P.n : Rat) * (8 * u64 * ((P.n : Rat) * ratSq (Rg.M_r + l0LeafPrimalResErr Rg)) +
            8 * eta64)))) :=
        Rat.mul_nonneg (by have := u64_pos; grind) (by grind)
      have := eta64_pos; grind
    have hmul := Rat.mul_le_mul_of_nonneg_right h4u1 hMtotNN
    have := pow2Z_pos 856; grind
  unfold unifiedL0Obj
  have h846 : pow2Z 846 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
  have h614 : pow2Z 614 ≤ pow2Z 900 := pow2Z_le_of_le (by omega)
  have h900 : 3 * pow2Z 900 ≤ pow2Z 1018 := by
    have h1 := pow2Z_two_mul_le (Rat.le_refl (a := pow2Z 900)) (c := 901) (by omega)
    have h2 := pow2Z_two_mul_le h1 (c := 902) (by omega)
    have h3 : pow2Z 902 ≤ pow2Z 1018 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 900; grind
  grind

/-! ## 2. Main WP Proof: `bwen_l0_vsolv_leaf_certify_wp` (`<= std3`) -/

private theorem lc_leaf_primal_call {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0VsolvStateStruct} {sbC : L0VsolvBufs}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st0 sbC ⋆ R) m1) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 st0.pBetaCand sbC.betaCandWs ⋆ BwenCertOutMem stPtr st0.cert ⋆
      (array64 (stPtr + 72#64) [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
        st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st0.bestPHi, st0.minDLo,
        st0.maxGapHi, st0.nodesExplored] ⋆
      array64 st0.pBetaBest sbC.betaBestWs ⋆ array64 st0.pThetaCand sbC.thetaCandWs ⋆
      array64 st0.pRCand sbC.rCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
      array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) m1 := by
  unfold L0VsolvStateMem at hm1Full; rw [lc_state_split_cert] at hm1Full
  exact sep_cast hm1Full (by ac_rfl)

private theorem lc_primal_fallback_mem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} {certP1 : BwenCertOutStruct} {sbC : L0VsolvBufs}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr { st0 with cert := certP1 } sbC ⋆ R) m2) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 st0.pBetaCand sbC.betaCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
      BwenCertOutMem stPtr certP1 ⋆
      (array64 (stPtr + 72#64) [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
        st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st0.bestPHi, st0.minDLo,
        st0.maxGapHi, st0.nodesExplored] ⋆
      array64 st0.pBetaBest sbC.betaBestWs ⋆ array64 st0.pThetaCand sbC.thetaCandWs ⋆
      array64 st0.pRCand sbC.rCandWs ⋆
      array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) m2 := by
  unfold L0VsolvStateMem at hm2Full; rw [lc_state_split_cert] at hm2Full
  exact sep_cast hm2Full (by ac_rfl)

private theorem lc_dual_call_mem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st1 : BwenL0VsolvStateStruct} {sb1 : L0VsolvBufs}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hmJ : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st1 sb1 ⋆ R) mJ) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
      array64 st1.pThetaCand sb1.thetaCandWs ⋆ BwenCertOutMem stPtr st1.cert ⋆
      (array64 (stPtr + 72#64) [st1.pBetaBest, st1.pBetaCand, st1.pThetaCand,
        st1.pRCand, st1.pWork2n, st1.pCurAssign, st1.pStackBuf, st1.bestPHi,
        st1.minDLo, st1.maxGapHi, st1.nodesExplored] ⋆
      array64 st1.pBetaBest sb1.betaBestWs ⋆ array64 st1.pBetaCand sb1.betaCandWs ⋆
      array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
      array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) mJ := by
  unfold L0VsolvStateMem at hmJ; rw [lc_state_split_cert] at hmJ
  exact sep_cast hmJ (by ac_rfl)

private theorem lc_gap_close_rho_pos {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol leafIters : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec)
    (hFloor : l0LeafFpFloor Rg M_lam0 < f64ValRat tol)
    (hK : l0LeafIterBound Rg M_lam0 (f64ValRat tol) ≤ leafIters.toNat)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hSub : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ ≤
        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) leafIters.toNat * l0LeafH0 Rg +
          l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0LeafDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hbcBoxU := leafBoxFeas_imp_unifiedBoxFeas hbcBoxA
  have hbestLe1018 : (f64ValRat bestPHi1).abs ≤ pow2Z 1018 := by
    rw [rat_abs_eq, ite_eq_left hbestNN]
    exact Rat.le_trans hPHiLe (lc_primal_upper_le_pow2_1018 hL0Val
      ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩ hbcBoxU)
  have hdiff1021 : (f64ValRat bestPHi1 - f64ValRat dLo).abs ≤ pow2Z 1021 := by
    have ht := rat_abs_add_le (f64ValRat bestPHi1) (-f64ValRat dLo)
    rw [rat_abs_neg, show f64ValRat bestPHi1 + -f64ValRat dLo =
      f64ValRat bestPHi1 - f64ValRat dLo by grind] at ht
    exact Rat.le_trans ht (pow2Z_sum_le hbestLe1018 hDLo1018 (k := 1018) (c := 1021)
      (by omega) (by omega) (by omega))
  have hGapBd := ivNextUp_gap_bound hbestF1 hDLoF hrGap hdiff1021
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg hReg.1 hReg.2.2.1 a hLeaf hbcBoxA hSub hθErr hPHiLe hDLoGe Rat.le_refl
    ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩ hFloor hK⟩

private theorem lc_gap_close_rho0_box {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec)
    (hBase : l0RelaxedCertBase Rg M_lam0 < f64ValRat tol)
    {βstar : RVec P.p}
    (hstar : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hPrim : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
        l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hbcBoxU := leafBoxFeas_imp_unifiedBoxFeas hbcBoxA
  have hbestLe1018 : (f64ValRat bestPHi1).abs ≤ pow2Z 1018 := by
    rw [rat_abs_eq, ite_eq_left hbestNN]
    exact Rat.le_trans hPHiLe (lc_primal_upper_le_pow2_1018 hL0Val hBaseReg hbcBoxU)
  have hdiff1021 : (f64ValRat bestPHi1 - f64ValRat dLo).abs ≤ pow2Z 1021 := by
    have ht := rat_abs_add_le (f64ValRat bestPHi1) (-f64ValRat dLo)
    rw [rat_abs_neg, show f64ValRat bestPHi1 + -f64ValRat dLo =
      f64ValRat bestPHi1 - f64ValRat dLo by grind] at ht
    exact Rat.le_trans ht (pow2Z_sum_le hbestLe1018 hDLo1018 (k := 1018) (c := 1021)
      (by omega) (by omega) (by omega))
  have hGapBd := ivNextUp_gap_bound hbestF1 hDLoF hrGap hdiff1021
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes_rho0_box
    (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg a hLeaf hBaseReg.1 hstar hmin hbcBoxA hBase hPrim hθErr hPHiLe hDLoGe Rat.le_refl
    ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩⟩

private theorem lc_gap_close_rsc {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {K : Nat} {μK L_max M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol leafIters : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (hμ : 0 < μK) (hLnn : 0 ≤ L_max)
    (hL : ∀ j : Fin P.p, a j = .fixed1 →
      (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).colSq j ≤ L_max)
    (hBase : l0RelaxedCertBase Rg M_lam0 < f64ValRat tol)
    (hFl : l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max) <
      l0RscPrimalTarget Rg K L_max M_lam0 (f64ValRat tol))
    (hT : l0RscIterBound Rg K μK L_max M_lam0 (f64ValRat tol) ≤ leafIters.toNat)
    {βstar : RVec P.p}
    (hstar : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hSub : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
        ratPow (rscCycleFactorQ K μK L_max) leafIters.toNat * l0LeafH0 Rg +
          l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hbcBoxU := leafBoxFeas_imp_unifiedBoxFeas hbcBoxA
  have hbestLe1018 : (f64ValRat bestPHi1).abs ≤ pow2Z 1018 := by
    rw [rat_abs_eq, ite_eq_left hbestNN]
    exact Rat.le_trans hPHiLe (lc_primal_upper_le_pow2_1018 hL0Val hBaseReg hbcBoxU)
  have hdiff1021 : (f64ValRat bestPHi1 - f64ValRat dLo).abs ≤ pow2Z 1021 := by
    have ht := rat_abs_add_le (f64ValRat bestPHi1) (-f64ValRat dLo)
    rw [rat_abs_neg, show f64ValRat bestPHi1 + -f64ValRat dLo =
      f64ValRat bestPHi1 - f64ValRat dLo by grind] at ht
    exact Rat.le_trans ht (pow2Z_sum_le hbestLe1018 hDLo1018 (k := 1018) (c := 1021)
      (by omega) (by omega) (by omega))
  have hGapBd := ivNextUp_gap_bound hbestF1 hDLoF hrGap hdiff1021
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes_rsc (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg a hLeaf hcard hμ hLnn hL hBaseReg.1 hstar hmin hbcBoxA hBase hFl hT hSub hθErr hPHiLe
    hDLoGe Rat.le_refl ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩⟩

private theorem lc_okD1_true_close {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0Val : L0ValidProb P lam0) {assignBs : List (BitVec 8)}
    {betaCand1 thetaCand1 : List (BitVec 64)} {bestPHi1 dLo tol leafIters : BitVec 64}
    (hbestF1 : f64IsFinite bestPHi1 = true) (hdF1 : f64IsFinite dLo = true)
    (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hRho1 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → 0 < P.rho j)
    (hbestLeCand : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
      P.BoxFeas (fun j => f64ValRat (betaCand1.getD j.val 0#64)) →
      f64ValRat bestPHi1 ≤
        unifiedL0Obj P lam0 (fun j => f64ValRat (betaCand1.getD j.val 0#64)) +
          l0LeafPrimalFpErr Rg M_lam0)
    (hCcdReg : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
      let β' : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) ∧
      B_a.BoxFeas β' ∧
      (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
        ∀ γ : RVec P.p, B_a.BoxFeas γ →
          B_a.obj β' - B_a.obj γ ≤
            ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) leafIters.toNat * l0LeafH0 Rg +
              l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
      (∀ (βstar : RVec P.p) (H0 eps : Rat),
        B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
        0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps →
        l0LeafH0 Rg ≤ H0 → 4 * l0LeafEwCMin Rg ≤ eps →
        4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
        bwenCodeIterBoundRho0 Rg H0 eps ≤ leafIters.toNat →
        B_a.obj β' - B_a.obj βstar ≤ eps) ∧
      (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
        1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
        RestrictedStrongConvex Pl0 K μK →
        0 ≤ L_max → (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
        B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
        B_a.obj β' - B_a.obj βstar ≤
          ratPow (rscCycleFactorQ K μK L_max) leafIters.toNat * l0LeafH0 Rg +
            l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)) ∧
      ∀ i : Fin P.n,
        f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64) - B_a.res β' i).abs ≤ l0LeafDeltaR0 Rg)
    (hDReg1 : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
      (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
      let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      true = true ∧ (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
      Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0LeafDualFpErr Rg M_lam0 ≤ f64ValRat dLo)
    (hDEmpty1 : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0) →
      (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
      let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      true = true ∧ (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
      Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0EmptyLeafDualFpErr Rg ≤ f64ValRat dLo)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec)
    (hAny : L0LeafAnyCompletePre P lam0 hL0Val (f64ValRat tol) leafIters.toNat) :
    ∀ rGap : BitVec 64,
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  rcases hAny with hPos | hBox | hRsc
  · rcases hPos with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, hFl, hIt⟩
    have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 :=
      ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
    have ⟨hbcFin, hbcBoxA, hSubRho, _, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := lc_theta_abs_le_mrHat hbcBoxA (fun i => (hθA i).2)
    have ⟨_, hDLo1018, hDLoGe⟩ := hDReg1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
      (fun i => ⟨(hθA i).1, hθAbs i⟩)
    exact lc_gap_close_rho_pos hL0Val hbestF1 hdF1 hbestNN hReg hLeaf hFl hIt hbcBoxA
      (hSubRho hReg.1 hReg.2.1) (fun i => (hθA i).2) hPHiLe hDLo1018 hDLoGe
  · rcases hBox with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg, hMinEx,
      hDbox, hL, hBase, hepsP, hEw, hEfl, hK⟩
    have hall0 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0 := fun j => by
      cases ha : decodeAssign P.p assignBs j with
      | fixed0 => rfl
      | undec => exact absurd ha (hLeaf j)
      | fixed1 => have := hRho1 j ha; rw [hrho0 j] at this; grind
    have ⟨hbcFin, hbcBoxA, _, hSubBox, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := lc_theta_abs_le_mrHat hbcBoxA (fun i => (hθA i).2)
    have ⟨_, hDLo1018, hDLoGe⟩ := hDEmpty1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg
      hall0 (fun i => ⟨(hθA i).1, hθAbs i⟩)
    have hDLoGe2 :
        (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
        (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
        l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo := by
      have := l0NodeDualFpErr_ge_empty Rg hBaseReg.1; grind
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hH0p : 0 < l0LeafH0 Rg + 1 := by have := l0LeafH0_nonneg Rg; grind
    have hPrim := hSubBox βstar (l0LeafH0 Rg + 1) (l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
      hstar hmin hDbox hL hH0p hepsP (by grind) hEw hEfl hK
    exact lc_gap_close_rho0_box hL0Val hbestF1 hdF1 hbestNN hBaseReg hLeaf hBase hstar hmin
      hbcBoxA hPrim (fun i => (hθA i).2) hPHiLe hDLo1018 hDLoGe2
  · rcases hRsc with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, K, μK, L_max, M_lam0, hrho0,
      hBaseReg, hMinEx, hK1, hpK, hrsc, hLnn, hL, hBase, hFl, hT⟩
    have hall0 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0 := fun j => by
      cases ha : decodeAssign P.p assignBs j with
      | fixed0 => rfl
      | undec => exact absurd ha (hLeaf j)
      | fixed1 => have := hRho1 j ha; rw [hrho0 j] at this; grind
    have hcard : nodeFixed1Count (decodeAssign P.p assignBs) ≤ K :=
      Nat.le_trans (finCount_le_card _) hpK
    have ⟨hbcFin, hbcBoxA, _, _, hSubRsc, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := lc_theta_abs_le_mrHat hbcBoxA (fun i => (hθA i).2)
    have ⟨_, hDLo1018, hDLoGe⟩ := hDEmpty1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg
      hall0 (fun i => ⟨(hθA i).1, hθAbs i⟩)
    have hDLoGe2 :
        (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
        (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
        l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo := by
      have := l0NodeDualFpErr_ge_empty Rg hBaseReg.1; grind
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hSub := hSubRsc K μK L_max βstar hK1 hcard hrsc hLnn (fun j _ => hL j) hstar hmin
    exact lc_gap_close_rsc hL0Val hbestF1 hdF1 hbestNN hBaseReg hLeaf hcard hrsc.1 hLnn
      (fun j _ => hL j) hBase hFl hT hstar hmin hbcBoxA hSub (fun i => (hθA i).2)
      hPHiLe hDLo1018 hDLoGe2

private theorem lc_okD1_false_wit {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0Val : L0ValidProb P lam0) {assignBs : List (BitVec 8)}
    {betaCand1 thetaCand1 : List (BitVec 64)} {bestPHi1 tol leafIters : BitVec 64}
    (hbestF1 : f64IsFinite bestPHi1 = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hbestLeCand : ∀ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
      P.BoxFeas (fun j => f64ValRat (betaCand1.getD j.val 0#64)) →
      f64ValRat bestPHi1 ≤
        unifiedL0Obj P lam0 (fun j => f64ValRat (betaCand1.getD j.val 0#64)) +
          l0LeafPrimalFpErr Rg M_lam0)
    (hCcdReg : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
      let β' : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
      (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) ∧
      B_a.BoxFeas β' ∧
      (0 < Rg.ρMin → Rg.cMin = Rg.ρMin →
        ∀ γ : RVec P.p, B_a.BoxFeas γ →
          B_a.obj β' - B_a.obj γ ≤
            ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) leafIters.toNat * l0LeafH0 Rg +
              l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
      (∀ (βstar : RVec P.p) (H0 eps : Rat),
        B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
        0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps →
        l0LeafH0 Rg ≤ H0 → 4 * l0LeafEwCMin Rg ≤ eps →
        4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
        bwenCodeIterBoundRho0 Rg H0 eps ≤ leafIters.toNat →
        B_a.obj β' - B_a.obj βstar ≤ eps) ∧
      (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
        1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
        RestrictedStrongConvex Pl0 K μK →
        0 ≤ L_max → (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
        B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
        B_a.obj β' - B_a.obj βstar ≤
          ratPow (rscCycleFactorQ K μK L_max) leafIters.toNat * l0LeafH0 Rg +
            l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)) ∧
      ∀ i : Fin P.n,
        f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64) - B_a.res β' i).abs ≤ l0LeafDeltaR0 Rg)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec)
    (hRel : L0Rho0BoxLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat ∨
      L0RscLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat) :
    ∃ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      (∀ j : Fin P.p, P.rho j = 0) ∧
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      (∀ dLo : BitVec 64, f64IsFinite dLo = true → (f64ValRat dLo).abs ≤ pow2Z 1018 →
        (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
          (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
          l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo →
        ∀ rGap : BitVec 64,
          floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
          f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol) := by
  rcases hRel with hBox | hRsc
  · rcases hBox with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0,
      hBaseReg, hMinEx, hDbox, hL, hBase, hepsP, hEw, hEfl, hK⟩
    refine ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg,
      fun dLo hdF2 hdAbs2 hDTight2 => ?_⟩
    have ⟨hbcFin, hbcBoxA, _, hSubBox, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hH0p : 0 < l0LeafH0 Rg + 1 := by have := l0LeafH0_nonneg Rg; grind
    have hPrim := hSubBox βstar (l0LeafH0 Rg + 1) (l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
      hstar hmin hDbox hL hH0p hepsP (by grind) hEw hEfl hK
    exact lc_gap_close_rho0_box hL0Val hbestF1 hdF2 hbestNN hBaseReg hLeaf hBase hstar hmin
      hbcBoxA hPrim (fun i => (hθA i).2) hPHiLe hdAbs2 hDTight2
  · rcases hRsc with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, K, μK, L_max, M_lam0, hrho0,
      hBaseReg, hMinEx, hK1, hpK, hrsc, hLnn, hL, hBase, hFl, hT⟩
    refine ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg,
      fun dLo hdF2 hdAbs2 hDTight2 => ?_⟩
    have hcard : nodeFixed1Count (decodeAssign P.p assignBs) ≤ K :=
      Nat.le_trans (finCount_le_card _) hpK
    have ⟨hbcFin, hbcBoxA, _, _, hSubRsc, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hSub := hSubRsc K μK L_max βstar hK1 hcard hrsc hLnn (fun j _ => hL j) hstar hmin
    exact lc_gap_close_rsc hL0Val hbestF1 hdF2 hbestNN hBaseReg hLeaf hcard hrsc.1 hLnn
      (fun j _ => hL j) hBase hFl hT hstar hmin hbcBoxA hSub (fun i => (hθA i).2)
      hPHiLe hdAbs2 hDTight2

set_option maxHeartbeats 800000 in
public theorem bwen_l0_vsolv_leaf_certify_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0C : Γ.Has "bwen_l0_vsolv_node_dual_lower"
      (specOr bwenL0VsolvNodeDualLowerSpec bwenL0VsolvNodeDualLowerCompSpec))
    (hLeafCcd : Γ.Has "bwen_l0_vsolv_leaf_ccd" bwenL0VsolvLeafCcdSpec)
    (hLeafPrimal : Γ.Has "bwen_l0_vsolv_leaf_primal_upper" bwenL0VsolvLeafPrimalUpperSpec)
    (hLeafDual : Γ.Has "bwen_l0_vsolv_leaf_dual_lower" bwenL0VsolvLeafDualLowerSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafCertifySpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_certify_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, leafIters, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, st0, sb0, R, hm, hVal, hL0Val, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hbestF0, hbbFin0, hbbBox0, hbbObj0, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_certify_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hbbLen0 : sb0.betaBestWs.length = P.p := hWf0.1
  have hbcLen0 : sb0.betaCandWs.length = P.p := hWf0.2.1
  have htcLen0 : sb0.thetaCandWs.length = P.n := hWf0.2.2.1
  have hrcLen0 : sb0.rCandWs.length = P.n := hWf0.2.2.2.1
  have hw2nLen0 : sb0.w2nWs.length = 2 * P.n := hWf0.2.2.2.2.1
  have hcurLen0 : sb0.curAssignBs.length = bwenAlign8 P.p := hWf0.2.2.2.2.2.1
  have hcurGe : P.p ≤ sb0.curAssignBs.length := by rw [hcurLen0]; unfold bwenAlign8; omega
  have hcurLt : sb0.curAssignBs.length < 2 ^ 58 := by
    rw [hcurLen0]; unfold bwenAlign8 l0VsolvMaxP at *; omega
  have hmFlat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 sb0 R mem :=
    (lc_flat_iff st0 sb0 mem).mp hm
  -- Step 1: Load `prob->p` and state pointers, call `bwen_l0_vsolv_leaf_ccd`
  unfold LcFlatMem at hmFlat
  sym =>
    fsteps_nogrp
    ftactic =>
      have hmCcd : (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sb0.curAssignBs ⋆
          array64 st0.pBetaCand sb0.betaCandWs ⋆ array64 st0.pThetaCand sb0.thetaCandWs ⋆
          array64 st0.pRCand sb0.rCandWs ⋆
          (array64 lam0Ptr lam0Ws ⋆ BwenL0VsolvStateMem stPtr st0 ⋆
            array64 st0.pBetaBest sb0.betaBestWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
            array (t := i8) st0.pStackBuf sb0.stackBs ⋆ R)) mem := by
        unfold L0VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)
      refine head_wp_call
        (vs := (probPtr, st0.pCurAssign, st0.pBetaCand, st0.pThetaCand, st0.pRCand, leafIters, ()))
        rfl
        (hLeafCcd (probPtr, st0.pCurAssign, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
          leafIters, ()) mem _ X
          ⟨ps, pb, P, lam0, sb0.betaCandWs, sb0.thetaCandWs, sb0.rCandWs, sb0.curAssignBs, _,
            hmCcd, hVal, hL0Val, hcurGe, hcurLt, hbcLen0, htcLen0, hrcLen0,
            fun betaCand1 thetaCand1 rCand1 m1 hbc1 htc1 hrc1 hm1 hCcdReg => ?_⟩)
      let sbC : L0VsolvBufs :=
        { sb0 with betaCandWs := betaCand1, thetaCandWs := thetaCand1, rCandWs := rCand1 }
      have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr st0 sbC ⋆ R) m1 := by
        unfold L0VsolvStateMem; exact sep_cast hm1 (by ac_rfl)
      have hm1Flat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 sbC R m1 :=
        (lc_flat_iff st0 sbC m1).mp hm1Full
      unfold LcFlatMem at hm1Flat
      -- Step 2: `p_ok = leaf_primal_upper(...)`; if `!p_ok`, fallback to `primal_upper(...)`
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, st0.pBetaCand, stPtr, ())) rfl
            (hLeafPrimal (probPtr, lam0Ptr, st0.pBetaCand, stPtr, ()) m1 _ X
              ⟨ps, pb, P, lam0, lam0Ws, betaCand1, st0.cert, _,
                lc_leaf_primal_call hm1Full, hVal, hL0Val, hlamLen, hbc1, hlamVal,
                fun okP1 certP1 m2 hm2 hPS1 hPReg1 => ?_⟩)
          have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0VsolvStateMem stPtr { st0 with cert := certP1 } sbC ⋆ R) m2 := by
            unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hm2 (by ac_rfl)
          refine wp_join_group (ts := [.bool]) (P := fun (pOk, ()) mP =>
            ∃ (cert1 : BwenCertOutStruct) (w2n1 : List (BitVec 64)),
              w2n1.length = 2 * P.n ∧
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr { st0 with cert := cert1 }
                  { sbC with w2nWs := w2n1 } ⋆ R) mP ∧
              (pOk = true →
                f64IsFinite cert1.P_hi = true ∧
                (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) ∧
                let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
                P.BoxFeas βc ∧ unifiedL0Obj P lam0 βc ≤ f64ValRat cert1.P_hi) ∧
              (∀ (loVal hiVal : RVec P.p)
                (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
                (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
                (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
                let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
                P.BoxFeas βc →
                pOk = true ∧
                f64ValRat cert1.P_hi ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)) ?_ ?_
          · -- Body AFTER `J_p (pOk)`: `if (p_ok) { ... }` -> Join `J_inc`
            rintro J_p ⟨pOk, ⟨⟩⟩ mP ⟨cert1, w2n1, hw2n1, hmPFull, hPSound, hPReg⟩
            let sbP : L0VsolvBufs := { sbC with w2nWs := w2n1 }
            let stP : BwenL0VsolvStateStruct := { st0 with cert := cert1 }
            refine wp_join_group (P := fun () mJ =>
              ∃ (bestPHi1 : BitVec 64) (betaBest1 : List (BitVec 64)),
                betaBest1.length = P.p ∧
                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                  L0VsolvStateMem stPtr { stP with bestPHi := bestPHi1 }
                    { sbP with betaBestWs := betaBest1 } ⋆ R) mJ ∧
                f64IsFinite bestPHi1 = true ∧ f64ValRat bestPHi1 ≤ f64ValRat st0.bestPHi ∧
                (∀ j : Fin P.p, f64IsFinite (betaBest1.getD j.val 0#64) = true) ∧
                (let β1 : RVec P.p := fun j => f64ValRat (betaBest1.getD j.val 0#64)
                 P.BoxFeas β1 ∧ unifiedL0Obj P lam0 β1 ≤ f64ValRat bestPHi1) ∧
                (∀ (loVal hiVal : RVec P.p)
                  (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
                  (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
                  (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
                  L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
                  (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
                  let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
                  P.BoxFeas βc →
                  f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)) ?_ ?_
            · -- Body AFTER `J_inc`: `d_ok = leaf_dual_lower || node_dual_lower; if (d_ok) ...`
              rintro J_inc ⟨⟩ mJ ⟨bestPHi1, betaBest1, hbb1Len, hmJ, hbestF1, hbestLe0,
                hbbFin1, ⟨hbbBox1, hbbObj1⟩, hbestLeCand⟩
              let st1 : BwenL0VsolvStateStruct := { stP with bestPHi := bestPHi1 }
              let sb1 : L0VsolvBufs := { sbP with betaBestWs := betaBest1 }
              have hWf1 : L0VsolvBufsWf P.n P.p sb1 :=
                ⟨hbb1Len, hbc1, htc1, hrc1, hw2n1, hWf0.2.2.2.2.2.1, hWf0.2.2.2.2.2.2⟩
              have hbestNN : 0 ≤ f64ValRat bestPHi1 :=
                Rat.le_trans (unifiedL0Obj_nonneg hL0Val _) hbbObj1
              have hmJFlat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st1 sb1 R mJ :=
                (lc_flat_iff st1 sb1 mJ).mp hmJ
              unfold LcFlatMem at hmJFlat; dsimp only [st1, sb1, stP, sbP, sbC] at hmJFlat
              sym =>
                fstep; fsteps_nogrp
                ftactic =>
                  refine head_wp_call
                    (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
                    (hLeafDual (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mJ _ X
                      ⟨ps, pb, P, lam0, lam0Ws, thetaCand1, sb0.curAssignBs, cert1, _,
                        lc_dual_call_mem hmJ, hVal, hL0Val, hlamLen, hcurGe, hcurLt, htc1, hlamVal,
                        fun okD1 certD1 mD1 hmD1 hDS1 hDReg1 hDEmpty1 => ?_⟩)
                  have hmD1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0VsolvStateMem stPtr { st1 with cert := certD1 } sb1 ⋆ R) mD1 := by
                    unfold L0VsolvStateMem; rw [lc_state_split_cert]
                    exact sep_cast hmD1 (by fperm)
                  refine wp_join_group (ts := [.bool]) (P := fun (dOk, ()) mD =>
                    ∃ (cert2 : BwenCertOutStruct),
                      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0VsolvStateMem stPtr { st1 with cert := cert2 } sb1 ⋆ R) mD ∧
                      (dOk = true →
                        f64IsFinite cert2.D_lo = true ∧
                        (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true) ∧
                        let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
                        L0NodeDualCert P lam0 (decodeAssign P.p sb0.curAssignBs) θ
                          (f64ValRat cert2.D_lo)) ∧
                      ((∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) →
                        L0LeafAnyCompletePre P lam0 hL0Val (f64ValRat tol) leafIters.toNat →
                        dOk = true ∧
                        ∀ rGap : BitVec 64,
                          floatResultRel .d (UnpackedFloat.sub .binary64
                            (unpackFloat .d bestPHi1) (unpackFloat .d cert2.D_lo)) rGap →
                          f64IsFinite (ivNextUp rGap) = true ∧
                          f64ValRat (ivNextUp rGap) ≤ f64ValRat tol)) ?_ ?_
                  · -- Body AFTER `J_d (dOk)`
                    rintro J_d ⟨okD, ⟨⟩⟩ m3 ⟨cert2, hm3Full, hDualSound, hPrune⟩
                    let st2 : BwenL0VsolvStateStruct := { st1 with cert := cert2 }
                    have hm3Flat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st2 sb1 R m3 :=
                      (lc_flat_iff st2 sb1 m3).mp hm3Full
                    have hRet : ∀ (ok : Bool) (minD' maxG' : BitVec 64) (mF : Mem 64),
                        LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                          { st2 with minDLo := minD', maxGapHi := maxG' } sb1 R mF →
                        (ok = true → ∃ (θ : RVec P.n) (D_lo : Rat),
                          L0NodeDualCert P lam0 (decodeAssign P.p sb0.curAssignBs) θ D_lo ∧
                          f64ValRat bestPHi1 - D_lo ≤ f64ValRat tol) →
                        (∀ (hl0 : L0ValidProb P lam0),
                          (∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) →
                          L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) leafIters.toNat →
                          ok = true) →
                        Q (ok, ()) mF := fun ok minD' maxG' mF hmF hS hC =>
                      let stF : BwenL0VsolvStateStruct :=
                        { st2 with minDLo := minD', maxGapHi := maxG' }
                      hQ ok stF sb1 mF hWf1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
                        ((lc_flat_iff stF sb1 mF).mpr hmF)
                        hbestF1 hbestLe0 hbbFin1 ⟨hbbBox1, hbbObj1⟩ hS hC
                    clear hm3Full
                    unfold LcFlatMem at hm3Flat
                    dsimp only [st2, st1, sb1, stP, sbP, sbC] at hm3Flat
                    sym =>
                      fstep; fsteps_nogrp
                      · fcall hUp; fsteps_nogrp
                        · fsteps
                          all_goals
                            tactic =>
                              have hokD : okD = true := by assumption
                              have hDLoF : f64IsFinite cert2.D_lo = true := (hDualSound hokD).1
                              have hGapF : f64IsFinite (ivNextUp _) = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hGapGe := sound_nextUp_fsub hbestF1 hDLoF (by assumption) hGapF
                              have hGapLe : f64ValRat (ivNextUp _) ≤ f64ValRat tol :=
                                (fcmpLeaf_eq_rat_le hGapF htolF).mp (by assumption)
                              apply hRet true
                              · unfold LcFlatMem; dsimp only; framecalc
                              · intro _
                                exact ⟨fun i => f64ValRat (thetaCand1.getD i.val 0#64),
                                  f64ValRat cert2.D_lo, (hDualSound hokD).2.2, by grind⟩
                              · intro _ _ _; rfl
                        all_goals
                          tactic =>
                            apply hRet false st0.minDLo st0.maxGapHi
                            · unfold LcFlatMem; framecalc
                            · intro h; cases h
                            · intro _ hLeaf hAny
                              have ⟨_, hG⟩ := hPrune hLeaf hAny
                              rcases hG _ (by assumption) with ⟨hGF, hGLe⟩
                              first
                              | exact absurd ((f64IsFinite_iff_expMask _).mp hGF (by assumption)) id
                              | exact Bool.noConfusion
                                  (((fcmpLeaf_eq_rat_le hGF htolF).mpr hGLe).symm.trans
                                    (by assumption) : true = false)
                      · tactic =>
                          apply hRet false st0.minDLo st0.maxGapHi
                          · unfold LcFlatMem; framecalc
                          · intro h; cases h
                          · intro _ hLeaf hAny
                            have hokD := (hPrune hLeaf hAny).1
                            exact Bool.noConfusion (hokD.symm.trans (by assumption) : true = false)
                  · -- Entry INTO `J_d`: `if (!d_ok) d_ok = node_dual_lower(...)`
                    intro J_d hJ_d
                    cases okD1 with
                    | true =>
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          have hS1 := hDS1 rfl
                          exact ⟨certD1, hmD1Full,
                            fun h => have s := hDS1 h; ⟨s.1, s.2.1, s.2.2.2⟩,
                            fun hLeaf hAny => ⟨rfl, lc_okD1_true_close hL0Val hbestF1 hS1.1
                              hbestNN hS1.2.2.1 hbestLeCand hCcdReg hDReg1 hDEmpty1 hLeaf hAny⟩⟩
                    | false =>
                      have hmD1Call : Unit → _ := fun () => lc_dual_call_mem hmD1Full
                      have hmD1Flat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                          { st1 with cert := certD1 } sb1 R mD1 :=
                        (lc_flat_iff { st1 with cert := certD1 } sb1 mD1).mp hmD1Full
                      clear hmD1 hmD1Full
                      unfold LcFlatMem at hmD1Flat
                      dsimp only [st1, sb1, stP, sbP, sbC] at hmD1Flat
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          by_cases hRel :
                              (∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) ∧
                              (L0Rho0BoxLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat ∨
                               L0RscLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat)
                          · obtain ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg,
                                hClose2⟩ :=
                              lc_okD1_false_wit hL0Val hbestF1 hbestNN hbestLeCand hCcdReg
                                hRel.1 hRel.2
                            have hLeaf := hRel.1
                            have ⟨_, hbcBoxA, _, _, _, hθA⟩ :=
                              hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
                            have hθMr := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).1
                            have hRhoSep : Rg.RhoWellSeparated := fun j => Or.inl (hrho0 j)
                            refine head_wp_call
                              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()))
                              rfl
                              (hDualL0C
                                (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())
                                mD1 _ X
                                (Or.inr
                                  ⟨ps, pb, P, lam0, hL0Val, loVal, hiVal, hlo, hhi, hcurv, Rg,
                                    M_lam0, lam0Ws, thetaCand1, sb0.curAssignBs, certD1, _,
                                    hmD1Call (), hVal, hBaseReg, hRhoSep, hlamLen, hcurGe, hcurLt,
                                    htc1, hLeaf, hlamVal, fun i => ⟨(hθA i).1, hθMr i⟩,
                                    fun certD2 mD2 hmD2 hdF2 hdAbs2 ⟨hCert2, hDTight2⟩ => ?_⟩))
                            have hmD2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                L0VsolvStateMem stPtr { st1 with cert := certD2 } sb1 ⋆ R) mD2 := by
                              unfold L0VsolvStateMem; rw [lc_state_split_cert]
                              exact sep_cast hmD2 (by fperm)
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                exact ⟨certD2, hmD2Full,
                                  fun _ => ⟨hdF2, fun i => (hθA i).1, hCert2⟩,
                                  fun _ _ => ⟨rfl, hClose2 certD2.D_lo hdF2 hdAbs2 hDTight2⟩⟩
                          · refine head_wp_call
                              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()))
                              rfl
                              (hDualL0C
                                (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())
                                mD1 _ X
                                (Or.inl
                                  ⟨ps, pb, P, lam0, lam0Ws, thetaCand1, sb0.curAssignBs, certD1, _,
                                    hmD1Call (), hVal, hL0Val, hlamLen, hcurGe, hcurLt, htc1,
                                    hlamVal, fun okD2 certD2 mD2 hmD2 hDS2 => ?_⟩))
                            have hmD2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                L0VsolvStateMem stPtr { st1 with cert := certD2 } sb1 ⋆ R) mD2 := by
                              unfold L0VsolvStateMem; rw [lc_state_split_cert]
                              exact sep_cast hmD2 (by fperm)
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                refine ⟨certD2, hmD2Full, hDS2, fun hLeaf hAny => False.elim ?_⟩
                                rcases hAny with hPos | hBox | hRsc
                                · rcases hPos with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0,
                                    hReg, _, _⟩
                                  have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv
                                      Rg M_lam0 := ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
                                  have ⟨_, hbcBoxA, _, _, _, hθA⟩ :=
                                    hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0
                                      hBaseReg hLeaf
                                  have hθAbs := lc_theta_abs_le_mrHat hbcBoxA (fun i => (hθA i).2)
                                  exact Bool.noConfusion
                                    (hDReg1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                                      (fun i => ⟨(hθA i).1, hθAbs i⟩)).1
                                · exact hRel ⟨hLeaf, Or.inl hBox⟩
                                · exact hRel ⟨hLeaf, Or.inr hRsc⟩
            · -- Entry INTO `J_inc`: `if (p_ok) { if (cert.P_hi < best_P_hi) ... }`
              intro J_inc hJ_inc
              have hmPFlat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws stP sbP R mP :=
                (lc_flat_iff stP sbP mP).mp hmPFull
              unfold LcFlatMem at hmPFlat
              cases pOk with
              | false =>
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨st0.bestPHi, sb0.betaBestWs, hbbLen0, hmPFull,
                      hbestF0, Rat.le_refl, hbbFin0, ⟨hbbBox0, hbbObj0⟩,
                      fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
                        False.elim (Bool.noConfusion
                          (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).1)⟩
              | true =>
                sym =>
                  fsteps_nogrp; fstep; fsteps_nogrp
                  · ftactic =>
                      have ⟨hPF, hbcFin, hbcBox, hbcObj⟩ := hPSound rfl
                      have hPLt : f64ValRat cert1.P_hi < f64ValRat st0.bestPHi :=
                        (fcmpLeaf_eq_rat_lt hPF hbestF0).mp (by assumption)
                      refine wp_loop_inv (ts := [i64])
                        (fun (j, ()) mL => ∃ betaBestCur : List (BitVec 64),
                          j.toNat ≤ P.p ∧ betaBestCur.length = P.p ∧
                          (∀ k : Fin P.p, k.val < j.toNat →
                            betaBestCur.getD k.val 0#64 = betaCand1.getD k.val 0#64) ∧
                          LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                            { stP with bestPHi := cert1.P_hi }
                            { sbP with betaBestWs := betaBestCur } R mL)
                        (fun (j, ()) _ => P.p - j.toNat)
                        (fun Jcp hJcp => ?_) (fun Jcp (j, ()) mL hinv ih => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨sb0.betaBestWs, Nat.zero_le _, hbbLen0,
                              fun _ h => by simp at h, by unfold LcFlatMem; framecalc⟩
                      · rcases hinv with ⟨betaBestCur, hjLe, hbbCurL, hCopied, hmL⟩
                        unfold LcFlatMem at hmL
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hjLt : j.toNat < P.p := by omega
                              have hj1 :=
                                bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                              rw [hj1]; omega
                          · tactic =>
                              have hjLt : j.toNat < P.p := by omega
                              have hj1 :=
                                bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                              exact ⟨betaBestCur.set j.toNat (betaCand1[j.toNat]'(by omega)),
                                by rw [hj1]; omega, by simp [hbbCurL], fun k hk => by
                                  rw [hj1] at hk
                                  by_cases hkj : k.val = j.toNat
                                  · rw [hkj, getD_set_self _ _ _ _ (by omega),
                                      getElem_eq_getD betaCand1 0#64 (by omega) rfl]
                                  · rw [getD_set_ne _ _ _ _ _ (by omega)]
                                    exact hCopied k (by omega),
                                by unfold LcFlatMem; framecalc⟩
                          · tactic =>
                              have hjEq : j.toNat = P.p := by omega
                              have hEqAll : ∀ k : Fin P.p,
                                  betaBestCur.getD k.val 0#64 = betaCand1.getD k.val 0#64 :=
                                fun k => hCopied k (by omega)
                              have hVecEq : (fun k : Fin P.p =>
                                  f64ValRat (betaBestCur.getD k.val 0#64)) =
                                  (fun k : Fin P.p => f64ValRat (betaCand1.getD k.val 0#64)) :=
                                funext fun k => congrArg f64ValRat (hEqAll k)
                              exact ⟨cert1.P_hi, betaBestCur, hbbCurL,
                                (lc_flat_iff { stP with bestPHi := cert1.P_hi }
                                  { sbP with betaBestWs := betaBestCur } mL).mpr hmL,
                                hPF, Rat.le_of_lt hPLt,
                                fun k => by rw [hEqAll k]; exact hbcFin k,
                                by rw [hVecEq]; exact ⟨hbcBox, hbcObj⟩,
                                fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
                                  (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).2⟩
                  · tactic =>
                      have hPF : f64IsFinite cert1.P_hi = true := (hPSound rfl).1
                      have hLe : f64ValRat st0.bestPHi ≤ f64ValRat cert1.P_hi :=
                        Classical.byContradiction fun hlt =>
                          Bool.noConfusion (((fcmpLeaf_eq_rat_lt hPF hbestF0).mpr
                            (by grind)).symm.trans (by assumption) : true = false)
                      exact ⟨st0.bestPHi, sb0.betaBestWs, hbbLen0, hmPFull,
                        hbestF0, Rat.le_refl, hbbFin0, ⟨hbbBox0, hbbObj0⟩,
                        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
                          Rat.le_trans hLe
                            (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).2⟩
          · -- Entry INTO `J_p`: `if (!p_ok) p_ok = primal_upper(...)`
            intro J_p hJ_p
            cases okP1 with
            | true =>
              sym =>
                fsteps_nogrp
                tactic => exact ⟨certP1, sb0.w2nWs, hw2nLen0, hm2Full, hPS1, hPReg1⟩
            | false =>
              have hm2Call : Unit → _ := fun () => lc_primal_fallback_mem hm2Full
              have hm2Flat : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                  { st0 with cert := certP1 } sbC R m2 :=
                (lc_flat_iff { st0 with cert := certP1 } sbC m2).mp hm2Full
              clear hm2 hm2Full
              unfold LcFlatMem at hm2Flat; dsimp only [sbC] at hm2Flat
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine head_wp_call
                    (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
                    (hPrimalL0 (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) m2 _ X
                      ⟨ps, pb, P, lam0, lam0Ws, betaCand1, sb0.w2nWs, certP1, _,
                        hm2Call (), hVal, hL0Val, hlamLen, hbc1, hw2nLen0,
                        hlamVal, fun okP2 w2n2 certP2 m2' hw2n2 hm2' hPS2 => ?_⟩)
                  have hm2'Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      L0VsolvStateMem stPtr { st0 with cert := certP2 }
                        { sbC with w2nWs := w2n2 } ⋆ R) m2' := by
                    unfold L0VsolvStateMem; rw [lc_state_split_cert]
                    exact sep_cast hm2' (by ac_rfl)
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact ⟨certP2, w2n2, hw2n2, hm2'Full, hPS2,
                        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
                          False.elim (Bool.noConfusion
                            (hPReg1 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).1)⟩

#assert_std3 bwen_l0_vsolv_leaf_certify_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCertify
