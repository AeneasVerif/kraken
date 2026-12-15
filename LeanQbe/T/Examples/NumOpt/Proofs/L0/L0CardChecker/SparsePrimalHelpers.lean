/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.SparsePrimalHelpers`: WP Proof for `l0c1_sparse_primal_upper` (`<=
std3`)

Verifies `l0c1_sparse_primal_upper` (`bwen_l0_card_checker.h:319-434`):
- `O(n · k)` sparse primal feasibility (`BoxFeas`, `CardFeas`, optional `MinEffectFeas`, optional
  `CompDisjointFeasNat`) and outward-rounded Rump/Cauchy-Schwarz upper bound `P_hi ≥ P_l0(β)`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimalHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model Spec Src.L0CardChecker Proofs CheckerSpecs CheckerHelpers PrimalResMath
open L0CardSpecs Specs FrameHelpers MathHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

/-! ## 1. Pure Sparse-Support Residual, Penalty, & Feasibility Helpers -/

private theorem pu_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

public theorem res_zero_vec (P : UnifiedProb) (i : Fin P.n) :
    P.res (fun _ => 0) i = P.y i := by
  unfold UnifiedProb.res vecSub UnifiedProb.matVec
  have hz : finSum (fun j : Fin P.p => P.X i j * (0 : Rat)) = 0 := by
    rw [show (fun j : Fin P.p => P.X i j * (0 : Rat)) = fun _ => 0 from funext fun _ => by grind]
    exact finSum_zero
  rw [hz]; grind

private theorem res_update_from_zero (P : UnifiedProb) (β : RVec P.p) (idx : Fin P.p) (v : Rat)
    (h0 : β idx = 0) (i : Fin P.n) :
    P.res (fun j => if j = idx then v else β j) i = P.res β i - P.X i idx * v := by
  unfold UnifiedProb.res vecSub UnifiedProb.matVec
  have hdiff : finSum (fun j : Fin P.p => P.X i j * (if j = idx then v else β j)) =
      finSum (fun j : Fin P.p => P.X i j * β j) + P.X i idx * v := by
    rw [show P.X i idx * v = finSum (fun j : Fin P.p => if j = idx then P.X i idx * v else 0) from
        (finSum_ite_eq idx _).symm, ← finSum_add]
    refine finSum_congr fun j => ?_
    by_cases hj : j = idx
    · subst hj; rw [h0]; simp; grind
    · simp [hj]; exact (Rat.add_zero _).symm
  rw [hdiff]; grind

private theorem pen_zero_coord (P : UnifiedProb) (j : Fin P.p) : P.penCoord j 0 = 0 := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq; simp; grind

public theorem l0PenSum_zero (P : UnifiedProb) (lam0 : RVec P.p) :
    finSum (fun j : Fin P.p => (if (0 : Rat) = 0 then 0 else lam0 j) + P.penCoord j 0) = 0 := by
  have hz : (fun j : Fin P.p => (if (0 : Rat) = 0 then 0 else lam0 j) + P.penCoord j 0) =
      fun _ => 0 := funext fun j => by rw [pen_zero_coord]; simp; exact Rat.add_zero 0
  rw [hz]; exact finSum_zero

private theorem l0PenSum_update_from_zero (P : UnifiedProb) (lam0 : RVec P.p) (β : RVec P.p)
    (idx : Fin P.p) (v : Rat) (h0 : β idx = 0) (hnz : v ≠ 0) :
    finSum (fun j : Fin P.p =>
      (if (if j = idx then v else β j) = 0 then 0 else lam0 j) +
      P.penCoord j (if j = idx then v else β j)) =
    finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) +
      (lam0 idx + P.penCoord idx v) := by
  have h1s : lam0 idx + P.penCoord idx v =
      finSum (fun j : Fin P.p => if j = idx then lam0 idx + P.penCoord idx v else 0) :=
    (finSum_ite_eq idx _).symm
  rw [h1s, ← finSum_add]
  refine finSum_congr fun j => ?_
  by_cases hj : j = idx
  · subst hj; rw [h0, pen_zero_coord]; simp [hnz]; grind
  · simp [hj]; exact (Rat.add_zero _).symm

public theorem supportCount_zero (p : Nat) : supportCount (fun _ : Fin p => (0 : Rat)) = 0 := by
  unfold supportCount
  have h : (finCount (fun _ : Fin p => if (0 : Rat) = 0 then false else true) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun _ : Fin p => if (if (0 : Rat) = 0 then false else true) =
      true then (1 : Rat) else 0) =
        fun _ => 0 := funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h

private theorem supportCount_update_from_zero {p : Nat} (β : RVec p) (idx : Fin p) (v : Rat)
    (h0 : β idx = 0) (hnz : v ≠ 0) :
    supportCount (fun j => if j = idx then v else β j) = supportCount β + 1 := by
  unfold supportCount
  have h1s : (1 : Rat) = finSum (fun j : Fin p => if j = idx then (1 : Rat) else 0) :=
    (finSum_ite_eq idx 1).symm
  have hrat : (finCount (fun j : Fin p => if (if j = idx then v else β j) =
    0 then false else true) : Rat) =
      (finCount (fun j : Fin p => if β j = 0 then false else true) : Rat) + 1 := by
    rw [finCount_cast_rat, finCount_cast_rat]
    conv => rhs; rhs; rw [h1s]
    rw [← finSum_add]
    refine finSum_congr fun j => ?_
    by_cases hj : j = idx
    · subst hj; rw [h0]; simp [hnz]; exact (Rat.zero_add 1).symm
    · by_cases hnzJ : β j = 0 <;> simp [hj, hnzJ] <;> exact (Rat.add_zero _).symm
  have hnat : ((finCount (fun j : Fin p => if (if j = idx then v else β j) =
    0 then false else true) : Nat) : Rat) =
      ((finCount (fun j : Fin p => if β j = 0 then false else true) + 1 : Nat) : Rat) := by
    simpa [Rat.natCast_add] using hrat
  exact Rat.natCast_inj.mp hnat

private theorem penCoord_le_of_mul_hi {P : UnifiedProb} {j : Fin P.p}
    {lpBit lnBit rhoBit valBit lin quad : BitVec 64}
    (hvalF : f64IsFinite valBit = true)
    (hlpV : f64ValRat lpBit = P.lamPos j)
    (hlnV : f64ValRat lnBit = P.lamNeg j)
    (hrhoV : f64ValRat rhoBit = P.rho j)
    (hlin : if fcmpLeaf .gt .d valBit 0#64 = true then
        f64ValRat lpBit * f64ValRat valBit ≤ f64ValRat lin
      else f64ValRat lnBit * f64ValRat (valBit ^^^ 0x8000000000000000#64) ≤ f64ValRat lin)
    (hquad : (1 / 2 : Rat) * (f64ValRat rhoBit * (f64ValRat valBit * f64ValRat valBit)) ≤
      f64ValRat quad) :
    P.penCoord j (f64ValRat valBit) ≤ f64ValRat lin + f64ValRat quad := by
  unfold UnifiedProb.penCoord ratPosPart ratNegPart ratSq
  by_cases hgt : fcmpLeaf .gt .d valBit 0#64 = true
  · have hpos : 0 < f64ValRat valBit := (fcmpLeaf_gt_zero_iff hvalF).mp hgt
    have hge : 0 ≤ f64ValRat valBit := Rat.le_of_lt hpos
    have hnotLe : ¬ (f64ValRat valBit ≤ 0) := by grind
    simp only [hgt, ↓reduceIte] at hlin
    simp only [hge, hnotLe, ↓reduceIte]; rw [← hlpV, ← hrhoV]; grind
  · have hle : f64ValRat valBit ≤ 0 := by
      refine Classical.byContradiction fun h => ?_
      have hpos : 0 < f64ValRat valBit := by grind
      exact hgt ((fcmpLeaf_gt_zero_iff hvalF).mpr hpos)
    have hgtF : fcmpLeaf .gt .d valBit 0#64 = false := Bool.eq_false_iff.mpr hgt
    simp only [hgtF, Bool.false_eq_true, ↓reduceIte, f64ValRat_neg] at hlin
    by_cases hz : f64ValRat valBit = 0
    · rw [hz] at hlin hquad; rw [hz, ← hrhoV]; simp at hlin hquad ⊢; grind
    · have hnotGe : ¬ (0 ≤ f64ValRat valBit) := by grind
      simp only [hnotGe, hle, ↓reduceIte]; rw [← hlnV, ← hrhoV]; grind

private theorem csConsts_to_puNormCtx {n : Nat} {nCoeffHi etaN oneMcLo inv1mcHi : BitVec 64}
    (hcs : CsConstsOk n nCoeffHi etaN)
    (_honeMcF : f64IsFinite oneMcLo = true) (honeMcPos : 0 < f64ValRat oneMcLo)
    (honeMcLe : f64ValRat oneMcLo ≤ 1 - f64ValRat nCoeffHi)
    (hinvLe : 1 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi) :
    PuNormCtx n etaN inv1mcHi := by
  rcases hcs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenPos, hcoeff, hetaN⟩
  have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
    Rat.le_trans (rat_div_nonneg (by decide) honeMcPos) hinvLe
  exact ⟨nuHi, denLo, nCoeffHi, oneMcLo, hnu, hden, hdenPos, hcoeff, hetaN,
    honeMcLe, honeMcPos, hinvLe, hinvNN⟩

public theorem spu_unpack_work2n {stPtr : BitVec 64} {st : BwenL0C1StateStruct} {sb : L0C1Bufs}
    {n p M maxD : Nat} (hwf : L0C1BufsWf n p M maxD sb) :
    L0C1StateMem stPtr st sb =
      (BwenL0C1StateMem stPtr st ⋆
        array64 st.pWork2n (sb.w2nWs.take n) ⋆
        array64 (st.pWork2n + BitVec.ofNat 64 (8 * n)) (sb.w2nWs.drop n) ⋆
        array64 st.pTmpBeta sb.tmpBetaWs ⋆
        (array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
         array64 st.pColNormHi sb.colNormHiWs ⋆ array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
         array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
         array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
         array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
         array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
         array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs)) := by
  have hw2L : sb.w2nWs.length = 2 * n := hwf.2.2.1
  unfold L0C1StateMem
  rw [array64_split_at st.pWork2n sb.w2nWs n
    (by rw [hw2L, Nat.two_mul]; exact Nat.le_add_right n n)]
  ac_rfl

public theorem spu_repack_work2n {stPtr : BitVec 64} {st : BwenL0C1StateStruct} {sb : L0C1Bufs}
    {rWs aWs tmpB : List (BitVec 64)} {n : Nat}
    (hrL : rWs.length = n) :
    (BwenL0C1StateMem stPtr st ⋆
      array64 st.pWork2n rWs ⋆
      array64 (st.pWork2n + BitVec.ofNat 64 (8 * n)) aWs ⋆
      array64 st.pTmpBeta tmpB ⋆
      (array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
       array64 st.pColNormHi sb.colNormHiWs ⋆ array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
       array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
       array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
       array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
       array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
       array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs)) =
    L0C1StateMem stPtr st { sb with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } := by
  unfold L0C1StateMem
  rw [array64_append st.pWork2n rWs aWs, hrL]
  ac_rfl

/-- Compact 12-cell split of `BwenL0C1StateMem` for `l0c1_sparse_primal_upper` (avoids 39-word
`FrameCalc` `whnf` blowup while keeping `tmp_lo`/`tmp_hi` directly exposed for `iv_dot_and_norm`).
-/
@[expose] public def spuStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo] ⋆
    array64 (stPtr + 24#64) [st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta] ⋆
    array64 (stPtr + 80#64) [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
      st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
      st.pTileMpCnt, st.pCjBuf] ⋆
    array64 (stPtr + 200#64) [st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride,
      st.poolLen, st.sp, st.tileCnt] ⋆
    array64 (stPtr + 272#64) [st.leavesChecked] ⋆
    array64 (stPtr + 304#64) [st.minDLo])

@[expose] public def spuStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (pHi errC tlo thi curPos : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 176#64) st.pTmpBeta ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
  cell64 (stPtr + 264#64) curPos ⋆ cell64 (stPtr + 280#64) st.deltaMin ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
  spuStShield stPtr st

@[expose] public def spuGuardSh (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (stPtr absPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (rWs aWs tmpB : List (BitVec 64)) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
    cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    spuStShield stPtr st0 ⋆
    array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
    array64 st0.pTmpBeta tmpB ⋆ Rrest)

@[expose] public def spuL1Sh (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    spuStShield stPtr st0 ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest)

private def spuInSh (probPtr stPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (P : UnifiedProb)
    (st0 : BwenL0C1StateStruct) (idxNat : Nat) (tmpBNext : List (BitVec 64))
    (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
    array64 ps.pX (pb.xWs.take (idxNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (idxNat * P.n + P.n)))
      (pb.xWs.drop (idxNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
    cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    spuStShield stPtr st0 ⋆ array64 st0.pTmpBeta tmpBNext ⋆ Rrest)

public theorem l0c1StMem_split_spu (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      spuStCells stPtr st st.cert.P_hi st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi st.curPos :=
        by
  unfold BwenL0C1StateMem spuStCells spuStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo]
  let a1 := [st.cert.P_hi]
  let a2 := [st.cert.gap_hi]
  let a3 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a4 := [st.pPoolPHi, st.pPoolBeta]
  let a5 := [st.pWork2n]
  let a6 := [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
    st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
    st.pTileMpCnt, st.pCjBuf]
  let a7 := [st.pTmpBeta, st.flags, st.cardK]
  let a8 := [st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride,
    st.poolLen, st.sp, st.tileCnt]
  let a9 := [st.curPos]
  let a10 := [st.leavesChecked]
  let a11 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a12 := [st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++
    a12) = _
  repeat rw [array64_append]
  have hl : a0.length = 2 ∧ a1.length = 1 ∧ a2.length = 1 ∧ a3.length = 3 ∧ a4.length = 2 ∧
      a5.length = 1 ∧ a6.length = 12 ∧ a7.length = 3 ∧ a8.length = 8 ∧ a9.length = 1 ∧
      a10.length = 1 ∧ a11.length = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 2)) a1 = cell64 (stPtr + 16#64) st.cert.P_hi :=
    by
    change (cell64 (stPtr + 16#64) st.cert.P_hi ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1))) a3 =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
        cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
      (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
        (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
    rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 3 + 2))) a5 =
      cell64 (stPtr + 72#64) st.pWork2n := by
    change (cell64 (stPtr + 72#64) st.pWork2n ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 3 + 2 + 1 + 12))) a7 =
      (cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.flags ⋆
        cell64 (stPtr + 192#64) st.cardK) := by
    change (cell64 (stPtr + 176#64) st.pTmpBeta ⋆
      (cell64 (stPtr + 176#64 + 8#64) st.flags ⋆
        (cell64 (stPtr + 176#64 + 8#64 + 8#64) st.cardK ⋆ emp))) = _
    rw [sep_emp, show stPtr + 176#64 + 8#64 = stPtr + 184#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 184#64 + 8#64 = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 3 + 2 + 1 + 12 + 3 + 8))) a9 =
      cell64 (stPtr + 264#64) st.curPos := by
    change (cell64 (stPtr + 264#64) st.curPos ⋆ emp) = _; rw [sep_emp]
  have hc11 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 3 + 2 + 1 + 12 + 3 + 8 + 1 +
    1))) a11 =
      (cell64 (stPtr + 280#64) st.deltaMin ⋆ cell64 (stPtr + 288#64) st.nCoeffHi ⋆
        cell64 (stPtr + 296#64) st.etaN) := by
    change (cell64 (stPtr + 280#64) st.deltaMin ⋆
      (cell64 (stPtr + 280#64 + 8#64) st.nCoeffHi ⋆
        (cell64 (stPtr + 280#64 + 8#64 + 8#64) st.etaN ⋆ emp))) = _
    rw [sep_emp, show stPtr + 280#64 + 8#64 = stPtr + 288#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 288#64 + 8#64 = stPtr + 296#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  rw [hc1, hc3, hc5, hc7, hc9, hc11]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 24#64) a2 ⋆ _ ⋆ array64 (stPtr + 56#64) a4 ⋆ _ ⋆
    array64 (stPtr + 80#64) a6 ⋆ _ ⋆ array64 (stPtr + 200#64) a8 ⋆ _ ⋆
    array64 (stPtr + 272#64) a10 ⋆ _ ⋆ array64 (stPtr + 304#64) a12) = _
  ac_rfl

public theorem l0c1StMem_join_spu (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (pHi errC tlo thi curPos : BitVec 64) :
    spuStCells stPtr st pHi errC tlo thi curPos =
      BwenL0C1StateMem stPtr
        { st with cert :=
          { st.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                  curPos := curPos } :=
  (l0c1StMem_split_spu stPtr
    { st with cert := { st.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
              curPos := curPos }).symm

/-- Sparse-support loop invariant after processing `r` sorted nonzero entries `(idx_t, val_t)`. -/
@[expose] public def SpuLoopInv (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (flags : BitVec 64) (dmin : Rat) (certWs : List (BitVec 64)) (pos0 r : Nat)
    (rWs aWs tmpB : List (BitVec 64)) (penHi : BitVec 64) : Prop :=
  let β : RVec P.p := fun j => f64ValRat (tmpB.getD j.val 0#64)
  rWs.length = P.n ∧ aWs.length = P.n ∧ tmpB.length = P.p ∧
  f64IsFinite penHi = true ∧
  (∀ j : Fin P.p, f64IsFinite (tmpB.getD j.val 0#64) = true) ∧
  (∀ t : Nat, t < r → (certWs.getD (pos0 + 2 * t) 0#64).toNat < P.p) ∧
  (∀ t₁ t₂ : Nat, t₁ < t₂ → t₂ < r →
    (certWs.getD (pos0 + 2 * t₁) 0#64).toNat < (certWs.getD (pos0 + 2 * t₂) 0#64).toNat) ∧
  (∀ j : Fin P.p, β j ≠ 0 →
    ∃ t : Nat, t < r ∧ (certWs.getD (pos0 + 2 * t) 0#64).toNat = j.val) ∧
  (∀ (t : Nat) (_ht : t < r) (hlt : (certWs.getD (pos0 + 2 * t) 0#64).toNat < P.p),
    β ⟨(certWs.getD (pos0 + 2 * t) 0#64).toNat, hlt⟩ ≠ 0) ∧
  supportCount β = r ∧
  P.BoxFeas β ∧
  (l0c1HasMinEff flags = true → MinEffectFeas dmin β) ∧
  (l0c1HasCompDist flags = true → CompDisjointFeasNat compId β) ∧
  (∀ i : Fin P.n, PrimalResRowState (rWs.getD i.val 0#64) (aWs.getD i.val 0#64) r (P.res β i)) ∧
  finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) ≤
    f64ValRat penHi

/-! ## 2. `l0c1_sparse_primal_upper_wp` -/

public theorem rat_half_nonneg : (0 : Rat) ≤ (1 / 2 : Rat) := by grind

c0_subexpr! spuPostLoop3Sub from l0c1_sparse_primal_upper_body at
  [to_loop 3, body 0, to_jnz 1, jnzF]

c0_subexpr! spuPostDot1Sub from spuPostLoop3Sub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, after_call "f64_div_hi", to_jnz 1, jnzT,
    after_call "iv_dot_and_norm_f64", to_jnz 1, jnzT]

private theorem spu_kpos_fit_bound {P : UnifiedProb} {βF : RVec P.p}
    {rWs3 aWs3 : List (BitVec 64)} {kN : Nat}
    {nBit coeffHi etaTermHi r2Raw a2Raw sumR r2Base sumA a2Hi aNormHi caNorm
      sqrtNHi snEta errNormHi rNormHi rErr crossHi err2Hi ceSum r2Fin : BitVec 64}
    {etaN inv1mcHi : BitVec 64}
    (hPn : nBit.toNat = P.n) (hkPos : 1 ≤ kN) (hkMax : kN + 1 < 2 ^ 51)
    (hNormCtx : PuNormCtx P.n etaN inv1mcHi)
    (hCoeffs : PrimalRumpCoeffs kN coeffHi etaTermHi)
    (hnfExact : f64IsFinite (f64OfInt (P.n : Int)) = true ∧
      f64ValRat (f64OfInt (P.n : Int)) = (P.n : Rat))
    (hRowsK : ∀ i : Fin P.n,
      PrimalResRowState (rWs3.getD i.val 0#64) (aWs3.getD i.val 0#64) kN (P.res βF i))
    (hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) + c_eta * eta64)
    (hA2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2Raw - normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) *
          normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64)) + c_eta * eta64)
    (hsumR : f64IsFinite sumR = true → f64IsFinite r2Raw = true ∧
      f64IsFinite etaN = true ∧ f64ValRat r2Raw + f64ValRat etaN ≤ f64ValRat sumR)
    (hr2Base : f64IsFinite r2Base = true → f64IsFinite inv1mcHi = true ∧
      f64IsFinite sumR = true ∧ f64ValRat inv1mcHi * f64ValRat sumR ≤ f64ValRat r2Base)
    (hsumA : f64IsFinite sumA = true → f64IsFinite a2Raw = true ∧
      f64IsFinite etaN = true ∧ f64ValRat a2Raw + f64ValRat etaN ≤ f64ValRat sumA)
    (ha2Hi : f64IsFinite a2Hi = true → f64IsFinite inv1mcHi = true ∧
      f64IsFinite sumA = true ∧ f64ValRat inv1mcHi * f64ValRat sumA ≤ f64ValRat a2Hi)
    (haNormHi : f64IsFinite aNormHi = true → f64IsFinite a2Hi = true ∧
      0 ≤ f64ValRat a2Hi ∧ 0 ≤ f64ValRat aNormHi ∧ f64ValRat a2Hi ≤ ratSq (f64ValRat aNormHi))
    (hcaNorm : f64IsFinite caNorm = true → f64IsFinite coeffHi = true ∧
      f64IsFinite aNormHi = true ∧ f64ValRat coeffHi * f64ValRat aNormHi ≤ f64ValRat caNorm)
    (hsqrtNHi : f64IsFinite sqrtNHi = true →
      f64IsFinite (f64OfInt (nBit.toNat : Int)) = true ∧
      0 ≤ f64ValRat (f64OfInt (nBit.toNat : Int)) ∧ 0 ≤ f64ValRat sqrtNHi ∧
      f64ValRat (f64OfInt (nBit.toNat : Int)) ≤ ratSq (f64ValRat sqrtNHi))
    (hsnEta : f64IsFinite snEta = true → f64IsFinite sqrtNHi = true ∧
      f64IsFinite etaTermHi = true ∧ f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat snEta)
    (herrNormHi : f64IsFinite errNormHi = true → f64IsFinite caNorm = true ∧
      f64IsFinite snEta = true ∧ f64ValRat caNorm + f64ValRat snEta ≤ f64ValRat errNormHi)
    (hrNormHi : f64IsFinite rNormHi = true → f64IsFinite r2Base = true ∧
      0 ≤ f64ValRat r2Base ∧ 0 ≤ f64ValRat rNormHi ∧ f64ValRat r2Base ≤ ratSq (f64ValRat rNormHi))
    (hrErr : f64IsFinite rErr = true → f64IsFinite rNormHi = true ∧
      f64IsFinite errNormHi = true ∧ f64ValRat rNormHi * f64ValRat errNormHi ≤ f64ValRat rErr)
    (hcrossHi : f64IsFinite crossHi = true →
      f64IsFinite 0x4000000000000000#64 = true ∧ f64IsFinite rErr = true ∧
      f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤ f64ValRat crossHi)
    (herr2Hi : f64IsFinite err2Hi = true → f64IsFinite errNormHi = true ∧
      f64IsFinite errNormHi = true ∧ f64ValRat errNormHi * f64ValRat errNormHi ≤ f64ValRat err2Hi)
    (hceSum : f64IsFinite ceSum = true → f64IsFinite crossHi = true ∧
      f64IsFinite err2Hi = true ∧ f64ValRat crossHi + f64ValRat err2Hi ≤ f64ValRat ceSum)
    (hr2Fin : f64IsFinite r2Fin = true → f64IsFinite r2Base = true ∧
      f64IsFinite ceSum = true ∧ f64ValRat r2Base + f64ValRat ceSum ≤ f64ValRat r2Fin)
    (hr2FinF : f64IsFinite r2Fin = true) :
    normSq (P.res βF) ≤ f64ValRat r2Fin := by
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  obtain ⟨hr2BaseF, hceF, hTotLe⟩ := hr2Fin hr2FinF
  obtain ⟨hcrossF, herr2F, hceLe⟩ := hceSum hceF
  obtain ⟨herrNormF, _, herr2Le⟩ := herr2Hi herr2F
  obtain ⟨_, hrErrF, hcrossLe⟩ := hcrossHi hcrossF
  obtain ⟨hrNormF, _, hrErrLe⟩ := hrErr hrErrF
  obtain ⟨hcaF, hsnF, herrNormLe⟩ := herrNormHi herrNormF
  obtain ⟨hcoeffF, haNormF, hcaLe⟩ := hcaNorm hcaF
  obtain ⟨hsqrtNF, hetaTermF, hsnLe⟩ := hsnEta hsnF
  obtain ⟨_, _, hrNorm0, hrNormSq⟩ := hrNormHi hrNormF
  obtain ⟨ha2HiF, _, haNorm0, haNormSq⟩ := haNormHi haNormF
  obtain ⟨_, _, hsqrtN0, hsqrtNSq⟩ := hsqrtNHi hsqrtNF
  obtain ⟨_, hsumRF, hr2BaseMul⟩ := hr2Base hr2BaseF
  obtain ⟨_, _, hsumRLe⟩ := hsumR hsumRF
  obtain ⟨_, hsumAF, ha2HiMul⟩ := ha2Hi ha2HiF
  obtain ⟨_, _, hsumALe⟩ := hsumA hsumAF
  have hr2BaseBd := pu_normSq_le hNormCtx hR2Bd' hsumRLe hr2BaseMul
  have ha2HiBd := pu_normSq_le hNormCtx hA2Bd' hsumALe ha2HiMul
  have hRowAll : ∀ i : Fin P.n,
      0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧ 0 ≤ f64ValRat etaTermHi ∧
      (P.res βF i).abs ≤ (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) :=
    fun i => primalResRowState_rump_vec_err hkPos hkMax (hRowsK i) hCoeffs
      (hBothFin' i).1 (hBothFin' i).2 hcoeffF hetaTermF
  have h0i : Fin P.n := ⟨0, P.hn.1⟩
  have hsqrtNSq' : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
    rwa [hPn, hnfExact.2] at hsqrtNSq
  have hErrNorm : f64ValRat coeffHi * f64ValRat aNormHi +
      f64ValRat sqrtNHi * f64ValRat etaTermHi ≤ f64ValRat errNormHi :=
    Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr hcaLe) (Rat.add_le_add_left.mpr hsnLe))
      herrNormLe
  have hCross' : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ f64ValRat crossHi := by
    have hmul : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ 2 * f64ValRat rErr :=
      Rat.mul_le_mul_of_nonneg_left hrErrLe (by decide)
    exact Rat.le_trans hmul (by rwa [f64ValRat_two] at hcrossLe)
  have hTot : f64ValRat r2Base + (f64ValRat crossHi + f64ValRat err2Hi) ≤ f64ValRat r2Fin :=
    Rat.le_trans (Rat.add_le_add_left.mpr hceLe) hTotLe
  have h1 := primalFit_vec_bound hr2BaseBd ha2HiBd (hRowAll h0i).2.1 (hRowAll h0i).2.2.1
    (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
    hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq' hErrNorm hCross' herr2Le hTot
  rwa [rangeSum_full] at h1

public theorem spu_post_dot1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr clenW stPtr absPtr kBV penHi inv1mcHi s1 r2Raw : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {rWs3 aWs3 tmpB3 : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m4 : Mem 64}
    (hPn : ps.n.toNat = P.n) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384)
    (hPnLt64 : P.n < 2 ^ 64) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPtSelf : L0C1PtEq st0 st0)
    (hFeas : L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      (fun j => f64ValRat (tmpB3.getD j.val 0#64)))
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n) (htbL3 : tmpB3.length = P.p)
    (hBetaFin3 : ∀ j : Fin P.p, f64IsFinite (tmpB3.getD j.val 0#64) = true)
    (hRowsK : ∀ i : Fin P.n,
      PrimalResRowState (rWs3.getD i.val 0#64) (aWs3.getD i.val 0#64)
        kBV.toNat (P.res (fun j => f64ValRat (tmpB3.getD j.val 0#64)) i))
    (hPenBd3 : finSum (fun j : Fin P.p =>
      (if f64ValRat (tmpB3.getD j.val 0#64) = 0 then 0 else lam0 j) +
        P.penCoord j (f64ValRat (tmpB3.getD j.val 0#64))) ≤ f64ValRat penHi)
    (hNormCtx : PuNormCtx P.n st0.etaN inv1mcHi)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n =>
          f64ValRat (rWs3.getD i.val 0#64)) + c_eta * eta64)
    (hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hm4 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
          ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
        cell64 (stPtr + 40#64) s1 ⋆ cell64 (stPtr + 48#64) r2Raw ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
        array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m4)
    (hErrRetT : ∀ (errC tlo thi : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
      Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (spuPostDot1Sub stPtr kBV (st0.curPos +
      1#64) ps.n st0.pWork2n absPtr penHi inv1mcHi) m4 := by
  unfold spuPostDot1Sub
  have _ := And.intro hn1 (And.intro hn1M h0BV)
  let pos0 := st0.curPos + 1#64
  let βF : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  -- Join after `if (k == 0) { ... } else { ... }` with `(r2_hi, tloJ, thiJ)`!
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [f64])
        (fun (r2_hi, ()) mJ =>
          (f64IsFinite r2_hi = true → normSq (P.res βF) ≤ f64ValRat r2_hi) ∧
          ∃ tloJ thiJ : BitVec 64,
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
              array64 ps.pHi pb.hiWs ⋆
              cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 40#64) tloJ ⋆ cell64 (stPtr + 48#64) thiJ ⋆
              cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
              cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
              spuStShield stPtr st0 ⋆
              array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
              array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) mJ)
        (fun _ (r2_hi, ()) mJ ⟨hr2Inv, tloJ, thiJ, hmJ⟩ => by
          sym =>
            fsteps_nogrp
            fcall hMulHi; rename_i halfR2 hHalfR2
            fcall hAddHi; rename_i pHi hPHi
            fsteps_nogrp
            · tactic =>
                have hpHiF : f64IsFinite pHi = true :=
                  (f64IsFinite_iff_expMask pHi).mpr (by assumption)
                obtain ⟨hHalfF, _, hPHiLe⟩ := hPHi hpHiF
                obtain ⟨_, hr2F, hHalfLe⟩ := hHalfR2 hHalfF
                change f64ValRat 0x3FE0000000000000#64 * f64ValRat r2_hi ≤
                  f64ValRat halfR2 at hHalfLe
                have h05 : f64ValRat 0x3FE0000000000000#64 = (1 / 2 : Rat) := f64ValRat_half
                rw [h05] at hHalfLe
                have hr2Bd := hr2Inv hr2F
                have hObjLe : unifiedL0Obj P lam0 βF ≤ f64ValRat pHi := by
                  unfold unifiedL0Obj
                  have h1 : (1 / 2 : Rat) * normSq (P.res βF) ≤ f64ValRat halfR2 :=
                    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hr2Bd rat_half_nonneg) hHalfLe
                  have h2 := Rat.add_le_add_right (c := f64ValRat penHi).mpr h1
                  have h3 := Rat.add_le_add_left (c :=
                    (1 / 2 : Rat) * normSq (P.res βF)).mpr hPenBd3
                  exact Rat.le_trans h3 (Rat.le_trans h2 hPHiLe)
                let stFin : BwenL0C1StateStruct :=
                  { st0 with
                      cert := { st0.cert with P_hi := pHi, tmp_lo := tloJ, tmp_hi := thiJ },
                      curPos := pos0 + 2#64 * kBV }
                have h2k : (2#64 * kBV).toNat = 2 * kBV.toNat := by
                  rw [BitVec.toNat_mul]
                  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                    (Nat.mul_le_mul_left 2 (Nat.le_trans hkLeP hpM)) (by decide))
                have hEndPos :
                    (pos0 + 2#64 * kBV).toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat := by
                  rw [BitVec.toNat_add, h2k,
                    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt h2kFit hclen58) (by decide)),
                    hPos1]
                have hcurFin : stFin.curPos.toNat ≤ clenW.toNat := by
                  dsimp only [stFin]; rw [hEndPos, ← hPos1, hclenEq]; exact h2kFit
                refine hQ true stFin { sb0 with w2nWs := rWs3 ++ aWs3, tmpBetaWs := tmpB3 }
                  _ hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  rfl rfl rfl rfl rfl
                  ⟨hsbWf.1, hsbWf.2.1, by rw [List.length_append, hrL3, haL3, Nat.two_mul],
                    hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsbWf.2.2.2.2.2.1,
                    hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
                    hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
                    hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htbL3⟩
                  (hPackCells pHi st0.cert.err_code tloJ thiJ (pos0 + 2#64 * kBV)
                    rWs3 aWs3 tmpB3 _ hrL3 (by framecalc))
                  (fun _ => ⟨by dsimp only [stFin]; rw [hEndPos]
                                exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _),
                    hcurFin, hEndPos, hpHiF, hBetaFin3, hFeas, hObjLe⟩)
            · tactic =>
                exact hErrRetT 3#64 tloJ thiJ rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc))
        (fun Jr2 hJr2 => ?_)
      -- Prove both branches (`k == 0` vs `k > 0`) of `r2_hi`!
      sym =>
        fsteps_nogrp
        · -- `k == 0`
          ftactic =>
            have hk0 : kBV.toNat = 0 := by
              have h : kBV = 0 := by assumption
              rw [h]; rfl
            have hResEqR : ∀ i : Fin P.n, P.res βF i = rVec i := fun i =>
              (primalResRowState_zero_eq (by have h := hRowsK i; rwa [hk0] at h)
                (hBothFin' i).1 (hBothFin' i).2).1.symm
            refine wp_join_same_eb (ts := [.bool])
              (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
              (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_while_break_state (brkTs := [.bool, i64])
                      (lpTs := [i64]) (fun x => x)
                      (fun (ez, _, ()) mB => mB = m4 ∧
                        (ez = true → ∀ i : Fin P.n, rVec i = 0))
                      (fun x => x) (fun (zi, ()) => P.n - zi.toNat)
                      (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
                        ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
                      (fun _ _ _ ⟨hmB, hB⟩ => by subst hmB; sym => fsteps; tactic => exact hB)
                      (fun _ _ (zi, ()) mL _ ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
                      (fun _ _ _ _ => by sym => fsteps; tactic =>
                        exact ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
                    subst hmL
                    sym =>
                      fsteps_nogrp
                      · tactic => exact ⟨rfl, fun h => nomatch h⟩
                      · tactic =>
                          have hziLt : zi.toNat < P.n := hPn ▸ (by assumption)
                          exact (bv64_measure_sub1 hziLt hPnLt64).2.2
                      · tactic =>
                          have hziLt : zi.toNat < P.n := hPn ▸ (by assumption)
                          obtain ⟨hzi1, hzi1Le, _⟩ := bv64_measure_sub1 hziLt hPnLt64
                          refine ⟨rfl, hzi1Le, fun i hi => ?_⟩
                          rw [hzi1] at hi
                          by_cases hik : i.val = zi.toNat
                          · have hziR : zi.toNat < rWs3.length := hrL3 ▸ hziLt
                            have hgr : rWs3[zi.toNat]'hziR = rWs3.getD i.val 0#64 :=
                              getElem_eq_getD rWs3 0#64 hziR hik.symm
                            have hcf : fcmpLeaf .ne .d (rWs3[zi.toNat]'hziR) 0#64 = false :=
                              by assumption
                            by_cases hv0 : rVec i = 0
                            · exact hv0
                            · exfalso
                              have h1 := (fcmpLeaf_ne_zero_iff (hBothFin' i).1).mpr hv0
                              rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
                          · exact hziInv i (n_lt_ne hi hik)
                      · tactic =>
                          have hziEq : zi.toNat = P.n :=
                            Nat.le_antisymm hziLe (Nat.le_of_not_lt (by rw [← hPn]; assumption))
                          exact ⟨rfl, fun _ i => hziInv i (by rw [hziEq]; exact i.isLt)⟩
                · tactic => exact fun h => nomatch h
            · peel_blocks
              refine wp_join_same_eb (ts := [f64])
                (fun xs => f64IsFinite xs.1 = true → normSq (P.res βF) ≤ f64ValRat xs.1)
                (fun Jr2z hJr2z => ?_)
                (fun _ (r2Out, ()) hr2z => by
                  peel_blocks
                  sym =>
                    fsteps
                    tactic => exact ⟨hr2z, s1, r2Raw, hm4⟩)
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hezT : exactZero = true := by assumption
                    intro _
                    have h1 := primalFit_exactZero_bound (res := P.res βF) (fun i =>
                      by rw [hResEqR i]; exact hEz hezT i)
                    rwa [rangeSum_full] at h1
                · fcall hAddHi; rename_i sumR hsumR
                  fcall hMulHi; rename_i r2Out hr2Out
                  fsteps
                  tactic =>
                    intro hr2F
                    obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
                    obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
                    have hbd := pu_normSq_le hNormCtx hR2Bd' hsumLe hmulLe
                    have hEq : normSq (P.res βF) = normSq rVec :=
                      finSum_congr fun k => by rw [hResEqR k]
                    rw [hEq]; exact hbd
        · -- `k > 0`: Rump + Cauchy-Schwarz fit upper bound!
          fcall hAddHi; rename_i sumR hsumR
          fcall hMulHi; rename_i r2Base hr2Base
          fsteps_nogrp
          fcall hMulHi; rename_i kuHi hkuHi
          fcall hMulHi; rename_i twoKuHi h2kuHi
          fcall hSubLo; rename_i denomLo hdenLo
          fsteps_nogrp; fstep; ftactic =>
            have hJe2 : J () m4 := by
              apply hJ () m4; sym => fsteps_nogrp; tactic =>
                exact hErrRetT 3#64 s1 r2Raw rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc)
            clear hJ
            sym =>
              fsteps_nogrp
              fcall hDivHi; rename_i coeffHi hcoeffHi
              fsteps_nogrp
              fcall hMulHi; rename_i etaTermHi hetaTermHi
              fsteps_nogrp
              ftactic =>
                have hkPos : 1 ≤ kBV.toNat := bv_pos_of_ne0 (by assumption)
                have hkMax : kBV.toNat + 1 < 2 ^ 51 :=
                  Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_trans hkLeP hpM)) (by decide)
                have hdenF : f64IsFinite denomLo = true :=
                  (f64IsFinite_iff_expMask denomLo).mpr (by assumption)
                have hdenPos : 0 < f64ValRat denomLo :=
                  (fcmpLeaf_gt_zero_iff hdenF).mp (by assumption)
                have hnfExact := uitofp64_exact_lt_2_53 P.n (Nat.lt_of_le_of_lt hnM (by decide))
                have hCoeffs : PrimalRumpCoeffs kBV.toNat coeffHi etaTermHi := by
                  obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
                  obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
                  obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
                  have hkfExact := uitofp64_exact_lt_2_53 (kBV.toNat + 1)
                    (Nat.lt_trans hkMax (by decide))
                  have hkExact' := uitofp64_exact_lt_2_53 kBV.toNat
                    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) hkMax) (by decide))
                  change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 -
                    f64ValRat twoKuHi at hdenLe
                  change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤
                    f64ValRat twoKuHi at h2kuLe
                  rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
                  change f64ValRat (f64OfInt ((kBV.toNat : Int) + 1)) *
                    f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
                  rw [(Int.natCast_succ kBV.toNat).symm, hkfExact.2, f64ValRat_u64] at hkuLe
                  intro _
                  refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
                    fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
                  have heLe := (hetaTermHi heF).2.2
                  change f64ValRat (f64OfInt (kBV.toNat : Int)) * f64ValRat 1#64 ≤
                    f64ValRat etaTermHi at heLe
                  rw [hkExact'.2, f64ValRat_ivEta] at heLe; exact heLe
                let Rcall3 : Mem 64 → Prop :=
                  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                    array64 ps.pHi pb.hiWs ⋆
                    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
                      cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                    spuStShield stPtr st0 ⋆
                    array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
                    array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R
                have hRcall3A : ∀ mR, Rcall3 mR → ∃ Rx, (array64 absPtr aWs3 ⋆ Rx) mR :=
                  fun mR hmR => ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                    array64 ps.pHi pb.hiWs ⋆
                    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
                      cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                    spuStShield stPtr st0 ⋆
                    array64 st0.pWork2n rWs3 ⋆ array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R,
                    by dsimp only [Rcall3] at hmR; fperm hmR⟩
                refine head_wp_call
                  (vs := (absPtr, absPtr, ps.n,
                    stPtr + 40#64, stPtr + 48#64, ())) rfl
                  (hDotNorm (absPtr, absPtr, ps.n,
                    stPtr + 40#64, stPtr + 48#64, ()) m4 _ X
                    ⟨aWs3, aWs3, s1, r2Raw, Rcall3,
                      by dsimp only [Rcall3]; fperm hm4,
                      fun mR hmR => ⟨hRcall3A mR hmR, hRcall3A mR hmR⟩,
                      haL3.trans hPn.symm, haL3.trans hPn.symm,
                      Nat.lt_of_le_of_lt (hPn.symm ▸ hnM) (by decide),
                      fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
                have hm5 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                      ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                    array64 ps.pHi pb.hiWs ⋆
                    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆
                      cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                    cell64 (stPtr + 40#64) s2 ⋆ cell64 (stPtr + 48#64) a2Raw ⋆
                    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                    spuStShield stPtr st0 ⋆
                    array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
                    array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m5 :=
                  by dsimp only [Rcall3] at hmDot2; fperm hmDot2
                clear hmDot2 hm4
                cases ok2
                · sym => fsteps; tactic =>
                    exact hErrRetT 3#64 s2 a2Raw rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc)
                obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
                have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧
                    c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                    (f64ValRat a2Raw - normSq aVec).abs ≤
                      (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
                  obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
                  refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
                  rwa [pu_normSq_dim hPn aWs3] at hbd
                sym =>
                  fsteps_nogrp
                  fcall hAddHi; rename_i sumA hsumA
                  fcall hMulHi; rename_i a2Hi ha2Hi
                  fcall hSqrtHi; rename_i aNormHi haNormHi
                  fcall hMulHi; rename_i caNorm hcaNorm
                  fsteps_nogrp
                  fcall hSqrtHi; rename_i sqrtNHi hsqrtNHi
                  fcall hMulHi; rename_i snEta hsnEta
                  fcall hAddHi; rename_i errNormHi herrNormHi
                  fcall hSqrtHi; rename_i rNormHi hrNormHi
                  fcall hMulHi; rename_i rErr hrErr
                  fcall hMulHi; rename_i crossHi hcrossHi
                  fcall hMulHi; rename_i err2Hi herr2Hi
                  fcall hAddHi; rename_i ceSum hceSum
                  fcall hAddHi; rename_i r2Fin hr2Fin
                  fsteps
                  tactic =>
                    refine ⟨fun hr2FinF => spu_kpos_fit_bound hPn hkPos hkMax hNormCtx hCoeffs
                      hnfExact hRowsK hBothFin' hR2Bd' hA2Bd' hsumR hr2Base hsumA ha2Hi haNormHi
                      hcaNorm hsqrtNHi hsnEta herrNormHi hrNormHi hrErr hcrossHi herr2Hi hceSum
                      hr2Fin hr2FinF, s2, a2Raw, hm5⟩

public theorem spu_post_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    {probPtr clenW stPtr absPtr kBV penHi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {rWs3 aWs3 tmpB3 : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    (hPn : ps.n.toNat = P.n) (hn1 : 1 ≤ P.n) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hn1M : P.n ≤ 1048576) (hp16k : P.p ≤ 16384)
    (hPnLt64 : P.n < 2 ^ 64) (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPtSelf : L0C1PtEq st0 st0)
    (hFeas : L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      (fun j => f64ValRat (tmpB3.getD j.val 0#64)))
    (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n) (htbL3 : tmpB3.length = P.p)
    (_hpenFin3 : f64IsFinite penHi = true)
    (hBetaFin3 : ∀ j : Fin P.p, f64IsFinite (tmpB3.getD j.val 0#64) = true)
    (hRowsK : ∀ i : Fin P.n, PrimalResRowState (rWs3.getD i.val 0#64) (aWs3.getD i.val 0#64)
      kBV.toNat (P.res (fun j => f64ValRat (tmpB3.getD j.val 0#64)) i))
    (hPenBd3 : finSum (fun j : Fin P.p =>
      (if f64ValRat (tmpB3.getD j.val 0#64) = 0 then 0 else lam0 j) +
        P.penCoord j (f64ValRat (tmpB3.getD j.val 0#64))) ≤ f64ValRat penHi)
    (hm3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
      array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3)
    (hErrRetT : ∀ (errC tlo thi : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (hPackCells : ∀ (pHi errC tlo thi curP : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' :
      Mem 64),
      rWs.length = P.n →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) curP ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with P_hi := pHi, err_code := errC, tmp_lo := tlo, tmp_hi := thi },
                     curPos := curP }
          { sb0 with w2nWs := rWs ++ aWs, tmpBetaWs := tmpB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      sb'.tileClGWs = sb0.tileClGWs → sb'.tileMpMaxWs = sb0.tileMpMaxWs →
      sb'.tileMpCntWs = sb0.tileMpCntWs → sb'.cjWs = sb0.cjWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + 2 * kBV.toNat ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        unifiedL0Obj P lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (spuPostLoop3Sub stPtr kBV (st0.curPos + 1#64) ps.n st0.pWork2n absPtr penHi) m3 := by
  unfold spuPostLoop3Sub
  let pos0 := st0.curPos + 1#64
  let βF : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
  have hErrRet := fun errC => hErrRetT errC st0.cert.tmp_lo st0.cert.tmp_hi
  sym =>
    fsteps_nogrp
    fcall hSubLo; rename_i oneMcLo honeMcLo
    fsteps_nogrp; fstep; ftactic =>
      have hJe1 : J () m3 := by
        apply hJ () m3; sym => fsteps_nogrp; tactic =>
          exact hErrRet 3#64 rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        fcall hDivHi; rename_i inv1mcHi hinv1mcHi
        fsteps_nogrp
        · ftactic =>
            have honeMcF : f64IsFinite oneMcLo = true :=
              (f64IsFinite_iff_expMask oneMcLo).mpr (by assumption)
            have honeMcPos : 0 < f64ValRat oneMcLo :=
              (fcmpLeaf_gt_zero_iff honeMcF).mp (by assumption)
            have hinvF : f64IsFinite inv1mcHi = true :=
              (f64IsFinite_iff_expMask inv1mcHi).mpr (by assumption)
            have hNormCtx : PuNormCtx P.n st0.etaN inv1mcHi := by
              obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
              obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
              change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 -
                f64ValRat st0.nCoeffHi at honeMcLe
              change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤
                f64ValRat inv1mcHi at hinvLe
              rw [f64ValRat_one] at honeMcLe hinvLe
              exact csConsts_to_puNormCtx hCs honeMcF honeMcPos honeMcLe hinvLe
            -- Call `iv_dot_and_norm_f64(r_hat, abs_hat, n, &st->cert.tmp_lo, &st->cert.tmp_hi)`
            let Rcall3 : Mem 64 → Prop :=
              array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
              array64 ps.pHi pb.hiWs ⋆
              cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
              cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
              spuStShield stPtr st0 ⋆
              array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
              array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R
            have hRcall3R : ∀ mR, Rcall3 mR → ∃ Rr, (array64 st0.pWork2n rWs3 ⋆ Rr) mR := by
              intro mR hmR; dsimp only [Rcall3] at hmR
              exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                array64 ps.pHi pb.hiWs ⋆
                cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                spuStShield stPtr st0 ⋆
                array64 absPtr aWs3 ⋆
                array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R, by fperm hmR⟩
            have hRcall3A : ∀ mR, Rcall3 mR →
                ∃ Ra, (array64 absPtr aWs3 ⋆ Ra) mR := by
              intro mR hmR; dsimp only [Rcall3] at hmR
              exact ⟨array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                array64 ps.pHi pb.hiWs ⋆
                cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                spuStShield stPtr st0 ⋆
                array64 st0.pWork2n rWs3 ⋆
                array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R, by fperm hmR⟩
            refine head_wp_call
              (vs := (st0.pWork2n, absPtr, ps.n,
                stPtr + 40#64, stPtr + 48#64, ())) rfl
              (hDotNorm (st0.pWork2n, absPtr, ps.n,
                stPtr + 40#64, stPtr + 48#64, ()) m3 _ X
                ⟨rWs3, aWs3, st0.cert.tmp_lo, st0.cert.tmp_hi, Rcall3,
                  by dsimp only [Rcall3]; fperm hm3,
                  fun mR hmR => ⟨hRcall3R mR hmR, hRcall3A mR hmR⟩,
                  hrL3.trans hPn.symm, haL3.trans hPn.symm,
                  Nat.lt_of_le_of_lt (hPn.symm ▸ hnM) (by decide),
                  fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
            have hm4 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                array64 ps.pHi pb.hiWs ⋆
                cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 40#64) s1 ⋆ cell64 (stPtr + 48#64) r2Raw ⋆
                cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
                cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
                spuStShield stPtr st0 ⋆
                array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
                array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m4 :=
                            by dsimp only [Rcall3] at hmDot1; fperm hmDot1
            clear hmDot1 hm3
            cases ok1
            · sym => fsteps; tactic =>
                exact hErrRetT 3#64 s1 r2Raw rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc)
            obtain ⟨_, hr2RawF, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
            let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
            let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
            have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
                (f64ValRat r2Raw - normSq rVec).abs ≤
                  (ratPow (1 + u64) d - 1) * normSq rVec + c_eta * eta64 := by
              obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
              refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩
              rwa [pu_normSq_dim hPn rWs3] at hbd
            have hBothFin' : ∀ i : Fin P.n,
                f64IsFinite (rWs3.getD i.val 0#64) = true ∧
                f64IsFinite (aWs3.getD i.val 0#64) = true :=
              fun i => hBothFin ⟨i.val, hPn.symm ▸ i.isLt⟩
            sym => fstep; ftactic =>
              fsplit_wp (spu_post_dot1_wp hAddHi hSubLo hMulHi hDivHi hSqrtHi hDotNorm
              hPn hn1 hnM hpM hn1M hp16k hPnLt64 h0BV hclenEq hclen58 hPos1 hkLeP h2kFit
              hsbWf hPtSelf hFeas hrL3 haL3 htbL3 hBetaFin3 hRowsK hPenBd3 hNormCtx hR2Bd' hBothFin'
              hm4 hErrRetT hPackCells hQ)
        · tactic =>
            exact hErrRet 3#64 rWs3 aWs3 tmpB3 _ hrL3 haL3 htbL3 (by framecalc)

c0_subexpr! spuLoop3Sub from l0c1_sparse_primal_upper_body at [to_loop 3]

c0_subexpr! spuScatterSub from spuLoop3Sub at
  [body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0]

public theorem spu_scatter_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr absPtr kBV penHi rBV idxBV valBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct}
    {rWs3 aWs3 tmpB3 : List (BitVec 64)} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    {J3 : Cont [i64, f64, i64]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hrLt : rBV.toNat < kBV.toNat) (hr1 : (rBV + 1#64).toNat = rBV.toNat + 1)
    (hIdxLt : idxBV.toNat < P.p)
    (hIdxEq : idxBV = certWs.getD ((st0.curPos + 1#64).toNat + 2 * rBV.toNat) 0#64)
    (hStrictNew : ∀ t : Nat, t < rBV.toNat →
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t) 0#64).toNat < idxBV.toNat)
    (hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0)
    (hValF : f64IsFinite valBV = true) (hValNz : f64ValRat valBV ≠ 0)
    (hBoxIdx : loSat (P.lo ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV) ∧
      hiSat (P.hi ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV))
    (hMeIdx : l0c1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ (f64ValRat valBV).abs)
    (hCdIdx : l0c1HasCompDist st0.flags = true → ∀ t : Nat, t < rBV.toNat →
      (if l0c1HasCompDist st0.flags then (compWs.getD (certWs.getD ((st0.curPos + 1#64).toNat + 2 *
        t) 0#64).toNat 0#64).toNat else 0) ≠
      (if l0c1HasCompDist st0.flags then (compWs.getD idxBV.toNat 0#64).toNat else 0))
    (hInv3 : SpuLoopInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos +
        1#64).toNat rBV.toNat rWs3 aWs3 tmpB3 penHi)
    (hm3 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
      cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
      spuStShield stPtr st0 ⋆
      array64 st0.pWork2n rWs3 ⋆ array64 absPtr aWs3 ⋆
      array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3)
    (hErrRet : ∀ (errC : BitVec 64) (rWs aWs tmpB : List (BitVec 64)) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n → tmpB.length = P.p →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
        cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
        spuStShield stPtr st0 ⋆
        array64 st0.pWork2n rWs ⋆ array64 absPtr aWs ⋆
        array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m' →
      Q (false, ()) m')
    (ih3 : ∀ (ys : BitVec 64 × BitVec 64 × BitVec 64 × PUnit) (m' : Mem 64),
      kBV.toNat - ys.2.2.1.toNat < kBV.toNat - rBV.toNat →
      (∃ rWs' aWs' tmpB' : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
          cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
          cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
          spuStShield stPtr st0 ⋆
          array64 st0.pWork2n rWs' ⋆ array64 absPtr aWs' ⋆
          array64 st0.pTmpBeta tmpB' ⋆ Rrest ⋆ R) m' ∧
        ys.2.2.1.toNat ≤ kBV.toNat ∧
        SpuLoopInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos +
            1#64).toNat ys.2.2.1.toNat rWs' aWs' tmpB' ys.2.1) →
      J3 ys m') :
    wp Γ Q X (spuScatterSub probPtr lam0Ptr stPtr ps.n st0.pWork2n absPtr (J3,
      ()) penHi rBV idxBV valBV) m3 := by
  unfold spuScatterSub
  let pos0 := st0.curPos + 1#64
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
  have hrL3 := hInv3.1; have haL3 := hInv3.2.1; have htbL3 := hInv3.2.2.1
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hrhoL := hVal.hrhoL
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Scatter column `X_idx` into `r_hat, abs_hat` + update `tmp_beta[idx] = val` + update `pen_hi`!
  let tmpBNext := tmpB3.set idxBV.toNat valBV
  have htbNextL : tmpBNext.length = P.p := by simp [tmpBNext, htbL3]
  let βOld : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
  let βNew : RVec P.p := fun j => f64ValRat (tmpBNext.getD j.val 0#64)
  have hβNewEq : βNew = fun j => if j = idxF then f64ValRat valBV else βOld j := by
    funext j; dsimp only [βNew, βOld, tmpBNext]
    rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]
    by_cases hj : j = idxF
    · subst hj; simp [idxF]
    · have hne : j.val ≠ idxBV.toNat := fun h => hj (Fin.ext h)
      simp [hj, hne]
  have hColSplit := array64_col_split (base := ps.pX) hVal.hxL hIdxLt hPn hnM hpM
  let xCol := (pb.xWs.drop (idxBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hIdxLt
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Inner scatter loop `i < n` on column `xCol`
      refine wp_loop_inv (ts := [i64])
        (fun (iBV, ()) mIn =>
          ∃ rIn aIn : List (BitVec 64),
            (array64 (ps.pX + idxBV * ps.n * 8#64) xCol ⋆
              cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              array64 st0.pWork2n rIn ⋆ array64 absPtr aIn ⋆
              spuInSh probPtr stPtr ps pb P st0 idxBV.toNat tmpBNext Rrest ⋆ R) mIn ∧
            rIn.length = P.n ∧ aIn.length = P.n ∧ iBV.toNat ≤ P.n ∧
            ∀ t : Fin P.n,
              if t.val < iBV.toNat then
                PrimalResRowState (rIn.getD t.val 0#64) (aIn.getD t.val 0#64)
                  (rBV.toNat + 1) (P.res βNew t)
              else
                PrimalResRowState (rIn.getD t.val 0#64) (aIn.getD t.val 0#64)
                  rBV.toNat (P.res βOld t))
        (fun (iBV, ()) _ => P.n - iBV.toNat)
        (fun Jin hJin => by
          sym => fsteps; tactic =>
            refine ⟨rWs3, aWs3, ?_, hrL3, haL3, Nat.zero_le _, fun t =>
              by simp; exact hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t⟩
            unfold spuInSh Shield; rw [hColSplit] at hm3; dsimp only [xCol, tmpBNext]
            framecalc)
        (fun Jin (iBV, ()) mIn ⟨rIn, aIn, hmIn, hrInL, haInL, hiInLe, hInInv⟩ ihIn => ?_)
      by_cases hiDone : P.n ≤ iBV.toNat
      · -- Exit inner `i < n` loop: compute `lin`, `quad`, `pen_hi`!
        have hmInRej :
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
              array64 ps.pHi pb.hiWs ⋆
              cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
              cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
              cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
              spuStShield stPtr st0 ⋆
              array64 st0.pWork2n rIn ⋆ array64 absPtr aIn ⋆
              array64 st0.pTmpBeta tmpBNext ⋆ Rrest ⋆ R) mIn := by
          unfold spuInSh Shield at hmIn; rw [hColSplit]; fperm hmIn
        clear hmIn
        have hRoIn := certRo_lift (m := mIn)
          (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
              ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
            array64 ps.pHi pb.hiWs ⋆
            cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
            cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
            cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
            cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 280#64) st0.deltaMin ⋆
            cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
            spuStShield stPtr st0 ⋆
            array64 st0.pWork2n rIn ⋆ array64 absPtr aIn ⋆
            array64 st0.pTmpBeta tmpBNext ⋆ Rrest)
          (by fperm hmInRej) hRo
        obtain ⟨⟨RlIn, hRlIn⟩, _, _⟩ := hRoIn
        clear hColSplit ihIn
        sym =>
          fsteps_nogrp; fstep
          ftactic =>
            -- Join `lin` from `val > 0 ? mul_hi(lp, val) : mul_hi(ln, -val)`
            have hJlin : ∀ lin : BitVec 64,
                (f64IsFinite lin = true →
                  if fcmpLeaf .gt .d valBV 0#64 = true then
                    f64ValRat (pb.lpWs.getD idxBV.toNat 0#64) * f64ValRat valBV ≤ f64ValRat lin
                  else
                    f64ValRat (pb.lnWs.getD idxBV.toNat 0#64) *
                      f64ValRat (valBV ^^^ 0x8000000000000000#64) ≤ f64ValRat lin) →
                J (lin, ()) mIn := by
              intro lin hLinBd
              apply hJ (lin, ()) mIn
              have hr1' : (rBV + 1).toNat = rBV.toNat + 1 := hr1
              sym =>
                fsteps_nogrp
                fcall hMulHi; rename_i v2 hv2
                fsteps_nogrp
                fcall hMulHi; rename_i rv2 hrv2
                fsteps_nogrp
                fcall hMulHi; rename_i quad hquad
                fsteps_nogrp
                fcall hAddHi; rename_i lq hlq
                fsteps_nogrp
                fcall hAddHi; rename_i tot htot
                fsteps_nogrp
                fcall hAddHi; rename_i penNew hpenNew
                fsteps_nogrp
                · tactic => rw [hr1']; exact n_sub_lt hrLt
                · tactic =>
                    have hpenNewF : f64IsFinite penNew = true :=
                      (f64IsFinite_iff_expMask penNew).mpr (by assumption)
                    obtain ⟨_, htotF, hpenLe⟩ := hpenNew hpenNewF
                    obtain ⟨_, hlqF, htotLe⟩ := htot htotF
                    obtain ⟨hlinF, hquadF, hlqLe⟩ := hlq hlqF
                    obtain ⟨_, hrv2F, hquadLe⟩ := hquad hquadF
                    obtain ⟨_, hv2F, hrv2Le⟩ := hrv2 hrv2F
                    obtain ⟨_, _, hv2Le⟩ := hv2 hv2F
                    change f64ValRat 0x3FE0000000000000#64 * f64ValRat rv2 ≤
                      f64ValRat quad at hquadLe
                    have h05 : f64ValRat 0x3FE0000000000000#64 = (1 / 2 : Rat) := f64ValRat_half
                    rw [h05] at hquadLe
                    have hrhoNN := (hVal.hrhoFin idxF).2.2
                    have hv2NN : 0 ≤ f64ValRat valBV * f64ValRat valBV := by
                      have : f64ValRat valBV * f64ValRat valBV = ratSq (f64ValRat valBV) := rfl
                      rw [this]; exact ratSq_nonneg _
                    have hrhoEq : pb.rhoWs[idxBV.toNat]'(hVal.hrhoL ▸ hIdxLt) =
                        pb.rhoWs.getD idxBV.toNat 0#64 :=
                      getElem_eq_getD pb.rhoWs 0#64 (hVal.hrhoL ▸ hIdxLt) rfl
                    have hl0Eq : lam0Ws[idxBV.toNat]'(hlam0L ▸ hIdxLt) =
                        lam0Ws.getD idxBV.toNat 0#64 :=
                      getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hIdxLt) rfl
                    rw [hrhoEq] at hrv2Le; rw [hl0Eq] at htotLe
                    have hqBd : (1 / 2 : Rat) *
                        (f64ValRat (pb.rhoWs.getD idxBV.toNat 0#64) *
                          (f64ValRat valBV * f64ValRat valBV)) ≤ f64ValRat quad := by
                      have hrhoNN' : 0 ≤ f64ValRat (pb.rhoWs.getD idxBV.toNat 0#64) := by
                        rw [(hVal.hrhoFin idxF).2.1]; exact hrhoNN
                      have h1 := Rat.mul_le_mul_of_nonneg_left hv2Le hrhoNN'
                      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hrv2Le)
                        rat_half_nonneg) hquadLe
                    have hpcBd := penCoord_le_of_mul_hi hValF
                      (hVal.hlpFin idxF).2.1 (hVal.hlnFin idxF).2.1
                      (hVal.hrhoFin idxF).2.1 (hLinBd hlinF) hqBd
                    refine ⟨rIn, aIn, tmpBNext, hmInRej, hr1' ▸ hrLt,
                      hrInL, haInL, htbNextL, hpenNewF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro j; dsimp only [tmpBNext]
                      rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]
                      by_cases hj : j.val = idxBV.toNat
                      · simp only [hj, ↓reduceIte]; exact hValF
                      · simp only [hj, ↓reduceIte]; exact hInv3.2.2.2.2.1 j
                    · intro t ht; rw [hr1'] at ht
                      by_cases hte : t = rBV.toNat
                      · subst hte; rw [← hIdxEq]; exact hIdxLt
                      · exact hInv3.2.2.2.2.2.1 t (n_lt_ne ht hte)
                    · intro t₁ t₂ h12 h2; rw [hr1'] at h2
                      by_cases h2e : t₂ = rBV.toNat
                      · subst h2e; rw [← hIdxEq]; exact hStrictNew t₁ h12
                      · exact hInv3.2.2.2.2.2.2.1 t₁ t₂ h12 (n_lt_ne h2 h2e)
                    · intro j hnz; rw [hr1']
                      change βNew j ≠ 0 at hnz; rw [hβNewEq] at hnz
                      by_cases hj : j = idxF
                      · subst hj; exact ⟨rBV.toNat, Nat.lt_succ_self _,
                          congrArg BitVec.toNat hIdxEq.symm⟩
                      · simp only [hj, ↓reduceIte] at hnz
                        obtain ⟨t, ht, hteq⟩ := hInv3.2.2.2.2.2.2.2.1 j hnz
                        exact ⟨t, Nat.lt_succ_of_lt ht, hteq⟩
                    · intro t ht hlt; rw [hr1'] at ht
                      change βNew ⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat, hlt⟩ ≠ 0;
                      rw [hβNewEq]
                      by_cases hte : t = rBV.toNat
                      · subst hte; have hfe : (⟨(certWs.getD (pos0.toNat + 2 *
                          rBV.toNat) 0#64).toNat, hlt⟩ : Fin P.p) = idxF :=
                            Fin.ext (congrArg BitVec.toNat hIdxEq.symm)
                        simp only [hfe, ↓reduceIte]; exact hValNz
                      · have hne : (⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
                          hlt⟩ : Fin P.p) ≠ idxF := by
                          intro he; have hve := congrArg Fin.val he; dsimp only [idxF, pos0] at hve
                          exact Nat.ne_of_lt (hStrictNew t (n_lt_ne ht hte)) hve
                        simp only [hne, ↓reduceIte]
                        exact hInv3.2.2.2.2.2.2.2.2.1 t (n_lt_ne ht hte) hlt
                    · change supportCount βNew = (rBV + 1).toNat
                      rw [hr1', hβNewEq, supportCount_update_from_zero βOld idxF _ hIdxZero hValNz,
                        hInv3.2.2.2.2.2.2.2.2.2.1]
                    · change P.BoxFeas βNew; rw [hβNewEq]
                      intro j; by_cases hj : j = idxF
                      · subst hj; simp only [↓reduceIte]; exact hBoxIdx
                      · simp only [hj, ↓reduceIte]; exact hInv3.2.2.2.2.2.2.2.2.2.2.1 j
                    · intro hmf j; change βNew j = 0 ∨ f64ValRat st0.deltaMin ≤ (βNew j).abs
                      rw [hβNewEq]
                      by_cases hj : j = idxF
                      · subst hj; simp only [↓reduceIte]; exact Or.inr (hMeIdx hmf)
                      · simp only [hj, ↓reduceIte]; exact hInv3.2.2.2.2.2.2.2.2.2.2.2.1 hmf j
                    · intro hcd j₁ j₂ hne hceq
                      change βNew j₁ = 0 ∨ βNew j₂ = 0; rw [hβNewEq]
                      by_cases h1 : j₁ = idxF
                      · subst h1; right
                        have h2 : j₂ ≠ idxF := Ne.symm hne
                        simp only [h2, ↓reduceIte]
                        refine Classical.byContradiction fun hnz2 => ?_
                        obtain ⟨t, ht, hteq⟩ := hInv3.2.2.2.2.2.2.2.1 j₂ hnz2
                        have hc := hCdIdx hcd t ht
                        rw [hteq] at hc
                        exact hc (by simpa [compId] using hceq.symm)
                      · by_cases h2 : j₂ = idxF
                        · subst h2; left; simp only [h1, ↓reduceIte]
                          refine Classical.byContradiction fun hnz1 => ?_
                          obtain ⟨t, ht, hteq⟩ := hInv3.2.2.2.2.2.2.2.1 j₁ hnz1
                          have hc := hCdIdx hcd t ht
                          rw [hteq] at hc
                          exact hc (by simpa [compId] using hceq)
                        · simp only [h1, h2, ↓reduceIte]
                          exact hInv3.2.2.2.2.2.2.2.2.2.2.2.2.1 hcd j₁ j₂ hne hceq
                    · intro i; rw [hr1']; have h := hInInv i;
                      simp only [Nat.lt_of_lt_of_le i.isLt hiDone, ↓reduceIte] at h; exact h
                    · change finSum (fun j : Fin P.p =>
                          (if βNew j = 0 then 0 else lam0 j) + P.penCoord j (βNew j)) ≤
                        f64ValRat penNew
                      rw [hβNewEq, l0PenSum_update_from_zero P lam0 βOld idxF _ hIdxZero hValNz]
                      have hprev := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                      have h1 : P.penCoord idxF (f64ValRat valBV) ≤ f64ValRat lq :=
                        Rat.le_trans hpcBd hlqLe
                      have h2 : lam0 idxF + P.penCoord idxF (f64ValRat valBV) ≤ f64ValRat tot := by
                        dsimp only [lam0]
                        exact Rat.le_trans (Rat.add_le_add_left.mpr h1) htotLe
                      have h3 := Rat.add_le_add_right (c := f64ValRat tot).mpr hprev
                      have h4 := Rat.add_le_add_left (c := finSum (fun j : Fin P.p =>
                        (if βOld j = 0 then 0 else lam0 j) + P.penCoord j (βOld j))).mpr h2
                      exact Rat.le_trans h4 (Rat.le_trans h3 hpenLe)
                · tactic =>
                    exact hErrRet 3#64 rIn aIn tmpBNext _ hrInL haInL htbNextL
                      (by framecalc)
            clear hJ
            sym =>
              fsteps_nogrp
              · fcall hMulHi; rename_i lin hlin
                fsteps_nogrp
                tactic =>
                  intro hlinF
                  have hgt : fcmpLeaf .gt .d valBV 0#64 = true := by
                    assumption
                  simp only [hgt, ↓reduceIte]
                  have hlpEq : pb.lpWs[idxBV.toNat]'(hVal.hlpL ▸ hIdxLt) =
                      pb.lpWs.getD idxBV.toNat 0#64 :=
                    getElem_eq_getD pb.lpWs 0#64 (hVal.hlpL ▸ hIdxLt) rfl
                  have h1 := (hlin hlinF).2.2
                  rw [hlpEq] at h1
                  exact h1
              · fcall hMulHi; rename_i lin hlin
                fsteps_nogrp
                tactic =>
                  intro hlinF
                  have hgtF : fcmpLeaf .gt .d valBV 0#64 = false := by
                    assumption
                  simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
                  have hlnEq : pb.lnWs[idxBV.toNat]'(hVal.hlnL ▸ hIdxLt) =
                      pb.lnWs.getD idxBV.toNat 0#64 :=
                    getElem_eq_getD pb.lnWs 0#64 (hVal.hlnL ▸ hIdxLt) rfl
                  have h1 := (hlin hlinF).2.2
                  rw [hlnEq] at h1
                  exact h1

      · have hiLt : iBV.toNat < P.n := Nat.lt_of_not_ge hiDone
        have hi1 := bv64_add1_toNat iBV
          (Nat.lt_of_le_of_lt hiLt (Nat.lt_of_le_of_lt hnM (by decide)))
        sym =>
          fsteps_nogrp
          · tactic => rw [hi1]; exact n_sub_lt hiLt
          · tactic =>
              rename_i pVal hpRel rVal hrRel _mR _pkR _hpkR _hlR _hmR haRel _mA _pkA _hpkA _hlA _hmA
              refine ⟨rIn.set iBV.toNat rVal, aIn.set iBV.toNat r,
                by rw [← _hpkR, ← _hpkA]; simpa only [sep_assoc] using _hmA,
                by simp [hrInL], by simp [haInL],
                hi1 ▸ hiLt, fun t => ?_⟩
              rw [hi1, list_set_getD_eq _ _ _ _ _ (hrInL ▸ hiLt),
                list_set_getD_eq _ _ _ _ _ (haInL ▸ hiLt)]
              by_cases hti : t.val = iBV.toNat
              · simp only [hti, Nat.lt_succ_self, ↓reduceIte]
                have hprev := hInInv t
                simp only [hti, Nat.lt_irrefl, ↓reduceIte] at hprev
                have hxiFin : f64IsFinite (pb.xWs.getD (idxBV.toNat * P.n + t.val) 0#64) = true :=
                  by
                  rw [← col_take_getD t.isLt, ← getElem_eq_getD xCol 0#64 (hxColL ▸ hiLt) hti.symm]
                  exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                have hxiEq : xCol[iBV.toNat]'(hxColL ▸ hiLt) = pb.xWs.getD (idxBV.toNat * P.n +
                  t.val) 0#64 := by
                  rw [getElem_eq_getD xCol 0#64 (hxColL ▸ hiLt) hti.symm];
                  exact col_take_getD t.isLt
                have hriEq : rIn[iBV.toNat]'(hrInL ▸ hiLt) = rIn.getD t.val 0#64 :=
                  getElem_eq_getD rIn 0#64 (hrInL ▸ hiLt) hti.symm
                have haiEq : aIn[iBV.toNat]'(haInL ▸ hiLt) = aIn.getD t.val 0#64 :=
                  getElem_eq_getD aIn 0#64 (haInL ▸ hiLt) hti.symm
                rw [hti] at hriEq haiEq
                rw [← hriEq, ← haiEq] at hprev
                have hstep := primalResRowState_step hprev hpRel hrRel haRel
                rw [hxiEq, hVal.hxVal t idxF hxiFin] at hstep
                rwa [hβNewEq, res_update_from_zero P βOld idxF (f64ValRat valBV) hIdxZero t]
              · by_cases hlt : t.val < iBV.toNat
                · have hlt' : t.val < iBV.toNat + 1 := Nat.lt_succ_of_lt hlt
                  simp only [hti, hlt', ↓reduceIte]
                  have hprev := hInInv t; simp only [hlt, ↓reduceIte] at hprev; exact hprev
                · have hge : ¬ t.val < iBV.toNat + 1 := fun h => hlt (n_lt_ne h hti)
                  simp only [hti, hge, ↓reduceIte]
                  have hprev := hInInv t; simp only [hlt, ↓reduceIte] at hprev; exact hprev
          · tactic =>
              refine hErrRet 1#64 rIn aIn tmpBNext _ hrInL haInL htbNextL ?_
              unfold spuInSh Shield at *; rw [hColSplit]; framecalc


end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.SparsePrimalHelpers
