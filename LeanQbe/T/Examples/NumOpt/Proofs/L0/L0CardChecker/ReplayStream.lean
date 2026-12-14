/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ReplayStream`: WP Proof for `l0c1_replay_stream` (`<= std3`)

Verifies Function 18 (`l0c1_replay_stream`, `bwen_l0_card_checker.h:1416-1484`):
single-pass DFS proof-tree stream replay dispatching all 14 opcodes (`OP_SPARSE_BETA`,
`OP_BRANCH`, `OP_SOS1_{BRANCH,SPLIT,SINGLETON}`, `OP_INFEAS`, `OP_COLLAPSE{0,1}`,
`OP_DUAL_PRUNE`, `OP_CLOSE_LEAF`, `OP_SCREEN`, `OP_RESCREEN_MU`, `OP_MULTICUT_PRUNE`,
`OP_MULTICUT_SCREEN`), `last_scr_valid` cached-dual-bound tracking, automatic `B_tile = 16`
dual-tile flushes, and final stack-exhaustion checks.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayStream

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Compact State Split, Framing Helpers, & Replay Loop Invariant -/

private def repStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo] ⋆
    cell64 (stPtr + 24#64) st.cert.gap_hi ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf] ⋆
    array64 (stPtr + 184#64) [st.flags, st.cardK] ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps] ⋆
    cell64 (stPtr + 232#64) st.stride ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN])

private abbrev repStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tc' curP' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 16#64) st.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 224#64) st.nEvents ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 256#64) tc' ⋆
  cell64 (stPtr + 264#64) curP' ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
  cell64 (stPtr + 304#64) st.minDLo ⋆ repStShield stPtr st

fc_unfold repStCells

private def repBufShield (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st : BwenL0C1StateStruct) (sb : L0C1Bufs) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
    array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
    array64 ps.pHi pb.hiWs ⋆ array64 st.pPoolPHi sb.poolPHiWs ⋆
    array64 st.pPoolBeta sb.poolBetaWs ⋆ array64 st.pWork2n sb.w2nWs ⋆
    array64 st.pColNormHi sb.colNormHiWs ⋆ array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st.pTileAssign sb.tileAssignBs ⋆
    array64 st.pTileTheta sb.tileThetaWs ⋆
    array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
    array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
    array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs ⋆
    array64 st.pTmpBeta sb.tmpBetaWs)

private theorem l0c1StMem_split_rep (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      repStCells stPtr st st.cert.err_code st.sp st.tileCnt st.curPos := by
  unfold BwenL0C1StateMem repStCells repStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo]
  let a1 := [st.cert.P_hi]
  let a2 := [st.cert.gap_hi]
  let a3 := [st.cert.err_code]
  let a4 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi,
    st.pColNormOk]
  let a5 := [st.pStackAssign, st.pStackMm]
  let a6 := [st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
    st.pTileMpCnt, st.pCjBuf]
  let a7 := [st.pTmpBeta]
  let a8 := [st.flags, st.cardK]
  let a9 := [st.poolM]
  let a10 := [st.maxDepth, st.nComps]
  let a11 := [st.nEvents]
  let a12 := [st.stride]
  let a13 := [st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked]
  let a14 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a15 := [st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++
    a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15) = _
  repeat rw [array64_append]
  have hl : a0.length = 2 ∧ a1.length = 1 ∧ a2.length = 1 ∧ a3.length = 1 ∧ a4.length = 7 ∧
      a5.length = 2 ∧ a6.length = 8 ∧ a7.length = 1 ∧ a8.length = 2 ∧ a9.length = 1 ∧
      a10.length = 2 ∧ a11.length = 1 ∧ a12.length = 1 ∧ a13.length = 5 ∧ a14.length = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 2)) a1 = cell64 (stPtr + 16#64) st.cert.P_hi :=
    by change (cell64 (stPtr + 16#64) st.cert.P_hi ⋆ emp) = _; rw [sep_emp]
  have hc2 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1))) a2 =
      cell64 (stPtr + 24#64) st.cert.gap_hi :=
    by change (cell64 (stPtr + 24#64) st.cert.gap_hi ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1))) a3 =
      cell64 (stPtr + 32#64) st.cert.err_code :=
    by change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7))) a5 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆
      (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆ emp)) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8))) a7 =
      cell64 (stPtr + 176#64) st.pTmpBeta :=
    by change (cell64 (stPtr + 176#64) st.pTmpBeta ⋆ emp) = _; rw [sep_emp]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8 + 1 + 2))) a9 =
      cell64 (stPtr + 200#64) st.poolM :=
    by change (cell64 (stPtr + 200#64) st.poolM ⋆ emp) = _; rw [sep_emp]
  have hc11 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8 + 1 + 2 + 1 + 2)))
      a11 = cell64 (stPtr + 224#64) st.nEvents :=
    by change (cell64 (stPtr + 224#64) st.nEvents ⋆ emp) = _; rw [sep_emp]
  have hc12 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8 + 1 + 2 + 1 + 2 +
      1))) a12 = cell64 (stPtr + 232#64) st.stride :=
    by change (cell64 (stPtr + 232#64) st.stride ⋆ emp) = _; rw [sep_emp]
  have hc13 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8 + 1 + 2 + 1 + 2 +
      1 + 1))) a13 = (cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
      cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 264#64) st.curPos ⋆
      cell64 (stPtr + 272#64) st.leavesChecked) := by
    change (cell64 (stPtr + 240#64) st.poolLen ⋆ (cell64 (stPtr + 240#64 + 8#64) st.sp ⋆
      (cell64 (stPtr + 240#64 + 8#64 + 8#64) st.tileCnt ⋆
        (cell64 (stPtr + 240#64 + 8#64 + 8#64 + 8#64) st.curPos ⋆
          (cell64 (stPtr + 240#64 + 8#64 + 8#64 + 8#64 + 8#64) st.leavesChecked ⋆ emp))))) = _
    rw [sep_emp, show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 248#64 + 8#64 = stPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 264#64 + 8#64 = stPtr + 272#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sep_assoc]
  have hc15 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 8 + 1 + 2 + 1 + 2 +
      1 + 1 + 5 + 3))) a15 = cell64 (stPtr + 304#64) st.minDLo :=
    by change (cell64 (stPtr + 304#64) st.minDLo ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc2, hc3, hc5, hc7, hc9, hc11, hc12, hc13, hc15]
  change (array64 stPtr a0 ⋆ _ ⋆ _ ⋆ _ ⋆ array64 (stPtr + 40#64) a4 ⋆ _ ⋆
    array64 (stPtr + 112#64) a6 ⋆ _ ⋆
    array64 (stPtr + 184#64) a8 ⋆ _ ⋆ array64 (stPtr + 208#64) a10 ⋆ _ ⋆ _ ⋆ _ ⋆
    array64 (stPtr + 280#64) a14 ⋆ _) = _
  funext m; exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem l0c1StMem_join_rep (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tc' curP' : BitVec 64) :
    repStCells stPtr st errC sp' tc' curP' =
      BwenL0C1StateMem stPtr
        { st with cert :=
          { st.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' } :=
  (l0c1StMem_split_rep stPtr
    { st with cert :=
      { st.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }).symm

private theorem replay_unpSt {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {R : Mem 64 → Prop} (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs)
    (mA : Mem 64) (hmA : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA) :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      repStCells stPtr stA stA.cert.err_code stA.sp stA.tileCnt stA.curPos ⋆
      array (t := i8) stA.pStackAssign sbA.stackAssignBs ⋆
      array64 stA.pStackMm sbA.stackMmWs ⋆
      repBufShield ps pb stA sbA ⋆ R) mA := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hmA
  rw [l0c1StMem_split_rep] at hmA; unfold repBufShield Shield; framecalc using hmA

private theorem replay_packSt {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {R : Mem 64 → Prop} (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs)
    (errC sp' tc' curP' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (mA : Mem 64)
    (hmA : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      repStCells stPtr stA errC sp' tc' curP' ⋆
      array (t := i8) stA.pStackAssign sa' ⋆ array64 stA.pStackMm mm' ⋆
      repBufShield ps pb stA sbA ⋆ R) mA) :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr { stA with cert :=
        { stA.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }
        { sbA with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) mA := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
  rw [← l0c1StMem_join_rep stPtr stA errC sp' tc' curP']
  unfold repBufShield Shield at hmA; framecalc using hmA

private def ReplayFailQ (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (P : UnifiedProb) (st0 : BwenL0C1StateStruct) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
    L0C1PtEq st' st0 →
    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
    Q (false, ()) m'

private def ReplayPostQ (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (P : UnifiedProb) (lam0Ws compWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct)
    (tolBit pLen0 : BitVec 64) (pPhi0 pBeta0 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
    L0C1PtEq st' st0 →
    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
    (ok = true →
      st'.poolLen = pLen0 ∧ sb'.poolPHiWs = pPhi0 ∧ sb'.poolBetaWs = pBeta0 ∧
      1 ≤ st'.poolLen.toNat ∧ st'.poolLen.toNat ≤ st0.poolM.toNat ∧
      0 < st'.leavesChecked.toNat ∧ f64IsFinite st'.minDLo = true ∧
      ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
        (f64ValRat tolBit) [] []) →
    Q (ok, ()) m'

private def ReplayEvInvRel (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat) (R : Mem 64 → Prop)
    (poolRel : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop)
    (lastScrValid : Bool) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs) (tileLeaves : List (L0C1TileLeaf P.p)),
    L0C1PtEq stE st0 ∧
    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE ∧
    poolRel stE.poolLen sbE.poolPHiWs sbE.poolBetaWs ∧
    ev ≤ st0.nEvents.toNat ∧
    ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ ev ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    (stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true) ∧
    TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileLeaves ∧
    L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat
      (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      tol
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
      tileLeaves ∧
    (lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P lam0
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)

private abbrev ReplayEvInvSame (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat) (R : Mem 64 → Prop)
    (pLen0 : BitVec 64) (pPhi0 pBeta0 : List (BitVec 64)) :=
  ReplayEvInvRel probPtr stPtr ps pb P lam0 compId st0 clenW tol R
    (fun pl pPhi pBeta => pl = pLen0 ∧ pPhi = pPhi0 ∧ pBeta = pBeta0)

private abbrev ReplayEvInvMono (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat) (R : Mem 64 → Prop)
    (oldPool : TopMPool P.p) :=
  ReplayEvInvRel probPtr stPtr ps pb P lam0 compId st0 clenW tol R
    (fun pl pPhi pBeta => oldPool.len = st0.poolM.toNat → 0 < st0.poolM.toNat →
      let newPool := decodePool P.p pPhi pBeta pl.toNat
      newPool.len = st0.poolM.toNat ∧
      newPool.pHi (st0.poolM.toNat - 1) ≤ oldPool.pHi (st0.poolM.toNat - 1))

private def ReplayEvInv (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb0 : L0C1ProbBufs) (P0 : UnifiedProb) (lam0 : RVec P0.p) (compId : Fin P0.p → Nat)
    (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat) (R : Mem 64 → Prop)
    (lastScrValid : Bool) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (hiE : Fin P0.p → Option Rat) (hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true)
    (pbE : L0C1ProbBufs) (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs)
    (tileLeaves : List (L0C1TileLeaf P0.p)),
    pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧ pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
    pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = P0.p ∧
    (l0c1HasObbt st0.flags = false → pbE.hiWs = pb0.hiWs) ∧
    ValidatedL0C1Prob ps pbE (unifiedProbWithHi P0 hiE hboxE) ∧
    ObbtBoxRefines P0 lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol hiE ∧
    L0C1PtEq stE st0 ∧
    L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE ∧
    ev ≤ st0.nEvents.toNat ∧
    ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ ev ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    (stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true) ∧
    TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileLeaves ∧
    L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE) lam0 st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin) compId st0.poolM.toNat
      (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
      tileLeaves ∧
    (lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound (unifiedProbWithHi P0 hiE hboxE) lam0
        (decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)

private theorem tileBufMatches_nil {n p stride : Nat} (sb : L0C1Bufs) :
    TileBufMatches n p stride sb 0 [] :=
  ⟨by unfold l0c1TileB; omega, rfl, fun _ h => nomatch h⟩

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl

private theorem replay_call_flush {Γ : Env} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    {probPtr lam0Ptr compPtr stPtr tolBit : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 stA : BwenL0C1StateStruct} {sbA : L0C1Bufs}
    {tileA : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mA : Mem 64}
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtA : L0C1PtEq stA st0) (hWfA : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA)
    (hmA : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA)
    (hplA : stA.poolLen.toNat ≤ st0.poolM.toNat)
    (hlcW : stA.leavesChecked.toNat + stA.tileCnt.toNat < 2 ^ 60)
    (hCnA : ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs)
    (hmdA : stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true)
    (hTmA : TileBufMatches P.n P.p st0.stride.toNat sbA stA.tileCnt.toNat tileA)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) tileA)
    (Q' : Post [.bool])
    (hQ' : ∀ okT stT sbT mT, L0C1PtEq stT st0 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbT →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stT sbT ⋆ R) mT →
      stT.poolLen = stA.poolLen → stT.sp = stA.sp → stT.curPos = stA.curPos →
      sbT.poolPHiWs = sbA.poolPHiWs → sbT.poolBetaWs = sbA.poolBetaWs →
      sbT.stackAssignBs = sbA.stackAssignBs → sbT.stackMmWs = sbA.stackMmWs →
      (okT = true → stT.tileCnt = 0#64 ∧
        stT.leavesChecked.toNat = stA.leavesChecked.toNat + stA.tileCnt.toNat ∧
        ColNormCacheOk P pb sbT.colNormHiWs sbT.colNormOkBs ∧
        (stT.leavesChecked.toNat > 0 → f64IsFinite stT.minDLo = true) ∧
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sbT.poolPHiWs sbT.poolBetaWs stT.poolLen.toNat)
          (f64ValRat tolBit)
          (decodeL0C1Stack P.p st0.stride.toNat sbT.stackAssignBs sbT.stackMmWs stT.sp.toNat) []) →
      Q' (okT, ()) mT) :
    Γ "l0c1_check_dual_tile" [i64, i64, i64, i64, f64] [.bool]
      (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ()) mA Q' X :=
  hCheckTile (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ()) mA Q' X
    ⟨ps, pb, P, lam0Ws, compWs, stA, sbA, tileA, R, hmA,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hDualRo, hVal, hlam0L,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
        hWfA,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hM1,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMM,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hplA,
      htolF, htolNN,
      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hCs,
      hCnA, hmdA, hlcW, hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTmA,
      ⟨hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
        hValid,
        hlam0Fin,
        by rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvA.2.2.1⟩,
      fun okT stT sbT mT hPtT hplT hspT hcurT hPhiT hBetaT hSaT hSmT hWfT hmT hPostT =>
        hQ' okT stT sbT mT (l0c1PtEq_trans hPtT hPtA)
          (by
            rwa [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfT)
          hmT hplT hspT hcurT hPhiT hBetaT hSaT hSmT fun hok =>
            let ⟨htc0, hlcE, hCnT, hmdT, _, hPr⟩ := hPostT hok
            ⟨htc0, hlcE, hCnT, hmdT, by
              rw [hplT, hspT, hPhiT, hBetaT, hSaT, hSmT]
              exact l0c1_poolInv_flush_tile hInvA (by
                rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hPr
                exact hPr)⟩⟩

/-! ## 2. Subexpression Anchors & Replay Exit Helper -/

private c0_subexpr! replayExitSub from l0c1_replay_stream_body at
  [to_loop 2, body 0, to_jnz 1, jnzF]

private c0_subexpr! replayBodySub from l0c1_replay_stream_body at
  [to_loop 2, body 0, to_jnz 1, jnzT]

private c0_subexpr! replayTags2to14Sub from l0c1_replay_stream_body at
  [to_loop 2, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF]

private c0_subexpr! replayTags3to14Sub from replayTags2to14Sub at
  [entry, to_jnz 1, jnzF]

private c0_subexpr! replayTags6to14Sub from replayTags3to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! replayTags9to14Sub from replayTags6to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! replayTags11to14Sub from replayTags9to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! replayTags13to14Sub from replayTags11to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! replayTag15Sub from replayTags13to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT]

private c0_subexpr! replayTag1Sub from replayBodySub at
  [to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! replayTag1PostFlushSub from replayTag1Sub at [body 0]

private c0_subexpr! replayTag1PoolInsSub from replayTag1PostFlushSub at
  [after_call "l0c1_sparse_primal_upper", to_jnz 1, jnzT]

private theorem replay_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    {probPtr lam0Ptr compPtr clenW stPtr tolBit : BitVec 64} {clen_len : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mE : Mem 64}
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = clen_len) (hclen58 : clen_len < 2 ^ 58)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hmE : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE)
    (hevCur : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ stE.curPos.toNat)
    (hcurE : stE.curPos.toNat ≤ clenW.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hQ : ReplayPostQ probPtr stPtr ps pb P lam0Ws compWs st0 tolBit stE.poolLen sbE.poolPHiWs
      sbE.poolBetaWs R Q) :
    wp Γ Q X (replayExitSub probPtr lam0Ptr compPtr clenW stPtr tolBit) mE := by
  unfold replayExitSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  have hmEU := replay_unpSt stE sbE mE hmE
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [])
        (fun () mF =>
          ∃ (stF : BwenL0C1StateStruct) (sbF : L0C1Bufs),
            L0C1PtEq stF st0 ∧
            L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbF ∧
            (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stF sbF ⋆ R) mF ∧
            stF.poolLen = stE.poolLen ∧ sbF.poolPHiWs = sbE.poolPHiWs ∧
            sbF.poolBetaWs = sbE.poolBetaWs ∧
            stF.poolLen.toNat ≤ st0.poolM.toNat ∧ stF.sp.toNat ≤ st0.maxDepth.toNat ∧
            ColNormCacheOk P pb sbF.colNormHiWs sbF.colNormOkBs ∧
            PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs ∧
            L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
              st0.poolM.toNat
              (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat)
              tol
              (decodeL0C1Stack P.p st0.stride.toNat sbF.stackAssignBs sbF.stackMmWs stF.sp.toNat)
                [])
        (fun _ () mF ⟨stF, sbF, hPtF, hWfF, hmF, hplEq, hPhiEq, hBetaEq, hplF, hspF, hCnF, hPFinF,
          hInvF⟩ => by
          have hmFU := replay_unpSt stF sbF mF hmF
          have hFinalOk : stF.sp = 0#64 → stF.poolLen ≠ 0#64 → stF.leavesChecked ≠ 0#64 →
              (stF.minDLo &&& 0x7FF0000000000000#64) ≠ 0x7FF0000000000000#64 →
              Q (true, ()) mF := by
            intro hsp0 hplNe hlcNe hmdNe
            have hsp0' : stF.sp.toNat = 0 := by rw [hsp0]; rfl
            have hplPos : 1 ≤ stF.poolLen.toNat := by
              have : stF.poolLen.toNat ≠ 0 := fun hz => hplNe (BitVec.eq_of_toNat_eq hz); omega
            have hlcPos : 0 < stF.leavesChecked.toNat := by
              have : stF.leavesChecked.toNat ≠ 0 := fun hz =>
                hlcNe (BitVec.eq_of_toNat_eq hz); omega
            have hmdF : f64IsFinite stF.minDLo = true :=
              (f64IsFinite_iff_expMask stF.minDLo).mpr hmdNe
            exact hQ true stF sbF mF hPtF hWfF hmF fun _ =>
              ⟨hplEq, hPhiEq, hBetaEq, hplPos, hplF, hlcPos, hmdF, hCnF, hPFinF,
                by rw [hsp0'] at hInvF; exact hInvF⟩
          have hQerrF : ∀ m', (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
            repStCells stPtr stF 8#64 stF.sp stF.tileCnt stF.curPos ⋆
            array (t := i8) stF.pStackAssign sbF.stackAssignBs ⋆
              array64 stF.pStackMm sbF.stackMmWs ⋆
            repBufShield ps pb stF sbF ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
            hQ false ({ stF with cert := { stF.cert with err_code := 8#64 } }) sbF m' hPtF hWfF
              (replay_packSt stF sbF 8#64 stF.sp stF.tileCnt stF.curPos sbF.stackAssignBs
                sbF.stackMmWs m' hm')
              (fun h => nomatch h)
          clear hmF hmE hmEU hInvE hTileME hPtE hWfE hCnE hPoolFinE hMinDE hQ
            hInvF hCnF hPFinF hPtF hWfF hplF hspF hplEq hPhiEq hBetaEq hVal hValid hCs hDualRo
            hCheckTile
          sym => fsteps_nogrp; fstep; ftactic =>
            have hJeF : J () mF := by
              apply hJ () mF; sym => fsteps_nogrp; tactic => exact hQerrF _ (by framecalc)
            clear hJ
            sym => fsteps_nogrp; tactic =>
              exact hFinalOk (by assumption) (by assumption) (by assumption) (by assumption))
        (fun Jfl hJfl => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
              (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq hKLe
                hM1 hMM hCs hValid hlam0Fin hPtE hWfE hmE hplE (by omega) hCnE hMinDE hTileME hInvE
                _ fun okT stT sbT mT hPtT hWfT hmT hplT hspT _ hPhiT hBetaT _ _ hPostT => ?_)
            cases okT
            · sym => fsteps; tactic => exact hQ false stT sbT mT hPtT hWfT hmT (fun h => nomatch h)
            obtain ⟨_, _, hCnT, _, hInvT⟩ := hPostT rfl
            sym => fsteps; tactic =>
              exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, hplT ▸ hplE, hspT ▸ hspE,
                hCnT, by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hInvT⟩
        · tactic =>
            have htc0 : stE.tileCnt.toNat = 0 := by
              have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
              change ¬(0 < stE.tileCnt.toNat) at hng
              exact Nat.eq_zero_of_not_pos hng
            have htlNil : tileE = [] := List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0])
            rw [htlNil] at hInvE
            exact ⟨stE, sbE, hPtE, hWfE, hmE, rfl, rfl, rfl, hplE, hspE, hCnE, hPoolFinE, hInvE⟩

/-! ## 3. Tag Dispatch Helpers (`tags 13..14`, `11..14`, `9..14`, `6..14`, `2..14`, `1`) -/

private theorem replay_tags13to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV tagBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]),
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags13to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit tagBV
      (JevN, ())) mCur := by
  unfold replayTags13to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hTo => hTag15 J15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW
          tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJmc : (tagBV = 13#64 ∨ tagBV = 14#64) → J () mCur := by
            intro _
            apply hJ () mCur
            refine wp_join_group (ts := [])
              (fun () mA =>
                ∃ (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs),
                  L0C1PtEq stA st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
                  (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA ∧
                  stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧
                  sbA.poolBetaWs = sbE.poolBetaWs ∧
                  stA.tileCnt = 0#64 ∧ stA.curPos = stE1.curPos ∧
                  stA.poolLen.toNat ≤ st0.poolM.toNat ∧ stA.sp.toNat ≤ st0.maxDepth.toNat ∧
                  stA.leavesChecked.toNat ≤ evBV.toNat ∧
                  ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
                  PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs ∧
                  (stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true) ∧
                  L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                    st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                    tol (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                      stA.sp.toNat) [])
              (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA, hplA,
                hspA, hlcA, hCnA, hPFinA, hmdA, hInvA⟩ => by
                refine head_wp_call (vs :=
                  (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
                  (hMulticut _ mA _ X
                    ⟨ps, pb, P, lam0Ws, compWs, certWs, stA, sbA, R, hmA,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hRo, hVal, hlam0L,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
                      hclenEq, hclenHdr, hclen58, hcurA ▸ hcur1Le,
                      htolEq ▸ htolF, htolEq ▸ htolNN,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfA,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hM1,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMM,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hplA,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspA,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                      htc0, hmdA, by omega,
                      hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hCs,
                      hCnA, hPFinA,
                      ⟨hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hValid,
                        hlam0Fin,
                        by rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← htolEq]
                           exact hInvA⟩,
                      fun okM stM sbM mM hPtM hplM htcM hspM hPhiM hBetaM hWfM hmM hPostM => ?_⟩)
                have hPtMA := l0c1PtEq_trans hPtM hPtA
                have hWfM0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbM := by
                  rwa [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfM
                cases okM
                · sym => fsteps; tactic =>
                    exact hQ stM sbM mM hPtMA hWfM0 hmM
                obtain ⟨hcurM, hcurL, hCnM, hlcM, hmdM, hInvM, hScr14⟩ := hPostM rfl
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine ⟨stM, sbM, [], hPtMA, hWfM0, hmM,
                      ⟨hplM.trans hplA0, hPhiM.trans hPhiA0, hBetaM.trans hBetaA0⟩, by omega,
                      by rw [hcurA] at hcurM; omega, hcurL,
                      by rw [htcM]; simp; omega,
                      hplM ▸ hplA, hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspM, hCnM,
                      by rw [hplM, hPhiM, hBetaM]; exact hPFinA,
                      hmdM, htcM ▸ tileBufMatches_nil sbM, ?_, ?_⟩
                    · rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← htolEq] at hInvM
                      exact hInvM
                    · intro h14
                      have hTag14 : tagBV = 14#64 := of_decide_eq_true h14
                      have hPos14 : certWs.getD (stA.curPos.toNat - 1) 0#64 = 14#64 := by
                        rw [hcurA]; dsimp only [stE1]
                        rw [hcur1, Nat.add_sub_cancel, hTagEq, hTag14]
                      obtain ⟨hspPos, hCdb⟩ := hScr14 hPos14
                      rw [hPtM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hCdb
                      exact ⟨htcM, hspPos, hCdb⟩)
              (fun Jfl hJfl => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                    (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq
                      hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE
                      (by dsimp only [stE1]; omega) hCnE hMinDE hTileME hInvE _
                      fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                        hPostT => ?_)
                  cases okT
                  · sym => fsteps; tactic =>
                      exact hQ stT sbT mT hPtT hWfT hmT
                  obtain ⟨htc0, hlcE, hCnT, hmdT, hInvT⟩ := hPostT rfl
                  sym => fsteps; tactic =>
                    exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT,
                      hplT ▸ hplE, hspT ▸ hspE, by dsimp only [stE1] at hlcE; omega, hCnT,
                      by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hmdT, hInvT⟩
              · tactic =>
                  have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                    have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                    change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
                  have htlNil : tileE = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                  rw [htlNil] at hInvE
                  exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
                    by dsimp only [stE1]; rw [htc0] at hlcTc; simp at hlcTc; omega,
                    hCnE, hPoolFinE, hMinDE, hInvE⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · -- `tag == 15` (`OP_OBBT_TIGHTEN`): delegate to `hTag15W`!
              ftactic => fsplit_wp (hTag15W _ (fun _ hm => hm))
            · -- Unknown tag: `err_code = 8; return false;`
              tactic =>
                exact hQ { stE1 with cert := { stE1.cert with err_code := 8#64 } } sbE _ hPtE1
                  hWfE (replay_packSt stE1 sbE 8#64 stE1.sp stE1.tileCnt stE1.curPos
                    sbE.stackAssignBs
                    sbE.stackMmWs _ (by framecalc))

private theorem replay_tags11to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]),
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags11to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit lastScrValid
      tagBV (JevN, ())) mCur := by
  unfold replayTags11to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hTo => hTag15 J15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW
          tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJscr : (tagBV = 11#64 ∨ tagBV = 12#64) → J () mCur := by
            intro _
            apply hJ () mCur
            refine wp_join_group (ts := [])
              (fun () mG => mG = mCur ∧ (tagBV = 12#64 → lastScrValid = true))
              (fun _ () mG ⟨hmG, hRescr⟩ => by
                subst hmG
                refine wp_join_group (ts := [])
                  (fun () mA =>
                    ∃ (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs),
                      L0C1PtEq stA st0 ∧
                      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
                      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA ∧
                      stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧
                      sbA.poolBetaWs = sbE.poolBetaWs ∧
                      stA.tileCnt = 0#64 ∧ stA.curPos = stE1.curPos ∧
                      stA.poolLen.toNat ≤ st0.poolM.toNat ∧ stA.sp.toNat ≤ st0.maxDepth.toNat ∧
                      stA.leavesChecked.toNat ≤ evBV.toNat ∧
                      ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
                      PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs ∧
                      (stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true) ∧
                      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                        st0.poolM.toNat
                        (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                        tol (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                          stA.sp.toNat) [] ∧
                      (tagBV = 12#64 →
                        CachedDualBound P lam0
                          (decodeL0C1Node P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                            (stA.sp.toNat - 1))
                          (sbA.tileF64Ws.getD 0 0#64) sbA.cjWs))
                  (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA,
                    hplA, hspA, hlcA, hCnA, hPFinA, hmdA, hInvA, hCdb12⟩ => by
                    refine head_wp_call (vs :=
                      (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
                      (hScreen _ mA _ X
                        ⟨ps, pb, P, lam0Ws, compWs, certWs, stA, sbA, tol, R, hmA,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hRo, hVal, hlam0L,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
                          hclenEq, hclen58,
                          by rw [hcurA]; dsimp only [stE1]; rw [hcur1]; omega,
                          hcurA ▸ hcur1Le,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfA,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hM1,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMM,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hplA,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspA,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                          htc0, htolNN,
                          hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hCs,
                          hCnA, hPFinA,
                          ⟨hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hValid,
                            hlam0Fin,
                            by rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvA,
                            fun h12 _ => by
                              rw [hcurA] at h12; dsimp only [stE1] at h12
                              rw [hcur1, Nat.add_sub_cancel, hTagEq] at h12
                              rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                              exact hCdb12 h12⟩,
                          fun okC stC sbC mC hPtC hplC hspC htcC hlcC hmdC hPhiC hBetaC hWfC
                            hmC hPostC => ?_⟩)
                    have hPtCA := l0c1PtEq_trans hPtC hPtA
                    have hWfC0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbC := by
                      rwa [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfC
                    cases okC
                    · sym => fsteps; tactic =>
                        exact hQ stC sbC mC hPtCA hWfC0 hmC
                    obtain ⟨hspPosC, hcurM, hcurL, hCnC, hInvC, hCachedC⟩ := hPostC rfl
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        refine ⟨stC, sbC, [], hPtCA, hWfC0, hmC,
                          ⟨hplC.trans hplA0, hPhiC.trans hPhiA0, hBetaC.trans hBetaA0⟩, by omega,
                          by rw [hcurA] at hcurM; omega, hcurL,
                          by rw [hlcC, htcC]; simp; omega,
                          hplC ▸ hplA, hspC ▸ hspA, hCnC,
                          by rw [hplC, hPhiC, hBetaC]; exact hPFinA,
                          by rw [hlcC, hmdC]; exact hmdA,
                          htcC ▸ tileBufMatches_nil sbC, ?_, ?_⟩
                        · rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hInvC
                          exact hInvC
                        · intro _
                          rw [hPtC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hCachedC
                          exact ⟨htcC, hspPosC, hCachedC⟩)
                  (fun Jfl hJfl => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hTcGt : 0 < stE.tileCnt.toNat := by assumption
                      refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                        (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq
                          hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE
                          (by dsimp only [stE1]; omega) hCnE hMinDE hTileME hInvE _
                          fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                            hPostT => ?_)
                      cases okT
                      · sym => fsteps; tactic =>
                          exact hQ stT sbT mT hPtT hWfT hmT
                      obtain ⟨htc0, hlcE, hCnT, hmdT, hInvT⟩ := hPostT rfl
                      sym => fsteps; tactic =>
                        refine ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT,
                          hplT ▸ hplE, hspT ▸ hspE, by dsimp only [stE1] at hlcE; omega, hCnT,
                          by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hmdT, hInvT, fun h12 => ?_⟩
                        have h0 := (hLastScr (hRescr h12)).1
                        rw [h0] at hTcGt; simp at hTcGt
                  · tactic =>
                      have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                        have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                        change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
                      have htlNil : tileE = [] :=
                        List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                      rw [htlNil] at hInvE
                      exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
                        by dsimp only [stE1]; rw [htc0] at hlcTc; simp at hlcTc; omega,
                        hCnE, hPoolFinE, hMinDE, hInvE,
                        fun h12 => (hLastScr (hRescr h12)).2.2⟩)
              (fun Jg hJg => ?_)
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨rfl, fun _ => by assumption⟩
              · tactic =>
                  exact hQ { stE1 with cert := { stE1.cert with err_code := 8#64 } } sbE _
                    hPtE1 hWfE (replay_packSt stE1 sbE 8#64 stE1.sp stE1.tileCnt stE1.curPos
                      sbE.stackAssignBs sbE.stackMmWs _ (by framecalc))
              · tactic => exact ⟨rfl, fun h12 => absurd h12 (by assumption)⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · ftactic =>
                fsplit_wp (replay_tags13to14_wp hCheckTile hMulticut
                  hRo hDualRo hVal hlam0L hcompL hclenEq hclenHdr hclen58
                  htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hMinDE hTileME hInvE hmE1 hJtriv hTag15W hQ)

private theorem replay_tags9to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]),
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags9to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit lastScrValid
      tagBV (JevN, ())) mCur := by
  unfold replayTags9to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hTo => hTag15 J15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW
          tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJbuf : (tagBV = 9#64 ∨ tagBV = 10#64) → J () mCur := by
            intro hTagLf
            apply hJ () mCur
            refine head_wp_call
              (vs := (probPtr, certWPtr, clenW, tagBV, stPtr, ())) rfl
              (hBufLeaf _ _ _ X
                ⟨ps, pb, P, lam0, compId, certWs, stE1, sbE, tileE, tol, R, hmE1, hCertRo,
                  hTagLf, hVal, hclenEq, hclen58, hcur1Le,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                    hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hM1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMM,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hplE,
                  hPoolFinE, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTileME,
                  by rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvE,
                  fun okL stL sbL mL hPtL hplL hlcL hmdL hspL hPhiL hBetaL hCnHL hCnOL hSaL hSmL
                    hWfL hmL hPostL => ?_⟩)
            have hPtLE := l0c1PtEq_trans hPtL hPtE1
            have hWfL0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbL := by
              rwa [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfL
            cases okL
            · sym => fsteps; tactic => exact hQ stL sbL mL hPtLE hWfL0 hmL
            obtain ⟨hcurM, hcurL, htcInc, tileL, hTmL, hInvL⟩ := hPostL rfl
            rw [hPtL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hTmL
            rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hInvL
            have hmLU := replay_unpSt stL sbL mL hmL
            have hspL0 : stL.sp.toNat ≤ st0.maxDepth.toNat :=
              hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspL
            have hlcTcL : stL.leavesChecked.toNat + stL.tileCnt.toNat ≤ evBV.toNat + 1 := by
              rw [hlcL, htcInc]; dsimp only [stE1]; omega
            sym =>
              fsteps_nogrp; fstep; ftactic =>
                have hJfl : ∀ m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW tol R
                    stE.poolLen sbE.poolPHiWs sbE.poolBetaWs false (evBV.toNat + 1) m' →
                    J () m' := by
                  intro m' hInv'; apply hJ () m'; sym => fsteps_nogrp; tactic => exact hInv'
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `stL.tileCnt == 16`: flush tile via `l0c1_check_dual_tile`!
                    ftactic =>
                      refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                        (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN
                          hStrEq hKLe hM1 hMM hCs hValid hlam0Fin hPtLE hWfL0 hmL (hplL ▸ hplE)
                          (by omega) (by rw [hCnHL, hCnOL]; exact hCnE)
                          (by rw [hlcL, hmdL]; exact hMinDE) hTmL hInvL _
                          fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                            hPostT => ?_)
                      cases okT
                      · sym => fsteps; tactic =>
                          exact hQ stT sbT mT hPtT hWfT hmT
                      obtain ⟨htc0, hlcE, hCnT, hmdT, hInvT⟩ := hPostT rfl
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨stT, sbT, [], hPtT, hWfT, hmT,
                            ⟨hplT.trans hplL, hPhiT.trans hPhiL, hBetaT.trans hBetaL⟩, by omega,
                            by rw [hcurT]; omega, hcurT ▸ hcurL,
                            by rw [hlcE, htc0]; simp; omega,
                            hplT ▸ hplL ▸ hplE, hspT ▸ hspL0, hCnT,
                            by rw [hplT, hPhiT, hBetaT, hplL, hPhiL, hBetaL]; exact hPoolFinE,
                            hmdT, htc0 ▸ tileBufMatches_nil sbT, hInvT, fun h => nomatch h⟩
                  · -- `stL.tileCnt != 16`: keep buffered tile!
                    tactic =>
                      exact ⟨stL, sbL, tileL, hPtLE, hWfL0, hmL, ⟨hplL, hPhiL, hBetaL⟩, by omega,
                        by omega, hcurL, hlcTcL,
                        hplL ▸ hplE, hspL0, by rw [hCnHL, hCnOL]; exact hCnE,
                        by rw [hplL, hPhiL, hBetaL]; exact hPoolFinE,
                        by rw [hlcL, hmdL]; exact hMinDE, hTmL, hInvL, fun h => nomatch h⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · ftactic =>
                fsplit_wp (replay_tags11to14_wp hCheckTile hScreen hMulticut
                  hRo hDualRo hVal hlam0L hcompL hclenEq hclenHdr hclen58
                  htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hMinDE hTileME hInvE hLastScr hmE1 hJtriv hTag15W hQ)

private theorem replay_tags6to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]),
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags6to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit lastScrValid
      tagBV (JevN, ())) mCur := by
  unfold replayTags6to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hTo => hTag15 J15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW
          tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJic : (tagBV = 6#64 ∨ tagBV = 7#64 ∨ tagBV = 8#64) → J () mCur := by
            intro hTagIc
            apply hJ () mCur
            refine head_wp_call
              (vs := (probPtr, tagBV, stPtr, ())) rfl
              (hInfCol _ _ _ X
                ⟨ps, pb, P, lam0, compId, stE1, sbE, tileE, tol, R, hmE1, hTagIc, hVal,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                    hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                    hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMinEff,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTileME,
                  by rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvE,
                  fun okI stI sbI mI hPtI hplI htcI hcurI hlcI hmdI hspI hPhiI hBetaI hCnHI hCnOI
                    hSmI hTaI hThI hTfI hTuI hWfI hmI hPostI => ?_⟩)
            have hPtIE := l0c1PtEq_trans hPtI hPtE1
            have hWfI0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbI := by
              rwa [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfI
            cases okI
            · sym => fsteps; tactic => exact hQ stI sbI mI hPtIE hWfI0 hmI
            have hInvI := hPostI rfl
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨stI, sbI, tileE, hPtIE, hWfI0, hmI, ⟨hplI, hPhiI, hBetaI⟩, by omega,
                  by rw [hcurI]; exact hev1Cur, hcurI ▸ hcur1Le,
                  by rw [hlcI, htcI]; dsimp only [stE1]; omega,
                  hplI ▸ hplE, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspI,
                  by rw [hCnHI, hCnOI]; exact hCnE,
                  by rw [hplI, hPhiI, hBetaI]; exact hPoolFinE,
                  by rw [hlcI, hmdI]; exact hMinDE,
                  by rw [htcI]; unfold TileBufMatches at hTileME ⊢; rw [hTaI, hTfI,
                    hTuI]; exact hTileME, ?_, fun h => nomatch h⟩
                rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hInvI
                exact hInvI
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (Or.inl (by assumption))
            · tactic => exact Or.inr (Or.inr (by assumption))
            · ftactic =>
                fsplit_wp (replay_tags9to14_wp hCheckTile hScreen hMulticut hBufLeaf
                  hRo hDualRo hCertRo hVal hlam0L hcompL hclenEq hclenHdr hclen58
                  htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hMinDE hTileME hInvE hLastScr hmE1 hJtriv hTag15W hQ)

private theorem replay_tags2to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hStepRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]),
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags2to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
      lastScrValid tagBV (JevN, ())) mCur := by
  unfold replayTags2to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hTo => hTag15 J15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0 clenW
          tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `tag == 2` (`OP_BRANCH`): call `l0c1_step_branch`!
          ftactic =>
            refine head_wp_call (vs := (ps.p, compPtr, certWPtr, clenW, stPtr, ())) rfl
              (hBranch _ _ _ X
                ⟨P, lam0, compWs, certWs, stE1, sbE, tileE, tol, L0C1ProbMem probPtr ps pb ⋆ R,
                  by framecalc using hmE1,
                  fun mR hmR => by
                    have h := stepRo_lift (P := L0C1ProbMem probPtr ps pb) hmR
                      (hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStepRo)
                    exact h,
                  hPp, hVal.hp1, hpM, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
                  hclenEq, hclen58, hcur1Le,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                    hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspE,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTileME,
                  by rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvE,
                  fun okB stB sbB mB hPtB hplB htcB hlcB hmdB hspB hPhiB hBetaB hCnHB hCnOB
                    hTaB hThB hTfB hTuB hWfB hmB hPostB => ?_⟩)
            have hPtBE := l0c1PtEq_trans hPtB hPtE1
            have hWfB0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbB := by
              rwa [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfB
            have hmB' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stB sbB ⋆ R) mB := by
              framecalc using hmB
            cases okB
            · sym => fsteps; tactic => exact hQ stB sbB mB hPtBE hWfB0 hmB'
            obtain ⟨hcurM, hcurL, hInvB⟩ := hPostB rfl
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨stB, sbB, tileE, hPtBE, hWfB0, hmB', ⟨hplB, hPhiB, hBetaB⟩, by omega,
                  by omega, hcurL,
                  by rw [hlcB, htcB]; dsimp only [stE1]; omega,
                  hplB ▸ hplE, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspB,
                  by rw [hCnHB, hCnOB]; exact hCnE,
                  by rw [hplB, hPhiB, hBetaB]; exact hPoolFinE,
                  by rw [hlcB, hmdB]; exact hMinDE,
                  by rw [htcB]; unfold TileBufMatches at hTileME ⊢; rw [hTaB, hTfB,
                    hTuB]; exact hTileME, ?_, fun h => nomatch h⟩
                rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hInvB
                exact hInvB
        · -- `tag == 3..14 + else`: step `tag == 3 || 4 || 5` (`l0c1_step_sos1`), delegate 6..14!
          fstep; ftactic =>
            have hTag15W2 : ∀ (J15 : Cont [.bool]),
                (∀ m', J (false, ()) m' → J15 (false, ()) m') →
                wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ()))
                  mCur :=
              fun J15 hTo => hTag15W J15 (fun m' hm =>
                hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
            have hJtriv2 : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId st0
                clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
                b (evBV.toNat + 1) m' → J (b, ()) m' := by
              intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
            clear hJ hJtriv hTag15W
            have hJtriv := hJtriv2; clear hJtriv2
            sym =>
              fstep; ftactic =>
                have hJsos : (tagBV = 3#64 ∨ tagBV = 4#64 ∨ tagBV = 5#64) → J () mCur := by
                  intro hTagSos
                  apply hJ () mCur
                  refine head_wp_call
                    (vs := (ps.p, compPtr, certWPtr, clenW, tagBV, stPtr, ())) rfl
                    (hSos1 _ _ _ X
                      ⟨P, lam0, compWs, certWs, stE1, sbE, tileE, tol,
                        L0C1ProbMem probPtr ps pb ⋆ R,
                        by dsimp only [stE1]; framecalc using hmE1,
                        fun mR hmR => stepRo_lift (P := L0C1ProbMem probPtr ps pb) hmR
                          (hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStepRo),
                        hTagSos, hPp, hVal.hp1, hpM,
                          hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
                        hclenEq, hclen58, hcur1Le,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
                          hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfE,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspE,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTileME,
                        by rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                            hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInvE,
                        fun okS stS sbS mS hPtS hplS htcS hlcS hmdS hspS hPhiS hBetaS hCnHS hCnOS
                          hTaS hThS hTfS hTuS hWfS hmS hPostS => ?_⟩)
                  have hPtSE := l0c1PtEq_trans hPtS hPtE1
                  have hWfS0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbS := by
                    rwa [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfS
                  have hmS' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stS sbS ⋆ R) mS := by
                    framecalc using hmS
                  cases okS
                  · sym => fsteps; tactic => exact hQ stS sbS mS hPtSE hWfS0 hmS'
                  obtain ⟨hcurM, hcurL, hInvS⟩ := hPostS rfl
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ⟨stS, sbS, tileE, hPtSE, hWfS0, hmS', ⟨hplS, hPhiS, hBetaS⟩, by omega,
                        by omega, hcurL,
                        by rw [hlcS, htcS]; dsimp only [stE1]; omega,
                        hplS ▸ hplE, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspS,
                        by rw [hCnHS, hCnOS]; exact hCnE,
                        by rw [hplS, hPhiS, hBetaS]; exact hPoolFinE,
                        by rw [hlcS, hmdS]; exact hMinDE,
                        by rw [htcS]; unfold TileBufMatches at hTileME ⊢; rw [hTaS, hTfS,
                          hTuS]; exact hTileME, ?_, fun h => nomatch h⟩
                      rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hInvS
                      exact hInvS
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact Or.inl (by assumption)
                  · tactic => exact Or.inr (Or.inl (by assumption))
                  · tactic => exact Or.inr (Or.inr (by assumption))
                  · ftactic =>
                      fsplit_wp (replay_tags6to14_wp hCheckTile hScreen hMulticut hInfCol hBufLeaf
                        hRo hDualRo hCertRo hVal hlam0L hcompL hclenEq hclenHdr hclen58
                        htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hMinEff hValid hlam0Fin
                        hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                        hMinDE hTileME hInvE hLastScr hmE1 hJtriv hTag15W2 hQ)

private theorem replay_tag1_pool_ins_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    {probPtr clenW stPtr tolBit evBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 stE stA stS : BwenL0C1StateStruct} {sbA sbS : L0C1Bufs}
    {R : Mem 64 → Prop} {mS : Mem 64}
    {JevN : Cont [.bool]}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hFlA : stA.flags = st0.flags) (hKA : stA.cardK = st0.cardK)
    (hDmA : stA.deltaMin = st0.deltaMin)
    (hPtSA : L0C1PtEq stS st0)
    (hWfS0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbS)
    (hmS : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stS sbS ⋆ R) mS)
    (htc0 : stA.tileCnt = 0#64) (hcurA : stA.curPos = (
      { stE with curPos := stE.curPos + 1#64 } : BwenL0C1StateStruct).curPos)
    (hplA : stA.poolLen.toNat ≤ st0.poolM.toNat) (hspA : stA.sp.toNat ≤ st0.maxDepth.toNat)
    (hlcA : stA.leavesChecked.toNat ≤ evBV.toNat)
    (hCnA : ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs)
    (hPFinA : PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs)
    (hmdA : stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) [])
    (hplS : stS.poolLen = stA.poolLen) (hspS : stS.sp = stA.sp)
    (htcS : stS.tileCnt = stA.tileCnt) (hlcS : stS.leavesChecked = stA.leavesChecked)
    (hmdS : stS.minDLo = stA.minDLo)
    (hPhiS : sbS.poolPHiWs = sbA.poolPHiWs) (hBetaS : sbS.poolBetaWs = sbA.poolBetaWs)
    (hCnHS : sbS.colNormHiWs = sbA.colNormHiWs) (hCnOS : sbS.colNormOkBs = sbA.colNormOkBs)
    (hSaS : sbS.stackAssignBs = sbA.stackAssignBs) (hSmS : sbS.stackMmWs = sbA.stackMmWs)
    (hcurMono : stA.curPos.toNat ≤ stS.curPos.toNat)
    (hcurSL : stS.curPos.toNat ≤ clenW.toNat)
    (hpHiF : f64IsFinite stS.cert.P_hi = true)
    (htbFin : ∀ j : Fin P.p, f64IsFinite (sbS.tmpBetaWs.getD j.val 0#64) = true)
    (hFeas : L0C1Feas P stA.flags stA.cardK.toNat (f64ValRat stA.deltaMin)
      (fun k => if l0c1HasCompDist stA.flags then (compWs.getD k.val 0#64).toNat else 0)
      (fun j => f64ValRat (sbS.tmpBetaWs.getD j.val 0#64)))
    (hObjLe : unifiedL0Obj P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun j => f64ValRat (sbS.tmpBetaWs.getD j.val 0#64)) ≤ f64ValRat stS.cert.P_hi)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      b (evBV.toNat + 1) m' → JevN (b, ()) m') :
    wp Γ Q X (replayTag1PoolInsSub stPtr ps.p (JevN, ())) mS := by
  unfold replayTag1PoolInsSub
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  have hmSU := replay_unpSt stS sbS mS hmS
  have hpoolMSA : stS.poolM = st0.poolM := hPtSA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmSU
      let Rins : Mem 64 → Prop :=
        L0C1ProbMem probPtr ps pb ⋆
        array64 stS.pWork2n sbS.w2nWs ⋆ array64 stS.pColNormHi sbS.colNormHiWs ⋆
        array (t := i8) stS.pColNormOk sbS.colNormOkBs ⋆
        array (t := i8) stS.pStackAssign sbS.stackAssignBs ⋆ array64 stS.pStackMm sbS.stackMmWs ⋆
        array (t := i8) stS.pTileAssign sbS.tileAssignBs ⋆ array64 stS.pTileTheta sbS.tileThetaWs ⋆
        array64 stS.pTileF64 sbS.tileF64Ws ⋆ array64 stS.pTileU64 sbS.tileU64Ws ⋆
        array64 stS.pTileClG sbS.tileClGWs ⋆ array64 stS.pTileMpMax sbS.tileMpMaxWs ⋆
        array64 stS.pTileMpCnt sbS.tileMpCntWs ⋆ array64 stS.pCjBuf sbS.cjWs ⋆ R
      have hmSIns : (BwenL0C1StateMem stPtr stS ⋆ array64 stS.pPoolPHi sbS.poolPHiWs ⋆
          array64 stS.pPoolBeta sbS.poolBetaWs ⋆ array64 stS.pTmpBeta sbS.tmpBetaWs ⋆ Rins) mS := by
        unfold L0C1StateMem at hmS; dsimp only [Rins]; framecalc using hmS
      have htbL : sbS.tmpBetaWs.length = ps.p.toNat := by
        rw [hPp]; exact hWfS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have htbFin' : ∀ j : Fin ps.p.toNat, f64IsFinite (sbS.tmpBetaWs.getD j.val 0#64) = true :=
        fun j => htbFin ⟨j.val, hPp ▸ j.isLt⟩
      refine head_wp_call
        (vs := (stPtr, stS.pTmpBeta, stS.cert.P_hi, ps.p, stS.poolM, ())) rfl
        (hPoolIns (stPtr, stS.pTmpBeta, stS.cert.P_hi, ps.p, stS.poolM, ()) mS _ X
          ⟨stS, sbS.poolPHiWs, sbS.poolBetaWs, sbS.tmpBetaWs, Rins, hmSIns,
            by rw [hPp]; exact hVal.hp1, by rw [hPp]; exact hpM,
            by rw [hpoolMSA]; exact hM1, by rw [hpoolMSA]; exact hMM,
            rfl, by rw [hpoolMSA, hplS]; exact hplA,
            by rw [hpoolMSA]; exact hWfS0.1, by rw [hpoolMSA, hPp]; exact hWfS0.2.1,
            htbL, hpHiF, htbFin',
            by rw [hPp, hplS, hPhiS, hBetaS]; exact hPFinA,
            by
              have hlenE : (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat).len =
                stA.poolLen.toNat := by
                simp [decodePool, TopMPool.len]
              rw [hPp, hplS, hPhiS, hBetaS]
              exact fun a b ha hb hne => hInvA.1.2.2.1 a b (by omega) (by omega) hne,
            by
              have hlenE : (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat).len =
                stA.poolLen.toNat := by
                simp [decodePool, TopMPool.len]
              have hpHiAt : ∀ k < stA.poolLen.toNat,
                  (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat).pHi k =
                    f64ValRat (sbA.poolPHiWs.getD k 0#64) := by
                intro k hk
                simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD, hk, decodePoolEntry]
              rw [hplS, hPhiS]
              intro a b hab hb
              have h := hInvA.1.2.2.2 a b hab (by omega)
              rwa [hpHiAt a (by omega), hpHiAt b hb] at h,
            fun retLen pHi' pBeta' mP hpHiL hpBetaL hmP hretLe hPFin' hStep => ?_⟩)
      sym =>
        fsteps_nogrp
        tactic =>
          let stP : BwenL0C1StateStruct := { stS with poolLen := retLen }
          let sbP : L0C1Bufs := { sbS with poolPHiWs := pHi', poolBetaWs := pBeta' }
          have hPtP : L0C1PtEq stP st0 := hPtSA
          have hWfP : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbP :=
            ⟨by rwa [hpoolMSA] at hpHiL,
             by rwa [hpoolMSA, hPp] at hpBetaL,
             hWfS0.2.2.1, hWfS0.2.2.2.1, hWfS0.2.2.2.2.1, hWfS0.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          rw [hPp, hpoolMSA, hplS, hPhiS, hBetaS] at hStep
          refine ⟨stP, sbP, [], hPtP, hWfP,
            by unfold L0C1StateMem; dsimp only [stP, sbP, Rins] at hmP ⊢; framecalc using hmP,
            fun hfull hMpos => obbt_poolInsert_top_mono hInvA.1.2.2.2 hStep hfull hMpos,
            by omega,
            (by
              dsimp only [stP]; rw [hcurA] at hcurMono; dsimp only at hcurMono
              rw [hcur1] at hcurMono; omega), hcurSL,
            by dsimp only [stP]; rw [hlcS, htcS, htc0]; simp; omega,
            by dsimp only [stP]; rwa [hpoolMSA] at hretLe,
            by dsimp only [stP]; rw [hspS]; exact hspA,
            by dsimp only [sbP]; rw [hCnHS, hCnOS]; exact hCnA,
            by dsimp only [stP, sbP]; rwa [hPp] at hPFin',
            by dsimp only [stP]; rw [hlcS, hmdS]; exact hmdA,
            by dsimp only [stP]; rw [htcS, htc0]; exact tileBufMatches_nil sbP,
            ?_, fun h => nomatch h⟩
          dsimp only [stP, sbP]; rw [hspS, hSaS, hSmS]
          rw [hFlA, hKA, hDmA] at hFeas
          exact l0c1_poolInv_pool_insert
            (e := ⟨fun j => f64ValRat (sbS.tmpBetaWs.getD j.val 0#64), f64ValRat stS.cert.P_hi⟩)
            hM1 hInvA hFeas hObjLe hStep

private theorem replay_tag1_post_flush_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE stA : BwenL0C1StateStruct} {sbA : L0C1Bufs}
    {R : Mem 64 → Prop} {mA : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < clenW.toNat) (hcur1 : (stE.curPos + 1#64).toNat =
      stE.curPos.toNat + 1)
    (hPtA : L0C1PtEq stA st0)
    (hWfA : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA)
    (hmA : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA)
    (htc0 : stA.tileCnt = 0#64) (hcurA : stA.curPos = (
      { stE with curPos := stE.curPos + 1#64 } : BwenL0C1StateStruct).curPos)
    (hplA : stA.poolLen.toNat ≤ st0.poolM.toNat) (hspA : stA.sp.toNat ≤ st0.maxDepth.toNat)
    (hlcA : stA.leavesChecked.toNat ≤ evBV.toNat)
    (hCnA : ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs)
    (hPFinA : PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs)
    (hmdA : stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) [])
    (hJevN : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTag1PostFlushSub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p (JevN,
      ())) mA := by
  unfold replayTag1PostFlushSub
  have hcur1Le : ({ stE with curPos := stE.curPos + 1#64 } : BwenL0C1StateStruct).curPos.toNat ≤
    clenW.toNat := by
    dsimp only; rw [hcur1]; omega
  have hFlA : stA.flags = st0.flags := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKA : stA.cardK = st0.cardK := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMA : stA.poolM = st0.poolM := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMdA : stA.maxDepth = st0.maxDepth := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDmA : stA.deltaMin = st0.deltaMin := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNcA : stA.nCoeffHi = st0.nCoeffHi := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEtA : stA.etaN = st0.etaN := hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
    (hSparse _ mA _ X
      ⟨ps, pb, P, lam0Ws, compWs, certWs, stA, sbA, R, hmA,
        hFlA ▸ hRo, hVal, hlam0L, hFlA ▸ hcompL,
        hclenEq, hclen58, hcurA ▸ hcur1Le,
        hMA ▸ hMdA ▸ hWfA, hKA ▸ hKLe, hMA ▸ hM1, hMA ▸ hMM,
        hNcA ▸ hEtA ▸ hCs, hFlA ▸ hDmA ▸ hMinEff, hLam0Ok,
        fun okS stS sbS mS hPtS hplS hspS htcS hlcS hmdS hPhiS hBetaS hCnHS hCnOS
          hSaS hSmS _ _ _ _ _ _ _ _ hWfS hmS hPostS => ?_⟩)
  have hPtSA := l0c1PtEq_trans hPtS hPtA
  have hWfS0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbS := by
    rwa [hMA, hMdA] at hWfS
  cases okS
  · sym => fsteps; tactic => exact hQ stS sbS mS hPtSA hWfS0 hmS
  obtain ⟨hcurMono, hcurSL, hpHiF, htbFin, hFeas, hObjLe⟩ := hPostS rfl
  sym =>
    fstep; ftactic =>
      fsplit_wp (replay_tag1_pool_ins_wp (X := X) hPoolIns hVal hPp hpM hM1 hMM hevLt hevCur hcur1
        hFlA hKA hDmA hPtSA hWfS0 hmS htc0 hcurA hplA hspA hlcA hCnA hPFinA hmdA hInvA
        hplS hspS htcS hlcS hmdS hPhiS hBetaS hCnHS hCnOS hSaS hSmS
        hcurMono hcurSL hpHiF htbFin hFeas hObjLe hJevN)

private theorem replay_tag1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hcurLt : stE.curPos.toNat < clenW.toNat)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R
      (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTag1Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit (JevN,
      ())) mCur := by
  unfold replayTag1Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  refine wp_join_group (ts := [])
    (fun () mA =>
      ∃ (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs),
        L0C1PtEq stA st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA ∧
        stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧
        sbA.poolBetaWs = sbE.poolBetaWs ∧
        stA.tileCnt = 0#64 ∧ stA.curPos = stE1.curPos ∧
        stA.poolLen.toNat ≤ st0.poolM.toNat ∧ stA.sp.toNat ≤ st0.maxDepth.toNat ∧
        stA.leavesChecked.toNat ≤ evBV.toNat ∧
        ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
        PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs ∧
        (stA.leavesChecked.toNat > 0 → f64IsFinite stA.minDLo = true) ∧
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
          tol (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat)
            [])
    (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA, hplA, hspA, hlcA,
      hCnA, hPFinA, hmdA, hInvA⟩ => by
      fsplit_wp (replay_tag1_post_flush_wp hSparse hPoolIns hRo hVal hPp hpM hlam0L hcompL
        hclenEq hclen58 hKLe hM1 hMM hCs hMinEff hLam0Ok hevLt hevCur hcurLt hcur1
        hPtA hWfA hmA htc0 hcurA hplA hspA hlcA hCnA hPFinA hmdA hInvA
        (fun b m' h => hJevN b m' (by rwa [hplA0, hPhiA0, hBetaA0] at h)) hQ))
    (fun Jfl hJfl => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
          (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq hKLe hM1 hMM
            hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE (by dsimp only [stE1]; omega) hCnE hMinDE
            hTileME hInvE _ fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
              hPostT => ?_)
        cases okT
        · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
        obtain ⟨htc0, hlcE, hCnT, hmdT, hInvT⟩ := hPostT rfl
        sym => fsteps; tactic =>
          exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT, hplT ▸ hplE,
            hspT ▸ hspE, by dsimp only [stE1] at hlcE; omega, hCnT,
            by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hmdT, hInvT⟩
    · tactic =>
        have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
          have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
          change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
        have htlNil : tileE = [] := List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
        rw [htlNil] at hInvE
        exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
          by dsimp only [stE1]; rw [htc0] at hlcTc; simp at hlcTc; omega,
          hCnE, hPoolFinE, hMinDE, hInvE⟩

private theorem replay_tag15_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hStepObbt : Γ.Has "l0c1_step_obbt" l0c1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb0 pbE : L0C1ProbBufs} {P0 : UnifiedProb}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P0.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {J15 : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧ pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
      pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = P0.p ∧
      (l0c1HasObbt st0.flags = false → pbE.hiWs = pb0.hiWs))
    (hValE : ValidatedL0C1Prob ps pbE (unifiedProbWithHi P0 hiE hboxE))
    (hRefE : ObbtBoxRefines P0 (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit) hiE)
    (hObbtHyp : l0c1HasObbt st0.flags = true →
      ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P0.p) ∧
      (∀ j : Fin P0.p, P0.lo j = some 0) ∧ (∀ (i : Fin P0.n) (j : Fin P0.p), 0 ≤ P0.X i j))
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : CsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hValidE : L0C1ValidProb (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hmE1 : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJ15 : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat tolBit) R false (evBV.toNat + 1) m' → J15 (false, ()) m')
    (hQFail : ∀ (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs → pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
      pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
      L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur := by
  unfold replayTag15Sub
  let lam0 : RVec P0.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P0.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let PEff := unifiedProbWithHi P0 hiE hboxE
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := by dsimp only [stE1]; rw [hcur1]; omega
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
    (hStepObbt _ mCur _ X
      ⟨ps, pbE, PEff, lam0Ws, compWs, certWs, stE1, sbE, R, hmE1,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hRo, hValE, hlam0L,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hcompL,
        hclenEq, hclen58, hcur1Le,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
          hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hWfE,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hStrEq,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hKLe,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hM1,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMM,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hplE,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hspE,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmd1,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hmdLe,
        hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
          hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hCs,
        hCnE, hPoolFinE,
        fun hob => by
          rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hob
          rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hObbtHyp hob,
        ⟨hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
          hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hValidE, hlam0Fin⟩,
        fun okO pbO stO sbO mO hPtO hplO hspO htcO hlcO hmdO
          hxO hyO hlpO hlnO hrhoO hloO hhiOL hNoObbtO hPhiO hBetaO hSaO hSmO hWfO hmO hPostO => ?_⟩)
  have hPtOE := l0c1PtEq_trans hPtO hPtE1
  have hWfO0 : L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbO := by
    rwa [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hWfO
  have hPbOEq : pbO.xWs = pb0.xWs ∧ pbO.yWs = pb0.yWs ∧ pbO.lpWs = pb0.lpWs ∧
      pbO.lnWs = pb0.lnWs ∧ pbO.rhoWs = pb0.rhoWs ∧ pbO.loWs = pb0.loWs ∧
      pbO.hiWs.length = P0.p ∧ (l0c1HasObbt st0.flags = false → pbO.hiWs = pb0.hiWs) :=
    ⟨hxO.trans hPbEq.1, hyO.trans hPbEq.2.1, hlpO.trans hPbEq.2.2.1, hlnO.trans hPbEq.2.2.2.1,
     hrhoO.trans hPbEq.2.2.2.2.1, hloO.trans hPbEq.2.2.2.2.2.1, hhiOL,
     fun hno => (hNoObbtO (by rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hno)).trans
       (hPbEq.2.2.2.2.2.2.2 hno)⟩
  cases okO
  · sym => fsteps; tactic =>
      exact hQFail pbO stO sbO mO hPtOE hPbOEq.1 hPbOEq.2.1 hPbOEq.2.2.1 hPbOEq.2.2.2.1
        hPbOEq.2.2.2.2.1 hPbOEq.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.2 hWfO0 hmO
  obtain ⟨_, hsp1, htc0, hlc0, hplM, hsa0, hsm0, hcurMono, hcurL, hCnO,
    hi', hbox', hValO, hhiLe', hSoundO⟩ := hPostO rfl
  have hsp1N : stE.sp.toNat = 1 := by change stE.sp = 1#64 at hsp1; rw [hsp1]; rfl
  have htc0N : stE.tileCnt.toNat = 0 := by change stE.tileCnt = 0#64 at htc0; rw [htc0]; rfl
  have hplMN : stE.poolLen.toNat = st0.poolM.toNat := by
    change stE.poolLen = stE.poolM at hplM
    rw [hplM, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htlNil : tileE = [] := List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0N])
  have hStRoot : decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs
      stE.sp.toNat = [l0c1RootNode P0.p] := by
    rw [hsp1N]
    change [decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs 0] =
      [l0c1RootNode P0.p]
    congr 1; unfold decodeL0C1Node l0c1RootNode
    have h1 : (fun j : Fin P0.p => sbE.stackAssignBs.getD (0 * st0.stride.toNat + j.val) 0#8) =
        fun _ => 0#8 := funext fun j => by simpa using hsa0 j
    rw [h1, hsm0]
  rw [hStRoot, htlNil] at hInvE
  have hfull : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).len =
      st0.poolM.toNat := by simp [decodePool, TopMPool.len, hplMN]
  have hpCutEq : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).pHi
      (st0.poolM.toNat - 1) = f64ValRat (sbE.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
    simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD, hplMN, show st0.poolM.toNat - 1 <
      st0.poolM.toNat by omega, decodePoolEntry]
  have hSoundE : ∀ β : RVec P0.p,
      L0C1Feas PEff st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
      unifiedL0Obj P0 lam0 β ≤
        (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).pHi
          (st0.poolM.toNat - 1) →
      ∀ j : Fin P0.p, hiSat (hi' j) (β j) := by
    intro β hF hO
    rw [hpCutEq] at hO
    rw [hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hSoundO
    exact hSoundO β hF hO
  have hRefO := obbtBoxRefines_step htolNN hRefE hfull hM1 hhiLe' hSoundE
  have hInvO := obbt_poolInv_tighten_root (hbox2 := hbox') hInvE hfull hM1 hSoundE
  sym =>
    fsteps_nogrp
    tactic =>
      refine ⟨hi', hbox', pbO, stO, sbO, [], hPbOEq.1, hPbOEq.2.1, hPbOEq.2.2.1,
        hPbOEq.2.2.2.1, hPbOEq.2.2.2.2.1, hPbOEq.2.2.2.2.2.1, hPbOEq.2.2.2.2.2.2.1,
        hPbOEq.2.2.2.2.2.2.2, hValO, by rw [hplO, hPhiO, hBetaO]; exact hRefO, hPtOE, hWfO0,
        hmO, by omega, by dsimp only [stE1] at hcurMono; omega, hcurL,
        by rw [hlcO, htcO]; dsimp only [stE1]; omega,
        hplO ▸ hplE, hspO ▸ hspE, hCnO, by rw [hplO, hPhiO, hBetaO]; exact hPoolFinE,
        by rw [hlcO, hmdO]; exact hMinDE, by rw [htcO]; exact htc0 ▸ tileBufMatches_nil sbO,
        by rw [hplO, hPhiO, hBetaO, hspO, hSaO, hSmO]; change _ at hStRoot; rw [hStRoot]
           exact hInvO,
        fun h => nomatch h⟩

/-! ## 4. Loop Body & Top-Level `l0c1_replay_stream_wp` (Function 18) -/

private theorem replay_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hStepObbt : Γ.Has "l0c1_step_obbt" l0c1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr tolBit evBV : BitVec 64}
    {lastScrValid : Bool}
    {ps : BwenL0C1ProbStruct} {pb0 pbE : L0C1ProbBufs} {P0 : UnifiedProb}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P0.p)} {R : Mem 64 → Prop} {mE : Mem 64}
    {Jev : Cont [.bool, i64]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hStepRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hPbEq : pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧ pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
      pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = P0.p ∧
      (l0c1HasObbt st0.flags = false → pbE.hiWs = pb0.hiWs))
    (hVal : ValidatedL0C1Prob ps pbE (unifiedProbWithHi P0 hiE hboxE))
    (hRefE : ObbtBoxRefines P0 (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit) hiE)
    (hObbtHyp : l0c1HasObbt st0.flags = true →
      ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P0.p) ∧
      (∀ j : Fin P0.p, P0.lo j = some 0) ∧ (∀ (i : Fin P0.n) (j : Fin P0.p), 0 ≤ P0.X i j))
    (hPp : ps.p.toNat = P0.p) (hpM : P0.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : CsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hMinEff : l0c1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValid : L0C1ValidProb (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hLam0Ok : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hmE : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE)
    (hevDone : ¬ st0.nEvents.toNat ≤ evBV.toNat)
    (_hevLe : evBV.toNat ≤ st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hMinDE : stE.leavesChecked.toNat > 0 → f64IsFinite stE.minDLo = true)
    (hTileME : TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE)
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound (unifiedProbWithHi P0 hiE hboxE) (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (ihev : ∀ (ys : Bool × BitVec 64 × PUnit) (m' : Mem 64),
      st0.nEvents.toNat - ys.2.1.toNat < st0.nEvents.toNat - evBV.toNat →
      ReplayEvInv probPtr stPtr ps pb0 P0 (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0 clenW (f64ValRat tolBit) R ys.1 ys.2.1.toNat m' →
      Jev ys m')
    (hQFail : ∀ (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs → pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
      pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
      L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (replayBodySub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit (Jev,
      ()) lastScrValid evBV) mE := by
  unfold replayBodySub
  let PEff := unifiedProbWithHi P0 hiE hboxE
  let lam0 : RVec P0.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P0.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  have hQEff : ReplayFailQ probPtr stPtr ps pbE PEff st0 R Q :=
    fun st' sb' m' hPt' hWf' hm' =>
      hQFail pbE st' sb' m' hPt' hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1
        hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hWf' hm'
  have hmEU := replay_unpSt stE sbE mE hmE
  have hevLt : evBV.toNat < st0.nEvents.toNat := by omega
  have hRoE := certRo_lift (P := L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE) hmE hRo
  obtain ⟨_, _, ⟨RwE, hRwE⟩⟩ := hRoE
  by_cases hCurGe : clenW.toNat ≤ stE.curPos.toNat
  · sym => fsteps; tactic =>
      exact hQFail pbE { stE with cert := { stE.cert with err_code := 8#64 } } sbE _ hPtE
        hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hWfE
        (replay_packSt stE sbE 8#64 stE.sp stE.tileCnt stE.curPos sbE.stackAssignBs sbE.stackMmWs _
          (by framecalc))
  have hcurLt : stE.curPos.toNat < certWs.length := by omega
  have hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1 :=
    bv64_add1_toNat stE.curPos (by omega)
  have hev1 : (evBV + 1).toNat = evBV.toNat + 1 := bv64_add1_toNat evBV (by omega)
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hTagEq : certWs.getD stE.curPos.toNat 0#64 = certWs[stE.curPos.toNat]'hcurLt :=
    (getElem_eq_getD certWs 0#64 hcurLt rfl).symm
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      have hJevFull : ∀ (b : Bool) m', ReplayEvInv probPtr stPtr ps pb0 P0 lam0 compId st0 clenW
          tol R b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' hInv'
        apply hJ (b, ()) m'
        sym =>
          fsteps_nogrp
          · tactic => rw [hev1]; omega
          · tactic => rw [hev1]; exact hInv'
      have hJevSame : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pbE PEff lam0 compId st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
        intro b m' ⟨st', sb', tl', h1, h2, h3, ⟨hplS, hPhiS, hBetaS⟩, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15⟩
        exact hJevFull b m' ⟨hiE, hboxE, pbE, st', sb', tl', hPbEq.1, hPbEq.2.1, hPbEq.2.2.1,
          hPbEq.2.2.2.1, hPbEq.2.2.2.2.1, hPbEq.2.2.2.2.2.1, hPbEq.2.2.2.2.2.2.1,
          hPbEq.2.2.2.2.2.2.2, hVal, by rw [hplS, hPhiS, hBetaS]; exact hRefE,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      have hJevMono : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pbE PEff lam0 compId st0
          clenW tol R (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
          b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' ⟨st', sb', tl', h1, h2, h3, hMono, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15⟩
        exact hJevFull b m' ⟨hiE, hboxE, pbE, st', sb', tl', hPbEq.1, hPbEq.2.1, hPbEq.2.2.1,
          hPbEq.2.2.2.1, hPbEq.2.2.2.2.1, hPbEq.2.2.2.2.2.1, hPbEq.2.2.2.2.2.2.1,
          hPbEq.2.2.2.2.2.2.2, hVal, obbtBoxRefines_pool_mono hRefE hMono,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      clear hJ
      refine wp_with_mem fun mCur hmCur => ?_
      have hmE1 : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE1 sbE ⋆ R) mCur :=
        replay_packSt stE sbE stE.cert.err_code stE.sp stE.tileCnt (stE.curPos + 1#64)
          sbE.stackAssignBs sbE.stackMmWs mCur (by rw [hmCur]; framecalc)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcurLtW : stE.curPos.toNat < clenW.toNat := by rw [hclenEq]; exact hcurLt
            fsplit_wp (replay_tag1_wp hSparse hPoolIns hCheckTile hRo hDualRo hVal hPp hpM
              hlam0L hcompL hclenEq hclen58 htolF htolNN hStrEq hKLe hM1 hMM hCs hMinEff
              hValid hlam0Fin hLam0Ok hPtE hWfE hevLt hevCur hlcTc hplE hspE hCnE
              hPoolFinE hMinDE hTileME hInvE hcurLtW hcur1 hmE1 hJevMono hQEff)
        · ftactic =>
            fsplit_wp (replay_tags2to14_wp hCheckTile hScreen hMulticut hBranch hSos1 hInfCol
              hBufLeaf hRo hDualRo hStepRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq hclenHdr
              hclen58 htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hMinEff hValid hlam0Fin
              hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
              hMinDE hTileME hInvE hLastScr hmE1 hJevSame
              (fun J15 hTo => replay_tag15_wp hStepObbt hRo hPbEq hVal hRefE hObbtHyp hlam0L
                hcompL hclenEq hclen58 htolNN hStrEq hKLe hM1 hMM hmd1 hmdLe hCs hValid hlam0Fin
                hPtE hWfE hevLt hevCur hcurLt hcur1 hlcTc hplE hspE hCnE hPoolFinE hMinDE hTileME
                hInvE hmE1 (fun m' h => hTo m' (hJevFull false m' h)) hQFail) hQEff)

public section

theorem l0c1_replay_stream_wp (Γ : Env)
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hStepObbt : Γ.Has "l0c1_step_obbt" l0c1StepObbtSpec) :
    ∀ xs m Q X, l0c1ReplayStreamSpec xs m Q X →
      Func.wp Γ l0c1_replay_stream_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclenHdr, hclen58, hcurLe, htolF, htolNN, hsbWf, hStrEq, hKLe, hM1, hMM,
     hmd1, hmdLe, hpl0, hlc0, hCs, hCn0, hObbtHyp, hMinEff, ⟨hValid, hlam0Fin⟩, hQ⟩
  unfold Func.wp l0c1_replay_stream_body
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tolBit := certWs.getD 2 0#64
  let tol : Rat := f64ValRat tolBit
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R := certRo_to_dualRo hRo
  have hStepRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R := certRo_to_stepRo hRo
  have hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR := fun mR h => (hRo mR h).2.2
  have hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
    0 ≤ f64ValRat (lam0Ws.getD j.val 0#64) :=
    fun j => ⟨hlam0Fin j, (hValid.2.2.2.1 j).2.2⟩
  -- Initial `cert_w[2]` load + root node init loop (`j < p`: `stack_assign[j] = 0`)
  have hRoInit := certRo_lift (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0) hm hRo
  obtain ⟨_, _, ⟨Rw0, hRw0⟩⟩ := hRoInit
  have h2lt : 2 < certWs.length := by unfold l0c1HdrWords at hclenHdr; omega
  have hmU0 := replay_unpSt st0 sb0 mem hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) m1 =>
          ∃ sa1 : List (BitVec 8),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆
              repStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt st0.curPos ⋆
              array (t := i8) st0.pStackAssign sa1 ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
              repBufShield ps pb st0 sb0 ⋆ R) m1 ∧
            sa1.length = st0.maxDepth.toNat * bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            ∀ k : Fin P.p, k.val < jBV.toNat → sa1.getD k.val 0#8 = 0#8)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J0 hJ0 => by
          sym => fsteps; tactic => exact ⟨sb0.stackAssignBs, hmU0, hsbWf.2.2.2.2.2.1, by omega,
            fun _ h => by omega⟩)
        (fun J0 (jBV, ()) m1 ⟨sa1, hm1, hsa1L, hjLe, hInit0⟩ ih0 => ?_)
      have hLenGeP : P.p ≤ sa1.length := by
        rw [hsa1L]; have := Nat.mul_le_mul hmd1 hStrGe; omega
      sym =>
        fsteps_nogrp
        · tactic =>
            have hjLt : jBV.toNat < P.p := by omega
            have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
            rw [hj1]; omega
        · tactic =>
            have hjLt : jBV.toNat < P.p := by omega
            have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
            refine ⟨sa1.set jBV.toNat 0#8, by framecalc, by simp [hsa1L], by rw [hj1]; omega,
              fun k hk => ?_⟩
            rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ (by omega)]
            by_cases hkj : k.val = jBV.toNat
            · simp [hkj]
            · simp [hkj]; exact hInit0 k (by omega)
        · -- Exit init loop: `stack_mm[0] = 0; sp = 1; tile_cnt = 0; last_scr_valid = false;`
          ftactic =>
            let mm1 := sb0.stackMmWs.set 0 0#64
            let st1 : BwenL0C1StateStruct := { st0 with sp := 1#64, tileCnt := 0#64 }
            let sb1 : L0C1Bufs := { sb0 with stackAssignBs := sa1, stackMmWs := mm1 }
            have hMmPos : 0 < sb0.stackMmWs.length := by rw [hsbWf.2.2.2.2.2.2.1]; omega
            have hsb1Wf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 :=
              ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
               hsa1L, by simp only [sb1, mm1, List.length_set, hsbWf.2.2.2.2.2.2.1],
               hsbWf.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv (ts := [.bool, i64])
                  (fun (lastScrValid, evBV, ()) mE =>
                    ReplayEvInv probPtr stPtr ps pb P lam0 compId st0 clenW tol R lastScrValid
                      evBV.toNat mE)
                  (fun (_, evBV, ()) _ => st0.nEvents.toNat - evBV.toNat)
                  (fun Jev hJev => by
                    sym => fsteps; tactic =>
                      refine ⟨P.hi, P.hbox, pb, st1, sb1, [], rfl, rfl, rfl, rfl, rfl, rfl,
                        hVal.hhiL, fun _ => rfl, hVal, obbtBoxRefines_init hValid, hPtSelf, hsb1Wf,
                        replay_packSt st0 sb0 st0.cert.err_code 1#64 0#64 st0.curPos sa1 mm1 _
                          (by dsimp only [mm1]; framecalc),
                        by omega, by omega, hcurLe, by dsimp only [st1]; rw [hlc0]; simp,
                        by dsimp only [st1]; rw [hpl0]; simp, by dsimp only [st1]; exact hmd1,
                        hCn0, fun a ha => by dsimp only [st1] at ha; rw [hpl0] at ha; simp at ha,
                        fun h => by dsimp only [st1] at h; rw [hlc0] at h; simp at h,
                        tileBufMatches_nil sb1, ?_, fun h => nomatch h⟩
                      have hSt1 : decodeL0C1Stack P.p st0.stride.toNat sa1 mm1 1 =
                        [l0c1RootNode P.p] := by
                        change [decodeL0C1Node P.p st0.stride.toNat sa1 mm1 0] = [l0c1RootNode P.p]
                        congr 1; unfold decodeL0C1Node l0c1RootNode; congr 1
                        · funext k; simp only [Nat.zero_mul, Nat.zero_add];
                          exact hInit0 k (by omega)
                        · dsimp only [mm1]; rw
                            [list_set_getD_eq _ _ _ _ _ (by rw [hsbWf.2.2.2.2.2.2.1]; omega)]; simp
                      dsimp only [st1, sb1]; rw [hpl0, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        hSt1]
                      have h0Pool := l0c1_poolInv_init (unifiedProbWithHi P P.hi P.hbox) lam0
                        st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                        st0.poolM.toNat tol
                      refine ⟨⟨Nat.zero_le _, fun _ h => (by cases h), fun _ _ h => (by cases h),
                        fun _ _ _ h => (by cases h)⟩, h0Pool.2.1, h0Pool.2.2.1, fun β hβ => ?_⟩
                      rcases h0Pool.2.2.2 β hβ with ⟨a, ha, _⟩ | hrest
                      · cases ha
                      · exact Or.inr hrest)
                  (fun Jev (lastScrValid, evBV, ()) mE ⟨hiE, hboxE, pbE, stE, sbE, tileE,
                    hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiEL, hnoObE, hValE, hRefE,
                    hPtE, hWfE, hmE, hevLe, hevCur, hcurE, hlcTc, hplE, hspE, hCnE, hPoolFinE,
                    hMinDE, hTileME, hInvE, hLastScr⟩ ihev => ?_)
                clear hmU0 hRw0 hm1 hInit0
                have hEvPtr : stE.nEvents = st0.nEvents :=
                  hPtE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                have hmEU := replay_unpSt stE sbE mE hmE
                have htolEq : certWs[2]'h2lt = tolBit := getElem_eq_getD certWs 0#64 h2lt rfl
                have htolF' : f64IsFinite (certWs[2]'h2lt) = true := by rwa [htolEq]
                have htolNN' : 0 ≤ f64ValRat (certWs[2]'h2lt) := by rwa [htolEq]
                let PEff := unifiedProbWithHi P hiE hboxE
                have hValidE : L0C1ValidProb PEff lam0 st0.flags st0.nComps.toNat compId :=
                  unifiedProbWithHi_validProb hValid (fun j => (hRefE.1 j).2)
                have hRefE' : ObbtBoxRefines P lam0 st0.flags st0.cardK.toNat
                    (f64ValRat st0.deltaMin) compId st0.poolM.toNat
                    (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
                    (f64ValRat (certWs[2]'h2lt)) hiE := by rwa [htolEq]
                have hInvE' : L0C1PoolInv PEff lam0 st0.flags st0.cardK.toNat
                    (f64ValRat st0.deltaMin) compId st0.poolM.toNat
                    (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
                    (f64ValRat (certWs[2]'h2lt))
                    (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs
                      stE.sp.toNat) tileE := by rwa [htolEq]
                have hPbEq : pbE.xWs = pb.xWs ∧ pbE.yWs = pb.yWs ∧ pbE.lpWs = pb.lpWs ∧
                    pbE.lnWs = pb.lnWs ∧ pbE.rhoWs = pb.rhoWs ∧ pbE.loWs = pb.loWs ∧
                    pbE.hiWs.length = P.p ∧ (l0c1HasObbt st0.flags = false → pbE.hiWs = pb.hiWs) :=
                  ⟨hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiEL, hnoObE⟩
                have hQFail : ∀ (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
                    (m' : Mem 64), L0C1PtEq st' st0 →
                    pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
                    pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
                    (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
                    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                    (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
                    Q (false, ()) m' := fun pb' st' sb' m' h1 hx hy hlp hln hrho hlo hhi hno h2
                      h3 =>
                  hQ false pb' st' sb' m' h1 hx hy hlp hln hrho hlo hhi hno h2 h3
                    (fun h => nomatch h)
                have hQ' : ReplayPostQ probPtr stPtr ps pbE PEff lam0Ws compWs st0
                    (certWs[2]'h2lt) stE.poolLen sbE.poolPHiWs sbE.poolBetaWs R Q :=
                  fun ok st' sb' m' h1 h2 h3 h4 => by
                    refine hQ ok pbE st' sb' m' h1 hxE hyE hlpE hlnE hrhoE hloE hhiEL hnoObE h2
                      h3 ?_
                    intro hok
                    obtain ⟨hplF, hPhiF, hBetaF, hp1, hp2, hlc, hmd, hcn, hpf, hinv⟩ := h4 hok
                    dsimp only [tolBit] at htolEq; rw [← htolEq]
                    have hRefF : ObbtBoxRefines P lam0 st0.flags st0.cardK.toNat
                        (f64ValRat st0.deltaMin) compId st0.poolM.toNat
                        (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
                        (f64ValRat (certWs[2]'h2lt)) hiE := by
                      rw [hplF, hPhiF, hBetaF]; exact hRefE'
                    exact ⟨hp1, hp2, hlc, hmd, hcn, hpf, ⟨hiE, hboxE, hValE⟩,
                      obbt_poolInv_transfer_back hRefF hinv⟩
                have ihev' : ∀ (ys : Bool × BitVec 64 × PUnit) (m' : Mem 64),
                    st0.nEvents.toNat - ys.2.1.toNat < st0.nEvents.toNat - evBV.toNat →
                    ReplayEvInv probPtr stPtr ps pb P lam0 compId st0 clenW
                      (f64ValRat (certWs[2]'h2lt)) R ys.1 ys.2.1.toNat m' →
                    Jev ys m' := fun ys m' h1 h2 =>
                  ihev ys m' h1 (by dsimp only [tol]; rw [← htolEq]; exact h2)
                by_cases hevDone : st0.nEvents.toNat ≤ evBV.toNat
                · have hevDoneE : ¬ evBV.toNat < stE.nEvents.toNat := by rw [hEvPtr]; omega
                  sym =>
                    fstep; fstep; fstep; fstep
                    ftactic =>
                      have hExit := replay_exit_wp (X := X) hCheckTile hDualRo hValE hlam0L hcompL
                        hclenEq hclen58 htolF' htolNN' hStrEq hKLe hM1 hMM hCs hValidE hlam0Fin
                        hPtE hWfE hmE (by omega) hcurE hplE hspE hCnE hPoolFinE hMinDE hTileME
                        hInvE' hQ'
                      fsplit_wp hExit
                · have hevLtE : evBV.toNat < stE.nEvents.toNat := by rw [hEvPtr]; omega
                  sym =>
                    fstep; fstep; fstep; fstep
                    ftactic =>
                      fsplit_wp (replay_body_wp hSparse hPoolIns hCheckTile hScreen hMulticut
                        hBranch hSos1 hInfCol hBufLeaf hStepObbt
                        hRo hDualRo hStepRo hCertRo hPbEq hValE hRefE' hObbtHyp hPp hpM hlam0L
                        hcompL hclenEq hclenHdr hclen58 htolEq htolF' htolNN' hStrEq hKLe hM1 hMM
                        hmd1 hmdLe hCs hMinEff hValidE hlam0Fin hLam0Ok hPtE hWfE hmE hevDone hevLe
                        hevCur hlcTc hplE hspE hCnE hPoolFinE hMinDE hTileME hInvE' hLastScr ihev'
                        hQFail)
end

#assert_std3 l0c1_replay_stream_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayStream
