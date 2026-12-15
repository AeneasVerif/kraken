/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.L0CardChecker.ReplayHelpers`: Framing & Frontier-Stream Helpers for `ReplayStream`

Separates `BwenL0C1State` / `L0C1ProbMem` framing splits (both loop-body and sharded-exit) and
the pure stream-cursor invariants for `l0c1ExtractDefersAux` so `ReplayStream.lean` stays compact.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayHelpers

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
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public section

/-! ## 1. Loop-Body State Split (`repStCells`, `repBufShield`) -/

@[expose] def repStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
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

abbrev repStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tc' curP' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 16#64) st.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 176#64) st.pTmpBeta ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 224#64) st.nEvents ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 256#64) tc' ⋆
  cell64 (stPtr + 264#64) curP' ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
  cell64 (stPtr + 304#64) st.minDLo ⋆ repStShield stPtr st

fc_unfold repStCells

@[expose] def repBufShield (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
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

theorem l0c1StMem_split_rep (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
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

theorem l0c1StMem_join_rep (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tc' curP' : BitVec 64) :
    repStCells stPtr st errC sp' tc' curP' =
      BwenL0C1StateMem stPtr
        { st with cert :=
          { st.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' } :=
  (l0c1StMem_split_rep stPtr
    { st with cert :=
      { st.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }).symm

theorem replay_unpSt {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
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

theorem replay_packSt {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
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

/-! ## 2. Sharded Exit State Split (exposes `flags`, `pPoolPHi`, `minDLo`, `poolPHiWs`) -/

@[expose] def repExitShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64,
      st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN])

abbrev repExitCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC minD' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 56#64) st.pPoolPHi ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 264#64) st.curPos ⋆
  cell64 (stPtr + 272#64) st.leavesChecked ⋆ cell64 (stPtr + 304#64) minD' ⋆
  repExitShield stPtr st

fc_unfold repExitCells

@[expose] def repExitBufShield (probPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (st : BwenL0C1StateStruct) (sb : L0C1Bufs) : Mem 64 → Prop :=
  Shield (L0C1ProbMem probPtr ps pb ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
    array (t := i8) st.pTileAssign sb.tileAssignBs ⋆ array64 st.pTileTheta sb.tileThetaWs ⋆
    array64 st.pTileF64 sb.tileF64Ws ⋆ array64 st.pTileU64 sb.tileU64Ws ⋆
    array64 st.pTileClG sb.tileClGWs ⋆ array64 st.pTileMpMax sb.tileMpMaxWs ⋆
    array64 st.pTileMpCnt sb.tileMpCntWs ⋆ array64 st.pCjBuf sb.cjWs ⋆
    array64 st.pTmpBeta sb.tmpBetaWs)

theorem l0c1StMem_split_repExit (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = repExitCells stPtr st st.cert.err_code st.minDLo := by
  unfold BwenL0C1StateMem repExitCells repExitShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi]
  let a3 := [st.pPoolPHi]
  let a4 := [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
    st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
    st.pTileMpCnt, st.pCjBuf, st.pTmpBeta]
  let a5 := [st.flags]
  let a6 := [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride]
  let a7 := [st.poolLen, st.sp, st.tileCnt, st.curPos, st.leavesChecked]
  let a8 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a9 := [st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 2 ∧ a3.length = 1 ∧ a4.length = 15 ∧
      a5.length = 1 ∧ a6.length = 6 ∧ a7.length = 5 ∧ a8.length = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr + 32#64) st.cert.err_code
      := by change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2))) a3 =
      cell64 (stPtr + 56#64) st.pPoolPHi := by
    change (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ emp) = _; rw [sep_emp]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 1 + 15))) a5 =
      cell64 (stPtr + 184#64) st.flags := by
    change (cell64 (stPtr + 184#64) st.flags ⋆ emp) = _; rw [sep_emp]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 1 + 15 + 1 + 6))) a7 =
      (cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) st.sp ⋆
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
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 1 + 15 + 1 + 6 + 5 + 3))) a9 =
      cell64 (stPtr + 304#64) st.minDLo := by
    change (cell64 (stPtr + 304#64) st.minDLo ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc3, hc5, hc7, hc9]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 40#64) a2 ⋆ _ ⋆ array64 (stPtr + 64#64) a4 ⋆
    _ ⋆ array64 (stPtr + 192#64) a6 ⋆ _ ⋆ array64 (stPtr + 280#64) a8 ⋆ _) = _
  funext m; exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

theorem l0c1StMem_join_repExit (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC minD' : BitVec 64) :
    repExitCells stPtr st errC minD' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC }, minDLo := minD' } :=
  (l0c1StMem_split_repExit stPtr
    { st with cert := { st.cert with err_code := errC }, minDLo := minD' }).symm

theorem replay_exit_unp {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {R : Mem 64 → Prop} (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs)
    (mA : Mem 64) (hmA : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA) :
    (repExitCells stPtr stA stA.cert.err_code stA.minDLo ⋆
      array64 stA.pPoolPHi sbA.poolPHiWs ⋆ repExitBufShield probPtr ps pb stA sbA ⋆ R) mA := by
  unfold L0C1StateMem at hmA; rw [l0c1StMem_split_repExit] at hmA
  unfold repExitBufShield Shield; framecalc using hmA

theorem replay_exit_pack {probPtr stPtr : BitVec 64} {ps : BwenL0C1ProbStruct}
    {pb : L0C1ProbBufs} {R : Mem 64 → Prop} (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs)
    (errC minD' : BitVec 64) (mA : Mem 64)
    (hmA : (repExitCells stPtr stA errC minD' ⋆
      array64 stA.pPoolPHi sbA.poolPHiWs ⋆ repExitBufShield probPtr ps pb stA sbA ⋆ R) mA) :
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr { stA with cert := { stA.cert with err_code := errC }, minDLo := minD' }
        sbA ⋆ R) mA := by
  unfold L0C1StateMem; rw [← l0c1StMem_join_repExit stPtr stA errC minD']
  unfold repExitBufShield Shield at hmA; framecalc using hmA

/-! ## 3. Pure Stream-Cursor Invariants for `l0c1ExtractDefersAux` -/

theorem extractDefers_init_sub {n p : Nat} {cws : List (BitVec 64)} {flags nEv : BitVec 64}
    {pos0 : Nat} (hFl : flags = cws.getD 3 0#64) (hNe : nEv = cws.getD 7 0#64)
    (hPos0 : pos0 = l0c1StreamStart p flags) (hDef : l0c1HasShardDefer flags = true) :
    ∀ dn ∈ l0c1ExtractDefersAux n p cws (nEv.toNat - 0) pos0, dn ∈ l0c1DeferredNodes n p cws := by
  intro dn hdn; unfold l0c1DeferredNodes
  simp only [← hFl, ← hNe, ← hPos0, hDef, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simpa using hdn

theorem extractDefers_step_sub {n p : Nat} {cws : List (BitVec 64)}
    {nEv ev pos pos' : Nat} {tag : BitVec 64} {all : List (L0C1Node p)}
    (hevLt : ev < nEv) (hTag : cws.getD pos 0#64 = tag)
    (hSub : ∀ dn ∈ l0c1ExtractDefersAux n p cws (nEv - ev) pos, dn ∈ all)
    (hPos' : pos' = pos + 1 + l0c1OpBodyWords n p cws tag (pos + 1)) :
    ∀ dn ∈ l0c1ExtractDefersAux n p cws (nEv - (ev + 1)) pos', dn ∈ all := by
  intro dn hdn; apply hSub
  rw [show nEv - ev = (nEv - (ev + 1)) + 1 by omega]
  unfold l0c1ExtractDefersAux; simp only [hTag, ← hPos']
  split
  · exact List.mem_cons_of_mem _ hdn
  · exact hdn

theorem extractDefers_tag16_head {n p : Nat} {cws : List (BitVec 64)}
    {nEv ev pos : Nat} {all : List (L0C1Node p)}
    (hevLt : ev < nEv) (hTag16 : cws.getD pos 0#64 = 16#64)
    (hSub : ∀ dn ∈ l0c1ExtractDefersAux n p cws (nEv - ev) pos, dn ∈ all) :
    l0c1DeferNodeAt p cws (pos + 1) ∈ all := by
  apply hSub
  rw [show nEv - ev = (nEv - (ev + 1)) + 1 by omega]
  unfold l0c1ExtractDefersAux
  simp only [hTag16, ↓reduceIte, List.mem_cons, true_or]

theorem opBodyWords_tag678 {n p : Nat} {cws : List (BitVec 64)} {tag : BitVec 64} {pos : Nat}
    (h : tag = 6#64 ∨ tag = 7#64 ∨ tag = 8#64) : l0c1OpBodyWords n p cws tag pos = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [l0c1OpBodyWords]

/-! ## 4. Shared Tile-Flush Helper & Sharded Replay Exit WP -/

@[expose] def ReplayPostQ (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (P : UnifiedProb) (lam0Ws compWs certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct)
    (tolBit pLen0 : BitVec 64) (pPhi0 pBeta0 : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
    L0C1PtEq st' st0 →
    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
    (ok = true →
      st'.poolLen = pLen0 ∧ sb'.poolPHiWs = pPhi0 ∧ sb'.poolBetaWs = pBeta0 ∧
      1 ≤ st'.poolLen.toNat ∧ st'.poolLen.toNat ≤ st0.poolM.toNat ∧
      (l0c1IsSharded st0.flags = false → 0 < st'.leavesChecked.toNat) ∧
      f64IsFinite st'.minDLo = true ∧
      ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs ∧
      let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
      let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
        (f64ValRat tolBit) [] [] (l0c1FrontierExtra P.n P.p certWs)) →
    Q (ok, ()) m'

theorem replay_call_flush {Γ : Env} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    {probPtr lam0Ptr compPtr stPtr tolBit : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 stA : BwenL0C1StateStruct} {sbA : L0C1Bufs}
    {tileA : List (L0C1TileLeaf P.p)} {extra : RVec P.p → Prop} {R : Mem 64 → Prop} {mA : Mem 64}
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
    (hTmA : TileBufMatches P.n P.p st0.stride.toNat sbA stA.tileCnt.toNat tileA)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) tileA
      extra)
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
        L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sbT.poolPHiWs sbT.poolBetaWs stT.poolLen.toNat)
          (f64ValRat tolBit)
          (decodeL0C1Stack P.p st0.stride.toNat sbT.stackAssignBs sbT.stackMmWs stT.sp.toNat) []
          extra) →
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
      hCnA, hlcW, hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hTmA,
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
            let ⟨htc0, hlcE, hCnT, hPr⟩ := hPostT hok
            ⟨htc0, hlcE, hCnT, by
              rw [hplT, hspT, hPhiT, hBetaT, hSaT, hSmT]
              exact l0c1_poolInv_flush_tile hInvA (by
                rw [hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hPtA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hPr
                exact hPr)⟩⟩

c0_subexpr! replayExitSub from l0c1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzF]

theorem replay_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    {probPtr lam0Ptr compPtr clenW stPtr tolBit : BitVec 64} {clen_len : Nat}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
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
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
    (hQ : ReplayPostQ probPtr stPtr ps pb P lam0Ws compWs certWs st0 tolBit stE.poolLen
      sbE.poolPHiWs sbE.poolBetaWs R Q) :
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
                [] (l0c1FrontierExtra P.n P.p certWs))
        (fun _ () mF ⟨stF, sbF, hPtF, hWfF, hmF, hplEq, hPhiEq, hBetaEq, hplF, hspF, hCnF, hPFinF,
          hInvF⟩ => by
          have hFlF : stF.flags = st0.flags := hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hPhiL : sbF.poolPHiWs.length = st0.poolM.toNat := hWfF.1
          have hmEx := replay_exit_unp stF sbF mF hmF
          have hQerrF : ∀ m', (repExitCells stPtr stF 8#64 stF.minDLo ⋆
              array64 stF.pPoolPHi sbF.poolPHiWs ⋆ repExitBufShield probPtr ps pb stF sbF ⋆ R) m' →
              Q (false, ()) m' := fun m' hm' =>
            hQ false { stF with cert := { stF.cert with err_code := 8#64 } } sbF m' hPtF hWfF
              (replay_exit_pack stF sbF 8#64 stF.minDLo m' hm') (fun h => nomatch h)
          have hOkWith : ∀ (md' : BitVec 64) (m' : Mem 64),
              stF.sp = 0#64 → stF.poolLen ≠ 0#64 →
              (l0c1IsSharded st0.flags = false → 0 < stF.leavesChecked.toNat) →
              f64IsFinite md' = true →
              (repExitCells stPtr stF stF.cert.err_code md' ⋆
                array64 stF.pPoolPHi sbF.poolPHiWs ⋆
                repExitBufShield probPtr ps pb stF sbF ⋆ R) m' →
              Q (true, ()) m' := fun md' m' hsp0 hplNe hlcOk hmdF hm' => by
            have hsp0' : stF.sp.toNat = 0 := by rw [hsp0]; rfl
            have hplPos : 1 ≤ stF.poolLen.toNat := by
              have : stF.poolLen.toNat ≠ 0 := fun hz => hplNe (BitVec.eq_of_toNat_eq hz); omega
            exact hQ true { stF with minDLo := md' } sbF m' hPtF hWfF
              (replay_exit_pack stF sbF stF.cert.err_code md' m' hm') fun _ =>
              ⟨hplEq, hPhiEq, hBetaEq, hplPos, hplF, hlcOk, hmdF, hCnF, hPFinF,
                by rw [hsp0'] at hInvF; exact hInvF⟩
          clear hmF hmE hmEU hInvE hTileME hPtE hWfE hCnE hPoolFinE hQ
            hInvF hCnF hPtF hWfF hplF hspF hplEq hPhiEq hBetaEq hVal hValid hCs hDualRo
            hCheckTile
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same (ts := []) (fun () => True)
                (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hQerrF _ (by framecalc))
                (fun J1 hJ1 => ?_)
              sym =>
                fsteps_nogrp
                · tactic => trivial
                · tactic => trivial
                · tactic => trivial
                · ftactic =>
                    have hsp0 : stF.sp = 0#64 := by assumption
                    have hplNe : stF.poolLen ≠ 0#64 := by assumption
                    have hplPos : 1 ≤ stF.poolLen.toNat := by
                      have : stF.poolLen.toNat ≠ 0 := fun hz => hplNe (BitVec.eq_of_toNat_eq hz)
                      omega
                    have hShEq : ((stF.flags &&& 48#64) != 0#64) = l0c1IsSharded st0.flags := by
                      rw [hFlF]; unfold l0c1IsSharded l0c1HasShardDefer l0c1HasShardInit
                        l0c1FlagShardDefer l0c1FlagShardInit
                      have h16 : (16#64 : BitVec 64) ||| 32#64 = 48#64 := rfl
                      by_cases h48 : (st0.flags &&& 48#64) = 0#64
                      · have h1 : (st0.flags &&& 16#64) = 0#64 := by
                          have := congrArg (· &&& 16#64) h48
                          simpa [BitVec.and_assoc] using this
                        have h2 : (st0.flags &&& 32#64) = 0#64 := by
                          have := congrArg (· &&& 32#64) h48
                          simpa [BitVec.and_assoc] using this
                        simp [h48, h1, h2]
                      · have hne : (st0.flags &&& 16#64) ≠ 0#64 ∨ (st0.flags &&& 32#64) ≠ 0#64 := by
                          refine Classical.byContradiction fun h => h48 ?_
                          have h1 : (st0.flags &&& 16#64) = 0#64 :=
                            Classical.byContradiction fun c => h (Or.inl c)
                          have h2 : (st0.flags &&& 32#64) = 0#64 :=
                            Classical.byContradiction fun c => h (Or.inr c)
                          rw [← h16, BitVec.and_or_distrib_left, h1, h2]; rfl
                        have h48T : ((st0.flags &&& 48#64) != 0#64) = true := bne_iff_ne.mpr h48
                        rcases hne with h1 | h2
                        · have h1T : ((st0.flags &&& 16#64) != 0#64) = true := bne_iff_ne.mpr h1
                          rw [h48T, h1T]; rfl
                        · have h2T : ((st0.flags &&& 32#64) != 0#64) = true := bne_iff_ne.mpr h2
                          rw [h48T, h2T]; simp
                    refine wp_join_same (ts := [])
                      (fun () => l0c1IsSharded st0.flags = false →
                        0 < stF.leavesChecked.toNat ∧ f64IsFinite stF.minDLo = true)
                      (fun _ () hUnshOk => by
                        sym =>
                          fsteps
                          · tactic =>
                              have hShT : l0c1IsSharded st0.flags = true := by
                                rw [← hShEq]; simp only [bne_iff_ne]; assumption
                              have hmdF : f64IsFinite stF.minDLo = true :=
                                (f64IsFinite_iff_expMask stF.minDLo).mpr (by assumption)
                              exact hOkWith stF.minDLo _ hsp0 hplNe
                                (fun h => by rw [hShT] at h; cases h) hmdF hmEx
                          · tactic =>
                              have hp0F : f64IsFinite (sbF.poolPHiWs[0]'(by omega)) = true := by
                                rw [getElem_eq_getD sbF.poolPHiWs 0#64 (by omega) rfl]
                                exact (hPFinF 0 (by omega)).1
                              have hShT : l0c1IsSharded st0.flags = true := by
                                rw [← hShEq]; simp only [bne_iff_ne]; assumption
                              exact hOkWith _ _ hsp0 hplNe
                                (fun h => by rw [hShT] at h; cases h) hp0F (by framecalc)
                          · tactic =>
                              have hShF : l0c1IsSharded st0.flags = false := by
                                rw [← hShEq]; simp [show (stF.flags &&& 48#64) = 0#64 by assumption]
                              obtain ⟨hlcP, hmdF⟩ := hUnshOk hShF
                              exact hOkWith stF.minDLo _ hsp0 hplNe (fun _ => hlcP) hmdF hmEx)
                      (fun J2 hJ2 => ?_)
                    sym =>
                      fsteps
                      · tactic =>
                          intro hShF
                          have hnz : (stF.flags &&& 48#64) ≠ 0#64 := by assumption
                          rw [← hShEq] at hShF; simp only [bne_eq_false_iff_eq] at hShF
                          exact absurd hShF hnz
                      · tactic => exact hQerrF _ (by framecalc)
                      · tactic =>
                          intro _
                          have hlcNe : stF.leavesChecked ≠ 0#64 := by assumption
                          have hlcP : 0 < stF.leavesChecked.toNat := by
                            have : stF.leavesChecked.toNat ≠ 0 :=
                              fun hz => hlcNe (BitVec.eq_of_toNat_eq hz); omega
                          exact ⟨hlcP, (f64IsFinite_iff_expMask stF.minDLo).mpr (by assumption)⟩
                      · tactic => exact hQerrF _ (by framecalc))
        (fun Jfl hJfl => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
              (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq hKLe
                hM1 hMM hCs hValid hlam0Fin hPtE hWfE hmE hplE (by omega) hCnE hTileME hInvE
                _ fun okT stT sbT mT hPtT hWfT hmT hplT hspT _ hPhiT hBetaT _ _ hPostT => ?_)
            cases okT
            · sym => fsteps; tactic => exact hQ false stT sbT mT hPtT hWfT hmT (fun h => nomatch h)
            obtain ⟨_, _, hCnT, hInvT⟩ := hPostT rfl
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

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayHelpers
