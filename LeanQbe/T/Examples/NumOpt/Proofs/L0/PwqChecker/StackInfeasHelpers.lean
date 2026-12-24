/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.StackInfeasHelpers`: Sliced Infeas & Collapse Proofs (`<= std3`)

Sliced WP proofs for `pwq1_step_infeas_collapse` (`inf_tag6_wp`, `inf_tag7_wp`, `inf_tag8_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackInfeasHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers
open scoped LeanQbe.T.FC

@[expose] public section

def InfMem (probPtr stPtr topPtr : BitVec 64) (ps : BwenPwqProbStruct) (pb : PwqProbBufs)
    (st0 st : BwenPwqStateStruct) (topR : List (BitVec 8)) (clg mcnt : List (BitVec 64))
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st ⋆ array (t := i8) topPtr topR ⋆
    array64 st0.pClG clg ⋆ array64 st0.pMpCnt mcnt ⋆ Rest

def InfRest (st0 : BwenPwqStateStruct) (sb : PwqBufs) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  let r := st0.sp.toNat - 1; let s := st0.stride.toNat
  array64 st0.pPoolPHi sb.poolPHiWs ⋆ array64 st0.pPoolBeta sb.poolBetaWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆ array64 st0.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb.stackAssignBs.take (r * s)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (r * s + s))
      (sb.stackAssignBs.drop (r * s + s)) ⋆
    array64 st0.pStackMm sb.stackMmWs ⋆ array64 st0.pMpMax sb.mpMaxWs ⋆
    array64 st0.pCjBuf sb.cjWs ⋆ array64 st0.pDhpBuf sb.dhpWs ⋆ array64 st0.pTmpBeta sb.tmpBetaWs ⋆
      R

c0_subexpr_slice! infHeadSlice from pwq1_step_infeas_collapse_body at [] cut
  [kTag6 at [to_jnz 1, jnzF, to_jnz 1, jnzT],
   kTag7 at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT],
   kTag8 at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]
c0_subexpr_slice! infTag6InitSlice from pwq1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT] cut [kScan at [to_loop 3]]
c0_subexpr_slice! infTag6ScanSlice from pwq1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 3] cut [kAfter at [body 0, to_jnz 1, jnzF]]
c0_subexpr_slice! infTag6TailSlice from pwq1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT, to_loop 3, body 0, to_jnz 1, jnzF] cut []
c0_subexpr_slice! infTag7Slice from pwq1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT] cut []
c0_subexpr_slice! infTag8Slice from pwq1_step_infeas_collapse_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF] cut []

end

public section

theorem inf_decomp (probPtr compPtr tag stPtr : BitVec 64) :
    pwq1_step_infeas_collapse_body Val Cont (probPtr, compPtr, tag, stPtr, ()) =
      infHeadSlice probPtr tag stPtr
        (fun p K exactK compD minEff top mm =>
          infTag6InitSlice stPtr compD
            (infTag6ScanSlice probPtr compPtr stPtr p compD minEff top
              (fun k1 nAv boxInf => infTag6TailSlice stPtr K exactK mm k1 nAv boxInf)))
        (fun p K top mm => infTag7Slice stPtr p K top mm)
        (fun p K exactK top mm => infTag8Slice stPtr p K exactK top mm) :=
  rfl

private theorem sep6_1 {A B C D E F : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m ↔ (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F)) m := by simp only [sep_assoc]
private theorem sep6_2 {A B C D E F : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m ↔ (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc A B]
private theorem sep6_3 {A B C D E F : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m ↔ (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc B C, pwq_sep_lc A C]
private theorem sep6_4 {A B C D E F : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m ↔ (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc C D, pwq_sep_lc B D, pwq_sep_lc A D]
private theorem sep6_5 {A B C D E F : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m ↔ (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc D E, pwq_sep_lc C E, pwq_sep_lc B E, pwq_sep_lc A E]


private theorem inf_pull_lo {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rl, (array64 ps.pLo pb.loWs ⋆ Rl) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pRho _), pwq_sep_lc (array64 ps.pLamNeg _),
    pwq_sep_lc (array64 ps.pLamPos _), pwq_sep_lc (array64 ps.pDHi _),
    pwq_sep_lc (array64 ps.pDLo _), pwq_sep_lc (array64 ps.pWNeg _),
    pwq_sep_lc (array64 ps.pWPos _), pwq_sep_lc (array64 ps.pY _),
    pwq_sep_lc (array64 ps.pX _), pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm
  exact ⟨_, hm⟩

private theorem inf_pull_hi {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rh, (array64 ps.pHi pb.hiWs ⋆ Rh) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pLo _), pwq_sep_lc (array64 ps.pRho _),
    pwq_sep_lc (array64 ps.pLamNeg _), pwq_sep_lc (array64 ps.pLamPos _),
    pwq_sep_lc (array64 ps.pDHi _), pwq_sep_lc (array64 ps.pDLo _),
    pwq_sep_lc (array64 ps.pWNeg _), pwq_sep_lc (array64 ps.pWPos _),
    pwq_sep_lc (array64 ps.pY _), pwq_sep_lc (array64 ps.pX _),
    pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm
  exact ⟨_, hm⟩

theorem inf_unpack {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct}
    {sb : PwqBufs} {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    InfMem probPtr stPtr topPtr ps pb st0 st
      ((sb.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      sb.clGWs sb.mpCntWs (InfRest st0 sb R) m := by
  unfold PwqStateMem at hm
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsaL (hspm1.symm ▸ hspLt) hStr hProd, hspm1, ← htopPtr] at hm
  unfold InfMem InfRest; rw [hStr]; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pMpCnt _)] at hm)
  exact hm

private theorem inf_pack {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 stF : BwenPwqStateStruct}
    {sb : PwqBufs} {topR : List (BitVec 8)} {clg mcnt : List (BitVec 64)}
    {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq stF st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (htopL : topR.length = bwenAlign8 p) (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : InfMem probPtr stPtr topPtr ps pb st0 stF topR clg mcnt (InfRest st0 sb R) m) :
    let sa' := sb.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 p) ++ topR ++
      sb.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)
    (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr stF { sb with stackAssignBs := sa', clGWs := clg, mpCntWs := mcnt } ⋆
        R) m := by
  have hre := (pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hsaL htopL (hspm1.symm ▸ hspLt) hStr hProd).2.2
  rw [hspm1, ← htopPtr] at hre
  unfold PwqStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1]
  dsimp only; rw [← hre]
  unfold InfMem InfRest at hm; rw [hStr] at hm; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pMpMax _)] at hm)
  exact hm

private theorem inf_pull_ro {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct}
    {sb : PwqBufs} {topR : List (BitVec 8)} {clg mcnt : List (BitVec 64)}
    {R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : InfMem probPtr stPtr topPtr ps pb st0 st topR clg mcnt (InfRest st0 sb R) m)
    (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) : ∃ Rx, (Q ⋆ Rx) m := by
  unfold InfMem InfRest at hm; simp only [sep_assoc] at hm
  exact pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st ⋆
    array (t := i8) topPtr topR ⋆ array64 st0.pClG clg ⋆ array64 st0.pMpCnt mcnt ⋆
    array64 st0.pPoolPHi sb.poolPHiWs ⋆ array64 st0.pPoolBeta sb.poolBetaWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆ array64 st0.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb.stackAssignBs.take ((st0.sp.toNat -
        1) * st0.stride.toNat)) ⋆
    array (t := i8) (st0.pStackAssign +
        BitVec.ofNat 64 ((st0.sp.toNat - 1) * st0.stride.toNat + st0.stride.toNat))
      (sb.stackAssignBs.drop ((st0.sp.toNat - 1) * st0.stride.toNat + st0.stride.toNat)) ⋆
    array64 st0.pStackMm sb.stackMmWs ⋆ array64 st0.pMpMax sb.mpMaxWs ⋆
    array64 st0.pCjBuf sb.cjWs ⋆ array64 st0.pDhpBuf sb.dhpWs ⋆ array64 st0.pTmpBeta sb.tmpBetaWs)
    (by simp only [sep_assoc]; exact hm) hro

private def infMpCnt (mm : BitVec 64) (lim : Nat) : Nat :=
  finCount (fun g : Fin 64 => decide (g.val < lim) && (((mm >>> g.val) &&& 1#64) == 1#64))

private theorem infMpCnt_zero (mm : BitVec 64) : infMpCnt mm 0 = 0 := pwq_finCount_lt_zero _

private theorem infMpCnt_step {mm : BitVec 64} {k : Nat} (hk : k < 64) :
    infMpCnt mm (k + 1) = infMpCnt mm k +
      (if (((mm >>> k) &&& 1#64) == 1#64) = true then 1 else 0) := pwq_finCount_lt_step hk _

private theorem infMpCnt_full (mm : BitVec 64) :
    infMpCnt mm 64 = finCount (fun g : Fin 64 => ((mm >>> g.val) &&& 1#64) == 1#64) :=
  pwq_finCount_lt_full _

private theorem inf_comp_avail_step {p nC j : Nat} {compId : Fin p → Nat} {nd : PwqNode p}
    (hj : j < p) (hcj : compId ⟨j, hj⟩ < nC) (hne1 : nd.raw ⟨j, hj⟩ ≠ 1#8)
    (hNew : ∀ k : Fin p, k.val < j → compId k = compId ⟨j, hj⟩ → nd.raw k = 1#8) :
    finCount (fun c : Fin nC =>
        decide (∃ k : Fin p, k.val < j + 1 ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) =
      finCount (fun c : Fin nC =>
        decide (∃ k : Fin p, k.val < j ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) + 1 := by
  let c0 : Fin nC := ⟨compId ⟨j, hj⟩, hcj⟩
  have hrat : (finCount (fun c : Fin nC =>
      decide (∃ k : Fin p, k.val < j + 1 ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) : Rat) =
    (finCount (fun c : Fin nC =>
      decide (∃ k : Fin p, k.val < j ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) : Rat) + 1 := by
    rw [finCount_cast_rat, finCount_cast_rat]
    conv => rhs; rhs; rw [(finSum_ite_eq c0 (1 : Rat)).symm]
    rw [← finSum_add]; refine finSum_congr fun c => ?_
    by_cases hc : c = c0
    · subst hc
      have hOld : ¬∃ k : Fin p, k.val < j ∧ compId k = c0.val ∧ nd.raw k ≠ 1#8 :=
        fun ⟨k, hk, hck, hne⟩ =>
        hne (hNew k hk hck)
      have hNow : ∃ k : Fin p, k.val < j + 1 ∧ compId k = c0.val ∧ nd.raw k ≠ 1#8 :=
        ⟨⟨j, hj⟩, Nat.lt_succ_self _, rfl, hne1⟩
      simp [hOld, hNow, Rat.zero_add]
    · have hiff : (∃ k : Fin p, k.val < j + 1 ∧ compId k = c.val ∧ nd.raw k ≠ 1#8) ↔
          (∃ k : Fin p, k.val < j ∧ compId k = c.val ∧ nd.raw k ≠ 1#8) :=
        ⟨fun ⟨k, hk, hck, hne⟩ => by
           by_cases hkj : k.val = j
           · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
             exact absurd (Fin.ext hck.symm) hc
           · exact ⟨k, pwq_n_lt_succ_ne hk hkj, hck, hne⟩,
         fun ⟨k, hk, hck, hne⟩ => ⟨k, Nat.lt_succ_of_lt hk, hck, hne⟩⟩
      simp [hc, hiff, Rat.add_zero]
  have hnat : ((finCount (fun c : Fin nC =>
      decide (∃ k : Fin p, k.val < j + 1 ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) : Nat) : Rat) =
    ((finCount (fun c : Fin nC =>
      decide (∃ k : Fin p, k.val < j ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) + 1 : Nat) : Rat) := by
    simpa [Rat.natCast_add] using hrat
  exact Rat.natCast_inj.mp hnat

private theorem inf_comp_avail_same {p nC j : Nat} {compId : Fin p → Nat} {nd : PwqNode p}
    (hj : j < p)
    (hSame : nd.raw ⟨j, hj⟩ = 1#8 ∨
      ∃ k : Fin p, k.val < j ∧ compId k = compId ⟨j, hj⟩ ∧ nd.raw k ≠ 1#8) :
    finCount (fun c : Fin nC =>
        decide (∃ k : Fin p, k.val < j + 1 ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) =
      finCount (fun c : Fin nC =>
        decide (∃ k : Fin p, k.val < j ∧ compId k = c.val ∧ nd.raw k ≠ 1#8)) := by
  congr 1; funext c; apply decide_eq_decide.mpr
  refine ⟨fun ⟨k, hk, hck, hne⟩ => ?_, fun ⟨k, hk, hck, hne⟩ => ⟨k, Nat.lt_succ_of_lt hk, hck, hne⟩⟩
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
    rcases hSame with h1 | ⟨k0, hk0, hck0, hne0⟩
    · exact absurd h1 hne
    · exact ⟨k0, hk0, hck0.trans hck, hne0⟩
  · exact ⟨k, pwq_n_lt_succ_ne hk hkj, hck, hne⟩

private theorem inf_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {P : UnifiedProb} {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {clg mcnt : List (BitVec 64)} {R : Mem 64 → Prop}
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (htopL : topR.length = bwenAlign8 P.p) (hclgL : clg.length = P.p) (hmcntL : mcnt.length = 64)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStrEq : st0.stride.toNat =
        bwenAlign8 P.p) (hProd : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg mcnt (InfRest st0 sb0 R) m)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → False) → Q (ok, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm 8#64) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hs := pwqSt_st_i64 4 8#64 (sep6_2.mp hm) (by decide)
    { st0 with cert := { st0.cert with err_code := 8#64 } } rfl
  refine head_wp_store (val := 8#64) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topR ++
    sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
  have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProd
  have hsa'L : sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
    dsimp only [sa']; rw [← hspm1]; exact hre.1
  refine head_wp_ret rfl (hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
    { sb0 with stackAssignBs := sa', clGWs := clg, mpCntWs := mcnt } m'
    (pwqPtEq_refl st0) rfl rfl rfl rfl hspLe rfl rfl rfl rfl
    ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsa'L,
     hsbWf.2.2.2.2.2.2.1, hclgL, hsbWf.2.2.2.2.2.2.2.2.1, hmcntL,
     hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
    (inf_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htopL hspm1 hspM1Lt hStrEq hProd htopPtr
      (sep6_2.mpr hm'))
    (fun h => Bool.noConfusion h))

private theorem inf_tag6_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr mm0 k1 nAv : BitVec 64} {exactKB boxInf : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {clg3 mcnt3 : List (BitVec 64)} {tol : Rat}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hpM : P.p ≤ pwq1MaxP)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsp0 : 0 < st0.sp.toNat) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2) (hEx : exactKB = pwq1HasExactK st0.flags)
    (htopL : topR.length = bwenAlign8 P.p) (hcl3L : clg3.length = P.p) (hmc3L : mcnt3.length = 64)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hk1So : k1.toNat = finCount (fun k : Fin P.p =>
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k == 2#8))
    (hAvFull : if pwq1HasCompDist st0.flags then
      nAv.toNat = finCount (fun c : Fin st0.nComps.toNat =>
        decide (∃ k : Fin P.p,
          (if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) = c.val ∧
          (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
              1)).raw k ≠ 1#8))
      else nAv.toNat = finCount (fun k : Fin P.p =>
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k != 1#8))
    (hBoxSo : boxInf = true → ∀ β : RVec P.p,
      PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) β →
      ¬ PwqNodeConsistentRaw
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) β)
    (hMpFull : ∀ g : Fin 64, (mcnt3.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p =>
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k ==
          BitVec.ofNat 8 (3 + g.val)))
    (hm3 : InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg3 mcnt3 (InfRest st0 sb0 R) m3)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (infTag6TailSlice stPtr st0.cardK exactKB mm0 k1 nAv boxInf) m3 := by
  unfold infTag6TailSlice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → False) → Q (ok, ()) m' :=
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' hF =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' (fun ht => False.elim (hF ht))
  refine wp_loop_inv (ts := [i64, i64, .bool])
    (fun (gBV, mpAct, emptyMp, ()) m4 => m4 = m3 ∧ gBV.toNat ≤ 64 ∧
      mpAct.toNat = infMpCnt ndTop.mm gBV.toNat ∧
      (emptyMp = true → ∀ β : RVec P.p, ¬ PwqNodeConsistentRaw ndTop β))
    (fun (gBV, _, _, ()) _ => 64 - gBV.toNat)
    (fun J4 hJ4 => by
      fsteps_straight
      exact hJ4 (0#64, 0#64, false, ()) m3 ⟨rfl, Nat.zero_le _,
        (infMpCnt_zero ndTop.mm).symm, fun h => Bool.noConfusion h⟩)
    (fun J4 (gBV, mpAct, emptyMp, ()) m4 ⟨hm4, hgLe4, hMpActSo, hEmpSo⟩ ih4 => ?_)
  subst m4
  fsteps_straight
  refine pwq_wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := pwq_ult_true_lt hgUlt
    let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
    have hg1 : (gBV + 1#64).toNat = gBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    have hsh : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
    refine pwq_wp_group_t (ts := [i64, .bool]) fun J4s hJ4s => ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hBitNe0 => ?_) (fun hBitEq0 => ?_)
    · have hBit1 : ((ndTop.mm >>> gF.val) &&& 1#64) = 1#64 := by
        have h1 := bne_iff_ne.mp hBitNe0
        change ((mm0 >>> (gBV.toNat % 64)) &&& 1#64) ≠ 0#64 at h1
        rw [hsh, hmm0Eq] at h1; exact pwq_bit_test_ne_zero_iff.mp h1
      have hMpB : mpAct.toNat ≤ 64 := by rw [hMpActSo]; unfold infMpCnt; exact finCount_le_card _
      have hMpInc : (mpAct + 1#64).toNat = mpAct.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hMpB 1) (by decide))
      have hMpN : (mpAct + 1#64).toNat = infMpCnt ndTop.mm (gBV.toNat + 1) := by
        rw [hMpInc, hMpActSo, infMpCnt_step hgLt, beq_iff_eq.mpr hBit1]; rfl
      fsteps_straight
      refine pwq_wp_group_t (ts := [.bool]) fun Jemp hJemp => ?_
      fsteps_straight
      refine wp_st_ld_i64 16 st0.pMpCnt (sep6_2.mp hm3) rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv (hmc3L.symm ▸ hgLt) (sep6_5.mp hm3)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hCnt0 => ?_) (fun _ =>
        hJemp (emptyMp, ()) m3 (hJ4s (mpAct + 1#64, emptyMp, ()) m3 (by
          fsteps_straight
          exact ih4 (gBV + 1#64, mpAct + 1#64, emptyMp, ()) m3
            (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
            ⟨rfl, hg1 ▸ hgLt, hg1 ▸ hMpN, hEmpSo⟩)))
      refine hJemp (true, ()) m3 (hJ4s (mpAct + 1#64, true, ()) m3 (by
        fsteps_straight
        refine ih4 (gBV + 1#64, mpAct + 1#64, true, ()) m3
          (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
          ⟨rfl, hg1 ▸ hgLt, hg1 ▸ hMpN, fun _ β hcons => ?_⟩
        obtain ⟨j0, hj0, _⟩ := hcons.2.2 gF hBit1
        have hz : finCount (fun k : Fin P.p => ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = 0 := by
          rw [← hMpFull gF, ← getElem_eq_getD mcnt3 0#64 (hmc3L.symm ▸ hgLt) rfl,
            beq_iff_eq.mp hCnt0]; rfl
        have hrat : (1 : Rat) ≤ (0 : Rat) := by
          have h0 : (0 : Rat) = finSum (fun k : Fin P.p =>
              if (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = true then (1 : Rat) else 0) := by
            rw [← finCount_cast_rat, hz]; rfl
          rw [h0]; calc (1 : Rat) = finSum (fun k : Fin P.p => if k = j0 then (1 : Rat) else 0) :=
              (finSum_ite_eq j0 (1 : Rat)).symm
            _ ≤ _ := finSum_le fun k => by
              by_cases hk : k = j0
              · subst hk; simp [hj0]
              · rw [ite_eq_right hk]
                by_cases hb : (ndTop.raw k == BitVec.ofNat 8 (3 + gF.val)) = true
                · rw [ite_eq_left hb]; exact by decide
                · rw [ite_eq_right hb]; exact Rat.le_refl
        exact absurd hrat (by decide)))
    · have hBit0 : (((ndTop.mm >>> gF.val) &&& 1#64) == 1#64) = false := by
        have hz : ((ndTop.mm >>> gF.val) &&& 1#64) = 0#64 := by
          have := pwq_bv64_eq_of_bne_false hBitEq0; rwa [hsh, hmm0Eq] at this
        rw [hz]; rfl
      refine hJ4s (mpAct, emptyMp, ()) m3 (by
        fsteps_straight
        exact ih4 (gBV + 1#64, mpAct, emptyMp, ()) m3
          (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
          ⟨rfl, hg1 ▸ hgLt, by rw [hg1, infMpCnt_step hgLt, hBit0]; exact hMpActSo, hEmpSo⟩)
  · -- Final infeasibility check & pop `st->sp = st->sp - 1`
    have hgDone4 : gBV.toNat = 64 :=
      Nat.le_antisymm hgLe4 (Nat.le_of_not_lt (pwq_ult_false_not_lt hgNot))
    rw [hgDone4, infMpCnt_full] at hMpActSo
    have hSumToNat : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat :=
      pwq_bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add (hk1So ▸ finCount_le_card _)
        (hMpActSo ▸ finCount_le_card _))
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 64) (by decide)))
    refine pwq_wp_group_unit fun Jpop hJpop => ?_
    have hPop : (∀ β : RVec P.p,
      PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
        ¬ PwqNodeConsistentRaw ndTop β) → Jpop () m3 := fun hInf => hJpop m3 (by
      fsteps_straight
      refine wp_st_ld_i64 29 st0.sp (sep6_2.mp hm3) rfl (by decide) rfl ?_
      fsteps_straight
      let stF : BwenPwqStateStruct := { st0 with sp := st0.sp - 1#64 }
      have hsSp := pwqSt_st_i64 29 (st0.sp - 1#64) (sep6_2.mp hm3) (by decide) stF rfl
      refine head_wp_store (val := st0.sp - 1#64) (addr := stPtr + 232#64) rfl rfl hsSp
        fun mF hmFR => ?_
      let saF := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topR ++
        sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
      have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
      have hsaFL : saF.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
        dsimp only [saF]; rw [← hspm1]; exact hre.1
      have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
          { sb0 with stackAssignBs := saF, clGWs := clg3, mpCntWs := mcnt3 } :=
        ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsaFL,
         hsbWf.2.2.2.2.2.2.1, hcl3L, hsbWf.2.2.2.2.2.2.2.2.1, hmc3L,
         hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
         hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine head_wp_ret rfl (hQ true stF
        { sb0 with stackAssignBs := saF, clGWs := clg3, mpCntWs := mcnt3 } mF
        (pwqPtEq_refl st0) rfl rfl rfl rfl (hspm1 ▸ Nat.le_of_lt hspM1Lt) rfl rfl rfl rfl hsbFWf
        (inf_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htopL hspm1 hspM1Lt hStrEq hProdLt htopPtr
          (sep6_2.mpr hmFR))
        fun _ => ?_)
      have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF sb0.stackMmWs (st0.sp.toNat - 1) =
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) :=
        pwq_decodeStack_congr (st0.sp.toNat - 1)
          (fun r hr j => by
            have h := hre.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
            rw [hspm1, ite_eq_right (Nat.ne_of_lt hr)] at h; exact h)
          (fun _ _ => rfl)
      dsimp only; rw [show stF.stride.toNat = bwenAlign8 P.p from hStrEq,
        show stF.sp.toNat = st0.sp.toNat - 1 from hspm1, hRestEq]
      exact pwq_poolInv_infeas hInv0 hInf)
    refine pwq_wp_jnz_split (fun hBxT => hPop (hBoxSo hBxT)) (fun _ => ?_)
    refine pwq_wp_jnz_split (fun hEmT => hPop (fun β _ => hEmpSo hEmT β)) (fun _ => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGtKB => ?_) (fun _ => ?_)
    · have hGtK : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
          finCount
            (fun g : Fin 64 => ((ndTop.mm >>> g.val) &&& 1#64) == 1#64) > st0.cardK.toNat := by
        rw [← hk1So, ← hMpActSo, ← hSumToNat]; exact pwq_ult_true_lt hGtKB
      refine hPop fun β hfeas hcons => ?_
      have hcap : (pwq1CardMode st0.flags st0.cardK.toNat).cap = st0.cardK.toNat := by
        unfold pwq1CardMode; split <;> rfl
      have hcard : supportCount β ≤ st0.cardK.toNat := hcap ▸ cardFeas_le_cap hfeas.2.1
      exact Nat.not_lt_of_ge hcard (Nat.lt_of_lt_of_le hGtK (pwq_supportCount_ge_k1_add_mp hcons))
    · refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
      have hE8 : Jerr8 () m3 := hJerr8 m3
        (inf_err_ret hsbWf htopL hcl3L hmc3L hspm1 hSpLe hspM1Lt hStrEq hProdLt htopPtr hm3 hQErr)
      refine pwq_wp_jnz_split (fun hExT => ?_) (fun _ => hE8)
      have hex : pwq1HasExactK st0.flags = true := hEx ▸ hExT
      fsteps_straight
      refine pwq_wp_jnz_split (fun hAvLtB => ?_) (fun _ => hE8)
      have hAvLt : nAv.toNat < st0.cardK.toNat := pwq_ult_true_lt hAvLtB
      refine hPop fun β hfeas hcons => ?_
      have hcard : supportCount β = st0.cardK.toNat := by
        have hc := hfeas.2.1; unfold pwq1CardMode at hc; simp [hex, CardFeas] at hc; exact hc
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
        rw [ite_eq_left hcd] at hAvFull
        have hle := pwq_supportCount_le_avail_comp hVcd.2.2 (hfeas.2.2.2 hcd) hcons
        exact Nat.not_lt_of_ge (hcard ▸ hAvFull ▸ hle) hAvLt
      · rw [ite_eq_right hcd] at hAvFull
        have hle := pwq_supportCount_le_avail_std hcons
        exact Nat.not_lt_of_ge (hcard ▸ hAvFull ▸ hle) hAvLt

private theorem inf_tag6_scan_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr compPtr stPtr topPtr : BitVec 64} {compDB minEffB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {clg1 mcnt1 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {kAfter : Val i64 → Val i64 → Val .bool → Expr Val Cont [.bool]}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hRoComp : pwq1HasCompDist st0.flags = true → ∀ mR, R mR →
        ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hMinEff : pwq1HasMinEff st0.flags = true →
        f64IsFinite st0.deltaMin = true ∧ 0 < f64ValRat st0.deltaMin)
    (hCd : compDB = pwq1HasCompDist st0.flags) (hMe : minEffB = pwq1HasMinEff st0.flags)
    (htopL : topR.length = bwenAlign8 P.p) (hcl1L : clg1.length = P.p) (hmc1L : mcnt1.length = 64)
    (hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw j)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hMc0 : ∀ g : Fin 64, (mcnt1.getD g.val 0#64).toNat = 0)
    (hClZero : pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg1.getD c 0#64 = 0#64)
    (hm2 : InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg1 mcnt1 (InfRest st0 sb0 R) m2)
    (hkAfter : ∀ (k1 nAv : BitVec 64) (boxInf : Bool) (clg3 mcnt3 : List (BitVec 64)) (m3 : Mem 64),
      clg3.length = P.p → mcnt3.length = 64 →
      k1.toNat = finCount (fun k : Fin P.p =>
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k == 2#8) →
      (if pwq1HasCompDist st0.flags then
        nAv.toNat = finCount (fun c : Fin st0.nComps.toNat =>
          decide (∃ k : Fin P.p,
            (if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) = c.val ∧
            (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
                1)).raw k ≠ 1#8))
       else nAv.toNat = finCount (fun k : Fin P.p =>
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k != 1#8)) →
      (boxInf = true → ∀ β : RVec P.p,
        PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) β →
        ¬ PwqNodeConsistentRaw
          (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
              1)) β) →
      (∀ g : Fin 64, (mcnt3.getD g.val 0#64).toNat =
        finCount (fun k : Fin P.p =>
          (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
              1)).raw k ==
            BitVec.ofNat 8 (3 + g.val))) →
      InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg3 mcnt3 (InfRest st0 sb0 R) m3 →
      wp Γ Q X (kAfter k1 nAv boxInf) m3) :
    wp Γ Q X (infTag6ScanSlice probPtr compPtr stPtr ps.p compDB minEffB topPtr kAfter) m2 := by
  unfold infTag6ScanSlice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hpEq := hVal.hp; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  -- Loop 3: scan `j < p`
  refine wp_loop_inv (ts := [i64, i64, .bool, i64])
    (fun (k1, nAv, boxInf, jBV, ()) m3 =>
      ∃ (clg3 mcnt3 : List (BitVec 64)), clg3.length = P.p ∧ mcnt3.length = 64 ∧
        jBV.toNat ≤ P.p ∧
        k1.toNat =
          finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
        (if pwq1HasCompDist st0.flags then
          nAv.toNat = finCount (fun c : Fin st0.nComps.toNat =>
            decide (∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = c.val ∧ ndTop.raw k ≠ 1#8)) ∧
          ∀ c < st0.nComps.toNat, clg3.getD c 0#64 =
            if (∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = c ∧ ndTop.raw k ≠ 1#8)
            then 0x3FF0000000000000#64 else 0#64
         else nAv.toNat = finCount (fun k : Fin P.p =>
           decide (k.val < jBV.toNat) && (ndTop.raw k != 1#8))) ∧
        (boxInf = true → ∀ β : RVec P.p,
          PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
          ¬ PwqNodeConsistentRaw ndTop β) ∧
        (∀ g : Fin 64, (mcnt3.getD g.val 0#64).toNat =
          finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat) && (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) ∧
        InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg3 mcnt3 (InfRest st0 sb0 R) m3)
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J3 hJ3 => by
      fsteps_straight
      refine hJ3 (0#64, 0#64, false, 0#64, ()) m2 ⟨clg1, mcnt1, hcl1L, hmc1L, Nat.zero_le _,
        by change 0 =
          finCount (fun k : Fin P.p => decide (k.val < 0) && _); rw [pwq_finCount_lt_zero],
        ?_, fun h => Bool.noConfusion h,
        fun g => by rw [hMc0 g]; change 0 = finCount (fun k : Fin P.p => decide (k.val < 0) && _)
                    rw [pwq_finCount_lt_zero], hm2⟩
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd]
        refine ⟨?_, fun c hc => by
          change clg1.getD c 0#64 = if (∃ k : Fin P.p, k.val < 0 ∧ _) then _ else _
          simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte]; exact hClZero hcd c hc⟩
        have hz : (fun c : Fin st0.nComps.toNat =>
            decide (∃ k : Fin P.p, k.val < 0 ∧ compId k = c.val ∧ ndTop.raw k ≠ 1#8)) =
            fun _ => false := funext fun c => by simp
        change 0 = finCount (fun c : Fin st0.nComps.toNat =>
          decide (∃ k : Fin P.p, k.val < 0 ∧ compId k = c.val ∧ ndTop.raw k ≠ 1#8))
        rw [hz, finCount_false]
      · rw [ite_eq_right hcd]
        change 0 = finCount (fun k : Fin P.p => decide (k.val < 0) && _)
        rw [pwq_finCount_lt_zero])
    (fun J3 (k1, nAv, boxInf, jBV, ()) m3
      ⟨clg3, mcnt3, hcl3L, hmc3L, hjLe, hk1So, hAvSo, hBoxSo, hMpSo, hm3⟩ ih3 => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep6_3.mp hm3)) ?_
    let s := topR[jBV.toNat]'hjTop
    have hsEq : s = ndTop.raw jF := by
      dsimp only [s]; rw [getElem_eq_getD topR 0#8 hjTop rfl]; exact hTopEq jF
    -- Join after `if (s != 1)` updating `(nAv, clg)`
    refine pwq_wp_group_t (ts := [i64]) fun Jav hJav => ?_
    have hAfterAv : ∀ (nAvN : BitVec 64) (clgN : List (BitVec 64)) (m4 : Mem 64),
        clgN.length = P.p →
        (if pwq1HasCompDist st0.flags then
          nAvN.toNat = finCount (fun c : Fin st0.nComps.toNat =>
            decide (∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = c.val ∧ ndTop.raw k ≠ 1#8)) ∧
          ∀ c < st0.nComps.toNat, clgN.getD c 0#64 =
            if (∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = c ∧ ndTop.raw k ≠ 1#8)
            then 0x3FF0000000000000#64 else 0#64
         else nAvN.toNat = finCount (fun k : Fin P.p =>
           decide (k.val < jBV.toNat + 1) && (ndTop.raw k != 1#8))) →
        InfMem probPtr stPtr topPtr ps pb st0 st0 topR clgN mcnt3 (InfRest st0 sb0 R) m4 →
        Jav (nAvN, ()) m4 := fun nAvN clgN m4 hclNL hAvN hm4 => hJav (nAvN, ()) m4 (by
      -- Join after `if (s == 2) ... else if (s >= 3) ...` updating `(k1, boxInf, mcnt)`
      refine pwq_wp_group_t (ts := [i64, .bool]) fun Jkm hJkm => ?_
      have hStep3 : ∀ (k1N : BitVec 64) (boxN : Bool) (mcntN : List (BitVec 64)) (m5 : Mem 64),
          mcntN.length = 64 →
          k1N.toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) →
          (boxN = true → ∀ β : RVec P.p,
            PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            ¬ PwqNodeConsistentRaw ndTop β) →
          (∀ g : Fin 64, (mcntN.getD g.val 0#64).toNat =
            finCount (fun k : Fin P.p =>
              decide (k.val < jBV.toNat + 1) && (ndTop.raw k == BitVec.ofNat 8 (3 + g.val)))) →
          InfMem probPtr stPtr topPtr ps pb st0 st0 topR clgN mcntN (InfRest st0 sb0 R) m5 →
          Jkm (k1N, boxN, ()) m5 := fun k1N boxN mcntN m5 hmcNL hk1N hBoxN hMpN hm5 =>
        hJkm (k1N, boxN, ()) m5 (by
          fsteps_straight
          exact ih3 (k1N, nAvN, boxN, jBV + 1#64, ()) m5
            (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
            ⟨clgN, mcntN, hclNL, hmcNL, hj1 ▸ hjLt, hj1 ▸ hk1N, hj1 ▸ hAvN, hBoxN, hj1 ▸ hMpN, hm5⟩)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hsEq2 => ?_) (fun hsNe2 => ?_)
      · -- `s == 2` (`FIXED1`)
        have h2 : ndTop.raw jF = 2#8 := hsEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hsEq2)
        have hk1B : k1.toNat ≤ P.p := hk1So ▸ finCount_le_card _
        have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
          pwq_bv64_add1
            (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
        have hMpSame : ∀ g : Fin 64, (mcnt3.getD g.val 0#64).toNat =
            finCount (fun k : Fin P.p =>
              decide (k.val < jBV.toNat + 1) && (ndTop.raw k == BitVec.ofNat 8 (3 + g.val))) := by
          intro g; rw [hMpSo g, pwq_finCount_lt_step hjLt]
          have hne : (ndTop.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
            beq_false_of_ne (by rw [h2]; exact (pwq_bv8_3_add_ne g).2.2.1.symm)
          dsimp only [jF] at hne; simp [hne]
        have hk1N : (k1 + 1#64).toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) := by
          rw [hk1Inc, hk1So, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h2; simp [h2]
        fsteps_straight
        refine pwq_wp_group_t (ts := [.bool]) fun Jbx hJbx => ?_
        have hDoneBx : ∀ boxN : Bool,
            (boxN = true → ∀ β : RVec P.p,
              PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
              ¬ PwqNodeConsistentRaw ndTop β) →
            Jbx (boxN, ()) m4 := fun boxN hB =>
          hJbx (boxN, ()) m4 (hStep3 (k1 + 1#64) boxN mcnt3 m4 hmc3L hk1N hB hMpSame hm4)
        refine pwq_wp_jnz_split (fun hMeT => ?_) (fun hMeF => ?_)
        · have hme : pwq1HasMinEff st0.flags = true := hMe ▸ hMeT
          refine pwq_wp_group_t (ts := [.bool]) fun Jme hJme => ?_
          fsteps_straight
          refine wp_prob_ld_i64 11 ps.pLo (sep6_1.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          obtain ⟨Rlo, hRlo⟩ := inf_pull_lo (sep6_1.mp hm4)
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hloL.symm ▸ hjLt) hRlo) ?_
          let loB := pb.loWs[jBV.toNat]'(hVal.hloL.symm ▸ hjLt)
          have hloEq : loB = pb.loWs.getD jF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
          fsteps_straight
          refine wp_st_ld_f64 32 st0.deltaMin (sep6_2.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun hLoGt => ?_) (fun _ => hJme (boxInf,
            ()) m4 (hDoneBx boxInf hBoxSo))
          fsteps_straight
          refine wp_prob_ld_i64 12 ps.pHi (sep6_1.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          obtain ⟨Rhi, hRhi⟩ := inf_pull_hi (sep6_1.mp hm4)
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hhiL.symm ▸ hjLt) hRhi) ?_
          let hiB := pb.hiWs[jBV.toNat]'(hVal.hhiL.symm ▸ hjLt)
          have hhiEq : hiB = pb.hiWs.getD jF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
          fsteps_straight
          refine wp_st_ld_f64 32 st0.deltaMin (sep6_2.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun hHiLt => ?_) (fun _ => hJme (boxInf,
            ()) m4 (hDoneBx boxInf hBoxSo))
          refine hJme (true, ()) m4 (hDoneBx true fun _ β hfeas hcons => ?_)
          exact pwq_box_infeas_minEff
            (getElem_eq_getD pb.loWs 0#64 (hVal.hloL.symm ▸ hjLt) rfl ▸ hVal.hloDec jF)
            (getElem_eq_getD pb.hiWs 0#64 (hVal.hhiL.symm ▸ hjLt) rfl ▸ hVal.hhiDec jF)
            (hMinEff hme).1 hLoGt hHiLt (β jF) (hfeas.1 jF).1 (hfeas.1 jF).2
            ((hfeas.2.2.1 hme jF).resolve_left (hcons.2.1 jF h2))
        · refine pwq_wp_group_t (ts := [.bool]) fun Jz hJz => ?_
          fsteps_straight
          refine wp_prob_ld_i64 11 ps.pLo (sep6_1.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          obtain ⟨Rlo, hRlo⟩ := inf_pull_lo (sep6_1.mp hm4)
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hloL.symm ▸ hjLt) hRlo) ?_
          let loB := pb.loWs[jBV.toNat]'(hVal.hloL.symm ▸ hjLt)
          have hloEq : loB = pb.loWs.getD jF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
          fsteps_straight
          refine pwq_wp_jnz_split (fun hLo0 => ?_) (fun _ => hJz (boxInf,
            ()) m4 (hDoneBx boxInf hBoxSo))
          fsteps_straight
          refine wp_prob_ld_i64 12 ps.pHi (sep6_1.mp hm4) rfl (by decide) rfl ?_
          fsteps_straight
          obtain ⟨Rhi, hRhi⟩ := inf_pull_hi (sep6_1.mp hm4)
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hVal.hhiL.symm ▸ hjLt) hRhi) ?_
          let hiB := pb.hiWs[jBV.toNat]'(hVal.hhiL.symm ▸ hjLt)
          have hhiEq : hiB = pb.hiWs.getD jF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
          fsteps_straight
          refine pwq_wp_jnz_split (fun hHi0 => ?_) (fun _ => hJz (boxInf,
            ()) m4 (hDoneBx boxInf hBoxSo))
          refine hJz (true, ()) m4 (hDoneBx true fun _ β hfeas hcons => ?_)
          exact hcons.2.1 jF h2 (pwq_box_infeas_zero
            (getElem_eq_getD pb.loWs 0#64 (hVal.hloL.symm ▸ hjLt) rfl ▸ hVal.hloDec jF)
            (getElem_eq_getD pb.hiWs 0#64 (hVal.hhiL.symm ▸ hjLt) rfl ▸ hVal.hhiDec jF)
            hLo0 hHi0 (β jF) (hfeas.1 jF).1 (hfeas.1 jF).2)
      · -- `s ≠ 2`
        have hne2 : ndTop.raw jF ≠ 2#8 :=
          hsEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by dsimp only [s] at h; simp [h] at hsNe2)
        have hk1Same : k1.toNat = finCount (fun k : Fin P.p =>
            decide (k.val < jBV.toNat + 1) && (ndTop.raw k == 2#8)) := by
          rw [hk1So, pwq_finCount_lt_step hjLt]
          have hne : (ndTop.raw jF == 2#8) = false := beq_false_of_ne hne2
          dsimp only [jF] at hne; simp [hne]
        refine pwq_wp_group_unit fun Jmp hJmp => ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun hGe3B => ?_) (fun hLt3B => ?_)
        · have hGe3 : 3 ≤ s.toNat := pwq_bv8_ge3_of_uge3_true hGe3B
          let mgBV : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 s - 3#32)
          have hmgSub : mgBV.toNat = s.toNat - 3 := pwq_bv8_sub3_toNat hGe3
          refine pwq_wp_group_unit fun Jmg hJmg => ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun hmgLtB => ?_) (fun hmgGeB => ?_)
          · have hmgLt : mgBV.toNat < 64 := pwq_ult_true_lt hmgLtB
            let g0 : Fin 64 := ⟨mgBV.toNat, hmgLt⟩
            have hrawG0 : ndTop.raw jF = BitVec.ofNat 8 (3 + g0.val) :=
              hsEq ▸ pwq_bv8_of_sub3_eq hGe3 hmgSub.symm
            fsteps_straight
            refine wp_st_ld_i64 16 st0.pMpCnt (sep6_2.mp hm4) rfl (by decide) rfl ?_
            fsteps_straight
            refine wp_st_ld_i64 16 st0.pMpCnt (sep6_2.mp hm4) rfl (by decide) rfl ?_
            fsteps_straight
            refine head_wp_load rfl (pwq_loadVal_u64_bv (hmc3L.symm ▸ hmgLt) (sep6_5.mp hm4)) ?_
            let oldC := mcnt3[mgBV.toNat]'(hmc3L.symm ▸ hmgLt)
            have hOldEq : oldC = mcnt3.getD g0.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
            have hOldB : oldC.toNat ≤ P.p := hOldEq ▸ hMpSo g0 ▸ finCount_le_card _
            have hOldInc : (oldC + 1#64).toNat = oldC.toNat + 1 :=
              pwq_bv64_add1
                (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hOldB hpM) 1) (by decide))
            fsteps_straight
            have hsMc := pwq_store_u64_bv (i := mgBV) (oldC +
                1#64) (hmc3L.symm ▸ hmgLt) (sep6_5.mp hm4)
            refine head_wp_store (val := oldC + 1#64) (addr := st0.pMpCnt + mgBV * 8#64)
              rfl rfl hsMc fun m5 hm5R => ?_
            refine hJmg m5 (hJmp m5 (hStep3 k1 boxInf (mcnt3.set mgBV.toNat (oldC + 1#64)) m5
              (by simp [hmc3L]) hk1Same hBoxSo (fun g => ?_) (sep6_5.mpr hm5R)))
            rw [list_set_getD_eq _ _ _ _ _ (hmc3L.symm ▸ hmgLt)]
            by_cases hgg : g = g0
            · subst hgg; dsimp only [g0]; simp only [↓reduceIte]
              rw [hOldInc, hOldEq, hMpSo g0, pwq_finCount_lt_step hjLt, hrawG0]
              dsimp only [jF, g0]; simp
            · have hneV : g.val ≠ mgBV.toNat := fun hv => hgg (Fin.ext hv)
              have hneT : (ndTop.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
                beq_false_of_ne (fun h => hgg (pwq_bv8_3_add_inj (hrawG0.symm.trans h)).symm)
              simp only [hneV, ↓reduceIte]
              rw [hMpSo g, pwq_finCount_lt_step hjLt]; dsimp only [jF] at hneT; simp [hneT]
          · have hge64 : 64 ≤ s.toNat - 3 := by
              rw [← hmgSub]; exact Nat.le_of_not_lt (pwq_ult_false_not_lt hmgGeB)
            refine hJmg m4
              (hJmp m4 (hStep3 k1 boxInf mcnt3 m4 hmc3L hk1Same hBoxSo (fun g => ?_) hm4))
            rw [hMpSo g, pwq_finCount_lt_step hjLt]
            have hneT : (ndTop.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
              beq_false_of_ne fun h => by
                have h1 := congrArg BitVec.toNat (hsEq.trans h)
                rw [pwq_bv8_3_add_toNat g] at h1
                have : g.val = s.toNat - 3 := by
                  have h2 := congrArg (· - 3) h1; simp at h2; exact h2.symm
                exact Nat.not_lt_of_ge hge64 (this ▸ g.isLt)
            dsimp only [jF] at hneT; simp [hneT]
        · have hLt3 : s.toNat < 3 := pwq_bv8_lt3_of_uge3_false hLt3B
          refine hJmp m4 (hStep3 k1 boxInf mcnt3 m4 hmc3L hk1Same hBoxSo (fun g => ?_) hm4)
          rw [hMpSo g, pwq_finCount_lt_step hjLt]
          have hneT : (ndTop.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
            beq_false_of_ne fun h => by
              have h1 := congrArg BitVec.toNat (hsEq.trans h)
              rw [pwq_bv8_3_add_toNat g] at h1
              exact Nat.not_lt_of_ge (Nat.le_add_right 3 g.val) (h1 ▸ hLt3)
          dsimp only [jF] at hneT; simp [hneT])
    -- Entry of `if (s != 1)`
    fsteps_straight
    refine pwq_wp_jnz_split (fun hsNe1 => ?_) (fun hsEq1 => ?_)
    · have hne1 : ndTop.raw jF ≠ 1#8 :=
        hsEq ▸ pwq_bv8_ne_of_w32_ne (bne_iff_ne.mp hsNe1)
      refine pwq_wp_group_t (ts := [i64]) fun Jcd hJcd => ?_
      refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
      · have hcd : pwq1HasCompDist st0.flags = true := hCd ▸ hCdT
        have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
        rw [ite_eq_left hcd] at hAvSo
        obtain ⟨Rc3, hRc3⟩ := inf_pull_ro hm3 (hRoComp hcd)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hjLt) hRc3) ?_
        let cidBV := compWs[jBV.toNat]'(hcompL hcd ▸ hjLt)
        have hcidEq : cidBV.toNat = compId jF := by
          dsimp only [cidBV, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
        have hcidLtNc : cidBV.toNat < st0.nComps.toNat := hcidEq ▸ hVcd.2.2 jF
        have hcidLtP : cidBV.toNat < P.p := Nat.lt_of_lt_of_le hcidLtNc hVcd.2.1
        refine pwq_wp_group_t (ts := [i64]) fun Jvis hJvis => ?_
        fsteps_straight
        refine wp_st_ld_i64 14 st0.pClG (sep6_2.mp hm3) rfl (by decide) rfl ?_
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hcl3L.symm ▸ hcidLtP) (sep6_4.mp hm3)) ?_
        have hClAt := hAvSo.2 cidBV.toNat hcidLtNc
        have hClEl : clg3[cidBV.toNat]'(hcl3L.symm ▸ hcidLtP) = clg3.getD cidBV.toNat 0#64 :=
          getElem_eq_getD _ 0#64 _ rfl
        fsteps_straight
        refine pwq_wp_jnz_split (fun hEq0 => ?_) (fun hNe0 => ?_)
        · have hNotOld : ¬∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = cidBV.toNat ∧
              ndTop.raw k ≠ 1#8 := fun hex => by
            change fcmpLeaf .eq .d _ 0#64 = true at hEq0
            rw [hClEl, hClAt, ite_eq_left hex] at hEq0
            have hF : fcmpLeaf .eq .d 0x3FF0000000000000#64 0#64 = false := by decide
            rw [hF] at hEq0; cases hEq0
          have hAvB : nAv.toNat ≤ P.p :=
            Nat.le_trans (hAvSo.1 ▸ finCount_le_card _) hVcd.2.1
          have hAvInc : (nAv + 1#64).toNat = nAv.toNat + 1 :=
            pwq_bv64_add1
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hAvB hpM) 1) (by decide))
          fsteps_straight
          refine wp_st_ld_i64 14 st0.pClG (sep6_2.mp hm3) rfl (by decide) rfl ?_
          fsteps_straight
          have hsCl := pwq_store_f64_bv (i := cidBV) 0x3FF0000000000000#64
            (hcl3L.symm ▸ hcidLtP) (sep6_4.mp hm3)
          refine head_wp_store (val := 0x3FF0000000000000#64) (addr := st0.pClG + cidBV * 8#64)
            rfl rfl hsCl fun m4 hm4R => ?_
          refine head_wp_add rfl rfl (head_wp_jump rfl rfl
            (hJvis (nAv + 1#64, ()) m4 (hJcd (nAv + 1#64, ()) m4
              (hAfterAv (nAv + 1#64) (clg3.set cidBV.toNat 0x3FF0000000000000#64) m4
                (by simp [hcl3L]) ?_ (sep6_4.mpr hm4R)))))
          rw [ite_eq_left hcd]
          refine ⟨by rw [hAvInc, hAvSo.1]; exact (inf_comp_avail_step hjLt (hVcd.2.2 jF) hne1
            fun k hk hck => Classical.byContradiction fun hne => hNotOld ⟨k, hk,
              hck.trans hcidEq.symm, hne⟩).symm,
            fun c hc => ?_⟩
          rw [list_set_getD_eq _ _ _ _ _ (hcl3L.symm ▸ hcidLtP)]
          by_cases hcc : c = cidBV.toNat
          · subst hcc
            have hexN : ∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = cidBV.toNat ∧
                ndTop.raw k ≠ 1#8 := ⟨jF, Nat.lt_succ_self _, hcidEq.symm, hne1⟩
            simp [hexN]
          · simp only [hcc, ↓reduceIte]; rw [hAvSo.2 c hc]
            have hiff : (∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) ↔
                (∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) :=
              ⟨fun ⟨k, hk, hck, hne⟩ => ⟨k, Nat.lt_succ_of_lt hk, hck, hne⟩,
               fun ⟨k, hk, hck, hne⟩ => by
                 by_cases hkj : k.val = jBV.toNat
                 · have hkf : k = jF := Fin.ext hkj; subst hkf
                   exact absurd (hck.symm.trans hcidEq.symm) hcc
                 · exact ⟨k, pwq_n_lt_succ_ne hk hkj, hck, hne⟩⟩
            simp [hiff]
        · have hWasOld : ∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = cidBV.toNat ∧
              ndTop.raw k ≠ 1#8 := Classical.byContradiction fun hnot => by
            change fcmpLeaf .eq .d _ 0#64 = false at hNe0
            rw [hClEl, hClAt, ite_eq_right hnot] at hNe0
            have hT : fcmpLeaf .eq .d 0#64 0#64 = true := by decide
            rw [hT] at hNe0; cases hNe0
          refine hJvis (nAv, ()) m3 (hJcd (nAv, ()) m3 (hAfterAv nAv clg3 m3 hcl3L ?_ hm3))
          rw [ite_eq_left hcd]
          refine ⟨by rw [hAvSo.1]; exact (inf_comp_avail_same hjLt (Or.inr (by
              obtain ⟨k, hk, hck, hne⟩ := hWasOld; exact ⟨k, hk, hck.trans hcidEq, hne⟩))).symm,
            fun c hc => ?_⟩
          rw [hAvSo.2 c hc]
          have hiff : (∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) ↔
              (∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) :=
            ⟨fun ⟨k, hk, hck, hne⟩ => ⟨k, Nat.lt_succ_of_lt hk, hck, hne⟩,
             fun ⟨k, hk, hck, hne⟩ => by
               by_cases hkj : k.val = jBV.toNat
               · have hkf : k = jF := Fin.ext hkj; subst hkf
                 rw [← hck, ← hcidEq]; exact hWasOld
               · exact ⟨k, pwq_n_lt_succ_ne hk hkj, hck, hne⟩⟩
          simp [hiff]
      · have hcd : pwq1HasCompDist st0.flags = false := hCd ▸ hCdF
        have hcdN : ¬(pwq1HasCompDist st0.flags = true) := by rw [hcd]; decide
        rw [ite_eq_right hcdN] at hAvSo
        have hAvB : nAv.toNat ≤ P.p := hAvSo ▸ finCount_le_card _
        have hAvInc : (nAv + 1#64).toNat = nAv.toNat + 1 :=
          pwq_bv64_add1
            (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hAvB hpM) 1) (by decide))
        refine head_wp_add rfl rfl (head_wp_jump rfl rfl
          (hJcd (nAv + 1#64, ()) m3 (hAfterAv (nAv + 1#64) clg3 m3 hcl3L ?_ hm3)))
        rw [ite_eq_right hcdN, hAvInc, hAvSo, pwq_finCount_lt_step hjLt]
        have hne : (ndTop.raw jF != 1#8) = true := bne_iff_ne.mpr hne1
        dsimp only [jF] at hne; simp [hne]
    · have h1 : ndTop.raw jF = 1#8 := hsEq ▸ pwq_bv8_eq_of_w32_eq
        (Classical.byContradiction fun hne => Bool.noConfusion
          ((bne_iff_ne.mpr hne).symm.trans hsEq1))
      refine hAfterAv nAv clg3 m3 hcl3L ?_ hm3
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd] at hAvSo ⊢
        refine ⟨by rw [hAvSo.1]; exact (inf_comp_avail_same hjLt (Or.inl h1)).symm, fun c hc => ?_⟩
        rw [hAvSo.2 c hc]
        have hiff : (∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) ↔
            (∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = c ∧ ndTop.raw k ≠ 1#8) :=
          ⟨fun ⟨k, hk, hck, hne⟩ => ⟨k, Nat.lt_succ_of_lt hk, hck, hne⟩,
           fun ⟨k, hk, hck, hne⟩ => by
             by_cases hkj : k.val = jBV.toNat
             · have hkf : k = jF := Fin.ext hkj; subst hkf; exact absurd h1 hne
             · exact ⟨k, pwq_n_lt_succ_ne hk hkj, hck, hne⟩⟩
        simp [hiff]
      · rw [ite_eq_right hcd] at hAvSo ⊢
        rw [hAvSo, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h1; simp [h1]
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    rw [hjDone, pwq_finCount_lt_full] at hk1So
    refine hkAfter k1 nAv boxInf clg3 mcnt3 m3 hcl3L hmc3L hk1So ?_ hBoxSo
      (fun g => by have h := hMpSo g; rwa [hjDone, pwq_finCount_lt_full] at h) hm3
    by_cases hcd : pwq1HasCompDist st0.flags = true
    · rw [ite_eq_left hcd] at hAvSo ⊢; rw [hAvSo.1, hjDone]
      congr 1; funext c; apply decide_eq_decide.mpr
      exact ⟨fun ⟨k, _, hc, hn⟩ => ⟨k, hc, hn⟩, fun ⟨k, hc, hn⟩ => ⟨k, k.isLt, hc, hn⟩⟩
    · rw [ite_eq_right hcd] at hAvSo ⊢; rwa [hjDone, pwq_finCount_lt_full] at hAvSo

theorem inf_tag6_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr compPtr stPtr topPtr mm0 : BitVec 64} {exactKB compDB minEffB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hRoComp : pwq1HasCompDist st0.flags = true → ∀ mR, R mR →
        ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsp0 : 0 < st0.sp.toNat) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hMinEff : pwq1HasMinEff st0.flags = true →
        f64IsFinite st0.deltaMin = true ∧ 0 < f64ValRat st0.deltaMin)
    (hEx : exactKB = pwq1HasExactK st0.flags) (hCd : compDB = pwq1HasCompDist st0.flags)
    (hMe : minEffB = pwq1HasMinEff st0.flags)
    (htopL : topR.length = bwenAlign8 P.p) (htopPtr : topPtr = st0.pStackAssign +
        (st0.sp - 1#64) * st0.stride)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw j)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hm : InfMem probPtr stPtr topPtr ps pb st0 st0 topR sb0.clGWs sb0.mpCntWs
      (InfRest st0 sb0 R) m)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (infTag6InitSlice stPtr compDB
      (infTag6ScanSlice probPtr compPtr stPtr ps.p compDB minEffB topPtr
        (fun k1 nAv boxInf => infTag6TailSlice stPtr st0.cardK exactKB mm0 k1 nAv boxInf))) m := by
  unfold infTag6InitSlice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hpEq := hVal.hp; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → False) → Q (ok, ()) m' :=
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' hF =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' (fun ht => False.elim (hF ht))
  -- Loop 1: zero `mp_cnt[0..63]`
  refine wp_loop_inv (ts := [i64])
    (fun (gBV, ()) m1 =>
      ∃ mcnt1 : List (BitVec 64), mcnt1.length = 64 ∧ gBV.toNat ≤ 64 ∧
        (∀ g : Fin 64, g.val < gBV.toNat → (mcnt1.getD g.val 0#64).toNat = 0) ∧
        InfMem probPtr stPtr topPtr ps pb st0 st0 topR sb0.clGWs mcnt1 (InfRest st0 sb0 R) m1)
    (fun (gBV, ()) _ => 64 - gBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) m ⟨sb0.mpCntWs, hsbWf.2.2.2.2.2.2.2.2.2.1, Nat.zero_le _,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩)
    (fun J1 (gBV, ()) m1 ⟨mcnt1, hmc1L, hgLe, hZeroSo, hm1⟩ ih1 => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := pwq_ult_true_lt hgUlt
    have hg1 : (gBV + 1#64).toNat = gBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    fsteps_straight
    refine wp_st_ld_i64 16 st0.pMpCnt (sep6_2.mp hm1) rfl (by decide) rfl ?_
    fsteps_straight
    have hs := pwq_store_u64_bv (i := gBV) 0#64 (hmc1L.symm ▸ hgLt) (sep6_5.mp hm1)
    refine head_wp_store (val := 0#64) (addr := st0.pMpCnt +
        gBV * 8#64) rfl rfl hs fun m2 hm2R => ?_
    fsteps_straight
    refine ih1 (gBV + 1#64, ()) m2 (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
      ⟨mcnt1.set gBV.toNat 0#64, by simp [hmc1L], hg1 ▸ hgLt, fun g hg => ?_, sep6_5.mpr hm2R⟩
    rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ (hmc1L.symm ▸ hgLt)]
    by_cases hgg : g.val = gBV.toNat
    · simp [hgg]
    · simp [hgg]; exact hZeroSo g (pwq_n_lt_succ_ne hg hgg)
  · have hgDone : gBV.toNat = 64 :=
      Nat.le_antisymm hgLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hgNot))
    have hMc0 : ∀ g : Fin 64, (mcnt1.getD g.val 0#64).toNat = 0 :=
      fun g => hZeroSo g (by rw [hgDone]; exact g.isLt)
    -- Optional Loop 2: `if (comp_d) { while (c < n_comps) cl_g[c] = 0.0; }`
    refine pwq_wp_group_unit fun Jcl0 hJcl0 => ?_
    have hAfterCl0 : ∀ (clg1 : List (BitVec 64)) (m2 : Mem 64), clg1.length = P.p →
        (pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat, clg1.getD c 0#64 = 0#64) →
        InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg1 mcnt1 (InfRest st0 sb0 R) m2 →
        Jcl0 () m2 := fun clg1 m2 hcl1L hClZero hm2 => hJcl0 m2
      (inf_tag6_scan_wp hVal hRoComp hcompL hMinEff hCd hMe htopL hcl1L hmc1L hTopEq hValid hMc0
        hClZero hm2 fun k1 nAv boxInf clg3 mcnt3 m3 hcl3L hmc3L hk1F hAvF hBoxF hMpF hm3 =>
        inf_tag6_tail_wp hpM hsbWf hStrEq hsp0 hSpLe hMdLe hEx htopL hcl3L hmc3L htopPtr hmm0Eq
          hValid hInv0 hk1F hAvF hBoxF hMpF hm3 hQ)
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF =>
      hAfterCl0 sb0.clGWs m1 hsbWf.2.2.2.2.2.2.2.1
        (fun h => by rw [show pwq1HasCompDist st0.flags = false from hCd ▸ hCdF] at h; cases h) hm1)
    have hcd : pwq1HasCompDist st0.flags = true := hCd ▸ hCdT
    have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
    have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
    refine wp_loop_inv (ts := [i64])
      (fun (cBV, ()) m2 =>
        ∃ clg2 : List (BitVec 64), clg2.length = P.p ∧ cBV.toNat ≤ st0.nComps.toNat ∧
          (∀ c < cBV.toNat, clg2.getD c 0#64 = 0#64) ∧
          InfMem probPtr stPtr topPtr ps pb st0 st0 topR clg2 mcnt1 (InfRest st0 sb0 R) m2)
      (fun (cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (0#64, ()) m1 ⟨sb0.clGWs, hsbWf.2.2.2.2.2.2.2.1, Nat.zero_le _,
          fun _ hc => absurd hc (Nat.not_lt_zero _), hm1⟩)
      (fun J2 (cBV, ()) m2 ⟨clg2, hcl2L, hcLe, hClZ, hm2⟩ ih2 => ?_)
    fsteps_straight
    refine wp_st_ld_i64 25 st0.nComps (sep6_2.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hcUlt => ?_) (fun hcNot => ?_)
    · have hcLt : cBV.toNat < st0.nComps.toNat := pwq_ult_true_lt hcUlt
      have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLe
      have hc1 : (cBV + 1#64).toNat = cBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcLtP 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      fsteps_straight
      refine wp_st_ld_i64 14 st0.pClG (sep6_2.mp hm2) rfl (by decide) rfl ?_
      fsteps_straight
      have hs := pwq_store_f64_bv (i := cBV) 0#64 (hcl2L.symm ▸ hcLtP) (sep6_4.mp hm2)
      refine head_wp_store (val := 0#64) (addr := st0.pClG +
          cBV * 8#64) rfl rfl hs fun m3 hm3R => ?_
      fsteps_straight
      refine ih2 (cBV + 1#64, ()) m3 (by dsimp only; rw [hc1]; exact pwq_n_sub_succ_lt hcLt)
        ⟨clg2.set cBV.toNat 0#64, by simp [hcl2L], hc1 ▸ hcLt, fun c hc => ?_, sep6_4.mpr hm3R⟩
      rw [hc1] at hc; rw [list_set_getD_eq _ _ _ _ _ (hcl2L.symm ▸ hcLtP)]
      by_cases hcc : c = cBV.toNat
      · simp [hcc]
      · simp [hcc]; exact hClZ c (pwq_n_lt_succ_ne hc hcc)
    · have hcDone : cBV.toNat = st0.nComps.toNat :=
        Nat.le_antisymm hcLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hcNot))
      exact hAfterCl0 clg2 m2 hcl2L (fun _ c hc => hClZ c (hcDone ▸ hc)) hm2

theorem inf_tag7_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr mm0 : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpEq : ps.p.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsp0 : 0 < st0.sp.toNat) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htopL : topR.length = bwenAlign8 P.p) (htopPtr : topPtr = st0.pStackAssign +
        (st0.sp - 1#64) * st0.stride)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw j)
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hm : InfMem probPtr stPtr topPtr ps pb st0 st0 topR sb0.clGWs sb0.mpCntWs
      (InfRest st0 sb0 R) m)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (infTag7Slice stPtr ps.p st0.cardK topPtr mm0) m := by
  unfold infTag7Slice
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → False) → Q (ok, ()) m' :=
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' hF =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' (fun ht => False.elim (hF ht))
  refine wp_loop_inv (ts := [i64, i64])
    (fun (mpAct, gBV, ()) m1 => m1 = m ∧ gBV.toNat ≤ 64 ∧ mpAct.toNat = infMpCnt ndTop.mm gBV.toNat)
    (fun (_, gBV, ()) _ => 64 - gBV.toNat)
    (fun J1 hJ1 => by fsteps_straight; exact hJ1 (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _,
      (infMpCnt_zero _).symm⟩)
    (fun J1 (mpAct, gBV, ()) m1 ⟨hm1, hgLe, hMpSo⟩ ih1 => ?_)
  subst m1
  fsteps_straight
  refine pwq_wp_jnz_split (fun hgUlt => ?_) (fun hgNot => ?_)
  · have hgLt : gBV.toNat < 64 := pwq_ult_true_lt hgUlt
    have hg1 : (gBV + 1#64).toNat = gBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right hgLt 1) (by decide))
    have hsh : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
    refine pwq_wp_group_t (ts := [i64]) fun J1s hJ1s => ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hBitNe0 => ?_) (fun hBitEq0 => ?_)
    · have hBit1 : ((ndTop.mm >>> gBV.toNat) &&& 1#64) = 1#64 := by
        have h1 := bne_iff_ne.mp hBitNe0
        change ((mm0 >>> (gBV.toNat % 64)) &&& 1#64) ≠ 0#64 at h1
        rw [hsh, hmm0Eq] at h1; exact pwq_bit_test_ne_zero_iff.mp h1
      have hMpInc : (mpAct + 1#64).toNat = mpAct.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (by rw [hMpSo]; unfold infMpCnt; exact finCount_le_card _) 1) (by decide))
      fsteps_straight
      exact ih1 (mpAct + 1#64, gBV +
          1#64, ()) m (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
        ⟨rfl, hg1 ▸ hgLt, by rw [hg1, hMpInc, hMpSo, infMpCnt_step hgLt, beq_iff_eq.mpr hBit1]; rfl⟩
    · have hBit0 : (((ndTop.mm >>> gBV.toNat) &&& 1#64) == 1#64) = false := by
        have hz : ((ndTop.mm >>> gBV.toNat) &&& 1#64) = 0#64 := by
          have := pwq_bv64_eq_of_bne_false hBitEq0; rwa [hsh, hmm0Eq] at this
        rw [hz]; rfl
      refine hJ1s (mpAct, ()) m (by
        fsteps_straight
        exact ih1 (mpAct, gBV + 1#64, ()) m (by dsimp only; rw [hg1]; exact pwq_n_sub_succ_lt hgLt)
          ⟨rfl, hg1 ▸ hgLt, by rw [hg1, infMpCnt_step hgLt, hBit0]; exact hMpSo⟩)
  · have hgDone : gBV.toNat = 64 :=
      Nat.le_antisymm hgLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hgNot))
    rw [hgDone, infMpCnt_full] at hMpSo
    refine wp_loop_inv (ts := [i64, i64])
      (fun (k1, jBV, ()) m2 => m2 = m ∧ jBV.toNat ≤ P.p ∧
        k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)))
      (fun (_, jBV, ()) _ => P.p - jBV.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _,
          by change 0 =
            finCount (fun k : Fin P.p => decide (k.val < 0) && _); rw [pwq_finCount_lt_zero]⟩)
      (fun J2 (k1, jBV, ()) m2 ⟨hm2, hjLe, hk1So⟩ ih2 => ?_)
    subst m2
    fsteps_straight
    refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
    · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
      have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
      have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      refine pwq_wp_group_t (ts := [i64]) fun J2s hJ2s => ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep6_3.mp hm)) ?_
      have htEq : topR[jBV.toNat]'hjTop = ndTop.raw ⟨jBV.toNat, hjLt⟩ := by
        rw [getElem_eq_getD topR 0#8 hjTop rfl]; exact hTopEq ⟨jBV.toNat, hjLt⟩
      fsteps_straight
      refine pwq_wp_jnz_split (fun hEq2 => ?_) (fun hNe2 => ?_)
      · have h2 : ndTop.raw ⟨jBV.toNat, hjLt⟩ = 2#8 :=
          htEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEq2)
        have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
            (Nat.le_trans (hk1So ▸ finCount_le_card _) hpM) 1) (by decide))
        fsteps_straight
        exact ih2 (k1 + 1#64, jBV +
            1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
          ⟨rfl, hj1 ▸ hjLt, by rw [hj1, hk1Inc, hk1So, pwq_finCount_lt_step hjLt]; simp [h2]⟩
      · have hne : (ndTop.raw ⟨jBV.toNat, hjLt⟩ == 2#8) = false :=
          beq_false_of_ne (htEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe2))
        refine hJ2s (k1, ()) m (by
          fsteps_straight
          exact ih2 (k1, jBV + 1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
            ⟨rfl, hj1 ▸ hjLt, by rw [hj1, hk1So, pwq_finCount_lt_step hjLt]; simp [hne]⟩)
    · have hjDone : jBV.toNat = P.p :=
        Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
      rw [hjDone, pwq_finCount_lt_full] at hk1So
      have hSumToNat : (k1 + mpAct).toNat = k1.toNat + mpAct.toNat :=
        pwq_bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add (hk1So ▸ finCount_le_card _)
          (hMpSo ▸ finCount_le_card _))
            (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 64) (by decide)))
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ =>
        inf_err_ret hsbWf htopL hsbWf.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1 hspm1 hSpLe
          hspM1Lt hStrEq hProdLt htopPtr hm hQErr) (fun hEqK => ?_)
      have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
          finCount (fun g : Fin 64 => ((ndTop.mm >>> g.val) &&& 1#64) == 1#64) =
            st0.cardK.toNat := by
        rw [← hk1So, ← hMpSo, ← hSumToNat, pwq_bv64_eq_of_bne_false hEqK]
      -- Loop 3: set `UNDEC -> FIXED0`
      refine wp_loop_inv (ts := [i64])
        (fun (j2BV, ()) m3 =>
          ∃ top3 : List (BitVec 8), top3.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
            (∀ k : Fin P.p, top3.getD k.val 0#8 =
              if k.val < j2BV.toNat ∧ ndTop.raw k = 0#8 then 1#8 else ndTop.raw k) ∧
            InfMem probPtr stPtr topPtr ps pb st0 st0 top3 sb0.clGWs sb0.mpCntWs
              (InfRest st0 sb0 R) m3)
        (fun (j2BV, ()) _ => P.p - j2BV.toNat)
        (fun J3 hJ3 => by
          fsteps_straight
          exact hJ3 (0#64, ()) m ⟨topR, htopL, Nat.zero_le _, fun k => by
            change topR.getD k.val 0#8 = if k.val < 0 ∧ _ then _ else _
            simp only [Nat.not_lt_zero, false_and, ↓reduceIte]; exact hTopEq k, hm⟩)
        (fun J3 (j2BV, ()) m3 ⟨top3, htop3L, hj2Le, htop3At, hm3⟩ ih3 => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hj2Ult => ?_) (fun hj2Not => ?_)
      · have hj2Lt : j2BV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hj2Ult
        let j2F : Fin P.p := ⟨j2BV.toNat, hj2Lt⟩
        have hj2Top : j2BV.toNat < top3.length := htop3L.symm ▸ Nat.lt_of_lt_of_le hj2Lt hStrGe
        have hj21 : (j2BV + 1#64).toNat = j2BV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj2Lt 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        have ht3Eq : top3[j2BV.toNat]'hj2Top = ndTop.raw j2F := by
          rw [getElem_eq_getD top3 0#8 hj2Top rfl, htop3At j2F]; dsimp only [j2F]; simp
        refine pwq_wp_group_unit fun J3s hJ3s => ?_
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hj2Top (sep6_3.mp hm3)) ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun hIs0 => ?_) (fun hNe0 => ?_)
        · have h0 : ndTop.raw j2F = 0#8 := ht3Eq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hIs0)
          fsteps_straight
          have hs := pwq_store_i8_bv (i := j2BV) 1#8 hj2Top (sep6_3.mp hm3)
          refine head_wp_store (val := 1#8) (addr := topPtr + j2BV) rfl rfl hs fun m4 hm4R => ?_
          refine hJ3s m4 (by
            fsteps_straight
            refine ih3 (j2BV +
                1#64, ()) m4 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
              ⟨top3.set j2BV.toNat 1#8, by simp [htop3L], hj21 ▸ hj2Lt, fun k => ?_,
                sep6_3.mpr hm4R⟩
            rw [hj21, list_set_getD_eq top3 0#8 j2BV.toNat k.val 1#8 hj2Top]
            by_cases hkj : k.val = j2BV.toNat
            · have hkf : k = j2F := Fin.ext hkj; subst hkf
              rw [show ndTop.raw j2F = 0#8 from h0]; dsimp only [j2F]
              simp only [Nat.lt_succ_self, and_self, ↓reduceIte]
            · simp only [hkj, ↓reduceIte]; rw [htop3At k]
              by_cases hlt : k.val < j2BV.toNat
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hnl : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                simp [hlt, hnl])
        · have hne0 : ndTop.raw j2F ≠ 0#8 :=
            ht3Eq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe0)
          refine hJ3s m3 (by
            fsteps_straight
            refine ih3 (j2BV +
                1#64, ()) m3 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
              ⟨top3, htop3L, hj21 ▸ hj2Lt, fun k => ?_, hm3⟩
            rw [hj21, htop3At k]
            by_cases hkj : k.val = j2BV.toNat
            · have hkf : k = j2F := Fin.ext hkj; subst hkf; simp [hne0]
            · by_cases hlt : k.val < j2BV.toNat
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hnl : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                simp [hlt, hnl])
      · have hj2Done : j2BV.toNat = P.p :=
          Nat.le_antisymm hj2Le (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hj2Not))
        let saF := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ top3 ++
          sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
        have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
          (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htop3L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
        have hsaFL : saF.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
          dsimp only [saF]; rw [← hspm1]; exact hre.1
        have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
            { sb0 with stackAssignBs := saF } :=
          ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsaFL,
           hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
           hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
           hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
        refine head_wp_ret rfl (hQ true st0 { sb0 with stackAssignBs := saF } m3
          (pwqPtEq_refl st0) rfl rfl rfl rfl hSpLe rfl rfl rfl rfl hsbFWf
          (inf_pack
            (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htop3L hspm1 hspM1Lt hStrEq hProdLt htopPtr hm3)
          fun _ => ?_)
        have hConsF := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
          (sa := saF) (sm := sb0.stackMmWs) hsp0
        have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF sb0.stackMmWs (st0.sp.toNat - 1) =
            decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
                1) :=
          pwq_decodeStack_congr (st0.sp.toNat - 1)
            (fun r hr j => by
              have h := hre.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
              rw [hspm1, ite_eq_right (Nat.ne_of_lt hr)] at h; exact h)
            (fun _ _ => rfl)
        dsimp only; rw [hStrEq, hConsF, hRestEq]
        refine pwq_poolInv_collapse0 hInv0 hFull rfl fun j => ?_
        unfold decodePwqNode; dsimp only [saF]
        have h := hre.2.1 (st0.sp.toNat - 1) hspM1Lt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
        rw [hspm1, ite_eq_left rfl] at h; rw [h]
        have h3 := htop3At j; rw [hj2Done] at h3
        dsimp only [ndTop, decodePwqNode] at h3; simpa [j.isLt] using h3

theorem inf_tag8_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr topPtr mm0 : BitVec 64} {exactKB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {topR : List (BitVec 8)} {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpEq : ps.p.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsp0 : 0 < st0.sp.toNat) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2) (hEx : exactKB = pwq1HasExactK st0.flags)
    (htopL : topR.length = bwenAlign8 P.p) (htopPtr : topPtr = st0.pStackAssign +
        (st0.sp - 1#64) * st0.stride)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw j)
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hm : InfMem probPtr stPtr topPtr ps pb st0 st0 topR sb0.clGWs sb0.mpCntWs
      (InfRest st0 sb0 R) m)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (infTag8Slice stPtr ps.p st0.cardK exactKB topPtr mm0) m := by
  unfold infTag8Slice
  let ndTop := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → False) → Q (ok, ()) m' :=
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' hF =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hm' (fun ht => False.elim (hF ht))
  have hErr8 : wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm 8#64) (.var a.1) (.ret (.imm false, ()))) m :=
    inf_err_ret hsbWf htopL hsbWf.2.2.2.2.2.2.2.1 hsbWf.2.2.2.2.2.2.2.2.2.1 hspm1 hSpLe hspM1Lt
      hStrEq hProdLt htopPtr hm hQErr
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m hErr8
  refine pwq_wp_jnz_split (fun hExT => ?_) (fun _ => hE8)
  have hex : pwq1HasExactK st0.flags = true := hEx ▸ hExT
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hmm0B => ?_)
  have hmmZ : ndTop.mm = 0#64 := by
    dsimp only [ndTop, decodePwqNode]; rw [← hmm0Eq]; exact pwq_bv64_eq_of_bne_false hmm0B
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (k1, nUnd, jBV, ()) m1 => m1 = m ∧ jBV.toNat ≤ P.p ∧
      k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
      nUnd.toNat =
        finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) && (ndTop.raw k == 0#8)) ∧
      ∀ k : Fin P.p, k.val < jBV.toNat → ndTop.raw k = 0#8 ∨ ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8)
    (fun (_, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, 0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _,
        by change 0 =
          finCount (fun k : Fin P.p => decide (k.val < 0) && _); rw [pwq_finCount_lt_zero],
        by change 0 =
          finCount (fun k : Fin P.p => decide (k.val < 0) && _); rw [pwq_finCount_lt_zero],
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J1 (k1, nUnd, jBV, ()) m1 ⟨hm1, hjLe, hk1So, hUndSo, hNoMpSo⟩ ih1 => ?_)
  subst m1
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    refine pwq_wp_group_t (ts := [i64, i64]) fun J1s hJ1s => ?_
    have hStep1 : ∀ k1N uN : BitVec 64,
        k1N.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat +
            1) && (ndTop.raw k == 2#8)) →
        uN.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat +
            1) && (ndTop.raw k == 0#8)) →
        (ndTop.raw jF = 0#8 ∨ ndTop.raw jF = 1#8 ∨ ndTop.raw jF = 2#8) →
        J1s (k1N, uN, ()) m := fun k1N uN hkN huN h012 => hJ1s (k1N, uN, ()) m (by
      fsteps_straight
      refine ih1 (k1N, uN, jBV + 1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
        ⟨rfl, hj1 ▸ hjLt, hj1 ▸ hkN, hj1 ▸ huN, fun k hk => ?_⟩
      rw [hj1] at hk
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; exact h012
      · exact hNoMpSo k (pwq_n_lt_succ_ne hk hkj))
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep6_3.mp hm)) ?_
    have htEq : topR[jBV.toNat]'hjTop = ndTop.raw jF := by
      rw [getElem_eq_getD topR 0#8 hjTop rfl]; exact hTopEq jF
    fsteps_straight
    refine pwq_wp_jnz_split (fun hEq2 => ?_) (fun hNe2 => ?_)
    · have h2 : ndTop.raw jF = 2#8 := htEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEq2)
      have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.le_trans (hk1So ▸ finCount_le_card _) hpM) 1) (by decide))
      fsteps_straight
      refine ih1 (k1 + 1#64, nUnd, jBV +
          1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
        ⟨rfl, hj1 ▸ hjLt,
         by rw [hj1, hk1Inc, hk1So, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h2; simp [h2],
         by rw [hj1, hUndSo, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h2; simp [h2],
         fun k hk => by
           rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
           · have hkf : k = jF := Fin.ext hkj; subst hkf; exact Or.inr (Or.inr h2)
           · exact hNoMpSo k (pwq_n_lt_succ_ne hk hkj)⟩
    · have hne2 : ndTop.raw jF ≠ 2#8 :=
        htEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe2)
      refine pwq_wp_group_t (ts := [i64]) fun J1b hJ1b => ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep6_3.mp hm)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hEq0 => ?_) (fun hNe0 => ?_)
      · have h0 : ndTop.raw jF = 0#8 := htEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEq0)
        have huInc : (nUnd + 1#64).toNat = nUnd.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
            (Nat.le_trans (hUndSo ▸ finCount_le_card _) hpM) 1) (by decide))
        fsteps_straight
        refine ih1 (k1, nUnd + 1#64, jBV +
            1#64, ()) m (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
          ⟨rfl, hj1 ▸ hjLt,
           by rw [hj1, hk1So, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h0; simp [h0],
           by rw [hj1, huInc, hUndSo, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h0; simp [h0],
           fun k hk => by
             rw [hj1] at hk; by_cases hkj : k.val = jBV.toNat
             · have hkf : k = jF := Fin.ext hkj; subst hkf; exact Or.inl h0
             · exact hNoMpSo k (pwq_n_lt_succ_ne hk hkj)⟩
      · have hne0 : ndTop.raw jF ≠ 0#8 :=
          htEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe0)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep6_3.mp hm)) ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => hErr8) (fun hLt3B => ?_)
        have h1 : ndTop.raw jF = 1#8 :=
          pwq_bv8_eq1_of_lt3 (htEq ▸ pwq_bv8_lt3_of_uge3_false hLt3B) hne0 hne2
        exact hJ1b (nUnd, ()) m (hStep1 k1 nUnd
          (by rw [hk1So, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h1; simp [h1])
          (by rw [hUndSo,
            pwq_finCount_lt_step hjLt]; dsimp only [jF] at h1; simp [h1]) (Or.inr (Or.inl h1)))
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    rw [hjDone, pwq_finCount_lt_full] at hk1So hUndSo
    have hSumToNat : (k1 + nUnd).toNat = k1.toNat + nUnd.toNat :=
      pwq_bv64_add_toNat
        (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans (hk1So ▸ finCount_le_card _) hpM)
        (Nat.le_trans (hUndSo ▸ finCount_le_card _) hpM)) (by decide))
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hErr8) (fun hEqK => ?_)
    have hFull : finCount (fun k : Fin P.p => ndTop.raw k == 2#8) +
        finCount (fun k : Fin P.p => ndTop.raw k == 0#8) = st0.cardK.toNat := by
      rw [← hk1So, ← hUndSo, ← hSumToNat, pwq_bv64_eq_of_bne_false hEqK]
    -- Loop 2: set `UNDEC -> FIXED1`
    refine wp_loop_inv (ts := [i64])
      (fun (j2BV, ()) m2 =>
        ∃ top2 : List (BitVec 8), top2.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
          (∀ k : Fin P.p, top2.getD k.val 0#8 =
            if k.val < j2BV.toNat ∧ ndTop.raw k = 0#8 then 2#8 else ndTop.raw k) ∧
          InfMem probPtr stPtr topPtr ps pb st0 st0 top2 sb0.clGWs sb0.mpCntWs
            (InfRest st0 sb0 R) m2)
      (fun (j2BV, ()) _ => P.p - j2BV.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (0#64, ()) m ⟨topR, htopL, Nat.zero_le _, fun k => by
          change topR.getD k.val 0#8 = if k.val < 0 ∧ _ then _ else _
          simp only [Nat.not_lt_zero, false_and, ↓reduceIte]; exact hTopEq k, hm⟩)
      (fun J2 (j2BV, ()) m2 ⟨top2, htop2L, hj2Le, htop2At, hm2⟩ ih2 => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hj2Ult => ?_) (fun hj2Not => ?_)
    · have hj2Lt : j2BV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hj2Ult
      let j2F : Fin P.p := ⟨j2BV.toNat, hj2Lt⟩
      have hj2Top : j2BV.toNat < top2.length := htop2L.symm ▸ Nat.lt_of_lt_of_le hj2Lt hStrGe
      have hj21 : (j2BV + 1#64).toNat = j2BV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj2Lt 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      have ht2Eq : top2[j2BV.toNat]'hj2Top = ndTop.raw j2F := by
        rw [getElem_eq_getD top2 0#8 hj2Top rfl, htop2At j2F]; dsimp only [j2F]; simp
      refine pwq_wp_group_unit fun J2s hJ2s => ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hj2Top (sep6_3.mp hm2)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hIs0 => ?_) (fun hNe0 => ?_)
      · have h0 : ndTop.raw j2F = 0#8 := ht2Eq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hIs0)
        fsteps_straight
        have hs := pwq_store_i8_bv (i := j2BV) 2#8 hj2Top (sep6_3.mp hm2)
        refine head_wp_store (val := 2#8) (addr := topPtr + j2BV) rfl rfl hs fun m3 hm3R => ?_
        refine hJ2s m3 (by
          fsteps_straight
          refine ih2 (j2BV + 1#64, ()) m3 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
            ⟨top2.set j2BV.toNat 2#8, by simp [htop2L], hj21 ▸ hj2Lt, fun k => ?_, sep6_3.mpr hm3R⟩
          rw [hj21, list_set_getD_eq top2 0#8 j2BV.toNat k.val 2#8 hj2Top]
          by_cases hkj : k.val = j2BV.toNat
          · have hkf : k = j2F := Fin.ext hkj; subst hkf
            rw [show ndTop.raw j2F = 0#8 from h0]; dsimp only [j2F]
            simp only [Nat.lt_succ_self, and_self, ↓reduceIte]
          · simp only [hkj, ↓reduceIte]; rw [htop2At k]
            by_cases hlt : k.val < j2BV.toNat
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnl : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl])
      · have hne0 : ndTop.raw j2F ≠ 0#8 :=
          ht2Eq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe0)
        refine hJ2s m2 (by
          fsteps_straight
          refine ih2 (j2BV + 1#64, ()) m2 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
            ⟨top2, htop2L, hj21 ▸ hj2Lt, fun k => ?_, hm2⟩
          rw [hj21, htop2At k]
          by_cases hkj : k.val = j2BV.toNat
          · have hkf : k = j2F := Fin.ext hkj; subst hkf; simp [hne0]
          · by_cases hlt : k.val < j2BV.toNat
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnl : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl])
    · have hj2Done : j2BV.toNat = P.p :=
        Nat.le_antisymm hj2Le (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hj2Not))
      let saF := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ top2 ++
        sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
      have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htop2L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
      have hsaFL : saF.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
        dsimp only [saF]; rw [← hspm1]; exact hre.1
      have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
          { sb0 with stackAssignBs := saF } :=
        ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsaFL,
         hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
         hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
         hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine head_wp_ret rfl (hQ true st0 { sb0 with stackAssignBs := saF } m2
        (pwqPtEq_refl st0) rfl rfl rfl rfl hSpLe rfl rfl rfl rfl hsbFWf
        (inf_pack
          (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htop2L hspm1 hspM1Lt hStrEq hProdLt htopPtr hm2)
        fun _ => ?_)
      have hConsF := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := saF) (sm := sb0.stackMmWs) hsp0
      have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF sb0.stackMmWs (st0.sp.toNat - 1) =
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) :=
        pwq_decodeStack_congr (st0.sp.toNat - 1)
          (fun r hr j => by
            have h := hre.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
            rw [hspm1, ite_eq_right (Nat.ne_of_lt hr)] at h; exact h)
          (fun _ _ => rfl)
      dsimp only; rw [hStrEq, hConsF, hRestEq]
      refine pwq_poolInv_collapse1 hInv0 hex (fun j => hNoMpSo j (by rw [hjDone]; exact j.isLt))
        hFull hmmZ fun j => ?_
      unfold decodePwqNode; dsimp only [saF]
      have h := hre.2.1 (st0.sp.toNat - 1) hspM1Lt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
      rw [hspm1, ite_eq_left rfl] at h; rw [h]
      have h2 := htop2At j; rw [hj2Done] at h2
      dsimp only [ndTop, decodePwqNode] at h2; simpa [j.isLt] using h2


end

#assert_std3 inf_tag6_wp
#assert_std3 inf_tag7_wp
#assert_std3 inf_tag8_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackInfeasHelpers
