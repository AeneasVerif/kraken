/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackInfeasHelpers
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
# `NumOpt.Proofs.L0.PwqChecker.Stack`: Verified Branch, SOS1, Infeasibility, & Collapse Steps

Discharges `pwq1StepBranchSos1Spec` (Function 14, tags 2–5) and `pwq1StepInfeasCollapseSpec`
(Function 15, tags 6–8) cleanly in FrameCalc V2 (`<= std3`, zero `grind`, zero `omega`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Stack

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.StackInfeasHelpers
open scoped LeanQbe.T.FC

/-! ## 1. Separation-Logic Views & Sub-AST Slices -/

private theorem st_ule_false_lt {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat :=
  Nat.lt_of_not_ge (of_decide_eq_false (BitVec.ule_eq_decide ▸ h))

private theorem pwqStWords_set_sp (st : BwenPwqStateStruct) (v : BitVec 64) :
    (pwqStWords st).set 29 v = pwqStWords { st with sp := v } := rfl

private theorem pwqStWords_set_curPos (st : BwenPwqStateStruct) (v : BitVec 64) :
    (pwqStWords st).set 30 v = pwqStWords { st with curPos := v } := rfl

private theorem wp_st_st_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st st' : BwenPwqStateStruct} {Rest : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {va aa : Arg Val i64} {k : Expr Val Cont rs}
    (hm : (BwenPwqStateMem stPtr st ⋆ Rest) m)
    (hva : va.val = v) (haa : aa.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 38)
    (heq : (pwqStWords st).set i v = pwqStWords st')
    (hk : ∀ m', (BwenPwqStateMem stPtr st' ⋆ Rest) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) va aa k) m :=
  head_wp_store hva haa (pwqSt_st_i64 i v hm hi st' heq) hk

private theorem st_noProb_pull_st {stPtr : BitVec 64} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ Rest, (BwenPwqStateMem stPtr st ⋆ Rest) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm; exact ⟨_, hm⟩

private theorem st_noProb_err {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenPwqStateStruct} {sb : PwqBufs} {R : Mem 64 → Prop}
    (errC : BitVec 64) (hm : (PwqStateMem stPtr st sb ⋆ R) m)
    (hQ : ∀ m', (PwqStateMem stPtr { st with cert := { st.cert with err_code := errC } } sb ⋆
        R) m' →
      Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  have hs := pwqSt_st_i64 4 errC hm (by decide)
    { st with cert := { st.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  refine head_wp_ret rfl (hQ m' ?_)
  unfold PwqStateMem; simp only [sep_assoc] at hm' ⊢; exact hm'

/-- 4-atom view for single-row top-of-stack updates (tag 5). -/
private def Top1Mem (stPtr topPtr : BitVec 64) (st0 st : BwenPwqStateStruct)
    (topR : List (BitVec 8)) (smm : List (BitVec 64)) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  BwenPwqStateMem stPtr st ⋆ array (t := i8) topPtr topR ⋆ array64 st0.pStackMm smm ⋆ Rest

private def Top1Rest (st0 : BwenPwqStateStruct) (sb : PwqBufs) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  let r := st0.sp.toNat - 1; let s := st0.stride.toNat
  array64 st0.pPoolPHi sb.poolPHiWs ⋆ array64 st0.pPoolBeta sb.poolBetaWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆ array64 st0.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb.stackAssignBs.take (r * s)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (r * s + s))
      (sb.stackAssignBs.drop (r * s + s)) ⋆
    array64 st0.pClG sb.clGWs ⋆ array64 st0.pMpMax sb.mpMaxWs ⋆ array64 st0.pMpCnt sb.mpCntWs ⋆
    array64 st0.pCjBuf sb.cjWs ⋆ array64 st0.pDhpBuf sb.dhpWs ⋆ array64 st0.pTmpBeta sb.tmpBetaWs ⋆
      R

/-- 5-atom view for adjacent-row branch/split updates (tags 2, 3, 4). -/
private def Adj2Mem (stPtr c0Ptr c1Ptr : BitVec 64) (st0 st : BwenPwqStateStruct)
    (c0R c1R : List (BitVec 8)) (smm : List (BitVec 64)) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  BwenPwqStateMem stPtr st ⋆ array (t := i8) c0Ptr c0R ⋆ array (t := i8) c1Ptr c1R ⋆
    array64 st0.pStackMm smm ⋆ Rest

private def Adj2Rest (st0 : BwenPwqStateStruct) (sb : PwqBufs) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  let r := st0.sp.toNat - 1; let s := st0.stride.toNat
  array64 st0.pPoolPHi sb.poolPHiWs ⋆ array64 st0.pPoolBeta sb.poolBetaWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆ array64 st0.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb.stackAssignBs.take (r * s)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * s + s))
      (sb.stackAssignBs.drop (st0.sp.toNat * s + s)) ⋆
    array64 st0.pClG sb.clGWs ⋆ array64 st0.pMpMax sb.mpMaxWs ⋆ array64 st0.pMpCnt sb.mpCntWs ⋆
    array64 st0.pCjBuf sb.cjWs ⋆ array64 st0.pDhpBuf sb.dhpWs ⋆ array64 st0.pTmpBeta sb.tmpBetaWs ⋆
      R

/-- 6-atom view for `pwq1_step_infeas_collapse` (tags 6, 7, 8). -/
private theorem sep4_1 {A B C D : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D) m ↔ (A ⋆ (B ⋆ C ⋆ D)) m := by simp only [sep_assoc]
private theorem sep4_2 {A B C D : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D) m ↔ (B ⋆ (A ⋆ C ⋆ D)) m := by simp only [sep_assoc]; rw [pwq_sep_lc A B]
private theorem sep4_3 {A B C D : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D) m ↔ (C ⋆ (A ⋆ B ⋆ D)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc B C, pwq_sep_lc A C]

private theorem sep5_1 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) m ↔ (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := by simp only [sep_assoc]
private theorem sep5_2 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) m ↔ (B ⋆ (A ⋆ C ⋆ D ⋆ E)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc A B]
private theorem sep5_3 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) m ↔ (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc B C, pwq_sep_lc A C]
private theorem sep5_4 {A B C D E : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) m ↔ (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc C D, pwq_sep_lc B D, pwq_sep_lc A D]

private theorem top1_unpack {stPtr topPtr : BitVec 64} {st0 st : BwenPwqStateStruct}
    {sb : PwqBufs} {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : (PwqStateMem stPtr st sb ⋆ R) m) :
    Top1Mem stPtr topPtr st0 st
      ((sb.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      sb.stackMmWs (Top1Rest st0 sb R) m := by
  unfold PwqStateMem at hm
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsaL (hspm1.symm ▸ hspLt) hStr hProd, hspm1, ← htopPtr] at hm
  unfold Top1Mem Top1Rest; rw [hStr]; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pStackMm _)] at hm)
  exact hm

private theorem top1_pack {stPtr topPtr : BitVec 64} {st0 stF : BwenPwqStateStruct}
    {sb : PwqBufs} {topR : List (BitVec 8)} {smm : List (BitVec 64)}
    {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq stF st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (htopL : topR.length = bwenAlign8 p) (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : Top1Mem stPtr topPtr st0 stF topR smm (Top1Rest st0 sb R) m) :
    let sa' := sb.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 p) ++ topR ++
      sb.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)
    (PwqStateMem stPtr stF { sb with stackAssignBs := sa', stackMmWs := smm } ⋆ R) m := by
  have hre := (pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hsaL htopL (hspm1.symm ▸ hspLt) hStr hProd).2.2
  rw [hspm1, ← htopPtr] at hre
  unfold PwqStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1]
  dsimp only; rw [← hre]
  unfold Top1Mem Top1Rest at hm; rw [hStr] at hm; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) (st0.pStackAssign + _) _)] at hm)
  exact hm

private theorem adj2_unpack {stPtr c0Ptr c1Ptr : BitVec 64} {st0 st : BwenPwqStateStruct}
    {sb : PwqBufs} {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hsp0 : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hc0Ptr : c0Ptr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hc1Ptr : c1Ptr = st0.pStackAssign + st0.sp * st0.stride)
    (hm : (PwqStateMem stPtr st sb ⋆ R) m) :
    Adj2Mem stPtr c0Ptr c1Ptr st0 st
      ((sb.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      ((sb.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 p)).take (bwenAlign8 p))
      sb.stackMmWs (Adj2Rest st0 sb R) m := by
  unfold PwqStateMem at hm
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
  rw [pwq_array_i8_adj_rows_split (spBV := st0.sp) (sBV := st0.stride)
    hsaL hsp0 hspLt hStr hProd, ← hc0Ptr, ← hc1Ptr] at hm
  unfold Adj2Mem Adj2Rest; rw [hStr]; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) c0Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) c0Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) c0Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) c0Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) c0Ptr _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) c1Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) c1Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) c1Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) c1Ptr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) c1Ptr _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pStackMm _)] at hm)
  exact hm

private theorem adj2_pack {stPtr c0Ptr c1Ptr : BitVec 64} {st0 stF : BwenPwqStateStruct}
    {sb : PwqBufs} {c0R c1R : List (BitVec 8)} {smm : List (BitVec 64)}
    {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq stF st0) (hsaL : sb.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hc0L : c0R.length = bwenAlign8 p) (hc1L : c1R.length = bwenAlign8 p)
    (hsp0 : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p) (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (hc0Ptr : c0Ptr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hc1Ptr : c1Ptr = st0.pStackAssign + st0.sp * st0.stride)
    (hm : Adj2Mem stPtr c0Ptr c1Ptr st0 stF c0R c1R smm (Adj2Rest st0 sb R) m) :
    let sa' := sb.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 p) ++ c0R ++ c1R ++
      sb.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 p + bwenAlign8 p)
    (PwqStateMem stPtr stF { sb with stackAssignBs := sa', stackMmWs := smm } ⋆ R) m := by
  have hre := (pwq_array_i8_adj_rows_rejoin (base := st0.pStackAssign) (spBV := st0.sp)
    (sBV := st0.stride) hsaL hc0L hc1L hsp0 hspLt hStr hProd).2.2
  rw [← hc0Ptr, ← hc1Ptr] at hre
  unfold PwqStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1]
  dsimp only; rw [← hre]
  unfold Adj2Mem Adj2Rest at hm; rw [hStr] at hm; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c1Ptr _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c0Ptr _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c1Ptr _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c0Ptr _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c1Ptr _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c0Ptr _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c1Ptr _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c0Ptr _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c1Ptr _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array (t := i8) c0Ptr _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) (st0.pStackAssign + _) _)] at hm)
  exact hm

private theorem adj2_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {P : UnifiedProb} {stPtr c0Ptr c1Ptr : BitVec 64} {st0 st : BwenPwqStateStruct}
    {sb0 : PwqBufs} {c0R c1R : List (BitVec 8)} {smm : List (BitVec 64)} {R : Mem 64 → Prop}
    (errC : BitVec 64) (hPt : PwqPtEq st st0) (hPl : st.poolLen = st0.poolLen)
    (hLv : st.leavesChecked = st0.leavesChecked) (hMin : st.minDLo = st0.minDLo)
    (hSp : st.sp.toNat ≤ st0.maxDepth.toNat)
    (hsb0Wf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hc0L : c0R.length = bwenAlign8 P.p) (hc1L : c1R.length = bwenAlign8 P.p)
    (hsmmL : smm.length = st0.maxDepth.toNat)
    (hsp0 : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat =
        bwenAlign8 P.p) (hProd : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hc0Ptr : c0Ptr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hc1Ptr : c1Ptr = st0.pStackAssign + st0.sp * st0.stride)
    (hm : Adj2Mem stPtr c0Ptr c1Ptr st0 st c0R c1R smm (Adj2Rest st0 sb0 R) m)
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' → (ok = true → False) → Q (ok, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hs := pwqSt_st_i64 4 errC (sep5_1.mp hm) (by decide)
    { st with cert := { st.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ c0R ++ c1R ++
    sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
  have hsa'L : sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p :=
    (pwq_array_i8_adj_rows_rejoin (base := st0.pStackAssign) (spBV := st0.sp) (sBV := st0.stride)
      hsb0Wf.2.2.2.2.2.1 hc0L hc1L hsp0 hspLt hStr hProd).1
  refine head_wp_ret rfl (hQ false { st with cert := { st.cert with err_code := errC } }
    { sb0 with stackAssignBs := sa', stackMmWs := smm } m' hPt hPl hLv hMin hSp rfl rfl rfl rfl
    ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hsb0Wf.2.2.2.2.1, hsa'L, hsmmL,
     hsb0Wf.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
     hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
     hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2⟩
    (adj2_pack hPt hsb0Wf.2.2.2.2.2.1 hc0L hc1L hsp0 hspLt hStr hProd hc0Ptr hc1Ptr
      (sep5_1.mpr hm'))
    (fun h => Bool.noConfusion h))

private theorem adj2_pull_ro {stPtr c0Ptr c1Ptr : BitVec 64} {st0 st : BwenPwqStateStruct}
    {sb : PwqBufs} {c0R c1R : List (BitVec 8)} {smm : List (BitVec 64)}
    {R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : Adj2Mem stPtr c0Ptr c1Ptr st0 st c0R c1R smm (Adj2Rest st0 sb R) m)
    (hro : ∀ mR, R mR → ∃ Rx, (Q ⋆ Rx) mR) : ∃ Rx, (Q ⋆ Rx) m := by
  unfold Adj2Mem Adj2Rest at hm; simp only [sep_assoc] at hm
  exact pwq_lift_ro (P := BwenPwqStateMem stPtr st ⋆ array (t := i8) c0Ptr c0R ⋆
    array (t := i8) c1Ptr c1R ⋆ array64 st0.pStackMm smm ⋆
    array64 st0.pPoolPHi sb.poolPHiWs ⋆ array64 st0.pPoolBeta sb.poolBetaWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆ array64 st0.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb.stackAssignBs.take ((st0.sp.toNat -
        1) * st0.stride.toNat)) ⋆
    array (t := i8) (st0.pStackAssign +
        BitVec.ofNat 64 (st0.sp.toNat * st0.stride.toNat + st0.stride.toNat))
      (sb.stackAssignBs.drop (st0.sp.toNat * st0.stride.toNat + st0.stride.toNat)) ⋆
    array64 st0.pClG sb.clGWs ⋆ array64 st0.pMpMax sb.mpMaxWs ⋆ array64 st0.pMpCnt sb.mpCntWs ⋆
    array64 st0.pCjBuf sb.cjWs ⋆ array64 st0.pDhpBuf sb.dhpWs ⋆ array64 st0.pTmpBeta sb.tmpBetaWs)
    (by simp only [sep_assoc]; exact hm) hro

private c0_subexpr_slice! brHeadSlice from pwq1_step_branch_sos1_body at [] cut
  [kTag2 at [to_jnz 1, jnzT], kTag5 at [to_jnz 1, jnzF, to_jnz 1, jnzT],
   kTag34 at [to_jnz 1, jnzF, to_jnz 1, jnzF]]
private c0_subexpr_slice! brTag2Slice from pwq1_step_branch_sos1_body at [to_jnz 1, jnzT] cut []
private c0_subexpr_slice! brTag5Slice from pwq1_step_branch_sos1_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzT] cut []
private c0_subexpr_slice! brTag34Slice from pwq1_step_branch_sos1_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF] cut
  [kTag3 at [to_loop 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT],
   kTag4 at [to_loop 1, body 0, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF]]
private c0_subexpr_slice! brTag3Slice from pwq1_step_branch_sos1_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzF, to_group 1,
   entry, to_jnz 1, jnzT] cut []
private c0_subexpr_slice! brTag4Slice from pwq1_step_branch_sos1_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzF, to_group 1,
   entry, to_jnz 1, jnzF] cut []

private theorem br_decomp (pBV compPtr certWPtr clenW tag stPtr : BitVec 64) :
    pwq1_step_branch_sos1_body Val Cont (pBV, compPtr, certWPtr, clenW, tag, stPtr, ()) =
      brHeadSlice tag stPtr
        (fun compD stride => brTag2Slice pBV compPtr certWPtr clenW stPtr compD stride)
        (fun stride => brTag5Slice pBV certWPtr clenW stPtr stride)
        (fun compD stride =>
          brTag34Slice pBV certWPtr clenW tag stPtr stride
            (fun g cnt mm0 c0 c1 mtag jOut Js =>
              brTag3Slice pBV compPtr certWPtr stPtr compD g cnt mm0 c0 c1 mtag jOut Js)
            (fun g cnt mm0 c0 c1 mtag Js =>
              brTag4Slice pBV certWPtr stPtr compD g cnt mm0 c0 c1 mtag Js)) :=
  rfl

/-! ## 2. Function 14: `pwq1_step_branch_sos1_wp` (Tags 2, 3, 4, 5) -/

private theorem br_tag2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs certWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqStateMem stPtr st0 sb0 ⋆ R) m)
    (hStepRo : PwqStepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2) (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat))
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (brTag2Slice pBV compPtr certWPtr clenW stPtr compDB st0.stride) m := by
  unfold brTag2Slice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hErr0 : ∀ m', (PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := 8#64 } }
      sb0 ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 m'
      (pwqPtEq_refl st0) rfl rfl rfl hSpLe rfl rfl rfl rfl hsbWf hm' (fun h => Bool.noConfusion h)
  obtain ⟨Rst0, hmSt0⟩ := st_noProb_pull_st hm
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (st_noProb_err 8#64 hm hErr0)
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpNe0 => ?_)
  have hsp0 : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hSpNe0)
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 24 st0.maxDepth hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpLtMdB => ?_)
  have hspLt : st0.sp.toNat < st0.maxDepth.toNat := st_ule_false_lt hSpLtMdB
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hPosLtB => ?_)
  have hPosLt : st0.curPos.toNat < certWs.length := hclenEq ▸ st_ule_false_lt hPosLtB
  have hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    pwq_bv64_add1 (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hPosLt hclen58) 1) (by decide))
  have hSp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
    pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hspLt hMdLe) 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hpM 2) 1) (by decide)))
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  let c0Ptr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let c1Ptr := st0.pStackAssign + st0.sp * st0.stride
  let c0R0 := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let c1R0 := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hc0L : c0R0.length = bwenAlign8 P.p :=
    pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt)
  have hc1L : c1R0.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspLt
  have hmA0 := adj2_unpack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt rfl rfl hm
  obtain ⟨Rw, hRw⟩ := adj2_pull_ro hmA0 (fun mR hR => (hStepRo mR hR).2)
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos (sep5_1.mp hmA0) rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hPosLt hRw) ?_
  let bvBV := certWs[st0.curPos.toNat]'hPosLt
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos (sep5_1.mp hmA0) rfl (by decide) rfl ?_
  fsteps_straight
  let st1 : BwenPwqStateStruct := { st0 with curPos := st0.curPos + 1#64 }
  have hsPos := pwqSt_st_i64 30 (st0.curPos + 1#64) (sep5_1.mp hmA0) (by decide) st1 rfl
  refine head_wp_store (val := st0.curPos + 1#64) (addr := stPtr + 240#64) rfl rfl hsPos
    fun m1 hm1R => ?_
  have hm1 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1R0 sb0.stackMmWs (Adj2Rest st0 sb0 R) m1 :=
    sep5_1.mpr hm1R
  have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' → (ok = true → False) → Q (ok, ()) m' :=
    fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' hF =>
      hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' (fun ht => False.elim (hF ht))
  fsteps_straight
  refine wp_st_ld_i64 12 st1.pStackAssign (sep5_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 12 st1.pStackAssign (sep5_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm1) rfl (by decide) rfl ?_
  refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
  have hE8b : Jerr8b () m1 := hJerr8b m1
    (adj2_err_ret (st := st1) 8#64 (pwqPtEq_refl st0) rfl rfl rfl hSpLe hsbWf hc0L hc1L
      hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt rfl rfl hm1 hQErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hBvLtB => ?_)
  have hbvLt : bvBV.toNat < P.p := hpEq ▸ st_ule_false_lt hBvLtB
  let bvF : Fin P.p := ⟨bvBV.toNat, hbvLt⟩
  have hbvTop : bvBV.toNat < c0R0.length := hc0L.symm ▸ Nat.lt_of_lt_of_le hbvLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hbvTop (sep5_2.mp hm1)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hBv0B => ?_)
  have hbv0 : c0R0.getD bvF.val 0#8 = 0#8 := by
    rw [← getElem_eq_getD c0R0 0#8 hbvTop rfl]
    exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
      Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hBv0B))
  -- Copy `c0R0[0..p-1]` into `c1`
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m2 =>
      ∃ c1L : List (BitVec 8), c1L.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
        (∀ k : Fin P.p, k.val < jBV.toNat → c1L.getD k.val 0#8 = c0R0.getD k.val 0#8) ∧
        Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1L sb0.stackMmWs (Adj2Rest st0 sb0 R) m2)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) m1 ⟨c1R0, hc1L, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
        hm1⟩)
    (fun J1 (jBV, ()) m2 ⟨c1L, hc1LL, hjLe, hcpSo, hm2⟩ ih1 => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    have hjC0 : jBV.toNat < c0R0.length := hc0L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hjC1 : jBV.toNat < c1L.length := hc1LL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hjC0 (sep5_2.mp hm2)) ?_
    let v := c0R0[jBV.toNat]'hjC0
    have hs := pwq_store_i8_bv (i := jBV) v hjC1 (sep5_3.mp hm2)
    refine head_wp_store (val := v) (addr := c1Ptr + jBV) rfl rfl hs fun m3 hm3R => ?_
    fsteps_straight
    refine ih1 (jBV + 1#64, ()) m3 (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
      ⟨c1L.set jBV.toNat v, by simp [hc1LL], hj1 ▸ hjLt, fun k hk => ?_, sep5_3.mpr hm3R⟩
    rw [hj1] at hk; rw [list_set_getD_eq c1L 0#8 jBV.toNat k.val v hjC1]
    by_cases hkj : k.val = jBV.toNat
    · simp only [hkj, ↓reduceIte]; exact getElem_eq_getD c0R0 0#8 hjC0 rfl
    · simp only [hkj, ↓reduceIte]; exact hcpSo k (pwq_n_lt_succ_ne hk hkj)
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    have hc1Eq0 : ∀ k : Fin P.p, c1L.getD k.val 0#8 = c0R0.getD k.val 0#8 :=
      fun k => hcpSo k (by rw [hjDone]; exact k.isLt)
    -- `st->stack_mm[st->sp] = st->stack_mm[st->sp - 1]`
    fsteps_straight
    refine wp_st_ld_i64 13 st1.pStackMm (sep5_1.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 13 st1.pStackMm (sep5_1.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm2) rfl (by decide) rfl ?_
    have hspM1Smm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
      hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt
    have hspSmm : st0.sp.toNat < sb0.stackMmWs.length := hsbWf.2.2.2.2.2.2.1.symm ▸ hspLt
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Smm (sep5_4.mp hm2)) ?_
    let mm0 := sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Smm
    have hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := by
      dsimp only [mm0]; rw [getElem_eq_getD _ 0#64 hspM1Smm rfl, hspm1]
    have hsMm := pwq_store_u64_bv (i := st0.sp) mm0 hspSmm (sep5_4.mp hm2)
    refine head_wp_store (val := mm0) (addr := st0.pStackMm + st0.sp * 8#64) rfl rfl hsMm
      fun m3 hm3R => ?_
    let smm1 := sb0.stackMmWs.set st0.sp.toNat mm0
    have hsmm1L : smm1.length = st0.maxDepth.toNat := by simp [smm1, hsbWf.2.2.2.2.2.2.1]
    have hm3 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1L smm1 (Adj2Rest st0 sb0 R) m3 :=
      sep5_4.mpr hm3R
    -- `c0[bv] = 1; c1[bv] = 2;`
    fsteps_straight
    have hsC0 := pwq_store_i8_bv (i := bvBV) 1#8 hbvTop (sep5_2.mp hm3)
    refine head_wp_store (val := 1#8) (addr := c0Ptr + bvBV) rfl rfl hsC0 fun m4 hm4R => ?_
    let c0F := c0R0.set bvBV.toNat 1#8
    have hc0FL : c0F.length = bwenAlign8 P.p := by simp [c0F, hc0L]
    have hm4 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1L smm1 (Adj2Rest st0 sb0 R) m4 :=
      sep5_2.mpr hm4R
    fsteps_straight
    have hbvC1 : bvBV.toNat < c1L.length := hc1LL.symm ▸ Nat.lt_of_lt_of_le hbvLt hStrGe
    have hsC1 := pwq_store_i8_bv (i := bvBV) 2#8 hbvC1 (sep5_3.mp hm4)
    refine head_wp_store (val := 2#8) (addr := c1Ptr + bvBV) rfl rfl hsC1 fun m5 hm5R => ?_
    let c1M := c1L.set bvBV.toNat 2#8
    have hc1ML : c1M.length = bwenAlign8 P.p := by simp [c1M, hc1LL]
    have hm5 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1M smm1 (Adj2Rest st0 sb0 R) m5 :=
      sep5_3.mpr hm5R
    -- Join after optional `if (comp_d) { ... }`
    refine pwq_wp_group_t (ts := [i64]) fun Jfin hJfin => ?_
    have hFinish : ∀ (jDummy : BitVec 64) (c1F : List (BitVec 8)) (m6 : Mem 64),
        c1F.length = bwenAlign8 P.p →
        (∀ k : Fin P.p, c1F.getD k.val 0#8 =
          if k = bvF then 2#8
          else if pwq1HasCompDist st0.flags = true ∧ compId k = compId bvF then 1#8
          else c0R0.getD k.val 0#8) →
        (pwq1HasCompDist st0.flags = true → ∀ k : Fin P.p, k ≠ bvF → compId k = compId bvF →
          c0R0.getD k.val 0#8 ≠ 2#8 ∧
            ∀ g : Fin 64, c0R0.getD k.val 0#8 ≠ BitVec.ofNat 8 (3 + g.val)) →
        Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1F smm1 (Adj2Rest st0 sb0 R) m6 →
        Jfin (jDummy, ()) m6 := fun jDummy c1F m6 hc1FL hc1FAt hSib hm6 => hJfin (jDummy, ()) m6 (by
      fsteps_straight
      refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm6) rfl (by decide) rfl ?_
      fsteps_straight
      let stF : BwenPwqStateStruct := { st1 with sp := st0.sp + 1#64 }
      refine wp_st_st_i64 29 (st0.sp + 1#64) (st' := stF) (sep5_1.mp hm6) rfl rfl (by decide)
        (pwqStWords_set_sp st1 (st0.sp + 1#64)) fun m7 hm7R => ?_
      let saF := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ c0F ++ c1F ++
        sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
      have hre := pwq_array_i8_adj_rows_rejoin (base := st0.pStackAssign) (spBV := st0.sp)
        (sBV := st0.stride) hsbWf.2.2.2.2.2.1 hc0FL hc1FL hsp0 hspLt hStrEq hProdLt
      have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
          { sb0 with stackAssignBs := saF, stackMmWs := smm1 } :=
        ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hre.1, hsmm1L,
         hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
         hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
         hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine head_wp_ret rfl (hQ true stF { sb0 with stackAssignBs := saF, stackMmWs := smm1 } m7
        (pwqPtEq_refl st0) rfl rfl rfl (hSp1 ▸ hspLt) rfl rfl rfl rfl hsbFWf
        (adj2_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hc0FL hc1FL hsp0 hspLt hStrEq hProdLt
          rfl rfl (sep5_1.mpr hm7R))
        fun _ => ?_)
      refine ⟨hPos1 ▸ Nat.le_succ _, hPos1 ▸ hclenEq ▸ hPosLt, ?_⟩
      have hCons0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hsp0
      have hInvC : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool tol (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs
            sb0.stackMmWs (st0.sp.toNat - 1) :: decodePwqStack P.p (bwenAlign8 P.p)
            sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) := by
        rwa [hStrEq, hCons0] at hInv0
      have hConsF1 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := saF) (sm := smm1) (Nat.succ_pos st0.sp.toNat)
      have hConsF0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := saF) (sm := smm1) hsp0
      have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF smm1 (st0.sp.toNat - 1) =
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) :=
        pwq_decodeStack_congr (st0.sp.toNat - 1)
          (fun r hr j => by
            have h := hre.2.1 r (Nat.lt_trans hr (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt))
              j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
            rw [ite_eq_right (Nat.ne_of_lt hr),
              ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hr (pwq_n_sub1_lt hsp0)))] at h; exact h)
          (fun r hr => by
            dsimp only [smm1]; rw [list_set_getD_eq _ _ _ _ _ hspSmm,
              ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hr (pwq_n_sub1_lt hsp0)))])
      dsimp only; rw [show stF.stride.toNat = bwenAlign8 P.p from hStrEq,
        show stF.sp.toNat = st0.sp.toNat + 1 from hSp1, hConsF1, Nat.succ_sub_one, hConsF0, hRestEq]
      have hNd0Raw : ∀ k : Fin P.p, c0R0.getD k.val 0#8 =
          (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
              1)).raw k :=
        fun k => pwq_i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
      refine pwq_poolInv_branch hInvC (by rw [← hNd0Raw bvF]; exact hbv0)
        (by unfold decodePwqNode; dsimp only [smm1]
            rw [list_set_getD_eq _ _ _ _ _ hspSmm,
              ite_eq_right (Nat.ne_of_lt (pwq_n_sub1_lt hsp0))])
        (by unfold decodePwqNode; dsimp only [smm1]
            rw [list_set_getD_eq _ _ _ _ _ hspSmm, ite_eq_left rfl, hmm0Eq])
        (fun j => by
          unfold decodePwqNode; dsimp only
          have h := hre.2.1 (st0.sp.toNat - 1) (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt) j.val
            (Nat.lt_of_lt_of_le j.isLt hStrGe)
          rw [ite_eq_left rfl] at h; rw [h]; dsimp only [c0F]
          rw [list_set_getD_eq c0R0 0#8 bvBV.toNat j.val 1#8 hbvTop, hNd0Raw j]
          by_cases hjb : j = bvF
          · subst hjb; simp [bvF]
          · have hne : j.val ≠ bvBV.toNat := fun hv => hjb (Fin.ext hv)
            simp only [hjb, hne, ↓reduceIte]; rfl)
        (fun j => by
          unfold decodePwqNode; dsimp only
          have h := hre.2.1 st0.sp.toNat hspLt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
          rw [ite_eq_right (Nat.ne_of_gt (pwq_n_sub1_lt hsp0)), ite_eq_left rfl] at h
          rw [h, hc1FAt j, hNd0Raw j]; rfl)
        (fun hcd j hne hcj => by rw [← hNd0Raw j]; exact hSib hcd j hne hcj))
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
      obtain ⟨Rc, hRc⟩ := adj2_pull_ro hm5 (fun mR hR => (hStepRo mR hR).1 hcd)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hbvLt) hRc) ?_
      let cidBV := compWs[bvBV.toNat]'(hcompL hcd ▸ hbvLt)
      have hcidEq : cidBV.toNat = compId bvF := by
        dsimp only [cidBV, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) m6 =>
          ∃ c1L2 : List (BitVec 8), c1L2.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            (∀ k : Fin P.p, c1L2.getD k.val 0#8 =
              if k = bvF then 2#8
              else if k.val < jBV.toNat ∧ compId k = cidBV.toNat then 1#8
              else c0R0.getD k.val 0#8) ∧
            (∀ k : Fin P.p, k.val < jBV.toNat → k ≠ bvF → compId k = cidBV.toNat →
              c0R0.getD k.val 0#8 ≠ 2#8 ∧
                ∀ g : Fin 64, c0R0.getD k.val 0#8 ≠ BitVec.ofNat 8 (3 + g.val)) ∧
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1L2 smm1 (Adj2Rest st0 sb0 R) m6)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J2 hJ2 => by
          fsteps_straight
          refine hJ2 (0#64, ()) m5 ⟨c1M, hc1ML, Nat.zero_le _, fun k => ?_,
            fun _ hk => absurd hk (Nat.not_lt_zero _), hm5⟩
          dsimp only [c1M]; rw [list_set_getD_eq c1L 0#8 bvBV.toNat k.val 2#8 hbvC1]
          by_cases hkb : k = bvF
          · subst hkb; simp [bvF]
          · have hne : k.val ≠ bvBV.toNat := fun hv => hkb (Fin.ext hv)
            simp only [hkb, hne, ↓reduceIte]; exact hc1Eq0 k)
        (fun J2 (jBV, ()) m6 ⟨c1L2, hc1L2L, hjLe2, hc1At2, hSibSo, hm6⟩ ih2 => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
      · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
        let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
        have hjC1 : jBV.toNat < c1L2.length := hc1L2L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
        have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        refine pwq_wp_group_unit fun J2s hJ2s => ?_
        have hStep2 : ∀ (c1N : List (BitVec 8)) (m7 : Mem 64), c1N.length = bwenAlign8 P.p →
            (∀ k : Fin P.p, c1N.getD k.val 0#8 =
              if k = bvF then 2#8
              else if k.val < jBV.toNat + 1 ∧ compId k = cidBV.toNat then 1#8
              else c0R0.getD k.val 0#8) →
            (jF ≠ bvF → compId jF = cidBV.toNat →
              c0R0.getD jF.val 0#8 ≠ 2#8 ∧
              ∀ g : Fin 64, c0R0.getD jF.val 0#8 ≠ BitVec.ofNat 8 (3 + g.val)) →
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1N smm1 (Adj2Rest st0 sb0 R) m7 →
            J2s () m7 := fun c1N m7 hNL hNAt hSibJ hm7 => hJ2s m7 (by
          fsteps_straight
          refine ih2 (jBV + 1#64, ()) m7 (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
            ⟨c1N, hNL, hj1 ▸ hjLt, hj1 ▸ hNAt, fun k hk hne hck => ?_, hm7⟩
          rw [hj1] at hk
          by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF := Fin.ext hkj; subst hkf; exact hSibJ hne hck
          · exact hSibSo k (pwq_n_lt_succ_ne hk hkj) hne hck)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hNeBv => ?_) (fun hEqBv => ?_)
        · have hneBvF : jF ≠ bvF :=
            fun h => bne_iff_ne.mp hNeBv (BitVec.eq_of_toNat_eq (congrArg (Fin.val (n := P.p)) h))
          obtain ⟨Rc6, hRc6⟩ := adj2_pull_ro hm6 (fun mR hR => (hStepRo mR hR).1 hcd)
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hjLt) hRc6) ?_
          let cjB := compWs[jBV.toNat]'(hcompL hcd ▸ hjLt)
          have hcjEq : cjB.toNat = compId jF := by
            dsimp only [cjB, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
          fsteps_straight
          refine pwq_wp_jnz_split (fun hEqCid => ?_) (fun hNeCid => ?_)
          · have hCidM : compId jF = cidBV.toNat := by
              have hEq : cjB = cidBV := beq_iff_eq.mp hEqCid
              rw [← hcjEq, hEq]
            have hc1jEq : c1L2[jBV.toNat]'hjC1 = c0R0.getD jF.val 0#8 := by
              rw [getElem_eq_getD c1L2 0#8 hjC1 rfl, hc1At2 jF, ite_eq_right hneBvF]
              dsimp only [jF]; simp
            refine pwq_wp_group_unit fun Jerr8c hJerr8c => ?_
            have hE8c : Jerr8c () m6 := hJerr8c m6
              (adj2_err_ret (st := st1) 8#64 (pwqPtEq_refl st0) rfl rfl rfl hSpLe hsbWf hc0FL
                hc1L2L hsmm1L hsp0 hspLt hStrEq hProdLt rfl rfl hm6 hQErr)
            fsteps_straight
            refine head_wp_load rfl (pwq_loadVal_i8_bv hjC1 (sep5_3.mp hm6)) ?_
            fsteps_straight
            refine pwq_wp_jnz_split (fun _ => hE8c) (fun hNe2B => ?_)
            fsteps_straight
            refine head_wp_load rfl (pwq_loadVal_i8_bv hjC1 (sep5_3.mp hm6)) ?_
            fsteps_straight
            refine pwq_wp_jnz_split (fun _ => hE8c) (fun hLt3B => ?_)
            have h01 : c0R0.getD jF.val 0#8 = 0#8 ∨ c0R0.getD jF.val 0#8 = 1#8 :=
              hc1jEq ▸ pwq_bv8_eq_0_or_1_of_lt3_ne2
                (fun h => by simp [h] at hNe2B) (pwq_bv8_lt3_of_uge3_false hLt3B)
            fsteps_straight
            have hs1 := pwq_store_i8_bv (i := jBV) 1#8 hjC1 (sep5_3.mp hm6)
            refine head_wp_store (val := 1#8) (addr := c1Ptr + jBV) rfl rfl hs1 fun m7 hm7R => ?_
            refine hStep2 (c1L2.set jBV.toNat 1#8) m7 (by simp [hc1L2L]) (fun k => ?_)
              (fun _ _ => ⟨by rcases h01 with h | h <;> rw [h] <;> decide,
                fun g => by rcases h01 with h | h <;> rw [h]
                            · exact (pwq_bv8_3_add_ne g).1.symm
                            · exact (pwq_bv8_3_add_ne g).2.1.symm⟩) (sep5_3.mpr hm7R)
            rw [list_set_getD_eq c1L2 0#8 jBV.toNat k.val 1#8 hjC1]
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf
              simp only [hneBvF, ↓reduceIte]; dsimp only [jF]
              rw [show compId ⟨jBV.toNat, hjLt⟩ = compId jF from rfl, hCidM]
              simp only [Nat.lt_succ_self, and_self, ↓reduceIte]
            · simp only [hkj, ↓reduceIte]; rw [hc1At2 k]
              by_cases hkb : k = bvF
              · simp [hkb]
              · simp only [hkb, ↓reduceIte]
                by_cases hlt : k.val < jBV.toNat
                · simp [hlt, Nat.lt_succ_of_lt hlt]
                · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                  simp [hlt, hnl1]
          · have hneC : compId jF ≠ cidBV.toNat := fun h => by
              have hEq : compWs[jBV.toNat]'(hcompL hcd ▸ hjLt) =
                  compWs[bvBV.toNat]'(hcompL hcd ▸ hbvLt) := BitVec.eq_of_toNat_eq (hcjEq.trans h)
              change (compWs[jBV.toNat]'(hcompL hcd ▸ hjLt) ==
                compWs[bvBV.toNat]'(hcompL hcd ▸ hbvLt)) = false at hNeCid
              simp [hEq] at hNeCid
            refine hStep2 c1L2 m6 hc1L2L (fun k => ?_) (fun _ h => absurd h hneC) hm6
            rw [hc1At2 k]
            by_cases hkb : k = bvF
            · simp [hkb]
            · simp only [hkb, ↓reduceIte]
              by_cases hkj : k.val = jBV.toNat
              · have hkf : k = jF := Fin.ext hkj; subst hkf
                dsimp only [jF]
                rw [show compId ⟨jBV.toNat, hjLt⟩ = compId jF from rfl]
                simp only [Nat.lt_succ_self, hneC, and_false, ↓reduceIte]
              · by_cases hlt : k.val < jBV.toNat
                · simp [hlt, Nat.lt_succ_of_lt hlt]
                · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                  simp [hlt, hnl1]
        · have heqBvF : jF = bvF := Fin.ext (congrArg BitVec.toNat (pwq_bv64_eq_of_bne_false hEqBv))
          refine hStep2 c1L2 m6 hc1L2L (fun k => ?_) (fun hne => absurd heqBvF hne) hm6
          rw [hc1At2 k]
          by_cases hkb : k = bvF
          · simp [hkb]
          · have hkj : k.val ≠ jBV.toNat :=
              fun hv => hkb (Fin.ext (hv.trans (congrArg (Fin.val (n := P.p)) heqBvF)))
            simp only [hkb, ↓reduceIte]
            by_cases hlt : k.val < jBV.toNat
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl1]
      · have hjDone2 : jBV.toNat = P.p :=
          Nat.le_antisymm hjLe2 (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
        exact hFinish jBV c1L2 m6 hc1L2L
          (fun k => by have h := hc1At2 k; rw [hjDone2] at h; simpa [hcd, hcidEq, k.isLt] using h)
          (fun _ k hne hck => hSibSo k (by rw [hjDone2]; exact k.isLt) hne (hcidEq ▸ hck)) hm6
    · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
      exact hFinish jBV c1M m5 hc1ML
        (fun k => by
          dsimp only [c1M]; rw [list_set_getD_eq c1L 0#8 bvBV.toNat k.val 2#8 hbvC1]
          by_cases hkb : k = bvF
          · subst hkb; simp [bvF]
          · have hne : k.val ≠ bvBV.toNat := fun hv => hkb (Fin.ext hv)
            simp only [hkb, hne, hcd, Bool.false_eq_true, false_and, ↓reduceIte]; exact hc1Eq0 k)
        (fun h => by rw [hcd] at h; cases h) hm5

private theorem br_tag5_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr : BitVec 64}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs certWs : List (BitVec 64)} {st0 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqStateMem stPtr st0 sb0 ⋆ R) m)
    (hStepRo : PwqStepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hposLe : st0.curPos.toNat ≤ clenW.toNat)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hSpLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqStack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat))
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true → st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodePwqStack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)) →
      Q (ok, ()) m') :
    wp Γ Q X (brTag5Slice pBV certWPtr clenW stPtr st0.stride) m := by
  unfold brTag5Slice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hErr0 : ∀ m', (PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := 8#64 } }
      sb0 ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 m'
      (pwqPtEq_refl st0) rfl rfl rfl hSpLe rfl rfl rfl rfl hsbWf hm' (fun h => Bool.noConfusion h)
  obtain ⟨Rst0, hmSt0⟩ := st_noProb_pull_st hm
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (st_noProb_err 8#64 hm hErr0)
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpNe0 => ?_)
  have hsp0 : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hSpNe0)
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
  have hPos2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
    pwq_bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
      (hclenEq ▸ Nat.le_of_lt hclen58)) 2) (by decide))
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hPos2Ok => ?_)
  have hPos2Le : st0.curPos.toNat + 2 ≤ certWs.length := by
    have h := pwq_ult_false_not_lt hPos2Ok
    change ¬ clenW.toNat < (st0.curPos + 2#64).toNat at h
    rw [hclenEq, hPos2] at h; exact Nat.le_of_not_lt h
  have hPosLtC : st0.curPos.toNat < certWs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hPos2Le
  have hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
      (hclenEq ▸ Nat.le_of_lt hclen58)) 1) (by decide))
  have hPos1LtC : (st0.curPos + 1#64).toNat < certWs.length :=
    hPos1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hPos2Le
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  obtain ⟨Rw0, hRw0⟩ := (pwq_stepRo_lift hm hStepRo).2
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hPosLtC hRw0) ?_
  let gBV := certWs[st0.curPos.toNat]'hPosLtC
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hPos1LtC hRw0) ?_
  let idxBV := certWs[(st0.curPos + 1#64).toNat]'hPos1LtC
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topR0 := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htop0L : topR0.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspM1Lt
  have hmT0 := top1_unpack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hm
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos (sep4_1.mp hmT0) rfl (by decide) rfl ?_
  fsteps_straight
  let st1 : BwenPwqStateStruct := { st0 with curPos := st0.curPos + 2#64 }
  have hsPos := pwqSt_st_i64 30 (st0.curPos + 2#64) (sep4_1.mp hmT0) (by decide) st1 rfl
  refine head_wp_store (val := st0.curPos + 2#64) (addr := stPtr + 240#64) rfl rfl hsPos
    fun m1 hm1R => ?_
  have hm1 : Top1Mem stPtr topPtr st0 st1 topR0 sb0.stackMmWs (Top1Rest st0 sb0 R) m1 :=
    sep4_1.mpr hm1R
  have hErr1 : wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm 8#64) (.var a.1) (.ret (.imm false, ()))) m1 := by
    fsteps_straight
    have hs := pwqSt_st_i64 4 8#64 (sep4_1.mp hm1) (by decide)
      { st1 with cert := { st1.cert with err_code := 8#64 } } rfl
    refine head_wp_store (val := 8#64) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
    let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topR0 ++
      sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
    have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
      (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htop0L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    have hsa'L : sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
      dsimp only [sa']; rw [← hspm1]; exact hre.1
    refine head_wp_ret rfl (hQ false { st1 with cert := { st1.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa' } m' (pwqPtEq_refl st0) rfl rfl rfl hSpLe rfl rfl rfl rfl
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsa'L,
       hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      (top1_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htop0L hspm1 hspM1Lt hStrEq hProdLt rfl
        (sep4_1.mpr hm'))
      (fun h => Bool.noConfusion h))
  fsteps_straight
  refine wp_st_ld_i64 13 st1.pStackMm (sep4_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep4_1.mp hm1) rfl (by decide) rfl ?_
  have hspM1Smm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
    hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ hspM1Lt
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Smm (sep4_3.mp hm1)) ?_
  let mm0 := sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Smm
  have hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := by
    dsimp only [mm0]; rw [getElem_eq_getD _ 0#64 hspM1Smm rfl, hspm1]
  fsteps_straight
  refine wp_st_ld_i64 12 st1.pStackAssign (sep4_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st1.sp (sep4_1.mp hm1) rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
  have hE8b : Jerr8b () m1 := hJerr8b m1 hErr1
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hgLtB => ?_)
  have hgLt : gBV.toNat < 64 := st_ule_false_lt hgLtB
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hgMod : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hmtagEq : BitVec.setWidth 8 (BitVec.setWidth 64 3#32 + gBV) =
      BitVec.ofNat 8 (3 + gF.val) := pwq_bv8_setWidth8_3_add gBV hgLt
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hBitNe0B => ?_)
  have hgAct : ((mm0 >>> gF.val) &&& 1#64) = 1#64 := by
    apply pwq_bit_test_ne_zero_iff.mp
    intro hz; dsimp only [gF] at hz; rw [← hgMod] at hz
    change (((mm0 >>> (gBV.toNat % 64)) &&& 1#64) == 0#64) = false at hBitNe0B
    rw [hz] at hBitNe0B; cases hBitNe0B
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hIdxLtB => ?_)
  have hidxLt : idxBV.toNat < P.p := hpEq ▸ st_ule_false_lt hIdxLtB
  let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
  have hidxTop : idxBV.toNat < topR0.length := htop0L.symm ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hidxTop (sep4_2.mp hm1)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hIdxEqB => ?_)
  have hIdxTag : topR0.getD idxF.val 0#8 = BitVec.ofNat 8 (3 + gF.val) := by
    rw [← getElem_eq_getD topR0 0#8 hidxTop rfl, ← hmtagEq]
    exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
      Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hIdxEqB))
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m2 => m2 = m1 ∧ jBV.toNat ≤ P.p ∧
      ∀ k : Fin P.p, k.val < jBV.toNat → k ≠ idxF →
        topR0.getD k.val 0#8 ≠ BitVec.ofNat 8 (3 + gF.val))
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, ()) m1 ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J1 (jBV, ()) m2 ⟨hm2, hjLe, hUniqSo⟩ ih1 => ?_)
  subst m2
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < topR0.length := htop0L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    refine pwq_wp_group_unit fun J1s hJ1s => ?_
    have hStep1 : (jF ≠ idxF → topR0.getD jF.val 0#8 ≠ BitVec.ofNat 8 (3 + gF.val)) →
        J1s () m1 := fun hCur => hJ1s m1 (by
      fsteps_straight
      refine ih1 (jBV + 1#64, ()) m1 (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
        ⟨rfl, hj1 ▸ hjLt, fun k hk hne => ?_⟩
      rw [hj1] at hk
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; exact hCur hne
      · exact hUniqSo k (pwq_n_lt_succ_ne hk hkj) hne)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hNeI => ?_) (fun hEqI => ?_)
    · fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep4_2.mp hm1)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hErr1) (fun hNeTag => ?_)
      exact hStep1 fun _ heq => by
        have h1 : BitVec.setWidth 32 (topR0[jBV.toNat]'hjTop) =
            BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.setWidth 64 3#32 + gBV)) := by
          rw [getElem_eq_getD topR0 0#8 hjTop rfl, hmtagEq]; exact congrArg _ heq
        change (BitVec.setWidth 32 (topR0[jBV.toNat]'hjTop) ==
          BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.setWidth 64 3#32 + gBV))) = false at hNeTag
        rw [h1] at hNeTag; simp at hNeTag
    · exact hStep1 fun hne =>
        absurd (Fin.ext (congrArg BitVec.toNat (pwq_bv64_eq_of_bne_false hEqI)) : jF = idxF) hne
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    fsteps_straight
    have hsTop := pwq_store_i8_bv (i := idxBV) 2#8 hidxTop (sep4_2.mp hm1)
    refine head_wp_store (val := 2#8) (addr := topPtr + idxBV) rfl rfl hsTop fun m2 hm2R => ?_
    let topR' := topR0.set idxBV.toNat 2#8
    have htop'L : topR'.length = bwenAlign8 P.p := by simp [topR', htop0L]
    have hm2 : Top1Mem stPtr topPtr st0 st1 topR' sb0.stackMmWs (Top1Rest st0 sb0 R) m2 :=
      sep4_2.mpr hm2R
    fsteps_straight
    refine wp_st_ld_i64 13 st1.pStackMm (sep4_1.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp (sep4_1.mp hm2) rfl (by decide) rfl ?_
    fsteps_straight
    let mm' : BitVec 64 := mm0 &&& ~~~(1#64 <<< gF.val)
    have hmm'Eq : sb0.stackMmWs[(st0.sp - 1#64).toNat] &&&
        ~~~(1#64 <<< (certWs[st0.curPos.toNat].toNat % 64)) = mm' := by
      dsimp only [mm', mm0, gF, gBV]; rw [hgMod]
    have hsMm := pwq_store_u64_bv (i := st0.sp - 1#64) mm' hspM1Smm (sep4_3.mp hm2)
    refine head_wp_store (val := mm') (addr := st0.pStackMm + (st0.sp - 1#64) * 8#64)
      (by exact hmm'Eq) rfl hsMm fun m3 hm3R => ?_
    let smm' := sb0.stackMmWs.set (st0.sp - 1#64).toNat mm'
    let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topR' ++
      sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
    have hre := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
      (sBV := st0.stride) hsbWf.2.2.2.2.2.1 htop'L (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    have hsa'L : sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
      dsimp only [sa']; rw [← hspm1]; exact hre.1
    have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := smm' } :=
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsa'L,
       by simp [smm', hsbWf.2.2.2.2.2.2.1], hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
    refine head_wp_ret rfl (hQ true st1 { sb0 with stackAssignBs := sa', stackMmWs := smm' } m3
      (pwqPtEq_refl st0) rfl rfl rfl hSpLe rfl rfl rfl rfl hsbFWf
      (top1_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 htop'L hspm1 hspM1Lt hStrEq hProdLt rfl
        (sep4_3.mpr hm3R))
      fun _ => ?_)
    refine ⟨hPos2 ▸ Nat.le_add_right _ 2, hPos2 ▸ hclenEq ▸ hPos2Le, ?_⟩
    have hCons0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
      (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hsp0
    have hConsF := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
      (sa := sa') (sm := smm') hsp0
    have hInvC : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat pool tol (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs
          sb0.stackMmWs (st0.sp.toNat - 1) :: decodePwqStack P.p (bwenAlign8 P.p)
          sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) := by
      rwa [hStrEq, hCons0] at hInv0
    have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) sa' smm' (st0.sp.toNat - 1) =
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) :=
      pwq_decodeStack_congr (st0.sp.toNat - 1)
        (fun r hr j => by
          have h := hre.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
          rw [hspm1, ite_eq_right (Nat.ne_of_lt hr)] at h; exact h)
        (fun r hr => by
          dsimp only [smm']
          rw [list_set_getD_eq _ _ _ _ _ hspM1Smm, hspm1, ite_eq_right (Nat.ne_of_lt hr)])
    have hNd0Raw : ∀ k : Fin P.p, topR0.getD k.val 0#8 =
        (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)).raw k :=
      fun k => pwq_i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
    dsimp only; rw [show st1.stride.toNat = bwenAlign8 P.p from hStrEq,
      show st1.sp.toNat = st0.sp.toNat from rfl, hConsF, hRestEq]
    refine pwq_poolInv_sos1_singleton hInvC (by unfold decodePwqNode; rwa [← hmm0Eq])
      (by rw [← hNd0Raw idxF]; exact hIdxTag)
      (fun j hne => by rw [← hNd0Raw j]; exact hUniqSo j (by rw [hjDone]; exact j.isLt) hne)
      (by unfold decodePwqNode; dsimp only [smm', mm']
          rw [list_set_getD_eq _ _ _ _ _ hspM1Smm, hspm1, ite_eq_left rfl, hmm0Eq])
      (fun j => by
        unfold decodePwqNode; dsimp only [sa']
        have h := hre.2.1 (st0.sp.toNat - 1) hspM1Lt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
        rw [hspm1, ite_eq_left rfl] at h; rw [h]; dsimp only [topR']
        rw [list_set_getD_eq topR0 0#8 idxBV.toNat j.val 2#8 hidxTop, hNd0Raw j]
        by_cases hji : j = idxF
        · subst hji; simp [idxF]
        · have hne : j.val ≠ idxBV.toNat := fun hv => hji (Fin.ext hv)
          simp only [hji, hne, ↓reduceIte]; rfl)

private theorem br_tag3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr stPtr gBV cntBV mm0 c0Ptr c1Ptr curPos1 jOut : BitVec 64}
    {mtag : BitVec 8} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs certWs : List (BitVec 64)} {st0 st1 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {c0R0 c1R1 : List (BitVec 8)} {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64} {Jfin : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = curPos1) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hStepRo : PwqStepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hsp0 : 0 < st0.sp.toNat)
    (hspLt : st0.sp.toNat < st0.maxDepth.toNat) (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hgLt : gBV.toNat < 64)
    (hmtagEq : mtag = BitVec.ofNat 8 (3 + gBV.toNat))
    (hcntLeP : cntBV.toNat ≤ P.p) (hFitC : curPos1.toNat + cntBV.toNat ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (hc0L : c0R0.length = bwenAlign8 P.p) (hc1L : c1R1.length = bwenAlign8 P.p)
    (hc1Eq0 : ∀ k : Fin P.p, c1R1.getD k.val 0#8 = c0R0.getD k.val 0#8)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hc0Ptr : c0Ptr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hc1Ptr : c1Ptr = st0.pStackAssign + st0.sp * st0.stride)
    (hm : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1R1 sb0.stackMmWs (Adj2Rest st0 sb0 R) m)
    (hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' → (ok = true → False) → Q (ok, ()) m')
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hNd0Raw : ∀ k : Fin P.p, c0R0.getD k.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw k)
    (hJfin : ∀ (c0F c1F : List (BitVec 8)) (smmF : List (BitVec 64)) (mF : Mem 64),
      c0F.length = bwenAlign8 P.p → c1F.length = bwenAlign8 P.p →
      smmF.length = st0.maxDepth.toNat →
      Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1F smmF (Adj2Rest st0 sb0 R) mF →
      (∀ r < st0.sp.toNat - 1, smmF.getD r 0#64 = sb0.stackMmWs.getD r 0#64) →
      PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (⟨fun j => c1F.getD j.val 0#8, smmF.getD st0.sp.toNat 0#64⟩ ::
          ⟨fun j => c0F.getD j.val 0#8, smmF.getD (st0.sp.toNat - 1) 0#64⟩ ::
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) →
      Jfin (jOut, ()) mF) :
    wp Γ Q X (brTag3Slice pBV compPtr certWPtr stPtr compDB gBV cntBV mm0 c0Ptr c1Ptr mtag
      jOut (Jfin, ())) m := by
  unfold brTag3Slice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hgMod : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    adj2_err_ret 8#64 hPt1 hPl1 hLv1 hMin1 (hSp1 ▸ Nat.le_of_lt hspLt) hsbWf hc0L hc1L
      hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt hc0Ptr hc1Ptr hm hQErr) (fun hBit0B => ?_)
  have hgFree : ((mm0 >>> gF.val) &&& 1#64) = 0#64 := by
    have h := pwq_bv64_eq_of_bne_false hBit0B; rwa [hgMod] at h
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cid0, rBV, ()) mL =>
      ∃ (c0L c1L : List (BitVec 8)) (S : Fin P.p → Bool),
        c0L.length = bwenAlign8 P.p ∧ c1L.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
        (rBV = 0#64 → ∀ j : Fin P.p, S j = false) ∧
        (∀ j : Fin P.p, S j = true → c0R0.getD j.val 0#8 = 0#8) ∧
        (pwq1HasCompDist st0.flags = true → ∀ j : Fin P.p, S j = true → compId j = cid0.toNat) ∧
        (∀ j : Fin P.p, c0L.getD j.val 0#8 = if S j then 1#8 else c0R0.getD j.val 0#8) ∧
        (∀ j : Fin P.p, c1L.getD j.val 0#8 = if S j then mtag else c0R0.getD j.val 0#8) ∧
        Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0L c1L sb0.stackMmWs (Adj2Rest st0 sb0 R) mL)
    (fun (_, rBV, ()) _ => cntBV.toNat - rBV.toNat)
    (fun Jr hJr => by
      fsteps_straight
      exact hJr (0#64, 0#64, ()) m ⟨c0R0, c1R1, fun _ => false, hc0L, hc1L, Nat.zero_le _,
        fun _ _ => rfl, fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h,
        fun _ => rfl, fun j => hc1Eq0 j, hm⟩)
    (fun Jr (cid0, rBV, ()) mL ⟨c0L, c1L, S, hc0LL, hc1LL, hrLe, hR0, hSUnd, hSCid, hc0At, hc1At,
      hmL⟩
      ihr => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hrUlt => ?_) (fun hrNot => ?_)
  · have hrLt : rBV.toNat < cntBV.toNat := pwq_ult_true_lt hrUlt
    have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hrLt 1)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hcntLeP hpM) 1) (by decide)))
    have hpr : (curPos1 + rBV).toNat = curPos1.toNat + rBV.toNat :=
      pwq_bv64_add_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hFitC)
        (Nat.lt_trans hclen58 (by decide)))
    have hprLt : (curPos1 + rBV).toNat < certWs.length :=
      hpr.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hFitC
    obtain ⟨RwL, hRwL⟩ := adj2_pull_ro hmL (fun mR hR => (hStepRo mR hR).2)
    fsteps_straight
    refine wp_st_ld_i64 30 st1.curPos (sep5_1.mp hmL) rfl (by decide) rfl ?_
    rw [hPos1]
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv hprLt hRwL) ?_
    let idxBV := certWs[(curPos1 + rBV).toNat]'hprLt
    refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
    have hE8b : Jerr8b () mL := hJerr8b mL
      (adj2_err_ret 8#64 hPt1 hPl1 hLv1 hMin1 (hSp1 ▸ Nat.le_of_lt hspLt) hsbWf hc0LL hc1LL
        hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt hc0Ptr hc1Ptr hmL hQErr)
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hE8b) (fun hIdxLtB => ?_)
    have hidxLt : idxBV.toNat < P.p := hpEq ▸ st_ule_false_lt hIdxLtB
    let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
    have hidxC0 : idxBV.toNat < c0L.length := hc0LL.symm ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
    have hidxC1 : idxBV.toNat < c1L.length := hc1LL.symm ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hidxC1 (sep5_3.mp hmL)) ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hE8b) (fun hC10B => ?_)
    have hc1Idx0 : c1L.getD idxF.val 0#8 = 0#8 := by
      rw [← getElem_eq_getD c1L 0#8 hidxC1 rfl]
      exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
        Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hC10B))
    have hSIdxF : S idxF = false := by
      cases hs : S idxF
      · rfl
      · rw [hc1At idxF, ite_eq_left hs, hmtagEq] at hc1Idx0
        exact False.elim ((pwq_bv8_3_add_ne gF).1 hc1Idx0)
    have hOrig0 : c0R0.getD idxF.val 0#8 = 0#8 := by
      rw [hc1At idxF, hSIdxF] at hc1Idx0; exact hc1Idx0
    refine pwq_wp_group_t (ts := [i64]) fun Jcid hJcid => ?_
    have hAfterCid : ∀ cidN : BitVec 64,
        (pwq1HasCompDist st0.flags = true → compId idxF = cidN.toNat ∧
          ∀ j : Fin P.p, S j = true → compId j = cidN.toNat) →
        Jcid (cidN, ()) mL := fun cidN hCidOk => hJcid (cidN, ()) mL (by
      fsteps_straight
      have hs0 := pwq_store_i8_bv (i := idxBV) 1#8 hidxC0 (sep5_2.mp hmL)
      refine head_wp_store (val := 1#8) (addr := c0Ptr + idxBV) rfl rfl hs0 fun m1 hm1R => ?_
      have hm1 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 (c0L.set idxBV.toNat 1#8) c1L sb0.stackMmWs
          (Adj2Rest st0 sb0 R) m1 := sep5_2.mpr hm1R
      fsteps_straight
      have hs1 := pwq_store_i8_bv (i := idxBV) mtag hidxC1 (sep5_3.mp hm1)
      refine head_wp_store (val := mtag) (addr := c1Ptr + idxBV) rfl rfl hs1 fun m2 hm2R => ?_
      fsteps_straight
      let S' : Fin P.p → Bool := fun j => if j = idxF then true else S j
      refine ihr (cidN, rBV + 1#64, ()) m2 (by dsimp only; rw [hr1]; exact pwq_n_sub_succ_lt hrLt)
        ⟨c0L.set idxBV.toNat 1#8, c1L.set idxBV.toNat mtag, S', by simp [hc0LL], by simp [hc1LL],
         hr1 ▸ hrLt, (fun h0 => by
           have := congrArg BitVec.toNat h0; rw [hr1] at this; cases this),
         fun j hj => ?_, fun hcd j hj => ?_, fun j => ?_, fun j => ?_, sep5_3.mpr hm2R⟩
      · dsimp only [S'] at hj; by_cases hji : j = idxF
        · subst hji; exact hOrig0
        · simp only [hji, ↓reduceIte] at hj; exact hSUnd j hj
      · dsimp only [S'] at hj; by_cases hji : j = idxF
        · subst hji; exact (hCidOk hcd).1
        · simp only [hji, ↓reduceIte] at hj; exact (hCidOk hcd).2 j hj
      · rw [list_set_getD_eq c0L 0#8 idxBV.toNat j.val 1#8 hidxC0]; dsimp only [S']
        by_cases hji : j = idxF
        · subst hji; simp [idxF]
        · have hne : j.val ≠ idxBV.toNat := fun hv => hji (Fin.ext hv)
          simp only [hji, hne, ↓reduceIte]; exact hc0At j
      · rw [list_set_getD_eq c1L 0#8 idxBV.toNat j.val mtag hidxC1]; dsimp only [S']
        by_cases hji : j = idxF
        · subst hji; simp [idxF]
        · have hne : j.val ≠ idxBV.toNat := fun hv => hji (Fin.ext hv)
          simp only [hji, hne, ↓reduceIte]; exact hc1At j)
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
      obtain ⟨RcL, hRcL⟩ := adj2_pull_ro hmL (fun mR hR => (hStepRo mR hR).1 hcd)
      refine pwq_wp_group_t (ts := [i64]) fun Jcid2 hJcid2 => ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hr0B => ?_) (fun hrNe0 => ?_)
      · fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hidxLt) hRcL) ?_
        let cidI := compWs[idxBV.toNat]'(hcompL hcd ▸ hidxLt)
        have hcidIEq : cidI.toNat = compId idxF := by
          dsimp only [cidI, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
        exact hJcid2 (cidI, ()) mL (hAfterCid cidI fun _ => ⟨hcidIEq.symm, fun j hj => by
          rw [hR0 (beq_iff_eq.mp hr0B) j] at hj; cases hj⟩)
      · fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hidxLt) hRcL) ?_
        let cidI := compWs[idxBV.toNat]'(hcompL hcd ▸ hidxLt)
        have hcidIEq : cidI.toNat = compId idxF := by
          dsimp only [cidI, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ =>
          adj2_err_ret 8#64 hPt1 hPl1 hLv1 hMin1 (hSp1 ▸ Nat.le_of_lt hspLt) hsbWf hc0LL hc1LL
            hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt hc0Ptr hc1Ptr hmL hQErr)
          (fun hEqCid => ?_)
        have hEqC : compId idxF = cid0.toNat := by
          dsimp only [cidI] at hcidIEq; rw [← hcidIEq, pwq_bv64_eq_of_bne_false hEqCid]
        exact hJcid2 (cid0, ()) mL (hAfterCid cid0 fun _ => ⟨hEqC, hSCid hcd⟩)
    · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
      exact hAfterCid cid0 fun h => by rw [hcd] at h; cases h
  · -- Loop done: `st->stack_mm[st->sp] = mm0 | (1ULL << g);`
    fsteps_straight
    refine wp_st_ld_i64 13 st1.pStackMm (sep5_1.mp hmL) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.1]
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hmL) rfl (by decide) rfl ?_
    rw [hSp1]
    have hspSmm : st0.sp.toNat < sb0.stackMmWs.length := hsbWf.2.2.2.2.2.2.1.symm ▸ hspLt
    let mm1 : BitVec 64 := mm0 ||| (1#64 <<< gF.val)
    have hshEq : mm0 ||| (1#64 <<< (gBV.toNat % 64)) = mm1 := by
      dsimp only [mm1, gF]; rw [hgMod]
    fsteps_straight
    have hsMm := pwq_store_u64_bv (i := st0.sp) mm1 hspSmm (sep5_4.mp hmL)
    refine head_wp_store (val := mm1) (addr := st0.pStackMm + st0.sp * 8#64)
      (by exact hshEq) rfl hsMm fun mF hmFR => ?_
    let smmF := sb0.stackMmWs.set st0.sp.toNat mm1
    refine hJfin c0L c1L smmF mF hc0LL hc1LL (by simp [smmF, hsbWf.2.2.2.2.2.2.1])
      (sep5_4.mpr hmFR)
      (fun r hr => by
        dsimp only [smmF]; rw [list_set_getD_eq _ _ _ _ _ hspSmm,
          ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hr (pwq_n_sub1_lt hsp0)))]) ?_
    refine pwq_poolInv_sos1_branch hInv0 (g := gF) (S := S)
      (by unfold decodePwqNode; rwa [← hmm0Eq])
      (fun j hj => by rw [← hNd0Raw j]; exact hSUnd j hj)
      (fun hcd j1 j2 h1 h2 => (hSCid hcd j1 h1).trans (hSCid hcd j2 h2).symm)
      (by unfold decodePwqNode; dsimp only [smmF]
          rw [list_set_getD_eq _ _ _ _ _ hspSmm, ite_eq_right (Nat.ne_of_lt (pwq_n_sub1_lt hsp0))])
      (by unfold decodePwqNode; dsimp only [smmF, mm1]
          rw [list_set_getD_eq _ _ _ _ _ hspSmm, ite_eq_left rfl, hmm0Eq])
      (fun j => by dsimp only; rw [hc0At j, hNd0Raw j])
      (fun j => by dsimp only; rw [hc1At j, hNd0Raw j, hmtagEq])

private theorem br_tag4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr stPtr gBV cntBV mm0 c0Ptr c1Ptr curPos1 : BitVec 64}
    {mtag : BitVec 8} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs certWs : List (BitVec 64)} {st0 st1 : BwenPwqStateStruct} {sb0 : PwqBufs}
    {c0R0 c1R1 : List (BitVec 8)} {tol : Rat} {R : Mem 64 → Prop} {m : Mem 64} {Jfin : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = curPos1) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hStepRo : PwqStepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ pwq1MaxP)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hsp0 : 0 < st0.sp.toNat)
    (hspLt : st0.sp.toNat < st0.maxDepth.toNat) (hMdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hgLt : gBV.toNat < 64)
    (hmtagEq : mtag = BitVec.ofNat 8 (3 + gBV.toNat))
    (hcntLeP : cntBV.toNat ≤ P.p) (hFitC : curPos1.toNat + cntBV.toNat ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (hc0L : c0R0.length = bwenAlign8 P.p) (hc1L : c1R1.length = bwenAlign8 P.p)
    (hc1Eq0 : ∀ k : Fin P.p, c1R1.getD k.val 0#8 = c0R0.getD k.val 0#8)
    (hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hc0Ptr : c0Ptr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hc1Ptr : c1Ptr = st0.pStackAssign + st0.sp * st0.stride)
    (hm : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1R1 sb0.stackMmWs (Adj2Rest st0 sb0 R) m)
    (hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
      st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqStateMem stPtr st' sb' ⋆ R) m' → (ok = true → False) → Q (ok, ()) m')
    (hInv0 : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hNd0Raw : ∀ k : Fin P.p, c0R0.getD k.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)).raw k)
    (hJfin : ∀ (c0F c1F : List (BitVec 8)) (smmF : List (BitVec 64)) (mF : Mem 64),
      c0F.length = bwenAlign8 P.p → c1F.length = bwenAlign8 P.p →
      smmF.length = st0.maxDepth.toNat →
      Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1F smmF (Adj2Rest st0 sb0 R) mF →
      (∀ r < st0.sp.toNat - 1, smmF.getD r 0#64 = sb0.stackMmWs.getD r 0#64) →
      PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (⟨fun j => c1F.getD j.val 0#8, smmF.getD st0.sp.toNat 0#64⟩ ::
          ⟨fun j => c0F.getD j.val 0#8, smmF.getD (st0.sp.toNat - 1) 0#64⟩ ::
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) →
      Jfin (pBV, ()) mF) :
    wp Γ Q X (brTag4Slice pBV certWPtr stPtr compDB gBV cntBV mm0 c0Ptr c1Ptr mtag
      (Jfin, ())) m := by
  unfold brTag4Slice
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hgMod : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  have hwf0 := hInv0.2.1 _ List.mem_cons_self
  have hNo255 : ∀ k : Fin P.p, c0R0.getD k.val 0#8 ≠ 255#8 := fun k h => by
    rw [hNd0Raw k] at h
    rcases hwf0.1 k with h0 | h1 | h2 | ⟨g', h3, _⟩
    · rw [h0] at h; cases h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · exact (pwq_bv8_3_add_ne g').2.2.2 (h3.symm.trans h)
  -- First, check `((mm0 >> g) & 1) == 0`
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    adj2_err_ret 8#64 hPt1 hPl1 hLv1 hMin1 (hSp1 ▸ Nat.le_of_lt hspLt) hsbWf hc0L hc1L
      hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt hc0Ptr hc1Ptr hm hQErr) (fun hBitNe0B => ?_)
  have hgAct : ((mm0 >>> gF.val) &&& 1#64) = 1#64 := by
    apply pwq_bit_test_ne_zero_iff.mp
    intro hz; dsimp only [gF] at hz; rw [← hgMod] at hz
    change (((mm0 >>> (gBV.toNat % 64)) &&& 1#64) == 0#64) = false at hBitNe0B
    rw [hz] at hBitNe0B; cases hBitNe0B
  -- Loop 1: mark indices `S` in `c0` as `FIXED0` (1) and in `c1` as sentinel `255`
  refine wp_loop_inv (ts := [i64])
    (fun (rBV, ()) mL =>
      ∃ (c0L c1L : List (BitVec 8)) (S : Fin P.p → Bool),
        c0L.length = bwenAlign8 P.p ∧ c1L.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
        (∀ j : Fin P.p, S j = true → c0R0.getD j.val 0#8 = mtag) ∧
        (∀ j : Fin P.p, c0L.getD j.val 0#8 = if S j then 1#8 else c0R0.getD j.val 0#8) ∧
        (∀ j : Fin P.p, c1L.getD j.val 0#8 = if S j then 255#8 else c0R0.getD j.val 0#8) ∧
        Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0L c1L sb0.stackMmWs (Adj2Rest st0 sb0 R) mL)
    (fun (rBV, ()) _ => cntBV.toNat - rBV.toNat)
    (fun Jr hJr => by
      fsteps_straight
      exact hJr (0#64, ()) m ⟨c0R0, c1R1, fun _ => false, hc0L, hc1L, Nat.zero_le _,
        fun _ h => Bool.noConfusion h, fun _ => rfl, fun j => hc1Eq0 j, hm⟩)
    (fun Jr (rBV, ()) mL ⟨c0L, c1L, S, hc0LL, hc1LL, hrLe, hSInG, hc0At, hc1At, hmL⟩ ihr => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hrUlt => ?_) (fun hrNot => ?_)
  · have hrLt : rBV.toNat < cntBV.toNat := pwq_ult_true_lt hrUlt
    have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hrLt 1)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hcntLeP hpM) 1) (by decide)))
    have hpr : (curPos1 + rBV).toNat = curPos1.toNat + rBV.toNat :=
      pwq_bv64_add_toNat (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hFitC)
        (Nat.lt_trans hclen58 (by decide)))
    have hprLt : (curPos1 + rBV).toNat < certWs.length :=
      hpr.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hFitC
    obtain ⟨RwL, hRwL⟩ := adj2_pull_ro hmL (fun mR hR => (hStepRo mR hR).2)
    fsteps_straight
    refine wp_st_ld_i64 30 st1.curPos (sep5_1.mp hmL) rfl (by decide) rfl ?_
    rw [hPos1]
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv hprLt hRwL) ?_
    let idxBV := certWs[(curPos1 + rBV).toNat]'hprLt
    refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
    have hE8b : Jerr8b () mL := hJerr8b mL
      (adj2_err_ret 8#64 hPt1 hPl1 hLv1 hMin1 (hSp1 ▸ Nat.le_of_lt hspLt) hsbWf hc0LL hc1LL
        hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt hc0Ptr hc1Ptr hmL hQErr)
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hE8b) (fun hIdxLtB => ?_)
    have hidxLt : idxBV.toNat < P.p := hpEq ▸ st_ule_false_lt hIdxLtB
    let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
    have hidxC0 : idxBV.toNat < c0L.length := hc0LL.symm ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
    have hidxC1 : idxBV.toNat < c1L.length := hc1LL.symm ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hidxC0 (sep5_2.mp hmL)) ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hE8b) (fun hC0EqM => ?_)
    have hc0IdxM : c0L.getD idxF.val 0#8 = mtag := by
      rw [← getElem_eq_getD c0L 0#8 hidxC0 rfl]
      exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
        Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hC0EqM))
    have hSIdxF : S idxF = false := by
      cases hs : S idxF
      · rfl
      · rw [hc0At idxF, ite_eq_left hs, hmtagEq] at hc0IdxM
        exact False.elim ((pwq_bv8_3_add_ne gF).2.1 hc0IdxM.symm)
    have hOrigM : c0R0.getD idxF.val 0#8 = mtag := by
      rw [hc0At idxF, hSIdxF] at hc0IdxM; exact hc0IdxM
    fsteps_straight
    have hs0 := pwq_store_i8_bv (i := idxBV) 1#8 hidxC0 (sep5_2.mp hmL)
    refine head_wp_store (val := 1#8) (addr := c0Ptr + idxBV) rfl rfl hs0 fun m1 hm1R => ?_
    have hm1 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 (c0L.set idxBV.toNat 1#8) c1L sb0.stackMmWs
        (Adj2Rest st0 sb0 R) m1 := sep5_2.mpr hm1R
    fsteps_straight
    have hs1 := pwq_store_i8_bv (i := idxBV) 255#8 hidxC1 (sep5_3.mp hm1)
    refine head_wp_store (val := 255#8) (addr := c1Ptr + idxBV) rfl rfl hs1 fun m2 hm2R => ?_
    fsteps_straight
    let S' : Fin P.p → Bool := fun j => if j = idxF then true else S j
    refine ihr (rBV + 1#64, ()) m2 (by dsimp only; rw [hr1]; exact pwq_n_sub_succ_lt hrLt)
      ⟨c0L.set idxBV.toNat 1#8, c1L.set idxBV.toNat 255#8, S', by simp [hc0LL], by simp [hc1LL],
       hr1 ▸ hrLt, fun j hj => ?_, fun j => ?_, fun j => ?_, sep5_3.mpr hm2R⟩
    · dsimp only [S'] at hj; by_cases hji : j = idxF
      · subst hji; exact hOrigM
      · simp only [hji, ↓reduceIte] at hj; exact hSInG j hj
    · rw [list_set_getD_eq c0L 0#8 idxBV.toNat j.val 1#8 hidxC0]; dsimp only [S']
      by_cases hji : j = idxF
      · subst hji; simp [idxF]
      · have hne : j.val ≠ idxBV.toNat := fun hv => hji (Fin.ext hv)
        simp only [hji, hne, ↓reduceIte]; exact hc0At j
    · rw [list_set_getD_eq c1L 0#8 idxBV.toNat j.val 255#8 hidxC1]; dsimp only [S']
      by_cases hji : j = idxF
      · subst hji; simp [idxF]
      · have hne : j.val ≠ idxBV.toNat := fun hv => hji (Fin.ext hv)
        simp only [hji, hne, ↓reduceIte]; exact hc1At j
  · -- Loop 2: `repl = comp_d ? 1 : 0`; rewrite `mtag -> repl` and `255 -> mtag`
    refine pwq_wp_group_t (ts := [i32]) fun Jrepl hJrepl => ?_
    have hAfterRepl : ∀ repl32 : BitVec 32,
        BitVec.setWidth 8 repl32 = (if pwq1HasCompDist st0.flags then 1#8 else 0#8) →
        Jrepl (repl32, ()) mL := fun repl32 hReplEq => hJrepl (repl32, ()) mL (by
      let repl8 : BitVec 8 := if pwq1HasCompDist st0.flags then 1#8 else 0#8
      fsteps_straight; rw [hReplEq]
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) m2 =>
          ∃ c1L2 : List (BitVec 8), c1L2.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            (∀ k : Fin P.p, c1L2.getD k.val 0#8 =
              if k.val < jBV.toNat then
                (if S k then mtag else if c0R0.getD k.val 0#8 =
                    mtag then repl8 else c0R0.getD k.val 0#8)
              else c1L.getD k.val 0#8) ∧
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0L c1L2 sb0.stackMmWs (Adj2Rest st0 sb0 R) m2)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J2 hJ2 => by
          fsteps_straight
          exact hJ2 (0#64, ()) mL ⟨c1L, hc1LL, Nat.zero_le _, fun _ => by simp, hmL⟩)
        (fun J2 (jBV, ()) m2 ⟨c1L2, hc1L2L, hjLe, hc1At2, hm2⟩ ih2 => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
      · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
        let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
        have hjC1 : jBV.toNat < c1L2.length := hc1L2L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
        have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        have hc1jOld : c1L2[jBV.toNat]'hjC1 = c1L.getD jF.val 0#8 := by
          rw [getElem_eq_getD c1L2 0#8 hjC1 rfl, hc1At2 jF]; dsimp only [jF]; simp
        refine pwq_wp_group_unit fun J2s hJ2s => ?_
        have hStep2 : ∀ (c1N : List (BitVec 8)) (m3 : Mem 64), c1N.length = bwenAlign8 P.p →
            (∀ k : Fin P.p, c1N.getD k.val 0#8 =
              if k.val < jBV.toNat + 1 then
                (if S k then mtag else if c0R0.getD k.val 0#8 =
                    mtag then repl8 else c0R0.getD k.val 0#8)
              else c1L.getD k.val 0#8) →
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0L c1N sb0.stackMmWs (Adj2Rest st0 sb0 R) m3 →
            J2s () m3 := fun c1N m3 hNL hNAt hm3 => hJ2s m3 (by
          fsteps_straight
          exact ih2 (jBV + 1#64, ()) m3 (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
            ⟨c1N, hNL, hj1 ▸ hjLt, hj1 ▸ hNAt, hm3⟩)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjC1 (sep5_3.mp hm2)) ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun hEqM => ?_) (fun hNeM => ?_)
        · have hjEqM : c1L.getD jF.val 0#8 = mtag :=
            hc1jOld ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEqM)
          have hSf : S jF = false := by
            cases hs : S jF
            · rfl
            · rw [hc1At jF, ite_eq_left hs, hmtagEq] at hjEqM
              exact False.elim ((pwq_bv8_3_add_ne gF).2.2.2 hjEqM.symm)
          have hOrigM : c0R0.getD jF.val 0#8 = mtag := by rw [hc1At jF, hSf] at hjEqM; exact hjEqM
          fsteps_straight
          have hs := pwq_store_i8_bv (i := jBV) repl8 hjC1 (sep5_3.mp hm2)
          refine head_wp_store (val := repl8) (addr := c1Ptr + jBV) rfl rfl hs fun m3 hm3R => ?_
          refine hStep2 (c1L2.set jBV.toNat repl8) m3 (by simp [hc1L2L]) (fun k => ?_)
            (sep5_3.mpr hm3R)
          rw [list_set_getD_eq c1L2 0#8 jBV.toNat k.val repl8 hjC1]
          by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF := Fin.ext hkj; subst hkf
            rw [show S jF = false from hSf, show c0R0.getD jF.val 0#8 = mtag from hOrigM]
            dsimp only [jF]; simp only [Nat.lt_succ_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [hkj, ↓reduceIte]; rw [hc1At2 k]
            by_cases hlt : k.val < jBV.toNat
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl1]
        · have hjNeM : c1L.getD jF.val 0#8 ≠ mtag :=
            hc1jOld ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNeM)
          refine pwq_wp_group_unit fun J2e hJ2e => ?_
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_i8_bv hjC1 (sep5_3.mp hm2)) ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun hEq255 => ?_) (fun hNe255 => ?_)
          · have hj255 : c1L.getD jF.val 0#8 = 255#8 :=
              hc1jOld ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEq255)
            have hSt : S jF = true := by
              cases hs : S jF
              · rw [hc1At jF, ite_eq_right (by rw [hs]; decide)] at hj255
                exact False.elim (hNo255 jF hj255)
              · rfl
            fsteps_straight
            have hs := pwq_store_i8_bv (i := jBV) mtag hjC1 (sep5_3.mp hm2)
            refine head_wp_store (val := mtag) (addr := c1Ptr + jBV) rfl rfl hs fun m3 hm3R => ?_
            refine hJ2e m3 (hStep2 (c1L2.set jBV.toNat mtag) m3 (by simp [hc1L2L]) (fun k => ?_)
              (sep5_3.mpr hm3R))
            rw [list_set_getD_eq c1L2 0#8 jBV.toNat k.val mtag hjC1]
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf
              rw [show S jF = true from hSt]; dsimp only [jF]
              simp only [Nat.lt_succ_self, ↓reduceIte]
            · simp only [hkj, ↓reduceIte]; rw [hc1At2 k]
              by_cases hlt : k.val < jBV.toNat
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                simp [hlt, hnl1]
          · have hjNe255 : c1L.getD jF.val 0#8 ≠ 255#8 :=
              hc1jOld ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe255)
            have hSf : S jF = false := by
              cases hs : S jF
              · rfl
              · rw [hc1At jF, ite_eq_left hs] at hjNe255; exact absurd rfl hjNe255
            have hOrigNeM : c0R0.getD jF.val 0#8 ≠ mtag := by
              rw [hc1At jF, hSf] at hjNeM; exact hjNeM
            refine hJ2e m2 (hStep2 c1L2 m2 hc1L2L (fun k => ?_) hm2)
            rw [hc1At2 k]
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf
              rw [hc1At jF, show S jF = false from hSf]; dsimp only [jF]
              simp only [Nat.lt_succ_self, Bool.false_eq_true, ↓reduceIte]
              rw [ite_eq_right (show c0R0.getD jBV.toNat 0#8 ≠ mtag from hOrigNeM)]
              simp only [ite_self]
            · by_cases hlt : k.val < jBV.toNat
              · simp [hlt, Nat.lt_succ_of_lt hlt]
              · have hnl1 : ¬(k.val < jBV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
                simp [hlt, hnl1]
      · have hjDone : jBV.toNat = P.p :=
          Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
        fsteps_straight
        refine wp_st_ld_i64 13 st1.pStackMm (sep5_1.mp hm2) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.1]
        fsteps_straight
        refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm2) rfl (by decide) rfl ?_
        rw [hSp1]
        have hspSmm : st0.sp.toNat < sb0.stackMmWs.length := hsbWf.2.2.2.2.2.2.1.symm ▸ hspLt
        fsteps_straight
        have hsMm := pwq_store_u64_bv (i := st0.sp) mm0 hspSmm (sep5_4.mp hm2)
        refine head_wp_store (val := mm0) (addr := st0.pStackMm + st0.sp * 8#64) rfl rfl hsMm
          fun mF hmFR => ?_
        let smmF := sb0.stackMmWs.set st0.sp.toNat mm0
        have hjEqP : jBV = pBV := BitVec.eq_of_toNat_eq (hjDone.trans hpEq.symm)
        rw [hjEqP]
        refine hJfin c0L c1L2 smmF mF hc0LL hc1L2L (by simp [smmF, hsbWf.2.2.2.2.2.2.1])
          (sep5_4.mpr hmFR)
          (fun r hr => by
            dsimp only [smmF]; rw [list_set_getD_eq _ _ _ _ _ hspSmm,
              ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hr (pwq_n_sub1_lt hsp0)))]) ?_
        refine pwq_poolInv_sos1_split hInv0 (g := gF) (S := S)
          (by unfold decodePwqNode; rwa [← hmm0Eq])
          (fun j hj => by rw [← hNd0Raw j, ← hmtagEq]; exact hSInG j hj)
          (by unfold decodePwqNode; dsimp only [smmF]
              rw [list_set_getD_eq _ _ _ _ _ hspSmm,
                ite_eq_right (Nat.ne_of_lt (pwq_n_sub1_lt hsp0))])
          (by unfold decodePwqNode; dsimp only [smmF]
              rw [list_set_getD_eq _ _ _ _ _ hspSmm, ite_eq_left rfl, hmm0Eq])
          (fun j => by dsimp only; rw [hc0At j, hNd0Raw j])
          (fun j => by
            dsimp only; have h := hc1At2 j; rw [hjDone] at h
            simp only [j.isLt, ↓reduceIte] at h
            rw [h, hNd0Raw j, hmtagEq]))
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · refine head_wp_trunc rfl (by decide) (head_wp_zext rfl (by decide) (head_wp_jump rfl rfl
        (hAfterRepl 1#32 (by rw [show pwq1HasCompDist st0.flags = true from hCompD ▸ hCdT]; rfl))))
    · refine head_wp_trunc rfl (by decide) (head_wp_zext rfl (by decide) (head_wp_jump rfl rfl
        (hAfterRepl 0#32 (by rw [show pwq1HasCompDist st0.flags = false from hCompD ▸ hCdF]; rfl))))

public theorem pwq1_step_branch_sos1_wp {Γ : Env} :
    ∀ a m Q X, pwq1StepBranchSos1Spec a m Q X →
      wp Γ Q X (pwq1_step_branch_sos1_body Val Cont a) m := by
  intro (pBV, compPtr, certWPtr, clenW, tag, stPtr, ()) m Q X hPre
  rcases hPre with ⟨P, ch, lam0, compWs, certWs, st0, sb0, tol, R,
    hm, hStepRo, hTagV, hpEq, hp1, hpM, hcompL, hclenEq, hclen58, hposLe, hsbWf, hStrEq,
    hSpLe, hMdLe, hInv0, hQ⟩
  rw [br_decomp]; unfold brHeadSlice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  obtain ⟨Rst0, hmSt0⟩ := st_noProb_pull_st hm
  fsteps_straight
  refine wp_st_ld_i64 21 st0.flags hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 27 st0.stride hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
  · exact br_tag2_wp hm hStepRo hpEq hpM hcompL hclenEq hclen58 hsbWf hStrEq hSpLe hMdLe
      rfl hInv0 hQ
  · fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
    · exact br_tag5_wp hm hStepRo hpEq hpM hclenEq hclen58 hposLe hsbWf hStrEq hSpLe hMdLe hInv0 hQ
    · unfold brTag34Slice
      have hErr0 : ∀ m', (PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := 8#64 } }
          sb0 ⋆ R) m' → Q (false, ()) m' := fun m' hm' =>
        hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 m'
          (pwqPtEq_refl st0) rfl rfl rfl hSpLe rfl rfl rfl rfl hsbWf hm'
          (fun h => Bool.noConfusion h)
      refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
      have hE8 : Jerr8 () m := hJerr8 m (st_noProb_err 8#64 hm hErr0)
      fsteps_straight
      refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpNe0 => ?_)
      have hsp0 : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hSpNe0)
      fsteps_straight
      refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_st_ld_i64 24 st0.maxDepth hmSt0 rfl (by decide) rfl ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpLtB => ?_)
      have hspLt : st0.sp.toNat < st0.maxDepth.toNat := st_ule_false_lt hSpLtB
      fsteps_straight
      refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
      have hPos2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
        pwq_bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
          (hclenEq ▸ Nat.le_of_lt hclen58)) 2) (by decide))
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8) (fun hPos2Ok => ?_)
      have hPos2Le : st0.curPos.toNat + 2 ≤ certWs.length := by
        have h := pwq_ult_false_not_lt hPos2Ok
        change ¬ clenW.toNat < (st0.curPos + 2#64).toNat at h
        rw [hclenEq, hPos2] at h; exact Nat.le_of_not_lt h
      have hPosLtC : st0.curPos.toNat < certWs.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hPos2Le
      have hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
          (hclenEq ▸ Nat.le_of_lt hclen58)) 1) (by decide))
      have hPos1LtC : (st0.curPos + 1#64).toNat < certWs.length :=
        hPos1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hPos2Le
      obtain ⟨Rw0, hRw0⟩ := (pwq_stepRo_lift hm hStepRo).2
      fsteps_straight
      refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv hPosLtC hRw0) ?_
      let gBV := certWs[st0.curPos.toNat]'hPosLtC
      fsteps_straight
      refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv hPos1LtC hRw0) ?_
      let cntBV := certWs[(st0.curPos + 1#64).toNat]'hPos1LtC
      let c0Ptr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
      let c1Ptr := st0.pStackAssign + st0.sp * st0.stride
      let c0R0 :=
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
      let c1R0 := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
      have hc0L : c0R0.length = bwenAlign8 P.p :=
        pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt)
      have hc1L : c1R0.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspLt
      have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
      have hSp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hspLt hMdLe) 1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hpM 2) 1) (by decide)))
      have hmA0 :=
        adj2_unpack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt rfl rfl hm
      fsteps_straight
      refine wp_st_ld_i64 30 st0.curPos (sep5_1.mp hmA0) rfl (by decide) rfl ?_
      fsteps_straight
      let st1 : BwenPwqStateStruct := { st0 with curPos := st0.curPos + 2#64 }
      have hsPos := pwqSt_st_i64 30 (st0.curPos + 2#64) (sep5_1.mp hmA0) (by decide) st1 rfl
      refine head_wp_store (val := st0.curPos + 2#64) (addr := stPtr + 240#64) rfl rfl hsPos
        fun m1 hm1R => ?_
      have hm1 : Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1R0 sb0.stackMmWs
        (Adj2Rest st0 sb0 R) m1 :=
        sep5_1.mpr hm1R
      have hQErr : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
          PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
          st'.minDLo = st0.minDLo → st'.sp.toNat ≤ st0.maxDepth.toNat →
          sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
          sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
          PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
          (PwqStateMem stPtr st' sb' ⋆ R) m' → (ok = true → False) → Q (ok, ()) m' :=
        fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' hF =>
          hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' (fun ht => False.elim (hF ht))
      fsteps_straight
      refine wp_st_ld_i64 13 st1.pStackMm (sep5_1.mp hm1) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm1) rfl (by decide) rfl ?_
      have hspM1Smm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
        hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Smm (sep5_4.mp hm1)) ?_
      let mm0 := sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Smm
      have hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := by
        dsimp only [mm0]; rw [getElem_eq_getD _ 0#64 hspM1Smm rfl, hspm1]
      refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
      have hE8b : Jerr8b () m1 := hJerr8b m1
        (adj2_err_ret (st := st1) 8#64 (pwqPtEq_refl st0) rfl rfl rfl hSpLe hsbWf hc0L hc1L
          hsbWf.2.2.2.2.2.2.1 hsp0 hspLt hStrEq hProdLt rfl rfl hm1 hQErr)
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun hgLtB => ?_)
      have hgLt : gBV.toNat < 64 := st_ule_false_lt hgLtB
      let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun _ => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun hCntLeB => ?_)
      have hcntLeP : cntBV.toNat ≤ P.p := Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hCntLeB)
      fsteps_straight
      refine wp_st_ld_i64 30 st1.curPos (sep5_1.mp hm1) rfl (by decide) rfl ?_
      have hEndToNat : ((st0.curPos + 2#64) + cntBV).toNat = st0.curPos.toNat + 2 +
        cntBV.toNat := by
        rw [pwq_bv64_add_toNat (by
          rw [hPos2]; exact Nat.lt_of_le_of_lt (Nat.add_le_add hPos2Le (Nat.le_trans hcntLeP hpM))
            (Nat.lt_trans (Nat.add_lt_add_right hclen58 _) (by decide))), hPos2]
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun hFitB => ?_)
      have hFitC : (st0.curPos + 2#64).toNat + cntBV.toNat ≤ certWs.length := by
        have h := pwq_ult_false_not_lt hFitB; rw [hclenEq, hEndToNat] at h
        rw [hPos2]; exact Nat.le_of_not_lt h
      fsteps_straight
      refine wp_st_ld_i64 12 st1.pStackAssign (sep5_1.mp hm1) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm1) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_st_ld_i64 12 st1.pStackAssign (sep5_1.mp hm1) rfl (by decide) rfl ?_
      fsteps_straight
      refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hm1) rfl (by decide) rfl ?_
      fsteps_straight
      have hmtagEq : BitVec.setWidth 8 (BitVec.setWidth 64 3#32 + gBV) =
          BitVec.ofNat 8 (3 + gF.val) := pwq_bv8_setWidth8_3_add gBV hgLt
      -- Copy `c0R0[0..p-1]` into `c1`
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) m2 =>
          ∃ c1L : List (BitVec 8), c1L.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            (∀ k : Fin P.p, k.val < jBV.toNat → c1L.getD k.val 0#8 = c0R0.getD k.val 0#8) ∧
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0R0 c1L sb0.stackMmWs (Adj2Rest st0 sb0 R) m2)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J1 hJ1 => by
          fsteps_straight
          exact hJ1 (0#64, ()) m1 ⟨c1R0, hc1L, Nat.zero_le _,
            fun _ hk => absurd hk (Nat.not_lt_zero _), hm1⟩)
        (fun J1 (jBV, ()) m2 ⟨c1L, hc1LL, hjLe, hcpSo, hm2⟩ ih1 => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
      · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
        have hjC0 : jBV.toNat < c0R0.length := hc0L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
        have hjC1 : jBV.toNat < c1L.length := hc1LL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
        have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjC0 (sep5_2.mp hm2)) ?_
        let v := c0R0[jBV.toNat]'hjC0
        have hs := pwq_store_i8_bv (i := jBV) v hjC1 (sep5_3.mp hm2)
        refine head_wp_store (val := v) (addr := c1Ptr + jBV) rfl rfl hs fun m3 hm3R => ?_
        fsteps_straight
        refine ih1 (jBV + 1#64, ()) m3 (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
          ⟨c1L.set jBV.toNat v, by simp [hc1LL], hj1 ▸ hjLt, fun k hk => ?_, sep5_3.mpr hm3R⟩
        rw [hj1] at hk; rw [list_set_getD_eq c1L 0#8 jBV.toNat k.val v hjC1]
        by_cases hkj : k.val = jBV.toNat
        · simp only [hkj, ↓reduceIte]; exact getElem_eq_getD c0R0 0#8 hjC0 rfl
        · simp only [hkj, ↓reduceIte]; exact hcpSo k (pwq_n_lt_succ_ne hk hkj)
      · have hjDone : jBV.toNat = P.p :=
          Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
        have hc1Eq0 : ∀ k : Fin P.p, c1L.getD k.val 0#8 = c0R0.getD k.val 0#8 :=
          fun k => hcpSo k (by rw [hjDone]; exact k.isLt)
        have hCons0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
          (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hsp0
        have hInvC : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat pool tol (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs
              sb0.stackMmWs (st0.sp.toNat - 1) :: decodePwqStack P.p (bwenAlign8 P.p)
              sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) := by
                rwa [hStrEq, hCons0] at hInv0
        have hNd0Raw : ∀ k : Fin P.p, c0R0.getD k.val 0#8 =
            (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
                1)).raw k :=
          fun k => pwq_i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
        refine pwq_wp_group_t (ts := [i64]) fun Jfin hJfin => ?_
        have hAfter34 : ∀ (jDummy : BitVec 64) (c0F c1F : List (BitVec 8)) (smmF : List (BitVec 64))
            (mF : Mem 64),
            c0F.length = bwenAlign8 P.p → c1F.length = bwenAlign8 P.p →
            smmF.length = st0.maxDepth.toNat →
            Adj2Mem stPtr c0Ptr c1Ptr st0 st1 c0F c1F smmF (Adj2Rest st0 sb0 R) mF →
            (∀ r < st0.sp.toNat - 1, smmF.getD r 0#64 = sb0.stackMmWs.getD r 0#64) →
            PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
              st0.poolM.toNat pool tol
              (⟨fun j => c1F.getD j.val 0#8, smmF.getD st0.sp.toNat 0#64⟩ ::
                ⟨fun j => c0F.getD j.val 0#8, smmF.getD (st0.sp.toNat - 1) 0#64⟩ ::
                decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
                    1)) →
            Jfin (jDummy, ()) mF := fun jDummy c0F c1F smmF mF hc0FL hc1FL hsmmFL hmF hOth hInvF =>
          hJfin (jDummy, ()) mF (by
            fsteps_straight
            refine wp_st_ld_i64 29 st1.sp (sep5_1.mp hmF) rfl (by decide) rfl ?_
            fsteps_straight
            let st2 : BwenPwqStateStruct := { st1 with sp := st0.sp + 1#64 }
            refine wp_st_st_i64 29 (st0.sp + 1#64) (st' := st2) (sep5_1.mp hmF) rfl rfl (by decide)
              (pwqStWords_set_sp st1 (st0.sp + 1#64)) fun m3 hm3R => ?_
            have hm3 : Adj2Mem stPtr c0Ptr c1Ptr st0 st2 c0F c1F smmF (Adj2Rest st0 sb0 R) m3 :=
              sep5_1.mpr hm3R
            fsteps_straight
            refine wp_st_ld_i64 30 st2.curPos (sep5_1.mp hm3) rfl (by decide) rfl ?_
            fsteps_straight
            let stF : BwenPwqStateStruct := { st2 with curPos := (st0.curPos + 2#64) + cntBV }
            refine wp_st_st_i64 30 ((st0.curPos + 2#64) + cntBV) (st' := stF) (sep5_1.mp hm3)
              rfl rfl (by decide) (pwqStWords_set_curPos st2 ((st0.curPos + 2#64) + cntBV))
              fun m4 hm4R => ?_
            let saF := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ c0F ++ c1F ++
              sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
            have hre := pwq_array_i8_adj_rows_rejoin (base := st0.pStackAssign) (spBV := st0.sp)
              (sBV := st0.stride) hsbWf.2.2.2.2.2.1 hc0FL hc1FL hsp0 hspLt hStrEq hProdLt
            have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
                { sb0 with stackAssignBs := saF, stackMmWs := smmF } :=
              ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hre.1, hsmmFL,
               hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
               hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
            refine head_wp_ret rfl (hQ true stF
              { sb0 with stackAssignBs := saF, stackMmWs := smmF } m4
              (pwqPtEq_refl st0) rfl rfl rfl (hSp1 ▸ hspLt) rfl rfl rfl rfl hsbFWf
              (adj2_pack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hc0FL hc1FL hsp0 hspLt hStrEq hProdLt
                rfl rfl (sep5_1.mpr hm4R))
              fun _ => ?_)
            refine ⟨by rw [show stF.curPos.toNat = st0.curPos.toNat + 2 +
                cntBV.toNat from hEndToNat]
                       exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _),
                    by rw [show stF.curPos.toNat = st0.curPos.toNat + 2 +
                        cntBV.toNat from hEndToNat,
                           hclenEq]; rwa [hPos2] at hFitC, ?_⟩
            have hConsF1 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
              (sa := saF) (sm := smmF) (Nat.succ_pos st0.sp.toNat)
            have hConsF0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
              (sa := saF) (sm := smmF) hsp0
            have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF smmF (st0.sp.toNat - 1) =
                decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
                    1) :=
              pwq_decodeStack_congr (st0.sp.toNat - 1)
                (fun r hr j => by
                  have h := hre.2.1 r (Nat.lt_trans hr (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt))
                    j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
                  rw [ite_eq_right (Nat.ne_of_lt hr),
                    ite_eq_right (Nat.ne_of_lt (Nat.lt_trans hr (pwq_n_sub1_lt hsp0)))] at h
                  exact h)
                hOth
            have hN1Eq : decodePwqNode P.p (bwenAlign8 P.p) saF smmF st0.sp.toNat =
                ⟨fun j => c1F.getD j.val 0#8, smmF.getD st0.sp.toNat 0#64⟩ := by
              unfold decodePwqNode; congr 1; funext j
              have h := hre.2.1 st0.sp.toNat hspLt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
              rw [ite_eq_right (Nat.ne_of_gt (pwq_n_sub1_lt hsp0)), ite_eq_left rfl] at h; exact h
            have hN0Eq : decodePwqNode P.p (bwenAlign8 P.p) saF smmF (st0.sp.toNat - 1) =
                ⟨fun j => c0F.getD j.val 0#8, smmF.getD (st0.sp.toNat - 1) 0#64⟩ := by
              unfold decodePwqNode; congr 1; funext j
              have h := hre.2.1 (st0.sp.toNat - 1) (Nat.lt_trans (pwq_n_sub1_lt hsp0) hspLt) j.val
                (Nat.lt_of_lt_of_le j.isLt hStrGe)
              rw [ite_eq_left rfl] at h; exact h
            dsimp only; rw [show stF.stride.toNat = bwenAlign8 P.p from hStrEq,
              show stF.sp.toNat = st0.sp.toNat + 1 from hSp1, hConsF1, Nat.succ_sub_one, hConsF0,
              hN1Eq, hN0Eq, hRestEq]; exact hInvF)
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · exact br_tag3_wp (st1 := st1) (curPos1 := st0.curPos + 2#64) (jOut := jBV)
            (pwqPtEq_refl st0) rfl rfl rfl rfl rfl hStepRo hpEq hpM hcompL hsbWf
            hStrEq hsp0 hspLt hMdLe rfl hgLt hmtagEq hcntLeP hFitC hclen58 hc0L hc1LL hc1Eq0
            hmm0Eq rfl rfl hm2 hQErr hInvC hNd0Raw (hAfter34 jBV)
        · exact br_tag4_wp (st1 := st1) (curPos1 := st0.curPos + 2#64)
            (pwqPtEq_refl st0) rfl rfl rfl rfl rfl hStepRo hpEq hpM hsbWf
            hStrEq hsp0 hspLt hMdLe rfl hgLt hmtagEq hcntLeP hFitC hclen58 hc0L hc1LL hc1Eq0
            hmm0Eq rfl rfl hm2 hQErr hInvC hNd0Raw (hAfter34 pBV)

/-! ## 3. Function 15: `pwq1_step_infeas_collapse_wp` (Tags 6, 7, 8) -/

public theorem pwq1_step_infeas_collapse_wp {Γ : Env} :
    ∀ a m Q X, pwq1StepInfeasCollapseSpec a m Q X →
      wp Γ Q X (pwq1_step_infeas_collapse_body Val Cont a) m := by
  intro (probPtr, compPtr, tag, stPtr, ()) m Q X hPre
  rcases hPre with ⟨ps, pb, P, ch, lam0, compWs, st0, sb0, tol, R,
    hm, hRoComp, hTagV, hVal, hcompL, hsbWf, hStrEq, hKLe, hSpLe, hMdLe, hMinEff,
    ⟨hValid, hInv0⟩, hQ⟩
  rw [inf_decomp]; unfold infHeadSlice
  have hpEq := hVal.hp; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
  obtain ⟨Rst0, hmSt0⟩ := pwqState_pull_st hm
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    pwqState_st_err_full 8#64 hm fun m' hm' =>
      hQ false { st0 with cert := { st0.cert with err_code := 8#64 } } sb0 m'
        (pwqPtEq_refl st0) rfl rfl rfl rfl hSpLe rfl rfl rfl rfl hsbWf hm'
        (fun h => Bool.noConfusion h)) (fun hSpNe0 => ?_)
  have hsp0 : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hSpNe0)
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hsp0
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (pwq_n_sub1_lt hsp0) hSpLe
  fsteps_straight
  refine wp_prob_ld_i64 1 ps.p (by simp only [sep_assoc] at hm; exact hm) rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 22 st0.cardK hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 21 st0.flags hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 21 st0.flags hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 21 st0.flags hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 12 st0.pStackAssign hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 27 st0.stride hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 13 st0.pStackMm hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  obtain ⟨Rmm0, hmMm0⟩ := pwqState_pull_stackMm hm
  have hspM1Smm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
    hsbWf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ hspM1Lt
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hspM1Smm hmMm0) ?_
  let mm0 := sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Smm
  have hmm0Eq : mm0 = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := by
    dsimp only [mm0]; rw [getElem_eq_getD _ 0#64 hspM1Smm rfl, hspm1]
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topR0 := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htop0L : topR0.length = bwenAlign8 P.p := pwq_i8_row_take_len hsbWf.2.2.2.2.2.1 hspM1Lt
  have hTopEq : ∀ j : Fin P.p, topR0.getD j.val 0#8 =
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw j :=
    fun j => pwq_i8_row_take_getD (Nat.lt_of_lt_of_le j.isLt hStrGe)
  have hmInf := inf_unpack (pwqPtEq_refl st0) hsbWf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hm
  have hCons0 := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
    (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hsp0
  have hInvC : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)) := by
    rwa [hStrEq, hCons0] at hInv0
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
  · exact inf_tag6_wp hVal hRoComp hcompL hsbWf hStrEq hsp0 hSpLe hMdLe hMinEff
      rfl rfl rfl htop0L rfl hmm0Eq hTopEq hValid hInvC hmInf hQ
  · fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
    · exact inf_tag7_wp hpEq hpM hsbWf hStrEq hsp0 hSpLe hMdLe htop0L rfl hmm0Eq hTopEq hInvC hmInf
        hQ
    · exact inf_tag8_wp hpEq hpM hsbWf hStrEq hsp0 hSpLe hMdLe rfl htop0L rfl hmm0Eq hTopEq hInvC
        hmInf hQ

#assert_std3 pwq1_step_branch_sos1_wp
#assert_std3 pwq1_step_infeas_collapse_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Stack
