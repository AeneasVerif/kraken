/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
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
# `NumOpt.Proofs.L0.PwqChecker.Screen`: Verified Safe Screening Step (Function 13)

Discharges `pwq1StepScreenSpec` (`pwq1_step_screen`, tag 11: `FIX0`, `FIX1`, `MP_COMP`, `MP_DOM0`)
cleanly in FrameCalc V2 (`<= std3`, zero `grind`, zero `omega`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Screen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
open scoped LeanQbe.T.FC

/-! ## 1. `ScrMem`, Positional Combinators, & Sub-AST Slices -/

private def ScrMem (stPtr topPtr : BitVec 64) (st0 st : BwenPwqStateStruct)
    (topR : List (BitVec 8)) (smm mmax mcnt cj dhp : List (BitVec 64))
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  BwenPwqStateMem stPtr st ⋆ array (t := i8) topPtr topR ⋆ array64 st0.pStackMm smm ⋆
    array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
    array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp ⋆ Rest

private def ScrRest (probPtr : BitVec 64) (ps : BwenPwqProbStruct) (pb : PwqProbBufs)
    (st0 : BwenPwqStateStruct) (sb1 : PwqBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let r := st0.sp.toNat - 1; let s := st0.stride.toNat
  PwqProbMem probPtr ps pb ⋆ array64 st0.pPoolPHi sb1.poolPHiWs ⋆
    array64 st0.pPoolBeta sb1.poolBetaWs ⋆ array64 st0.pWork2n sb1.w2nWs ⋆
    array64 st0.pColNormHi sb1.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb1.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign (sb1.stackAssignBs.take (r * s)) ⋆
    array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (r * s + s))
      (sb1.stackAssignBs.drop (r * s + s)) ⋆
    array64 st0.pClG sb1.clGWs ⋆ array64 st0.pTmpBeta sb1.tmpBetaWs ⋆ R

private def ScrErrQ (P : UnifiedProb) (stPtr topPtr : BitVec 64)
    (st0 st1 : BwenPwqStateStruct) (mmax mcnt cj dhp : List (BitVec 64))
    (Rest : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (errC : BitVec 64) (topR : List (BitVec 8)) (smm : List (BitVec 64)) (m' : Mem 64),
    topR.length = bwenAlign8 P.p → smm.length = st0.maxDepth.toNat →
    ScrMem stPtr topPtr st0 { st1 with cert := { st1.cert with err_code := errC } }
      topR smm mmax mcnt cj dhp Rest m' → Q (false, ()) m'

private def ScrNodeInv (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (K : Nat) (dmin uM : Rat) (compId : Fin P.p → Nat)
    (nd0 : PwqNode P.p) (spM1 : Nat) (smm0 : List (BitVec 64))
    (topR : List (BitVec 8)) (smm : List (BitVec 64)) (mmCur : BitVec 64) : Prop :=
  let ndCur : PwqNode P.p := ⟨fun j => topR.getD j.val 0#8, mmCur⟩
  topR.length = bwenAlign8 P.p ∧ smm.length = smm0.length ∧
  smm.getD spM1 0#64 = mmCur ∧
  (∀ i : Nat, i ≠ spM1 → smm.getD i 0#64 = smm0.getD i 0#64) ∧
  PwqScreenRefine nd0 ndCur ∧
  PwqNodeWf flags compId ndCur ∧
  ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
    PwqNodeConsistentRaw nd0 β → pwqL0Obj P ch lam0 β ≤ uM →
    PwqNodeConsistentRaw ndCur β

private theorem sep_scr1 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]
private theorem sep_scr2 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc A B]
private theorem sep_scr3 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc B C, pwq_sep_lc A C]
private theorem sep_scr4 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc C D, pwq_sep_lc B D, pwq_sep_lc A D]
private theorem sep_scr5 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc D E, pwq_sep_lc C E, pwq_sep_lc B E, pwq_sep_lc A E]
private theorem sep_scr6 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (F ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc E F, pwq_sep_lc D F, pwq_sep_lc C F, pwq_sep_lc B F, pwq_sep_lc A F]
private theorem sep_scr7 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m ↔ (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ H)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc F G, pwq_sep_lc E G, pwq_sep_lc D G, pwq_sep_lc C G, pwq_sep_lc B G,
    pwq_sep_lc A G]

private theorem scr_pull_rest {stPtr topPtr : BitVec 64} {st0 st : BwenPwqStateStruct}
    {topR : List (BitVec 8)} {smm mmax mcnt cj dhp : List (BitVec 64)}
    {Rest Q : Mem 64 → Prop} {m : Mem 64}
    (hm : ScrMem stPtr topPtr st0 st topR smm mmax mcnt cj dhp Rest m)
    (hro : ∀ mR, Rest mR → ∃ Rx, (Q ⋆ Rx) mR) : ∃ Rx, (Q ⋆ Rx) m :=
  pwq_lift_ro (P := BwenPwqStateMem stPtr st ⋆ array (t := i8) topPtr topR ⋆
    array64 st0.pStackMm smm ⋆ array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
    array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp) hm hro

private theorem scr_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {P : UnifiedProb} {stPtr topPtr : BitVec 64} {st0 st1 : BwenPwqStateStruct}
    {topR : List (BitVec 8)} {smm mmax mcnt cj dhp : List (BitVec 64)}
    {Rest : Mem 64 → Prop} (errC : BitVec 64)
    (htopL : topR.length = bwenAlign8 P.p) (hsmmL : smm.length = st0.maxDepth.toNat)
    (hm : ScrMem stPtr topPtr st0 st1 topR smm mmax mcnt cj dhp Rest m)
    (hErr : ScrErrQ P stPtr topPtr st0 st1 mmax mcnt cj dhp Rest Q) :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hs := pwqSt_st_i64 4 errC (sep_scr1.mp hm) (by decide)
    { st1 with cert := { st1.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  exact head_wp_ret rfl (hErr errC topR smm m' htopL hsmmL (sep_scr1.mpr hm'))

private theorem scr_unpack_state {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st1 : BwenPwqStateStruct}
    {sb1 : PwqBufs} {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq st1 st0) (hsaL : sb1.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p)
    (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st1 sb1 ⋆ R) m) :
    ScrMem stPtr topPtr st0 st1
      ((sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p)).take (bwenAlign8 p))
      sb1.stackMmWs sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs
      (ScrRest probPtr ps pb st0 sb1 R) m := by
  unfold PwqStateMem at hm
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
  rw [pwq_array_i8_row_split (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hsaL (hspm1.symm ▸ hspLt) hStr hProd, hspm1, ← htopPtr] at hm
  unfold ScrMem ScrRest; rw [hStr]; simp only [sep_assoc] at hm ⊢
  rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (BwenPwqStateMem stPtr st1)] at hm
  repeat (first
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array (t := i8) topPtr _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 st0.pStackMm _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 st0.pMpMax _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 st0.pMpCnt _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 st0.pCjBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pClG _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) (st0.pStackAssign + _) _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pStackAssign _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array (t := i8) st0.pColNormOk _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pColNormHi _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pWork2n _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolBeta _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (array64 st0.pPoolPHi _) (array64 st0.pDhpBuf _)] at hm
    | rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 st0.pDhpBuf _)] at hm)
  exact hm

private theorem scr_pack_state {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 stF : BwenPwqStateStruct}
    {sb1 : PwqBufs} {topR : List (BitVec 8)} {smm : List (BitVec 64)}
    {p : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hPt : PwqPtEq stF st0) (hsaL : sb1.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 p)
    (htopL : topR.length = bwenAlign8 p) (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hspLt : st0.sp.toNat - 1 < st0.maxDepth.toNat)
    (hStr : st0.stride.toNat = bwenAlign8 p)
    (hProd : st0.maxDepth.toNat * bwenAlign8 p < 2 ^ 40)
    (htopPtr : topPtr = st0.pStackAssign + (st0.sp - 1#64) * st0.stride)
    (hm : ScrMem stPtr topPtr st0 stF topR smm sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs
      (ScrRest probPtr ps pb st0 sb1 R) m) :
    let sa' := sb1.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 p) ++ topR ++
      sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 p + bwenAlign8 p)
    (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr stF { sb1 with stackAssignBs := sa', stackMmWs := smm } ⋆ R) m := by
  have hre := (pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hsaL htopL (hspm1.symm ▸ hspLt) hStr hProd).2.2
  rw [hspm1, ← htopPtr] at hre
  unfold PwqStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1]
  dsimp only; rw [← hre]
  unfold ScrMem ScrRest at hm; rw [hStr] at hm; simp only [sep_assoc] at hm ⊢
  repeat (first
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (BwenPwqStateMem stPtr stF) (PwqProbMem probPtr ps pb)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolPHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pPoolBeta _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pWork2n _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array64 st0.pColNormHi _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array (t := i8) topPtr _) (array (t := i8) st0.pColNormOk _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) st0.pStackAssign _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pStackMm _) (array (t := i8) (st0.pStackAssign + _) _)] at hm
    | rw [pwq_sep_lc (array64 st0.pDhpBuf _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pCjBuf _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpCnt _) (array64 st0.pClG _)] at hm
    | rw [pwq_sep_lc (array64 st0.pMpMax _) (array64 st0.pClG _)] at hm)
  exact hm

private theorem scr_poolInv_replace_top {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin tol : Rat}
    {compId : Fin P.p → Nat} {pool : TopMPool P.p} {nd0 ndF : PwqNode P.p}
    {rest : List (PwqNode P.p)}
    (hInv : PwqPoolInv P ch lam0 flags K dmin compId M pool tol (nd0 :: rest))
    (hFull : pool.len = M) (hM0 : 0 < M) (hTolNN : 0 ≤ tol) (hwfF : PwqNodeWf flags compId ndF)
    (hKeep : ∀ β : RVec P.p, PwqFeas P flags K dmin compId β →
      PwqNodeConsistentRaw nd0 β → pwqL0Obj P ch lam0 β ≤ pool.pHi (M - 1) →
      PwqNodeConsistentRaw ndF β) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol (ndF :: rest) := by
  refine ⟨hInv.1, fun x hx => ?_, fun β hβ => ?_⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact hwfF
    · exact hInv.2.1 x (List.mem_cons_of_mem _ hr)
  · rcases hInv.2.2 β hβ with h1 | ⟨x, hx, hcons⟩ | h3
    · exact Or.inl h1
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hr
      · by_cases hle : pwqL0Obj P ch lam0 β ≤ pool.pHi (M - 1)
        · exact Or.inr (Or.inl ⟨ndF, List.mem_cons_self, hKeep β hβ hcons hle⟩)
        · refine Or.inr (Or.inr ⟨hFull, hM0, ?_⟩)
          have hlt : pool.pHi (M - 1) < pwqL0Obj P ch lam0 β := Rat.not_le.mp hle
          exact pwq_r_tr (pwq_r_sub_np (Rat.le_of_lt hlt)) hTolNN
      · exact Or.inr (Or.inl ⟨x, List.mem_cons_of_mem _ hr, hcons⟩)
    · exact Or.inr (Or.inr h3)

private theorem scr_ule_false_lt {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat :=
  Nat.lt_of_not_ge (of_decide_eq_false (BitVec.ule_eq_decide ▸ h))

private theorem scr_sub_sub_le {a b c d : Rat} (h1 : c ≤ b) (h2 : d ≤ a - b) :
    d ≤ a - c := pwq_r_tr h2 (pwq_r_sub_le Rat.le_refl h1)

private c0_subexpr_slice! scrHeadSlice from pwq1_step_screen_body at [] cut
  [kLoop at [to_loop 1]]

private c0_subexpr_slice! scrLoopSlice from pwq1_step_screen_body at [to_loop 1] cut
  [kFix0 at [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT],
   kFix1 at [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT],
   kMpComp at [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF,
               entry, to_jnz 1, jnzT],
   kMpDom0 at [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF,
               entry, to_jnz 1, jnzF, to_jnz 1, jnzT]]

private c0_subexpr_slice! scrFix0Slice from pwq1_step_screen_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT] cut []

private c0_subexpr_slice! scrFix1Slice from pwq1_step_screen_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT]
  cut []

private c0_subexpr_slice! scrMpCompSlice from pwq1_step_screen_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF,
   entry, to_jnz 1, jnzT] cut []

private c0_subexpr_slice! scrMpDom0Slice from pwq1_step_screen_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF,
   entry, to_jnz 1, jnzF, to_jnz 1, jnzT] cut []

private theorem scr_decomp (probPtr lam0Ptr compPtr certWPtr clenW stPtr : BitVec 64) :
    pwq1_step_screen_body Val Cont (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) =
      scrHeadSlice probPtr lam0Ptr compPtr certWPtr clenW stPtr
        (fun n p mu nFix pos2 fixOps gapHi top mm0 compD =>
          scrLoopSlice stPtr n nFix pos2 fixOps mm0
            (fun mm arg Js => scrFix0Slice lam0Ptr stPtr p mu gapHi top mm arg Js)
            (fun mm arg Js => scrFix1Slice compPtr stPtr p gapHi top compD mm arg Js)
            (fun mm arg Js => scrMpCompSlice compPtr stPtr p gapHi top compD mm arg Js)
            (fun mm arg Js => scrMpDom0Slice lam0Ptr stPtr p gapHi top mm0 compD mm arg Js)) :=
  rfl

/-! ## 2. Four Verified Screening Op Branches (`FIX0`, `FIX1`, `MP_COMP`, `MP_DOM0`) -/

private theorem scr_fix0_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {lam0Ptr stPtr topPtr pBV muB gapHi mmCur argBV : BitVec 64}
    {P : UnifiedProb} {ch : PwqChannels P.n} {compId : Fin P.p → Nat}
    {lam0Ws thWs clgWs mmaxWs mcntWs cjWs dhpWs smm0 smm : List (BitVec 64)}
    {topR : List (BitVec 8)} {nd0 : PwqNode P.p} {fitBit dLoBit : BitVec 64} {uM : Rat}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64} {Jnext : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hpEq : pBV.toNat = P.p) (hlam0L : lam0Ws.length = P.p)
    (hcjL : cjWs.length = P.p) (hsmm0L : smm0.length = st0.maxDepth.toNat)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat compId)
    (hwf0 : PwqNodeWf st0.flags compId nd0)
    (hEval : PwqEvalDualTopPost P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat st0.cardK.toNat (f64ValRat st0.deltaMin) compId nd0
      thWs muB fitBit dLoBit clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hInv : ScrNodeInv P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM compId nd0 (st0.sp.toNat - 1) smm0
      topR smm mmCur)
    (hm : ScrMem stPtr topPtr st0 st1 topR smm mmaxWs mcntWs cjWs dhpWs Rest m)
    (hRoLam0 : ∀ mR, Rest mR → ∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR)
    (hErr : ScrErrQ P stPtr topPtr st0 st1 mmaxWs mcntWs cjWs dhpWs Rest Q)
    (hJnext : ∀ (topR' : List (BitVec 8)) (m' : Mem 64),
      ScrNodeInv P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM compId nd0 (st0.sp.toNat - 1) smm0
        topR' smm mmCur →
      ScrMem stPtr topPtr st0 st1 topR' smm mmaxWs mcntWs cjWs dhpWs Rest m' →
      Jnext (mmCur, ()) m') :
    wp Γ Q X (scrFix0Slice lam0Ptr stPtr pBV muB gapHi topPtr mmCur argBV (Jnext, ())) m := by
  unfold scrFix0Slice
  rcases hInv with ⟨htopL, hsmmL, hsmmTop, hsmmOth, href0, hwfCur, hKeepCur⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hArgLtB => ?_)
  have hArgLt : argBV.toNat < P.p := hpEq ▸ scr_ule_false_lt hArgLtB
  let aF : Fin P.p := ⟨argBV.toNat, hArgLt⟩
  have hArgTop : argBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hArgLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hArgTop (sep_scr2.mp hm)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hIs0B => ?_)
  have hCur0 : topR.getD argBV.toNat 0#8 = 0#8 := by
    rw [← getElem_eq_getD topR 0#8 hArgTop rfl]
    exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
      Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hIs0B))
  have hNd00 : nd0.raw aF = 0#8 := href0.2.2.1 aF hCur0
  fsteps_straight
  refine wp_st_ld_i64 17 st1.pCjBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hcjL.symm ▸ hArgLt) (sep_scr6.mp hm)) ?_
  let cjA := cjWs[argBV.toNat]'(hcjL.symm ▸ hArgLt)
  have hcjAEq : cjA = cjWs.getD aF.val 0#64 := getElem_eq_getD cjWs 0#64 (hcjL.symm ▸ hArgLt) rfl
  refine head_wp_call rfl (hAddHi (cjA, gapHi, ()) m _ X fun sumHi hSumHi => ?_)
  obtain ⟨Rl, hRl⟩ := scr_pull_rest hm hRoLam0
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hArgLt) hRl) ?_
  let lA := lam0Ws[argBV.toNat]'(hlam0L.symm ▸ hArgLt)
  have hlAEq : lA = lam0Ws.getD aF.val 0#64 :=
    getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hArgLt) rfl
  refine head_wp_call rfl (hAddLo (lA, muB, ()) m _ X fun thrLo hThrLo => ?_)
  refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
  have hE8b : Jerr8b () m := hJerr8b m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hSumFinB => ?_) (fun _ => hE8b)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hThrFinB => ?_) (fun _ => hE8b)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hLtB => ?_) (fun _ => hE8b)
  have hSumF : f64IsFinite sumHi = true :=
    (f64IsFinite_iff_expMask sumHi).mpr (bne_iff_ne.mp hSumFinB)
  have hThrF : f64IsFinite thrLo = true :=
    (f64IsFinite_iff_expMask thrLo).mpr (bne_iff_ne.mp hThrFinB)
  have hScrLt : f64ValRat (cjWs.getD aF.val 0#64) + f64ValRat gapHi <
      f64ValRat (lam0Ws.getD aF.val 0#64) + f64ValRat muB := by
    have h1 := (hSumHi hSumF).2.2; rw [hcjAEq] at h1
    have h2 := (fcmpLeaf_eq_rat_lt hSumF hThrF).mp hLtB
    have h3 := (hThrLo hThrF).2.2; rw [hlAEq] at h3
    exact pwq_r_le_lt h1 (pwq_r_lt_le h2 h3)
  fsteps_straight
  have hs := pwq_store_i8_bv (i := argBV) 1#8 hArgTop (sep_scr2.mp hm)
  refine head_wp_store (val := 1#8) (addr := topPtr + argBV) rfl rfl hs fun m' hm'Raw => ?_
  let topR' := topR.set argBV.toNat 1#8
  have hAt : ∀ k : Fin P.p, topR'.getD k.val 0#8 =
      if k.val = argBV.toNat then 1#8 else topR.getD k.val 0#8 := fun k =>
    list_set_getD_eq topR 0#8 argBV.toNat k.val 1#8 hArgTop
  refine hJnext topR' m' ⟨by simp [topR', htopL], hsmmL, hsmmTop, hsmmOth, ?_, ?_, ?_⟩
    (sep_scr2.mpr hm'Raw)
  · refine pwqScreenRefine_trans href0 ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
      fun g hg => ⟨hg, fun j hj => ?_⟩⟩
    · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · simp [hja]
      · simp only [hja, ↓reduceIte]; exact hj
    · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · rw [hja, hCur0] at hj; cases hj
      · simp only [hja, ↓reduceIte]; exact hj
    · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp [hja] at hj
      · simp only [hja, ↓reduceIte] at hj; exact hj
    · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp only [hja, ↓reduceIte] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj.symm)
      · simp only [hja, ↓reduceIte] at hj; exact hj
  · refine ⟨fun j => ?_, fun hcd g j1 j2 h1 h2 => ?_⟩
    · dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · simp [hja]
      · simp only [hja, ↓reduceIte]; exact hwfCur.1 j
    · dsimp only at h1 h2; rw [hAt j1] at h1; rw [hAt j2] at h2
      by_cases h1a : j1.val = argBV.toNat
      · simp only [h1a, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h1.symm)
      · by_cases h2a : j2.val = argBV.toNat
        · simp only [h2a, ↓reduceIte] at h2; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h2.symm)
        · simp only [h1a, ↓reduceIte] at h1; simp only [h2a, ↓reduceIte] at h2
          exact hwfCur.2 hcd g j1 j2 h1 h2
  · intro β hfeas hcons0 hObj
    have hconsCur := hKeepCur β hfeas hcons0 hObj
    have hba0 : β aF = 0 :=
      pwq_eval_screen_fix0 hValid hwf0 hEval hGap hfeas hcons0 hObj aF hNd00 hScrLt
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun g hg => ?_⟩
    · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · have hje : j = aF := Fin.ext hja; subst hje; exact hba0
      · simp only [hja, ↓reduceIte] at hj; exact hconsCur.1 j hj
    · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp [hja] at hj
      · simp only [hja, ↓reduceIte] at hj; exact hconsCur.2.1 j hj
    · obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
      dsimp only at hj
      refine ⟨j, ?_, hnz⟩
      dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · rw [hja, hCur0] at hj; exact False.elim ((pwq_bv8_3_add_ne g).1 hj.symm)
      · simp only [hja, ↓reduceIte]; exact hj

private theorem scr_fix1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    {compPtr stPtr topPtr pBV gapHi mmCur argBV : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs thWs clgWs mmaxWs mcntWs cjWs dhpWs smm0 smm : List (BitVec 64)}
    {topR : List (BitVec 8)} {nd0 : PwqNode P.p} {muB fitBit dLoBit : BitVec 64} {uM : Rat}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64} {Jnext : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hpEq : pBV.toNat = P.p) (hdhpL : dhpWs.length = P.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsmm0L : smm0.length = st0.maxDepth.toNat) (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hGapF : f64IsFinite gapHi = true)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : PwqNodeWf st0.flags
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0)
    (hEval : PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
      thWs muB fitBit dLoBit clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hInv : ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
      (st0.sp.toNat - 1) smm0 topR smm mmCur)
    (hm : ScrMem stPtr topPtr st0 st1 topR smm mmaxWs mcntWs cjWs dhpWs Rest m)
    (hRoComp : pwq1HasCompDist st0.flags = true → ∀ mR, Rest mR →
      ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR)
    (hErr : ScrErrQ P stPtr topPtr st0 st1 mmaxWs mcntWs cjWs dhpWs Rest Q)
    (hJnext : ∀ (topR' : List (BitVec 8)) (m' : Mem 64),
      ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
        (st0.sp.toNat - 1) smm0 topR' smm mmCur →
      ScrMem stPtr topPtr st0 st1 topR' smm mmaxWs mcntWs cjWs dhpWs Rest m' →
      Jnext (mmCur, ()) m') :
    wp Γ Q X (scrFix1Slice compPtr stPtr pBV gapHi topPtr compDB mmCur argBV (Jnext, ())) m := by
  unfold scrFix1Slice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  rcases hInv with ⟨htopL, hsmmL, hsmmTop, hsmmOth, href0, hwfCur, hKeepCur⟩
  have hpM := hValid.2.2.1
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hArgLtB => ?_)
  have hArgLt : argBV.toNat < P.p := hpEq ▸ scr_ule_false_lt hArgLtB
  let aF : Fin P.p := ⟨argBV.toNat, hArgLt⟩
  have hArgTop : argBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hArgLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hArgTop (sep_scr2.mp hm)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hIs0B => ?_)
  have hCur0 : topR.getD argBV.toNat 0#8 = 0#8 := by
    rw [← getElem_eq_getD topR 0#8 hArgTop rfl]
    exact pwq_bv8_eq_of_w32_eq (Classical.byContradiction fun hne =>
      Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans hIs0B))
  have hNd00 : nd0.raw aF = 0#8 := href0.2.2.1 aF hCur0
  have hDhAF : f64IsFinite (dhpWs.getD aF.val 0#64) = true := (hEval.2.2.2.2.2.2.2.2.1 aF hNd00).1
  fsteps_straight
  refine wp_st_ld_i64 18 st1.pDhpBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hdhpL.symm ▸ hArgLt) (sep_scr7.mp hm)) ?_
  let dhA := dhpWs[argBV.toNat]'(hdhpL.symm ▸ hArgLt)
  have hdhAEq : dhA = dhpWs.getD aF.val 0#64 := getElem_eq_getD dhpWs 0#64 (hdhpL.symm ▸ hArgLt) rfl
  refine pwq_wp_group_unit fun Jdone hJdone => ?_
  refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
  · -- `comp_d == true`
    have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
    have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
    obtain ⟨Rc, hRc⟩ := scr_pull_rest hm (hRoComp hcd)
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hArgLt) hRc) ?_
    let cidBV := compWs[argBV.toNat]'(hcompL hcd ▸ hArgLt)
    have hcidEq : cidBV.toNat = compId aF := by
      dsimp only [cidBV, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
    have hcidLtNc : cidBV.toNat < st0.nComps.toNat := hcidEq ▸ hVcd.2.2 aF
    refine wp_loop_inv (ts := [f64, i64])
      (fun (secB, jBV, ()) m1 => m1 = m ∧ jBV.toNat ≤ P.p ∧
        f64IsFinite secB = true ∧ 0 ≤ f64ValRat secB ∧
        ∀ k : Fin P.p, k.val < jBV.toNat → compId k = cidBV.toNat →
          (topR.getD k.val 0#8 = 0#8 ∨ topR.getD k.val 0#8 = 1#8) ∧
          (k.val ≠ argBV.toNat → topR.getD k.val 0#8 = 0#8 →
            f64ValRat (dhpWs.getD k.val 0#64) ≤ f64ValRat secB))
      (fun (_, jBV, ()) _ => P.p - jBV.toNat)
      (fun J1 hJ1 => by
        fsteps_straight
        exact hJ1 (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, f64IsFinite_zero,
          by rw [f64ValRat_zero]; exact Rat.le_refl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun J1 (secB, jBV, ()) m1 ⟨hm1, hjLe, hSecF, hSecNN, hScanSo⟩ ih1 => ?_)
    subst m1
    fsteps_straight
    refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
    · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
      let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
      have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
      have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      refine pwq_wp_group_t (ts := [f64]) fun Jstep hJstep => ?_
      have hStepJ : ∀ secN : BitVec 64,
          f64IsFinite secN = true → 0 ≤ f64ValRat secN → f64ValRat secB ≤ f64ValRat secN →
          (compId jF = cidBV.toNat →
            (topR.getD jF.val 0#8 = 0#8 ∨ topR.getD jF.val 0#8 = 1#8) ∧
            (jF.val ≠ argBV.toNat → topR.getD jF.val 0#8 = 0#8 →
              f64ValRat (dhpWs.getD jF.val 0#64) ≤ f64ValRat secN)) →
          Jstep (secN, ()) m := fun secN hSF hSNN hMono hCurJ => hJstep (secN, ()) m (by
        fsteps_straight
        refine ih1 (secN, jBV + 1#64, ()) m
          (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
          ⟨rfl, hj1 ▸ hjLt, hSF, hSNN, fun k hk hck => ?_⟩
        rw [hj1] at hk
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf; exact hCurJ hck
        · obtain ⟨h01, hle⟩ := hScanSo k (pwq_n_lt_succ_ne hk hkj) hck
          exact ⟨h01, fun hne h0 => pwq_r_tr (hle hne h0) hMono⟩)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hjLt) hRc) ?_
      let cjB := compWs[jBV.toNat]'(hcompL hcd ▸ hjLt)
      have hcjEq : cjB.toNat = compId jF := by
        dsimp only [cjB, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
      fsteps_straight
      refine pwq_wp_jnz_split (fun hEqCid => ?_) (fun hNeCid => ?_)
      · have hCidMatch : compId jF = cidBV.toNat := by
          dsimp only [cjB] at hcjEq; rw [← hcjEq, beq_iff_eq.mp hEqCid]
        refine pwq_wp_group_unit fun Jerr8c hJerr8c => ?_
        have hE8c : Jerr8c () m := hJerr8c m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
        let tj := topR[jBV.toNat]'hjTop
        have htjEq : tj = topR.getD jF.val 0#8 := getElem_eq_getD topR 0#8 hjTop rfl
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => hE8c) (fun hNe2B => ?_)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => hE8c) (fun hLt3B => ?_)
        have h01 : topR.getD jF.val 0#8 = 0#8 ∨ topR.getD jF.val 0#8 = 1#8 :=
          htjEq ▸ pwq_bv8_eq_0_or_1_of_lt3_ne2
            (fun h => by dsimp only [tj] at h; simp [h] at hNe2B) (pwq_bv8_lt3_of_uge3_false hLt3B)
        refine pwq_wp_group_t (ts := [f64]) fun Jupd hJupd => ?_
        have hStepU : ∀ secN : BitVec 64,
            f64IsFinite secN = true → 0 ≤ f64ValRat secN → f64ValRat secB ≤ f64ValRat secN →
            (jF.val ≠ argBV.toNat → topR.getD jF.val 0#8 = 0#8 →
              f64ValRat (dhpWs.getD jF.val 0#64) ≤ f64ValRat secN) →
            Jupd (secN, ()) m := fun secN hSF hSNN hMono hLe =>
          hJupd (secN, ()) m (hStepJ secN hSF hSNN hMono fun _ => ⟨h01, hLe⟩)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hNeArg => ?_) (fun hEqArg => ?_)
        · fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun hEq0 => ?_) (fun hNe0 => ?_)
          · have htj0 : topR.getD jF.val 0#8 = 0#8 :=
              htjEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hEq0)
            have hDhJF := (hEval.2.2.2.2.2.2.2.2.1 jF (href0.2.2.1 jF htj0)).1
            fsteps_straight
            refine wp_st_ld_i64 18 st1.pDhpBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
            rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
            fsteps_straight
            refine head_wp_load rfl (pwq_loadVal_f64_bv (hdhpL.symm ▸ hjLt) (sep_scr7.mp hm)) ?_
            let dhJ := dhpWs[jBV.toNat]'(hdhpL.symm ▸ hjLt)
            have hdhJEq : dhJ = dhpWs.getD jF.val 0#64 := getElem_eq_getD dhpWs 0#64 _ rfl
            have hDhJFin : f64IsFinite (dhpWs[jBV.toNat]'(hdhpL.symm ▸ hjLt)) = true :=
              getElem_eq_getD dhpWs 0#64 (hdhpL.symm ▸ hjLt) rfl ▸ hDhJF
            fsteps_straight
            refine pwq_wp_jnz_split (fun hGt => ?_) (fun hLe => ?_)
            · have hGtR := (fcmpLeaf_eq_rat_gt hDhJFin hSecF).mp hGt
              fsteps_straight
              refine wp_st_ld_i64 18 st1.pDhpBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
              rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
              fsteps_straight
              refine head_wp_load rfl (pwq_loadVal_f64_bv (hdhpL.symm ▸ hjLt) (sep_scr7.mp hm)) ?_
              exact hStepU dhJ hDhJFin (pwq_r_tr hSecNN (Rat.le_of_lt hGtR))
                (Rat.le_of_lt hGtR) (fun _ _ => by rw [← hdhJEq]; exact Rat.le_refl)
            · exact hStepU secB hSecF hSecNN Rat.le_refl
                (fun _ _ => getElem_eq_getD dhpWs 0#64 (hdhpL.symm ▸ hjLt) rfl ▸
                  pwq_fcmp_gt_false_le hDhJFin hSecF hLe)
          · have htjNe0 : topR.getD jF.val 0#8 ≠ 0#8 :=
              htjEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by dsimp only [tj] at h; simp [h] at hNe0)
            exact hStepU secB hSecF hSecNN Rat.le_refl (fun _ h0 => absurd h0 htjNe0)
        · exact hStepU secB hSecF hSecNN Rat.le_refl
            (fun hne _ => absurd (congrArg BitVec.toNat (pwq_bv64_eq_of_bne_false hEqArg)) hne)
      · exact hStepJ secB hSecF hSecNN Rat.le_refl fun h => by
          have heq : compWs[jBV.toNat]'(hcompL hcd ▸ hjLt) =
              compWs[argBV.toNat]'(hcompL hcd ▸ hArgLt) := BitVec.eq_of_toNat_eq (hcjEq.trans h)
          simp [heq] at hNeCid
    · have hjDone : jBV.toNat = P.p :=
        Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
      rw [hjDone] at hScanSo
      refine head_wp_call rfl (hSubLo (dhA, secB, ()) m _ X fun advLo hAdvLo => ?_)
      refine pwq_wp_group_unit fun Jerr8d hJerr8d => ?_
      have hE8d : Jerr8d () m := hJerr8d m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hAdvFinB => ?_) (fun _ => hE8d)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hAdvGtB => ?_) (fun _ => hE8d)
      have hAdvF : f64IsFinite advLo = true :=
        (f64IsFinite_iff_expMask advLo).mpr (bne_iff_ne.mp hAdvFinB)
      have hAdvGt : f64ValRat gapHi < f64ValRat (clgWs.getD cidBV.toNat 0#64) - f64ValRat secB := by
        have h1 := (fcmpLeaf_eq_rat_gt hAdvF hGapF).mp hAdvGtB
        have h2 := (hAdvLo hAdvF).2.2; rw [hdhAEq] at h2
        have h3 := (hEval.2.2.2.2.2.2.2.2.2.2.1 hcd cidBV.toNat hcidLtNc).2.2 aF hcidEq.symm hNd00
        exact pwq_r_lt_le h1 (pwq_r_tr h2 (pwq_r_sub_le h3 Rat.le_refl))
      fsteps_straight
      have hsA := pwq_store_i8_bv (i := argBV) 2#8 hArgTop (sep_scr2.mp hm)
      refine head_wp_store (val := 2#8) (addr := topPtr + argBV) rfl rfl hsA fun m1 hm1Raw => ?_
      let top1 := topR.set argBV.toNat 2#8
      have htop1L : top1.length = bwenAlign8 P.p := by simp [top1, htopL]
      have hm1 : ScrMem stPtr topPtr st0 st1 top1 smm mmaxWs mcntWs cjWs dhpWs Rest m1 :=
        sep_scr2.mpr hm1Raw
      refine wp_loop_inv (ts := [i64])
        (fun (j2BV, ()) m2 =>
          ∃ top2 : List (BitVec 8), top2.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
            (∀ k : Fin P.p, top2.getD k.val 0#8 =
              if k.val = argBV.toNat then 2#8
              else if k.val < j2BV.toNat ∧ compId k = cidBV.toNat then 1#8
              else topR.getD k.val 0#8) ∧
            ScrMem stPtr topPtr st0 st1 top2 smm mmaxWs mcntWs cjWs dhpWs Rest m2)
        (fun (j2BV, ()) _ => P.p - j2BV.toNat)
        (fun J2 hJ2 => by
          fsteps_straight
          refine hJ2 (0#64, ()) m1 ⟨top1, htop1L, Nat.zero_le _, fun k => ?_, hm1⟩
          dsimp only [top1]; rw [list_set_getD_eq topR 0#8 argBV.toNat k.val 2#8 hArgTop]
          by_cases hka : k.val = argBV.toNat
          · simp [hka]
          · simp [hka])
        (fun J2 (j2BV, ()) m2 ⟨top2, htop2L, hj2Le, htop2At, hm2⟩ ih2 => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hj2Ult => ?_) (fun hj2Not => ?_)
      · have hj2Lt : j2BV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hj2Ult
        let j2F : Fin P.p := ⟨j2BV.toNat, hj2Lt⟩
        have hj2Top : j2BV.toNat < top2.length := htop2L.symm ▸ Nat.lt_of_lt_of_le hj2Lt hStrGe
        have hj21 : (j2BV + 1#64).toNat = j2BV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj2Lt 1)
            (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
        refine pwq_wp_group_unit fun J2s hJ2s => ?_
        have hStep2 : ∀ (top3 : List (BitVec 8)) (m3 : Mem 64), top3.length = bwenAlign8 P.p →
            (∀ k : Fin P.p, top3.getD k.val 0#8 =
              if k.val = argBV.toNat then 2#8
              else if k.val < j2BV.toNat + 1 ∧ compId k = cidBV.toNat then 1#8
              else topR.getD k.val 0#8) →
            ScrMem stPtr topPtr st0 st1 top3 smm mmaxWs mcntWs cjWs dhpWs Rest m3 →
            J2s () m3 := fun top3 m3 h3L h3At hm3 => hJ2s m3 (by
          fsteps_straight
          exact ih2 (j2BV + 1#64, ()) m3 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
            ⟨top3, h3L, hj21 ▸ hj2Lt, hj21 ▸ h3At, hm3⟩)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hNeA => ?_) (fun hEqA => ?_)
        · have hNeAV : j2BV.toNat ≠ argBV.toNat :=
            fun h => bne_iff_ne.mp hNeA (BitVec.eq_of_toNat_eq h)
          obtain ⟨Rc2, hRc2⟩ := scr_pull_rest hm2 (hRoComp hcd)
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hj2Lt) hRc2) ?_
          let cj2 := compWs[j2BV.toNat]'(hcompL hcd ▸ hj2Lt)
          have hcj2Eq : cj2.toNat = compId j2F := by
            dsimp only [cj2, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
          fsteps_straight
          refine pwq_wp_jnz_split (fun hEqC => ?_) (fun hNeC => ?_)
          · have hEqCV : compId j2F = cidBV.toNat := by
              dsimp only [cj2] at hcj2Eq; rw [← hcj2Eq, beq_iff_eq.mp hEqC]
            fsteps_straight
            have hs2 := pwq_store_i8_bv (i := j2BV) 1#8 hj2Top (sep_scr2.mp hm2)
            refine head_wp_store (val := 1#8) (addr := topPtr + j2BV) rfl rfl hs2 fun m3 hm3R => ?_
            refine hStep2 (top2.set j2BV.toNat 1#8) m3 (by simp [htop2L]) (fun k => ?_)
              (sep_scr2.mpr hm3R)
            rw [list_set_getD_eq top2 0#8 j2BV.toNat k.val 1#8 hj2Top]
            by_cases hkj : k.val = j2BV.toNat
            · have hkf : k = j2F := Fin.ext hkj; subst hkf
              dsimp only [j2F]; simp only [hNeAV, ↓reduceIte]
              rw [show compId ⟨j2BV.toNat, hj2Lt⟩ = compId j2F from rfl, hEqCV]
              simp only [Nat.lt_succ_self, true_and, ↓reduceIte]
            · simp only [hkj, ↓reduceIte]; rw [htop2At k]
              by_cases hka : k.val = argBV.toNat
              · simp [hka]
              · simp only [hka, ↓reduceIte]
                by_cases hlt : k.val < j2BV.toNat
                · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
                  simp [hlt, hlt1]
                · have hnl1 : ¬(k.val < j2BV.toNat + 1) :=
                    fun h => hlt (pwq_n_lt_succ_ne h hkj)
                  simp [hlt, hnl1]
          · refine hStep2 top2 m2 htop2L (fun k => ?_) hm2
            rw [htop2At k]
            by_cases hka : k.val = argBV.toNat
            · simp [hka]
            · simp only [hka, ↓reduceIte]
              by_cases hkj : k.val = j2BV.toNat
              · have hkf : k = j2F := Fin.ext hkj; subst hkf
                have hneC : compId j2F ≠ cidBV.toNat := fun h => by
                  have : compWs[j2BV.toNat]'(hcompL hcd ▸ hj2Lt) =
                      compWs[argBV.toNat]'(hcompL hcd ▸ hArgLt) :=
                    BitVec.eq_of_toNat_eq (hcj2Eq.trans h)
                  simp [this] at hNeC
                simp [hneC]
              · by_cases hlt : k.val < j2BV.toNat
                · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
                  simp [hlt, hlt1]
                · have hnl1 : ¬(k.val < j2BV.toNat + 1) :=
                    fun h => hlt (pwq_n_lt_succ_ne h hkj)
                  simp [hlt, hnl1]
        · have hEqAV : j2BV.toNat = argBV.toNat :=
            congrArg BitVec.toNat (pwq_bv64_eq_of_bne_false hEqA)
          refine hStep2 top2 m2 htop2L (fun k => ?_) hm2
          rw [htop2At k]
          by_cases hka : k.val = argBV.toNat
          · simp [hka]
          · have hkj : k.val ≠ j2BV.toNat := hEqAV.symm ▸ hka
            simp only [hka, ↓reduceIte]
            by_cases hlt : k.val < j2BV.toNat
            · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt1]
            · have hnl1 : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl1]
      · have hj2Done : j2BV.toNat = P.p :=
          Nat.le_antisymm hj2Le (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hj2Not))
        have hAtF : ∀ k : Fin P.p, top2.getD k.val 0#8 =
            if k.val = argBV.toNat then 2#8
            else if compId k = cidBV.toNat then 1#8
            else topR.getD k.val 0#8 := fun k => by
          have h := htop2At k; rw [hj2Done] at h; simpa [k.isLt] using h
        refine hJdone m2 (hJnext top2 m2 ⟨htop2L, hsmmL, hsmmTop, hsmmOth, ?_, ?_, ?_⟩ hm2)
        · refine pwqScreenRefine_trans href0 ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
            fun g hg => ⟨hg, fun j hj => ?_⟩⟩
          · dsimp only at hj ⊢; rw [hAtF j]; by_cases hja : j.val = argBV.toNat
            · rw [hja, hCur0] at hj; cases hj
            · simp only [hja, ↓reduceIte]; by_cases hc : compId j = cidBV.toNat
              · simp [hc]
              · simp only [hc, ↓reduceIte]; exact hj
          · dsimp only at hj ⊢; rw [hAtF j]; by_cases hja : j.val = argBV.toNat
            · simp [hja]
            · simp only [hja, ↓reduceIte]; by_cases hc : compId j = cidBV.toNat
              · rcases (hScanSo j j.isLt hc).1 with h | h <;> (rw [h] at hj; cases hj)
              · simp only [hc, ↓reduceIte]; exact hj
          · dsimp only at hj ⊢; rw [hAtF j] at hj; by_cases hja : j.val = argBV.toNat
            · simp [hja] at hj
            · simp only [hja, ↓reduceIte] at hj; by_cases hc : compId j = cidBV.toNat
              · simp [hc] at hj
              · simp only [hc, ↓reduceIte] at hj; exact hj
          · dsimp only at hj ⊢; rw [hAtF j] at hj; by_cases hja : j.val = argBV.toNat
            · simp only [hja, ↓reduceIte] at hj; exact ((pwq_bv8_3_add_ne g).2.2.1 hj.symm).elim
            · simp only [hja, ↓reduceIte] at hj; by_cases hc : compId j = cidBV.toNat
              · simp only [hc, ↓reduceIte] at hj; exact ((pwq_bv8_3_add_ne g).2.1 hj.symm).elim
              · simp only [hc, ↓reduceIte] at hj; exact hj
        · refine ⟨fun j => ?_, fun hcd' g j1 j2 h1 h2 => ?_⟩
          · dsimp only; rw [hAtF j]; by_cases hja : j.val = argBV.toNat
            · simp [hja]
            · simp only [hja, ↓reduceIte]; by_cases hc : compId j = cidBV.toNat
              · simp [hc]
              · simp only [hc, ↓reduceIte]; exact hwfCur.1 j
          · dsimp only at h1 h2; rw [hAtF j1] at h1; rw [hAtF j2] at h2
            by_cases h1a : j1.val = argBV.toNat
            · simp only [h1a, ↓reduceIte] at h1; exact ((pwq_bv8_3_add_ne g).2.2.1 h1.symm).elim
            · simp only [h1a, ↓reduceIte] at h1
              by_cases h1c : compId j1 = cidBV.toNat
              · simp only [h1c, ↓reduceIte] at h1; exact ((pwq_bv8_3_add_ne g).2.1 h1.symm).elim
              · simp only [h1c, ↓reduceIte] at h1
                by_cases h2a : j2.val = argBV.toNat
                · simp only [h2a, ↓reduceIte] at h2
                  exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 h2.symm)
                · simp only [h2a, ↓reduceIte] at h2
                  by_cases h2c : compId j2 = cidBV.toNat
                  · simp only [h2c, ↓reduceIte] at h2
                    exact False.elim ((pwq_bv8_3_add_ne g).2.1 h2.symm)
                  · simp only [h2c, ↓reduceIte] at h2
                    exact hwfCur.2 hcd' g j1 j2 h1 h2
        · intro β hfeas hcons0 hObj
          have hconsCur := hKeepCur β hfeas hcons0 hObj
          have hbaNz : β aF ≠ 0 := fun hba0 =>
            pwq_eval_comp_replace_clG_contra hValid hcd hwf0 hEval hGap hfeas hcons0 hObj
              cidBV.toNat hcidLtNc hSecNN
              (fun j hcj _ hnz => by
                have hneA : j.val ≠ argBV.toNat := fun heq => hnz (by
                  have hje : j = aF := Fin.ext heq; subst hje; exact hba0)
                rcases (hScanSo j j.isLt hcj).1 with h0 | h1
                · exact (hScanSo j j.isLt hcj).2 hneA h0
                · exact False.elim (hnz (hconsCur.1 j h1)))
              hAdvGt
          refine ⟨fun j hj => ?_, fun j hj => ?_, fun g hg => ?_⟩
          · dsimp only at hj; rw [hAtF j] at hj; by_cases hja : j.val = argBV.toNat
            · simp [hja] at hj
            · simp only [hja, ↓reduceIte] at hj; by_cases hc : compId j = cidBV.toNat
              · have hne : j ≠ aF := fun h => hja (congrArg Fin.val h)
                exact (hfeas.2.2.2 hcd j aF hne (hc.trans hcidEq)).resolve_right hbaNz
              · simp only [hc, ↓reduceIte] at hj; exact hconsCur.1 j hj
          · dsimp only at hj; rw [hAtF j] at hj; by_cases hja : j.val = argBV.toNat
            · have hje : j = aF := Fin.ext hja; subst hje; exact hbaNz
            · simp only [hja, ↓reduceIte] at hj; by_cases hc : compId j = cidBV.toNat
              · simp [hc] at hj
              · simp only [hc, ↓reduceIte] at hj; exact hconsCur.2.1 j hj
          · obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
            dsimp only at hj
            refine ⟨j, ?_, hnz⟩; dsimp only; rw [hAtF j]
            by_cases hja : j.val = argBV.toNat
            · rw [hja, hCur0] at hj; exact False.elim ((pwq_bv8_3_add_ne g).1 hj.symm)
            · simp only [hja, ↓reduceIte]; by_cases hc : compId j = cidBV.toNat
              · rcases (hScanSo j j.isLt hc).1 with h0 | h1
                · rw [h0] at hj; exact False.elim ((pwq_bv8_3_add_ne g).1 hj.symm)
                · rw [h1] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj.symm)
              · simp only [hc, ↓reduceIte]; exact hj
  · -- `comp_d == false`
    have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGtB => ?_) (fun _ =>
      scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
    have hGtR : f64ValRat gapHi < f64ValRat (dhpWs.getD aF.val 0#64) :=
      hdhAEq ▸ (fcmpLeaf_eq_rat_gt (hdhAEq ▸ hDhAF) hGapF).mp hGtB
    fsteps_straight
    have hs := pwq_store_i8_bv (i := argBV) 2#8 hArgTop (sep_scr2.mp hm)
    refine head_wp_store (val := 2#8) (addr := topPtr + argBV) rfl rfl hs fun m' hm'Raw => ?_
    let topR' := topR.set argBV.toNat 2#8
    have hAt : ∀ k : Fin P.p, topR'.getD k.val 0#8 =
        if k.val = argBV.toNat then 2#8 else topR.getD k.val 0#8 := fun k =>
      list_set_getD_eq topR 0#8 argBV.toNat k.val 2#8 hArgTop
    refine hJdone m' (hJnext topR' m' ⟨by simp [topR', htopL], hsmmL, hsmmTop, hsmmOth, ?_, ?_, ?_⟩
      (sep_scr2.mpr hm'Raw))
    · refine pwqScreenRefine_trans href0 ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
        fun g hg => ⟨hg, fun j hj => ?_⟩⟩
      · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
        · rw [hja, hCur0] at hj; cases hj
        · simp only [hja, ↓reduceIte]; exact hj
      · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
        · simp [hja]
        · simp only [hja, ↓reduceIte]; exact hj
      · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
        · simp [hja] at hj
        · simp only [hja, ↓reduceIte] at hj; exact hj
      · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
        · simp only [hja, ↓reduceIte] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 hj.symm)
        · simp only [hja, ↓reduceIte] at hj; exact hj
    · refine ⟨fun j => ?_, fun hcd' => by rw [hcd] at hcd'; cases hcd'⟩
      dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · simp [hja]
      · simp only [hja, ↓reduceIte]; exact hwfCur.1 j
    · intro β hfeas hcons0 hObj
      have hconsCur := hKeepCur β hfeas hcons0 hObj
      have hbaNz : β aF ≠ 0 :=
        pwq_eval_screen_fix1_std hValid hcd hwf0 hEval hGap hfeas hcons0 hObj aF hNd00 hGtR
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun g hg => ?_⟩
      · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
        · simp [hja] at hj
        · simp only [hja, ↓reduceIte] at hj; exact hconsCur.1 j hj
      · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
        · have hje : j = aF := Fin.ext hja; subst hje; exact hbaNz
        · simp only [hja, ↓reduceIte] at hj; exact hconsCur.2.1 j hj
      · obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
        dsimp only at hj
        refine ⟨j, ?_, hnz⟩; dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
        · rw [hja, hCur0] at hj; exact False.elim ((pwq_bv8_3_add_ne g).1 hj.symm)
        · simp only [hja, ↓reduceIte]; exact hj

private theorem scr_mp_comp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {compPtr stPtr topPtr pBV gapHi mmCur argBV : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {compWs thWs clgWs mmaxWs mcntWs cjWs dhpWs smm0 smm : List (BitVec 64)}
    {topR : List (BitVec 8)} {nd0 : PwqNode P.p} {muB fitBit dLoBit : BitVec 64} {uM : Rat}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64} {Jnext : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hSp1 : st1.sp = st0.sp) (hpEq : pBV.toNat = P.p)
    (hdhpL : dhpWs.length = P.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsmm0L : smm0.length = st0.maxDepth.toNat) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hGapF : f64IsFinite gapHi = true) (hGapNN : 0 ≤ f64ValRat gapHi)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : PwqNodeWf st0.flags
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0)
    (hEval : PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
      thWs muB fitBit dLoBit clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hInv : ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
      (st0.sp.toNat - 1) smm0 topR smm mmCur)
    (hm : ScrMem stPtr topPtr st0 st1 topR smm mmaxWs mcntWs cjWs dhpWs Rest m)
    (hRoComp : pwq1HasCompDist st0.flags = true → ∀ mR, Rest mR →
      ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR)
    (hErr : ScrErrQ P stPtr topPtr st0 st1 mmaxWs mcntWs cjWs dhpWs Rest Q)
    (hJnext : ∀ (mmN : BitVec 64) (topR' : List (BitVec 8)) (smm' : List (BitVec 64)) (m' : Mem 64),
      ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd0
        (st0.sp.toNat - 1) smm0 topR' smm' mmN →
      ScrMem stPtr topPtr st0 st1 topR' smm' mmaxWs mcntWs cjWs dhpWs Rest m' →
      Jnext (mmN, ()) m') :
    wp Γ Q X (scrMpCompSlice compPtr stPtr pBV gapHi topPtr compDB mmCur argBV (Jnext, ())) m := by
  unfold scrMpCompSlice
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  rcases hInv with ⟨htopL, hsmmL, hsmmTop, hsmmOth, href0, hwfCur, hKeepCur⟩
  have hpM := hValid.2.2.1
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  fsteps_straight
  let cidBV : BitVec 64 := argBV &&& 65535#64
  let gBV : BitVec 64 := (argBV >>> 16) &&& 65535#64
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  refine pwq_wp_jnz_split (fun hCdT => ?_) (fun _ => hE8)
  have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
  fsteps_straight
  refine wp_st_ld_i64 25 st1.nComps (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hCidLtB => ?_)
  have hcidLtNc : cidBV.toNat < st0.nComps.toNat := scr_ule_false_lt hCidLtB
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hGLtB => ?_)
  have hgLt : gBV.toNat < 64 := scr_ule_false_lt hGLtB
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hgMod : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hBit0B => ?_)
  have hBit0 : ((mmCur >>> gF.val) &&& 1#64) = 0#64 := by
    have h := pwq_bv64_eq_of_bne_false hBit0B
    exact (show ((mmCur >>> gF.val) &&& 1#64) =
        ((mmCur >>> ((argBV >>> 16 &&& 65535#64).toNat % 64)) &&& 1#64) by
      change ((mmCur >>> gBV.toNat) &&& 1#64) = _
      rw [show (argBV >>> 16 &&& 65535#64).toNat = gBV.toNat from rfl, hgMod]).trans h
  have hBit0Ne1 : ((mmCur >>> gF.val) &&& 1#64) ≠ 1#64 := by rw [hBit0]; decide
  obtain ⟨Rc, hRc⟩ := scr_pull_rest hm (hRoComp hcd)
  refine wp_loop_inv (ts := [i64, f64, i64])
    (fun (uCnt, bestB, jBV, ()) m1 => m1 = m ∧ jBV.toNat ≤ P.p ∧ uCnt.toNat ≤ jBV.toNat ∧
      f64IsFinite bestB = true ∧ 0 ≤ f64ValRat bestB ∧
      (∀ k : Fin P.p, k.val < jBV.toNat → compId k = cidBV.toNat →
        topR.getD k.val 0#8 = 0#8 ∨ topR.getD k.val 0#8 = 1#8) ∧
      (f64ValRat bestB = 0 ∨
        ∃ k : Fin P.p, k.val < jBV.toNat ∧ compId k = cidBV.toNat ∧
          topR.getD k.val 0#8 = 0#8 ∧ f64ValRat bestB ≤ f64ValRat (dhpWs.getD k.val 0#64)))
    (fun (_, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      exact hJ1 (0#64, 0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, Nat.zero_le _, f64IsFinite_zero,
        by rw [f64ValRat_zero]; exact Rat.le_refl,
        fun _ hk => absurd hk (Nat.not_lt_zero _), Or.inl f64ValRat_zero⟩)
    (fun J1 (uCnt, bestB, jBV, ()) m1 ⟨hm1, hjLe, huLe, hBestF, hBestNN, hScanSo,
      hBestWit⟩ ih1 => ?_)
  subst m1
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    refine pwq_wp_group_t (ts := [i64, f64]) fun Jstep hJstep => ?_
    have hStepJ : ∀ uN bestN : BitVec 64,
        uN.toNat ≤ jBV.toNat + 1 → f64IsFinite bestN = true → 0 ≤ f64ValRat bestN →
        (compId jF = cidBV.toNat → topR.getD jF.val 0#8 = 0#8 ∨ topR.getD jF.val 0#8 = 1#8) →
        (f64ValRat bestN = 0 ∨
          ∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = cidBV.toNat ∧
            topR.getD k.val 0#8 = 0#8 ∧ f64ValRat bestN ≤ f64ValRat (dhpWs.getD k.val 0#64)) →
        Jstep (uN, bestN, ()) m :=
          fun uN bestN huN hBF hBNN hCurJ hWitN => hJstep (uN, bestN, ()) m (by
      fsteps_straight
      refine ih1 (uN, bestN, jBV + 1#64, ()) m
        (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
        ⟨rfl, hj1 ▸ hjLt, hj1 ▸ huN, hBF, hBNN, fun k hk hck => ?_, hj1 ▸ hWitN⟩
      rw [hj1] at hk
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; exact hCurJ hck
      · exact hScanSo k (pwq_n_lt_succ_ne hk hkj) hck)
    have hWitKeep : f64ValRat bestB = 0 ∨
        ∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = cidBV.toNat ∧
          topR.getD k.val 0#8 = 0#8 ∧ f64ValRat bestB ≤ f64ValRat (dhpWs.getD k.val 0#64) :=
      hBestWit.imp id fun ⟨k, hk, hc, h0, hle⟩ => ⟨k, Nat.lt_succ_of_lt hk, hc, h0, hle⟩
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hjLt) hRc) ?_
    let cjB := compWs[jBV.toNat]'(hcompL hcd ▸ hjLt)
    have hcjEq : cjB.toNat = compId jF := by
      dsimp only [cjB, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
    fsteps_straight
    refine pwq_wp_jnz_split (fun hEqCid => ?_) (fun hNeCid => ?_)
    · have hCidMatch : compId jF = cidBV.toNat := by
        have heq := beq_iff_eq.mp hEqCid
        have : cjB = cidBV := heq
        rw [← hcjEq, this]
      refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
      have hE8b : Jerr8b () m := hJerr8b m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
      let tj := topR[jBV.toNat]'hjTop
      have htjEq : tj = topR.getD jF.val 0#8 := getElem_eq_getD topR 0#8 hjTop rfl
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun hNe2B => ?_)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => hE8b) (fun hLt3B => ?_)
      have h01 : topR.getD jF.val 0#8 = 0#8 ∨ topR.getD jF.val 0#8 = 1#8 :=
        htjEq ▸ pwq_bv8_eq_0_or_1_of_lt3_ne2
          (fun h => by dsimp only [tj] at h; simp [h] at hNe2B) (pwq_bv8_lt3_of_uge3_false hLt3B)
      refine pwq_wp_group_t (ts := [i64, f64]) fun Jund hJund => ?_
      have hStepU : ∀ uN bestN : BitVec 64,
          uN.toNat ≤ jBV.toNat + 1 → f64IsFinite bestN = true → 0 ≤ f64ValRat bestN →
          (f64ValRat bestN = 0 ∨
            ∃ k : Fin P.p, k.val < jBV.toNat + 1 ∧ compId k = cidBV.toNat ∧
              topR.getD k.val 0#8 = 0#8 ∧ f64ValRat bestN ≤ f64ValRat (dhpWs.getD k.val 0#64)) →
          Jund (uN, bestN, ()) m := fun uN bestN huN hBF hBNN hW =>
        hJund (uN, bestN, ()) m (hStepJ uN bestN huN hBF hBNN (fun _ => h01) hW)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_scr2.mp hm)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun hIs0 => ?_) (fun _ => ?_)
      · have htj0 : topR.getD jF.val 0#8 = 0#8 :=
          htjEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hIs0)
        have hDhJF := (hEval.2.2.2.2.2.2.2.2.1 jF (href0.2.2.1 jF htj0)).1
        have hu1 : (uCnt + 1#64).toNat = uCnt.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans huLe
            (Nat.le_trans (Nat.le_of_lt hjLt) hpM)) 1) (by decide))
        have hu1Le : (uCnt + 1#64).toNat ≤ jBV.toNat + 1 := hu1 ▸ Nat.add_le_add_right huLe 1
        fsteps_straight
        refine pwq_wp_group_t (ts := [f64]) fun Jb hJb => ?_
        fsteps_straight
        refine wp_st_ld_i64 18 st1.pDhpBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hdhpL.symm ▸ hjLt) (sep_scr7.mp hm)) ?_
        let dhJ := dhpWs[jBV.toNat]'(hdhpL.symm ▸ hjLt)
        have hdhJEq : dhJ = dhpWs.getD jF.val 0#64 := getElem_eq_getD dhpWs 0#64 _ rfl
        have hDhJFin : f64IsFinite (dhpWs[jBV.toNat]'(hdhpL.symm ▸ hjLt)) = true :=
          getElem_eq_getD dhpWs 0#64 (hdhpL.symm ▸ hjLt) rfl ▸ hDhJF
        fsteps_straight
        refine pwq_wp_jnz_split (fun hGt => ?_) (fun _ => ?_)
        · have hGtR := (fcmpLeaf_eq_rat_gt hDhJFin hBestF).mp hGt
          fsteps_straight
          refine wp_st_ld_i64 18 st1.pDhpBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
          rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hdhpL.symm ▸ hjLt) (sep_scr7.mp hm)) ?_
          exact hJb (dhJ, ()) m (hStepU (uCnt + 1#64) dhJ hu1Le hDhJFin
            (pwq_r_tr hBestNN (Rat.le_of_lt hGtR))
            (Or.inr ⟨jF, Nat.lt_succ_self _, hCidMatch, htj0, by rw [← hdhJEq]; exact Rat.le_refl⟩))
        · exact hJb (bestB, ()) m (hStepU (uCnt + 1#64) bestB hu1Le hBestF hBestNN hWitKeep)
      · exact hStepU uCnt bestB (Nat.le_succ_of_le huLe) hBestF hBestNN hWitKeep
    · exact hStepJ uCnt bestB (Nat.le_succ_of_le huLe) hBestF hBestNN
        (fun h => by
          have heq : compWs[jBV.toNat]'(hcompL hcd ▸ hjLt) = (argBV &&& 65535#64) :=
            BitVec.eq_of_toNat_eq (hcjEq.trans h)
          change (compWs[jBV.toNat]'(hcompL hcd ▸ hjLt) == (argBV &&& 65535#64)) = false at hNeCid
          simp [heq] at hNeCid)
        hWitKeep
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    rw [hjDone] at hScanSo hBestWit
    refine pwq_wp_group_unit fun Jerr8c hJerr8c => ?_
    have hE8c : Jerr8c () m := hJerr8c m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => hE8c) (fun _ => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hBestGtB => ?_) (fun _ => hE8c)
    have hBestGtG : f64ValRat gapHi < f64ValRat bestB :=
      (fcmpLeaf_eq_rat_gt hBestF hGapF).mp hBestGtB
    have hClGt : f64ValRat gapHi < f64ValRat (clgWs.getD cidBV.toNat 0#64) - 0 := by
      rw [pwq_r_sub_zero]
      rcases hBestWit with hz | ⟨kB, _, hckB, h0B, hleB⟩
      · exact False.elim
          (Rat.not_le.mpr (pwq_r_le_lt hGapNN hBestGtG) (by rw [hz]; exact Rat.le_refl))
      · have hclB := (hEval.2.2.2.2.2.2.2.2.2.2.1 hcd cidBV.toNat hcidLtNc).2.2
          kB hckB (href0.2.2.1 kB h0B)
        exact pwq_r_lt_le hBestGtG (pwq_r_tr hleB hclB)
    fsteps_straight
    have hmtagEq : BitVec.setWidth 8 (3#64 + gBV) =
        BitVec.ofNat 8 (3 + gF.val) := pwq_bv8_setWidth8_3_add gBV hgLt
    let mtag : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
    refine wp_loop_inv (ts := [i64])
      (fun (j2BV, ()) m2 =>
        ∃ top2 : List (BitVec 8), top2.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
          (∀ k : Fin P.p, top2.getD k.val 0#8 =
            if k.val < j2BV.toNat ∧ compId k = cidBV.toNat ∧ topR.getD k.val 0#8 = 0#8
            then mtag else topR.getD k.val 0#8) ∧
          ScrMem stPtr topPtr st0 st1 top2 smm mmaxWs mcntWs cjWs dhpWs Rest m2)
      (fun (j2BV, ()) _ => P.p - j2BV.toNat)
      (fun J2 hJ2 => by
        fsteps_straight
        exact hJ2 (0#64, ()) m ⟨topR, htopL, Nat.zero_le _, fun k => by simp, hm⟩)
      (fun J2 (j2BV, ()) m2 ⟨top2, htop2L, hj2Le, htop2At, hm2⟩ ih2 => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hj2Ult => ?_) (fun hj2Not => ?_)
    · have hj2Lt : j2BV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hj2Ult
      let j2F : Fin P.p := ⟨j2BV.toNat, hj2Lt⟩
      have hj2Top : j2BV.toNat < top2.length := htop2L.symm ▸ Nat.lt_of_lt_of_le hj2Lt hStrGe
      have hj21 : (j2BV + 1#64).toNat = j2BV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj2Lt 1)
          (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
      refine pwq_wp_group_unit fun J2s hJ2s => ?_
      have hStep2 : ∀ (top3 : List (BitVec 8)) (m3 : Mem 64), top3.length = bwenAlign8 P.p →
          (∀ k : Fin P.p, top3.getD k.val 0#8 =
            if k.val < j2BV.toNat + 1 ∧ compId k = cidBV.toNat ∧ topR.getD k.val 0#8 = 0#8
            then mtag else topR.getD k.val 0#8) →
          ScrMem stPtr topPtr st0 st1 top3 smm mmaxWs mcntWs cjWs dhpWs Rest m3 →
          J2s () m3 := fun top3 m3 h3L h3At hm3 => hJ2s m3 (by
        fsteps_straight
        exact ih2 (j2BV + 1#64, ()) m3 (by dsimp only; rw [hj21]; exact pwq_n_sub_succ_lt hj2Lt)
          ⟨top3, h3L, hj21 ▸ hj2Lt, hj21 ▸ h3At, hm3⟩)
      obtain ⟨Rc2, hRc2⟩ := scr_pull_rest hm2 (hRoComp hcd)
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hj2Lt) hRc2) ?_
      let cj2 := compWs[j2BV.toNat]'(hcompL hcd ▸ hj2Lt)
      have hcj2Eq : cj2.toNat = compId j2F := by
        dsimp only [cj2, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
      fsteps_straight
      refine pwq_wp_jnz_split (fun hEqC => ?_) (fun hNeC => ?_)
      · have hEqCV : compId j2F = cidBV.toNat := by
          have heq := beq_iff_eq.mp hEqC
          have : cj2 = cidBV := heq
          rw [← hcj2Eq, this]
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_i8_bv hj2Top (sep_scr2.mp hm2)) ?_
        have ht2EqR : top2[j2BV.toNat]'hj2Top = topR.getD j2F.val 0#8 := by
          rw [getElem_eq_getD top2 0#8 hj2Top rfl, htop2At j2F]; dsimp only [j2F]; simp
        fsteps_straight
        refine pwq_wp_jnz_split (fun hIs0 => ?_) (fun hNe0 => ?_)
        · have hR0 : topR.getD j2F.val 0#8 = 0#8 :=
            ht2EqR ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hIs0)
          fsteps_straight
          have hs2 := pwq_store_i8_bv (i := j2BV) mtag hj2Top (sep_scr2.mp hm2)
          refine head_wp_store (val := mtag) (addr := topPtr + j2BV)
            (by exact hmtagEq) rfl hs2 fun m3 hm3R => ?_
          refine hStep2 (top2.set j2BV.toNat mtag) m3 (by simp [htop2L]) (fun k => ?_)
            (sep_scr2.mpr hm3R)
          rw [list_set_getD_eq top2 0#8 j2BV.toNat k.val mtag hj2Top]
          by_cases hkj : k.val = j2BV.toNat
          · have hkf : k = j2F := Fin.ext hkj; subst hkf
            rw [show compId j2F = cidBV.toNat from hEqCV, show topR.getD j2F.val 0#8 = 0#8 from hR0]
            dsimp only [j2F]; simp only [Nat.lt_succ_self, and_self, ↓reduceIte]
          · simp only [hkj, ↓reduceIte]; rw [htop2At k]
            by_cases hlt : k.val < j2BV.toNat
            · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt1]
            · have hnl1 : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl1]
        · have hRNe0 : topR.getD j2F.val 0#8 ≠ 0#8 :=
            ht2EqR ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hNe0)
          refine hStep2 top2 m2 htop2L (fun k => ?_) hm2
          rw [htop2At k]
          by_cases hkj : k.val = j2BV.toNat
          · have hkf : k = j2F := Fin.ext hkj; subst hkf
            dsimp only [j2F] at hRNe0 ⊢; simp only [hRNe0, and_false, ↓reduceIte]
          · by_cases hlt : k.val < j2BV.toNat
            · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt1]
            · have hnl1 : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
              simp [hlt, hnl1]
      · refine hStep2 top2 m2 htop2L (fun k => ?_) hm2
        rw [htop2At k]
        by_cases hkj : k.val = j2BV.toNat
        · have hkf : k = j2F := Fin.ext hkj; subst hkf
          have hneC : compId j2F ≠ cidBV.toNat := fun h => by
            have : compWs[j2BV.toNat]'(hcompL hcd ▸ hj2Lt) = (argBV &&& 65535#64) :=
              BitVec.eq_of_toNat_eq (hcj2Eq.trans h)
            change (compWs[j2BV.toNat]'(hcompL hcd ▸ hj2Lt) == (argBV &&& 65535#64)) = false at hNeC
            simp [this] at hNeC
          dsimp only [j2F]
          rw [show compId ⟨j2BV.toNat, hj2Lt⟩ = compId j2F from rfl]
          simp only [Nat.lt_succ_self, hneC, false_and, and_false, ↓reduceIte]
        · by_cases hlt : k.val < j2BV.toNat
          · have hlt1 : k.val < j2BV.toNat + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1]
          · have hnl1 : ¬(k.val < j2BV.toNat + 1) := fun h => hlt (pwq_n_lt_succ_ne h hkj)
            simp [hlt, hnl1]
    · have hj2Done : j2BV.toNat = P.p :=
        Nat.le_antisymm hj2Le (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hj2Not))
      have hAtF : ∀ k : Fin P.p, top2.getD k.val 0#8 =
          if compId k = cidBV.toNat ∧ topR.getD k.val 0#8 = 0#8 then mtag
          else topR.getD k.val 0#8 := fun k => by
        have h := htop2At k; rw [hj2Done] at h; simpa [k.isLt] using h
      fsteps_straight
      refine wp_st_ld_i64 13 st1.pStackMm (sep_scr1.mp hm2) rfl (by decide) rfl ?_
      rw [hPt1.2.2.2.2.2.2.1]
      fsteps_straight
      refine wp_st_ld_i64 29 st1.sp (sep_scr1.mp hm2) rfl (by decide) rfl ?_
      rw [hSp1]
      fsteps_straight
      have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hspPos
      have hspLtSmm : (st0.sp - 1#64).toNat < smm.length :=
        hsmmL.symm ▸ hsmm0L.symm ▸ hspm1.symm ▸ Nat.lt_of_lt_of_le (pwq_n_sub1_lt hspPos) hspLe
      let mmN : BitVec 64 := mmCur ||| (1#64 <<< gF.val)
      have hMmNEq : mmCur ||| (1#64 <<< (gBV.toNat % 64)) = mmN := by
        dsimp only [mmN, gF]; rw [hgMod]
      have hsMm := pwq_store_u64_bv (i := st0.sp - 1#64) mmN hspLtSmm (sep_scr3.mp hm2)
      refine head_wp_store (val := mmN) (addr := st0.pStackMm + (st0.sp - 1#64) * 8#64)
        (by exact hMmNEq) rfl hsMm fun m3 hm3Raw => ?_
      refine head_wp_jump rfl (by exact congrArg (·, ()) hMmNEq) ?_
      let smm' := smm.set (st0.sp - 1#64).toNat mmN
      have hNoOldG : ∀ k : Fin P.p, topR.getD k.val 0#8 ≠ mtag := fun k hkm => by
        rcases hwfCur.1 k with h0 | h1 | h2 | ⟨g', h3, hbit⟩
        · exact (pwq_bv8_3_add_ne gF).1 (hkm.symm.trans h0)
        · exact (pwq_bv8_3_add_ne gF).2.1 (hkm.symm.trans h1)
        · exact (pwq_bv8_3_add_ne gF).2.2.1 (hkm.symm.trans h2)
        · have hgEq : g' = gF := pwq_bv8_3_add_inj (h3.symm.trans hkm)
          subst hgEq; exact hBit0Ne1 hbit
      refine hJnext mmN top2 smm' m3 ⟨htop2L, by simp [smm', hsmmL],
        by dsimp only [smm']; rw [list_set_getD_eq _ _ _ _ _ hspLtSmm, hspm1]; simp,
        fun i hi => by
          dsimp only [smm']
          rw [list_set_getD_eq _ _ _ _ _ hspLtSmm, hspm1, ite_eq_right hi]; exact hsmmOth i hi,
        ?_, ?_, ?_⟩ (sep_scr3.mpr hm3Raw)
      · refine pwqScreenRefine_trans href0 ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
          fun g hg => ⟨pwq_bit64_or_shl_test_of_eq1 mmCur hg, fun j hj => ?_⟩⟩
        · dsimp only at hj ⊢; rw [hAtF j]
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · rw [h.2] at hj; cases hj
          · simp only [h, ↓reduceIte]; exact hj
        · dsimp only at hj ⊢; rw [hAtF j]
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · rw [h.2] at hj; cases hj
          · simp only [h, ↓reduceIte]; exact hj
        · dsimp only at hj ⊢; rw [hAtF j] at hj
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · simp only [h, and_self, ↓reduceIte] at hj
            exact False.elim ((pwq_bv8_3_add_ne gF).1 hj)
          · simp only [h, ↓reduceIte] at hj; exact hj
        · dsimp only at hj ⊢; rw [hAtF j] at hj
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · simp only [h, and_self, ↓reduceIte] at hj
            have hge : gF = g := pwq_bv8_3_add_inj hj
            subst hge; exact False.elim (hBit0Ne1 hg)
          · simp only [h, ↓reduceIte] at hj; exact hj
      · refine ⟨fun j => ?_, fun hcd' g j1 j2 h1 h2 => ?_⟩
        · dsimp only; rw [hAtF j]
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · simp only [h, and_self, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inr ⟨gF, rfl, pwq_bit64_or_shl_test_self mmCur gF.isLt⟩))
          · simp only [h, ↓reduceIte]
            rcases hwfCur.1 j with h0 | h1 | h2 | ⟨g', h3, hbit⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr ⟨g', h3, pwq_bit64_or_shl_test_of_eq1 mmCur hbit⟩))
        · dsimp only at h1 h2; rw [hAtF j1] at h1; rw [hAtF j2] at h2
          by_cases h1m : compId j1 = cidBV.toNat ∧ topR.getD j1.val 0#8 = 0#8
          · simp only [h1m, and_self, ↓reduceIte] at h1
            have hge : gF = g := pwq_bv8_3_add_inj h1; subst hge
            by_cases h2m : compId j2 = cidBV.toNat ∧ topR.getD j2.val 0#8 = 0#8
            · exact h1m.1.trans h2m.1.symm
            · simp only [h2m, ↓reduceIte] at h2; exact False.elim (hNoOldG j2 h2)
          · simp only [h1m, ↓reduceIte] at h1
            by_cases h2m : compId j2 = cidBV.toNat ∧ topR.getD j2.val 0#8 = 0#8
            · simp only [h2m, and_self, ↓reduceIte] at h2
              have hge : gF = g := pwq_bv8_3_add_inj h2; subst hge
              exact False.elim (hNoOldG j1 h1)
            · simp only [h2m, ↓reduceIte] at h2; exact hwfCur.2 hcd' g j1 j2 h1 h2
      · intro β hfeas hcons0 hObj
        have hconsCur := hKeepCur β hfeas hcons0 hObj
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun g hg => ?_⟩
        · dsimp only at hj; rw [hAtF j] at hj
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · simp only [h, and_self, ↓reduceIte] at hj
            exact False.elim ((pwq_bv8_3_add_ne gF).2.1 hj)
          · simp only [h, ↓reduceIte] at hj; exact hconsCur.1 j hj
        · dsimp only at hj; rw [hAtF j] at hj
          by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
          · simp only [h, and_self, ↓reduceIte] at hj
            exact False.elim ((pwq_bv8_3_add_ne gF).2.2.1 hj)
          · simp only [h, ↓reduceIte] at hj; exact hconsCur.2.1 j hj
        · rcases (pwq_bit64_or_shl_iff mmCur gF g).mp hg with hgOld | hgg
          · obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hgOld
            dsimp only at hj
            refine ⟨j, ?_, hnz⟩; dsimp only; rw [hAtF j]
            by_cases h : compId j = cidBV.toNat ∧ topR.getD j.val 0#8 = 0#8
            · rw [h.2] at hj; exact False.elim ((pwq_bv8_3_add_ne g).1 hj.symm)
            · simp only [h, ↓reduceIte]; exact hj
          · subst hgg
            refine Classical.byContradiction fun hNone => ?_
            exact pwq_eval_comp_replace_clG_contra hValid hcd hwf0 hEval hGap hfeas hcons0 hObj
              cidBV.toNat hcidLtNc Rat.le_refl
              (fun j hcj _ hnz => False.elim (by
                rcases hScanSo j j.isLt hcj with h0 | h1
                · have hcj' : compId j = cidBV.toNat := hcj
                  exact hNone ⟨j, by
                    dsimp only; rw [hAtF j]; simp only [hcj', h0, and_self, ↓reduceIte]; rfl, hnz⟩
                · exact hnz (hconsCur.1 j h1)))
              hClGt

private theorem scr_mp_dom0_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {lam0Ptr stPtr topPtr pBV gapHi mm0 mmCur argBV : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {ch : PwqChannels P.n} {compId : Fin P.p → Nat}
    {lam0Ws thWs clgWs mmaxWs mcntWs cjWs dhpWs smm0 smm : List (BitVec 64)}
    {topR : List (BitVec 8)} {nd0 : PwqNode P.p} {muB fitBit dLoBit : BitVec 64} {uM : Rat}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64} {Jnext : Cont [i64]}
    (hPt1 : PwqPtEq st1 st0) (hpEq : pBV.toNat = P.p) (hlam0L : lam0Ws.length = P.p)
    (hcjL : cjWs.length = P.p) (hmmaxL : mmaxWs.length = 64) (hmcntL : mcntWs.length = 64)
    (hsmm0L : smm0.length = st0.maxDepth.toNat) (hmm0Eq : mm0 = nd0.mm)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hGapF : f64IsFinite gapHi = true)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat compId)
    (hwf0 : PwqNodeWf st0.flags compId nd0)
    (hEval : PwqEvalDualTopPost P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat st0.cardK.toNat (f64ValRat st0.deltaMin) compId nd0
      thWs muB fitBit dLoBit clgWs mmaxWs mcntWs cjWs dhpWs)
    (hGap : uM - f64ValRat dLoBit ≤ f64ValRat gapHi)
    (hInv : ScrNodeInv P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM compId nd0 (st0.sp.toNat - 1) smm0
      topR smm mmCur)
    (hm : ScrMem stPtr topPtr st0 st1 topR smm mmaxWs mcntWs cjWs dhpWs Rest m)
    (hRoLam0 : ∀ mR, Rest mR → ∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR)
    (hErr : ScrErrQ P stPtr topPtr st0 st1 mmaxWs mcntWs cjWs dhpWs Rest Q)
    (hJnext : ∀ (topR' : List (BitVec 8)) (m' : Mem 64),
      ScrNodeInv P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) uM compId nd0 (st0.sp.toNat - 1) smm0
        topR' smm mmCur →
      ScrMem stPtr topPtr st0 st1 topR' smm mmaxWs mcntWs cjWs dhpWs Rest m' →
      Jnext (mmCur, ()) m') :
    wp Γ Q X (scrMpDom0Slice lam0Ptr stPtr pBV gapHi topPtr mm0 compDB mmCur argBV (Jnext,
      ())) m := by
  unfold scrMpDom0Slice
  rcases hInv with ⟨htopL, hsmmL, hsmmTop, hsmmOth, href0, hwfCur, hKeepCur⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  refine pwq_wp_jnz_split (fun hCdT => ?_) (fun _ => hE8)
  have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hArgLtB => ?_)
  have hArgLt : argBV.toNat < P.p := hpEq ▸ scr_ule_false_lt hArgLtB
  let aF : Fin P.p := ⟨argBV.toNat, hArgLt⟩
  have hArgTop : argBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hArgLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hArgTop (sep_scr2.mp hm)) ?_
  let ta := topR[argBV.toNat]'hArgTop
  have htaEq : ta = topR.getD aF.val 0#8 := getElem_eq_getD topR 0#8 hArgTop rfl
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hNotLt3 => ?_)
  have hGe3 : 3 ≤ ta.toNat := by
    have h := of_decide_eq_false (BitVec.ult_eq_decide ▸ hNotLt3)
    rw [pwq_bv8_w32_toNat] at h; exact Nat.le_of_not_lt h
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_i8_bv hArgTop (sep_scr2.mp hm)) ?_
  fsteps_straight
  let gBV : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 ta - 3#32)
  have hgSub : gBV.toNat = ta.toNat - 3 := pwq_bv8_sub3_toNat hGe3
  refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
  have hE8b : Jerr8b () m := hJerr8b m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hgLtB => ?_)
  have hgLt : gBV.toNat < 64 := scr_ule_false_lt hgLtB
  let g0 : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hgMod : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hCurTag : topR.getD aF.val 0#8 = BitVec.ofNat 8 (3 + g0.val) :=
    htaEq ▸ pwq_bv8_of_sub3_eq hGe3 hgSub.symm
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hBitNe0B => ?_)
  have hMm0Bit : ((nd0.mm >>> g0.val) &&& 1#64) = 1#64 := by
    apply pwq_bit_test_ne_zero_iff.mp
    intro hz; dsimp only [g0] at hz; rw [← hmm0Eq, ← hgMod] at hz
    change (((mm0 >>> (gBV.toNat % 64)) &&& 1#64) == 0#64) = false at hBitNe0B
    rw [hz] at hBitNe0B; cases hBitNe0B
  have hNd0Tag : nd0.raw aF = BitVec.ofNat 8 (3 + g0.val) :=
    (href0.2.2.2 g0 hMm0Bit).2 aF hCurTag
  fsteps_straight
  refine wp_st_ld_i64 16 st1.pMpCnt (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv (hmcntL.symm ▸ hgLt) (sep_scr5.mp hm)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun _ => ?_)
  fsteps_straight
  refine wp_st_ld_i64 17 st1.pCjBuf (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hcjL.symm ▸ hArgLt) (sep_scr6.mp hm)) ?_
  let cjA := cjWs[argBV.toNat]'(hcjL.symm ▸ hArgLt)
  have hcjAEq : cjA = cjWs.getD aF.val 0#64 := getElem_eq_getD cjWs 0#64 _ rfl
  obtain ⟨Rl, hRl⟩ := scr_pull_rest hm hRoLam0
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hArgLt) hRl) ?_
  let lA := lam0Ws[argBV.toNat]'(hlam0L.symm ▸ hArgLt)
  have hlAEq : lA = lam0Ws.getD aF.val 0#64 := getElem_eq_getD lam0Ws 0#64 _ rfl
  refine head_wp_call rfl (hSubHi (cjA, lA, ()) m _ X fun gjHi hGjHi => ?_)
  fsteps_straight
  refine wp_st_ld_i64 15 st1.pMpMax (sep_scr1.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hmmaxL.symm ▸ hgLt) (sep_scr4.mp hm)) ?_
  let mgB := mmaxWs[gBV.toNat]'(hmmaxL.symm ▸ hgLt)
  have hmgEq : mgB = mmaxWs.getD g0.val 0#64 := getElem_eq_getD mmaxWs 0#64 _ rfl
  refine head_wp_call rfl (hSubLo (mgB, gjHi, ()) m _ X fun advLo hAdvLo => ?_)
  refine pwq_wp_group_unit fun Jerr8c hJerr8c => ?_
  have hE8c : Jerr8c () m := hJerr8c m (scr_err_ret 8#64 htopL (hsmmL.trans hsmm0L) hm hErr)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hGjFinB => ?_) (fun _ => hE8c)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hAdvFinB => ?_) (fun _ => hE8c)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hAdvGtB => ?_) (fun _ => hE8c)
  have hGjF : f64IsFinite gjHi = true := (f64IsFinite_iff_expMask gjHi).mpr (bne_iff_ne.mp hGjFinB)
  have hAdvF : f64IsFinite advLo = true :=
    (f64IsFinite_iff_expMask advLo).mpr (bne_iff_ne.mp hAdvFinB)
  have hScrGt : f64ValRat gapHi < f64ValRat (mmaxWs.getD g0.val 0#64) -
      (f64ValRat (cjWs.getD aF.val 0#64) - f64ValRat (lam0Ws.getD aF.val 0#64)) := by
    have h1 := (fcmpLeaf_eq_rat_gt hAdvF hGapF).mp hAdvGtB
    have h2 := (hAdvLo hAdvF).2.2; rw [hmgEq] at h2
    have h3 := (hGjHi hGjF).2.2; rw [hcjAEq, hlAEq] at h3
    exact pwq_r_lt_le h1 (scr_sub_sub_le h3 h2)
  fsteps_straight
  have hs := pwq_store_i8_bv (i := argBV) 1#8 hArgTop (sep_scr2.mp hm)
  refine head_wp_store (val := 1#8) (addr := topPtr + argBV) rfl rfl hs fun m' hm'Raw => ?_
  let topR' := topR.set argBV.toNat 1#8
  have hAt : ∀ k : Fin P.p, topR'.getD k.val 0#8 =
      if k.val = argBV.toNat then 1#8 else topR.getD k.val 0#8 := fun k =>
    list_set_getD_eq topR 0#8 argBV.toNat k.val 1#8 hArgTop
  refine hJnext topR' m' ⟨by simp [topR', htopL], hsmmL, hsmmTop, hsmmOth, ?_, ?_, ?_⟩
    (sep_scr2.mpr hm'Raw)
  · refine pwqScreenRefine_trans href0 ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
      fun g hg => ⟨hg, fun j hj => ?_⟩⟩
    · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · simp [hja]
      · simp only [hja, ↓reduceIte]; exact hj
    · dsimp only at hj ⊢; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · rw [hja, hCurTag] at hj; exact False.elim ((pwq_bv8_3_add_ne g0).2.2.1 hj)
      · simp only [hja, ↓reduceIte]; exact hj
    · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp [hja] at hj
      · simp only [hja, ↓reduceIte] at hj; exact hj
    · dsimp only at hj ⊢; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp only [hja, ↓reduceIte] at hj; exact False.elim ((pwq_bv8_3_add_ne g).2.1 hj.symm)
      · simp only [hja, ↓reduceIte] at hj; exact hj
  · refine ⟨fun j => ?_, fun hcd' g j1 j2 h1 h2 => ?_⟩
    · dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · simp [hja]
      · simp only [hja, ↓reduceIte]; exact hwfCur.1 j
    · dsimp only at h1 h2; rw [hAt j1] at h1; rw [hAt j2] at h2
      by_cases h1a : j1.val = argBV.toNat
      · simp only [h1a, ↓reduceIte] at h1; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h1.symm)
      · by_cases h2a : j2.val = argBV.toNat
        · simp only [h2a, ↓reduceIte] at h2; exact False.elim ((pwq_bv8_3_add_ne g).2.1 h2.symm)
        · simp only [h1a, ↓reduceIte] at h1; simp only [h2a, ↓reduceIte] at h2
          exact hwfCur.2 hcd' g j1 j2 h1 h2
  · intro β hfeas hcons0 hObj
    have hconsCur := hKeepCur β hfeas hcons0 hObj
    have hba0 : β aF = 0 := pwq_eval_screen_mp_dom0 hValid hcd hwf0 hEval hGap hfeas hcons0 hObj
      g0 (beq_iff_eq.mpr hMm0Bit) aF hNd0Tag hScrGt
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun g hg => ?_⟩
    · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · have hje : j = aF := Fin.ext hja; subst hje; exact hba0
      · simp only [hja, ↓reduceIte] at hj; exact hconsCur.1 j hj
    · dsimp only at hj; rw [hAt j] at hj; by_cases hja : j.val = argBV.toNat
      · simp [hja] at hj
      · simp only [hja, ↓reduceIte] at hj; exact hconsCur.2.1 j hj
    · obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
      dsimp only at hj
      refine ⟨j, ?_, hnz⟩; dsimp only; rw [hAt j]; by_cases hja : j.val = argBV.toNat
      · have hje : j = aF := Fin.ext hja; subst hje; exact False.elim (hnz hba0)
      · simp only [hja, ↓reduceIte]; exact hj

/-! ## 3. Public WP Theorem: `pwq1_step_screen_wp` -/

public theorem pwq1_step_screen_wp {Γ : Env}
    (hEval : Γ.Has "pwq1_eval_dual_top" pwq1EvalDualTopSpec)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) :
    ∀ a m Q X, pwq1StepScreenSpec a m Q X →
      wp Γ Q X (pwq1_step_screen_body Val Cont a) m := by
  intro (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ()) m Q X hPre
  rcases hPre with ⟨ps, pb, P, ch, lam0Ws, compWs, certWs, st0, sb0, tol, R,
    hm, hCertRo, hVal, hlam0L, hcompL, hclenEq, hclen58, hposLe, hsbWf,
    hStrEq, hKLe, hM1, hMM, hPlLe, hSpLe, hMdLe, hTolNN, hCs, hCn0, hPoolFin, hMinEff,
    ⟨hValid, hLam0Fin, hInv0⟩, hQ⟩
  rw [scr_decomp]; unfold scrHeadSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hnEq := hVal.hn; have hpEq := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hErr0 : ∀ errC m', (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m' →
      Q (false, ()) m' := fun errC m' hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := errC } } sb0 m'
      (pwqPtEq_refl st0) rfl rfl rfl rfl rfl rfl hsbWf hm' (fun h => Bool.noConfusion h)
  obtain ⟨Rst0, hmSt0⟩ := pwqState_pull_st hm
  fsteps_straight
  refine wp_st_ld_i64 30 st0.curPos hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_prob_ld_i64 0 ps.n (by simp only [sep_assoc] at hm; exact hm)
    (BitVec.add_zero probPtr).symm (by decide) rfl ?_
  fsteps_straight
  refine wp_prob_ld_i64 1 ps.p (by simp only [sep_assoc] at hm; exact hm) rfl (by decide) rfl ?_
  refine pwq_wp_group_unit fun Jerr8 hJerr8 => ?_
  have hE8 : Jerr8 () m := hJerr8 m (pwqState_st_err_full 8#64 hm (hErr0 8#64))
  fsteps_straight
  refine wp_st_ld_i64 29 st0.sp hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hSpNe0 => ?_)
  have hspPos : 0 < st0.sp.toNat := pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hSpNe0)
  fsteps_straight
  refine wp_st_ld_i64 28 st0.poolLen hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine wp_st_ld_i64 23 st0.poolM hmSt0 rfl (by decide) rfl ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hPlEqM => ?_)
  have hPoolFull : st0.poolLen = st0.poolM := pwq_bv64_eq_of_bne_false hPlEqM
  fsteps_straight
  have hpos2ToNat : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
    pwq_bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
      (hclenEq ▸ Nat.le_of_lt hclen58)) 2) (by decide))
  refine pwq_wp_jnz_split (fun _ => hE8) (fun hPos2Ok => ?_)
  have hPos2Le : st0.curPos.toNat + 2 ≤ certWs.length := by
    have h := pwq_ult_false_not_lt hPos2Ok
    change ¬ clenW.toNat < (st0.curPos + 2#64).toNat at h
    rw [hclenEq, hpos2ToNat] at h; exact Nat.le_of_not_lt h
  have hPosLtC : st0.curPos.toNat < certWs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hPos2Le
  have hPos1ToNat : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hposLe
      (hclenEq ▸ Nat.le_of_lt hclen58)) 1) (by decide))
  have hPos1LtC : (st0.curPos + 1#64).toNat < certWs.length :=
    hPos1ToNat.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hPos2Le
  obtain ⟨Rw0, hRw0⟩ := (pwq_certRo_lift (P := PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st0 sb0)
    (by simp only [sep_assoc] at hm ⊢; exact hm) hCertRo).2.2
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hPosLtC hRw0) ?_
  let muB := certWs[st0.curPos.toNat]'hPosLtC
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hPos1LtC hRw0) ?_
  let nFix := certWs[(st0.curPos + 1#64).toNat]'hPos1LtC
  refine pwq_wp_group_unit fun Jerr5 hJerr5 => ?_
  have hE5 : Jerr5 () m := hJerr5 m (pwqState_st_err_full 5#64 hm (hErr0 5#64))
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMuFinB => ?_) (fun _ => hE5)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hMuGe0B => ?_) (fun _ => hE5)
  have hMuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask muB).mpr (bne_iff_ne.mp hMuFinB)
  have hMuNN : 0 ≤ f64ValRat muB := pwq_f64_ge_zero_of_cmp hMuF hMuGe0B
  refine pwq_wp_group_unit fun Jerr8b hJerr8b => ?_
  have hE8b : Jerr8b () m := hJerr8b m (pwqState_st_err_full 8#64 hm (hErr0 8#64))
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hNFixNe0 => ?_)
  fsteps_straight
  have h2pToNat : (2#64 * ps.p).toNat = 2 * P.p := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpM) (by decide))]
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hNFixLe2pB => ?_)
  have hNFixLe2p : nFix.toNat ≤ 2 * P.p := by
    have h := pwq_ult_false_not_lt hNFixLe2pB
    change ¬ (2#64 * ps.p).toNat < nFix.toNat at h
    rw [h2pToNat] at h; exact Nat.le_of_not_lt h
  have hP2NFToNat : ((st0.curPos + 2#64) + nFix).toNat = st0.curPos.toNat + 2 + nFix.toNat := by
    rw [pwq_bv64_add_toNat (by
      rw [hpos2ToNat]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add hPos2Le (Nat.le_trans hNFixLe2p
        (Nat.mul_le_mul_left 2 hpM))) (Nat.lt_trans (Nat.add_lt_add_right hclen58 _) (by decide))),
      hpos2ToNat]
  have hEndToNat : (((st0.curPos + 2#64) + nFix) + ps.n).toNat =
      st0.curPos.toNat + 2 + nFix.toNat + P.n := by
    rw [pwq_bv64_add_toNat (by
      rw [hP2NFToNat, hnEq]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hPos2Le (Nat.le_trans hNFixLe2p
        (Nat.mul_le_mul_left 2 hpM))) hnM)
        (Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_right hclen58 _) _) (by decide))),
      hP2NFToNat, hnEq]
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ => hE8b) (fun hEndLeB => ?_)
  have hEndLe : st0.curPos.toNat + 2 + nFix.toNat + P.n ≤ certWs.length := by
    have h := pwq_ult_false_not_lt hEndLeB
    change ¬ clenW.toNat < (((st0.curPos + 2#64) + nFix) + ps.n).toNat at h
    rw [hclenEq, hEndToNat] at h; exact Nat.le_of_not_lt h
  have hThOff : (st0.curPos + 2#64 + nFix) * 8#64 =
      BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFix.toNat)) := by
    rw [← hP2NFToNat]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm _ 8]
  have hFixOff : (st0.curPos + 2#64) * 8#64 = BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2)) := by
    rw [← hpos2ToNat]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm _ 8]
  let thPtr := certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2 + nFix.toNat))
  let thWs := (certWs.drop (st0.curPos.toNat + 2 + nFix.toNat)).take P.n
  let fixOpsPtr := certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 2))
  let fixOpsWs := (certWs.drop (st0.curPos.toNat + 2)).take nFix.toNat
  have hthL : thWs.length = P.n := by
    simp only [thWs, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hEndLe)
  have hfixL : fixOpsWs.length = nFix.toNat := by
    simp only [fixOpsWs, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ P.n) hEndLe))
  fsteps_straight
  have hThPtrEq : certWPtr + (st0.curPos + 2#64) * 8#64 + nFix * 8#64 = thPtr := by
    dsimp only [thPtr]; rw [BitVec.add_assoc, ← BitVec.add_mul, hThOff]
  refine head_wp_call
    (by exact congrArg (fun x => (probPtr, lam0Ptr, compPtr, muB, x, stPtr, ())) hThPtrEq)
    (hEval (probPtr, lam0Ptr, compPtr, muB, thPtr, stPtr, ()) m _ X ?_)
  refine ⟨ps, pb, P, ch, lam0Ws, compWs, thWs, st0, sb0, R, hm,
    pwq_certRo_slice_cert hCertRo hEndLe, hVal, hlam0L, hcompL, hthL, hsbWf, hStrEq, hKLe,
    hspPos, hSpLe, hMdLe, hCs, hCn0, hMinEff,
    ⟨hValid, hLam0Fin, by
      have hstCons := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
      have hInv' := hInv0; rw [hStrEq, hstCons] at hInv'
      rw [hStrEq]; exact hInv'.2.1 _ List.mem_cons_self⟩,
    fun okE st1 sb1 m1 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hPhi1 hBeta1 hSa1 hSmm1 hsb1Wf hm1 hEvalPost
      => ?_⟩
  refine pwq_wp_jnz_split (fun hokE => ?_) (fun _ =>
    head_wp_ret rfl (hQ false st1 sb1 m1 hPt1 hPl1 hSp1 hLv1 hMin1 hPhi1 hBeta1 hsb1Wf hm1
      fun h => Bool.noConfusion h))
  obtain ⟨hCn1, hEvalP⟩ := hEvalPost hokE
  have hErr1 : ∀ errC m', (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr { st1 with cert := { st1.cert with err_code := errC } } sb1 ⋆ R) m' →
      Q (false, ()) m' := fun errC m' hm' =>
    hQ false { st1 with cert := { st1.cert with err_code := errC } } sb1 m'
      hPt1 hPl1 hSp1 hLv1 hMin1 hPhi1 hBeta1 hsb1Wf hm' (fun h => Bool.noConfusion h)
  obtain ⟨Rst1, hmSt1⟩ := pwqState_pull_st hm1
  obtain ⟨Rphi1, hmPhi1⟩ := pwqState_pull_poolPHi hm1
  rw [hPt1.1] at hmPhi1
  fsteps_straight
  refine wp_st_ld_i64 7 st1.pPoolPHi hmSt1 rfl (by decide) rfl ?_
  rw [hPt1.1]
  fsteps_straight
  refine wp_st_ld_i64 23 st1.poolM hmSt1 rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hMm1 : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := pwq_bv64_sub1 hM1
  have hMm1Lt : (st0.poolM - 1#64).toNat < sb1.poolPHiWs.length :=
    hsb1Wf.1.symm ▸ hMm1.symm ▸ pwq_n_sub1_lt hM1
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv hMm1Lt hmPhi1) ?_
  let uMBit := sb1.poolPHiWs[(st0.poolM - 1#64).toNat]'hMm1Lt
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have huMEq : f64ValRat uMBit = pool.pHi (st0.poolM.toNat - 1) := by
    have hltPl : st0.poolM.toNat - 1 < st0.poolLen.toNat := by
      rw [hPoolFull]; exact pwq_n_sub1_lt hM1
    dsimp only [uMBit, pool]
    rw [getElem_eq_getD sb1.poolPHiWs 0#64 hMm1Lt rfl, hMm1, hPhi1, decodePool_pHi hltPl]
  fsteps_straight
  refine wp_st_ld_f64 1 st1.cert.D_lo hmSt1 rfl (by decide) rfl ?_
  refine head_wp_call rfl (hSubHi (uMBit, st1.cert.D_lo, ()) m1 _ X fun rawGap hRawGap => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hRgFinB => ?_) (fun _ =>
    pwqState_st_err_full 5#64 hm1 (hErr1 5#64))
  have hRgF : f64IsFinite rawGap = true :=
    (f64IsFinite_iff_expMask rawGap).mpr (bne_iff_ne.mp hRgFinB)
  have hRgGe : pool.pHi (st0.poolM.toNat - 1) - f64ValRat st1.cert.D_lo ≤ f64ValRat rawGap := by
    rw [← huMEq]; exact (hRawGap hRgF).2.2
  refine pwq_wp_group_t (ts := [f64]) fun Jgap hJgap => ?_
  have hAfterGap : ∀ gapHi : BitVec 64,
      f64IsFinite gapHi = true → 0 ≤ f64ValRat gapHi →
      pool.pHi (st0.poolM.toNat - 1) - f64ValRat st1.cert.D_lo ≤ f64ValRat gapHi →
      Jgap (gapHi, ()) m1 := fun gapHi hGapF hGapNN hGapBd => hJgap (gapHi, ()) m1 (by
    fsteps_straight
    refine wp_st_ld_i64 12 st1.pStackAssign hmSt1 rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.1]
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp hmSt1 rfl (by decide) rfl ?_
    rw [hSp1]
    fsteps_straight
    refine wp_st_ld_i64 27 st1.stride hmSt1 rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    refine wp_st_ld_i64 13 st1.pStackMm hmSt1 rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.1]
    fsteps_straight
    refine wp_st_ld_i64 29 st1.sp hmSt1 rfl (by decide) rfl ?_
    rw [hSp1]
    have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := pwq_bv64_sub1 hspPos
    have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
      Nat.lt_of_lt_of_le (pwq_n_sub1_lt hspPos) hSpLe
    obtain ⟨Rmm1, hmMm1⟩ := pwqState_pull_stackMm hm1
    rw [hPt1.2.2.2.2.2.2.1] at hmMm1
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv (hsb1Wf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ hspM1Lt)
      hmMm1) ?_
    let mm0 :=
      sb1.stackMmWs[(st0.sp - 1#64).toNat]'(hsb1Wf.2.2.2.2.2.2.1.symm ▸ hspm1.symm ▸ hspM1Lt)
    let nd0 := decodePwqNode P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
    have hmm0Eq : mm0 = nd0.mm := by
      dsimp only [mm0, nd0, decodePwqNode]
      rw [getElem_eq_getD sb1.stackMmWs 0#64 _ rfl, hspm1, hSmm1]
    fsteps_straight
    refine wp_st_ld_i64 21 st1.flags hmSt1 rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    -- Unpack `PwqStateMem` into `ScrMem` and enter `scrLoopSlice`
    let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
    let topR0 :=
      (sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
    have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := pwq_prod_lt hpM hMdLe
    have hm1Scr := scr_unpack_state hPt1 hsb1Wf.2.2.2.2.2.1 hspm1 hspM1Lt hStrEq hProdLt rfl hm1
    have htop0L : topR0.length = bwenAlign8 P.p := pwq_i8_row_take_len hsb1Wf.2.2.2.2.2.1 hspM1Lt
    have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
    have hnd0Eq : (⟨fun j : Fin P.p => topR0.getD j.val 0#8, mm0⟩ : PwqNode P.p) = nd0 := by
      cases hnd : nd0 with
      | mk raw mm =>
        dsimp only [nd0, decodePwqNode] at hnd
        have hraw : (fun j : Fin P.p => topR0.getD j.val 0#8) = raw := by
          funext j
          have h1 := congrArg PwqNode.raw hnd
          dsimp only at h1; rw [← h1, ← hSa1]
          exact pwq_i8_row_take_getD (Nat.lt_of_lt_of_le j.isLt hStrGe)
        have hmm : mm0 = mm := hmm0Eq.trans (congrArg PwqNode.mm hnd)
        rw [hraw, hmm]
    have hstCons := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
      (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
    have hInv0Cons : PwqPoolInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat pool tol
        (nd0 :: decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1)) := by rwa [hStrEq, hstCons] at hInv0
    have hwf0 : PwqNodeWf st0.flags compId nd0 := hInv0Cons.2.1 nd0 List.mem_cons_self
    have hEval0 : PwqEvalDualTopPost P ch lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
        (f64ValRat st0.deltaMin) compId nd0 thWs muB st1.curDualFit st1.cert.D_lo
        sb1.clGWs sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs := by
      simpa only [nd0, hStrEq] using hEvalP
    have hRestLift : ∀ Q0 : Mem 64 → Prop, (∀ mR, R mR → ∃ Rx, (Q0 ⋆ Rx) mR) →
        ∀ mR, ScrRest probPtr ps pb st0 sb1 R mR → ∃ Rx, (Q0 ⋆ Rx) mR := fun Q0 hro mR hSR =>
      pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆ array64 st0.pPoolPHi sb1.poolPHiWs ⋆
        array64 st0.pPoolBeta sb1.poolBetaWs ⋆ array64 st0.pWork2n sb1.w2nWs ⋆
        array64 st0.pColNormHi sb1.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb1.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign
          (sb1.stackAssignBs.take ((st0.sp.toNat - 1) * st0.stride.toNat)) ⋆
        array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp.toNat - 1) * st0.stride.toNat + st0.stride.toNat))
          (sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * st0.stride.toNat + st0.stride.toNat)) ⋆
        array64 st0.pClG sb1.clGWs ⋆ array64 st0.pTmpBeta sb1.tmpBetaWs)
        (by unfold ScrRest at hSR; simp only [sep_assoc] at hSR ⊢; exact hSR) hro
    have hRoLam0 := hRestLift (array64 lam0Ptr lam0Ws) (fun mR hR => (hCertRo mR hR).1)
    have hRoComp : pwq1HasCompDist st0.flags = true → ∀ mR, ScrRest probPtr ps pb st0 sb1 R mR →
        ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR := fun hcd =>
      hRestLift (array64 compPtr compWs) (fun mR hR => (hCertRo mR hR).2.1 hcd)
    have hRoFix := hRestLift (array64 fixOpsPtr fixOpsWs) (fun mR hR =>
      pwq_array64_slice_ro (hCertRo mR hR).2.2.choose_spec
        (Nat.le_trans (Nat.le_add_right _ P.n) hEndLe))
    have hScrErr : ScrErrQ P stPtr topPtr st0 st1 sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs
        (ScrRest probPtr ps pb st0 sb1 R) Q := fun errC topR smm m' htopL hsmmL hm' => by
      let sa' := sb1.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topR ++
        sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
      have hsa'L : sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
        dsimp only [sa']; rw [← hspm1]
        exact (pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
          (sBV := st0.stride) hsb1Wf.2.2.2.2.2.1 htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt).1
      exact hQ false { st1 with cert := { st1.cert with err_code := errC } }
        { sb1 with stackAssignBs := sa', stackMmWs := smm } m'
        hPt1 hPl1 hSp1 hLv1 hMin1 hPhi1 hBeta1
        ⟨hsb1Wf.1, hsb1Wf.2.1, hsb1Wf.2.2.1, hsb1Wf.2.2.2.1, hsb1Wf.2.2.2.2.1, hsa'L, hsmmL,
         hsb1Wf.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.2.1,
         hsb1Wf.2.2.2.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.1,
         hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.2⟩
        (scr_pack_state hPt1 hsb1Wf.2.2.2.2.2.1 htopL hspm1 hspM1Lt hStrEq hProdLt rfl hm')
        (fun h => Bool.noConfusion h)
    unfold scrLoopSlice
    refine wp_loop_inv (ts := [i64, i64])
      (fun (mmL, rBV, ()) mL =>
        ∃ (topL : List (BitVec 8)) (smmL : List (BitVec 64)),
          rBV.toNat ≤ nFix.toNat ∧
          ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
            (pool.pHi (st0.poolM.toNat - 1)) compId nd0 (st0.sp.toNat - 1) sb1.stackMmWs
            topL smmL mmL ∧
          ScrMem stPtr topPtr st0 st1 topL smmL sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs
            (ScrRest probPtr ps pb st0 sb1 R) mL)
      (fun (_, rBV, ()) _ => nFix.toNat - rBV.toNat)
      (fun Jr hJr => by
        fsteps_straight
        exact hJr (mm0, 0#64, ()) m1 ⟨topR0, sb1.stackMmWs, Nat.zero_le _,
          ⟨htop0L, rfl, (by dsimp only [mm0]; rw [getElem_eq_getD sb1.stackMmWs 0#64 _ rfl, hspm1]),
           fun _ _ => rfl, hnd0Eq ▸ pwqScreenRefine_refl nd0, hnd0Eq ▸ hwf0,
           fun _ _ hcons _ => hnd0Eq ▸ hcons⟩, hm1Scr⟩)
      (fun Jr (mmL, rBV, ()) mL ⟨topL, smmL, hrLe, hInvL, hmL⟩ ihr => ?_)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hrUlt => ?_) (fun hrNot => ?_)
    · have hrLt : rBV.toNat < nFix.toNat := pwq_ult_true_lt hrUlt
      have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 :=
        pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hrLt 1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hNFixLe2p
            (Nat.mul_le_mul_left 2 hpM)) 1) (by decide)))
      obtain ⟨Rfx, hRfx⟩ := scr_pull_rest hmL hRoFix
      fsteps_straight
      have hFixAddrEq : certWPtr + (st0.curPos + 2#64) * 8#64 + rBV * 8#64 = fixOpsPtr +
        rBV * 8#64 :=
        congrArg (· + rBV * 8#64) (congrArg (certWPtr + ·) hFixOff)
      refine head_wp_load hFixAddrEq (pwq_loadVal_u64_bv (hfixL.symm ▸ hrLt) hRfx) ?_
      fsteps_straight
      refine pwq_wp_group_t (ts := [i64]) fun Jstep hJstep => ?_
      have hStepR : ∀ (mmN : BitVec 64) (topN : List (BitVec 8)) (smmN : List (BitVec 64))
          (mN : Mem 64),
          ScrNodeInv P ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
            (pool.pHi (st0.poolM.toNat - 1)) compId nd0 (st0.sp.toNat - 1) sb1.stackMmWs
            topN smmN mmN →
          ScrMem stPtr topPtr st0 st1 topN smmN sb1.mpMaxWs sb1.mpCntWs sb1.cjWs sb1.dhpWs
            (ScrRest probPtr ps pb st0 sb1 R) mN →
          Jstep (mmN, ()) mN := fun mmN topN smmN mN hInvN hmN => hJstep (mmN, ()) mN (by
        fsteps_straight
        exact ihr (mmN, rBV + 1#64, ()) mN (by dsimp only; rw [hr1]; exact pwq_n_sub_succ_lt hrLt)
          ⟨topN, smmN, hr1 ▸ hrLt, hInvN, hmN⟩)
      refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
      · exact scr_fix0_wp hAddLo hAddHi hPt1 hpEq hlam0L hsb1Wf.2.2.2.2.2.2.2.2.2.2.1
          hsb1Wf.2.2.2.2.2.2.1 hValid hwf0 hEval0 hGapBd hInvL hmL hRoLam0 hScrErr
          (fun topN mN hInvN hmN => hStepR mmL topN smmL mN hInvN hmN)
      · refine pwq_wp_group_t (ts := [i64]) fun J1 hJ1 => ?_
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
        · exact scr_fix1_wp hSubLo hPt1 hpEq hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.1 hcompL
            hsb1Wf.2.2.2.2.2.2.1 rfl hGapF hValid hwf0 hEval0 hGapBd hInvL hmL hRoComp hScrErr
            (fun topN mN hInvN hmN => hJ1 (mmL, ()) mN (hStepR mmL topN smmL mN hInvN hmN))
        · refine pwq_wp_group_t (ts := [i64]) fun J2 hJ2 => ?_
          fsteps_straight
          refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => ?_)
          · exact scr_mp_comp_wp hPt1 hSp1 hpEq hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.1 hcompL
              hsb1Wf.2.2.2.2.2.2.1 hspPos hSpLe rfl hGapF hGapNN hValid hwf0 hEval0 hGapBd hInvL
              hmL hRoComp hScrErr
              (fun mmN topN smmN mN hInvN hmN =>
                hJ2 (mmN, ()) mN (hJ1 (mmN, ()) mN (hStepR mmN topN smmN mN hInvN hmN)))
          · fsteps_straight
            refine pwq_wp_jnz_split (fun _ => ?_) (fun _ =>
              scr_err_ret 8#64 hInvL.1 (hInvL.2.1.trans hsb1Wf.2.2.2.2.2.2.1) hmL hScrErr)
            exact scr_mp_dom0_wp hSubLo hSubHi hPt1 hpEq hlam0L hsb1Wf.2.2.2.2.2.2.2.2.2.2.1
              hsb1Wf.2.2.2.2.2.2.2.2.1 hsb1Wf.2.2.2.2.2.2.2.2.2.1 hsb1Wf.2.2.2.2.2.2.1 hmm0Eq
              rfl hGapF hValid hwf0 hEval0 hGapBd hInvL hmL hRoLam0 hScrErr
              (fun topN mN hInvN hmN =>
                hJ2 (mmL, ()) mN (hJ1 (mmL, ()) mN (hStepR mmL topN smmL mN hInvN hmN)))
    · -- Loop exit: `st->cur_pos = pos + n_fix + n; return true;`
      rcases hInvL with ⟨htopFL, hsmmFL, hsmmTopF, hsmmOthF, _, hwfF, hKeepF⟩
      fsteps_straight
      let endPos := (st0.curPos + 2#64) + nFix + ps.n
      have hsPos := pwqSt_st_i64 30 endPos (sep_scr1.mp hmL) (by decide)
        { st1 with curPos := endPos } rfl
      refine head_wp_store (val := endPos) (addr := stPtr + 240#64) rfl rfl hsPos fun mF hmFR => ?_
      let saF := sb1.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ topL ++
        sb1.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
      have hreF := pwq_array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
        (sBV := st0.stride) hsb1Wf.2.2.2.2.2.1 htopFL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
      have hsaFL : saF.length = st0.maxDepth.toNat * bwenAlign8 P.p := by
        dsimp only [saF]; rw [← hspm1]; exact hreF.1
      have hsbFWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
          { sb1 with stackAssignBs := saF, stackMmWs := smmL } :=
        ⟨hsb1Wf.1, hsb1Wf.2.1, hsb1Wf.2.2.1, hsb1Wf.2.2.2.1, hsb1Wf.2.2.2.2.1, hsaFL,
         hsmmFL.trans hsb1Wf.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.1,
         hsb1Wf.2.2.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.2.2.1,
         hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.1, hsb1Wf.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine head_wp_ret rfl (hQ true { st1 with curPos := endPos }
        { sb1 with stackAssignBs := saF, stackMmWs := smmL } mF
        hPt1 hPl1 hSp1 hLv1 hMin1 hPhi1 hBeta1 hsbFWf
        (scr_pack_state hPt1 hsb1Wf.2.2.2.2.2.1 htopFL hspm1 hspM1Lt hStrEq hProdLt rfl
          (sep_scr1.mpr hmFR))
        fun _ => ?_)
      have hendLeClen : endPos.toNat ≤ clenW.toNat := hclenEq ▸ hEndToNat ▸ hEndLe
      have hposLeEnd : st0.curPos.toNat ≤ endPos.toNat := by
        rw [hEndToNat]; exact Nat.le_trans (Nat.le_add_right _ 2)
          (Nat.le_trans (Nat.le_add_right _ nFix.toNat) (Nat.le_add_right _ P.n))
      refine ⟨hposLeEnd, hendLeClen, hCn1, ?_⟩
      have hstConsF := pwq_decodeStack_cons (p := P.p) (stride := bwenAlign8 P.p)
        (sa := saF) (sm := smmL) hspPos
      have hRestEq : decodePwqStack P.p (bwenAlign8 P.p) saF smmL (st0.sp.toNat - 1) =
          decodePwqStack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) :=
        pwq_decodeStack_congr (st0.sp.toNat - 1)
          (fun r hr j => by
            dsimp only [saF]
            have h := hreF.2.1 r (Nat.lt_trans hr hspM1Lt) j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
            rw [hspm1, ite_eq_right (Nat.ne_of_lt hr)] at h; exact h.trans (by rw [hSa1]))
          (fun r hr => by rw [hsmmOthF r (Nat.ne_of_lt hr), hSmm1])
      have hTopEqF : decodePwqNode P.p (bwenAlign8 P.p) saF smmL (st0.sp.toNat - 1) =
          ⟨fun j : Fin P.p => topL.getD j.val 0#8, mmL⟩ := by
        unfold decodePwqNode; rw [hsmmTopF]; congr 1; funext j; dsimp only [saF]
        have h := hreF.2.1 (st0.sp.toNat - 1) hspM1Lt j.val (Nat.lt_of_lt_of_le j.isLt hStrGe)
        rw [hspm1, ite_eq_left rfl] at h; exact h
      have hPoolEq : decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat = pool := by
        dsimp only [pool]; rw [hPhi1, hBeta1, hPl1]
      dsimp only
      rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSp1, hStrEq, hstConsF, hRestEq,
        hTopEqF, hPoolEq]
      exact scr_poolInv_replace_top hInv0Cons
        (by dsimp only [pool, decodePool, TopMPool.len]; rw [hPoolFull, List.length_map,
          List.length_range])
        hM1 hTolNN hwfF hKeepF)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hRgGt0 => ?_) (fun hRgLe0 => ?_)
  · exact hAfterGap rawGap hRgF (Rat.le_of_lt (pwq_f64_gt_zero_of_cmp hRgF hRgGt0)) hRgGe
  · exact hAfterGap 0#64 f64IsFinite_zero (by rw [f64ValRat_zero]; exact Rat.le_refl)
      (by rw [f64ValRat_zero]; exact pwq_r_tr hRgGe (pwq_f64_gt_zero_false_le hRgF hRgLe0))

#assert_std3 pwq1_step_screen_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Screen
