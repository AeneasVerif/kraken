/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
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
# `NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers`: Struct Combinators & `eval_dual_top` Phases

Shared O(1) `BwenPwqProb`/`BwenPwqState` struct/heap combinators and the sliced phase proofs for
`pwq1_eval_dual_top` (`ev_post_col_wp`, `ev_col_ast_wp`,
`ev_col_loop_wp`), keeping `Dual.lean` compact (`<= std3`, zero `grind`, zero `omega`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_set_getD_eq)
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

@[expose] public section

def pwqStWords (s : BwenPwqStateStruct) : List (BitVec 64) :=
  [s.cert.certified, s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.err_code,
   s.cert.tmp_lo, s.cert.tmp_hi,
   s.pPoolPHi, s.pPoolBeta, s.pWork2n, s.pColNormHi, s.pColNormOk,
   s.pStackAssign, s.pStackMm, s.pClG, s.pMpMax, s.pMpCnt,
   s.pCjBuf, s.pDhpBuf, s.pTmpBeta, s.pEffHi,
   s.flags, s.cardK, s.poolM, s.maxDepth, s.nComps, s.nEvents,
   s.stride, s.poolLen, s.sp, s.curPos, s.leavesChecked,
   s.deltaMin, s.nCoeffHi, s.etaN, s.minDLo, s.curDualFit, s.curCtHi]

def pwqStHead5 (s : BwenPwqStateStruct) : List (BitVec 64) :=
  [s.cert.certified, s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.err_code]

def pwqStTail31 (s : BwenPwqStateStruct) : List (BitVec 64) :=
  [s.pPoolPHi, s.pPoolBeta, s.pWork2n, s.pColNormHi, s.pColNormOk,
   s.pStackAssign, s.pStackMm, s.pClG, s.pMpMax, s.pMpCnt,
   s.pCjBuf, s.pDhpBuf, s.pTmpBeta, s.pEffHi,
   s.flags, s.cardK, s.poolM, s.maxDepth, s.nComps, s.nEvents,
   s.stride, s.poolLen, s.sp, s.curPos, s.leavesChecked,
   s.deltaMin, s.nCoeffHi, s.etaN, s.minDLo, s.curDualFit, s.curCtHi]

def EvMem (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (st0 st : BwenPwqStateStruct)
    (topR cnOk : List (BitVec 8))
    (cnHi clg mmax mcnt cj dhp : List (BitVec 64)) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st ⋆ array (t := i8) topPtr topR ⋆
    array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
    array64 st0.pClG clg ⋆ array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
    array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp ⋆ Rest

def EvErrQ (P : UnifiedProb) (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenPwqProbStruct) (pb : PwqProbBufs) (st0 : BwenPwqStateStruct)
    (topR : List (BitVec 8)) (Rest : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (st : BwenPwqStateStruct) (cnOk : List (BitVec 8))
    (cnHi clg mmax mcnt cj dhp : List (BitVec 64)) (m' : Mem 64),
    PwqPtEq st st0 → st.poolLen = st0.poolLen → st.sp = st0.sp → st.curPos = st0.curPos →
    st.leavesChecked = st0.leavesChecked → st.minDLo = st0.minDLo →
    cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → clg.length = P.p →
    mmax.length = 64 → mcnt.length = 64 → cj.length = P.p → dhp.length = P.p →
    EvMem probPtr stPtr topPtr ps pb st0 st topR cnOk cnHi clg mmax mcnt cj dhp Rest m' →
    Q (false, ()) m'

def EvScanInv (P : UnifiedProb) (lam0 : RVec P.p) (flags : BitVec 64)
    (nComps : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (nd : PwqNode P.p)
    (θ : RVec P.n) (mu : Rat) (jLim : Nat) (k1 fixLam0 conjHi : BitVec 64)
    (clg mmax mcnt cj dhp : List (BitVec 64)) : Prop :=
  k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jLim) && (nd.raw k == 2#8)) ∧
  f64IsFinite fixLam0 = true ∧ f64IsFinite conjHi = true ∧
  (∀ k : Fin P.p, k.val < jLim → nd.raw k ≠ 1#8 →
    f64IsFinite (cj.getD k.val 0#64) = true ∧
    ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → z ≠ 0 →
      (pwq1HasMinEff flags = true → dmin ≤ z.abs) →
      P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cj.getD k.val 0#64)) ∧
  (∀ k : Fin P.p, k.val < jLim → nd.raw k = 0#8 →
    f64IsFinite (dhp.getD k.val 0#64) = true ∧
    0 ≤ f64ValRat (dhp.getD k.val 0#64) ∧
    f64ValRat (cj.getD k.val 0#64) - lam0 k - mu ≤ f64ValRat (dhp.getD k.val 0#64)) ∧
  f64ValRat fixLam0 ≤ finSum (fun k : Fin P.p =>
    if k.val < jLim then (if nd.raw k = 2#8 then lam0 k else 0) else 0) ∧
  (if pwq1HasCompDist flags then
     finSum (fun k : Fin P.p =>
       if k.val < jLim then (if nd.raw k = 2#8 then f64ValRat (cj.getD k.val 0#64) else 0)
       else 0) ≤ f64ValRat conjHi ∧
     ∀ c : Nat, c < nComps →
       f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64) ∧
       ∀ k : Fin P.p, k.val < jLim → compId k = c → nd.raw k = 0#8 →
         f64ValRat (dhp.getD k.val 0#64) ≤ f64ValRat (clg.getD c 0#64)
   else
     finSum (fun k : Fin P.p =>
       if k.val < jLim then
         (if nd.raw k = 1#8 then 0
          else if nd.raw k = 2#8 then f64ValRat (cj.getD k.val 0#64)
          else if nd.raw k = 0#8 then f64ValRat (dhp.getD k.val 0#64)
          else max 0 (f64ValRat (cj.getD k.val 0#64) - lam0 k - mu))
       else 0) ≤ f64ValRat conjHi) ∧
  (nd.mm ≠ 0#64 → ∀ g : Fin 64,
    (mcnt.getD g.val 0#64).toNat =
      finCount (fun k : Fin P.p =>
        decide (k.val < jLim) && (nd.raw k == BitVec.ofNat 8 (3 + g.val))) ∧
    (0 < (mcnt.getD g.val 0#64).toNat →
      f64IsFinite (mmax.getD g.val 0#64) = true ∧
      ∀ k : Fin P.p, k.val < jLim → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
        f64ValRat (cj.getD k.val 0#64) - lam0 k ≤ f64ValRat (mmax.getD g.val 0#64)))

end

public section

/-! ## 1. Shared Struct & Heap O(1) Combinators -/

theorem pwq_list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi

theorem pwqStWords_eq (s : BwenPwqStateStruct) : s.toWords = pwqStWords s := rfl
theorem pwqStWords_len (s : BwenPwqStateStruct) : (pwqStWords s).length = 38 := rfl

theorem pwqSt_split_tmp (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
        (array64 stPtr (pwqStHead5 st) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st))) := by
  unfold BwenPwqStateMem BwenPwqStateStruct.toWords BwenPwqOutStruct.toWords
  simp only [List.cons_append, List.nil_append]
  change array64 stPtr (pwqStHead5 st ++ ([st.cert.tmp_lo, st.cert.tmp_hi] ++ pwqStTail31 st)) = _
  rw [array64_append, array64_append]
  have h5 : (pwqStHead5 st).length = 5 := rfl
  have h2 : ([st.cert.tmp_lo, st.cert.tmp_hi] : List (BitVec 64)).length = 2 := rfl
  rw [h5, h2]
  have ha1 : stPtr + BitVec.ofNat 64 (8 * 5) = stPtr + 40#64 := rfl
  have ha2 : stPtr + 40#64 + BitVec.ofNat 64 (8 * 2) = stPtr + 56#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  have hc2 : array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] =
      (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
      (cell64 (stPtr + 40#64 + 8#64) st.cert.tmp_hi ⋆ emp)) = _
    rw [sep_emp, show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
  rw [hc2]; simp only [sep_assoc]
  rw [pwq_sep_lc (array64 stPtr (pwqStHead5 st)), pwq_sep_lc (array64 stPtr (pwqStHead5 st))]

theorem pwqSt_join_tmp (stPtr : BitVec 64) (st : BwenPwqStateStruct) (lo' hi' : BitVec 64) :
    (cell64 (stPtr + 40#64) lo' ⋆ cell64 (stPtr + 48#64) hi' ⋆
      (array64 stPtr (pwqStHead5 st) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st))) =
    BwenPwqStateMem stPtr { st with cert := { st.cert with tmp_lo := lo', tmp_hi := hi' } } :=
  (pwqSt_split_tmp stPtr { st with cert := { st.cert with tmp_lo := lo', tmp_hi := hi' } }).symm

theorem wp_prob_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {Rest : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m)
    (ha : a.val = probPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 13)
    (hv : ps.toWords[i]'(pwq_list_lt 13 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold PwqProbMem BwenPwqProbMem at hm; simp only [sep_assoc] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (pwq_list_lt 13 rfl hi) hm, hk⟩

theorem wp_st_ld_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenPwqStateStruct} {Rest : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (BwenPwqStateMem stPtr st ⋆ Rest) m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 38)
    (hv : (pwqStWords st)[i]'(pwq_list_lt 38 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m := by
  unfold BwenPwqStateMem at hm; rw [pwqStWords_eq] at hm
  exact ⟨v, hv ▸ ha ▸ loadVal_array64 (pwq_list_lt 38 rfl hi) hm, hk⟩

theorem wp_st_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenPwqStateStruct} {Rest : Mem 64 → Prop}
    (i : Nat) (v : BitVec 64) {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (BwenPwqStateMem stPtr st ⋆ Rest) m)
    (ha : a.val = stPtr + BitVec.ofNat 64 (8 * i)) (hi : i < 38)
    (hv : (pwqStWords st)[i]'(pwq_list_lt 38 rfl hi) = v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load f64 a k) m := by
  unfold BwenPwqStateMem at hm; rw [pwqStWords_eq] at hm
  exact ⟨v, hv ▸ ha ▸ pwq_loadVal_f64_array64 (pwq_list_lt 38 rfl hi) hm, hk⟩

theorem pwqSt_st_i64 {stPtr : BitVec 64} {st : BwenPwqStateStruct}
    {Rest : Mem 64 → Prop} {m : Mem 64} (i : Nat) (v : BitVec 64)
    (hm : (BwenPwqStateMem stPtr st ⋆ Rest) m) (hi : i < 38)
    (st' : BwenPwqStateStruct) (heq : (pwqStWords st).set i v = pwqStWords st') :
    storeOk m i64 (stPtr + BitVec.ofNat 64 (8 * i)) ∧
      (BwenPwqStateMem stPtr st' ⋆ Rest) (storeMem m i64 (stPtr + BitVec.ofNat 64 (8 * i)) v) := by
  unfold BwenPwqStateMem at hm ⊢; rw [pwqStWords_eq] at hm ⊢
  have hs := store_array64 (i := i) v (pwq_list_lt 38 rfl hi) hm
  exact ⟨hs.1, heq ▸ hs.2⟩

theorem pwqSt_st_f64 {stPtr : BitVec 64} {st : BwenPwqStateStruct}
    {Rest : Mem 64 → Prop} {m : Mem 64} (i : Nat) (v : BitVec 64)
    (hm : (BwenPwqStateMem stPtr st ⋆ Rest) m) (hi : i < 38)
    (st' : BwenPwqStateStruct) (heq : (pwqStWords st).set i v = pwqStWords st') :
    storeOk m f64 (stPtr + BitVec.ofNat 64 (8 * i)) ∧
      (BwenPwqStateMem stPtr st' ⋆ Rest) (storeMem m f64 (stPtr + BitVec.ofNat 64 (8 * i)) v) := by
  unfold BwenPwqStateMem at hm ⊢; rw [pwqStWords_eq] at hm ⊢
  have hs := pwq_store_f64_array64 (i := i) v (pwq_list_lt 38 rfl hi) hm
  exact ⟨hs.1, heq ▸ hs.2⟩

theorem pwqProb_pull_x {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rx, (array64 ps.pX pb.xWs ⋆ Rx) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm; exact ⟨_, hm⟩
theorem pwqProb_pull_y {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Ry, (array64 ps.pY pb.yWs ⋆ Ry) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pX pb.xWs), pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm
  exact ⟨_, hm⟩
theorem pwqProb_pull_wPos {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rw, (array64 ps.pWPos pb.wPosWs ⋆ Rw) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pY pb.yWs), pwq_sep_lc (array64 ps.pX pb.xWs),
    pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm; exact ⟨_, hm⟩
theorem pwqProb_pull_wNeg {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rw, (array64 ps.pWNeg pb.wNegWs ⋆ Rw) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pWPos pb.wPosWs), pwq_sep_lc (array64 ps.pY pb.yWs),
    pwq_sep_lc (array64 ps.pX pb.xWs), pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm; exact ⟨_, hm⟩
theorem pwqProb_pull_dLo {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rd, (array64 ps.pDLo pb.dLoWs ⋆ Rd) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pWNeg pb.wNegWs), pwq_sep_lc (array64 ps.pWPos pb.wPosWs),
    pwq_sep_lc (array64 ps.pY pb.yWs), pwq_sep_lc (array64 ps.pX pb.xWs),
    pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm; exact ⟨_, hm⟩
theorem pwqProb_pull_dHi {probPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (PwqProbMem probPtr ps pb ⋆ Rest) m) :
    ∃ Rd, (array64 ps.pDHi pb.dHiWs ⋆ Rd) m := by
  unfold PwqProbMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 ps.pDLo pb.dLoWs), pwq_sep_lc (array64 ps.pWNeg pb.wNegWs),
    pwq_sep_lc (array64 ps.pWPos pb.wPosWs), pwq_sep_lc (array64 ps.pY pb.yWs),
    pwq_sep_lc (array64 ps.pX pb.xWs), pwq_sep_lc (BwenPwqProbMem probPtr ps)] at hm; exact ⟨_, hm⟩
theorem pwqState_pull_st {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ Rest, (BwenPwqStateMem stPtr st ⋆ Rest) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩
theorem pwqState_pull_poolPHi {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ R1, (array64 st.pPoolPHi sb.poolPHiWs ⋆ R1) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (BwenPwqStateMem stPtr st), pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm
  exact ⟨_, hm⟩
theorem pwqState_pull_poolBeta {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ R1, (array64 st.pPoolBeta sb.poolBetaWs ⋆ R1) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array64 st.pPoolPHi sb.poolPHiWs), pwq_sep_lc (BwenPwqStateMem stPtr st),
    pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm; exact ⟨_, hm⟩
theorem pwqState_pull_stackAssign {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ R1, (array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ R1) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array (t := i8) st.pColNormOk sb.colNormOkBs),
    pwq_sep_lc (array64 st.pColNormHi sb.colNormHiWs), pwq_sep_lc (array64 st.pWork2n sb.w2nWs),
    pwq_sep_lc (array64 st.pPoolBeta sb.poolBetaWs), pwq_sep_lc (array64 st.pPoolPHi sb.poolPHiWs),
    pwq_sep_lc (BwenPwqStateMem stPtr st), pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm
  exact ⟨_, hm⟩
theorem pwqState_pull_stackMm {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st : BwenPwqStateStruct} {sb : PwqBufs}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m) :
    ∃ R1, (array64 st.pStackMm sb.stackMmWs ⋆ R1) m := by
  unfold PwqStateMem at hm; simp only [sep_assoc] at hm
  rw [pwq_sep_lc (array (t := i8) st.pStackAssign sb.stackAssignBs),
    pwq_sep_lc (array (t := i8) st.pColNormOk sb.colNormOkBs),
    pwq_sep_lc (array64 st.pColNormHi sb.colNormHiWs), pwq_sep_lc (array64 st.pWork2n sb.w2nWs),
    pwq_sep_lc (array64 st.pPoolBeta sb.poolBetaWs), pwq_sep_lc (array64 st.pPoolPHi sb.poolPHiWs),
    pwq_sep_lc (BwenPwqStateMem stPtr st), pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm
  exact ⟨_, hm⟩

theorem pwqState_st_err_full {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {probPtr stPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {st : BwenPwqStateStruct} {sb : PwqBufs} {R : Mem 64 → Prop} (errC : BitVec 64)
    (hm : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st sb ⋆ R) m)
    (hQ : ∀ m', (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr { st with cert := { st.cert with err_code := errC } } sb ⋆ R) m' →
        Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hm1 : (BwenPwqStateMem stPtr st ⋆
      (PwqProbMem probPtr ps pb ⋆
        (array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
         array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
         array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
         array (t := i8) st.pStackAssign sb.stackAssignBs ⋆ array64 st.pStackMm sb.stackMmWs ⋆
         array64 st.pClG sb.clGWs ⋆ array64 st.pMpMax sb.mpMaxWs ⋆ array64 st.pMpCnt sb.mpCntWs ⋆
         array64 st.pCjBuf sb.cjWs ⋆ array64 st.pDhpBuf sb.dhpWs ⋆
         array64 st.pTmpBeta sb.tmpBetaWs ⋆ R))) m := by
    unfold PwqStateMem at hm; simp only [sep_assoc] at hm ⊢
    rw [pwq_sep_lc (PwqProbMem probPtr ps pb)] at hm; exact hm
  have hs := pwqSt_st_i64 4 errC hm1 (by decide)
    { st with cert := { st.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  refine head_wp_ret rfl (hQ m' ?_)
  unfold PwqStateMem; simp only [sep_assoc] at hm' ⊢
  rw [pwq_sep_lc (BwenPwqStateMem stPtr _)] at hm'; exact hm'

/-! ## 2. `EvMem` Positional Combinators & `pwq1_eval_dual_top` Sub-AST Slices -/

theorem sep_ev1 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]
theorem sep_ev2 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc A B]
theorem sep_ev3 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc B C, pwq_sep_lc A C]
theorem sep_ev4 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc C D, pwq_sep_lc B D, pwq_sep_lc A D]
theorem sep_ev5 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]; rw [pwq_sep_lc D E, pwq_sep_lc C E, pwq_sep_lc B E, pwq_sep_lc A E]
theorem sep_ev6 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (F ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc E F, pwq_sep_lc D F, pwq_sep_lc C F, pwq_sep_lc B F, pwq_sep_lc A F]
theorem sep_ev7 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ H ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc F G, pwq_sep_lc E G, pwq_sep_lc D G, pwq_sep_lc C G, pwq_sep_lc B G,
    pwq_sep_lc A G]
theorem sep_ev8 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ I ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc G H, pwq_sep_lc F H, pwq_sep_lc E H, pwq_sep_lc D H, pwq_sep_lc C H,
    pwq_sep_lc B H, pwq_sep_lc A H]
theorem sep_ev9 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (I ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J ⋆ K)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc H I, pwq_sep_lc G I, pwq_sep_lc F I, pwq_sep_lc E I, pwq_sep_lc D I,
    pwq_sep_lc C I, pwq_sep_lc B I, pwq_sep_lc A I]
theorem sep_ev10 {A B C D E F G H I J K : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m ↔
      (J ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ K)) m := by
  simp only [sep_assoc]
  rw [pwq_sep_lc I J, pwq_sep_lc H J, pwq_sep_lc G J, pwq_sep_lc F J, pwq_sep_lc E J,
    pwq_sep_lc D J, pwq_sep_lc C J, pwq_sep_lc B J, pwq_sep_lc A J]

theorem ev_pull_rest {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct}
    {topR cnOk : List (BitVec 8)} {cnHi clg mmax mcnt cj dhp : List (BitVec 64)}
    {Rest Q : Mem 64 → Prop} {m : Mem 64}
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hro : ∀ mR, Rest mR → ∃ Rx, (Q ⋆ Rx) mR) : ∃ Rx, (Q ⋆ Rx) m :=
  pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆ BwenPwqStateMem stPtr st ⋆
    array (t := i8) topPtr topR ⋆ array64 st0.pColNormHi cnHi ⋆
      array (t := i8) st0.pColNormOk cnOk ⋆
    array64 st0.pClG clg ⋆ array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
    array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp) hm hro

theorem ev_st_err {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {probPtr stPtr topPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {st0 st : BwenPwqStateStruct} {topR cnOk : List (BitVec 8)}
    {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {Rest : Mem 64 → Prop} (errC : BitVec 64)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hQ : ∀ m', EvMem probPtr stPtr topPtr ps pb st0
      { st with cert := { st.cert with err_code := errC } }
      topR cnOk cnHi clg mmax mcnt cj dhp Rest m' → Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  have hm2 := sep_ev2.mp hm
  have hs := pwqSt_st_i64 4 errC hm2 (by decide)
    { st with cert := { st.cert with err_code := errC } } rfl
  refine head_wp_store (val := errC) (addr := stPtr + 32#64) rfl rfl hs fun m' hm' => ?_
  exact head_wp_ret rfl (hQ m' (sep_ev2.mpr hm'))

theorem ev_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {P : UnifiedProb} {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {st0 st : BwenPwqStateStruct}
    {topR cnOk : List (BitVec 8)} {cnHi clg mmax mcnt cj dhp : List (BitVec 64)}
    {Rest : Mem 64 → Prop} (errC : BitVec 64)
    (hPt : PwqPtEq st st0) (hPl : st.poolLen = st0.poolLen) (hSp : st.sp = st0.sp)
    (hPos : st.curPos = st0.curPos) (hLv : st.leavesChecked = st0.leavesChecked)
    (hMin : st.minDLo = st0.minDLo)
    (h1 : cnHi.length = P.p) (h2 : cnOk.length = bwenAlign8 P.p) (h3 : clg.length = P.p)
    (h4 : mmax.length = 64) (h5 : mcnt.length = 64) (h6 : cj.length = P.p) (h7 : dhp.length = P.p)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q) :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm errC) (.var a.1) (.ret (.imm false, ()))) m :=
  ev_st_err errC hm fun m' hm' =>
    hErr { st with cert := { st.cert with err_code := errC } } cnOk cnHi clg mmax mcnt cj dhp m'
      hPt hPl hSp hPos hLv hMin h1 h2 h3 h4 h5 h6 h7 hm'

end

@[expose] public section

c0_subexpr_slice! evInitSlice from pwq1_eval_dual_top_body at [] cut
  [kColLoop at [to_loop 3]]

c0_subexpr_slice! evColSlice from pwq1_eval_dual_top_body at [to_loop 3] cut
  [kPostCol at [body 0, to_jnz 1, jnzF],
   kAstBody at [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
                to_group 1, body 0, after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
                after_call "pwq1_coord_conj_hi", to_group 1, body 0, to_jnz 1, jnzT]]

c0_subexpr_slice! evColAstSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1, body 0, after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
   after_call "pwq1_coord_conj_hi", to_group 1, body 0, to_jnz 1, jnzT] cut
  [kMp at [to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT],
   kUnd at [to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF]]

c0_subexpr_slice! evColAstMpSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1, body 0, after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
   after_call "pwq1_coord_conj_hi", to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT] cut []

c0_subexpr_slice! evColAstUndSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1, body 0, after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
   after_call "pwq1_coord_conj_hi", to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF] cut []

c0_subexpr_slice! evPostColSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzF] cut
  [kMpLoop at [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]]

c0_subexpr_slice! evMpSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0] cut
  [kFinal at [body 0],
   kAct at [entry, to_jnz 1, jnzT, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT]]

c0_subexpr_slice! evMpActiveSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0,
   entry, to_jnz 1, jnzT, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT] cut []

c0_subexpr_slice! evFinalSlice from pwq1_eval_dual_top_body at
  [to_loop 3, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, body 0] cut []

end

public section

theorem ev_decomp (probPtr lam0Ptr compPtr muB thPtr stPtr : BitVec 64) :
    pwq1_eval_dual_top_body Val Cont (probPtr, lam0Ptr, compPtr, muB, thPtr, stPtr, ()) =
      evInitSlice probPtr muB thPtr stPtr (fun n p K top mm compD dmin =>
        evColSlice probPtr thPtr stPtr n p top dmin
          (fun k1 fixLam0 conjHi =>
            evPostColSlice muB stPtr K compD k1 conjHi (fun conjHi2 =>
              evMpSlice mm conjHi2
                (fun conjHi3 bonusLo => evFinalSlice stPtr fixLam0 conjHi3 bonusLo)
                (fun chB bnB gBV Js => evMpActiveSlice muB stPtr compD chB bnB gBV Js)))
          (fun k1 fixLam0 conjHi j ast Js cj =>
            evColAstSlice lam0Ptr stPtr k1 fixLam0 conjHi j ast Js cj
              (fun Js2 => evColAstMpSlice lam0Ptr muB stPtr compD conjHi j ast cj Js2)
              (fun Js2 => evColAstUndSlice lam0Ptr compPtr muB stPtr compD conjHi j cj Js2))) :=
  rfl

private theorem ev_sub_add_le {cj l mu lm dh : Rat} (hlm : lm ≤ l + mu) (hdh : cj - lm ≤ dh) :
    cj - l - mu ≤ dh := by
  have h1 : cj - (l + mu) ≤ cj - lm := pwq_r_sub_le Rat.le_refl hlm
  have heq : cj - (l + mu) = cj - l - mu := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
  rw [heq] at h1; exact pwq_r_tr h1 hdh

private theorem ev_mp_pos_count {p j : Nat} {nd : PwqNode p} {g : Fin 64} {k : Fin p}
    (hklt : k.val < j) (hkg : nd.raw k = BitVec.ofNat 8 (3 + g.val)) :
    0 < finCount (fun k' : Fin p =>
      decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) :=
  Classical.byContradiction fun h0 => by
    have hz : finCount (fun k' : Fin p =>
        decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = 0 :=
      Nat.eq_zero_of_not_pos h0
    have hrat : (0 : Rat) = finSum (fun k' : Fin p =>
        if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
        then (1 : Rat) else 0) := by rw [← finCount_cast_rat, hz]; rfl
    have hge1 : (1 : Rat) ≤ finSum (fun k' : Fin p =>
        if (decide (k'.val < j) && (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
        then (1 : Rat) else 0) :=
      calc (1 : Rat) = finSum (fun k' : Fin p => if k' = k then (1 : Rat) else 0) :=
            (finSum_ite_eq k (1 : Rat)).symm
        _ ≤ _ := finSum_le fun k' => by
          by_cases hkk : k' = k
          · subst hkk; simp [hklt, hkg]
          · simp only [hkk, ↓reduceIte]
            by_cases hb : (decide (k'.val < j) &&
                (nd.raw k' == BitVec.ofNat 8 (3 + g.val))) = true
            · rw [ite_eq_left hb]; exact pwq_d_true rfl
            · rw [ite_eq_right hb]; exact Rat.le_refl
    rw [← hrat] at hge1; exact absurd hge1 (by decide)

/-! ## 3. Phase 3 (`ev_post_col_wp`), Phase 2 (`ev_col_ast_wp`), & Phase 1 (`ev_col_loop_wp`) -/

theorem ev_post_col_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr stPtr topPtr muB k1 conjHi0 : BitVec 64} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat} {nd : PwqNode P.p}
    {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {topR cnOk : List (BitVec 8)}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64}
    {kMpLoop : Val f64 → Expr Val Cont [.bool]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj.length = P.p)
    (hL7 : dhp.length = P.p)
    (hValid : PwqValidProb P ch lam0 st0.flags st0.nComps.toNat compId)
    (hKLe : st0.cardK.toNat ≤ P.p) (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hMuF : f64IsFinite muB = true) (hMuNN : 0 ≤ f64ValRat muB)
    (hk1Eq : k1.toNat = finCount (fun k : Fin P.p => nd.raw k == 2#8))
    (hClOk : pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
      f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64))
    (hBase : Rat) (hCh0 : hBase ≤ f64ValRat conjHi0)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj dhp Rest m)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hkMpLoop : ∀ conjHi2 : BitVec 64,
      finCount (fun k : Fin P.p => nd.raw k == 2#8) ≤ st0.cardK.toNat →
      (f64IsFinite conjHi2 = true →
        ((st0.cardK.toNat - finCount (fun k : Fin P.p => nd.raw k == 2#8) : Nat) : Rat) *
            f64ValRat muB + hBase +
          (if pwq1HasCompDist st0.flags then
            finSum (fun c : Fin st0.nComps.toNat => f64ValRat (clg.getD c.val 0#64)) else 0) ≤
          f64ValRat conjHi2) →
      wp Γ Q X (kMpLoop conjHi2) m) :
    wp Γ Q X (evPostColSlice muB stPtr st0.cardK compDB k1 conjHi0 kMpLoop) m := by
  unfold evPostColSlice
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    ev_err_ret 8#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm hErr)
    (fun hk1NotGt => ?_)
  have hk1LeK : k1.toNat ≤ st0.cardK.toNat := Nat.le_of_not_lt (pwq_ult_false_not_lt hk1NotGt)
  have hk1LeK' : finCount (fun k : Fin P.p => nd.raw k == 2#8) ≤ st0.cardK.toNat := hk1Eq ▸ hk1LeK
  refine pwq_wp_group_t (ts := [f64]) fun Jmu hJmu => ?_
  have hAfterMu : ∀ conjHi1 : BitVec 64,
      (f64IsFinite conjHi1 = true →
        ((st0.cardK.toNat - finCount (fun k : Fin P.p => nd.raw k == 2#8) : Nat) : Rat) *
            f64ValRat muB + hBase ≤ f64ValRat conjHi1) →
      Jmu (conjHi1, ()) m := fun conjHi1 hCh1 => hJmu (conjHi1, ()) m (by
    refine pwq_wp_group_t (ts := [f64]) fun Jcl hJcl => ?_
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
      have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
      have hncLe : st0.nComps.toNat ≤ P.p := hVcd.2.1
      refine wp_loop_inv (ts := [f64, i64])
        (fun (chC, cBV, ()) mC => mC = m ∧ cBV.toNat ≤ st0.nComps.toNat ∧
          (f64IsFinite chC = true →
            ((st0.cardK.toNat - finCount (fun k : Fin P.p => nd.raw k == 2#8) : Nat) : Rat) *
                f64ValRat muB + hBase +
              finSum (fun c : Fin st0.nComps.toNat =>
                if c.val < cBV.toNat then f64ValRat (clg.getD c.val 0#64) else 0) ≤
              f64ValRat chC))
        (fun (_, cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
        (fun Jc hJc => by
          fsteps_straight
          refine hJc (conjHi1, 0#64, ()) m ⟨rfl, Nat.zero_le _, fun hF => ?_⟩
          change _ + finSum (fun c : Fin st0.nComps.toNat => if c.val < 0 then _ else 0) ≤ _
          rw [pwq_finSum_lt_zero, Rat.add_zero]; exact hCh1 hF)
        (fun Jc (chC, cBV, ()) mC ⟨hmC, hcLe, hChC⟩ ihc => ?_)
      subst mC
      fsteps_straight
      refine wp_st_ld_i64 25 st1.nComps (sep_ev2.mp hm) rfl (by decide) rfl ?_
      rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      fsteps_straight
      refine pwq_wp_jnz_split (fun hcUlt => ?_) (fun hcNot => ?_)
      · have hcLt : cBV.toNat < st0.nComps.toNat := pwq_ult_true_lt hcUlt
        have hcLtP : cBV.toNat < P.p := Nat.lt_of_lt_of_le hcLt hncLe
        have hc1 : (cBV + 1#64).toNat = cBV.toNat + 1 :=
          pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcLtP 1)
            (Nat.le_trans (Nat.add_le_add_right hValid.2.2.1 1) (by decide)))
        refine pwq_wp_group_t (ts := [f64]) fun Jcs hJcs => ?_
        have hStepC : ∀ chN : BitVec 64,
            (f64IsFinite chN = true →
              ((st0.cardK.toNat - finCount (fun k : Fin P.p => nd.raw k == 2#8) : Nat) : Rat) *
                  f64ValRat muB + hBase +
                finSum (fun c : Fin st0.nComps.toNat =>
                  if c.val < cBV.toNat + 1 then f64ValRat (clg.getD c.val 0#64) else 0) ≤
                f64ValRat chN) →
            Jcs (chN, ()) m := fun chN hOk => hJcs (chN, ()) m (by
          fsteps_straight
          exact ihc (chN, cBV + 1#64, ()) m
            (by dsimp only; rw [hc1]; exact pwq_n_sub_succ_lt hcLt) ⟨rfl, hc1 ▸ hcLt, hc1 ▸ hOk⟩)
        fsteps_straight
        refine wp_st_ld_i64 14 st1.pClG (sep_ev2.mp hm) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.2.1]
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hL3.symm ▸ hcLtP) (sep_ev6.mp hm)) ?_
        let clB := clg[cBV.toNat]'(hL3.symm ▸ hcLtP)
        have hclEq : clB = clg.getD cBV.toNat 0#64 :=
          getElem_eq_getD clg 0#64 (hL3.symm ▸ hcLtP) rfl
        have ⟨hclF, hclNN⟩ := hClOk hcd cBV.toNat hcLt
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun hNotGt0 => ?_)
        · fsteps_straight
          refine wp_st_ld_i64 14 st1.pClG (sep_ev2.mp hm) rfl (by decide) rfl ?_
          rw [hPt1.2.2.2.2.2.2.2.1]
          fsteps_straight
          refine head_wp_load rfl (pwq_loadVal_f64_bv (hL3.symm ▸ hcLtP) (sep_ev6.mp hm)) ?_
          refine head_wp_call rfl (hAddHi (chC, clB, ()) m _ X fun chN hAdd => ?_)
          refine hStepC chN fun hChNF => ?_
          obtain ⟨hChCF, _, hAddLe⟩ := hAdd hChNF
          rw [pwq_finSum_lt_step hcLt, ← Rat.add_assoc, ← hclEq]
          exact pwq_r_tr (pwq_r_ar (hChC hChCF)) hAddLe
        · have hcl0 : f64ValRat clB = 0 :=
            Rat.le_antisymm (pwq_f64_gt_zero_false_le (hclEq ▸ hclF) hNotGt0) (hclEq ▸ hclNN)
          refine hStepC chC fun hChCF => ?_
          rw [pwq_finSum_lt_step hcLt, ← hclEq, hcl0, Rat.add_zero]; exact hChC hChCF
      · have hcDone : cBV.toNat = st0.nComps.toNat :=
          Nat.le_antisymm hcLe (Nat.le_of_not_lt (pwq_ult_false_not_lt hcNot))
        rw [hcDone, pwq_finSum_lt_full] at hChC
        exact hJcl (chC, ()) m (hkMpLoop chC hk1LeK' fun hF => by
          rw [ite_eq_left hcd]; exact hChC hF)
    · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
      exact hJcl (conjHi1, ()) m (hkMpLoop conjHi1 hk1LeK' fun hF => by
        rw [hcd]; simp only [Bool.false_eq_true, ↓reduceIte, Rat.add_zero]; exact hCh1 hF))
  fsteps_straight
  refine pwq_wp_jnz_split (fun hKGt => ?_) (fun hKLe1 => ?_)
  · fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun hMuNotGt0 => ?_)
    · fsteps_straight
      have hSubToNat : (st0.cardK - k1).toNat = st0.cardK.toNat - k1.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hk1LeK)
      have hSubLt53 : (st0.cardK - k1).toNat < 2 ^ 53 := by
        rw [hSubToNat]; exact Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hKLe hValid.2.2.1)) (by decide)
      have hFlt := uitofp64_exact_lt_2_53 (st0.cardK - k1).toNat hSubLt53
      refine head_wp_call rfl (hMulHi (f64OfInt ((st0.cardK - k1).toNat : Int), muB, ()) m _ X
        fun mulR hMul => ?_)
      refine head_wp_call rfl (hAddHi (conjHi0, mulR, ()) m _ X fun ch1 hAdd => ?_)
      refine hAfterMu ch1 fun hCh1F => ?_
      obtain ⟨_, hMulF, hAddLe⟩ := hAdd hCh1F
      have hMulLe := (hMul hMulF).2.2
      rw [hFlt.2, hSubToNat, hk1Eq] at hMulLe
      rw [Rat.add_comm]
      exact pwq_r_tr (pwq_r_add_le hCh0 hMulLe) hAddLe
    · have hMu0 : f64ValRat muB = 0 :=
        Rat.le_antisymm (pwq_f64_gt_zero_false_le hMuF hMuNotGt0) hMuNN
      refine hAfterMu conjHi0 fun _ => ?_
      rw [hMu0, Rat.mul_zero, Rat.zero_add]; exact hCh0
  · have hEqK : st0.cardK.toNat = k1.toNat :=
      Nat.le_antisymm (Nat.le_of_not_lt (pwq_ult_false_not_lt hKLe1)) hk1LeK
    refine hAfterMu conjHi0 fun _ => ?_
    rw [← hk1Eq, hEqK, Nat.sub_self]; simp [Rat.zero_mul, Rat.zero_add, hCh0]

/-! ## 4. Phase 2 (`ev_col_ast_mp_wp`, `ev_col_ast_und_wp`, `ev_col_ast_wp`, `ev_col_loop_wp`) -/

private theorem evScanInv_congr_cj_dhp {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {dmin : Rat} {compId : Fin P.p → Nat} {nd : PwqNode P.p} {θ : RVec P.n}
    {mu : Rat} {jLim : Nat} {k1 fl ch : BitVec 64}
    {clg mmax mcnt cj1 cj2 dhp1 dhp2 : List (BitVec 64)}
    (hcj : ∀ k : Fin P.p, k.val < jLim → cj2.getD k.val 0#64 = cj1.getD k.val 0#64)
    (hdhp : ∀ k : Fin P.p, k.val < jLim → dhp2.getD k.val 0#64 = dhp1.getD k.val 0#64)
    (h : EvScanInv P lam0 flags nComps dmin compId nd θ mu jLim k1 fl ch clg mmax mcnt cj1 dhp1) :
    EvScanInv P lam0 flags nComps dmin compId nd θ mu jLim k1 fl ch clg mmax mcnt cj2 dhp2 := by
  rcases h with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
  refine ⟨ha, hb, hc,
    fun k hk hne => by rw [hcj k hk]; exact hd k hk hne,
    fun k hk h0 => by rw [hdhp k hk, hcj k hk]; exact he k hk h0, hf, ?_,
    fun hmm g => ⟨(hh hmm g).1, fun hpos =>
      ⟨((hh hmm g).2 hpos).1, fun k hk hkg => by
        rw [hcj k hk]; exact ((hh hmm g).2 hpos).2 k hk hkg⟩⟩⟩
  by_cases hcd : pwq1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hg ⊢
    refine ⟨?_, fun c hc => ⟨(hg.2 c hc).1, (hg.2 c hc).2.1, fun k hk hck h0 => by
      rw [hdhp k hk]; exact (hg.2 c hc).2.2 k hk hck h0⟩⟩
    rw [finSum_congr (g := fun k : Fin P.p =>
      if k.val < jLim then (if nd.raw k = 2#8 then f64ValRat (cj1.getD k.val 0#64) else 0) else 0)
      (fun k => by
        by_cases hlt : k.val < jLim
        · simp only [hlt, ↓reduceIte, hcj k hlt]
        · simp only [hlt, ↓reduceIte])]
    exact hg.1
  · rw [ite_eq_right hcd] at hg ⊢
    rw [finSum_congr (g := fun k : Fin P.p =>
      if k.val < jLim then
        (if nd.raw k = 1#8 then 0
         else if nd.raw k = 2#8 then f64ValRat (cj1.getD k.val 0#64)
         else if nd.raw k = 0#8 then f64ValRat (dhp1.getD k.val 0#64)
         else max 0 (f64ValRat (cj1.getD k.val 0#64) - lam0 k - mu))
      else 0)
      (fun k => by
        by_cases hlt : k.val < jLim
        · simp only [hlt, ↓reduceIte, hcj k hlt, hdhp k hlt]
        · simp only [hlt, ↓reduceIte])]
    exact hg

private theorem evScanInv_skip_fixed0 {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps : Nat} {dmin : Rat} {compId : Fin P.p → Nat} {nd : PwqNode P.p} {θ : RVec P.n}
    {mu : Rat} {j : Nat} (hjLt : j < P.p) {k1 fl ch : BitVec 64}
    {clg mmax mcnt cj dhp : List (BitVec 64)}
    (h1 : nd.raw ⟨j, hjLt⟩ = 1#8)
    (h : EvScanInv P lam0 flags nComps dmin compId nd θ mu j k1 fl ch clg mmax mcnt cj dhp) :
    EvScanInv P lam0 flags nComps dmin compId nd θ mu (j + 1) k1 fl ch clg mmax mcnt cj dhp := by
  let jF : Fin P.p := ⟨j, hjLt⟩
  have hne2 : nd.raw jF ≠ 2#8 := by rw [h1]; decide
  rcases h with ⟨ha, hb, hc, hd, he, hf, hg, hh⟩
  refine ⟨by rw [ha, pwq_finCount_lt_step hjLt, beq_false_of_ne hne2]; simp,
    hb, hc,
    fun k hk hne => by
      by_cases hkj : k.val = j
      · have hkf : k = jF := Fin.ext hkj; subst hkf; exact absurd h1 hne
      · exact hd k (pwq_n_lt_succ_ne hk hkj) hne,
    fun k hk h0 => by
      by_cases hkj : k.val = j
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h1] at h0; cases h0
      · exact he k (pwq_n_lt_succ_ne hk hkj) h0,
    by rw [pwq_finSum_lt_step hjLt, ite_eq_right hne2, Rat.add_zero]; exact hf, ?_,
    fun hmm g => by
      obtain ⟨hc0, hm0⟩ := hh hmm g
      have hneG : (nd.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
        beq_false_of_ne (by rw [h1]; exact (pwq_bv8_3_add_ne g).2.1.symm)
      refine ⟨by rw [hc0, pwq_finCount_lt_step hjLt, hneG]; simp, fun hpos =>
        ⟨(hm0 hpos).1, fun k hk hkg => ?_⟩⟩
      by_cases hkj : k.val = j
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h1] at hkg
        exact False.elim ((pwq_bv8_3_add_ne g).2.1 hkg.symm)
      · exact (hm0 hpos).2 k (pwq_n_lt_succ_ne hk hkj) hkg⟩
  by_cases hcd : pwq1HasCompDist flags = true
  · rw [ite_eq_left hcd] at hg ⊢
    refine ⟨by rw [pwq_finSum_lt_step hjLt, ite_eq_right hne2, Rat.add_zero]; exact hg.1,
      fun c hc => ⟨(hg.2 c hc).1, (hg.2 c hc).2.1, fun k hk hck h0 => ?_⟩⟩
    by_cases hkj : k.val = j
    · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h1] at h0; cases h0
    · exact (hg.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0
  · rw [ite_eq_right hcd] at hg ⊢
    rw [pwq_finSum_lt_step hjLt, h1]; simp only [↓reduceIte, Rat.add_zero]; exact hg

private def PwqProbNoXColMem (probPtr : BitVec 64) (ps : BwenPwqProbStruct) (pb : PwqProbBufs)
    (j n : Nat) : Mem 64 → Prop :=
  BwenPwqProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j * n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j * n + n))) (pb.xWs.drop (j * n + n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs

private theorem ev_col_take_len {xs : List (BitVec 64)} {n p j : Nat}
    (hxL : xs.length = n * p) (hj : j < p) : ((xs.drop (j * n)).take n).length = n := by
  simp only [List.length_take, List.length_drop, hxL]
  exact Nat.min_eq_left (Nat.le_sub_of_add_le'
    ((Nat.succ_mul j n).symm ▸ Nat.mul_comm n p ▸ Nat.mul_le_mul_right n hj))

private theorem pwqProb_col_split {probPtr jBV : BitVec 64} {ps : BwenPwqProbStruct}
    {pb : PwqProbBufs} {n p : Nat} (hxL : pb.xWs.length = n * p) (hjLt : jBV.toNat < p)
    (hnEq : ps.n.toNat = n) (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP) :
    PwqProbMem probPtr ps pb =
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * n)).take n) ⋆
        PwqProbNoXColMem probPtr ps pb jBV.toNat n) := by
  unfold PwqProbMem PwqProbNoXColMem
  rw [pwq_array64_col_split hxL hjLt hnEq hnM hpM]
  simp only [sep_assoc]
  rw [pwq_sep_lc (BwenPwqProbMem probPtr ps)]

private theorem ev_norm_split {probPtr stPtr topPtr jBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {n p : Nat}
    {st0 st : BwenPwqStateStruct} {topR cnOk : List (BitVec 8)}
    {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hxL : pb.xWs.length = n * p) (hjLt : jBV.toNat < p)
    (hnEq : ps.n.toNat = n) (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st topR cnOk cnHi clg mmax mcnt cj dhp Rest m) :
    (cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
      array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * n)).take n) ⋆
      (PwqProbNoXColMem probPtr ps pb jBV.toNat n ⋆
        (array64 stPtr (pwqStHead5 st) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st)) ⋆
        array (t := i8) topPtr topR ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array64 st0.pClG clg ⋆
        array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
        array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp ⋆ Rest)) m := by
  unfold EvMem at hm
  rw [pwqProb_col_split hxL hjLt hnEq hnM hpM, pwqSt_split_tmp] at hm
  simp only [sep_assoc] at hm ⊢
  rw [pwq_sep_lc (PwqProbNoXColMem probPtr ps pb jBV.toNat n) (cell64 (stPtr + 40#64) _),
    pwq_sep_lc (array64 (ps.pX + jBV * ps.n * 8#64) _) (cell64 (stPtr + 40#64) _),
    pwq_sep_lc (PwqProbNoXColMem probPtr ps pb jBV.toNat n) (cell64 (stPtr + 48#64) _),
    pwq_sep_lc (array64 (ps.pX + jBV * ps.n * 8#64) _) (cell64 (stPtr + 48#64) _)] at hm
  exact hm

private theorem ev_norm_rejoin {probPtr stPtr topPtr jBV nLo nHi : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {n p : Nat}
    {st0 st : BwenPwqStateStruct} {topR cnOk : List (BitVec 8)}
    {cnHi clg mmax mcnt cj dhp : List (BitVec 64)} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hxL : pb.xWs.length = n * p) (hjLt : jBV.toNat < p)
    (hnEq : ps.n.toNat = n) (hnM : n ≤ pwq1MaxDim) (hpM : p ≤ pwq1MaxP)
    (hm : (cell64 (stPtr + 40#64) nLo ⋆ cell64 (stPtr + 48#64) nHi ⋆
      array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * n)).take n) ⋆
      (PwqProbNoXColMem probPtr ps pb jBV.toNat n ⋆
        (array64 stPtr (pwqStHead5 st) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st)) ⋆
        array (t := i8) topPtr topR ⋆ array64 st0.pColNormHi cnHi ⋆
        array (t := i8) st0.pColNormOk cnOk ⋆ array64 st0.pClG clg ⋆
        array64 st0.pMpMax mmax ⋆ array64 st0.pMpCnt mcnt ⋆
        array64 st0.pCjBuf cj ⋆ array64 st0.pDhpBuf dhp ⋆ Rest)) m) :
    EvMem probPtr stPtr topPtr ps pb st0
      { st with cert := { st.cert with tmp_lo := nLo, tmp_hi := nHi } }
      topR cnOk cnHi clg mmax mcnt cj dhp Rest m := by
  unfold EvMem
  rw [pwqProb_col_split hxL hjLt hnEq hnM hpM, ← pwqSt_join_tmp stPtr st nLo nHi]
  simp only [sep_assoc] at hm ⊢
  rw [pwq_sep_lc (cell64 (stPtr + 48#64) nHi) (array64 (ps.pX + jBV * ps.n * 8#64) _),
    pwq_sep_lc (cell64 (stPtr + 40#64) nLo) (array64 (ps.pX + jBV * ps.n * 8#64) _),
    pwq_sep_lc (cell64 (stPtr + 48#64) nHi) (PwqProbNoXColMem probPtr ps pb jBV.toNat n),
    pwq_sep_lc (cell64 (stPtr + 40#64) nLo) (PwqProbNoXColMem probPtr ps pb jBV.toNat n)] at hm
  exact hm

private theorem ev_col_ast_mp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr stPtr topPtr muB k1 fixLam0 conjHi jBV cj : BitVec 64}
    {ast : BitVec 8} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws cnHi clg mmax mcnt cj1 dhpWs : List (BitVec 64)}
    {topR cnOk : List (BitVec 8)} {compId : Fin P.p → Nat} {nd : PwqNode P.p} {θ : RVec P.n}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m1 : Mem 64}
    {Jast2 : Cont [f64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj1.length = P.p)
    (hL7 : dhpWs.length = P.p) (hlam0L : lam0Ws.length = P.p)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hjLt : jBV.toNat < P.p)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat compId)
    (hwf : PwqNodeWf st0.flags compId nd)
    (hastEq : ast = nd.raw ⟨jBV.toNat, hjLt⟩) (hGe3 : 3 ≤ ast.toNat)
    (hcj1At : cj1.getD jBV.toNat 0#64 = cj)
    (hC1 : ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k ≠ 1#8 →
      f64IsFinite (cj1.getD k.val 0#64) = true ∧
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → z ≠ 0 →
        (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
        P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cj1.getD k.val 0#64))
    (hScan1 : EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (f64ValRat st0.deltaMin) compId nd θ (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi
      clg mmax mcnt cj1 dhpWs)
    (hm1 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj1 dhpWs Rest m1)
    (hRoLam0 : ∀ mR, Rest mR → ∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR)
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hJast2 : ∀ (chN : BitVec 64) (mmaxN mcntN : List (BitVec 64)) (m' : Mem 64),
      mmaxN.length = 64 → mcntN.length = 64 →
      EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmaxN mcntN cj1 dhpWs Rest m' →
      (f64IsFinite fixLam0 = true → f64IsFinite chN = true →
        EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
          (f64ValRat st0.deltaMin) compId nd θ (f64ValRat muB) (jBV.toNat + 1) k1 fixLam0 chN
          clg mmaxN mcntN cj1 dhpWs) →
      Jast2 (chN, ()) m') :
    wp Γ Q X (evColAstMpSlice lam0Ptr muB stPtr compDB conjHi jBV ast cj (Jast2, ())) m1 := by
  unfold evColAstMpSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hpM := hValid.2.2.1
  rcases hScan1 with ⟨hk1Eq, hFlF, hChF, _, hDSo, hFlLe, hModeSo, hMpSo⟩
  have hgSub : (BitVec.setWidth 64 (BitVec.setWidth 32 ast - 3#32)).toNat = ast.toNat - 3 :=
    pwq_bv8_sub3_toNat hGe3
  fsteps_straight
  refine pwq_wp_jnz_split (fun _ =>
    ev_err_ret 8#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm1 hErr)
    (fun hgNotGe64 => ?_)
  have hgLt : ast.toNat - 3 < 64 := by
    have hnl : ¬((64#64 : BitVec 64).toNat ≤
        (BitVec.setWidth 64 (BitVec.setWidth 32 ast - 3#32)).toNat) :=
      of_decide_eq_false (BitVec.ule_eq_decide ▸ hgNotGe64)
    rw [hgSub] at hnl; exact Nat.lt_of_not_ge hnl
  let gBV : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 ast - 3#32)
  let g0 : Fin 64 := ⟨ast.toNat - 3, hgLt⟩
  have hrawG0 : nd.raw jF = BitVec.ofNat 8 (3 + g0.val) :=
    hastEq ▸ pwq_bv8_of_sub3_eq hGe3 rfl
  have hNe2 : nd.raw jF ≠ 2#8 := hrawG0 ▸ (pwq_bv8_3_add_ne g0).2.2.1
  have hMmNe0 : nd.mm ≠ 0#64 := by
    rcases hwf.1 jF with h0 | h1 | h2 | ⟨_, _, hbit⟩
    · exact False.elim ((pwq_bv8_3_add_ne g0).1 (hrawG0.symm.trans h0))
    · exact False.elim ((pwq_bv8_3_add_ne g0).2.1 (hrawG0.symm.trans h1))
    · exact False.elim ((pwq_bv8_3_add_ne g0).2.2.1 (hrawG0.symm.trans h2))
    · intro hz; rw [hz] at hbit; simp at hbit
  have hgMmaxL : gBV.toNat < mmax.length := hL4.symm ▸ hgSub.symm ▸ hgLt
  have hgMcntL : gBV.toNat < mcnt.length := hL5.symm ▸ hgSub.symm ▸ hgLt
  obtain ⟨Rl1, hRl1⟩ := ev_pull_rest hm1 hRoLam0
  let lam0J := lam0Ws[jBV.toNat]'(hlam0L.symm ▸ hjLt)
  have hlam0JEq : lam0J = lam0Ws.getD jF.val 0#64 :=
    getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hjLt) hRl1) ?_
  refine head_wp_call rfl (hSubHi (cj, lam0J, ()) m1 _ X fun gjHi hGjHi => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hGjFinB => ?_) (fun _ =>
    ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm1 hErr)
  have hGjF : f64IsFinite gjHi = true :=
    (f64IsFinite_iff_expMask gjHi).mpr (bne_iff_ne.mp hGjFinB)
  have hGjGe : f64ValRat cj - lam0 jF ≤ f64ValRat gjHi := by
    have h := (hGjHi hGjF).2.2; rwa [hlam0JEq] at h
  refine pwq_wp_group_t (ts := []) fun JmpUpd hJmpUpd => ?_
  have hAfterMpMax : ∀ (mmax1 : List (BitVec 64)) (m2 : Mem 64),
      mmax1.length = 64 →
      EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax1 mcnt cj1 dhpWs Rest m2 →
      f64IsFinite (mmax1.getD g0.val 0#64) = true →
      f64ValRat cj - lam0 jF ≤ f64ValRat (mmax1.getD g0.val 0#64) →
      (0 < (mcnt.getD g0.val 0#64).toNat →
        f64ValRat (mmax.getD g0.val 0#64) ≤ f64ValRat (mmax1.getD g0.val 0#64)) →
      (∀ g : Fin 64, g ≠ g0 → mmax1.getD g.val 0#64 = mmax.getD g.val 0#64) →
      JmpUpd () m2 := fun mmax1 m2 hmm1L hm2 hM1F hM1Cur hM1Mono hM1Other => hJmpUpd () m2 (by
    fsteps_straight
    refine wp_st_ld_i64 16 st1.pMpCnt (sep_ev2.mp hm2) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    refine wp_st_ld_i64 16 st1.pMpCnt (sep_ev2.mp hm2) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_u64_bv hgMcntL (sep_ev8.mp hm2)) ?_
    let oldCnt := mcnt[gBV.toNat]'hgMcntL
    have hOldCntEq : oldCnt = mcnt.getD g0.val 0#64 := by
      dsimp only [oldCnt]; rw [getElem_eq_getD mcnt 0#64 hgMcntL rfl, hgSub]
    have hCntB : oldCnt.toNat ≤ P.p := by
      rw [hOldCntEq, (hMpSo hMmNe0 g0).1]; exact finCount_le_card _
    have hCntInc : (oldCnt + 1#64).toNat = oldCnt.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hCntB hpM) 1)
        (by decide))
    fsteps_straight
    have hsMc := pwq_store_u64_bv (i := gBV) (oldCnt + 1#64) hgMcntL (sep_ev8.mp hm2)
    refine head_wp_store (val := oldCnt + 1#64) (addr := st0.pMpCnt + gBV * 8#64) rfl rfl hsMc
      fun m3 hm3Raw => ?_
    let mcnt1 := mcnt.set gBV.toNat (oldCnt + 1#64)
    have hmc1L : mcnt1.length = 64 := by simp [mcnt1, hL5]
    have hm3 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax1 mcnt1 cj1
        dhpWs Rest m3 := sep_ev8.mpr hm3Raw
    have hMp1 : nd.mm ≠ 0#64 → ∀ g : Fin 64,
        (mcnt1.getD g.val 0#64).toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (nd.raw k == BitVec.ofNat 8 (3 + g.val))) ∧
        (0 < (mcnt1.getD g.val 0#64).toNat →
          f64IsFinite (mmax1.getD g.val 0#64) = true ∧
          ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
            f64ValRat (cj1.getD k.val 0#64) - lam0 k ≤ f64ValRat (mmax1.getD g.val 0#64)) := by
      intro hmm g
      obtain ⟨hc0, hm0⟩ := hMpSo hmm g
      dsimp only [mcnt1]; rw [list_set_getD_eq mcnt 0#64 gBV.toNat g.val _ hgMcntL, hgSub]
      by_cases hgg : g = g0
      · subst hgg; simp only [g0, ↓reduceIte]
        refine ⟨by rw [hCntInc, hOldCntEq, hc0, pwq_finCount_lt_step hjLt,
          hrawG0]; dsimp only [g0]; simp,
          fun _ => ⟨hM1F, fun k hk hkg => ?_⟩⟩
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hcj1At]; exact hM1Cur
        · have hlt := pwq_n_lt_succ_ne hk hkj
          have hpos0 : 0 < (mcnt.getD g0.val 0#64).toNat := by
            rw [hc0]; exact ev_mp_pos_count hlt hkg
          exact pwq_r_tr ((hm0 hpos0).2 k hlt hkg) (hM1Mono hpos0)
      · have hneV : g.val ≠ ast.toNat - 3 := fun hv => hgg (Fin.ext hv)
        have hneTag : (nd.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
          beq_false_of_ne (fun h => hgg (pwq_bv8_3_add_inj (hrawG0.symm.trans h)).symm)
        simp only [hneV, ↓reduceIte]
        refine ⟨by rw [hc0, pwq_finCount_lt_step hjLt, hneTag]; simp, fun hpos => ?_⟩
        rw [hM1Other g hgg]
        refine ⟨(hm0 hpos).1, fun k hk hkg => ?_⟩
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf
          exact False.elim (hgg (pwq_bv8_3_add_inj (hrawG0.symm.trans hkg)).symm)
        · exact (hm0 hpos).2 k (pwq_n_lt_succ_ne hk hkj) hkg
    refine pwq_wp_group_t (ts := [f64]) fun Jcd hJcd => ?_
    have hDoneCd : ∀ (chN : BitVec 64),
        (f64IsFinite chN = true →
          if pwq1HasCompDist st0.flags then
            finSum (fun k : Fin P.p =>
              if k.val < jBV.toNat + 1 then
                (if nd.raw k = 2#8 then f64ValRat (cj1.getD k.val 0#64) else 0) else 0) ≤
              f64ValRat chN ∧
            ∀ c : Nat, c < st0.nComps.toNat →
              f64IsFinite (clg.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clg.getD c 0#64) ∧
              ∀ k : Fin P.p, k.val < jBV.toNat + 1 → compId k = c → nd.raw k = 0#8 →
                f64ValRat (dhpWs.getD k.val 0#64) ≤ f64ValRat (clg.getD c 0#64)
          else
            finSum (fun k : Fin P.p =>
              if k.val < jBV.toNat + 1 then
                (if nd.raw k = 1#8 then 0 else if nd.raw k =
                    2#8 then f64ValRat (cj1.getD k.val 0#64)
                 else if nd.raw k = 0#8 then f64ValRat (dhpWs.getD k.val 0#64)
                 else max 0 (f64ValRat (cj1.getD k.val 0#64) - lam0 k - f64ValRat muB))
              else 0) ≤ f64ValRat chN) →
        Jcd (chN, ()) m3 := fun chN hModeN => hJcd (chN, ()) m3
      (hJast2 chN mmax1 mcnt1 m3 hmm1L hmc1L hm3 fun _ hChNF =>
        ⟨by rw [hk1Eq, pwq_finCount_lt_step hjLt, beq_false_of_ne hNe2]; simp,
         hFlF, hChNF, hC1,
         fun k hk h0 => by
           by_cases hkj : k.val = jBV.toNat
           · have hkf : k = jF := Fin.ext hkj; subst hkf
             exact False.elim ((pwq_bv8_3_add_ne g0).1 (hrawG0.symm.trans h0))
           · exact hDSo k (pwq_n_lt_succ_ne hk hkj) h0,
         by rw [pwq_finSum_lt_step hjLt, ite_eq_right hNe2, Rat.add_zero]; exact hFlLe,
         hModeN hChNF, hMp1⟩)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
    · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
      refine hDoneCd conjHi fun _ => ?_
      rw [ite_eq_left hcd] at hModeSo ⊢
      refine ⟨by rw [pwq_finSum_lt_step hjLt, ite_eq_right hNe2, Rat.add_zero]; exact hModeSo.1,
        fun c hc => ⟨(hModeSo.2 c hc).1, (hModeSo.2 c hc).2.1, fun k hk hck h0 => ?_⟩⟩
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf
        exact False.elim ((pwq_bv8_3_add_ne g0).1 (hrawG0.symm.trans h0))
      · exact (hModeSo.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0
    · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
      obtain ⟨Rl3, hRl3⟩ := ev_pull_rest hm3 hRoLam0
      fsteps_straight
      refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hjLt) hRl3) ?_
      refine head_wp_call rfl (hAddLo (lam0J, muB, ()) m3 _ X fun lmLo hLmLo => ?_)
      refine head_wp_call rfl (hSubHi (cj, lmLo, ()) m3 _ X fun dh hDh => ?_)
      fsteps_straight
      refine pwq_wp_jnz_split (fun hDhFinB => ?_) (fun _ =>
        ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hmm1L hmc1L hL6 hL7 hm3 hErr)
      have hDhF : f64IsFinite dh = true :=
        (f64IsFinite_iff_expMask dh).mpr (bne_iff_ne.mp hDhFinB)
      obtain ⟨_, hLmF, hDhGe⟩ := hDh hDhF
      have hLmLe : f64ValRat lmLo ≤ lam0 jF + f64ValRat muB := by
        have h := (hLmLo hLmF).2.2; rwa [hlam0JEq] at h
      have hDhBd : f64ValRat cj - lam0 jF - f64ValRat muB ≤ f64ValRat dh :=
        ev_sub_add_le hLmLe hDhGe
      refine pwq_wp_group_t (ts := [f64]) fun Jdh hJdh => ?_
      have hStepStd : ∀ chN : BitVec 64,
          (f64IsFinite chN = true →
            f64ValRat conjHi + max 0 (f64ValRat cj - lam0 jF - f64ValRat muB) ≤ f64ValRat chN) →
          Jdh (chN, ()) m3 := fun chN hChStep => hJdh (chN, ()) m3 (hDoneCd chN fun hChNF => by
        rw [hcd] at hModeSo ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hModeSo ⊢
        rw [pwq_finSum_lt_step hjLt, hrawG0, hcj1At]
        have hne := pwq_bv8_3_add_ne g0
        simp only [hne.1, hne.2.1, hne.2.2.1, ↓reduceIte]
        exact pwq_r_tr (pwq_r_ar hModeSo) (hChStep hChNF))
      fsteps_straight
      refine pwq_wp_jnz_split (fun hDhGt0 => ?_) (fun hDhLe0 => ?_)
      · refine head_wp_call rfl (hAddHi (conjHi, dh, ()) m3 _ X fun chN hChAdd => ?_)
        refine hStepStd chN fun hChNF => ?_
        have hDhPos := Rat.le_of_lt (pwq_f64_gt_zero_of_cmp hDhF hDhGt0)
        have hMaxLe : max 0 (f64ValRat cj - lam0 jF - f64ValRat muB) ≤ f64ValRat dh := by
          change (if (0 : Rat) ≤ _ then _ else 0) ≤ _; split
          · exact hDhBd
          · exact hDhPos
        exact pwq_r_tr (pwq_r_al hMaxLe) (hChAdd hChNF).2.2
      · refine hStepStd conjHi fun _ => ?_
        rw [pwq_r_max0_eq_zero (pwq_r_tr hDhBd (pwq_f64_gt_zero_false_le hDhF hDhLe0)),
          Rat.add_zero]
        exact Rat.le_refl)
  refine pwq_wp_group_unit fun JdoSet hJdoSet => ?_
  have hDoSet : (0 < (mcnt.getD g0.val 0#64).toNat →
      f64ValRat (mmax.getD g0.val 0#64) ≤ f64ValRat gjHi) → JdoSet () m1 := fun hMono =>
    hJdoSet m1 (by
      fsteps_straight
      refine wp_st_ld_i64 15 st1.pMpMax (sep_ev2.mp hm1) rfl (by decide) rfl ?_
      rw [hPt1.2.2.2.2.2.2.2.2.1]
      fsteps_straight
      have hsMm := pwq_store_f64_bv (i := gBV) gjHi hgMmaxL (sep_ev7.mp hm1)
      refine head_wp_store (val := gjHi) (addr := st0.pMpMax + gBV * 8#64) rfl rfl hsMm
        fun m2 hm2Raw => ?_
      let mmax1 := mmax.set gBV.toNat gjHi
      refine hAfterMpMax mmax1 m2 (by simp [mmax1, hL4]) (sep_ev7.mpr hm2Raw)
        (by dsimp only [mmax1]; rw [list_set_getD_eq _ _ _ _ _ hgMmaxL, hgSub]; simp [g0, hGjF])
        (by dsimp only [mmax1]; rw [list_set_getD_eq _ _ _ _ _ hgMmaxL, hgSub]; simp [g0, hGjGe])
        (fun hpos => by
          dsimp only [mmax1]; rw [list_set_getD_eq _ _ _ _ _ hgMmaxL, hgSub]
          simp only [g0, ↓reduceIte]; exact hMono hpos)
        (fun g hne => by
          dsimp only [mmax1]; rw [list_set_getD_eq _ _ _ _ _ hgMmaxL, hgSub]
          have hneV : g.val ≠ ast.toNat - 3 := fun hv => hne (Fin.ext hv)
          simp only [hneV, ↓reduceIte]))
  fsteps_straight
  refine wp_st_ld_i64 16 st1.pMpCnt (sep_ev2.mp hm1) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_u64_bv hgMcntL (sep_ev8.mp hm1)) ?_
  fsteps_straight
  refine pwq_wp_jnz_split (fun hCntEq0 => ?_) (fun hCntNe0 => ?_)
  · refine hDoSet fun hpos => ?_
    have hz : (mcnt.getD g0.val 0#64).toNat = 0 := by
      dsimp only [g0]; rw [← hgSub, ← getElem_eq_getD mcnt 0#64 hgMcntL rfl, beq_iff_eq.mp hCntEq0]
      rfl
    exact absurd hpos (by rw [hz]; exact Nat.lt_irrefl 0)
  · have hCntPos : 0 < (mcnt.getD g0.val 0#64).toNat := by
      dsimp only [g0]; rw [← hgSub, ← getElem_eq_getD mcnt 0#64 hgMcntL rfl]
      exact pwq_bv_pos_of_ne0 (fun hz => by simp [hz] at hCntNe0)
    have hOldF : f64IsFinite (mmax.getD g0.val 0#64) = true := ((hMpSo hMmNe0 g0).2 hCntPos).1
    fsteps_straight
    refine wp_st_ld_i64 15 st1.pMpMax (sep_ev2.mp hm1) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_f64_bv hgMmaxL (sep_ev7.mp hm1)) ?_
    let oldM := mmax[gBV.toNat]'hgMmaxL
    have hOldMEq : oldM = mmax.getD g0.val 0#64 := by
      dsimp only [oldM]; rw [getElem_eq_getD mmax 0#64 hgMmaxL rfl, hgSub]
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGjGt => ?_) (fun hGjLe => ?_)
    · exact hDoSet fun _ =>
        hOldMEq ▸ Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hGjF (hOldMEq ▸ hOldF)).mp hGjGt)
    · exact hAfterMpMax mmax m1 hL4 hm1 hOldF
        (pwq_r_tr hGjGe (hOldMEq ▸ pwq_fcmp_gt_false_le hGjF (hOldMEq ▸ hOldF) hGjLe))
        (fun _ => Rat.le_refl) (fun _ _ => rfl)

private theorem ev_col_ast_und_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr stPtr topPtr muB k1 fixLam0 conjHi jBV cj : BitVec 64}
    {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs cnHi clg mmax mcnt cj1 dhpWs : List (BitVec 64)}
    {topR cnOk : List (BitVec 8)} {nd : PwqNode P.p} {θ : RVec P.n}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m1 : Mem 64}
    {Jast2 : Cont [f64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cj1.length = P.p)
    (hL7 : dhpWs.length = P.p) (hlam0L : lam0Ws.length = P.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hjLt : jBV.toNat < P.p)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (h0 : nd.raw ⟨jBV.toNat, hjLt⟩ = 0#8) (hcj1At : cj1.getD jBV.toNat 0#64 = cj)
    (hC1 : ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k ≠ 1#8 →
      f64IsFinite (cj1.getD k.val 0#64) = true ∧
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → z ≠ 0 →
        (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
        P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cj1.getD k.val 0#64))
    (hScan1 : EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      nd θ (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clg mmax mcnt cj1 dhpWs)
    (hm1 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj1 dhpWs Rest m1)
    (hRoRest : ∀ mR, Rest mR →
      (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
      (pwq1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR))
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hJast2 : ∀ (chN : BitVec 64) (clgN dhpN : List (BitVec 64)) (m' : Mem 64),
      clgN.length = P.p → dhpN.length = P.p →
      EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clgN mmax mcnt cj1 dhpN Rest m' →
      (f64IsFinite fixLam0 = true → f64IsFinite chN = true →
        EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
          (f64ValRat st0.deltaMin)
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          nd θ (f64ValRat muB) (jBV.toNat + 1) k1 fixLam0 chN clgN mmax mcnt cj1 dhpN) →
      Jast2 (chN, ()) m') :
    wp Γ Q X (evColAstUndSlice lam0Ptr compPtr muB stPtr compDB conjHi jBV cj (Jast2, ())) m1 := by
  unfold evColAstUndSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hNe2 : nd.raw jF ≠ 2#8 := by rw [h0]; decide
  obtain ⟨Rl1, hRl1⟩ := ev_pull_rest hm1 (fun mR hR => (hRoRest mR hR).1)
  let lam0J := lam0Ws[jBV.toNat]'(hlam0L.symm ▸ hjLt)
  have hlam0JEq : lam0J = lam0Ws.getD jF.val 0#64 :=
    getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl
  fsteps_straight
  refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hjLt) hRl1) ?_
  refine head_wp_call rfl (hAddLo (lam0J, muB, ()) m1 _ X fun lmLo hLmLo => ?_)
  refine head_wp_call rfl (hSubHi (cj, lmLo, ()) m1 _ X fun dh hDh => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hDhFinB => ?_) (fun _ =>
    ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hL3 hL4 hL5 hL6 hL7 hm1 hErr)
  have hDhF : f64IsFinite dh = true :=
    (f64IsFinite_iff_expMask dh).mpr (bne_iff_ne.mp hDhFinB)
  obtain ⟨_, hLmF, hDhGe⟩ := hDh hDhF
  have hLmLe : f64ValRat lmLo ≤ lam0 jF + f64ValRat muB := by
    have h := (hLmLo hLmF).2.2; rwa [hlam0JEq] at h
  have hDhBd : f64ValRat cj - lam0 jF - f64ValRat muB ≤ f64ValRat dh :=
    ev_sub_add_le hLmLe hDhGe
  refine pwq_wp_group_t (ts := [f64]) fun Jdhp hJdhp => ?_
  have hAfterDhp : ∀ dhpB : BitVec 64,
      f64IsFinite dhpB = true → 0 ≤ f64ValRat dhpB →
      f64ValRat cj - lam0 jF - f64ValRat muB ≤ f64ValRat dhpB →
      Jdhp (dhpB, ()) m1 := fun dhpB hDhpF hDhpNN hDhpBd => hJdhp (dhpB, ()) m1 (by
    fsteps_straight
    refine wp_st_ld_i64 18 st1.pDhpBuf (sep_ev2.mp hm1) rfl (by decide) rfl ?_
    rw [hPt1.2.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    have hsDhp := pwq_store_f64_bv (i := jBV) dhpB (hL7.symm ▸ hjLt) (sep_ev10.mp hm1)
    refine head_wp_store (val := dhpB) (addr := st0.pDhpBuf + jBV * 8#64) rfl rfl hsDhp
      fun m2 hm2Raw => ?_
    let dhp1 := dhpWs.set jBV.toNat dhpB
    have hdhp1L : dhp1.length = P.p := by simp [dhp1, hL7]
    have hm2 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cj1
        dhp1 Rest m2 := sep_ev10.mpr hm2Raw
    have hdhp1At : dhp1.getD jBV.toNat 0#64 = dhpB := by
      dsimp only [dhp1]; rw [list_set_getD_eq _ _ _ _ _ (hL7.symm ▸ hjLt), ite_eq_left rfl]
    have hScan2 := evScanInv_congr_cj_dhp (cj2 := cj1) (dhp2 := dhp1) (fun _ _ => rfl)
      (fun k hk => by
        dsimp only [dhp1]
        rw [list_set_getD_eq _ _ _ _ _ (hL7.symm ▸ hjLt), ite_eq_right (Nat.ne_of_lt hk)]) hScan1
    rcases hScan2 with ⟨hk1Eq, hFlF, _, _, hDSo, hFlLe, hModeSo, hMpSo⟩
    have hD1 : ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k = 0#8 →
        f64IsFinite (dhp1.getD k.val 0#64) = true ∧ 0 ≤ f64ValRat (dhp1.getD k.val 0#64) ∧
        f64ValRat (cj1.getD k.val 0#64) - lam0 k -
          f64ValRat muB ≤ f64ValRat (dhp1.getD k.val 0#64) := by
      intro k hk h0k
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf
        rw [hdhp1At, hcj1At]; exact ⟨hDhpF, hDhpNN, hDhpBd⟩
      · exact hDSo k (pwq_n_lt_succ_ne hk hkj) h0k
    have hMp1 : nd.mm ≠ 0#64 → ∀ g : Fin 64,
        (mcnt.getD g.val 0#64).toNat = finCount (fun k : Fin P.p =>
          decide (k.val < jBV.toNat + 1) && (nd.raw k == BitVec.ofNat 8 (3 + g.val))) ∧
        (0 < (mcnt.getD g.val 0#64).toNat →
          f64IsFinite (mmax.getD g.val 0#64) = true ∧
          ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k = BitVec.ofNat 8 (3 + g.val) →
            f64ValRat (cj1.getD k.val 0#64) - lam0 k ≤ f64ValRat (mmax.getD g.val 0#64)) := by
      intro hmm g; obtain ⟨hc0, hm0⟩ := hMpSo hmm g
      have hneG : (nd.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
        beq_false_of_ne (by rw [h0]; exact (pwq_bv8_3_add_ne g).1.symm)
      refine ⟨by rw [hc0, pwq_finCount_lt_step hjLt, hneG]; simp, fun hpos =>
        ⟨(hm0 hpos).1, fun k hk hkg => ?_⟩⟩
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h0] at hkg
        exact False.elim ((pwq_bv8_3_add_ne g).1 hkg.symm)
      · exact (hm0 hpos).2 k (pwq_n_lt_succ_ne hk hkj) hkg
    refine pwq_wp_group_t (ts := [f64]) fun JdhpDone hJdhpDone => ?_
    have hFinishU : ∀ (chN : BitVec 64) (clgN : List (BitVec 64)) (m3 : Mem 64),
        clgN.length = P.p →
        EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clgN mmax mcnt cj1 dhp1 Rest m3 →
        (f64IsFinite chN = true →
          if pwq1HasCompDist st0.flags then
            finSum (fun k : Fin P.p =>
              if k.val < jBV.toNat + 1 then
                (if nd.raw k = 2#8 then f64ValRat (cj1.getD k.val 0#64) else 0) else 0) ≤
              f64ValRat chN ∧
            ∀ c : Nat, c < st0.nComps.toNat →
              f64IsFinite (clgN.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clgN.getD c 0#64) ∧
              ∀ k : Fin P.p, k.val < jBV.toNat + 1 → compId k = c → nd.raw k = 0#8 →
                f64ValRat (dhp1.getD k.val 0#64) ≤ f64ValRat (clgN.getD c 0#64)
          else
            finSum (fun k : Fin P.p =>
              if k.val < jBV.toNat + 1 then
                (if nd.raw k = 1#8 then 0 else if nd.raw k =
                    2#8 then f64ValRat (cj1.getD k.val 0#64)
                 else if nd.raw k = 0#8 then f64ValRat (dhp1.getD k.val 0#64)
                 else max 0 (f64ValRat (cj1.getD k.val 0#64) - lam0 k - f64ValRat muB))
              else 0) ≤ f64ValRat chN) →
        JdhpDone (chN, ()) m3 := fun chN clgN m3 hclNL hm3 hModeN => hJdhpDone (chN, ()) m3
      (hJast2 chN clgN dhp1 m3 hclNL hdhp1L hm3 fun _ hChNF =>
        ⟨by rw [hk1Eq, pwq_finCount_lt_step hjLt, beq_false_of_ne hNe2]; simp,
         hFlF, hChNF, hC1, hD1,
         by rw [pwq_finSum_lt_step hjLt, ite_eq_right hNe2, Rat.add_zero]; exact hFlLe,
         hModeN hChNF, hMp1⟩)
    fsteps_straight
    refine pwq_wp_jnz_split (fun _ => ?_) (fun hDhpNotGt0 => ?_)
    · refine pwq_wp_group_t (ts := [f64]) fun Jcd hJcd => ?_
      refine pwq_wp_jnz_split (fun hCdT => ?_) (fun hCdF => ?_)
      · have hcd : pwq1HasCompDist st0.flags = true := hCompD ▸ hCdT
        have hVcd := hValid.2.2.2.2.2; rw [ite_eq_left hcd] at hVcd
        obtain ⟨Rc2, hRc2⟩ := ev_pull_rest hm2 (fun mR hR => (hRoRest mR hR).2 hcd)
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_u64_bv (hcompL hcd ▸ hjLt) hRc2) ?_
        let cidBV := compWs[jBV.toNat]'(hcompL hcd ▸ hjLt)
        have hcidEq : cidBV.toNat = compId jF := by
          dsimp only [cidBV, compId]; rw [ite_eq_left hcd, getElem_eq_getD _ 0#64 _ rfl]
        have hcidLtNc : cidBV.toNat < st0.nComps.toNat := hcidEq ▸ hVcd.2.2 jF
        have hcidLtP : cidBV.toNat < P.p := Nat.lt_of_lt_of_le hcidLtNc hVcd.2.1
        rw [ite_eq_left hcd] at hModeSo
        have hSumKeep : finSum (fun k : Fin P.p =>
            if k.val < jBV.toNat + 1 then
              (if nd.raw k = 2#8 then f64ValRat (cj1.getD k.val 0#64) else 0) else 0) ≤
            f64ValRat conjHi := by
          rw [pwq_finSum_lt_step hjLt, ite_eq_right hNe2, Rat.add_zero]; exact hModeSo.1
        refine pwq_wp_group_unit fun JclUpd hJclUpd => ?_
        have hDoneCl : ∀ (clgN : List (BitVec 64)) (m3 : Mem 64), clgN.length = P.p →
            EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clgN mmax mcnt cj1 dhp1
              Rest m3 →
            (∀ c : Nat, c < st0.nComps.toNat →
              f64IsFinite (clgN.getD c 0#64) = true ∧ 0 ≤ f64ValRat (clgN.getD c 0#64) ∧
              ∀ k : Fin P.p, k.val < jBV.toNat + 1 → compId k = c → nd.raw k = 0#8 →
                f64ValRat (dhp1.getD k.val 0#64) ≤ f64ValRat (clgN.getD c 0#64)) →
            JclUpd () m3 := fun clgN m3 hclNL hm3 hClN => hJclUpd m3 (hJcd (conjHi, ()) m3
          (hFinishU conjHi clgN m3 hclNL hm3 fun _ => by
            rw [ite_eq_left hcd]; exact ⟨hSumKeep, hClN⟩))
        fsteps_straight
        refine wp_st_ld_i64 14 st1.pClG (sep_ev2.mp hm2) rfl (by decide) rfl ?_
        rw [hPt1.2.2.2.2.2.2.2.1]
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hL3.symm ▸ hcidLtP) (sep_ev6.mp hm2)) ?_
        let oldCl := clg[cidBV.toNat]'(hL3.symm ▸ hcidLtP)
        have hOldClEq : oldCl = clg.getD cidBV.toNat 0#64 := getElem_eq_getD clg 0#64 _ rfl
        have hOldClF : f64IsFinite oldCl = true := hOldClEq ▸ (hModeSo.2 cidBV.toNat hcidLtNc).1
        fsteps_straight
        refine pwq_wp_jnz_split (fun hDhpGt => ?_) (fun hDhpLe => ?_)
        · have hGtR : f64ValRat oldCl < f64ValRat dhpB :=
            (fcmpLeaf_eq_rat_gt hDhpF hOldClF).mp hDhpGt
          fsteps_straight
          refine wp_st_ld_i64 14 st1.pClG (sep_ev2.mp hm2) rfl (by decide) rfl ?_
          rw [hPt1.2.2.2.2.2.2.2.1]
          fsteps_straight
          have hsCl := pwq_store_f64_bv (i := cidBV) dhpB (hL3.symm ▸ hcidLtP) (sep_ev6.mp hm2)
          refine head_wp_store (val := dhpB) (addr := st0.pClG + cidBV * 8#64) rfl rfl hsCl
            fun m3 hm3Raw => ?_
          let clg1 := clg.set cidBV.toNat dhpB
          refine hDoneCl clg1 m3 (by simp [clg1, hL3]) (sep_ev6.mpr hm3Raw) fun c hc => ?_
          dsimp only [clg1]
          rw [list_set_getD_eq clg 0#64 cidBV.toNat c dhpB (hL3.symm ▸ hcidLtP)]
          by_cases hcc : c = cidBV.toNat
          · subst hcc; simp only [↓reduceIte]
            refine ⟨hDhpF, hDhpNN, fun k hk hck h0k => ?_⟩
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hdhp1At]; exact Rat.le_refl
            · exact pwq_r_tr ((hModeSo.2 cidBV.toNat hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0k)
                (hOldClEq ▸ Rat.le_of_lt hGtR)
          · simp only [hcc, ↓reduceIte]
            refine ⟨(hModeSo.2 c hc).1, (hModeSo.2 c hc).2.1, fun k hk hck h0k => ?_⟩
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF := Fin.ext hkj; subst hkf
              exact absurd (hck.symm.trans hcidEq.symm) hcc
            · exact (hModeSo.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0k
        · refine hDoneCl clg m2 hL3 hm2 fun c hc =>
            ⟨(hModeSo.2 c hc).1, (hModeSo.2 c hc).2.1, fun k hk hck h0k => ?_⟩
          by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF := Fin.ext hkj; subst hkf
            rw [hdhp1At, ← hck, ← hcidEq, ← hOldClEq]
            exact pwq_fcmp_gt_false_le hDhpF hOldClF hDhpLe
          · exact (hModeSo.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0k
      · have hcd : pwq1HasCompDist st0.flags = false := hCompD ▸ hCdF
        refine head_wp_call rfl (hAddHi (conjHi, dhpB, ()) m2 _ X fun chN hChAdd => ?_)
        refine hJcd (chN, ()) m2 (hFinishU chN clg m2 hL3 hm2 fun hChNF => ?_)
        rw [hcd] at hModeSo ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hModeSo ⊢
        rw [pwq_finSum_lt_step hjLt, h0, hdhp1At]
        have hn1 : ¬((0#8 : BitVec 8) = 1#8) := by decide
        have hn2 : ¬((0#8 : BitVec 8) = 2#8) := by decide
        simp only [hn1, hn2, ↓reduceIte]
        exact pwq_r_tr (pwq_r_ar hModeSo) (hChAdd hChNF).2.2
    · have hDhp0 : f64ValRat dhpB = 0 :=
        Rat.le_antisymm (pwq_f64_gt_zero_false_le hDhpF hDhpNotGt0) hDhpNN
      refine hFinishU conjHi clg m2 hL3 hm2 fun _ => ?_
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd] at hModeSo ⊢
        refine ⟨by rw [pwq_finSum_lt_step hjLt, ite_eq_right hNe2, Rat.add_zero]; exact hModeSo.1,
          fun c hc => ⟨(hModeSo.2 c hc).1, (hModeSo.2 c hc).2.1, fun k hk hck h0k => ?_⟩⟩
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf
          rw [hdhp1At, hDhp0]; exact (hModeSo.2 c hc).2.1
        · exact (hModeSo.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0k
      · rw [ite_eq_right hcd] at hModeSo ⊢
        rw [pwq_finSum_lt_step hjLt, h0, hdhp1At, hDhp0]
        have hn1 : ¬((0#8 : BitVec 8) = 1#8) := by decide
        have hn2 : ¬((0#8 : BitVec 8) = 2#8) := by decide
        simp only [hn1, hn2, ↓reduceIte, Rat.add_zero]; exact hModeSo)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hDhGt0 => ?_) (fun hDhLe0 => ?_)
  · exact hAfterDhp dh hDhF (Rat.le_of_lt (pwq_f64_gt_zero_of_cmp hDhF hDhGt0)) hDhBd
  · exact hAfterDhp 0#64 f64IsFinite_zero (by rw [f64ValRat_zero]; exact Rat.le_refl)
      (by rw [f64ValRat_zero]; exact pwq_r_tr hDhBd (pwq_f64_gt_zero_false_le hDhF hDhLe0))

theorem ev_col_ast_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr stPtr topPtr muB k1 fixLam0 conjHi jBV cj : BitVec 64}
    {ast : BitVec 8} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs cnHi clg mmax mcnt cjWs dhpWs : List (BitVec 64)}
    {topR cnOk : List (BitVec 8)} {nd : PwqNode P.p} {θ : RVec P.n}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Jnext : Cont [i64, f64, f64]}
    (hPt1 : PwqPtEq st1 st0) (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp)
    (hPos1 : st1.curPos = st0.curPos) (hLv1 : st1.leavesChecked = st0.leavesChecked)
    (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi.length = P.p) (hL2 : cnOk.length = bwenAlign8 P.p) (hL3 : clg.length = P.p)
    (hL4 : mmax.length = 64) (hL5 : mcnt.length = 64) (hL6 : cjWs.length = P.p)
    (hL7 : dhpWs.length = P.p) (hlam0L : lam0Ws.length = P.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hjLt : jBV.toNat < P.p)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf : PwqNodeWf st0.flags
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd)
    (hastEq : ast = nd.raw ⟨jBV.toNat, hjLt⟩) (hastNe1 : ast ≠ 1#8)
    (hcjF : f64IsFinite cj = true)
    (hcjBd : ∀ z : Rat, loSat (P.lo ⟨jBV.toNat, hjLt⟩) z → hiSat (P.hi ⟨jBV.toNat, hjLt⟩) z →
      z ≠ 0 → (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
      P.xtVec θ ⟨jBV.toNat, hjLt⟩ * z ≤ P.penCoord ⟨jBV.toNat, hjLt⟩ z + f64ValRat cj)
    (hScan : EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      nd θ (f64ValRat muB) jBV.toNat k1 fixLam0 conjHi clg mmax mcnt cjWs dhpWs)
    (hm : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt cjWs dhpWs Rest m)
    (hRoRest : ∀ mR, Rest mR →
      (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
      (pwq1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR))
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hJnext : ∀ (k1N flN chN : BitVec 64) (clgN mmaxN mcntN cjN dhpN : List (BitVec 64))
      (m' : Mem 64),
      clgN.length = P.p → mmaxN.length = 64 → mcntN.length = 64 →
      cjN.length = P.p → dhpN.length = P.p →
      EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clgN mmaxN mcntN cjN dhpN Rest m' →
      EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (f64ValRat st0.deltaMin)
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        nd θ (f64ValRat muB) (jBV.toNat + 1) k1N flN chN clgN mmaxN mcntN cjN dhpN →
      Jnext (k1N, flN, chN, ()) m') :
    wp Γ Q X (evColAstSlice lam0Ptr stPtr k1 fixLam0 conjHi jBV ast (Jnext, ()) cj
      (fun Js2 => evColAstMpSlice lam0Ptr muB stPtr compDB conjHi jBV ast cj Js2)
      (fun Js2 => evColAstUndSlice lam0Ptr compPtr muB stPtr compDB conjHi jBV cj Js2)) m := by
  unfold evColAstSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hpM := hValid.2.2.1
  fsteps_straight
  refine wp_st_ld_i64 17 st1.pCjBuf (sep_ev2.mp hm) rfl (by decide) rfl ?_
  rw [hPt1.2.2.2.2.2.2.2.2.2.2.1]
  fsteps_straight
  have hsCj := pwq_store_f64_bv (i := jBV) cj (hL6.symm ▸ hjLt) (sep_ev9.mp hm)
  refine head_wp_store (val := cj) (addr := st0.pCjBuf + jBV * 8#64) rfl rfl hsCj
    fun m1 hm1Raw => ?_
  let cj1 := cjWs.set jBV.toNat cj
  have hcj1L : cj1.length = P.p := by simp [cj1, hL6]
  have hm1 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clg mmax mcnt
      cj1 dhpWs Rest m1 := sep_ev9.mpr hm1Raw
  have hcj1At : cj1.getD jBV.toNat 0#64 = cj := by
    dsimp only [cj1]; rw [list_set_getD_eq _ _ _ _ _ (hL6.symm ▸ hjLt), ite_eq_left rfl]
  have hScan1 := evScanInv_congr_cj_dhp (cj2 := cj1) (dhp2 := dhpWs)
    (fun k hk => by
      dsimp only [cj1]
      rw [list_set_getD_eq _ _ _ _ _ (hL6.symm ▸ hjLt), ite_eq_right (Nat.ne_of_lt hk)])
    (fun _ _ => rfl) hScan
  have hC1 : ∀ k : Fin P.p, k.val < jBV.toNat + 1 → nd.raw k ≠ 1#8 →
      f64IsFinite (cj1.getD k.val 0#64) = true ∧
      ∀ z : Rat, loSat (P.lo k) z → hiSat (P.hi k) z → z ≠ 0 →
        (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
        P.xtVec θ k * z ≤ P.penCoord k z + f64ValRat (cj1.getD k.val 0#64) := fun k hk hne => by
    by_cases hkj : k.val = jBV.toNat
    · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [hcj1At]; exact ⟨hcjF, hcjBd⟩
    · exact hScan1.2.2.2.1 k (pwq_n_lt_succ_ne hk hkj) hne
  refine pwq_wp_group_t (ts := [i64, f64, f64]) fun Jast hJast => ?_
  have hCheckFin : ∀ (k1N flN chN : BitVec 64) (clgN mmaxN mcntN dhpN : List (BitVec 64))
      (m2 : Mem 64),
      clgN.length = P.p → mmaxN.length = 64 → mcntN.length = 64 → dhpN.length = P.p →
      EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk cnHi clgN mmaxN mcntN cj1 dhpN Rest m2 →
      (f64IsFinite flN = true → f64IsFinite chN = true →
        EvScanInv P lam0 st0.flags st0.nComps.toNat (f64ValRat st0.deltaMin) compId nd θ
          (f64ValRat muB) (jBV.toNat + 1) k1N flN chN clgN mmaxN mcntN cj1 dhpN) →
      Jast (k1N, flN, chN, ()) m2 :=
    fun k1N flN chN clgN mmaxN mcntN dhpN m2 hclL hmmL hmcL hdhL hm2 hInvOk =>
      hJast (k1N, flN, chN, ()) m2 (by
        refine pwq_wp_group_unit fun Jerr5 hJerr5 => ?_
        have hE5 : Jerr5 () m2 := hJerr5 m2
          (ev_err_ret 5#64 hPt1 hPl1 hSp1 hPos1 hLv1 hMin1 hL1 hL2 hclL hmmL hmcL hcj1L hdhL hm2
            hErr)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hFlFinB => ?_) (fun _ => hE5)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hChFinB => ?_) (fun _ => hE5)
        have hFlNF : f64IsFinite flN = true :=
          (f64IsFinite_iff_expMask flN).mpr (bne_iff_ne.mp hFlFinB)
        have hChNF : f64IsFinite chN = true :=
          (f64IsFinite_iff_expMask chN).mpr (bne_iff_ne.mp hChFinB)
        exact hJnext k1N flN chN clgN mmaxN mcntN cj1 dhpN m2 hclL hmmL hmcL hcj1L hdhL hm2
          (hInvOk hFlNF hChNF))
  fsteps_straight
  refine pwq_wp_jnz_split (fun hastEq2 => ?_) (fun hastNe2 => ?_)
  · have h2 : nd.raw jF = 2#8 := hastEq ▸ pwq_bv8_eq_of_w32_eq (beq_iff_eq.mp hastEq2)
    rcases hScan1 with ⟨hk1Eq, _, _, _, hDSo, hFlLe, hModeSo, hMpSo⟩
    have hk1B : k1.toNat ≤ P.p := hk1Eq ▸ finCount_le_card _
    have hk1Inc : (k1 + 1#64).toNat = k1.toNat + 1 :=
      pwq_bv64_add1
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hk1B hpM) 1) (by decide))
    obtain ⟨Rl1, hRl1⟩ := ev_pull_rest hm1 (fun mR hR => (hRoRest mR hR).1)
    let lam0J := lam0Ws[jBV.toNat]'(hlam0L.symm ▸ hjLt)
    have hlam0JEq : lam0J = lam0Ws.getD jF.val 0#64 :=
      getElem_eq_getD lam0Ws 0#64 (hlam0L.symm ▸ hjLt) rfl
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_f64_bv (hlam0L.symm ▸ hjLt) hRl1) ?_
    refine head_wp_call rfl (hAddLo (fixLam0, lam0J, ()) m1 _ X fun flN hFlAdd => ?_)
    refine head_wp_call rfl (hAddHi (conjHi, cj, ()) m1 _ X fun chN hChAdd => ?_)
    refine hCheckFin (k1 + 1#64) flN chN clg mmax mcnt dhpWs m1 hL3 hL4 hL5 hL7 hm1
      fun hFlNF hChNF => ?_
    refine ⟨by rw [hk1Inc, hk1Eq, pwq_finCount_lt_step hjLt]; dsimp only [jF] at h2; simp [h2],
      hFlNF, hChNF, hC1,
      fun k hk h0 => by
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h2] at h0; cases h0
        · exact hDSo k (pwq_n_lt_succ_ne hk hkj) h0,
      by rw [pwq_finSum_lt_step hjLt, ite_eq_left h2]
         exact pwq_r_tr (hFlAdd hFlNF).2.2
           (pwq_r_add_le hFlLe (by rw [hlam0JEq]; exact Rat.le_refl)),
      ?_, fun hmm g => ?_⟩
    · by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd] at hModeSo ⊢
        refine ⟨?_, fun c hc => ⟨(hModeSo.2 c hc).1, (hModeSo.2 c hc).2.1, fun k hk hck h0 => ?_⟩⟩
        · rw [pwq_finSum_lt_step hjLt, ite_eq_left h2, hcj1At]
          exact pwq_r_tr (pwq_r_ar hModeSo.1) (hChAdd hChNF).2.2
        · by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h2] at h0; cases h0
          · exact (hModeSo.2 c hc).2.2 k (pwq_n_lt_succ_ne hk hkj) hck h0
      · rw [ite_eq_right hcd] at hModeSo ⊢
        rw [pwq_finSum_lt_step hjLt, h2, hcj1At]
        have hn12 : ¬((2#8 : BitVec 8) = 1#8) := by decide
        simp only [hn12, ↓reduceIte]
        exact pwq_r_tr (pwq_r_ar hModeSo) (hChAdd hChNF).2.2
    · obtain ⟨hcnt1, hmax1⟩ := hMpSo hmm g
      have hneG : (nd.raw jF == BitVec.ofNat 8 (3 + g.val)) = false :=
        beq_false_of_ne (by rw [h2]; exact (pwq_bv8_3_add_ne g).2.2.1.symm)
      refine ⟨by rw [hcnt1, pwq_finCount_lt_step hjLt, hneG]; simp, fun hpos =>
        ⟨(hmax1 hpos).1, fun k hk hkg => ?_⟩⟩
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = jF := Fin.ext hkj; subst hkf; rw [h2] at hkg
        exact False.elim ((pwq_bv8_3_add_ne g).2.2.1 hkg.symm)
      · exact (hmax1 hpos).2 k (pwq_n_lt_succ_ne hk hkj) hkg
  · have hNe2 : nd.raw jF ≠ 2#8 :=
      hastEq ▸ pwq_bv8_ne_of_w32_ne (fun h => by simp [h] at hastNe2)
    refine pwq_wp_group_t (ts := [f64]) fun Jast2 hJast2 => ?_
    fsteps_straight
    refine pwq_wp_jnz_split (fun hGe3B => ?_) (fun hLt3B => ?_)
    · exact ev_col_ast_mp_wp hAddLo hAddHi hSubHi hPt1 hPl1 hSp1 hPos1 hLv1 hMin1
        hL1 hL2 hL3 hL4 hL5 hcj1L hL7 hlam0L hCompD hjLt hValid hwf hastEq
        (pwq_bv8_ge3_of_uge3_true hGe3B) hcj1At hC1 hScan1 hm1
        (fun mR hR => (hRoRest mR hR).1) hErr
        (fun chN mmaxN mcntN m' hmmL hmcL hm' hInv =>
          hJast2 (chN, ()) m' (hCheckFin k1 fixLam0 chN clg mmaxN mcntN dhpWs m'
            hL3 hmmL hmcL hL7 hm' hInv))
    · have h0 : nd.raw jF = 0#8 :=
        hastEq ▸ pwq_bv8_eq0_of_lt3 (pwq_bv8_lt3_of_uge3_false hLt3B) hastNe1 (hastEq.symm ▸ hNe2)
      exact ev_col_ast_und_wp hAddLo hAddHi hSubHi hPt1 hPl1 hSp1 hPos1 hLv1 hMin1
        hL1 hL2 hL3 hL4 hL5 hcj1L hL7 hlam0L hcompL hCompD hjLt hValid h0 hcj1At hC1 hScan1
        hm1 hRoRest hErr
        (fun chN clgN dhpN m' hclL hdhL hm' hInv =>
          hJast2 (chN, ()) m' (hCheckFin k1 fixLam0 chN clgN mmax mcnt dhpN m'
            hclL hL4 hL5 hdhL hm' hInv))

theorem ev_col_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    (hDotNorm : Γ.Has "iv_dot_norm_f64" pwqIvDotNormF64FinSpec)
    (hConj : Γ.Has "pwq1_coord_conj_hi" pwq1CoordConjHiSpec)
    {probPtr lam0Ptr compPtr thPtr stPtr topPtr muB dminB tauHi : BitVec 64} {compDB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs thWs cnHi0 clg0 mmax0 mcnt0 cj0 dhp0 : List (BitVec 64)}
    {topR cnOk0 : List (BitVec 8)} {nd : PwqNode P.p}
    {st0 st1 : BwenPwqStateStruct} {Rest : Mem 64 → Prop} {m0 : Mem 64}
    {kPostCol : Val i64 → Val f64 → Val f64 → Expr Val Cont [.bool]}
    (hVal : ValidatedPwqProb ps pb P ch) (hPt1 : PwqPtEq st1 st0)
    (hPl1 : st1.poolLen = st0.poolLen) (hSp1 : st1.sp = st0.sp) (hPos1 : st1.curPos = st0.curPos)
    (hLv1 : st1.leavesChecked = st0.leavesChecked) (hMin1 : st1.minDLo = st0.minDLo)
    (hL1 : cnHi0.length = P.p) (hL2 : cnOk0.length = bwenAlign8 P.p) (hL3 : clg0.length = P.p)
    (hL4 : mmax0.length = 64) (hL5 : mcnt0.length = 64) (hL6 : cj0.length = P.p)
    (hL7 : dhp0.length = P.p) (htopL : topR.length = bwenAlign8 P.p)
    (hlam0L : lam0Ws.length = P.p) (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hthL : thWs.length = P.n)
    (hCompD : compDB = pwq1HasCompDist st0.flags)
    (hDminEq : dminB = if pwq1HasMinEff st0.flags then st0.deltaMin else 0#64)
    (hDminF : f64IsFinite dminB = true) (hDminNN : 0 ≤ f64ValRat dminB)
    (hCs : PwqCsConstsOk P.n st0.nCoeffHi st0.etaN) (hTauNN : 0 ≤ f64ValRat tauHi)
    (hTauNorm : normSq (fun i : Fin P.n => f64ValRat (thWs.getD i.val 0#64)) ≤
        ratSq (f64ValRat tauHi))
    (hCtLe : f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat st1.curCtHi)
    (hCn0 : PwqColNormCacheOk P pb cnHi0 cnOk0)
    (hValid : PwqValidProb P ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf : PwqNodeWf st0.flags
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) nd)
    (hTopEq : ∀ j : Fin P.p, topR.getD j.val 0#8 = nd.raw j)
    (hCl0 : pwq1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
      f64IsFinite (clg0.getD c 0#64) = true ∧ f64ValRat (clg0.getD c 0#64) = 0)
    (hMp0 : nd.mm ≠ 0#64 → ∀ g : Fin 64, (mcnt0.getD g.val 0#64).toNat = 0)
    (hm0 : EvMem probPtr stPtr topPtr ps pb st0 st1 topR cnOk0 cnHi0 clg0 mmax0 mcnt0 cj0 dhp0 Rest
      m0)
    (hRoRest : ∀ mR, Rest mR →
      (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
      (pwq1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
      (∃ Rt, (array64 thPtr thWs ⋆ Rt) mR))
    (hErr : EvErrQ P probPtr stPtr topPtr ps pb st0 topR Rest Q)
    (hkPost : ∀ (k1 fl ch : BitVec 64) (stF : BwenPwqStateStruct) (cnOkF : List (BitVec 8))
      (cnHiF clgF mmaxF mcntF cjF dhpF : List (BitVec 64)) (mF : Mem 64),
      PwqPtEq stF st0 → stF.poolLen = st0.poolLen → stF.sp = st0.sp → stF.curPos = st0.curPos →
      stF.leavesChecked = st0.leavesChecked → stF.minDLo = st0.minDLo →
      stF.curDualFit = st1.curDualFit →
      cnHiF.length = P.p → cnOkF.length = bwenAlign8 P.p → clgF.length = P.p →
      mmaxF.length = 64 → mcntF.length = 64 → cjF.length = P.p → dhpF.length = P.p →
      PwqColNormCacheOk P pb cnHiF cnOkF →
      EvScanInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (f64ValRat st0.deltaMin)
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        nd (fun i => f64ValRat (thWs.getD i.val 0#64)) (f64ValRat muB) P.p k1 fl ch
        clgF mmaxF mcntF cjF dhpF →
      EvMem probPtr stPtr topPtr ps pb st0 stF topR cnOkF cnHiF clgF mmaxF mcntF cjF dhpF Rest mF →
      wp Γ Q X (kPostCol k1 fl ch) mF) :
    wp Γ Q X (evColSlice probPtr thPtr stPtr ps.n ps.p topPtr dminB kPostCol
      (fun k1 fl ch j ast Js cj =>
        evColAstSlice lam0Ptr stPtr k1 fl ch j ast Js cj
          (fun Js2 => evColAstMpSlice lam0Ptr muB stPtr compDB ch j ast cj Js2)
          (fun Js2 => evColAstUndSlice lam0Ptr compPtr muB stPtr compDB ch j cj Js2))) m0 := by
  unfold evColSlice
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  have hnEq := hVal.hn; have hpEq := hVal.hp; have hpM := hVal.hpM
  have hStrGe : P.p ≤ bwenAlign8 P.p := pwq_n_le_align8 P.p
  have hn58 : ps.n.toNat < 2 ^ 58 := hnEq ▸ Nat.lt_of_le_of_lt hVal.hnM (by decide)
  refine wp_loop_inv (ts := [i64, f64, f64, i64])
    (fun (k1, fl, ch, jBV, ()) mL =>
      ∃ (stL : BwenPwqStateStruct) (cnOkL : List (BitVec 8))
        (cnHiL clgL mmaxL mcntL cjL dhpL : List (BitVec 64)),
        PwqPtEq stL st0 ∧ stL.poolLen = st0.poolLen ∧ stL.sp = st0.sp ∧ stL.curPos = st0.curPos ∧
        stL.leavesChecked = st0.leavesChecked ∧ stL.minDLo = st0.minDLo ∧
        stL.curDualFit = st1.curDualFit ∧ stL.curCtHi = st1.curCtHi ∧
        cnHiL.length = P.p ∧ cnOkL.length = bwenAlign8 P.p ∧ clgL.length = P.p ∧
        mmaxL.length = 64 ∧ mcntL.length = 64 ∧ cjL.length = P.p ∧ dhpL.length = P.p ∧
        jBV.toNat ≤ P.p ∧ PwqColNormCacheOk P pb cnHiL cnOkL ∧
        EvScanInv P lam0 st0.flags st0.nComps.toNat (f64ValRat st0.deltaMin) compId nd θ
          (f64ValRat muB) jBV.toNat k1 fl ch clgL mmaxL mcntL cjL dhpL ∧
        EvMem probPtr stPtr topPtr ps pb st0 stL topR cnOkL cnHiL clgL mmaxL mcntL cjL dhpL Rest mL)
    (fun (_, _, _, jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => by
      fsteps_straight
      refine hJ1 (0#64, 0#64, 0#64, 0#64, ()) m0
        ⟨st1, cnOk0, cnHi0, clg0, mmax0, mcnt0, cj0, dhp0,
         hPt1, hPl1, hSp1, hPos1, hLv1, hMin1, rfl, rfl, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
         Nat.zero_le _, hCn0, ?_, hm0⟩
      refine ⟨by change 0 = finCount (fun k : Fin P.p => decide (k.val < 0) && _)
                 rw [pwq_finCount_lt_zero],
        f64IsFinite_zero, f64IsFinite_zero, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _),
        by change f64ValRat 0#64 ≤ finSum (fun k : Fin P.p => if k.val < 0 then _ else 0)
           rw [f64ValRat_zero, pwq_finSum_lt_zero]; exact Rat.le_refl, ?_,
        fun hmm g => ⟨by rw [hMp0 hmm g]
                         change 0 = finCount (fun k : Fin P.p => decide (k.val < 0) && _)
                         rw [pwq_finCount_lt_zero],
          fun h => by rw [hMp0 hmm g] at h; cases h⟩⟩
      by_cases hcd : pwq1HasCompDist st0.flags = true
      · rw [ite_eq_left hcd]
        refine ⟨by change finSum (fun k : Fin P.p => if k.val < 0 then _ else 0) ≤ f64ValRat 0#64
                   rw [pwq_finSum_lt_zero, f64ValRat_zero]; exact Rat.le_refl,
          fun c hc => ⟨(hCl0 hcd c hc).1, by rw [(hCl0 hcd c hc).2]; exact Rat.le_refl,
            fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
      · rw [ite_eq_right hcd]
        change finSum (fun k : Fin P.p => if k.val < 0 then _ else 0) ≤ f64ValRat 0#64
        rw [pwq_finSum_lt_zero, f64ValRat_zero]; exact Rat.le_refl)
    (fun J1 (k1, fl, chL, jBV, ()) mL
      ⟨stL, cnOkL, cnHiL, clgL, mmaxL, mcntL, cjL, dhpL,
       hPtL, hPlL, hSpL, hPosL, hLvL, hMinL, hDfL, hCtL,
       hL1L, hL2L, hL3L, hL4L, hL5L, hL6L, hL7L, hjLe, hCnL, hScanL, hmL⟩ ih1 => ?_)
  fsteps_straight
  refine pwq_wp_jnz_split (fun hjUlt => ?_) (fun hjNot => ?_)
  · have hjLt : jBV.toNat < P.p := hpEq ▸ pwq_ult_true_lt hjUlt
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hjTop : jBV.toNat < topR.length := htopL.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 :=
      pwq_bv64_add1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hjLt 1)
        (Nat.le_trans (Nat.add_le_add_right hpM 1) (by decide)))
    fsteps_straight
    refine head_wp_load rfl (pwq_loadVal_i8_bv hjTop (sep_ev3.mp hmL)) ?_
    let ast := topR[jBV.toNat]'hjTop
    have hastEq : ast = nd.raw jF := by
      dsimp only [ast]; rw [getElem_eq_getD topR 0#8 hjTop rfl]; exact hTopEq jF
    fsteps_straight
    refine wp_st_ld_i64 17 stL.pCjBuf (sep_ev2.mp hmL) rfl (by decide) rfl ?_
    rw [hPtL.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    have hsCj0 := pwq_store_f64_bv (i := jBV) 0#64 (hL6L.symm ▸ hjLt) (sep_ev9.mp hmL)
    refine head_wp_store (val := 0#64) (addr := st0.pCjBuf + jBV * 8#64) rfl rfl hsCj0
      fun m1 hm1Raw => ?_
    let cj1 := cjL.set jBV.toNat 0#64
    have hcj1L : cj1.length = P.p := by simp [cj1, hL6L]
    have hm1 : EvMem probPtr stPtr topPtr ps pb st0 stL topR cnOkL cnHiL clgL mmaxL mcntL
        cj1 dhpL Rest m1 := sep_ev9.mpr hm1Raw
    fsteps_straight
    refine wp_st_ld_i64 18 stL.pDhpBuf (sep_ev2.mp hm1) rfl (by decide) rfl ?_
    rw [hPtL.2.2.2.2.2.2.2.2.2.2.2.1]
    fsteps_straight
    have hsDhp0 := pwq_store_f64_bv (i := jBV) 0#64 (hL7L.symm ▸ hjLt) (sep_ev10.mp hm1)
    refine head_wp_store (val := 0#64) (addr := st0.pDhpBuf + jBV * 8#64) rfl rfl hsDhp0
      fun m2 hm2Raw => ?_
    let dhp1 := dhpL.set jBV.toNat 0#64
    have hdhp1L : dhp1.length = P.p := by simp [dhp1, hL7L]
    have hm2 : EvMem probPtr stPtr topPtr ps pb st0 stL topR cnOkL cnHiL clgL mmaxL mcntL
        cj1 dhp1 Rest m2 := sep_ev10.mpr hm2Raw
    have hScan2 := evScanInv_congr_cj_dhp (cj2 := cj1) (dhp2 := dhp1)
      (fun k hk => by
        dsimp only [cj1]
        rw [list_set_getD_eq _ _ _ _ _ (hL6L.symm ▸ hjLt), ite_eq_right (Nat.ne_of_lt hk)])
      (fun k hk => by
        dsimp only [dhp1]
        rw [list_set_getD_eq _ _ _ _ _ (hL7L.symm ▸ hjLt), ite_eq_right (Nat.ne_of_lt hk)]) hScanL
    refine pwq_wp_group_t (ts := [i64, f64, f64]) fun Jnext hJnext => ?_
    have hNextIter : ∀ (k1N flN chN : BitVec 64) (stN : BwenPwqStateStruct)
        (cnOkN : List (BitVec 8)) (cnHiN clgN mmaxN mcntN cjN dhpN : List (BitVec 64))
          (mN : Mem 64),
        PwqPtEq stN st0 → stN.poolLen = st0.poolLen → stN.sp = st0.sp → stN.curPos = st0.curPos →
        stN.leavesChecked = st0.leavesChecked → stN.minDLo = st0.minDLo →
        stN.curDualFit = st1.curDualFit → stN.curCtHi = st1.curCtHi →
        cnHiN.length = P.p → cnOkN.length = bwenAlign8 P.p → clgN.length = P.p →
        mmaxN.length = 64 → mcntN.length = 64 → cjN.length = P.p → dhpN.length = P.p →
        PwqColNormCacheOk P pb cnHiN cnOkN →
        EvMem probPtr stPtr topPtr ps pb st0 stN topR cnOkN cnHiN clgN mmaxN mcntN cjN dhpN Rest
          mN →
        EvScanInv P lam0 st0.flags st0.nComps.toNat (f64ValRat st0.deltaMin) compId nd θ
          (f64ValRat muB) (jBV.toNat + 1) k1N flN chN clgN mmaxN mcntN cjN dhpN →
        Jnext (k1N, flN, chN, ()) mN :=
      fun k1N flN chN stN cnOkN cnHiN clgN mmaxN mcntN cjN dhpN mN
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hmN hInvN =>
        hJnext (k1N, flN, chN, ()) mN (by
          fsteps_straight
          exact ih1 (k1N, flN, chN, jBV + 1#64, ()) mN
            (by dsimp only; rw [hj1]; exact pwq_n_sub_succ_lt hjLt)
            ⟨stN, cnOkN, cnHiN, clgN, mmaxN, mcntN, cjN, dhpN,
             h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
             hj1 ▸ hjLt, h16, hj1 ▸ hInvN, hmN⟩)
    fsteps_straight
    refine pwq_wp_jnz_split (fun hNe1B => ?_) (fun hEq1B => ?_)
    · have hastNe1 : ast ≠ 1#8 := pwq_bv8_ne_of_w32_ne (bne_iff_ne.mp hNe1B)
      fsteps_straight
      refine wp_prob_ld_i64 2 ps.pX (sep_ev1.mp hm2) rfl (by decide) rfl ?_
      fsteps_straight
      refine pwq_wp_group_unit fun Jcn hJcn => ?_
      have hAfterCn : ∀ (st3 : BwenPwqStateStruct) (cnOk3 : List (BitVec 8))
          (cnHi3 : List (BitVec 64)) (m3 : Mem 64),
          PwqPtEq st3 st0 → st3.poolLen = st0.poolLen → st3.sp = st0.sp → st3.curPos = st0.curPos →
          st3.leavesChecked = st0.leavesChecked → st3.minDLo = st0.minDLo →
          st3.curDualFit = st1.curDualFit → st3.curCtHi = st1.curCtHi →
          cnHi3.length = P.p → cnOk3.length = bwenAlign8 P.p →
          PwqColNormCacheOk P pb cnHi3 cnOk3 → cnOk3.getD jBV.toNat 0#8 ≠ 0#8 →
          EvMem probPtr stPtr topPtr ps pb st0 st3 topR cnOk3 cnHi3 clgL mmaxL mcntL cj1 dhp1 Rest
            m3 →
          Jcn () m3 := fun st3 cnOk3 cnHi3 m3 hPt3 hPl3 hSp3 hPos3 hLv3 hMin3 hDf3 hCt3
            hCnHi3L hCnOk3L hCn3 hOkJ3 hm3 => hJcn m3 (by
        obtain ⟨hCnJF, hCnJNN, hXjFin, hCnJNorm⟩ := hCn3 jF hOkJ3
        fsteps_straight
        refine wp_st_ld_i64 10 st3.pColNormHi (sep_ev2.mp hm3) rfl (by decide) rfl ?_
        rw [hPt3.2.2.2.1]
        fsteps_straight
        refine head_wp_load rfl (pwq_loadVal_f64_bv (hCnHi3L.symm ▸ hjLt) (sep_ev4.mp hm3)) ?_
        let cnJ := cnHi3[jBV.toNat]'(hCnHi3L.symm ▸ hjLt)
        have hcnJEq : cnJ = cnHi3.getD jF.val 0#64 := getElem_eq_getD _ 0#64 _ rfl
        fsteps_straight
        refine wp_st_ld_f64 37 st3.curCtHi (sep_ev2.mp hm3) rfl (by decide) rfl ?_
        refine head_wp_call rfl (hMulHi (cnJ, st3.curCtHi, ()) m3 _ X fun prodB hProd => ?_)
        fsteps_straight
        refine wp_st_ld_f64 34 st3.etaN (sep_ev2.mp hm3) rfl (by decide) rfl ?_
        refine head_wp_call rfl (hAddHi (prodB, st3.etaN, ()) m3 _ X fun errHi hErrHi => ?_)
        fsteps_straight
        let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
        have hxColL : xCol.length = ps.n.toNat := hnEq.symm ▸ ev_col_take_len hVal.hxL hjLt
        have hm3Dn : (cell64 (stPtr + 40#64) st3.cert.tmp_lo ⋆
            cell64 (stPtr + 48#64) st3.cert.tmp_hi ⋆
            (PwqProbMem probPtr ps pb ⋆
             (array64 stPtr (pwqStHead5 st3) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st3)) ⋆
             array (t := i8) topPtr topR ⋆ array64 st0.pColNormHi cnHi3 ⋆
             array (t := i8) st0.pColNormOk cnOk3 ⋆ array64 st0.pClG clgL ⋆
             array64 st0.pMpMax mmaxL ⋆ array64 st0.pMpCnt mcntL ⋆
             array64 st0.pCjBuf cj1 ⋆ array64 st0.pDhpBuf dhp1 ⋆ Rest)) m3 := by
          have h2 := sep_ev2.mp hm3; rw [pwqSt_split_tmp] at h2; simp only [sep_assoc] at h2 ⊢
          rw [pwq_sep_lc (array64 (stPtr + 56#64) (pwqStTail31 st3)) (PwqProbMem probPtr ps pb),
            pwq_sep_lc (array64 stPtr (pwqStHead5 st3)) (PwqProbMem probPtr ps pb)] at h2
          exact h2
        refine head_wp_call rfl (hDotNorm (ps.pX + jBV * ps.n * 8#64, thPtr, ps.n, errHi,
          stPtr + 40#64, stPtr + 48#64, ()) m3 _ X ?_)
        refine ⟨xCol, thWs, st3.cert.tmp_lo, st3.cert.tmp_hi, _, hm3Dn,
          (fun mR hR => ⟨by
            obtain ⟨Rx, hRx⟩ := pwqProb_pull_x (by simp only [sep_assoc] at hR; exact hR)
            rw [pwq_array64_col_split hVal.hxL hjLt hnEq hVal.hnM hpM] at hRx
            simp only [sep_assoc] at hRx; exact ⟨_, hRx⟩,
            pwq_lift_ro (P := PwqProbMem probPtr ps pb ⋆
              (array64 stPtr (pwqStHead5 st3) ⋆ array64 (stPtr + 56#64) (pwqStTail31 st3)) ⋆
              array (t := i8) topPtr topR ⋆ array64 st0.pColNormHi cnHi3 ⋆
              array (t := i8) st0.pColNormOk cnOk3 ⋆ array64 st0.pClG clgL ⋆
              array64 st0.pMpMax mmaxL ⋆ array64 st0.pMpCnt mcntL ⋆
              array64 st0.pCjBuf cj1 ⋆ array64 st0.pDhpBuf dhp1)
              (by simp only [sep_assoc] at hR ⊢; exact hR)
              (fun m0 h0 => (hRoRest m0 h0).2.2)⟩),
          hxColL, hnEq ▸ hthL, hn58, fun okD vLo vHi m4 hm4 hDnOk => ?_⟩
        let st4 : BwenPwqStateStruct :=
          { st3 with cert := { st3.cert with tmp_lo := vLo, tmp_hi := vHi } }
        have hm4Ev : EvMem probPtr stPtr topPtr ps pb st0 st4 topR cnOk3 cnHi3 clgL mmaxL mcntL
            cj1 dhp1 Rest m4 := by
          apply sep_ev2.mpr; rw [← pwqSt_join_tmp stPtr st3 vLo vHi]
          simp only [sep_assoc] at hm4 ⊢
          rw [pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 stPtr (pwqStHead5 st3)),
            pwq_sep_lc (PwqProbMem probPtr ps pb) (array64 (stPtr +
                56#64) (pwqStTail31 st3))] at hm4
          exact hm4
        refine pwq_wp_jnz_split (fun hokD => ?_) (fun _ =>
          ev_err_ret (st := st4) 5#64 hPt3 hPl3 hSp3 hPos3 hLv3 hMin3 hCnHi3L hCnOk3L hL3L hL4L
            hL5L hcj1L hdhp1L hm4Ev hErr)
        obtain ⟨_, _, _, _, hDnPos, hErrFinPos⟩ := hDnOk hokD
        have hpsPos : 1 ≤ ps.n.toNat := hnEq.symm ▸ hVal.hn1
        have hErrF : f64IsFinite errHi = true := hErrFinPos hpsPos
        obtain ⟨hProdF, _, hErrAdd⟩ := hErrHi hErrF
        have hProdLe := (hProd hProdF).2.2
        have hErrBd : f64ValRat st0.nCoeffHi * (f64ValRat cnJ * f64ValRat tauHi) +
            f64ValRat st0.etaN ≤ f64ValRat errHi := by
          rw [hPt3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hErrAdd
          rw [hCt3] at hProdLe
          exact pwq_cs_err_hi_bound (hcnJEq ▸ hCnJNN) hCtLe hProdLe hErrAdd
        have hDotEnc : f64ValRat vLo ≤ P.xtVec θ jF ∧ P.xtVec θ jF ≤ f64ValRat vHi := by
          rcases hCs with ⟨_, _, nuHi, denLo, _, _, hnu, hden, hdenP, hcoeff, heta⟩
          have hfn : ∀ (n' : Nat) (he : n' = P.n),
              let aV : RVec n' := fun i => f64ValRat (xCol.getD i.val 0#64)
              let bV : RVec n' := fun i => f64ValRat (thWs.getD i.val 0#64)
              normSq aV ≤ ratSq (f64ValRat cnJ) ∧ normSq bV ≤ ratSq (f64ValRat tauHi) ∧
              dot aV bV = P.xtVec θ jF := by
            intro n' he; subst he
            have hxE : (fun i : Fin P.n => f64ValRat (xCol.getD i.val 0#64)) = P.col jF :=
              funext fun i => by rw [pwq_col_take_getD i.isLt, hVal.hxVal i jF (hXjFin i)]; rfl
            dsimp only; rw [hxE]; exact ⟨hcnJEq ▸ hCnJNorm, hTauNorm, rfl⟩
          obtain ⟨haN, hbN, hdotE⟩ := hfn ps.n.toNat hnEq
          have h := hDnPos hpsPos cnJ tauHi nuHi denLo st0.nCoeffHi st0.etaN
            (hcnJEq ▸ hCnJNN) hTauNN haN hbN (hnEq ▸ hnu) hden hdenP hcoeff (hnEq ▸ heta) hErrBd
          rwa [hdotE] at h
        fsteps_straight
        refine wp_st_ld_f64 5 vLo (sep_ev2.mp hm4Ev) rfl (by decide) rfl ?_
        fsteps_straight
        refine wp_st_ld_f64 6 vHi (sep_ev2.mp hm4Ev) rfl (by decide) rfl ?_
        refine head_wp_call rfl (hConj (probPtr, jBV, vLo, vHi, dminB, ()) m4 _ X ?_)
        refine ⟨ps, pb, P, ch, _, hjLt, sep_ev1.mp hm4Ev, hVal, hDminF, hDminNN,
          fun cjRaw hCjFinSpec hCjNInfSpec => ?_⟩
        refine pwq_wp_group_t (ts := [f64]) fun Jcj hJcj => ?_
        have hAfterCj : ∀ cjUse : BitVec 64,
            (f64IsFinite cjUse = true →
              ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z → z ≠ 0 →
                (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
                P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat cjUse) →
            Jcj (cjUse, ()) m4 := fun cjUse hCjUseBd => hJcj (cjUse, ()) m4 (by
          fsteps_straight
          refine pwq_wp_jnz_split (fun hCjUseFinB => ?_) (fun _ =>
            ev_err_ret (st := st4) 4#64 hPt3 hPl3 hSp3 hPos3 hLv3 hMin3 hCnHi3L hCnOk3L hL3L hL4L
              hL5L hcj1L hdhp1L hm4Ev hErr)
          have hCjUseF : f64IsFinite cjUse = true :=
            (f64IsFinite_iff_expMask cjUse).mpr (bne_iff_ne.mp hCjUseFinB)
          exact ev_col_ast_wp (st1 := st4) hAddLo hAddHi hSubHi hPt3 hPl3 hSp3 hPos3 hLv3 hMin3
            hCnHi3L hCnOk3L hL3L hL4L hL5L hcj1L hdhp1L hlam0L hcompL hCompD hjLt hValid hwf hastEq
            hastNe1 hCjUseF (hCjUseBd hCjUseF) hScan2 hm4Ev
            (fun mR hR => ⟨(hRoRest mR hR).1, (hRoRest mR hR).2.1⟩) hErr
            (fun k1N flN chN clgN mmaxN mcntN cjN dhpN mN hclL hmmL hmcL hcjL hdhL hmN hInvN =>
              hNextIter k1N flN chN st4 cnOk3 cnHi3 clgN mmaxN mcntN cjN dhpN mN
                hPt3 hPl3 hSp3 hPos3 hLv3 hMin3 hDf3 hCt3 hCnHi3L hCnOk3L hclL hmmL hmcL hcjL hdhL
                hCn3 hmN hInvN))
        have hCjRawOk : f64IsFinite cjRaw = true →
            ∀ z : Rat, loSat (P.lo jF) z → hiSat (P.hi jF) z → z ≠ 0 →
              (pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ z.abs) →
              P.xtVec θ jF * z ≤ P.penCoord jF z + f64ValRat cjRaw := fun hF z hlo hhi hnz hme => by
          refine (hCjFinSpec hF).2.2 (P.xtVec θ jF) z hDotEnc.1 hDotEnc.2 hlo hhi ?_
          by_cases hmef : pwq1HasMinEff st0.flags = true
          · exact Or.inr ⟨hnz, by rw [hDminEq, ite_eq_left hmef]; exact hme hmef⟩
          · exact Or.inl (by rw [hDminEq, ite_eq_right hmef, f64ValRat_zero])
        fsteps_straight
        refine pwq_wp_jnz_split (fun _ => ?_) (fun _ => hAfterCj cjRaw hCjRawOk)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hIsNInf => ?_) (fun _ => hAfterCj cjRaw hCjRawOk)
        have hEqNInf : cjRaw = ivNInfBits := (fcmpLeaf_eq_ninf_iff cjRaw).mp hIsNInf
        refine hAfterCj 0#64 fun _ z hlo hhi hnz hme => False.elim ?_
        have hnot := hCjNInfSpec hEqNInf z hlo hhi hnz
        by_cases hmef : pwq1HasMinEff st0.flags = true
        · rw [hDminEq, ite_eq_left hmef] at hnot; exact hnot (hme hmef)
        · rw [hDminEq, ite_eq_right hmef, f64ValRat_zero] at hnot; exact hnot (rat_abs_nonneg z))
      fsteps_straight
      refine wp_st_ld_i64 11 stL.pColNormOk (sep_ev2.mp hm2) rfl (by decide) rfl ?_
      rw [hPtL.2.2.2.2.1]
      fsteps_straight
      have hjCnOk : jBV.toNat < cnOkL.length := hL2L.symm ▸ Nat.lt_of_lt_of_le hjLt hStrGe
      refine head_wp_load rfl (pwq_loadVal_i8_bv hjCnOk (sep_ev5.mp hm2)) ?_
      fsteps_straight
      refine pwq_wp_jnz_split (fun _ => ?_) (fun hNotZero => ?_)
      · let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
        have hxColL : xCol.length = ps.n.toNat := hnEq.symm ▸ ev_col_take_len hVal.hxL hjLt
        fsteps_straight
        refine head_wp_call rfl (hNorm (ps.pX + jBV * ps.n * 8#64, ps.n, stPtr + 40#64,
          stPtr + 48#64, ()) m2 _ X ?_)
        refine ⟨xCol, stL.cert.tmp_lo, stL.cert.tmp_hi, _,
          ev_norm_split hVal.hxL hjLt hnEq hVal.hnM hpM hm2, hxColL, hn58,
          fun okN nLo nHi m3 hm3 hNOk => ?_⟩
        let st3 : BwenPwqStateStruct :=
          { stL with cert := { stL.cert with tmp_lo := nLo, tmp_hi := nHi } }
        have hm3Ev := ev_norm_rejoin hVal.hxL hjLt hnEq hVal.hnM hpM hm3
        refine pwq_wp_jnz_split (fun hokN => ?_) (fun _ =>
          ev_err_ret (st := st3) 1#64 hPtL hPlL hSpL hPosL hLvL hMinL hL1L hL2L hL3L hL4L hL5L
            hcj1L hdhp1L hm3Ev hErr)
        obtain ⟨_, _, _, hxFin', _, hnHiBd⟩ := hNOk hokN
        fsteps_straight
        refine wp_st_ld_f64 6 nHi (sep_ev2.mp hm3Ev) rfl (by decide) rfl ?_
        refine head_wp_call rfl (hSqrtHi (nHi, ()) m3 _ X fun cnHiB hSq => ?_)
        fsteps_straight
        refine pwq_wp_jnz_split (fun hCnFinB => ?_) (fun _ =>
          ev_err_ret (st := st3) 1#64 hPtL hPlL hSpL hPosL hLvL hMinL hL1L hL2L hL3L hL4L hL5L
            hcj1L hdhp1L hm3Ev hErr)
        have hCnF : f64IsFinite cnHiB = true :=
          (f64IsFinite_iff_expMask cnHiB).mpr (bne_iff_ne.mp hCnFinB)
        obtain ⟨_, _, hCnNN, hCnSq⟩ := hSq hCnF
        fsteps_straight
        refine wp_st_ld_i64 10 st3.pColNormHi (sep_ev2.mp hm3Ev) rfl (by decide) rfl ?_
        rw [hPtL.2.2.2.1]
        fsteps_straight
        have hsCnH := pwq_store_f64_bv (i := jBV) cnHiB (hL1L.symm ▸ hjLt) (sep_ev4.mp hm3Ev)
        refine head_wp_store (val := cnHiB) (addr := st0.pColNormHi + jBV * 8#64) rfl rfl hsCnH
          fun m4 hm4Raw => ?_
        let cnHi3 := cnHiL.set jBV.toNat cnHiB
        have hm4 : EvMem probPtr stPtr topPtr ps pb st0 st3 topR cnOkL cnHi3 clgL mmaxL mcntL
            cj1 dhp1 Rest m4 := sep_ev4.mpr hm4Raw
        fsteps_straight
        refine wp_st_ld_i64 11 st3.pColNormOk (sep_ev2.mp hm4) rfl (by decide) rfl ?_
        rw [hPtL.2.2.2.2.1]
        fsteps_straight
        have hsCnO := pwq_store_i8_bv (i := jBV) 1#8 hjCnOk (sep_ev5.mp hm4)
        refine head_wp_store (val := 1#8) (addr := st0.pColNormOk + jBV) rfl rfl hsCnO
          fun m5 hm5Raw => ?_
        let cnOk3 := cnOkL.set jBV.toNat 1#8
        have hm5 : EvMem probPtr stPtr topPtr ps pb st0 st3 topR cnOk3 cnHi3 clgL mmaxL mcntL
            cj1 dhp1 Rest m5 := sep_ev5.mpr hm5Raw
        have hXjFinP : ∀ i : Fin P.n, f64IsFinite (pb.xWs.getD (jF.val * P.n +
            i.val) 0#64) = true :=
          fun i => by
            have h := hxFin' ⟨i.val, hnEq.symm ▸ i.isLt⟩
            rwa [pwq_col_take_getD i.isLt] at h
        have hNormJ : normSq (P.col jF) ≤ f64ValRat nHi := by
          have hfn : ∀ (n' : Nat) (he : n' = P.n),
              normSq (fun i : Fin n' => f64ValRat (xCol.getD i.val 0#64)) = normSq (P.col jF) := by
            intro n' he; subst he
            congr 1; funext i; rw [pwq_col_take_getD i.isLt, hVal.hxVal i jF (hXjFinP i)]; rfl
          rwa [hfn ps.n.toNat hnEq] at hnHiBd
        refine hAfterCn st3 cnOk3 cnHi3 m5 hPtL hPlL hSpL hPosL hLvL hMinL hDfL hCtL
          (by simp [cnHi3, hL1L]) (by simp [cnOk3, hL2L]) ?_
          (by dsimp only [cnOk3]; rw [list_set_getD_eq _ _ _ _ _ hjCnOk]; simp) hm5
        intro k hkOk
        dsimp only [cnOk3] at hkOk; dsimp only [cnHi3]
        rw [list_set_getD_eq _ _ _ _ _ hjCnOk] at hkOk
        rw [list_set_getD_eq _ _ _ _ _ (hL1L.symm ▸ hjLt)]
        by_cases hkj : k.val = jBV.toNat
        · have hkf : k = jF := Fin.ext hkj; subst hkf
          dsimp only [jF]; simp only [↓reduceIte]
          exact ⟨hCnF, hCnNN, hXjFinP, pwq_r_tr hNormJ hCnSq⟩
        · simp only [hkj, ↓reduceIte] at hkOk ⊢; exact hCnL k hkOk
      · have hOkNe0 : cnOkL.getD jBV.toNat 0#8 ≠ 0#8 := by
          rw [← getElem_eq_getD cnOkL 0#8 hjCnOk rfl]
          exact pwq_bv8_ne_of_w32_ne (fun hz => by simp [hz] at hNotZero)
        exact hAfterCn stL cnOkL cnHiL m2 hPtL hPlL hSpL hPosL hLvL hMinL hDfL hCtL
          hL1L hL2L hCnL hOkNe0 hm2
    · have h1 : nd.raw jF = 1#8 := hastEq ▸ pwq_bv8_eq_of_w32_eq
        (Classical.byContradiction fun hne => Bool.noConfusion
          ((bne_iff_ne.mpr hne).symm.trans hEq1B))
      exact hNextIter k1 fl chL stL cnOkL cnHiL clgL mmaxL mcntL cj1 dhp1 m2
        hPtL hPlL hSpL hPosL hLvL hMinL hDfL hCtL hL1L hL2L hL3L hL4L hL5L hcj1L hdhp1L hCnL hm2
        (evScanInv_skip_fixed0 hjLt h1 hScan2)
  · have hjDone : jBV.toNat = P.p :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (hpEq ▸ pwq_ult_false_not_lt hjNot))
    rw [hjDone] at hScanL
    exact hkPost k1 fl chL stL cnOkL cnHiL clgL mmaxL mcntL cjL dhpL mL
      hPtL hPlL hSpL hPosL hLvL hMinL hDfL hL1L hL2L hL3L hL4L hL5L hL6L hL7L hCnL hScanL hmL

end

#assert_std3 ev_post_col_wp
#assert_std3 ev_col_ast_wp
#assert_std3 ev_col_loop_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.DualEvalHelpers
