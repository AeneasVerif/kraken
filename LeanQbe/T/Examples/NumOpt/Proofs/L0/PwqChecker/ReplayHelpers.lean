/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.ReplayHelpers`: Pure Pool/OBBT & Framing Helpers (`<= std3`)

Zero-`grind`, zero-`omega` helper lemmas supporting `Proofs/L0/PwqChecker/ReplayStream.lean`:
1. `PwqPtEq` transitivity & field projections, `PwqCertRo`/`PwqStepRo` lifts, and `BwenPwqState`
   loop-body / exit framing splits (`pwqStMem_split_rep`, `replay_unpSt`, `replay_packSt`).
2. `PwqPoolInv` initialization (`pwqPoolInv_init`) and Top-`M` pool insertion/update preservation
   (`pwqPoolInv_pool_insert`, `pwqObbt_poolInsert_top_mono`).
3. `PwqObbtBoxRefines` init, pool-monotonicity, tightening, and empty-stack transfer-back lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers (pairwise_iff_getD)
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit
  (exists_getD_of_mem getD_mem_of_lt insertSorted_length insertSorted_mem pairwise_take)
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

/-! ## 1. Pure `Nat` / `Rat` / `List` Micro-Kit (Zero `grind` / Zero `omega`) -/

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr (Rat.neg_le_neg h2))

private theorem r_sub_np {a b : Rat} (h : a ≤ b) : a - b ≤ 0 := by
  have h1 := r_sub_le h (Rat.le_refl (a := b))
  rwa [Rat.sub_self] at h1

private theorem list_getD_take_lt {α : Type} (xs : List α) (k i : Nat) (d : α) (hi : i < k) :
    (xs.take k).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

private theorem bv8_3_add_ne (g : Fin 64) :
    BitVec.ofNat 8 (3 + g.val) ≠ 0#8 ∧
    BitVec.ofNat 8 (3 + g.val) ≠ 1#8 ∧
    BitVec.ofNat 8 (3 + g.val) ≠ 2#8 := by
  have hlt : 3 + g.val < 256 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide)
  have hton : (BitVec.ofNat 8 (3 + g.val)).toNat = 3 + g.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg BitVec.toNat h; rw [hton] at this; exact absurd this (Nat.ne_of_gt (by
      exact Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_right 3 g.val)))
  · have := congrArg BitVec.toNat h; rw [hton] at this
    exact absurd this (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3)
      (Nat.le_add_right 3 g.val)))
  · have := congrArg BitVec.toNat h; rw [hton] at this
    exact absurd this (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3)
      (Nat.le_add_right 3 g.val)))

public section

theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)

theorem n_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

theorem n_le_align8 (x : Nat) : x ≤ bwenAlign8 x := by
  unfold bwenAlign8
  have h1 : (x + 7) / 8 * 8 + (x + 7) % 8 = x + 7 := Nat.div_add_mod' (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0 < 8))
  exact Nat.le_of_add_le_add_right (Nat.le_trans (Nat.le_of_eq h1.symm) (Nat.add_le_add_left h2 _))

/-! ## 2. `PwqPtEq`, `PwqCertRo` / `PwqStepRo`, & State Framing -/

theorem pwqPtEq_trans {a b c : BwenPwqStateStruct}
    (h1 : PwqPtEq a b) (h2 : PwqPtEq b c) : PwqPtEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
     h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem pt_pTmpBeta {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.pTmpBeta = b.pTmpBeta :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_pEffHi {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.pEffHi = b.pEffHi :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_flags {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.flags = b.flags :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_cardK {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.cardK = b.cardK :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_poolM {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.poolM = b.poolM :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_maxDepth {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.maxDepth = b.maxDepth :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_nComps {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.nComps = b.nComps :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_nEvents {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.nEvents = b.nEvents :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_stride {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.stride = b.stride :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_deltaMin {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.deltaMin = b.deltaMin :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_nCoeffHi {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.nCoeffHi = b.nCoeffHi :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pt_etaN {a b : BwenPwqStateStruct} (h : PwqPtEq a b) : a.etaN = b.etaN :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem pwqCertRo_lift {P R : Mem 64 → Prop} {m : Mem 64}
    {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : PwqCertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) ∧
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hro m2 h2
  refine ⟨⟨P ⋆ Rl, by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRl⟩; fperm h⟩,
    fun hcd => ?_,
    ⟨P ⋆ Rw, by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩; fperm h⟩⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩; fperm h⟩

theorem pwqCertRo_to_stepRo {flags lam0Ptr compPtr certWPtr : BitVec 64}
    {lam0Ws compWs certWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : PwqCertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R) :
    PwqStepRo flags compPtr certWPtr compWs certWs R :=
  fun mR hmR => let x := h mR hmR; ⟨x.2.1, x.2.2⟩

theorem pwqStepRo_lift {P R : Mem 64 → Prop} {m : Mem 64}
    {flags compPtr certWPtr : BitVec 64} {compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hro : PwqStepRo flags compPtr certWPtr compWs certWs R) :
    (pwq1HasCompDist flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m) ∧
    (∃ Rw, (array64 certWPtr certWs ⋆ Rw) m) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨hC, ⟨Rw, hRw⟩⟩ := hro m2 h2
  refine ⟨fun hcd => ?_,
    ⟨P ⋆ Rw, by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRw⟩; fperm h⟩⟩
  obtain ⟨Rc, hRc⟩ := hC hcd
  exact ⟨P ⋆ Rc, by have h := sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRc⟩; fperm h⟩

@[expose] def pwqStList (s : BwenPwqStateStruct) : List (BitVec 64) :=
  [s.cert.certified, s.cert.D_lo, s.cert.P_hi, s.cert.gap_hi, s.cert.err_code,
   s.cert.tmp_lo, s.cert.tmp_hi,
   s.pPoolPHi, s.pPoolBeta, s.pWork2n, s.pColNormHi, s.pColNormOk,
   s.pStackAssign, s.pStackMm, s.pClG, s.pMpMax, s.pMpCnt,
   s.pCjBuf, s.pDhpBuf, s.pTmpBeta, s.pEffHi,
   s.flags, s.cardK, s.poolM, s.maxDepth, s.nComps, s.nEvents,
   s.stride, s.poolLen, s.sp, s.curPos, s.leavesChecked,
   s.deltaMin, s.nCoeffHi, s.etaN, s.minDLo, s.curDualFit, s.curCtHi]

theorem pwqStList_eq (s : BwenPwqStateStruct) : s.toWords = pwqStList s := rfl

@[expose] def repStShield (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo] ⋆
    cell64 (stPtr + 24#64) st.cert.gap_hi ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf] ⋆
    array64 (stPtr + 160#64) [st.pEffHi, st.flags, st.cardK] ⋆
    array64 (stPtr + 192#64) [st.maxDepth, st.nComps] ⋆
    cell64 (stPtr + 216#64) st.stride ⋆
    array64 (stPtr + 256#64) [st.deltaMin, st.nCoeffHi, st.etaN] ⋆
    array64 (stPtr + 288#64) [st.curDualFit, st.curCtHi])

abbrev repStCells (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (errC sp' curP' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 16#64) st.cert.P_hi ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 152#64) st.pTmpBeta ⋆ cell64 (stPtr + 184#64) st.poolM ⋆
  cell64 (stPtr + 208#64) st.nEvents ⋆ cell64 (stPtr + 224#64) st.poolLen ⋆
  cell64 (stPtr + 232#64) sp' ⋆ cell64 (stPtr + 240#64) curP' ⋆
  cell64 (stPtr + 248#64) st.leavesChecked ⋆ cell64 (stPtr + 280#64) st.minDLo ⋆
  repStShield stPtr st

fc_unfold repStCells

@[expose] def repBufShield (ps : BwenPwqProbStruct) (pb : PwqProbBufs)
    (st : BwenPwqStateStruct) (sb : PwqBufs) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st.pPoolPHi sb.poolPHiWs ⋆ array64 st.pPoolBeta sb.poolBetaWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array64 st.pColNormHi sb.colNormHiWs ⋆
    array (t := i8) st.pColNormOk sb.colNormOkBs ⋆
    array64 st.pClG sb.clGWs ⋆ array64 st.pMpMax sb.mpMaxWs ⋆ array64 st.pMpCnt sb.mpCntWs ⋆
    array64 st.pCjBuf sb.cjWs ⋆ array64 st.pDhpBuf sb.dhpWs ⋆ array64 st.pTmpBeta sb.tmpBetaWs)

theorem pwqStMem_split_rep (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st =
      repStCells stPtr st st.cert.err_code st.sp st.curPos := by
  unfold BwenPwqStateMem repStCells repStShield Shield
  rw [pwqStList_eq]; unfold pwqStList
  let a0 := [st.cert.certified, st.cert.D_lo]
  let a1 := [st.cert.P_hi]
  let a2 := [st.cert.gap_hi]
  let a3 := [st.cert.err_code]
  let a4 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk]
  let a5 := [st.pStackAssign, st.pStackMm]
  let a6 := [st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf]
  let a7 := [st.pTmpBeta]
  let a8 := [st.pEffHi, st.flags, st.cardK]
  let a9 := [st.poolM]
  let a10 := [st.maxDepth, st.nComps]
  let a11 := [st.nEvents]
  let a12 := [st.stride]
  let a13 := [st.poolLen, st.sp, st.curPos, st.leavesChecked]
  let a14 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a15 := [st.minDLo]
  let a16 := [st.curDualFit, st.curCtHi]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++
    a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15 ++ a16) = _
  repeat rw [array64_append]
  have hl : a0.length = 2 ∧ a1.length = 1 ∧ a2.length = 1 ∧ a3.length = 1 ∧ a4.length = 7 ∧
      a5.length = 2 ∧ a6.length = 5 ∧ a7.length = 1 ∧ a8.length = 3 ∧ a9.length = 1 ∧
      a10.length = 2 ∧ a11.length = 1 ∧ a12.length = 1 ∧ a13.length = 4 ∧ a14.length = 3 ∧
      a15.length = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5))) a7 =
      cell64 (stPtr + 152#64) st.pTmpBeta :=
    by change (cell64 (stPtr + 152#64) st.pTmpBeta ⋆ emp) = _; rw [sep_emp]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5 + 1 + 3))) a9 =
      cell64 (stPtr + 184#64) st.poolM :=
    by change (cell64 (stPtr + 184#64) st.poolM ⋆ emp) = _; rw [sep_emp]
  have hc11 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5 + 1 + 3 + 1 + 2)))
      a11 = cell64 (stPtr + 208#64) st.nEvents :=
    by change (cell64 (stPtr + 208#64) st.nEvents ⋆ emp) = _; rw [sep_emp]
  have hc12 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5 + 1 + 3 + 1 + 2 +
      1))) a12 = cell64 (stPtr + 216#64) st.stride :=
    by change (cell64 (stPtr + 216#64) st.stride ⋆ emp) = _; rw [sep_emp]
  have hc13 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5 + 1 + 3 + 1 + 2 +
      1 + 1))) a13 = (cell64 (stPtr + 224#64) st.poolLen ⋆ cell64 (stPtr + 232#64) st.sp ⋆
      cell64 (stPtr + 240#64) st.curPos ⋆ cell64 (stPtr + 248#64) st.leavesChecked) := by
    change (cell64 (stPtr + 224#64) st.poolLen ⋆ (cell64 (stPtr + 224#64 + 8#64) st.sp ⋆
      (cell64 (stPtr + 224#64 + 8#64 + 8#64) st.curPos ⋆
        (cell64 (stPtr + 224#64 + 8#64 + 8#64 + 8#64) st.leavesChecked ⋆ emp)))) = _
    rw [sep_emp, show stPtr + 224#64 + 8#64 = stPtr + 232#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sep_assoc]
  have hc15 : array64 (stPtr + BitVec.ofNat 64 (8 * (2 + 1 + 1 + 1 + 7 + 2 + 5 + 1 + 3 + 1 + 2 +
      1 + 1 + 4 + 3))) a15 = cell64 (stPtr + 280#64) st.minDLo :=
    by change (cell64 (stPtr + 280#64) st.minDLo ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc2, hc3, hc5, hc7, hc9, hc11, hc12, hc13, hc15]
  change (array64 stPtr a0 ⋆ _ ⋆ _ ⋆ _ ⋆ array64 (stPtr + 40#64) a4 ⋆ _ ⋆
    array64 (stPtr + 112#64) a6 ⋆ _ ⋆ array64 (stPtr + 160#64) a8 ⋆ _ ⋆
    array64 (stPtr + 192#64) a10 ⋆ _ ⋆ _ ⋆ _ ⋆ array64 (stPtr + 256#64) a14 ⋆ _ ⋆
    array64 (stPtr + 288#64) a16) = _
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

theorem pwqStMem_join_rep (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (errC sp' curP' : BitVec 64) :
    repStCells stPtr st errC sp' curP' =
      BwenPwqStateMem stPtr
        { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curP' } :=
  (pwqStMem_split_rep stPtr
    { st with cert := { st.cert with err_code := errC }, sp := sp', curPos := curP' }).symm

theorem replay_unpSt {probPtr stPtr : BitVec 64} {ps : BwenPwqProbStruct}
    {pb : PwqProbBufs} {R : Mem 64 → Prop} (stA : BwenPwqStateStruct) (sbA : PwqBufs)
    (mA : Mem 64) (hmA : (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr stA sbA ⋆ R) mA) :
    (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      repStCells stPtr stA stA.cert.err_code stA.sp stA.curPos ⋆
      array (t := i8) stA.pStackAssign sbA.stackAssignBs ⋆
      array64 stA.pStackMm sbA.stackMmWs ⋆
      repBufShield ps pb stA sbA ⋆ R) mA := by
  unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem at hmA
  rw [pwqStMem_split_rep] at hmA; unfold repBufShield Shield; fperm hmA

theorem replay_packSt {probPtr stPtr : BitVec 64} {ps : BwenPwqProbStruct}
    {pb : PwqProbBufs} {R : Mem 64 → Prop} (stA : BwenPwqStateStruct) (sbA : PwqBufs)
    (errC sp' curP' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (mA : Mem 64)
    (hmA : (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
        ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      repStCells stPtr stA errC sp' curP' ⋆
      array (t := i8) stA.pStackAssign sa' ⋆ array64 stA.pStackMm mm' ⋆
      repBufShield ps pb stA sbA ⋆ R) mA) :
    (PwqProbMem probPtr ps pb ⋆
      PwqStateMem stPtr
        { stA with cert := { stA.cert with err_code := errC }, sp := sp', curPos := curP' }
        { sbA with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) mA := by
  unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem
  rw [← pwqStMem_join_rep stPtr stA errC sp' curP']
  unfold repBufShield Shield at hmA; fperm hmA

/-! ## 3. Pure `PwqObbtBoxRefines` & `PwqPoolInv` Lemmas -/

private theorem pwqHiOptLe_refl (a : Option Rat) : pwqHiOptLe a a := by
  cases a with
  | none => trivial
  | some _ => exact Rat.le_refl

private theorem pwqHiOptLe_trans {a b c : Option Rat}
    (h1 : pwqHiOptLe a b) (h2 : pwqHiOptLe b c) : pwqHiOptLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [pwqHiOptLe] at h1 h2 ⊢ <;>
    first | trivial | exact False.elim h1 | exact False.elim h2 | exact Rat.le_trans h1 h2

private theorem hiSat_of_pwqHiOptLe {a b : Option Rat} {z : Rat}
    (hle : pwqHiOptLe a b) (ha : hiSat a z) : hiSat b z := by
  cases a <;> cases b <;> simp only [pwqHiOptLe, hiSat] at hle ha ⊢ <;>
    first | trivial | exact False.elim hle | exact Rat.le_trans ha hle

private theorem pwqUnifiedProbWithHi_boxFeas_imp {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    (hle : ∀ j, pwqHiOptLe (hi' j) (P.hi j)) {β : RVec P.p}
    (hβ : (pwqUnifiedProbWithHi P hi' hbox').BoxFeas β) : P.BoxFeas β :=
  fun j => ⟨(hβ j).1, hiSat_of_pwqHiOptLe (hle j) (hβ j).2⟩

private theorem pwqUnifiedProbWithHi_feas_imp {P : UnifiedProb} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    {flags : BitVec 64} {K : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    (hle : ∀ j, pwqHiOptLe (hi' j) (P.hi j)) {β : RVec P.p}
    (hβ : PwqFeas (pwqUnifiedProbWithHi P hi' hbox') flags K dmin compId β) :
    PwqFeas P flags K dmin compId β :=
  ⟨pwqUnifiedProbWithHi_boxFeas_imp hle hβ.1, hβ.2⟩

theorem pwqUnifiedProbWithHi_validProb {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {nComps : Nat} {compId : Fin P.p → Nat}
    {hi' : Fin P.p → Option Rat} {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    (hval : PwqValidProb P ch lam0 flags nComps compId)
    (hzero' : ∀ j, hiSat (hi' j) 0) :
    PwqValidProb (pwqUnifiedProbWithHi P hi' hbox') ch lam0 flags nComps compId :=
  ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1,
    fun j => ⟨(hval.2.2.2.2.1 j).1, hzero' j, (hval.2.2.2.2.1 j).2.2⟩, hval.2.2.2.2.2⟩

theorem pwqObbtBoxRefines_init {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K nComps M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hval : PwqValidProb P ch lam0 flags nComps compId) :
    PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool tol P.hi :=
  ⟨fun j => ⟨pwqHiOptLe_refl (P.hi j), (hval.2.2.2.2.1 j).2.1⟩,
    fun _ hβ => Or.inl fun j => (hβ.1 j).2⟩

theorem pwqObbtBoxRefines_pool_mono {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool pool' : TopMPool P.p} {hi' : Fin P.p → Option Rat}
    (href : PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool tol hi')
    (hmono : pool.len = M → 0 < M → pool'.len = M ∧ pool'.pHi (M - 1) ≤ pool.pHi (M - 1)) :
    PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool' tol hi' := by
  refine ⟨href.1, fun β hβ => ?_⟩
  rcases href.2 β hβ with hhi | ⟨hfull, hMpos, hcut⟩
  · exact Or.inl hhi
  · have ⟨hfull', hle'⟩ := hmono hfull hMpos
    exact Or.inr ⟨hfull', hMpos, Rat.le_trans (r_sub_le hle' Rat.le_refl) hcut⟩

theorem pwqObbtBoxRefines_step {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {hi1 hi2 : Fin P.p → Option Rat}
    {hbox1 : ∀ j, optBoundLe (P.lo j) (hi1 j) = true}
    (htol : 0 ≤ tol)
    (href1 : PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool tol hi1)
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hhi2 : ∀ j : Fin P.p, pwqHiOptLe (hi2 j) (hi1 j) ∧ hiSat (hi2 j) 0)
    (hstep : ∀ β : RVec P.p,
      (pwqUnifiedProbWithHi P hi1 hbox1).BoxFeas β →
      pwqL0Obj P ch lam0 β ≤ pool.pHi (M - 1) →
      ∀ j : Fin P.p, hiSat (hi2 j) (β j)) :
    PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool tol hi2 := by
  refine ⟨fun j => ⟨pwqHiOptLe_trans (hhi2 j).1 (href1.1 j).1, (hhi2 j).2⟩, fun β hβ => ?_⟩
  rcases href1.2 β hβ with hhi1 | hcut
  · by_cases hle : pwqL0Obj P ch lam0 β ≤ pool.pHi (M - 1)
    · exact Or.inl (hstep β (fun j => ⟨(hβ.1 j).1, hhi1 j⟩) hle)
    · have hlt : pool.pHi (M - 1) < pwqL0Obj P ch lam0 β := Rat.not_le.mp hle
      exact Or.inr ⟨hfull, hMpos, Rat.le_trans (r_sub_np (Rat.le_of_lt hlt)) htol⟩
  · exact Or.inr hcut

theorem pwqObbt_poolInv_tighten {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {hi1 hi2 : Fin P.p → Option Rat}
    {hbox1 : ∀ j, optBoundLe (P.lo j) (hi1 j) = true}
    {hbox2 : ∀ j, optBoundLe (P.lo j) (hi2 j) = true}
    {stack : List (PwqNode P.p)}
    (hinv1 : PwqPoolInv (pwqUnifiedProbWithHi P hi1 hbox1) ch lam0 flags K dmin compId M pool tol
      stack)
    (hfull : pool.len = M) (hMpos : 0 < M)
    (hle : ∀ j : Fin P.p, pwqHiOptLe (hi2 j) (hi1 j))
    (hstep : ∀ β : RVec P.p,
      (pwqUnifiedProbWithHi P hi1 hbox1).BoxFeas β →
      pwqL0Obj P ch lam0 β ≤ pool.pHi (M - 1) →
      ∀ j : Fin P.p, hiSat (hi2 j) (β j)) :
    PwqPoolInv (pwqUnifiedProbWithHi P hi2 hbox2) ch lam0 flags K dmin compId M pool tol stack := by
  refine ⟨⟨hinv1.1.1, fun a ha => ?_, hinv1.1.2.2.1, hinv1.1.2.2.2⟩,
    hinv1.2.1, fun β hβ => ?_⟩
  · have ⟨hFa, hObjA⟩ := hinv1.1.2.1 a ha
    have haM : a < M := hfull ▸ ha
    have hMLt : M - 1 < pool.len := by rw [hfull]; exact Nat.sub_lt hMpos Nat.zero_lt_one
    have hLeM : pool.pHi a ≤ pool.pHi (M - 1) :=
      hinv1.1.2.2.2 a (M - 1) (Nat.le_sub_one_of_lt haM) hMLt
    have hObjM : pwqL0Obj P ch lam0 (pool.beta a) ≤ pool.pHi (M - 1) := Rat.le_trans hObjA hLeM
    have hBox2 : (pwqUnifiedProbWithHi P hi2 hbox2).BoxFeas (pool.beta a) :=
      fun j => ⟨(hFa.1 j).1, hstep (pool.beta a) hFa.1 hObjM j⟩
    exact ⟨⟨hBox2, hFa.2⟩, hObjA⟩
  · exact hinv1.2.2 β ⟨fun j => ⟨(hβ.1 j).1, hiSat_of_pwqHiOptLe (hle j) (hβ.1 j).2⟩, hβ.2⟩

theorem pwqObbt_poolInv_transfer_back {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} {hi' : Fin P.p → Option Rat}
    {hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true}
    (href : PwqObbtBoxRefines P ch lam0 flags K dmin compId M pool tol hi')
    (hinv' : PwqPoolInv (pwqUnifiedProbWithHi P hi' hbox') ch lam0 flags K dmin compId M pool tol
      []) :
    PwqPoolInv P ch lam0 flags K dmin compId M pool tol [] := by
  refine ⟨⟨hinv'.1.1, fun a ha => ?_, hinv'.1.2.2.1, hinv'.1.2.2.2⟩,
    hinv'.2.1, fun β hβ => ?_⟩
  · have ⟨hFa, hOa⟩ := hinv'.1.2.1 a ha
    exact ⟨pwqUnifiedProbWithHi_feas_imp (fun j => (href.1 j).1) hFa, hOa⟩
  · rcases href.2 β hβ with hhi | hcut
    · exact hinv'.2.2 β ⟨fun j => ⟨(hβ.1 j).1, hhi j⟩, hβ.2⟩
    · exact Or.inr (Or.inr hcut)

theorem pwqPoolInv_init (P : UnifiedProb) (ch : PwqChannels P.n) (lam0 : RVec P.p)
    (flags : BitVec 64) (K : Nat) (dmin : Rat) (compId : Fin P.p → Nat) (M : Nat) (tol : Rat) :
    PwqPoolInv P ch lam0 flags K dmin compId M TopMPool.empty tol [pwqRootNode P.p] := by
  refine ⟨⟨Nat.zero_le _, (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h)⟩,
    (fun nd hnd => ?_), (fun β _ => Or.inr (Or.inl ⟨pwqRootNode P.p, List.Mem.head _, ?_⟩))⟩
  · simp only [List.mem_singleton] at hnd; subst hnd
    exact ⟨fun _ => Or.inl rfl, fun _ g _ _ h1 _ => False.elim ((bv8_3_add_ne g).1 h1.symm)⟩
  · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun g h => ?_⟩
    have hz : (((0#64 : BitVec 64) >>> g.val) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    dsimp only [pwqRootNode] at h; rw [hz] at h; cases h

/-! ## 4. Top-`M` Pool Insertion / Update Preservation (Zero `grind` / Zero `omega`) -/

private theorem pwq_insertSorted_sorted {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) :
    (insertSorted e l).Pairwise (fun a b => a.pHi ≤ b.pHi) := by
  induction l with
  | nil => simp [insertSorted]
  | cons hd tl ih =>
    cases hs with
    | cons hhd htl =>
      unfold insertSorted; split
      · rename_i hle
        refine List.Pairwise.cons ?_ (List.Pairwise.cons hhd htl)
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hyt
        · exact hle
        · exact Rat.le_trans hle (hhd y hyt)
      · rename_i hgt
        refine List.Pairwise.cons ?_ (ih htl)
        intro y hy; rw [insertSorted_mem] at hy
        rcases hy with rfl | hyt
        · exact Rat.le_of_lt (Rat.not_le.mp hgt)
        · exact hhd y hyt

private theorem pwq_insertSorted_distinct {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hd : l.Pairwise (fun a b => ¬ suppEq a.beta b.beta))
    (hne : ∀ x ∈ l, ¬ suppEq e.beta x.beta) :
    (insertSorted e l).Pairwise (fun a b => ¬ suppEq a.beta b.beta) := by
  induction l with
  | nil => simp [insertSorted]
  | cons h tl ih =>
    cases hd with
    | cons hh htl =>
      unfold insertSorted; split
      · exact List.Pairwise.cons hne (List.Pairwise.cons hh htl)
      · refine List.Pairwise.cons ?_ (ih htl (fun x hx => hne x (List.mem_cons_of_mem _ hx)))
        intro y hy; rw [insertSorted_mem] at hy
        rcases hy with rfl | hyt
        · exact fun hs => hne h (List.mem_cons_self ..) (suppEq_symm hs)
        · exact hh y hyt

private theorem pwq_removeAt_length {α : Type} : ∀ (idx : Nat) (l : List α),
    idx < l.length → (removeAt idx l).length + 1 = l.length
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | idx + 1, _ :: tl, h => by
    simp only [removeAt, List.length_cons]
    exact congrArg (· + 1) (pwq_removeAt_length idx tl (Nat.lt_of_succ_lt_succ h))

private theorem pwq_removeAt_mem_subset {α : Type} : ∀ (idx : Nat) (l : List α) (x : α),
    x ∈ removeAt idx l → x ∈ l
  | _, [], _, hx => by simp [removeAt] at hx
  | 0, _ :: _, _, hx => List.mem_cons_of_mem _ hx
  | idx + 1, _ :: tl, x, hx => by
    simp only [removeAt, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (pwq_removeAt_mem_subset idx tl x htl)

private theorem pwq_removeAt_pairwise {α : Type} {R : α → α → Prop} :
    ∀ (idx : Nat) {l : List α}, l.Pairwise R → (removeAt idx l).Pairwise R
  | _, [], _ => by simp [removeAt]
  | 0, _ :: _, List.Pairwise.cons _ htl => htl
  | idx + 1, _ :: tl, List.Pairwise.cons hh htl =>
    List.Pairwise.cons (fun y hy => hh y (pwq_removeAt_mem_subset idx tl y hy))
      (pwq_removeAt_pairwise idx htl)

private theorem pwq_removeAt_mem_of_ne {α : Type} :
    ∀ (l : List α) (d : α) (idx a : Nat), a < l.length → a ≠ idx →
      l.getD a d ∈ removeAt idx l
  | [], _, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, hne => absurd rfl hne
  | _ :: tl, d, 0, a + 1, ha, _ => by
    simp only [removeAt, List.getD_cons_succ]
    have ha' : a < tl.length := Nat.lt_of_succ_lt_succ ha
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha']; exact List.getElem_mem ha'
  | _ :: _, _, _ + 1, 0, _, _ => by simp [removeAt]
  | _ :: tl, d, idx + 1, a + 1, ha, hne => by
    simp only [removeAt, List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (pwq_removeAt_mem_of_ne tl d idx a
      (Nat.lt_of_succ_lt_succ ha) (fun h => hne (congrArg (· + 1) h)))

private theorem pwq_removeAt_getD {α : Type} (d : α) :
    ∀ (l : List α) (i k : Nat), k < (removeAt i l).length →
      (removeAt i l).getD k d = l.getD (if k < i then k else k + 1) d
  | [], _, _, hk => by simp [removeAt] at hk
  | _ :: _, 0, _, _ => by simp [removeAt]
  | _ :: _, _ + 1, 0, _ => by simp [removeAt]
  | _ :: tl, i' + 1, k' + 1, hk => by
    simp only [removeAt, List.getD_cons_succ]
    have hk' : k' < (removeAt i' tl).length := Nat.lt_of_succ_lt_succ hk
    rw [pwq_removeAt_getD d tl i' k' hk']
    by_cases hlt : k' < i'
    · simp only [hlt, Nat.succ_lt_succ hlt, ↓reduceIte]; rfl
    · have hns : ¬ (k' + 1 < i' + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
      simp only [hlt, hns, ↓reduceIte]; rfl

private theorem pwq_insertSorted_take_exact {p : Nat} (e : TopMEntry p) (l : List (TopMEntry p))
    (hs : l.Pairwise (fun a b => a.pHi ≤ b.pHi)) (M : Nat) (hM : 0 < M) (hfull : l.length = M)
    (hlt : e.pHi < (l.getD (M - 1) (defaultTopMEntry p)).pHi) :
    e ∈ (insertSorted e l).take M ∧
    ∀ x ∈ l, x ∈ (insertSorted e l).take M ∨ (l.getD (M - 1) (defaultTopMEntry p)).pHi ≤ x.pHi := by
  have hlen : (insertSorted e l).length = M + 1 := by rw [insertSorted_length, hfull]
  have hs' := pwq_insertSorted_sorted e l hs
  have hmem_e : e ∈ insertSorted e l := (insertSorted_mem e e l).mpr (Or.inl rfl)
  rcases exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hmem_e with ⟨ie, hie, hget_e⟩
  have hie_lt : ie < M := by
    refine Classical.byContradiction fun hge => ?_
    have hie_eq : ie = M :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hie hlen)) (Nat.not_lt.mp hge)
    have hall : ∀ y ∈ l, y.pHi ≤ e.pHi := by
      intro y hy
      have hym : y ∈ insertSorted e l := (insertSorted_mem e y l).mpr (Or.inr hy)
      rcases exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hym with ⟨iy, hiy, hget_y⟩
      by_cases hlt_y : iy < ie
      · have h := (pairwise_iff_getD _ _ (defaultTopMEntry p)).mp hs' iy ie hlt_y hie
        rwa [hget_y, hget_e] at h
      · have heq_y : iy = ie :=
          Nat.le_antisymm (hie_eq ▸ Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hiy hlen))
            (Nat.not_lt.mp hlt_y)
        rw [← hget_y, heq_y, hget_e]; exact Rat.le_refl
    have hMl : M - 1 < l.length := hfull.symm ▸ Nat.sub_lt hM Nat.zero_lt_one
    exact Rat.not_le.mpr hlt (hall _ (getD_mem_of_lt l (defaultTopMEntry p) hMl))
  have htakeLen : ((insertSorted e l).take M).length = M :=
    List.length_take_of_le (hlen ▸ Nat.le_succ M)
  refine ⟨?_, ?_⟩
  · have htk : ((insertSorted e l).take M).getD ie (defaultTopMEntry p) = e := by
      rw [list_getD_take_lt _ _ _ _ hie_lt, hget_e]
    have hmem := getD_mem_of_lt ((insertSorted e l).take M) (defaultTopMEntry p)
      (htakeLen.symm ▸ hie_lt)
    rwa [htk] at hmem
  · intro x hx
    have hxm : x ∈ insertSorted e l := (insertSorted_mem e x l).mpr (Or.inr hx)
    rcases exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hxm with ⟨ix, hix, hget_x⟩
    by_cases hltM : ix < M
    · left
      have htk : ((insertSorted e l).take M).getD ix (defaultTopMEntry p) = x := by
        rw [list_getD_take_lt _ _ _ _ hltM, hget_x]
      have hmem := getD_mem_of_lt ((insertSorted e l).take M) (defaultTopMEntry p)
        (htakeLen.symm ▸ hltM)
      rwa [htk] at hmem
    · right
      have hix_eq : ix = M :=
        Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hix hlen)) (Nat.not_lt.mp hltM)
      have hlast_m : l.getD (M - 1) (defaultTopMEntry p) ∈ insertSorted e l :=
        (insertSorted_mem e _ l).mpr (Or.inr
          (getD_mem_of_lt l _ (hfull.symm ▸ Nat.sub_lt hM Nat.zero_lt_one)))
      rcases exists_getD_of_mem (insertSorted e l) (defaultTopMEntry p) hlast_m with ⟨il, hil,
        hget_l⟩
      by_cases hlt_l : il < ix
      · have h := (pairwise_iff_getD _ _ (defaultTopMEntry p)).mp hs' il ix hlt_l hix
        rwa [hget_l, hget_x] at h
      · have heq_l : il = ix :=
          Nat.le_antisymm (hix_eq ▸ Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hil hlen))
            (Nat.not_lt.mp hlt_l)
        rw [← hget_l, heq_l, hget_x]; exact Rat.le_refl

private theorem pwq_poolValid_to_pairwise {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p} (hv : PwqPoolValid P ch lam0 flags K dmin compId M pool) :
    pool.entries.Pairwise (fun a b => ¬ suppEq a.beta b.beta) ∧
    pool.entries.Pairwise (fun a b => a.pHi ≤ b.pHi) :=
  ⟨(pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mpr fun i j hij hj =>
      hv.2.2.1 i j (Nat.lt_trans hij hj) hj (Nat.ne_of_lt hij),
   (pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mpr fun i j hij hj =>
      hv.2.2.2 i j (Nat.le_of_lt hij) hj⟩

private theorem pwq_poolValid_of_pairwise {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0 : RVec P.p} {flags : BitVec 64} {K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {pool : TopMPool P.p}
    (hlen : pool.len ≤ M)
    (hmem : ∀ x ∈ pool.entries, PwqFeas P flags K dmin compId x.beta ∧
      pwqL0Obj P ch lam0 x.beta ≤ x.pHi)
    (hdist : pool.entries.Pairwise (fun a b => ¬ suppEq a.beta b.beta))
    (hsort : pool.entries.Pairwise (fun a b => a.pHi ≤ b.pHi)) :
    PwqPoolValid P ch lam0 flags K dmin compId M pool := by
  refine ⟨hlen, fun a ha => hmem _ (getD_mem_of_lt _ _ ha), ?_, ?_⟩
  · intro a b ha hb hne
    by_cases hlt : a < b
    · exact (pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hdist a b hlt hb
    · have hgt : b < a := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm
      exact fun hs =>
        (pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hdist b a hgt ha (suppEq_symm hs)
  · intro a b hab hb
    by_cases heq : a = b
    · subst heq; exact Rat.le_refl
    · exact (pairwise_iff_getD _ _ (defaultTopMEntry P.p)).mp hsort a b
        (Nat.lt_of_le_of_ne hab heq) hb

theorem pwqObbt_poolInsert_top_mono {p M : Nat} {oldPool newPool : TopMPool p}
    {e : TopMEntry p}
    (hsort : ∀ a b, a ≤ b → b < oldPool.len → oldPool.pHi a ≤ oldPool.pHi b)
    (hstep :
      (newPool = oldPool ∧
        ((∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ oldPool.pHi idx ≤ e.pHi) ∨
         ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
           oldPool.len = M ∧ oldPool.pHi (M - 1) ≤ e.pHi))) ∨
      (∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ e.pHi < oldPool.pHi idx ∧
        newPool = poolUpdateSameSupp oldPool idx e) ∨
      ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
        (oldPool.len < M ∨ (oldPool.len = M ∧ e.pHi < oldPool.pHi (M - 1))) ∧
        newPool = poolInsertDistinct M oldPool e))
    (hfull : oldPool.len = M) (hMpos : 0 < M) :
    newPool.len = M ∧ newPool.pHi (M - 1) ≤ oldPool.pHi (M - 1) := by
  have hM1Lt : M - 1 < M := Nat.sub_lt hMpos Nat.zero_lt_one
  rcases hstep with ⟨rfl, _⟩ | ⟨idx, hidx, _, hlt, rfl⟩ | ⟨_, hcap, rfl⟩
  · exact ⟨hfull, Rat.le_refl⟩
  · have hremL : (removeAt idx oldPool.entries).length + 1 = M :=
      (pwq_removeAt_length idx oldPool.entries hidx).trans hfull
    have hnewL : (poolUpdateSameSupp oldPool idx e).len = M := by
      unfold poolUpdateSameSupp TopMPool.len; rw [insertSorted_length, hremL]
    refine ⟨hnewL, ?_⟩
    have hmemL : (poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p) ∈
        insertSorted e (removeAt idx oldPool.entries) :=
      getD_mem_of_lt _ _ (by
        change M - 1 < (poolUpdateSameSupp oldPool idx e).len
        rw [hnewL]; exact hM1Lt)
    rw [insertSorted_mem] at hmemL
    rcases hmemL with heq | hmemR
    · change ((poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
      rw [heq]
      exact Rat.le_trans (Rat.le_of_lt hlt)
        (hsort idx (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ hidx)) (hfull.symm ▸ hM1Lt))
    · rcases exists_getD_of_mem oldPool.entries (defaultTopMEntry p)
          (pwq_removeAt_mem_subset idx _ _ hmemR) with ⟨b, hb, hgb⟩
      change ((poolUpdateSameSupp oldPool idx e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
      rw [← hgb]
      exact hsort b (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ hb)) (hfull.symm ▸ hM1Lt)
  · rcases hcap with hltM | ⟨_, hlt⟩
    · exact absurd hfull (Nat.ne_of_lt hltM)
    · have hlenI : (insertSorted e oldPool.entries).length = M + 1 := by
        rw [insertSorted_length]; exact congrArg (· + 1) hfull
      have hnewL : (poolInsertDistinct M oldPool e).len = M := by
        unfold poolInsertDistinct TopMPool.len
        exact List.length_take_of_le (hlenI ▸ Nat.le_succ M)
      refine ⟨hnewL, ?_⟩
      have hmemL : (poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p) ∈
          insertSorted e oldPool.entries :=
        List.mem_of_mem_take (getD_mem_of_lt _ _
          (by change M - 1 < (poolInsertDistinct M oldPool e).len; rw [hnewL]; exact hM1Lt))
      rw [insertSorted_mem] at hmemL
      rcases hmemL with heq | hmemO
      · change ((poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
        rw [heq]; exact Rat.le_of_lt hlt
      · rcases exists_getD_of_mem oldPool.entries (defaultTopMEntry p) hmemO with ⟨b, hb, hgb⟩
        change ((poolInsertDistinct M oldPool e).entries.getD (M - 1) (defaultTopMEntry p)).pHi ≤ _
        rw [← hgb]
        exact hsort b (M - 1) (Nat.le_sub_one_of_lt (hfull ▸ hb)) (hfull.symm ▸ hM1Lt)

theorem pwqPoolInv_pool_insert {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {flags : BitVec 64} {K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat}
    {oldPool newPool : TopMPool P.p} {stack : List (PwqNode P.p)} {e : TopMEntry P.p}
    (hM : 0 < M)
    (hinv : PwqPoolInv P ch lam0 flags K dmin compId M oldPool tol stack)
    (hfeas : PwqFeas P flags K dmin compId e.beta)
    (hobj : pwqL0Obj P ch lam0 e.beta ≤ e.pHi)
    (hstep :
      (newPool = oldPool ∧
        ((∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ oldPool.pHi idx ≤ e.pHi) ∨
         ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
           oldPool.len = M ∧ oldPool.pHi (M - 1) ≤ e.pHi))) ∨
      (∃ idx < oldPool.len, suppEq e.beta (oldPool.beta idx) ∧ e.pHi < oldPool.pHi idx ∧
        newPool = poolUpdateSameSupp oldPool idx e) ∨
      ((∀ idx < oldPool.len, ¬ suppEq e.beta (oldPool.beta idx)) ∧
        (oldPool.len < M ∨ (oldPool.len = M ∧ e.pHi < oldPool.pHi (M - 1))) ∧
        newPool = poolInsertDistinct M oldPool e)) :
    PwqPoolInv P ch lam0 flags K dmin compId M newPool tol stack := by
  have ⟨hpwD, hpwS⟩ := pwq_poolValid_to_pairwise hinv.1
  have hmemOld : ∀ x ∈ oldPool.entries, PwqFeas P flags K dmin compId x.beta ∧
      pwqL0Obj P ch lam0 x.beta ≤ x.pHi := by
    intro x hx
    rcases exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p) hx with ⟨i, hi, rfl⟩
    exact hinv.1.2.1 i hi
  rcases hstep with ⟨rfl, _⟩ | ⟨idx, hidx, hse, hlt, rfl⟩ | ⟨hndist, hcap, rfl⟩
  · exact hinv
  · have hremLen : (removeAt idx oldPool.entries).length + 1 = oldPool.entries.length :=
      pwq_removeAt_length idx oldPool.entries hidx
    have hnewLen : (poolUpdateSameSupp oldPool idx e).len = oldPool.len := by
      unfold poolUpdateSameSupp TopMPool.len; rw [insertSorted_length, hremLen]
    have hneRem : ∀ x ∈ removeAt idx oldPool.entries, ¬ suppEq e.beta x.beta := by
      intro x hx hs
      rcases exists_getD_of_mem (removeAt idx oldPool.entries) (defaultTopMEntry P.p) hx with
        ⟨k, hk, hgk⟩
      rw [pwq_removeAt_getD (defaultTopMEntry P.p) oldPool.entries idx k hk] at hgk
      have hne_idx : (if k < idx then k else k + 1) ≠ idx := by
        by_cases hki : k < idx
        · rw [ite_eq_left hki]; exact Nat.ne_of_lt hki
        · rw [ite_eq_right hki]
          exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.not_lt.mp hki))
      have hlt_len : (if k < idx then k else k + 1) < oldPool.len := by
        by_cases hki : k < idx
        · rw [ite_eq_left hki]; exact Nat.lt_trans hki hidx
        · rw [ite_eq_right hki]; exact Nat.lt_of_lt_of_eq (Nat.succ_lt_succ hk) hremLen
      have hs2 : suppEq e.beta (oldPool.beta (if k < idx then k else k + 1)) := by
        unfold TopMPool.beta; rw [hgk]; exact hs
      exact hinv.1.2.2.1 idx (if k < idx then k else k + 1) hidx hlt_len hne_idx.symm
        (suppEq_trans (suppEq_symm hse) hs2)
    have hval' : PwqPoolValid P ch lam0 flags K dmin compId M (poolUpdateSameSupp oldPool idx e) :=
      pwq_poolValid_of_pairwise (hnewLen ▸ hinv.1.1)
        (fun x hx => by
          rw [poolUpdateSameSupp, insertSorted_mem] at hx
          rcases hx with rfl | hx'
          · exact ⟨hfeas, hobj⟩
          · exact hmemOld x (pwq_removeAt_mem_subset idx _ x hx'))
        (pwq_insertSorted_distinct e _ (pwq_removeAt_pairwise idx hpwD) hneRem)
        (pwq_insertSorted_sorted e _ (pwq_removeAt_pairwise idx hpwS))
    refine ⟨hval', hinv.2.1, fun β hβ => ?_⟩
    rcases hinv.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨hfull, hMp, hcut⟩
    · by_cases hai : a = idx
      · subst hai
        have hmemE : e ∈ (poolUpdateSameSupp oldPool a e).entries :=
          (insertSorted_mem e e _).mpr (Or.inl rfl)
        rcases exists_getD_of_mem _ (defaultTopMEntry P.p) hmemE with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · unfold TopMPool.beta; rw [hgb]; exact suppEq_trans hsa (suppEq_symm hse)
        · unfold TopMPool.pHi; rw [hgb]
          exact Rat.le_trans (r_sub_le (Rat.le_of_lt hlt) Rat.le_refl) hgap
      · have hmemA : oldPool.entries.getD a (defaultTopMEntry P.p) ∈
            (poolUpdateSameSupp oldPool idx e).entries :=
          (insertSorted_mem e _ _).mpr (Or.inr (pwq_removeAt_mem_of_ne _ _ idx a ha hai))
        rcases exists_getD_of_mem _ (defaultTopMEntry P.p) hmemA with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · unfold TopMPool.beta; rw [hgb]; exact hsa
        · unfold TopMPool.pHi; rw [hgb]; exact hgap
    · exact Or.inr (Or.inl hst)
    · have ⟨hfull', hle'⟩ := pwqObbt_poolInsert_top_mono hinv.1.2.2.2
        (Or.inr (Or.inl ⟨idx, hidx, hse, hlt, rfl⟩)) hfull hMp
      exact Or.inr (Or.inr ⟨hfull', hMp, Rat.le_trans (r_sub_le hle' Rat.le_refl) hcut⟩)
  · have hneAll : ∀ x ∈ oldPool.entries, ¬ suppEq e.beta x.beta := by
      intro x hx
      rcases exists_getD_of_mem oldPool.entries (defaultTopMEntry P.p) hx with ⟨i, hi, rfl⟩
      exact hndist i hi
    have hval' : PwqPoolValid P ch lam0 flags K dmin compId M (poolInsertDistinct M oldPool e) :=
      pwq_poolValid_of_pairwise
        (by unfold poolInsertDistinct TopMPool.len; rw [List.length_take]
            exact Nat.min_le_left _ _)
        (fun x hx => by
          have hx' := List.mem_of_mem_take hx
          rw [insertSorted_mem] at hx'
          rcases hx' with rfl | hxO
          · exact ⟨hfeas, hobj⟩
          · exact hmemOld x hxO)
        (pairwise_take (pwq_insertSorted_distinct e _ hpwD hneAll) M)
        (pairwise_take (pwq_insertSorted_sorted e _ hpwS) M)
    refine ⟨hval', hinv.2.1, fun β hβ => ?_⟩
    rcases hcap with hltM | ⟨hfull, hlt⟩
    · have htakeAll : (insertSorted e oldPool.entries).take M = insertSorted e oldPool.entries :=
        List.take_of_length_le (by rw [insertSorted_length]; exact hltM)
      rcases hinv.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨hfullO, _, _⟩
      · have hmemA : oldPool.entries.getD a (defaultTopMEntry P.p) ∈
            (poolInsertDistinct M oldPool e).entries := by
          unfold poolInsertDistinct; rw [htakeAll]
          exact (insertSorted_mem e _ _).mpr (Or.inr (getD_mem_of_lt _ _ ha))
        rcases exists_getD_of_mem _ (defaultTopMEntry P.p) hmemA with ⟨b, hb, hgb⟩
        left; refine ⟨b, hb, ?_, ?_⟩
        · unfold TopMPool.beta; rw [hgb]; exact hsa
        · unfold TopMPool.pHi; rw [hgb]; exact hgap
      · exact Or.inr (Or.inl hst)
      · exact absurd hfullO (Nat.ne_of_lt hltM)
    · have ⟨_, hkeep⟩ := pwq_insertSorted_take_exact e oldPool.entries hpwS M hM hfull hlt
      have ⟨hfull', hle'⟩ := pwqObbt_poolInsert_top_mono hinv.1.2.2.2
        (Or.inr (Or.inr ⟨hndist, Or.inr ⟨hfull, hlt⟩, rfl⟩)) hfull hM
      rcases hinv.2.2 β hβ with ⟨a, ha, hsa, hgap⟩ | hst | ⟨_, _, hcut⟩
      · rcases hkeep _ (getD_mem_of_lt oldPool.entries (defaultTopMEntry P.p) ha) with hIn | hGe
        · rcases exists_getD_of_mem _ (defaultTopMEntry P.p) hIn with ⟨b, hb, hgb⟩
          left; refine ⟨b, hb, ?_, ?_⟩
          · unfold TopMPool.beta poolInsertDistinct; rw [hgb]; exact hsa
          · unfold TopMPool.pHi poolInsertDistinct; rw [hgb]; exact hgap
        · exact Or.inr (Or.inr ⟨hfull', hM,
            Rat.le_trans (r_sub_le (Rat.le_trans hle' hGe) Rat.le_refl) hgap⟩)
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨hfull', hM, Rat.le_trans (r_sub_le hle' Rat.le_refl) hcut⟩)

end

#assert_std3 pwqPtEq_trans
#assert_std3 pwqCertRo_lift
#assert_std3 pwqCertRo_to_stepRo
#assert_std3 pwqStepRo_lift
#assert_std3 pwqStMem_split_rep
#assert_std3 pwqStMem_join_rep
#assert_std3 pwqUnifiedProbWithHi_validProb
#assert_std3 pwqObbtBoxRefines_init
#assert_std3 pwqObbtBoxRefines_pool_mono
#assert_std3 pwqObbtBoxRefines_step
#assert_std3 pwqObbt_poolInv_tighten
#assert_std3 pwqObbt_poolInv_transfer_back
#assert_std3 pwqPoolInv_init
#assert_std3 pwqObbt_poolInsert_top_mono
#assert_std3 pwqPoolInv_pool_insert

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
