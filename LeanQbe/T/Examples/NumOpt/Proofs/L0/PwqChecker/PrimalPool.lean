/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.PrimalPool`: WP Proofs for Functions 8 & 9 (`<= std3`)

Verifies `pwq1_sparse_primal_upper` (interval-enclosed residual + `iv64_pwq_point_f_hi_sound` /
`pwqPointLoss_interval_le` data-fit bound + outward-rounded sparse penalty) and re-exports
`pwq1_pool_insert_wp` from `PrimalPoolHelpers`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPool

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model Spec Src.L0.PwqChecker Proofs CheckerSpecs CheckerHelpers L0CardSpecs
open L0Card.MathHelpers Specs PrimalPoolHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_set_getD_eq)

/-! ## 1. Pure Helpers & Subexpr Slices -/

private theorem n_idx2_eq (pos r : Nat) : 2 * r + pos + 1 = pos + 1 + 2 * r := by
  rw [Nat.add_comm (2 * r) pos, Nat.add_right_comm]
private theorem n_idx2_val_eq (pos r : Nat) : 2 * r + pos + 2 = pos + 1 + 2 * r + 1 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, ← Nat.add_assoc, n_idx2_eq]
private theorem n_idx2_lt {pos k r n : Nat} (hr : r < k) (h : pos + 1 + 2 * k ≤ n) :
    2 * r + pos + 1 < n := by
  rw [n_idx2_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hr
    (by decide)) _) h
private theorem n_idx2_val_lt {pos k r n : Nat} (hr : r < k) (h : pos + 1 + 2 * k ≤ n) :
    2 * r + pos + 2 < n := by
  rw [n_idx2_val_eq, Nat.add_assoc (pos + 1) (2 * r) 1]
  have h2 : 2 * r + 1 < 2 * k := by have hle := Nat.mul_le_mul_left 2 hr; rwa [Nat.mul_succ] at hle
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h
private theorem bv64_mul8_eq {nBV : BitVec 64} {n : Nat} (hn : nBV.toNat = n)
    (hM : n ≤ pwq1MaxDim) : nBV * 8#64 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hn]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have hlt : 8 * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hM) (by decide)
  rw [h8, Nat.mul_comm n 8, Nat.mod_eq_of_lt hlt]
private theorem finSum_rangeSum_all {n : Nat} (f : Fin n → Rat) :
    rangeSum 0 n f = finSum f :=
  finSum_congr fun i => by simp [i.isLt]
private theorem rangeSum_zero {n : Nat} (f : Fin n → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by simp), finSum_zero]
private theorem rangeSum_step {n i : Nat} (hi : i < n) (f : Fin n → Rat) :
    rangeSum 0 (i + 1) f = rangeSum 0 i f + f ⟨i, hi⟩ := by
  unfold rangeSum; rw [← finSum_ite_eq ⟨i, hi⟩ (f ⟨i, hi⟩), ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hki : k.val = i
  · have hkf : k = ⟨i, hi⟩ := Fin.ext hki; subst hkf
    simp [Nat.lt_irrefl, Rat.zero_add]
  · have hne : k ≠ ⟨i, hi⟩ := fun h => hki (congrArg Fin.val h)
    have hiff : k.val < i + 1 ↔ k.val < i :=
      ⟨fun h => n_lt_succ_ne h hki, Nat.lt_succ_of_lt⟩
    simp [hne, hiff, Rat.add_zero]

private theorem f64_not_nan_of_mod_le {x : BitVec 64}
    (h : x.toNat % 2 ^ 63 ≤ 9218868437227405312) : isFloatNaN .d x = false := by
  refine Bool.eq_false_iff.mpr fun hn => ?_
  have hlt := (f64IsNaN_iff x).mp hn
  have hmod : (x &&& 9223372036854775807#64).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (9223372036854775807#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.lt_def, hmod] at hlt
  exact Nat.not_lt_of_ge h hlt

private def pwqSpuGuardSh (ps : BwenPwqProbStruct) (pb : PwqProbBufs)
    (stPtr rHiPtr : BitVec 64) (st0 : BwenPwqStateStruct)
    (rLoWs rHiWs tmpB : List (BitVec 64)) (Rrest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 72#64) st0.pWork2n ⋆
    cell64 (stPtr + 152#64) st0.pTmpBeta ⋆ cell64 (stPtr + 168#64) st0.flags ⋆
    cell64 (stPtr + 176#64) st0.cardK ⋆ cell64 (stPtr + 240#64) st0.curPos ⋆
    pwqSpuStShield stPtr st0 ⋆ array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆
    array64 st0.pTmpBeta tmpB ⋆ Rrest)

private abbrev pwqSpuProbHdr (probPtr : BitVec 64) (ps : BwenPwqProbStruct) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi]

private abbrev pwqSpuStateCells (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (pHi errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 16#64) pHi ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 152#64) st.pTmpBeta ⋆
  cell64 (stPtr + 168#64) st.flags ⋆ cell64 (stPtr + 176#64) st.cardK ⋆
  cell64 (stPtr + 240#64) curP ⋆ cell64 (stPtr + 256#64) st.deltaMin ⋆
  pwqSpuStShield stPtr st

fc_unfold pwqSpuProbHdr
fc_unfold pwqSpuStateCells

private c0_subexpr! pwqSpuLoop2Sub from pwq1_sparse_primal_upper_body at [to_loop 2]
private c0_subexpr! pwqSpuLoop3Sub from pwq1_sparse_primal_upper_body at [to_loop 3]
private c0_subexpr! pwqSpuDataFitSub from pwqSpuLoop3Sub at [body 0, to_jnz 1, jnzF]
private c0_subexpr! pwqSpuRStrictSub from pwqSpuLoop3Sub at
  [body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, entry]
private c0_subexpr! pwqSpuLoop3Step3Sub from pwqSpuLoop3Sub at
  [body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, body 0]
private c0_subexpr! pwqSpuScatterSub from pwqSpuLoop3Sub at
  [body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, body 0, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0]
private c0_subexpr! pwqSpuPenSub from pwqSpuScatterSub at [to_loop 1, body 0, to_jnz 1, jnzF]

/-! ## 2. Data-Fit & Epilogue Sub-WP (`pwq_spu_datafit_wp`) -/

private theorem pwq_spu_datafit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hPointF : Γ.Has "pwq1_point_f_hi" pwq1PointFHiSpec)
    {probPtr stPtr kBV pos0 rHiPtr penHi : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLoWs rHiWs tmpB : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : pos0.toNat = st0.curPos.toNat + 1)
    (h2kFit : pos0.toNat + 2 * kBV.toNat ≤ certWs.length)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hrlL : rLoWs.length = P.n) (hrhL : rHiWs.length = P.n) (htbL : tmpB.length = P.p)
    (_hpenF : f64IsFinite penHi = true)
    (hBetaFin : ∀ j : Fin P.p, f64IsFinite (tmpB.getD j.val 0#64) = true)
    (hFeas : PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      (fun j => f64ValRat (tmpB.getD j.val 0#64)))
    (hRes : ∀ i : Fin P.n,
      f64IsFinite (rLoWs.getD i.val 0#64) = true ∧ f64IsFinite (rHiWs.getD i.val 0#64) = true ∧
      f64ValRat (rLoWs.getD i.val 0#64) ≤ P.res (fun j => f64ValRat (tmpB.getD j.val 0#64)) i ∧
      P.res (fun j => f64ValRat (tmpB.getD j.val 0#64)) i ≤ f64ValRat (rHiWs.getD i.val 0#64))
    (hPenBd : finSum (fun j : Fin P.p =>
      let b := f64ValRat (tmpB.getD j.val 0#64)
      P.penCoord j b + if b = 0 then 0 else f64ValRat (lam0Ws.getD j.val 0#64)) ≤ f64ValRat penHi)
    (hm3 : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆
      array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m3)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (hPack : ∀ (pHi errC curP : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 pHi errC curP ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' →
      (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr
          { st0 with cert := { st0.cert with P_hi := pHi, err_code := errC }, curPos := curP }
          { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.clGWs = sb0.clGWs → sb'.mpMaxWs = sb0.mpMaxWs → sb'.mpCntWs = sb0.mpCntWs →
      sb'.cjWs = sb0.cjWs → sb'.dhpWs = sb0.dhpWs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ certWs.length ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        pwqL0Obj P ch lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqSpuDataFitSub probPtr stPtr kBV pos0 ps.n st0.pWork2n rHiPtr penHi) m3 := by
  unfold pwqSpuDataFitSub
  have hnEq := hVal.hn; have hwPosL := hVal.hwPosL; have hwNegL := hVal.hwNegL
  have hdLoL := hVal.hdLoL; have hdHiL := hVal.hdHiL
  let βF : RVec P.p := fun j => f64ValRat (tmpB.getD j.val 0#64)
  let fLoss : Fin P.n → Rat := fun i =>
    pwqPointLoss (ch.wPos i) (ch.wNeg i) (ch.dLo i) (ch.dHi i) (P.res βF i)
  let Rsh : Mem 64 → Prop := Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R)
  have hmS : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆ Rsh) m3 := by
    dsimp only [Rsh]; unfold Shield; fperm hm3
  have hErrS : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆ Rsh) m' → Q (false, ()) m' :=
    fun errC m' hm' => hErrRet errC rLoWs rHiWs tmpB m' hrlL hrhL htbL
      (by dsimp only [Rsh] at hm'; unfold Shield at hm'; fperm hm')
  have hPackS : ∀ (pHi curP : BitVec 64) (m' : Mem 64),
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        pwqSpuStateCells stPtr st0 pHi st0.cert.err_code curP ⋆
        array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆ Rsh) m' →
      (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr
          { st0 with cert := { st0.cert with P_hi := pHi }, curPos := curP }
          { sb0 with w2nWs := rLoWs ++ rHiWs, tmpBetaWs := tmpB } ⋆ R) m' :=
    fun pHi curP m' hm' => hPack pHi st0.cert.err_code curP rLoWs rHiWs tmpB m' hrlL
      (by dsimp only [Rsh] at hm'; unfold Shield at hm'; fperm hm')
  clear hm3
  refine wp_loop_inv_same (ts := [i64, f64])
    (fun (iBV, dataHi, ()) => iBV.toNat ≤ P.n ∧ f64IsFinite dataHi = true ∧
      rangeSum 0 iBV.toNat fLoss ≤ f64ValRat dataHi)
    (fun (iBV, _, ()) => P.n - iBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      refine ⟨Nat.zero_le _, f64IsFinite_zero, ?_⟩
      rw [show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
      change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; rfl
  intro _ ⟨iBV, dataHi, ⟨⟩⟩ ⟨hiLe, hdF, hdBd⟩ _
  sym =>
    fstep; fstep
    · -- `i < n` body
      ftactic =>
        have hiLt : iBV.toNat < P.n := by
          rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hi1 := bv_inc iBV hiLt hVal.hnM rfl
        let iF : Fin P.n := ⟨iBV.toNat, hiLt⟩
        have hwpE := getElem_eq_getD pb.wPosWs 0#64 (hwPosL ▸ hiLt) rfl
        have hwnE := getElem_eq_getD pb.wNegWs 0#64 (hwNegL ▸ hiLt) rfl
        have hdlE := getElem_eq_getD pb.dLoWs 0#64 (hdLoL ▸ hiLt) rfl
        have hdhE := getElem_eq_getD pb.dHiWs 0#64 (hdHiL ▸ hiLt) rfl
        have hrlE := getElem_eq_getD rLoWs 0#64 (hrlL ▸ hiLt) rfl
        have hrhE := getElem_eq_getD rHiWs 0#64 (hrhL ▸ hiLt) rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            refine head_wp_call rfl (hPointF _ m3 _ X ⟨ch.dLo iF, ch.dHi iF,
              hwpE ▸ (hVal.hwPosFin iF).1, hwnE ▸ (hVal.hwNegFin iF).1,
              hdlE ▸ hVal.hdLoDec iF, hdhE ▸ hVal.hdHiDec iF,
              by dsimp only [Arg.val]; rw [hwpE, hwnE, (hVal.hwPosFin iF).2.1,
                   (hVal.hwNegFin iF).2.1]
                 exact hVal.hChValid iF,
              fun fl hflNe hflOk => ?_⟩)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine head_wp_call rfl (hPointF _ m3 _ X ⟨ch.dLo iF, ch.dHi iF,
                  hwpE ▸ (hVal.hwPosFin iF).1, hwnE ▸ (hVal.hwNegFin iF).1,
                  hdlE ▸ hVal.hdLoDec iF, hdhE ▸ hVal.hdHiDec iF,
                  by dsimp only [Arg.val]; rw [hwpE, hwnE, (hVal.hwPosFin iF).2.1,
                       (hVal.hwNegFin iF).2.1]
                     exact hVal.hChValid iF,
                  fun fh hfhNe hfhOk => ?_⟩)
                -- Join over `iv_max(fl, fh)`
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_same_eb (ts := [f64])
                      (fun (mx, ()) => f64IsFinite mx = true →
                        fLoss iF ≤ f64ValRat mx)
                      ?_ ?_
                    · intro _ _
                      sym =>
                        fsteps
                        · tactic =>
                            intro hf; have hf' : f64IsFinite ivQNaNBits = true := hf
                            rw [f64IsFinite_qnan] at hf'; cases hf'
                        · tactic =>
                            intro hf; have hf' : f64IsFinite ivQNaNBits = true := hf
                            rw [f64IsFinite_qnan] at hf'; cases hf'
                        · tactic =>
                            intro hmxF
                            have hflNotNan : isFloatNaN .d fl = false :=
                              f64_not_nan_of_mod_le (by assumption)
                            have hfhNotNan : isFloatNaN .d fh = false :=
                              f64_not_nan_of_mod_le (by assumption)
                            obtain ⟨hflF, hfhF, hmxLe⟩ := pwq_iv_max_finite_both hflNe hfhNe
                              hmxF (Or.inl ⟨rfl, by assumption⟩) hflNotNan hfhNotNan
                            have hflB := (hflOk hflF).2
                            have hfhB := (hfhOk hfhF).2
                            dsimp only [Arg.val] at hflB hfhB
                            rw [hwpE, hwnE, (hVal.hwPosFin iF).2.1,
                              (hVal.hwNegFin iF).2.1] at hflB hfhB
                            rw [hrlE] at hflB; rw [hrhE] at hfhB
                            exact Rat.le_trans
                              (iv64_pwq_point_f_hi_sound (hVal.hChValid iF)
                                (rLoWs.getD iBV.toNat 0#64) (rHiWs.getD iBV.toNat 0#64) fl fh
                                (hRes iF).2.2.1 (hRes iF).2.2.2 hflB hfhB) hmxLe
                        · tactic =>
                            intro hmxF
                            have hflNotNan : isFloatNaN .d fl = false :=
                              f64_not_nan_of_mod_le (by assumption)
                            have hfhNotNan : isFloatNaN .d fh = false :=
                              f64_not_nan_of_mod_le (by assumption)
                            obtain ⟨hflF, hfhF, hmxLe⟩ := pwq_iv_max_finite_both hflNe hfhNe
                              hmxF (Or.inr ⟨rfl, by assumption⟩) hflNotNan hfhNotNan
                            have hflB := (hflOk hflF).2
                            have hfhB := (hfhOk hfhF).2
                            dsimp only [Arg.val] at hflB hfhB
                            rw [hwpE, hwnE, (hVal.hwPosFin iF).2.1,
                              (hVal.hwNegFin iF).2.1] at hflB hfhB
                            rw [hrlE] at hflB; rw [hrhE] at hfhB
                            exact Rat.le_trans
                              (iv64_pwq_point_f_hi_sound (hVal.hChValid iF)
                                (rLoWs.getD iBV.toNat 0#64) (rHiWs.getD iBV.toNat 0#64) fl fh
                                (hRes iF).2.2.1 (hRes iF).2.2.2 hflB hfhB) hmxLe
                    intro _ ⟨mx, ⟨⟩⟩ hmxBd
                    sym =>
                      fcall hAddHi; rename_i dataNext hAdd
                      fsteps_nogrp
                      · tactic => rw [hi1]; exact n_sub_lt hiLt
                      · tactic =>
                          have hdnF : f64IsFinite dataNext = true :=
                            (f64IsFinite_iff_expMask dataNext).mpr (by assumption)
                          obtain ⟨_, hmxF, hle⟩ := hAdd hdnF
                          refine ⟨hi1.symm ▸ hiLt, hdnF, ?_⟩
                          rw [hi1, rangeSum_step hiLt fLoss]
                          exact Rat.le_trans (r_add_le hdBd (hmxBd hmxF)) hle
                      · tactic => exact hErrS 3#64 _ (by framecalc)
    · -- `i == n` exit
      fsteps_nogrp
      fcall hAddHi; rename_i pHi hPHi
      fsteps_nogrp
      · tactic =>
          have hiEq : iBV.toNat = P.n := Nat.le_antisymm hiLe
            (by rw [← hnEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
          have hpHiF : f64IsFinite pHi = true :=
            (f64IsFinite_iff_expMask pHi).mpr (by assumption)
          obtain ⟨_, _, hpHiLe⟩ := hPHi hpHiF
          have hDataBd : pwqDataFit ch (P.res βF) ≤ f64ValRat dataHi := by
            unfold pwqDataFit; rw [← finSum_rangeSum_all]; rw [hiEq] at hdBd; exact hdBd
          have hObjBd : pwqL0Obj P ch (fun j => f64ValRat (lam0Ws.getD j.val 0#64)) βF ≤
              f64ValRat pHi := by
            unfold pwqL0Obj; exact Rat.le_trans (r_add_le hDataBd hPenBd) hpHiLe
          have h2kLt : pos0.toNat + 2 * kBV.toNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt h2kFit (Nat.lt_trans hclen58 (by decide))
          have hCurEnd : (pos0 + 2#64 * kBV).toNat = pos0.toNat + 2 * kBV.toNat := by
            have h2k : (2#64 * kBV).toNat = 2 * kBV.toNat := by
              rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h2kLt)]
            rw [BitVec.toNat_add, h2k, Nat.mod_eq_of_lt h2kLt]
          have hWf' : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
              { sb0 with w2nWs := rLoWs ++ rHiWs, tmpBetaWs := tmpB } :=
            ⟨hsbWf.1, hsbWf.2.1, by simp [hrlL, hrhL, Nat.two_mul],
             hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
             hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
             hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, htbL⟩
          refine hQ true
            { st0 with cert := { st0.cert with P_hi := pHi }, curPos := pos0 + 2#64 * kBV }
            { sb0 with w2nWs := rLoWs ++ rHiWs, tmpBetaWs := tmpB } _
            (pwqPtEq_refl st0) rfl rfl rfl rfl rfl rfl
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hWf'
            (hPackS pHi (pos0 + 2#64 * kBV) _ (by framecalc)) fun _ =>
            ⟨by rw [hCurEnd, hPos1]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
             hCurEnd ▸ h2kFit, hpHiF, hBetaFin, hFeas, hObjBd⟩
      · tactic => exact hErrS 3#64 _ (by framecalc)

/-! ## 3. Penalty Tail & Column Scatter Sub-WPs (`pwq_spu_pen_wp`, `pwq_spu_scatter_wp`) -/

private theorem pwq_spu_pen_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    {probPtr lam0Ptr stPtr rHiPtr kBV pos0 penHi rBV idxBV valBV iBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLC rHC tmpB3 : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {R Rrest Rl : Mem 64 → Prop} {mI : Mem 64}
    {J3 : Cont [i64, f64, i64]}
    (hVal : ValidatedPwqProb ps pb P ch) (hlam0L : lam0Ws.length = P.p)
    (hrLt : rBV.toNat < kBV.toNat) (hr1 : (rBV + 1#64).toNat = rBV.toNat + 1)
    (hIdxLt : idxBV.toNat < P.p)
    (hIdxEq : idxBV = certWs.getD (pos0.toNat + 2 * rBV.toNat) 0#64)
    (hStrictNew : ∀ t : Nat, t < rBV.toNat →
      (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat < idxBV.toNat)
    (hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0)
    (hValF : f64IsFinite valBV = true) (hValNz : f64ValRat valBV ≠ 0)
    (hBoxIdx : loSat (P.lo ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV) ∧
      hiSat (P.hi ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV))
    (hMeIdx : pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ (f64ValRat valBV).abs)
    (hCdIdx : pwq1HasCompDist st0.flags = true → ∀ (t : Nat) (_ht : t < rBV.toNat),
      (if pwq1HasCompDist st0.flags then
        (compWs.getD (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat 0#64).toNat else 0) ≠
      (if pwq1HasCompDist st0.flags then (compWs.getD idxBV.toNat 0#64).toNat else 0))
    (hrlC : rLC.length = P.n) (hrhC : rHC.length = P.n) (htbL3 : tmpB3.length = P.p)
    (hBetaF3 : ∀ j : Fin P.p, f64IsFinite (tmpB3.getD j.val 0#64) = true)
    (hIdxPrevLt : ∀ t : Nat, t < rBV.toNat → (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat < P.p)
    (hStrictPrev : ∀ t₁ t₂ : Nat, t₁ < t₂ → t₂ < rBV.toNat →
      (certWs.getD (pos0.toNat + 2 * t₁) 0#64).toNat <
      (certWs.getD (pos0.toNat + 2 * t₂) 0#64).toNat)
    (hSuppFrom : ∀ j : Fin P.p, f64ValRat (tmpB3.getD j.val 0#64) ≠ 0 →
      ∃ t : Nat, t < rBV.toNat ∧ (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat = j.val)
    (hSuppTo : ∀ t : Nat, t < rBV.toNat →
      f64ValRat (tmpB3.getD (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat 0#64) ≠ 0)
    (hCard3 : supportCount (fun j : Fin P.p => f64ValRat (tmpB3.getD j.val 0#64)) = rBV.toNat)
    (hBox3 : P.BoxFeas (fun j : Fin P.p => f64ValRat (tmpB3.getD j.val 0#64)))
    (hMe3 : pwq1HasMinEff st0.flags = true →
      MinEffectFeas (f64ValRat st0.deltaMin) (fun j : Fin P.p => f64ValRat (tmpB3.getD j.val 0#64)))
    (hCd3 : pwq1HasCompDist st0.flags = true →
      PwqCompDisjointFeasNat (fun j : Fin P.p =>
        if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
        (fun j : Fin P.p => f64ValRat (tmpB3.getD j.val 0#64)))
    (hPen3 : finSum (fun j : Fin P.p =>
      let b := f64ValRat (tmpB3.getD j.val 0#64)
      P.penCoord j b + if b = 0 then 0 else f64ValRat (lam0Ws.getD j.val 0#64)) ≤ f64ValRat penHi)
    (hResNew : ∀ t : Fin P.n,
      let β' : RVec P.p := fun j => f64ValRat ((tmpB3.set idxBV.toNat valBV).getD j.val 0#64)
      f64IsFinite (rLC.getD t.val 0#64) = true ∧ f64IsFinite (rHC.getD t.val 0#64) = true ∧
      f64ValRat (rLC.getD t.val 0#64) ≤ P.res β' t ∧ P.res β' t ≤ f64ValRat (rHC.getD t.val 0#64))
    (hmFull : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLC ⋆ array64 rHiPtr rHC ⋆
      array64 st0.pTmpBeta (tmpB3.set idxBV.toNat valBV) ⋆ Rrest ⋆ R) mI)
    (hRl : (array64 lam0Ptr lam0Ws ⋆ Rl) mI)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (ih3 : ∀ ys m', kBV.toNat - ys.2.2.1.toNat < kBV.toNat - rBV.toNat →
      (∃ rL' rH' tB' : List (BitVec 64),
        (pwqSpuProbHdr probPtr ps ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
          array64 st0.pWork2n rL' ⋆ array64 rHiPtr rH' ⋆
          array64 st0.pTmpBeta tB' ⋆ Rrest ⋆ R) m' ∧
        ys.2.2.1.toNat ≤ kBV.toNat ∧
        PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          st0.flags (f64ValRat st0.deltaMin) certWs pos0.toNat ys.2.2.1.toNat rL' rH' tB' ys.2.1) →
      J3 ys m') :
    wp Γ Q X (pwqSpuPenSub probPtr lam0Ptr stPtr (J3, ()) penHi rBV idxBV valBV iBV) mI := by
  unfold pwqSpuPenSub
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hrhoL := hVal.hrhoL
  let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  let βOld : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
  let tmpBNew := tmpB3.set idxBV.toNat valBV
  have htbNewL : tmpBNew.length = P.p := by simp [tmpBNew, htbL3]
  let βNew : RVec P.p := fun j => f64ValRat (tmpBNew.getD j.val 0#64)
  have hβNewEq : ∀ j : Fin P.p, βNew j = if j = idxF then f64ValRat valBV else βOld j := fun j => by
    dsimp only [βNew, βOld, tmpBNew]; rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]
    by_cases h : j.val = idxBV.toNat
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h, ite_eq_right (fun he => h (congrArg Fin.val he))]
  let RpenSh : Mem 64 → Prop := Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st0.pWork2n rLC ⋆ array64 rHiPtr rHC ⋆
    array64 st0.pTmpBeta tmpBNew ⋆ Rrest ⋆ R)
  have hmFullSave : Unit → _ := fun _ => hmFull
  have hmPen : (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      RpenSh) mI := by
    dsimp only [RpenSh, tmpBNew]; unfold Shield; fperm hmFull
  have hErrPen : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        RpenSh) m' → Q (false, ()) m' :=
    fun errC m' hm' => hErrRet errC rLC rHC tmpBNew m' hrlC hrhC htbNewL
      (by dsimp only [RpenSh] at hm'; unfold Shield at hm'; fperm hm')
  clear hmFull
  refine wp_join_same_eb (ts := [f64])
    (fun (linBV, ()) => f64IsFinite linBV = true →
      P.lamPos idxF * ratPosPart (f64ValRat valBV) +
      P.lamNeg idxF * ratNegPart (f64ValRat valBV) ≤ f64ValRat linBV)
    ?_ ?_
  · intro _ _
    sym =>
      fsteps_nogrp
      · fcall hMulHi; rename_i linBV hLin _
        fsteps_nogrp; tactic =>
          intro hf; obtain ⟨_, _, hle⟩ := hLin hf
          have hvPos : 0 < f64ValRat valBV :=
            (fcmpLeaf_gt_zero_iff hValF).mp (by assumption)
          rw [getElem_eq_getD pb.lpWs 0#64 (hlpL ▸ hIdxLt) rfl,
            (hVal.hlpFin idxF).2.1] at hle
          unfold ratPosPart ratNegPart
          rw [ite_eq_left (Rat.le_of_lt hvPos), ite_eq_right (Rat.not_le.mpr hvPos),
            Rat.mul_zero, Rat.add_zero]; exact hle
      · fcall hMulHi; rename_i linBV hLin _
        fsteps_nogrp; tactic =>
          intro hf; obtain ⟨_, _, hle⟩ := hLin hf
          have hvLe : f64ValRat valBV ≤ 0 := Rat.not_lt.mp fun hgt => by
            have hfc : fcmpLeaf .gt .d valBV 0#64 = false := by assumption
            rw [(fcmpLeaf_gt_zero_iff hValF).mpr hgt] at hfc; cases hfc
          have hvNeg : f64ValRat valBV < 0 :=
            Rat.not_le.mp fun h0 => hValNz (Rat.le_antisymm hvLe h0)
          rw [getElem_eq_getD pb.lnWs 0#64 (hlnL ▸ hIdxLt) rfl,
            (hVal.hlnFin idxF).2.1, f64ValRat_neg] at hle
          unfold ratPosPart ratNegPart
          rw [ite_eq_right (Rat.not_le.mpr hvNeg), ite_eq_left hvLe,
            Rat.mul_zero, Rat.zero_add]; exact hle
  intro _ ⟨linBV, ⟨⟩⟩ hLinBd
  have hr1' : (rBV + 1).toNat = rBV.toNat + 1 := hr1
  sym =>
    fsteps_nogrp
    fcall hMulHi; rename_i v2BV hv2 _
    fcall hMulHi; rename_i rv2BV hrv2 _
    fcall hMulHi; rename_i quadBV hquad _
    fsteps_nogrp
    fcall hAddHi; rename_i lqBV hlq
    fcall hAddHi; rename_i addBV hadd
    fcall hAddHi; rename_i penNew hpenNew
    fsteps_nogrp
    · tactic => rw [hr1']; exact n_sub_lt hrLt
    · tactic =>
        have hpenF : f64IsFinite penNew = true :=
          (f64IsFinite_iff_expMask penNew).mpr (by assumption)
        have hQuadBd : f64IsFinite quadBV = true →
            (P.rho idxF / 2) * ratSq (f64ValRat valBV) ≤ f64ValRat quadBV := by
          intro hqF; obtain ⟨_, hrv2F, hqLe⟩ := hquad hqF
          obtain ⟨_, hv2F, hrv2Le⟩ := hrv2 hrv2F
          obtain ⟨_, _, hv2Le⟩ := hv2 hv2F
          rw [getElem_eq_getD pb.rhoWs 0#64 (hrhoL ▸ hIdxLt) rfl,
            (hVal.hrhoFin idxF).2.1] at hrv2Le
          have hqLe' : f64ValRat 4602678819172646912#64 * f64ValRat rv2BV ≤
              f64ValRat quadBV := hqLe
          rw [f64ValRat_half] at hqLe'
          have h1 := Rat.mul_le_mul_of_nonneg_left hv2Le (P.hrho idxF)
          have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 hrv2Le)
            (rat_div_nonneg (a := 1) (b := 2) (by decide) (by decide))
          have heq : (P.rho idxF / 2) * ratSq (f64ValRat valBV) =
              (1 / 2) * (P.rho idxF * (f64ValRat valBV * f64ValRat valBV)) := by
            unfold ratSq
            rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (P.rho idxF) (2⁻¹),
              Rat.mul_assoc]
          rw [heq]; exact Rat.le_trans h2 hqLe'
        have hl0E := getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hIdxLt) rfl
        have hPenTot := pwq_penCoord_hi_of_ops (P := P) (idx := idxF)
          (lam0Val := lam0 idxF) hValF hpenF hLinBd hQuadBd hlq
          (fun hf => by have := hadd hf; rwa [hl0E] at this) hpenNew
        refine ⟨rLC, rHC, tmpBNew, hmFullSave (), hr1'.symm ▸ hrLt, ?_⟩
        rw [hr1']
        refine ⟨hrlC, hrhC, htbNewL, hpenF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hResNew, ?_⟩
        · intro j; dsimp only [tmpBNew]
          rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]
          by_cases h : j.val = idxBV.toNat
          · simp [h, hValF]
          · rw [ite_eq_right h]; exact hBetaF3 j
        · intro t ht
          by_cases htr : t = rBV.toNat
          · subst htr; rw [← hIdxEq]; exact hIdxLt
          · exact hIdxPrevLt t (n_lt_succ_ne ht htr)
        · intro t₁ t₂ h12 ht2
          by_cases h2r : t₂ = rBV.toNat
          · subst h2r; rw [← hIdxEq]; exact hStrictNew t₁ h12
          · exact hStrictPrev t₁ t₂ h12 (n_lt_succ_ne ht2 h2r)
        · intro j hnz; rw [show f64ValRat (tmpBNew.getD j.val 0#64) = βNew j from rfl,
            hβNewEq j] at hnz
          by_cases h : j = idxF
          · subst h; exact ⟨rBV.toNat, Nat.lt_succ_self _, by rw [← hIdxEq]⟩
          · simp only [h, ↓reduceIte] at hnz
            obtain ⟨t, ht, hteq⟩ := hSuppFrom j hnz
            exact ⟨t, Nat.lt_succ_of_lt ht, hteq⟩
        · intro t ht
          by_cases htr : t = rBV.toNat
          · subst htr; rw [← hIdxEq]; dsimp only [tmpBNew]
            rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]; simp [hValNz]
          · have htl := n_lt_succ_ne ht htr
            have hne : (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat ≠ idxBV.toNat :=
              Nat.ne_of_lt (hStrictNew t htl)
            dsimp only [tmpBNew]
            rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt), ite_eq_right hne]
            exact hSuppTo t htl
        · change supportCount βNew = rBV.toNat + 1
          rw [show βNew = fun j => if j = idxF then f64ValRat valBV else βOld j from
            funext hβNewEq,
            pwq_supportCount_set_nz βOld idxF (f64ValRat valBV) hIdxZero hValNz, hCard3]
        · intro j; change loSat (P.lo j) (βNew j) ∧ hiSat (P.hi j) (βNew j)
          rw [hβNewEq j]; by_cases h : j = idxF
          · subst h; simp only [↓reduceIte]; exact hBoxIdx
          · simp only [h, ↓reduceIte]; exact hBox3 j
        · intro hme j
          change βNew j = 0 ∨ f64ValRat st0.deltaMin ≤ (βNew j).abs
          rw [hβNewEq j]; by_cases h : j = idxF
          · subst h; simp only [↓reduceIte]; exact Or.inr (hMeIdx hme)
          · simp only [h, ↓reduceIte]; exact hMe3 hme j
        · intro hcd j₁ j₂ hne hcEq
          change βNew j₁ = 0 ∨ βNew j₂ = 0; rw [hβNewEq j₁, hβNewEq j₂]
          by_cases h1 : j₁ = idxF
          · subst h1
            have h2 : j₂ ≠ idxF := hne.symm; simp only [h2, ↓reduceIte]
            right; refine Classical.byContradiction fun hnz2 => ?_
            obtain ⟨t, ht, hteq⟩ := hSuppFrom j₂ hnz2
            apply hCdIdx hcd t ht
            change compId ⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
              hIdxPrevLt t ht⟩ = compId idxF
            have hfe : (⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
              hIdxPrevLt t ht⟩ : Fin P.p) = j₂ := Fin.ext hteq
            rw [hfe]; exact hcEq.symm
          · by_cases h2 : j₂ = idxF
            · subst h2; simp only [h1, ↓reduceIte]
              left; refine Classical.byContradiction fun hnz1 => ?_
              obtain ⟨t, ht, hteq⟩ := hSuppFrom j₁ hnz1
              apply hCdIdx hcd t ht
              change compId ⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
                hIdxPrevLt t ht⟩ = compId idxF
              have hfe : (⟨(certWs.getD (pos0.toNat + 2 * t) 0#64).toNat,
                hIdxPrevLt t ht⟩ : Fin P.p) = j₁ := Fin.ext hteq
              rw [hfe]; exact hcEq
            · simp only [h1, h2, ↓reduceIte]; exact hCd3 hcd j₁ j₂ hne hcEq
        · change finSum (fun j : Fin P.p =>
            P.penCoord j (βNew j) + if βNew j = 0 then 0 else lam0 j) ≤ f64ValRat penNew
          rw [show βNew = fun j => if j = idxF then f64ValRat valBV else βOld j from
            funext hβNewEq,
            pwq_pen_update_single P lam0 βOld idxF (f64ValRat valBV) hIdxZero hValNz]
          exact Rat.le_trans (Rat.add_le_add_right.mpr hPen3) hPenTot
    · tactic => exact hErrPen 3#64 _ (by framecalc)

private theorem pwq_spu_scatter_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr rHiPtr kBV pos0 penHi rBV idxBV valBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLo3 rHi3 tmpB3 : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    {J3 : Cont [i64, f64, i64]}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedPwqProb ps pb P ch) (hlam0L : lam0Ws.length = P.p)
    (hrLt : rBV.toNat < kBV.toNat) (hr1 : (rBV + 1#64).toNat = rBV.toNat + 1)
    (hIdxLt : idxBV.toNat < P.p)
    (hIdxEq : idxBV = certWs.getD (pos0.toNat + 2 * rBV.toNat) 0#64)
    (hStrictNew : ∀ t : Nat, t < rBV.toNat →
      (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat < idxBV.toNat)
    (hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0)
    (hValF : f64IsFinite valBV = true) (hValNz : f64ValRat valBV ≠ 0)
    (hBoxIdx : loSat (P.lo ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV) ∧
      hiSat (P.hi ⟨idxBV.toNat, hIdxLt⟩) (f64ValRat valBV))
    (hMeIdx : pwq1HasMinEff st0.flags = true → f64ValRat st0.deltaMin ≤ (f64ValRat valBV).abs)
    (hCdIdx : pwq1HasCompDist st0.flags = true → ∀ (t : Nat) (_ht : t < rBV.toNat),
      (if pwq1HasCompDist st0.flags then
        (compWs.getD (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat 0#64).toNat else 0) ≠
      (if pwq1HasCompDist st0.flags then (compWs.getD idxBV.toNat 0#64).toNat else 0))
    (hInv3 : PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs pos0.toNat rBV.toNat rLo3 rHi3 tmpB3 penHi)
    (hm3 : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLo3 ⋆ array64 rHiPtr rHi3 ⋆
      array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (ih3 : ∀ ys m', kBV.toNat - ys.2.2.1.toNat < kBV.toNat - rBV.toNat →
      (∃ rL' rH' tB' : List (BitVec 64),
        (pwqSpuProbHdr probPtr ps ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
          array64 st0.pWork2n rL' ⋆ array64 rHiPtr rH' ⋆
          array64 st0.pTmpBeta tB' ⋆ Rrest ⋆ R) m' ∧
        ys.2.2.1.toNat ≤ kBV.toNat ∧
        PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          st0.flags (f64ValRat st0.deltaMin) certWs pos0.toNat ys.2.2.1.toNat rL' rH' tB' ys.2.1) →
      J3 ys m') :
    wp Γ Q X (pwqSpuScatterSub probPtr lam0Ptr stPtr ps.n st0.pWork2n rHiPtr
      (J3, ()) penHi rBV idxBV valBV) m3 := by
  unfold pwqSpuScatterSub
  have hnEq := hVal.hn; have hpEq := hVal.hp
  have hlpL := hVal.hlpL; have hlnL := hVal.hlnL; have hrhoL := hVal.hrhoL
  let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  let βOld : RVec P.p := fun j => f64ValRat (tmpB3.getD j.val 0#64)
  rcases hInv3 with ⟨hrlL3, hrhL3, htbL3, _, hBetaF3, hIdxPrevLt, hStrictPrev,
    hSuppFrom, hSuppTo, hCard3, hBox3, hMe3, hCd3, hRes3, hPen3⟩
  let tmpBNew := tmpB3.set idxBV.toNat valBV
  have htbNewL : tmpBNew.length = P.p := by simp [tmpBNew, htbL3]
  let βNew : RVec P.p := fun j => f64ValRat (tmpBNew.getD j.val 0#64)
  have hβNewEq : ∀ j : Fin P.p, βNew j = if j = idxF then f64ValRat valBV else βOld j := fun j => by
    dsimp only [βNew, βOld, tmpBNew]; rw [list_set_getD_eq _ _ _ _ _ (htbL3 ▸ hIdxLt)]
    by_cases h : j.val = idxBV.toNat
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    · rw [ite_eq_right h, ite_eq_right (fun he => h (congrArg Fin.val he))]
  have hColSp := pwq_array64_col_split (base := ps.pX) hVal.hxL hIdxLt hnEq hVal.hnM hVal.hpM
  let xCol := (pb.xWs.drop (idxBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := pwq_col_take_len hVal.hxL hIdxLt
  let RscatSh : Mem 64 → Prop := Shield (array64 ps.pX (pb.xWs.take (idxBV.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (idxBV.toNat * P.n + P.n)))
      (pb.xWs.drop (idxBV.toNat * P.n + P.n)) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    array64 st0.pTmpBeta tmpBNew ⋆ Rrest ⋆ R)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (iBV, ()) mI =>
          ∃ rLC rHC : List (BitVec 64),
            (pwqSpuProbHdr probPtr ps ⋆ array64 (ps.pX + idxBV * ps.n * 8#64) xCol ⋆
              pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
              array64 st0.pWork2n rLC ⋆ array64 rHiPtr rHC ⋆ RscatSh) mI ∧
            rLC.length = P.n ∧ rHC.length = P.n ∧ iBV.toNat ≤ P.n ∧
            (∀ t : Fin P.n,
              f64IsFinite (rLC.getD t.val 0#64) = true ∧ f64IsFinite (rHC.getD t.val 0#64) = true ∧
              (t.val < iBV.toNat →
                f64ValRat (rLC.getD t.val 0#64) ≤ P.res βNew t ∧
                P.res βNew t ≤ f64ValRat (rHC.getD t.val 0#64)) ∧
              (iBV.toNat ≤ t.val →
                f64ValRat (rLC.getD t.val 0#64) ≤ P.res βOld t ∧
                P.res βOld t ≤ f64ValRat (rHC.getD t.val 0#64))))
        (fun (iBV, ()) _ => P.n - iBV.toNat)
        ?_ ?_
      · intro _ _; sym => fsteps; tactic =>
          refine ⟨rLo3, rHi3, ?_, hrlL3, hrhL3, Nat.zero_le _, fun t =>
            ⟨(hRes3 t).1, (hRes3 t).2.1,
             fun h => absurd h (Nat.not_lt_zero _), fun _ => (hRes3 t).2.2⟩⟩
          dsimp only [RscatSh, xCol, tmpBNew]; unfold Shield
          rw [hColSp] at *; framecalc
      intro _ ⟨iBV, ⟨⟩⟩ mI ⟨rLC, rHC, hmI, hrlC, hrhC, hiLe, hInvI⟩ _
      have hUnpackI : ∀ (errC : BitVec 64) (rL rH : List (BitVec 64)) (m' : Mem 64),
          (pwqSpuProbHdr probPtr ps ⋆ array64 (ps.pX + idxBV * ps.n * 8#64) xCol ⋆
            pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
            array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆ RscatSh) m' →
          (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
            array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
            array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
            array64 st0.pTmpBeta tmpBNew ⋆ Rrest ⋆ R) m' := by
        intro errC rL rH m' hm'; rw [hColSp]; dsimp only [RscatSh, xCol] at hm'
        unfold Shield at hm'; fperm hm'
      sym =>
        fstep; fstep
        · -- `i < n` scatter step
          fsteps_nogrp
          · fcall hMulLo; rename_i pLo hpLo _
            fcall hMulHi; rename_i pHi hpHi _
            fsteps_nogrp
            fcall hSubLo; rename_i nl hnl
            fsteps_nogrp
            fcall hSubHi; rename_i nh hnh
            fsteps_nogrp
            fstep
            ftactic =>
              have hJerr3 : J () mI := by
                apply hJ () mI
                sym => fsteps_nogrp; tactic =>
                  exact hErrRet 3#64 rLC rHC tmpBNew _ hrlC hrhC htbNewL
                    (hUnpackI 3#64 rLC rHC _ (by framecalc))
              clear hJ
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hiLt : iBV.toNat < P.n := by
                      rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
                    rw [bv_inc iBV hiLt hVal.hnM rfl]; exact n_sub_lt hiLt
                · tactic =>
                    have hiLt : iBV.toNat < P.n := by
                      rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
                    have hi1 := bv_inc iBV hiLt hVal.hnM rfl
                    let iF : Fin P.n := ⟨iBV.toNat, hiLt⟩
                    have hxF : f64IsFinite (xCol[iBV.toNat]'(hxColL ▸ hiLt)) = true :=
                      (f64IsFinite_iff_expMask _).mpr (by assumption)
                    have hnlF : f64IsFinite nl = true :=
                      (f64IsFinite_iff_expMask nl).mpr (by assumption)
                    have hnhF : f64IsFinite nh = true :=
                      (f64IsFinite_iff_expMask nh).mpr (by assumption)
                    obtain ⟨_, hpHiF, hnlLe⟩ := hnl hnlF
                    obtain ⟨_, hpLoF, hnhGe⟩ := hnh hnhF
                    obtain ⟨_, _, hpLoLe⟩ := hpLo hpLoF
                    obtain ⟨_, _, hpHiGe⟩ := hpHi hpHiF
                    have hxEq : xCol[iBV.toNat]'(hxColL ▸ hiLt) =
                        pb.xWs.getD (idxBV.toNat * P.n + iBV.toNat) 0#64 := by
                      rw [getElem_eq_getD xCol 0#64 (hxColL ▸ hiLt) rfl]
                      exact pwq_col_take_getD hiLt
                    have hxVal : f64ValRat (xCol[iBV.toNat]'(hxColL ▸ hiLt)) = P.X iF idxF :=
                      hxEq ▸ hVal.hxVal iF idxF (hxEq ▸ hxF)
                    rw [hxVal] at hpLoLe hpHiGe
                    have hrlE := getElem_eq_getD rLC 0#64 (hrlC ▸ hiLt) rfl
                    have hrhE := getElem_eq_getD rHC 0#64 (hrhC ▸ hiLt) rfl
                    rw [hrlE] at hnlLe; rw [hrhE] at hnhGe
                    have hOld := (hInvI iF).2.2.2 (Nat.le_refl _)
                    have hResNew :
                        P.res βNew iF = P.res βOld iF - P.X iF idxF * f64ValRat valBV := by
                      have hfn : βNew = fun j => if j = idxF then f64ValRat valBV else βOld j :=
                        funext hβNewEq
                      rw [hfn]
                      exact pwq_res_update_single P βOld idxF (f64ValRat valBV) hIdxZero iF
                    refine ⟨rLC.set iBV.toNat nl, rHC.set iBV.toNat nh, by framecalc,
                      by simp [hrlC], by simp [hrhC], hi1.symm ▸ hiLt, fun t => ?_⟩
                    rw [list_set_getD_eq _ _ _ _ _ (hrlC ▸ hiLt),
                        list_set_getD_eq _ _ _ _ _ (hrhC ▸ hiLt)]
                    by_cases hti : t.val = iBV.toNat
                    · have htf : t = iF := Fin.ext hti; subst htf
                      dsimp only [iF]; simp only [↓reduceIte, hi1]
                      exact ⟨hnlF, hnhF,
                        fun _ => ⟨hResNew ▸ Rat.le_trans hnlLe (r_sub_le hOld.1 hpHiGe),
                                  hResNew ▸ Rat.le_trans (r_sub_le hOld.2 hpLoLe) hnhGe⟩,
                        fun h => absurd h (Nat.not_le_of_lt (Nat.lt_succ_self _))⟩
                    · simp only [hti, ↓reduceIte, hi1]
                      exact ⟨(hInvI t).1, (hInvI t).2.1,
                        fun h => (hInvI t).2.2.1 (n_lt_succ_ne h hti),
                        fun h => (hInvI t).2.2.2 (Nat.le_trans (Nat.le_succ _) h)⟩
          · tactic =>
              exact hErrRet 1#64 rLC rHC tmpBNew _ hrlC hrhC htbNewL
                (hUnpackI 1#64 rLC rHC _ (by framecalc))
        · -- `i == n` exit -> penalty update + `ih3`
          ftactic =>
            have hiEq : iBV.toNat = P.n := Nat.le_antisymm hiLe
              (by rw [← hnEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
            have hmFull := hUnpackI st0.cert.err_code rLC rHC mI hmI
            obtain ⟨⟨Rl, hRl⟩, _, _⟩ := pwq_certRo_lift (P := pwqSpuProbHdr probPtr ps ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
              array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
              array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
              array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
              pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
              array64 st0.pWork2n rLC ⋆ array64 rHiPtr rHC ⋆
              array64 st0.pTmpBeta tmpBNew ⋆ Rrest) (by fperm hmFull) hRo
            fsplit_wp (pwq_spu_pen_wp hAddHi hMulHi hVal hlam0L hrLt hr1 hIdxLt hIdxEq hStrictNew
              hIdxZero hValF hValNz hBoxIdx hMeIdx hCdIdx hrlC hrhC htbL3 hBetaF3 hIdxPrevLt
              hStrictPrev hSuppFrom hSuppTo hCard3 hBox3 hMe3 hCd3 hPen3
              (fun t => ⟨(hInvI t).1, (hInvI t).2.1, (hInvI t).2.2.1 (hiEq.symm ▸ t.isLt)⟩)
              hmFull hRl hErrRet ih3)

/-! ## 4. Loop 3 Validation & Main Entry (`pwq1_sparse_primal_upper_wp`) -/

private theorem pwq_spu_loop3_step3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr rHiPtr kBV penHi rBV idxBV valBV : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLo3 rHi3 tmpB3 : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {R Rrest : Mem 64 → Prop} {m3 : Mem 64}
    {J3 : Cont [i64, f64, i64]}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedPwqProb ps pb P ch)
    (hlam0L : lam0Ws.length = P.p) (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hMinEffB : minEffB = pwq1HasMinEff st0.flags)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hrLt : rBV.toNat < kBV.toNat) (hr1 : (rBV + 1#64).toNat = rBV.toNat + 1)
    (hIdxLt : idxBV.toNat < P.p)
    (hIdxEq : idxBV = certWs.getD ((st0.curPos + 1#64).toNat + 2 * rBV.toNat) 0#64)
    (hStrictNew : ∀ t : Nat, t < rBV.toNat →
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t) 0#64).toNat < idxBV.toNat)
    (hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0)
    (hInv3 : PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos + 1#64).toNat rBV.toNat
      rLo3 rHi3 tmpB3 penHi)
    (hm3Save : Unit → (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLo3 ⋆ array64 rHiPtr rHi3 ⋆
      array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3)
    (hm3G : (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
      pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m3)
    (hComp3 : pwq1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) m3)
    (hRw3 : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) m3)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (hErrRetG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
        pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m' → Q (false, ()) m')
    (ih3 : ∀ ys m', kBV.toNat - ys.2.2.1.toNat < kBV.toNat - rBV.toNat →
      (∃ rL' rH' tB' : List (BitVec 64),
        (pwqSpuProbHdr probPtr ps ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
          array64 st0.pWork2n rL' ⋆ array64 rHiPtr rH' ⋆
          array64 st0.pTmpBeta tB' ⋆ Rrest ⋆ R) m' ∧
        ys.2.2.1.toNat ≤ kBV.toNat ∧
        PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
          (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
          st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos + 1#64).toNat ys.2.2.1.toNat
          rL' rH' tB' ys.2.1) →
      J3 ys m') :
    wp Γ Q X (pwqSpuLoop3Step3Sub probPtr lam0Ptr compPtr certWPtr stPtr (st0.curPos + 1#64)
      ps.n compDB minEffB st0.pWork2n rHiPtr (J3, ()) penHi rBV idxBV valBV) m3 := by
  unfold pwqSpuLoop3Step3Sub
  have hloL := hVal.hloL; have hhiL := hVal.hhiL
  let pos0 := st0.curPos + 1#64
  let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
  obtain ⟨Rw3, hRw3'⟩ := hRw3
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  sym =>
    fstep; ftactic =>
      have hJe2 : J () m3 := by
        apply hJ () m3; sym => fsteps_nogrp; tactic => exact hErrRetG 2#64 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hValF : f64IsFinite valBV = true :=
            (f64IsFinite_iff_expMask valBV).mpr (by assumption)
          have hValNz : f64ValRat valBV ≠ 0 := fun hz => by
            have hfc : fcmpLeaf .eq .d valBV 0#64 = false := by assumption
            rw [(fcmpLeaf_eq_rat_eq hValF f64IsFinite_zero).mpr (by rwa [f64ValRat_zero])] at hfc
            cases hfc
          have hBoxIdx : loSat (P.lo idxF) (f64ValRat valBV) ∧
              hiSat (P.hi idxF) (f64ValRat valBV) := by
            have hloEq := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hIdxLt) rfl
            have hhiEq := getElem_eq_getD pb.hiWs 0#64 (hhiL ▸ hIdxLt) rfl
            exact ⟨pwq_loSat_of_fcmp_le (hVal.hloDec idxF) hValF (by rw [← hloEq]; assumption),
                   pwq_hiSat_of_fcmp_le (hVal.hhiDec idxF) hValF (by rw [← hhiEq]; assumption)⟩
          refine wp_join_same_eb (ts := [])
            (fun () => pwq1HasMinEff st0.flags = true →
              f64ValRat st0.deltaMin ≤ (f64ValRat valBV).abs)
            ?_ ?_
          · intro _ _
            sym =>
              fsteps_nogrp
              · tactic =>
                  intro hmf
                  have habsF : f64IsFinite (valBV &&& ivAbsMask) = true := by
                    unfold ivAbsMask; rwa [f64IsFinite_fabs]
                  have hle := (fcmpLeaf_eq_rat_ge habsF (hMinEff hmf).1).mp (by assumption)
                  unfold ivAbsMask at hle; rwa [f64ValRat_fabs valBV] at hle
              · tactic => exact hErrRetG 2#64 _ (by framecalc)
              · tactic =>
                  intro hmf; have hf : minEffB = false := by assumption
                  rw [hMinEffB, hmf] at hf; cases hf
          intro _ ⟨⟩ hMeIdx
          refine wp_join_same_eb (ts := [])
            (fun () => pwq1HasCompDist st0.flags = true → ∀ (t : Nat) (_ht : t < rBV.toNat),
              (if pwq1HasCompDist st0.flags then
                (compWs.getD (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat 0#64).toNat else 0) ≠
              (if pwq1HasCompDist st0.flags then (compWs.getD idxBV.toNat 0#64).toNat else 0))
            ?_ ?_
          · intro _ _
            have hIdxPrevLt := hInv3.2.2.2.2.2.1
            have hpM := hVal.hpM
            clear hm3Save hRo hVal hErrRet hAddHi hSubLo hSubHi hMulLo hMulHi hMinEff ih3
              hStrictNew hIdxZero hValF hValNz hBoxIdx hMeIdx
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcdT : pwq1HasCompDist st0.flags = true := by rw [← hCompD]; assumption
                  obtain ⟨Rc3, hRc3⟩ := hComp3 hcdT; have hcompL' := hcompL hcdT
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv_same (ts := [i64])
                        (fun (r0BV, ()) => r0BV.toNat ≤ rBV.toNat ∧
                          ∀ (t : Nat) (_ht0 : t < r0BV.toNat) (_ht : t < rBV.toNat),
                            (if pwq1HasCompDist st0.flags then
                              (compWs.getD (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat
                                0#64).toNat else 0) ≠
                            (if pwq1HasCompDist st0.flags then
                              (compWs.getD idxBV.toNat 0#64).toNat else 0))
                        (fun (r0BV, ()) => rBV.toNat - r0BV.toNat)
                        ?_ ?_
                      · intro _ _; sym => fsteps; tactic =>
                          exact ⟨Nat.zero_le _,
                            fun _ ht0 _ => absurd (h0BV ▸ ht0) (Nat.not_lt_zero _)⟩
                      intro _ ⟨r0BV, ⟨⟩⟩ ⟨hr0Le, hr0Inv⟩ _
                      by_cases hr0Done : rBV.toNat ≤ r0BV.toNat
                      · sym => fsteps; tactic =>
                          exact fun _ t ht => hr0Inv t (Nat.lt_of_lt_of_le ht hr0Done) ht
                      · have hr0Lt : r0BV.toNat < rBV.toNat := Nat.lt_of_not_ge hr0Done
                        have hr0LtK : r0BV.toNat < kBV.toNat := Nat.lt_trans hr0Lt hrLt
                        have h2kFit1 : st0.curPos.toNat + 1 + 2 * kBV.toNat ≤ certWs.length :=
                          hPos1 ▸ h2kFit
                        have hr0Fit : 2 * r0BV.toNat + st0.curPos.toNat + 1 < certWs.length :=
                          n_idx2_lt hr0LtK h2kFit1
                        have hr0Eq : 2 * r0BV.toNat + st0.curPos.toNat + 1 =
                            pos0.toNat + 2 * r0BV.toNat := by
                          dsimp only [pos0]; rw [hPos1]; exact n_idx2_eq _ _
                        have hr01 := bv64_add1_toNat r0BV
                          (Nat.lt_of_le_of_lt hr0Lt
                            (Nat.lt_of_le_of_lt (hInv3.2.2.2.2.2.2.2.2.2.1 ▸
                              (by unfold supportCount; exact finCount_le_card _))
                              (Nat.lt_of_le_of_lt hpM (by decide))))
                        have hPrevLt :
                            (certWs[2 * r0BV.toNat + st0.curPos.toNat + 1]'hr0Fit).toNat
                            < compWs.length := by
                          rw [hcompL', getElem_eq_getD certWs 0#64 hr0Fit hr0Eq]
                          exact hIdxPrevLt r0BV.toNat hr0Lt
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hErrRetG 2#64 _ (by framecalc)
                          · tactic => rw [hr01]; exact n_sub_lt hr0Lt
                          · tactic =>
                              refine ⟨hr01 ▸ hr0Lt, fun t ht0 ht => ?_⟩
                              rw [hr01] at ht0
                              by_cases hte : t = r0BV.toNat
                              · subst hte
                                have hcw0 := getElem_eq_getD certWs 0#64 hr0Fit hr0Eq
                                have hne : compWs[(certWs[2 * r0BV.toNat + st0.curPos.toNat +
                                  1]'hr0Fit).toNat]'hPrevLt ≠
                                  compWs[idxBV.toNat]'(hcompL' ▸ hIdxLt) := by assumption
                                intro hceq; simp only [hcdT, ↓reduceIte] at hceq
                                apply hne; apply BitVec.eq_of_toNat_eq
                                have hc1 := getElem_eq_getD compWs 0#64 hPrevLt
                                  (congrArg BitVec.toNat hcw0)
                                have hc2 := getElem_eq_getD compWs 0#64 (hcompL' ▸ hIdxLt) rfl
                                rw [hc1, hc2]; exact hceq
                              · exact hr0Inv t (n_lt_succ_ne ht0 hte) ht
              · tactic =>
                  intro hcd; have hf : compDB = false := by assumption
                  rw [hCompD, hcd] at hf; cases hf
          intro _ ⟨⟩ hCdIdx
          exact pwq_spu_scatter_wp hAddHi hSubLo hSubHi hMulLo hMulHi hRo hVal hlam0L
            hrLt hr1 hIdxLt hIdxEq hStrictNew hIdxZero hValF hValNz hBoxIdx hMeIdx hCdIdx
            hInv3 (hm3Save ()) hErrRet ih3

private theorem pwq_spu_r_strict_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr stPtr rHiPtr kBV rBV idxBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {certWs rLo3 rHi3 tmpB3 : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {R Rrest Rw3 : Mem 64 → Prop} {m3 : Mem 64}
    {J : Cont []}
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (h2kFit1 : st0.curPos.toNat + 1 + 2 * kBV.toNat ≤ certWs.length)
    (hrLt : rBV.toNat < kBV.toNat)
    (hrFitIdx : 2 * rBV.toNat + st0.curPos.toNat + 1 < certWs.length)
    (hcwIdx : certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'hrFitIdx = idxBV)
    (hStrictPrev : ∀ t₁ t₂ : Nat, t₁ < t₂ → t₂ < rBV.toNat →
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t₁) 0#64).toNat <
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t₂) 0#64).toNat)
    (hm3G : (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
      pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m3)
    (hRw3 : (array64 certWPtr certWs ⋆ Rw3) m3)
    (hErrRetG : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
        pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m' → Q (false, ()) m')
    (hJ : (∀ t : Nat, t < rBV.toNat →
      (certWs.getD ((st0.curPos + 1#64).toNat + 2 * t) 0#64).toNat < idxBV.toNat) → J () m3) :
    wp Γ Q X (pwqSpuRStrictSub certWPtr stPtr (st0.curPos + 1#64) rBV
      (certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'hrFitIdx) (J, ())) m3 := by
  unfold pwqSpuRStrictSub
  by_cases hr0 : rBV.toNat = 0
  · sym => fsteps_nogrp; tactic =>
      exact fun t ht => absurd (hr0 ▸ ht) (Nat.not_lt_zero _)
  · have hrPos : 1 ≤ rBV.toNat := Nat.pos_of_ne_zero hr0
    obtain ⟨rPrev, hrPrevNat, hrPrevEq⟩ :
        ∃ rPrev : BitVec 64, rPrev.toNat = rBV.toNat - 1 ∧ rPrev = rBV - 1 :=
      ⟨rBV - 1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hrPos), rfl⟩
    have hrPrevLtR : rPrev.toNat < rBV.toNat := hrPrevNat ▸ Nat.sub_lt hrPos Nat.zero_lt_one
    have hrPrevFit : 2 * rPrev.toNat + st0.curPos.toNat + 1 < certWs.length :=
      n_idx2_lt (Nat.lt_trans hrPrevLtR hrLt) h2kFit1
    sym =>
      fstep; fstep; fstep
      ftactic =>
        rw [show (rBV - 1, ()).fst = rPrev from hrPrevEq.symm]; clear hrPrevEq
        sym =>
          fsteps_nogrp
          · tactic => exact hErrRetG 2#64 _ (by framecalc)
          · tactic =>
              intro t ht
              have hprevEq : certWs[2 * rPrev.toNat + st0.curPos.toNat + 1]'hrPrevFit =
                  certWs.getD ((st0.curPos + 1#64).toNat + 2 * (rBV.toNat - 1)) 0#64 :=
                getElem_eq_getD certWs 0#64 hrPrevFit
                  (by rw [hPos1, hrPrevNat]; exact n_idx2_eq _ _)
              have hgt : (certWs.getD ((st0.curPos + 1#64).toNat + 2 * (rBV.toNat - 1))
                  0#64).toNat < idxBV.toNat := by
                have h : (certWs[2 * rPrev.toNat + st0.curPos.toNat + 1]'hrPrevFit).toNat
                    < (certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'hrFitIdx).toNat :=
                  by first | assumption | exact Nat.lt_of_not_ge (by assumption)
                rwa [hprevEq, hcwIdx] at h
              by_cases hlast : t = rBV.toNat - 1
              · subst hlast; exact hgt
              · exact Nat.lt_trans
                  (hStrictPrev t (rBV.toNat - 1)
                    (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt ht) hlast)
                    (Nat.sub_lt hrPos Nat.zero_lt_one)) hgt

private theorem pwq_spu_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hPointF : Γ.Has "pwq1_point_f_hi" pwq1PointFHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr rHiPtr kBV iInit : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLoWs rHiWs tmpB : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {R Rrest : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedPwqProb ps pb P ch)
    (hlam0L : lam0Ws.length = P.p) (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeK : kBV.toNat ≤ st0.cardK.toNat)
    (hkExact : pwq1HasExactK st0.flags = true → kBV.toNat = st0.cardK.toNat)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hMinEffB : minEffB = pwq1HasMinEff st0.flags)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hm2 : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆
      array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m2)
    (hInv0 : PwqSpuInv P (fun j => f64ValRat (lam0Ws.getD j.val 0#64))
      (fun j => if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0)
      st0.flags (f64ValRat st0.deltaMin) certWs (st0.curPos + 1#64).toNat 0 rLoWs rHiWs tmpB 0#64)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (hPack : ∀ (pHi errC curP : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 pHi errC curP ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' →
      (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr
          { st0 with cert := { st0.cert with P_hi := pHi, err_code := errC }, curPos := curP }
          { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.clGWs = sb0.clGWs → sb'.mpMaxWs = sb0.mpMaxWs → sb'.mpCntWs = sb0.mpCntWs →
      sb'.cjWs = sb0.cjWs → sb'.dhpWs = sb0.dhpWs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ certWs.length ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        pwqL0Obj P ch lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqSpuLoop3Sub probPtr lam0Ptr compPtr certWPtr stPtr kBV (st0.curPos + 1#64)
      ps.n ps.p compDB minEffB st0.pWork2n rHiPtr iInit) m2 := by
  unfold pwqSpuLoop3Sub
  let pos0 := st0.curPos + 1#64
  let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
  let compId : Fin P.p → Nat := fun j =>
    if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  refine wp_loop_inv (ts := [i64, f64, i64])
    (fun (_, penHi, rBV, ()) m3 =>
      ∃ rL3 rH3 tmpB3 : List (BitVec 64),
        (pwqSpuProbHdr probPtr ps ⋆
          array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
          array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
          array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
          array64 st0.pWork2n rL3 ⋆ array64 rHiPtr rH3 ⋆
          array64 st0.pTmpBeta tmpB3 ⋆ Rrest ⋆ R) m3 ∧
        rBV.toNat ≤ kBV.toNat ∧
        PwqSpuInv P lam0 compId st0.flags (f64ValRat st0.deltaMin) certWs pos0.toNat
          rBV.toNat rL3 rH3 tmpB3 penHi)
    (fun (_, _, rBV, ()) _ => kBV.toNat - rBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic => exact ⟨rLoWs, rHiWs, tmpB, hm2, Nat.zero_le _, hInv0⟩
  intro J3 ⟨_, penHi, rBV, ⟨⟩⟩ m3 ⟨rLo3, rHi3, tmpB3, hm3, hrLe, hInv3⟩ ih3
  have hRo3 := pwq_certRo_lift (m := m3) (P := pwqSpuProbHdr probPtr ps ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
    array64 st0.pWork2n rLo3 ⋆ array64 rHiPtr rHi3 ⋆ array64 st0.pTmpBeta tmpB3 ⋆ Rrest)
    (by fperm hm3) hRo
  obtain ⟨_, hComp3, ⟨Rw3, hRw3⟩⟩ := hRo3
  by_cases hrDone : kBV.toNat ≤ rBV.toNat
  · clear hRw3 hComp3
    have hrEqK : rBV.toNat = kBV.toNat := Nat.le_antisymm hrLe hrDone
    have hFeas : PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        (fun j => f64ValRat (tmpB3.getD j.val 0#64)) := by
      refine ⟨hInv3.2.2.2.2.2.2.2.2.2.2.1, ?_,
        hInv3.2.2.2.2.2.2.2.2.2.2.2.1, hInv3.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      unfold pwq1CardMode
      by_cases hex : pwq1HasExactK st0.flags = true
      · simp only [hex, ↓reduceIte, CardFeas]
        rw [hInv3.2.2.2.2.2.2.2.2.2.1, hrEqK]; exact hkExact hex
      · simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte, CardFeas]
        rw [hInv3.2.2.2.2.2.2.2.2.2.1, hrEqK]; exact hkLeK
    have hrlL3 := hInv3.1; have hrhL3 := hInv3.2.1; have htbL3 := hInv3.2.2.1
    have hpenF3 := hInv3.2.2.2.1; have hBetaF3 := hInv3.2.2.2.2.1
    have hRes3 := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hPen3 := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    sym =>
      fstep; fstep
      ftactic =>
        fsplit_wp (pwq_spu_datafit_wp hAddHi hPointF hVal hclen58 hPos1 h2kFit hsbWf
          hrlL3 hrhL3 htbL3 hpenF3 hBetaF3 hFeas hRes3 hPen3 hm3 hErrRet hPack hQ)
  · have hrLt : rBV.toNat < kBV.toNat := Nat.lt_of_not_ge hrDone
    have hr1 := bv64_add1_toNat rBV
      (Nat.lt_of_le_of_lt hrLt (Nat.lt_of_le_of_lt (Nat.le_trans hkLeP hVal.hpM) (by decide)))
    have hrlL3 := hInv3.1; have hrhL3 := hInv3.2.1; have htbL3 := hInv3.2.2.1
    have hm3Save : Unit → _ := fun _ => hm3
    have hm3G : (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
        pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m3 := by
      unfold pwqSpuGuardSh Shield; fperm hm3
    clear hm3
    have hErrRetG : ∀ (errC : BitVec 64) (m' : Mem 64),
        (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
          cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 256#64) st0.deltaMin ⋆
          pwqSpuGuardSh ps pb stPtr rHiPtr st0 rLo3 rHi3 tmpB3 Rrest ⋆ R) m' → Q (false, ()) m' :=
      fun errC m' hm' => hErrRet errC rLo3 rHi3 tmpB3 m' hrlL3 hrhL3 htbL3
        (by unfold pwqSpuGuardSh Shield at hm'; fperm hm')
    have h2kFit1 : st0.curPos.toNat + 1 + 2 * kBV.toNat ≤ certWs.length := hPos1 ▸ h2kFit
    have hrFitIdx : 2 * rBV.toNat + st0.curPos.toNat + 1 < certWs.length := n_idx2_lt hrLt h2kFit1
    have hrFitVal : 2 * rBV.toNat + st0.curPos.toNat + 2 < certWs.length :=
      n_idx2_val_lt hrLt h2kFit1
    let idxBV := certWs.getD (pos0.toNat + 2 * rBV.toNat) 0#64
    let valBV := certWs.getD (pos0.toNat + 2 * rBV.toNat + 1) 0#64
    have hcwIdx : certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'hrFitIdx = idxBV :=
      getElem_eq_getD certWs 0#64 hrFitIdx (by dsimp only [pos0]; rw [hPos1]; exact n_idx2_eq _ _)
    have hcwVal : certWs[2 * rBV.toNat + st0.curPos.toNat + 2]'hrFitVal = valBV :=
      getElem_eq_getD certWs 0#64 hrFitVal
        (by dsimp only [pos0]; rw [hPos1]; exact n_idx2_val_eq _ _)
    sym =>
      fsteps_nogrp
      · tactic => exact hErrRetG 2#64 _ (by framecalc)
      · ftactic =>
          have hIdxLt : idxBV.toNat < P.p := by
            have h : (certWs[2 * rBV.toNat + st0.curPos.toNat + 1]'hrFitIdx).toNat < ps.p.toNat :=
              by first | assumption | exact Nat.lt_of_not_ge (by assumption)
            rwa [hcwIdx, hVal.hp] at h
          let idxF : Fin P.p := ⟨idxBV.toNat, hIdxLt⟩
          refine wp_join_same_eb (ts := [])
            (fun () => ∀ t : Nat, t < rBV.toNat →
              (certWs.getD (pos0.toNat + 2 * t) 0#64).toNat < idxBV.toNat)
            ?_ ?_
          · intro J hJ
            exact pwq_spu_r_strict_wp hPos1 h2kFit1 hrLt hrFitIdx hcwIdx
              hInv3.2.2.2.2.2.2.1 hm3G hRw3 hErrRetG (fun h => hJ () h)
          intro _ ⟨⟩ hStrictNew
          have hIdxZero : f64ValRat (tmpB3.getD idxBV.toNat 0#64) = 0 :=
            Classical.byContradiction fun hnz => by
              obtain ⟨t, ht, hteq⟩ := hInv3.2.2.2.2.2.2.2.1 idxF hnz
              dsimp only [idxF] at hteq
              have hlt := hStrictNew t ht; rw [hteq] at hlt; exact Nat.lt_irrefl _ hlt
          rw [hcwIdx, hcwVal]
          fsplit_wp (pwq_spu_loop3_step3_wp hAddHi hSubLo hSubHi hMulLo hMulHi hRo hVal hlam0L
            hcompL hPos1 h2kFit hCompD hMinEffB hMinEff hrLt hr1 hIdxLt rfl hStrictNew hIdxZero
            hInv3 hm3Save hm3G hComp3 ⟨Rw3, hRw3⟩ hErrRet hErrRetG ih3)

private theorem pwq_spu_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hPointF : Γ.Has "pwq1_point_f_hi" pwq1PointFHiSpec)
    {probPtr lam0Ptr compPtr certWPtr stPtr rHiPtr kBV iInit : BitVec 64}
    {compDB minEffB : Bool}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {lam0Ws compWs certWs rLoWs rHiWs : List (BitVec 64)}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {R Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedPwqProb ps pb P ch)
    (hlam0L : lam0Ws.length = P.p) (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclen58 : certWs.length < 2 ^ 58)
    (hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hkLeK : kBV.toNat ≤ st0.cardK.toNat)
    (hkExact : pwq1HasExactK st0.flags = true → kBV.toNat = st0.cardK.toNat)
    (hkLeP : kBV.toNat ≤ P.p)
    (h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length)
    (hCompD : compDB = pwq1HasCompDist st0.flags) (hMinEffB : minEffB = pwq1HasMinEff st0.flags)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hrlL : rLoWs.length = P.n) (hrhL : rHiWs.length = P.n) (htmpL : sb0.tmpBetaWs.length = P.p)
    (hRow0 : ∀ i : Fin P.n,
      rLoWs.getD i.val 0#64 = pb.yWs.getD i.val 0#64 ∧
      rHiWs.getD i.val 0#64 = pb.yWs.getD i.val 0#64)
    (hm1 : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) m1)
    (hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m')
    (hPack : ∀ (pHi errC curP : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 pHi errC curP ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' →
      (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr
          { st0 with cert := { st0.cert with P_hi := pHi, err_code := errC }, curPos := curP }
          { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.clGWs = sb0.clGWs → sb'.mpMaxWs = sb0.mpMaxWs → sb'.mpCntWs = sb0.mpCntWs →
      sb'.cjWs = sb0.cjWs → sb'.dhpWs = sb0.dhpWs →
      PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ certWs.length ∧
        f64IsFinite st'.cert.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
        let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
        let compId : Fin P.p → Nat := fun j =>
          if pwq1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        let β : RVec P.p := fun j => f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
        PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β ∧
        pwqL0Obj P ch lam0 β ≤ f64ValRat st'.cert.P_hi) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqSpuLoop2Sub probPtr lam0Ptr compPtr certWPtr stPtr kBV (st0.curPos + 1#64)
      ps.n ps.p compDB minEffB st0.pWork2n rHiPtr iInit) m1 := by
  unfold pwqSpuLoop2Sub
  have hpEq := hVal.hp
  let Rsh2 : Mem 64 → Prop := Shield (pwqSpuProbHdr probPtr ps ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    cell64 (stPtr + 16#64) st0.cert.P_hi ⋆ cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 72#64) st0.pWork2n ⋆ cell64 (stPtr + 168#64) st0.flags ⋆
    cell64 (stPtr + 176#64) st0.cardK ⋆ cell64 (stPtr + 240#64) st0.curPos ⋆
    cell64 (stPtr + 256#64) st0.deltaMin ⋆ pwqSpuStShield stPtr st0 ⋆
    array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆ Rrest ⋆ R)
  refine wp_loop_inv (ts := [i64])
    (fun (jzBV, ()) m2 =>
      ∃ tmpB : List (BitVec 64),
        (cell64 (stPtr + 152#64) st0.pTmpBeta ⋆ array64 st0.pTmpBeta tmpB ⋆ Rsh2) m2 ∧
        tmpB.length = P.p ∧ jzBV.toNat ≤ P.p ∧
        ∀ t : Fin P.p, t.val < jzBV.toNat → tmpB.getD t.val 0#64 = 0#64)
    (fun (jzBV, ()) _ => P.p - jzBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      exact ⟨sb0.tmpBetaWs, by dsimp only [Rsh2]; unfold Shield; fperm hm1, htmpL, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  intro _ ⟨jzBV, ⟨⟩⟩ m2 ⟨tmpB, hm2, htbL, hjzLe, hZero⟩ _
  sym =>
    fstep; fstep
    · fsteps_nogrp
      · tactic =>
          have hjLt : jzBV.toNat < P.p := by
            rw [← hpEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
          rw [bv_inc jzBV hjLt hVal.hpM rfl]; exact n_sub_lt hjLt
      · tactic =>
          have hjLt : jzBV.toNat < P.p := by
            rw [← hpEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
          have hj1 := bv_inc jzBV hjLt hVal.hpM rfl
          refine ⟨tmpB.set jzBV.toNat 0#64, by framecalc, by simp [htbL], hj1.symm ▸ hjLt,
            fun t ht => ?_⟩
          rw [list_set_getD_eq _ _ _ _ _ (htbL ▸ hjLt), hj1] at *
          by_cases htj : t.val = jzBV.toNat
          · simp [htj]
          · simp only [htj, ↓reduceIte]; exact hZero t (n_lt_succ_ne ht htj)
    · fsteps_nogrp
      ftactic =>
        have hjEq : jzBV.toNat = P.p := Nat.le_antisymm hjzLe
          (by rw [← hpEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
        have hm2Full : (pwqSpuProbHdr probPtr ps ⋆
            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
            array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
            array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
            pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
            array64 st0.pWork2n rLoWs ⋆ array64 rHiPtr rHiWs ⋆
            array64 st0.pTmpBeta tmpB ⋆ Rrest ⋆ R) m2 := by
          dsimp only [Rsh2] at hm2; unfold Shield at hm2; fperm hm2
        exact pwq_spu_loop3_wp hAddHi hSubLo hSubHi hMulLo hMulHi hPointF hRo hVal hlam0L hcompL
          hclen58 hPos1 hkLeK hkExact hkLeP h2kFit hCompD hMinEffB hMinEff hsbWf hm2Full
          (pwqSpuInv_init hVal hrlL hrhL htbL hRow0 fun j => hZero j (hjEq.symm ▸ j.isLt))
          hErrRet hPack hQ

public section

theorem pwq1_sparse_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hPointF : Γ.Has "pwq1_point_f_hi" pwq1PointFHiSpec) :
    ∀ xs m Q X, pwq1SparsePrimalUpperSpec xs m Q X →
      Func.wp Γ pwq1_sparse_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclen58, hposLe, hsbWf, hKLeP, hM1, hMM, hMinEff, hLam0Ok, hQ⟩
  let rHiPtr := st0.pWork2n + ps.n * 8#64
  have h2nEq : sb0.w2nWs.length = P.n + P.n := by rw [hsbWf.2.2.1, Nat.two_mul]
  have hW2nSp : array64 st0.pWork2n sb0.w2nWs =
      (array64 st0.pWork2n (sb0.w2nWs.take P.n) ⋆ array64 rHiPtr (sb0.w2nWs.drop P.n)) := by
    have h1 := array64_split_at st0.pWork2n sb0.w2nWs P.n (h2nEq ▸ Nat.le_add_right P.n P.n)
    dsimp only [rHiPtr]; rw [bv64_mul8_eq hVal.hn hVal.hnM]; exact h1
  let rLo0 := sb0.w2nWs.take P.n; let rHi0 := sb0.w2nWs.drop P.n
  have hrl0L : rLo0.length = P.n := List.length_take_of_le (h2nEq ▸ Nat.le_add_right P.n P.n)
  have hrh0L : rHi0.length = P.n := by simp [rHi0, h2nEq]
  have htmp0L : sb0.tmpBetaWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2
  let Rrest : Mem 64 → Prop :=
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pClG sb0.clGWs ⋆ array64 st0.pMpMax sb0.mpMaxWs ⋆ array64 st0.pMpCnt sb0.mpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pDhpBuf sb0.dhpWs
  have hm0 : (pwqSpuProbHdr probPtr ps ⋆
      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
      array64 st0.pWork2n rLo0 ⋆ array64 rHiPtr rHi0 ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) mem := by
    unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem at hm
    rw [pwqStMem_split_spu, hW2nSp] at hm; dsimp only [rLo0, rHi0, Rrest]; fperm hm
  have hPack : ∀ (pHi errC curP : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 pHi errC curP ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' →
      (PwqProbMem probPtr ps pb ⋆
        PwqStateMem stPtr
          { st0 with cert := { st0.cert with P_hi := pHi, err_code := errC }, curPos := curP }
          { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } ⋆ R) m' := by
    intro pHi errC curP rL rH tB m' hrlL hm'
    unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem
    rw [← pwqStMem_join_spu stPtr st0 pHi errC curP, array64_append, hrlL,
      ← bv64_mul8_eq hVal.hn hVal.hnM]
    dsimp only [rHiPtr, Rrest] at hm' ⊢; fperm hm'
  have hErrRet : ∀ (errC : BitVec 64) (rL rH tB : List (BitVec 64)) (m' : Mem 64),
      rL.length = P.n → rH.length = P.n → tB.length = P.p →
      (pwqSpuProbHdr probPtr ps ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
        array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
        pwqSpuStateCells stPtr st0 st0.cert.P_hi errC st0.curPos ⋆
        array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
        array64 st0.pTmpBeta tB ⋆ Rrest ⋆ R) m' → Q (false, ()) m' := by
    intro errC rL rH tB m' hrlL hrhL htbL hm'
    have hWf' : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } :=
      ⟨hsbWf.1, hsbWf.2.1, by simp [hrlL, hrhL, Nat.two_mul],
       hsbWf.2.2.2.1, hsbWf.2.2.2.2.1, hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, htbL⟩
    exact hQ false { st0 with cert := { st0.cert with err_code := errC } }
      { sb0 with w2nWs := rL ++ rH, tmpBetaWs := tB } m'
      (pwqPtEq_refl st0) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hWf'
      (hPack st0.cert.P_hi errC st0.curPos rL rH tB m' hrlL hm') (fun h => nomatch h)
  obtain ⟨_, _, ⟨Rw0, hRw0⟩⟩ := pwq_certRo_lift (P := pwqSpuProbHdr probPtr ps ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
    array64 st0.pWork2n rLo0 ⋆ array64 rHiPtr rHi0 ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest) (by fperm hm0) hRo
  have hnEq := hVal.hn; have hpEq := hVal.hp; have hyL := hVal.hyL
  clear hm
  sym =>
    fsteps_nogrp
    · tactic => exact hErrRet 8#64 rLo0 rHi0 sb0.tmpBetaWs _ hrl0L hrh0L htmp0L (by framecalc)
    · fstep
      ftactic =>
        have hJerr2 : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic =>
            exact hErrRet 2#64 rLo0 rHi0 sb0.tmpBetaWs _ hrl0L hrh0L htmp0L (by framecalc)
        clear hJ
        have hPosLt : st0.curPos.toNat < certWs.length := by
          rw [← hclenEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hPos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
          bv64_add1_toNat st0.curPos (Nat.lt_of_le_of_lt hPosLt (Nat.lt_trans hclen58 (by decide)))
        let kBV := certWs[st0.curPos.toNat]'hPosLt
        sym =>
          fsteps_nogrp
          ftactic =>
            have hkLeK : kBV.toNat ≤ st0.cardK.toNat := Nat.le_of_not_lt (by assumption)
            have hkLeP : kBV.toNat ≤ P.p := by
              rw [← hpEq]; exact Nat.le_of_not_lt (by assumption)
            refine wp_join_same_eb (ts := [])
              (fun () => pwq1HasExactK st0.flags = true → kBV.toNat = st0.cardK.toNat)
              ?_ ?_
            · intro _ _
              sym =>
                fsteps_nogrp
                · tactic =>
                    intro _; have he : certWs[st0.curPos.toNat]'hPosLt = st0.cardK := by assumption
                    dsimp only [kBV]; rw [he]
                · tactic =>
                    intro hex; have hf : (st0.flags &&& 1#64) = 0#64 := by assumption
                    unfold pwq1HasExactK pwq1FlagExactK at hex; simp [hf] at hex
            intro _ ⟨⟩ hkExact
            sym =>
              fsteps_nogrp
              · tactic =>
                  exact hErrRet 8#64 rLo0 rHi0 sb0.tmpBetaWs _ hrl0L hrh0L htmp0L (by framecalc)
              · ftactic =>
                  have hsumLt : st0.curPos.toNat + 1 + 2 * kBV.toNat < 2 ^ 64 :=
                    Nat.lt_of_lt_of_le (Nat.add_lt_add
                      (Nat.lt_of_le_of_lt hPosLt
                        (Nat.lt_trans hclen58 (by decide : 2 ^ 58 < 2 ^ 63)))
                      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans hkLeP hVal.hpM))
                        (by decide : 2 * pwq1MaxP < 2 ^ 63))) (by decide)
                  have h2kFit : (st0.curPos + 1#64).toNat + 2 * kBV.toNat ≤ certWs.length := by
                    rw [hPos1, ← hclenEq, ← Nat.mod_eq_of_lt hsumLt]
                    dsimp only [kBV]; assumption
                  let Rsh1 : Mem 64 → Prop := Shield (array64 ps.pX pb.xWs ⋆
                    array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
                    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
                    pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
                    array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R)
                  refine wp_loop_inv (ts := [i64])
                    (fun (iBV, ()) m1 =>
                      ∃ rL rH : List (BitVec 64),
                        (pwqSpuProbHdr probPtr ps ⋆ array64 ps.pY pb.yWs ⋆
                          array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆ Rsh1) m1 ∧
                        rL.length = P.n ∧ rH.length = P.n ∧ iBV.toNat ≤ P.n ∧
                        ∀ t : Fin P.n, t.val < iBV.toNat →
                          rL.getD t.val 0#64 = pb.yWs.getD t.val 0#64 ∧
                          rH.getD t.val 0#64 = pb.yWs.getD t.val 0#64)
                    (fun (iBV, ()) _ => P.n - iBV.toNat)
                    ?_ ?_
                  · intro _ _; sym => fsteps; tactic =>
                      exact ⟨rLo0, rHi0, by dsimp only [Rsh1]; unfold Shield; fperm hm0,
                        hrl0L, hrh0L, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  intro _ ⟨iBV, ⟨⟩⟩ m1 ⟨rL, rH, hm1, hrlL, hrhL, hiLe, hRow⟩ _
                  sym =>
                    fstep; fstep
                    · fsteps_nogrp
                      · tactic =>
                          have hiLt : iBV.toNat < P.n := by
                            rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          rw [bv_inc iBV hiLt hVal.hnM rfl]; exact n_sub_lt hiLt
                      · tactic =>
                          have hiLt : iBV.toNat < P.n := by
                            rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          have hi1 := bv_inc iBV hiLt hVal.hnM rfl
                          have hyE := getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) rfl
                          refine ⟨rL.set iBV.toNat (pb.yWs[iBV.toNat]'(hyL ▸ hiLt)),
                            rH.set iBV.toNat (pb.yWs[iBV.toNat]'(hyL ▸ hiLt)),
                            by framecalc, by simp [hrlL], by simp [hrhL], hi1.symm ▸ hiLt,
                            fun t ht => ?_⟩
                          rw [list_set_getD_eq _ _ _ _ _ (hrlL ▸ hiLt),
                              list_set_getD_eq _ _ _ _ _ (hrhL ▸ hiLt), hi1] at *
                          by_cases hti : t.val = iBV.toNat
                          · simp [hti, hyE]
                          · simp only [hti, ↓reduceIte]; exact hRow t (n_lt_succ_ne ht hti)
                    · fsteps_nogrp
                      ftactic =>
                        have hiEq : iBV.toNat = P.n := Nat.le_antisymm hiLe
                          (by rw [← hnEq]
                              first | assumption | exact Nat.le_of_not_lt (by assumption))
                        have hm1Full : (pwqSpuProbHdr probPtr ps ⋆
                            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                            array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                            array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
                            array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
                            array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
                            array64 ps.pHi pb.hiWs ⋆
                            pwqSpuStateCells stPtr st0 st0.cert.P_hi st0.cert.err_code st0.curPos ⋆
                            array64 st0.pWork2n rL ⋆ array64 rHiPtr rH ⋆
                            array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ Rrest ⋆ R) m1 := by
                          dsimp only [Rsh1] at hm1; unfold Shield at hm1; fperm hm1
                        have hQ' : ∀ (ok : Bool) (st' : BwenPwqStateStruct) (sb' : PwqBufs)
                            (m' : Mem 64),
                            PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp →
                            st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                            st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
                            sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                            sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
                            sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
                            sb'.clGWs = sb0.clGWs → sb'.mpMaxWs = sb0.mpMaxWs →
                            sb'.mpCntWs = sb0.mpCntWs → sb'.cjWs = sb0.cjWs →
                            sb'.dhpWs = sb0.dhpWs →
                            PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                            (PwqProbMem probPtr ps pb ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
                            (ok = true →
                              st0.curPos.toNat ≤ st'.curPos.toNat ∧
                              st'.curPos.toNat ≤ certWs.length ∧
                              f64IsFinite st'.cert.P_hi = true ∧
                              (∀ j : Fin P.p, f64IsFinite (sb'.tmpBetaWs.getD j.val 0#64) = true) ∧
                              let lam0 : RVec P.p := fun j => f64ValRat (lam0Ws.getD j.val 0#64)
                              let compId : Fin P.p → Nat := fun j =>
                                if pwq1HasCompDist st0.flags then
                                  (compWs.getD j.val 0#64).toNat else 0
                              let β : RVec P.p := fun j =>
                                f64ValRat (sb'.tmpBetaWs.getD j.val 0#64)
                              PwqFeas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
                                compId β ∧
                              pwqL0Obj P ch lam0 β ≤ f64ValRat st'.cert.P_hi) →
                            Q (ok, ()) m' := fun ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                              h12 h13 h14 h15 h16 h17 h18 h19 h20 hok =>
                          hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
                            h17 h18 h19 h20 fun ht => by rw [hclenEq]; exact hok ht
                        fsplit_wp (pwq_spu_loop2_wp hAddHi hSubLo hSubHi hMulLo hMulHi hPointF hRo
                          hVal hlam0L hcompL hclen58 hPos1 hkLeK hkExact hkLeP h2kFit rfl rfl
                          hMinEff hsbWf hrlL hrhL htmp0L (fun t => hRow t (hiEq.symm ▸ t.isLt))
                          hm1Full hErrRet hPack hQ')

theorem pwq1_pool_insert_wp (Γ : Env) :
    ∀ xs m Q X, pwq1PoolInsertSpec xs m Q X →
      Func.wp Γ pwq1_pool_insert_body xs m Q X :=
  PrimalPoolHelpers.pwq1_pool_insert_wp Γ

end

#assert_std3 pwq1_sparse_primal_upper_wp
#assert_std3 pwq1_pool_insert_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPool
