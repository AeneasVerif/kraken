/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.ReplayStream`: WP Proof for `pwq1_replay_stream` (`<= std3`)

Verifies Function 17 (`pwq1_replay_stream`, `bwen_pwq_l0_checker.h:1094-1135`):
single-pass DFS `PWC1` proof-tree stream replay initializing the root node on the stack,
dispatching all 12 opcodes (`OP_SPARSE_BETA`, `OP_BRANCH`, `OP_SOS1_{BRANCH,SPLIT,SINGLETON}`,
`OP_INFEAS`, `OP_COLLAPSE{0,1}`, `OP_DUAL_PRUNE`, `OP_CLOSE_LEAF`, `OP_SCREEN`, `OP_OBBT`),
tracking OBBT upper-bound refinement (`PwqObbtBoxRefines`), and verifying stack exhaustion and
nonempty Top-`M` pool termination.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayStream

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers (wp_with_mem)
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (list_set_getD_eq)
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

fc_unfold repStCells

/-! ## 1. Loop Invariant, Failure Continuation, & Subexpression Anchors -/

private theorem n_le_lt58_add1_lt60 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c < d) (h4 : d < 2 ^ 58) : a + 1 < 2 ^ 60 :=
  Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans h3 h4)))
    (by decide : 2 ^ 58 + 1 < 2 ^ 60)

private def ReplayFailQ (probPtr stPtr : BitVec 64) (ps : BwenPwqProbStruct)
    (pb0 : PwqProbBufs) (P0 : UnifiedProb) (st0 : BwenPwqStateStruct)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
    PwqPtEq st' st0 →
    pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs →
    pb'.wPosWs = pb0.wPosWs → pb'.wNegWs = pb0.wNegWs →
    pb'.dLoWs = pb0.dLoWs → pb'.dHiWs = pb0.dHiWs →
    pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
    pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
    (pwq1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
    PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
    Q (false, ()) m'

private def PwqPbEq (pbE pb0 : PwqProbBufs) (p : Nat) (flags : BitVec 64) : Prop :=
  pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧
  pbE.wPosWs = pb0.wPosWs ∧ pbE.wNegWs = pb0.wNegWs ∧
  pbE.dLoWs = pb0.dLoWs ∧ pbE.dHiWs = pb0.dHiWs ∧
  pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
  pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = p ∧
  (pwq1HasObbt flags = false → pbE.hiWs = pb0.hiWs)

private def ReplayEvInv (probPtr stPtr : BitVec 64) (ps : BwenPwqProbStruct)
    (pb0 : PwqProbBufs) (P0 : UnifiedProb) (ch : PwqChannels P0.n)
    (lam0 : RVec P0.p) (compId : Fin P0.p → Nat)
    (st0 : BwenPwqStateStruct) (clenW : BitVec 64) (tol : Rat)
    (R : Mem 64 → Prop) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (hiE : Fin P0.p → Option Rat) (hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true)
    (pbE : PwqProbBufs) (stE : BwenPwqStateStruct) (sbE : PwqBufs),
    PwqPbEq pbE pb0 P0.p st0.flags ∧
    ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch ∧
    PwqObbtBoxRefines P0 ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol hiE ∧
    PwqPtEq stE st0 ∧
    PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stE sbE ⋆ R) mE ∧
    ev ≤ st0.nEvents.toNat ∧
    ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat ≤ ev ∧
    (0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true) ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch lam0 st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin) compId st0.poolM.toNat
      (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)

private c0_subexpr! replayExitSub from pwq1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! replayBodySub from pwq1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzT]

private c0_subexpr! replayTag1Sub from replayBodySub at
  [to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! replayTags2to12Sub from replayBodySub at
  [to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF]

private c0_subexpr! replayTags6to12Sub from replayTags2to12Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

private c0_subexpr! replayTags9to12Sub from replayTags6to12Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]

/-! ## 2. Exit Verification (`replay_exit_wp`) -/

private theorem replay_exit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr clenW stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hmE : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stE sbE ⋆ R) mE)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (hQ : ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (sb' : PwqBufs)
      (m' : Mem 64), PwqPtEq st' st0 →
      pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs →
      pb'.wPosWs = pb0.wPosWs → pb'.wNegWs = pb0.wNegWs →
      pb'.dLoWs = pb0.dLoWs → pb'.dHiWs = pb0.dHiWs →
      pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
      pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
      (pwq1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
      PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        1 ≤ st'.poolLen.toNat ∧ st'.poolLen.toNat ≤ st0.poolM.toNat ∧
        0 < st'.leavesChecked.toNat ∧ f64IsFinite st'.minDLo = true ∧
        PwqColNormCacheOk P0 pb' sb'.colNormHiWs sb'.colNormOkBs ∧
        PoolWordsFinite P0.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs ∧
        (∃ (hi' : Fin P0.p → Option Rat) (hbox' : ∀ j, optBoundLe (P0.lo j) (hi' j) = true),
          ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P0 hi' hbox') ch) ∧
        let lam0 : RVec P0.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P0.p → Nat := fun k =>
          if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P0.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        PwqPoolInv P0 ch lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) []) →
      Q (ok, ()) m') :
    wp Γ Q X (replayExitSub clenW stPtr) mE := by
  unfold replayExitSub
  have hmEU := replay_unpSt stE sbE mE hmE
  have hErrF : ∀ m', (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo,
      ps.pDHi, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
      repStCells stPtr stE 8#64 stE.sp stE.curPos ⋆
      array (t := i8) stE.pStackAssign sbE.stackAssignBs ⋆
      array64 stE.pStackMm sbE.stackMmWs ⋆ repBufShield ps pbE stE sbE ⋆ R) m' →
      Q (false, ()) m' := fun m' hm' =>
    hQ false pbE { stE with cert := { stE.cert with err_code := 8#64 } } sbE m' hPtE
      hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
      hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
      hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.2 hWfE
      (replay_packSt stE sbE 8#64 stE.sp stE.curPos sbE.stackAssignBs sbE.stackMmWs m' hm')
      (fun h => nomatch h)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := []) (fun () => True)
        (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErrF _ (by framecalc))
        (fun J1 hJ1 => ?_)
      sym =>
        fsteps
        · tactic => trivial
        · tactic => trivial
        · tactic => trivial
        · tactic => trivial
        · tactic =>
            have hsp0 : stE.sp = 0#64 := by assumption
            have hplNe : stE.poolLen ≠ 0#64 := by assumption
            have hlcNe : stE.leavesChecked ≠ 0#64 := by assumption
            have hmdF : f64IsFinite stE.minDLo = true :=
              (f64IsFinite_iff_expMask stE.minDLo).mpr (by assumption)
            have hsp0N : stE.sp.toNat = 0 := by rw [hsp0]; rfl
            exact hQ true pbE stE sbE mE hPtE
              hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
              hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
              hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.2
              hWfE hmE fun _ =>
              ⟨bv_pos_of_ne0 hplNe, hplE, bv_pos_of_ne0 hlcNe, hmdF, hCnE, hPFinE,
                ⟨hiE, hboxE, hValE⟩,
                pwqObbt_poolInv_transfer_back hRefE (by rw [hsp0N] at hInvE; exact hInvE)⟩
        · tactic => trivial

/-! ## 3. Opcode Dispatch Helpers (`tag 1`, `tags 9..12`, `tags 6..12`, `tags 2..12`) -/

private theorem replay_tag1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "pwq1_sparse_primal_upper" pwq1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "pwq1_pool_insert" pwq1PoolInsertSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr evBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont []}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hLam0Ok : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hlcLe : stE.leavesChecked.toNat ≤ evBV.toNat)
    (hmdOk : 0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (hmE1 : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → JevN () m')
    (hQFail : ReplayFailQ probPtr stPtr ps pb0 P0 st0 R Q) :
    wp Γ Q X (replayTag1Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p (JevN, ())) mCur := by
  unfold replayTag1Sub
  let PEff := pwqUnifiedProbWithHi P0 hiE hboxE
  let stE1 : BwenPwqStateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : PwqPtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hFlE := pt_flags hPtE; have hKE := pt_cardK hPtE; have hME := pt_poolM hPtE
  have hMdE := pt_maxDepth hPtE; have hDmE := pt_deltaMin hPtE
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
    (hSparse _ mCur _ X
      ⟨ps, pbE, PEff, ch, lam0Ws, compWs, certWs, stE1, sbE, R, hmE1,
        hFlE ▸ hRo, hValE, hlam0L, hFlE ▸ hcompL, hclenEq, hclen58, hcur1Le,
        hME ▸ hMdE ▸ hWfE, hKE ▸ hKLe, hME ▸ hM1, hME ▸ hMM,
        hFlE ▸ hDmE ▸ hMinEff, hLam0Ok,
        fun okS stS sbS mS hPtS hplS hspS hlcS hmdS _ _ hPhiS hBetaS hCnHS hCnOS
          hSaS hSmS _ _ _ _ _ hWfS hmS hPostS => ?_⟩)
  have hPtSE := pwqPtEq_trans hPtS hPtE1
  have hWfS0 : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbS := by
    rwa [hME, hMdE] at hWfS
  cases okS
  · sym => fsteps; tactic =>
      exact hQFail pbE stS sbS mS hPtSE
        hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.2
        hWfS0 hmS
  obtain ⟨hcurMono, hcurSL, hpHiF, htbFin, hFeas, hObjLe⟩ := hPostS rfl
  have hmSU := replay_unpSt stS sbS mS hmS
  have hpoolMS : stS.poolM = st0.poolM := pt_poolM hPtSE
  have hPp : ps.p.toNat = P0.p := hValE.hp
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmSU
      let Rins : Mem 64 → Prop :=
        PwqProbMem probPtr ps pbE ⋆
        array64 stS.pWork2n sbS.w2nWs ⋆ array64 stS.pColNormHi sbS.colNormHiWs ⋆
        array (t := i8) stS.pColNormOk sbS.colNormOkBs ⋆
        array (t := i8) stS.pStackAssign sbS.stackAssignBs ⋆ array64 stS.pStackMm sbS.stackMmWs ⋆
        array64 stS.pClG sbS.clGWs ⋆ array64 stS.pMpMax sbS.mpMaxWs ⋆
        array64 stS.pMpCnt sbS.mpCntWs ⋆ array64 stS.pCjBuf sbS.cjWs ⋆
        array64 stS.pDhpBuf sbS.dhpWs ⋆ R
      have hmSIns : (BwenPwqStateMem stPtr stS ⋆ array64 stS.pPoolPHi sbS.poolPHiWs ⋆
          array64 stS.pPoolBeta sbS.poolBetaWs ⋆ array64 stS.pTmpBeta sbS.tmpBetaWs ⋆ Rins) mS := by
        unfold PwqStateMem at hmS; dsimp only [Rins]; fperm hmS
      have htbL : sbS.tmpBetaWs.length = ps.p.toNat := by
        rw [hPp]; exact hWfS0.2.2.2.2.2.2.2.2.2.2.2.2
      have htbFin' : ∀ j : Fin ps.p.toNat, f64IsFinite (sbS.tmpBetaWs.getD j.val 0#64) = true :=
        fun j => htbFin ⟨j.val, hPp ▸ j.isLt⟩
      have hlenE : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).len =
          stE.poolLen.toNat := by simp [decodePool, TopMPool.len]
      have hpHiAt : ∀ k < stE.poolLen.toNat,
          (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).pHi k =
            f64ValRat (sbE.poolPHiWs.getD k 0#64) := fun k hk => by
        simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD, hk, decodePoolEntry]
      refine head_wp_call
        (vs := (stPtr, stS.pTmpBeta, stS.cert.P_hi, ps.p, stS.poolM, ())) rfl
        (hPoolIns (stPtr, stS.pTmpBeta, stS.cert.P_hi, ps.p, stS.poolM, ()) mS _ X
          ⟨stS, sbS.poolPHiWs, sbS.poolBetaWs, sbS.tmpBetaWs, Rins, hmSIns,
            by rw [hPp]; exact hValE.hp1, by rw [hPp]; exact hValE.hpM,
            by rw [hpoolMS]; exact hM1, by rw [hpoolMS]; exact hMM, rfl,
            by rw [hpoolMS, hplS]; exact hplE,
            by rw [hpoolMS]; exact hWfS0.1, by rw [hpoolMS, hPp]; exact hWfS0.2.1,
            htbL, hpHiF, htbFin', by rw [hPp, hplS, hPhiS, hBetaS]; exact hPFinE,
            by rw [hPp, hplS, hPhiS, hBetaS]
               exact fun a b ha hb hne =>
                 hInvE.1.2.2.1 a b (hlenE.symm ▸ ha) (hlenE.symm ▸ hb) hne,
            by rw [hplS, hPhiS]; intro a b hab hb
               have h := hInvE.1.2.2.2 a b hab (hlenE.symm ▸ hb)
               have h1 := hpHiAt a (Nat.lt_of_le_of_lt hab hb)
               have h2 := hpHiAt b hb
               rw [← h1, ← h2]; exact h,
            fun retLen pHi' pBeta' mP hpHiL hpBetaL hmP hretLe hPFin' hStep => ?_⟩)
      sym =>
        fsteps_nogrp
        tactic =>
          let stP : BwenPwqStateStruct := { stS with poolLen := retLen }
          let sbP : PwqBufs := { sbS with poolPHiWs := pHi', poolBetaWs := pBeta' }
          have hWfP : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbP :=
            ⟨hpoolMS ▸ hpHiL, by rwa [hpoolMS, hPp] at hpBetaL,
             hWfS0.2.2.1, hWfS0.2.2.2.1, hWfS0.2.2.2.2.1, hWfS0.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.2.2.1,
             hWfS0.2.2.2.2.2.2.2.2.2.2.2.1, hWfS0.2.2.2.2.2.2.2.2.2.2.2.2⟩
          rw [hPp, hpoolMS, hplS, hPhiS, hBetaS] at hStep
          refine ⟨hiE, hboxE, pbE, stP, sbP, hPbEq, hValE,
            pwqObbtBoxRefines_pool_mono hRefE
              (fun hfull hMp => pwqObbt_poolInsert_top_mono hInvE.1.2.2.2 hStep hfull hMp),
            hPtSE, hWfP,
            by unfold PwqStateMem; dsimp only [stP, sbP, Rins] at hmP ⊢; fperm hmP,
            Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurMono, hcurSL,
            Nat.le_trans (hlcS ▸ hlcLe) (Nat.le_succ _),
            fun hpos => hmdS ▸ hmdOk (hlcS ▸ hpos),
            hpoolMS ▸ hretLe, hspS ▸ hspE,
            by dsimp only [sbP]; rw [hCnHS, hCnOS]; exact hCnE,
            by dsimp only [stP, sbP]; rwa [hPp] at hPFin', ?_⟩
          dsimp only [stP, sbP]; rw [hspS, hSaS, hSmS]
          rw [hFlE, hKE, hDmE] at hFeas
          exact pwqPoolInv_pool_insert
            (e := ⟨fun j => f64ValRat (sbS.tmpBetaWs.getD j.val 0#64), f64ValRat stS.cert.P_hi⟩)
            hM1 hInvE hFeas hObjLe hStep

private theorem replay_tags9to12_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hDualLeaf : Γ.Has "pwq1_step_dual_leaf" pwq1StepDualLeafSpec)
    (hScreen : Γ.Has "pwq1_step_screen" pwq1StepScreenSpec)
    (hObbt : Γ.Has "pwq1_step_obbt" pwq1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr evBV tagBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont []}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hObbtHyp : pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : pwc1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : PwqCsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValidE : PwqValidProb (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcLe : stE.leavesChecked.toNat ≤ evBV.toNat)
    (hmdOk : 0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (hmE1 : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → JevN () m')
    (hQFail : ReplayFailQ probPtr stPtr ps pb0 P0 st0 R Q) :
    wp Γ Q X (replayTags9to12Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tagBV (JevN, ()))
      mCur := by
  unfold replayTags9to12Sub
  let PEff := pwqUnifiedProbWithHi P0 hiE hboxE
  let lam0 : RVec P0.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P0.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let stE1 : BwenPwqStateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : PwqPtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hFlE := pt_flags hPtE; have hKE := pt_cardK hPtE; have hME := pt_poolM hPtE
  have hMdE := pt_maxDepth hPtE; have hNcE := pt_nComps hPtE; have hStrE := pt_stride hPtE
  have hDmE := pt_deltaMin hPtE; have hNchE := pt_nCoeffHi hPtE; have hEtE := pt_etaN hPtE
  have hFailSame : ∀ (st' : BwenPwqStateStruct) (sb' : PwqBufs) (m' : Mem 64),
      PwqPtEq st' st0 → PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr st' sb' ⋆ R) m' → Q (false, ()) m' :=
    fun st' sb' m' h1 h2 h3 =>
      hQFail pbE st' sb' m' h1 hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1
        hPbEq.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.2 h2 h3
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  sym =>
    fstep; ftactic =>
      have hJtriv : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch lam0 compId st0 clenW
          (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → J () m' := by
        intro m' hInv'; apply hJ () m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJleaf : (tagBV = pwq1OpDualPrune ∨ tagBV = pwq1OpCloseLeaf) → J () mCur := by
            intro hTagL
            apply hJ () mCur
            have hPrevTag : certWs.getD (stE1.curPos.toNat - 1) 0#64 = tagBV := by
              dsimp only [stE1]; rw [hcur1, Nat.add_sub_cancel, hTagEq]
            refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
              (hDualLeaf _ mCur _ X
                ⟨ps, pbE, PEff, ch, lam0Ws, compWs, certWs, stE1, sbE, R, hmE1,
                  hFlE ▸ hRo, hValE, hlam0L, hFlE ▸ hcompL, hclenEq, hclenHdr, hclen58,
                  by dsimp only [stE1]; rw [hcur1]; exact Nat.le_add_left 1 _, hcur1Le,
                  by rw [hPrevTag]; exact hTagL, htolF, htolNN, hME ▸ hMdE ▸ hWfE, hStrE ▸ hStrEq,
                  hKE ▸ hKLe, hME ▸ hM1, hME ▸ hMM, hME ▸ hplE, hMdE ▸ hspE, hMdE ▸ hmdLe,
                  n_le_lt58_add1_lt60 hlcLe hevCur hcurLt hclen58, hmdOk, hNchE ▸ hEtE ▸ hCs,
                  hCnE, hPFinE, hFlE ▸ hDmE ▸ hMinEff,
                  ⟨hFlE ▸ hNcE ▸ hValidE, hlam0Fin,
                    by rw [hFlE, hKE, hME, hStrE, hDmE]; exact hInvE⟩,
                  fun okD stD sbD mD hPtD hplD hspD hPhiD hBetaD hSaD hSmD hWfD hmD hPostD => ?_⟩)
            have hPtDE := pwqPtEq_trans hPtD hPtE1
            have hWfD0 : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbD := by
              rwa [hME, hMdE] at hWfD
            cases okD
            · sym => fsteps; tactic => exact hFailSame stD sbD mD hPtDE hWfD0 hmD
            obtain ⟨hcurM, hcurL, hlcInc, hmdF, hCnD, hInvD⟩ := hPostD rfl
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨hiE, hboxE, pbE, stD, sbD, hPbEq, hValE,
                  by rw [hplD, hPhiD, hBetaD]; exact hRefE,
                  hPtDE, hWfD0, hmD, Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurM, hcurL,
                  by rw [hlcInc]; exact Nat.add_le_add_right hlcLe 1, fun _ => hmdF,
                  hplD ▸ hplE, hMdE ▸ hspD, hCnD, by rw [hplD, hPhiD, hBetaD]; exact hPFinE, ?_⟩
                rw [hFlE, hKE, hME, hDmE, pt_stride hPtD, hStrE] at hInvD; exact hInvD
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · -- `if (tag == 11) ... else if (tag == 12) ... else ...`
              ftactic =>
                sym =>
                  fstep; ftactic =>
                    have hJ11 : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch lam0 compId st0 clenW
                        (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → J () m' := by
                      intro m' hInv'; apply hJ () m'; sym => fsteps_nogrp; tactic => exact hInv'
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · -- `tag == 11` (`PWQ1_OP_SCREEN`)
                        ftactic =>
                          refine head_wp_call
                            (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
                            (hScreen _ mCur _ X
                              ⟨ps, pbE, PEff, ch, lam0Ws, compWs, certWs, stE1, sbE,
                                f64ValRat (certWs.getD 2 0#64), R, hmE1,
                                hFlE ▸ hRo, hValE, hlam0L, hFlE ▸ hcompL, hclenEq, hclen58,
                                hcur1Le, hME ▸ hMdE ▸ hWfE, hStrE ▸ hStrEq, hKE ▸ hKLe,
                                hME ▸ hM1, hME ▸ hMM, hME ▸ hplE, hMdE ▸ hspE, hMdE ▸ hmdLe,
                                htolNN, hNchE ▸ hEtE ▸ hCs, hCnE, hPFinE, hFlE ▸ hDmE ▸ hMinEff,
                                ⟨hFlE ▸ hNcE ▸ hValidE, hlam0Fin,
                                  by rw [hFlE, hKE, hME, hStrE, hDmE]; exact hInvE⟩,
                                fun okS stS sbS mS hPtS hplS hspS hlcS hmdS hPhiS hBetaS hWfS hmS
                                  hPostS => ?_⟩)
                          have hPtSE := pwqPtEq_trans hPtS hPtE1
                          have hWfS0 : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbS
                              := by rwa [hME, hMdE] at hWfS
                          cases okS
                          · sym => fsteps; tactic => exact hFailSame stS sbS mS hPtSE hWfS0 hmS
                          obtain ⟨hcurM, hcurL, hCnS, hInvS⟩ := hPostS rfl
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine ⟨hiE, hboxE, pbE, stS, sbS, hPbEq, hValE,
                                by rw [hplS, hPhiS, hBetaS]; exact hRefE,
                                hPtSE, hWfS0, hmS, Nat.succ_le_of_lt hevLt,
                                Nat.le_trans hev1Cur hcurM, hcurL,
                                Nat.le_trans (hlcS ▸ hlcLe) (Nat.le_succ _),
                                fun hpos => hmdS ▸ hmdOk (hlcS ▸ hpos),
                                hplS ▸ hplE, hspS ▸ hspE, hCnS,
                                by rw [hplS, hPhiS, hBetaS]; exact hPFinE, ?_⟩
                              rw [hFlE, hKE, hME, hDmE, pt_stride hPtS, hStrE] at hInvS; exact hInvS
                      · -- `tag == 12` (`PWQ1_OP_OBBT`)
                        ftactic =>
                          refine head_wp_call (vs := (probPtr, stPtr, ())) rfl
                            (hObbt _ mCur _ X
                              ⟨ps, pbE, PEff, ch, stE1, sbE, R, hmE1, hValE,
                                hME ▸ hMdE ▸ hWfE, hStrE ▸ hStrEq, hME ▸ hM1, hME ▸ hMM,
                                hME ▸ hplE, hMdE ▸ hspE, hMdE ▸ hmd1, hMdE ▸ hmdLe,
                                fun hob => by
                                  rw [hFlE] at hob; rw [pt_pEffHi hPtE]
                                  exact hObbtHyp hob,
                                fun okO pbO stO mO hPtO hplO hspO hcurO hlcO hmdO _ _
                                  hxO hyO hwpO hwnO hdlO hdhO hlpO hlnO hrhoO hloO hhiOL
                                  hNoObO hmO hPostO => ?_⟩)
                          have hPtOE := pwqPtEq_trans hPtO hPtE1
                          have hPbOEq : PwqPbEq pbO pb0 P0.p st0.flags :=
                            ⟨hxO.trans hPbEq.1, hyO.trans hPbEq.2.1,
                             hwpO.trans hPbEq.2.2.1, hwnO.trans hPbEq.2.2.2.1,
                             hdlO.trans hPbEq.2.2.2.2.1, hdhO.trans hPbEq.2.2.2.2.2.1,
                             hlpO.trans hPbEq.2.2.2.2.2.2.1,
                             hlnO.trans hPbEq.2.2.2.2.2.2.2.1,
                             hrhoO.trans hPbEq.2.2.2.2.2.2.2.2.1,
                             hloO.trans hPbEq.2.2.2.2.2.2.2.2.2.1, hhiOL,
                             fun hno => (hNoObO (hFlE.symm ▸ hno)).trans
                               (hPbEq.2.2.2.2.2.2.2.2.2.2.2 hno)⟩
                          cases okO
                          · sym => fsteps; tactic =>
                              exact hQFail pbO stO sbE mO hPtOE
                                hPbOEq.1 hPbOEq.2.1 hPbOEq.2.2.1 hPbOEq.2.2.2.1
                                hPbOEq.2.2.2.2.1 hPbOEq.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.1
                                hPbOEq.2.2.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.2.2.1
                                hPbOEq.2.2.2.2.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.2.2.2.2.1
                                hPbOEq.2.2.2.2.2.2.2.2.2.2.2 hWfE hmO
                          obtain ⟨_, _, _, hplM, _, _, hi', hbox', hValO, hhiLe',
                            hSoundO⟩ := hPostO rfl
                          have hplMN : stE.poolLen.toNat = st0.poolM.toNat := by
                            change stE.poolLen = stE.poolM at hplM; rw [hplM, hME]
                          have hfull : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs
                              stE.poolLen.toNat).len = st0.poolM.toNat := by
                            simp [decodePool, TopMPool.len, hplMN]
                          have hpCutEq : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs
                              stE.poolLen.toNat).pHi (st0.poolM.toNat - 1) =
                              f64ValRat (sbE.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
                            simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD,
                              hplMN, Nat.sub_lt hM1 Nat.zero_lt_one, decodePoolEntry]
                          have hStepSound : ∀ β : RVec P0.p, PEff.BoxFeas β →
                              pwqL0Obj P0 ch lam0 β ≤
                                (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs
                                  stE.poolLen.toNat).pHi (st0.poolM.toNat - 1) →
                              ∀ j : Fin P0.p, hiSat (hi' j) (β j) := fun β hBox hObj => by
                            rw [hpCutEq] at hObj
                            exact hSoundO lam0 (fun k => (hValidE.2.2.2.2.1 k).2.2) β
                              hBox (by rwa [hME])
                          have hRefO :=
                            pwqObbtBoxRefines_step htolNN hRefE hfull hM1 hhiLe' hStepSound
                          have hInvO := pwqObbt_poolInv_tighten (P := P0) (hbox2 := hbox')
                            hInvE hfull hM1 (fun j => (hhiLe' j).1) hStepSound
                          have hCnO : PwqColNormCacheOk P0 pbO sbE.colNormHiWs
                              sbE.colNormOkBs := fun j hnz => by
                            have h := hCnE j hnz
                            exact ⟨h.1, h.2.1, fun i => hxO.symm ▸ h.2.2.1 i, h.2.2.2⟩
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              exact ⟨hi', hbox', pbO, stO, sbE, hPbOEq, hValO,
                                hplO ▸ hRefO, hPtOE, hWfE, hmO, Nat.succ_le_of_lt hevLt,
                                hcurO ▸ hev1Cur, hcurO ▸ hcur1Le,
                                Nat.le_trans (hlcO ▸ hlcLe) (Nat.le_succ _),
                                fun hpos => hmdO ▸ hmdOk (hlcO ▸ hpos),
                                hplO ▸ hplE, hspO ▸ hspE, hCnO, hplO ▸ hPFinE,
                                hplO ▸ hspO ▸ hInvO⟩
                      · -- Unknown tag: `err_code = 8; return false;`
                        tactic =>
                          exact hFailSame
                            { stE1 with cert := { stE1.cert with err_code := 8#64 } }
                            sbE _ hPtE1 hWfE
                            (replay_packSt stE1 sbE 8#64 stE1.sp stE1.curPos
                              sbE.stackAssignBs sbE.stackMmWs _ (by fperm!))

private theorem replay_tags6to12_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hInfCol : Γ.Has "pwq1_step_infeas_collapse" pwq1StepInfeasCollapseSpec)
    (hDualLeaf : Γ.Has "pwq1_step_dual_leaf" pwq1StepDualLeafSpec)
    (hScreen : Γ.Has "pwq1_step_screen" pwq1StepScreenSpec)
    (hObbt : Γ.Has "pwq1_step_obbt" pwq1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr evBV tagBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont []}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hObbtHyp : pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : pwc1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : PwqCsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValidE : PwqValidProb (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcLe : stE.leavesChecked.toNat ≤ evBV.toNat)
    (hmdOk : 0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (hmE1 : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → JevN () m')
    (hQFail : ReplayFailQ probPtr stPtr ps pb0 P0 st0 R Q) :
    wp Γ Q X (replayTags6to12Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr tagBV (JevN, ()))
      mCur := by
  unfold replayTags6to12Sub
  let PEff := pwqUnifiedProbWithHi P0 hiE hboxE
  let stE1 : BwenPwqStateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : PwqPtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hFlE := pt_flags hPtE; have hKE := pt_cardK hPtE; have hME := pt_poolM hPtE
  have hMdE := pt_maxDepth hPtE; have hNcE := pt_nComps hPtE; have hStrE := pt_stride hPtE
  have hDmE := pt_deltaMin hPtE
  sym =>
    fstep; ftactic =>
      have hJtriv : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
          (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → J () m' := by
        intro m' hInv'; apply hJ () m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJinf : (tagBV = pwq1OpInfeas ∨ tagBV = pwq1OpCollapse0 ∨ tagBV = pwq1OpCollapse1) →
              J () mCur := by
            intro hTagI
            apply hJ () mCur
            refine head_wp_call (vs := (probPtr, compPtr, tagBV, stPtr, ())) rfl
              (hInfCol _ mCur _ X
                ⟨ps, pbE, PEff, ch, (fun k => f64ValRat (lam0Ws.getD k.val 0#64)), compWs, stE1,
                  sbE, f64ValRat (certWs.getD 2 0#64), R, hmE1,
                  fun hcd mR hmR => (hRo mR hmR).2.1 (hFlE.symm ▸ hcd),
                  hTagI, hValE, hFlE ▸ hcompL, hME ▸ hMdE ▸ hWfE, hStrE ▸ hStrEq,
                  hKE ▸ hKLe, hMdE ▸ hspE, hMdE ▸ hmdLe, hFlE ▸ hDmE ▸ hMinEff,
                  ⟨hFlE ▸ hNcE ▸ hValidE, by rw [hFlE, hKE, hME, hStrE, hDmE]; exact hInvE⟩,
                  fun okI stI sbI mI hPtI hplI hcurI hlcI hmdI hspI hPhiI hBetaI hCnHI hCnOI
                    hWfI hmI hPostI => ?_⟩)
            have hPtIE := pwqPtEq_trans hPtI hPtE1
            have hWfI0 : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbI := by
              rwa [hME, hMdE] at hWfI
            cases okI
            · sym => fsteps; tactic =>
                exact hQFail pbE stI sbI mI hPtIE
                  hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.2.2.2.2.2 hWfI0 hmI
            have hInvI := hPostI rfl
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨hiE, hboxE, pbE, stI, sbI, hPbEq, hValE,
                  by rw [hplI, hPhiI, hBetaI]; exact hRefE,
                  hPtIE, hWfI0, hmI, Nat.succ_le_of_lt hevLt, hcurI ▸ hev1Cur, hcurI ▸ hcur1Le,
                  Nat.le_trans (hlcI ▸ hlcLe) (Nat.le_succ _),
                  fun hpos => hmdI ▸ hmdOk (hlcI ▸ hpos),
                  hplI ▸ hplE, hMdE ▸ hspI,
                  by rw [hCnHI, hCnOI]; exact hCnE,
                  by rw [hplI, hPhiI, hBetaI]; exact hPFinE, ?_⟩
                rw [hFlE, hKE, hME, hDmE, pt_stride hPtI, hStrE] at hInvI; exact hInvI
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (Or.inl (by assumption))
            · tactic => exact Or.inr (Or.inr (by assumption))
            · ftactic =>
                fsplit_wp (replay_tags9to12_wp hDualLeaf hScreen hObbt hRo hPbEq hValE hRefE
                  hObbtHyp hlam0L hcompL hclenEq hclenHdr hclen58 htolF htolNN hStrEq hKLe hM1 hMM
                  hmd1 hmdLe hCs hMinEff hValidE hlam0Fin hPtE hWfE hevLt hevCur hcurLt hcur1
                  hTagEq hlcLe hmdOk hplE hspE hCnE hPFinE hInvE hmE1 hJtriv hQFail)

private theorem replay_tags2to12_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hBranch : Γ.Has "pwq1_step_branch_sos1" pwq1StepBranchSos1Spec)
    (hInfCol : Γ.Has "pwq1_step_infeas_collapse" pwq1StepInfeasCollapseSpec)
    (hDualLeaf : Γ.Has "pwq1_step_dual_leaf" pwq1StepDualLeafSpec)
    (hScreen : Γ.Has "pwq1_step_screen" pwq1StepScreenSpec)
    (hObbt : Γ.Has "pwq1_step_obbt" pwq1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr evBV tagBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont []}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hObbtHyp : pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : pwc1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : PwqCsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValidE : PwqValidProb (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcLe : stE.leavesChecked.toNat ≤ evBV.toNat)
    (hmdOk : 0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (hmE1 : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → JevN () m')
    (hQFail : ReplayFailQ probPtr stPtr ps pb0 P0 st0 R Q) :
    wp Γ Q X (replayTags2to12Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tagBV
      (JevN, ())) mCur := by
  unfold replayTags2to12Sub
  let PEff := pwqUnifiedProbWithHi P0 hiE hboxE
  let stE1 : BwenPwqStateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : PwqPtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hFlE := pt_flags hPtE; have hKE := pt_cardK hPtE; have hME := pt_poolM hPtE
  have hMdE := pt_maxDepth hPtE; have hStrE := pt_stride hPtE; have hDmE := pt_deltaMin hPtE
  sym =>
    fstep; ftactic =>
      have hJtriv : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
          (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → J () m' := by
        intro m' hInv'; apply hJ () m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJbr : (tagBV = pwq1OpBranch ∨ tagBV = pwq1OpSos1Branch ∨
              tagBV = pwq1OpSos1Split ∨ tagBV = pwq1OpSos1Singleton) → J () mCur := by
            intro hTagB
            apply hJ () mCur
            have hStepRo : PwqStepRo stE1.flags compPtr certWPtr compWs certWs
                (PwqProbMem probPtr ps pbE ⋆ R) :=
              fun mR hmR => pwqStepRo_lift (P := PwqProbMem probPtr ps pbE) hmR
                (hFlE ▸ pwqCertRo_to_stepRo hRo)
            refine head_wp_call (vs := (ps.p, compPtr, certWPtr, clenW, tagBV, stPtr, ())) rfl
              (hBranch _ mCur _ X
                ⟨PEff, ch, (fun k => f64ValRat (lam0Ws.getD k.val 0#64)), compWs, certWs, stE1,
                  sbE, f64ValRat (certWs.getD 2 0#64), PwqProbMem probPtr ps pbE ⋆ R,
                  by dsimp only [stE1]; fperm hmE1, hStepRo, hTagB, hValE.hp, hValE.hp1, hValE.hpM,
                  hFlE ▸ hcompL, hclenEq, hclen58, hcur1Le, hME ▸ hMdE ▸ hWfE,
                  hStrE ▸ hStrEq, hMdE ▸ hspE, hMdE ▸ hmdLe,
                  by rw [hFlE, hKE, hME, hStrE, hDmE]; exact hInvE,
                  fun okB stB sbB mB hPtB hplB hlcB hmdB hspB hPhiB hBetaB hCnHB hCnOB
                    hWfB hmB hPostB => ?_⟩)
            have hPtBE := pwqPtEq_trans hPtB hPtE1
            have hWfB0 : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbB := by
              rwa [hME, hMdE] at hWfB
            have hmB' : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stB sbB ⋆ R) mB := by
              fperm hmB
            cases okB
            · sym => fsteps; tactic =>
                exact hQFail pbE stB sbB mB hPtBE
                  hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1
                  hPbEq.2.2.2.2.2.2.2.2.2.2.2 hWfB0 hmB'
            obtain ⟨hcurM, hcurL, hInvB⟩ := hPostB rfl
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨hiE, hboxE, pbE, stB, sbB, hPbEq, hValE,
                  by rw [hplB, hPhiB, hBetaB]; exact hRefE,
                  hPtBE, hWfB0, hmB', Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurM, hcurL,
                  Nat.le_trans (hlcB ▸ hlcLe) (Nat.le_succ _),
                  fun hpos => hmdB ▸ hmdOk (hlcB ▸ hpos),
                  hplB ▸ hplE, hMdE ▸ hspB,
                  by rw [hCnHB, hCnOB]; exact hCnE,
                  by rw [hplB, hPhiB, hBetaB]; exact hPFinE, ?_⟩
                rw [hFlE, hKE, hME, hDmE, pt_stride hPtB, hStrE] at hInvB; exact hInvB
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (Or.inl (by assumption))
            · tactic => exact Or.inr (Or.inr (Or.inl (by assumption)))
            · tactic => exact Or.inr (Or.inr (Or.inr (by assumption)))
            · ftactic =>
                fsplit_wp (replay_tags6to12_wp hInfCol hDualLeaf hScreen hObbt hRo hPbEq hValE
                  hRefE hObbtHyp hlam0L hcompL hclenEq hclenHdr hclen58 htolF htolNN hStrEq hKLe
                  hM1 hMM hmd1 hmdLe hCs hMinEff hValidE hlam0Fin hPtE hWfE hevLt hevCur hcurLt
                  hcur1 hTagEq hlcLe hmdOk hplE hspE hCnE hPFinE hInvE hmE1 hJtriv hQFail)

/-! ## 4. Loop Body & Top-Level `pwq1_replay_stream_wp` (Function 17) -/

private theorem replay_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "pwq1_sparse_primal_upper" pwq1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "pwq1_pool_insert" pwq1PoolInsertSpec)
    (hBranch : Γ.Has "pwq1_step_branch_sos1" pwq1StepBranchSos1Spec)
    (hInfCol : Γ.Has "pwq1_step_infeas_collapse" pwq1StepInfeasCollapseSpec)
    (hDualLeaf : Γ.Has "pwq1_step_dual_leaf" pwq1StepDualLeafSpec)
    (hScreen : Γ.Has "pwq1_step_screen" pwq1StepScreenSpec)
    (hObbt : Γ.Has "pwq1_step_obbt" pwq1StepObbtSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr evBV : BitVec 64}
    {ps : BwenPwqProbStruct} {pb0 pbE : PwqProbBufs} {P0 : UnifiedProb} {ch : PwqChannels P0.n}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenPwqStateStruct} {sbE : PwqBufs}
    {R : Mem 64 → Prop} {mE : Mem 64} {Jev : Cont [i64]}
    (hRo : PwqCertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hPbEq : PwqPbEq pbE pb0 P0.p st0.flags)
    (hValE : ValidatedPwqProb ps pbE (pwqUnifiedProbWithHi P0 hiE hboxE) ch)
    (hRefE : PwqObbtBoxRefines P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64)) hiE)
    (hObbtHyp : pwq1HasObbt st0.flags = true → ps.pHi = st0.pEffHi)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : pwq1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : pwc1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P0.p)
    (hKLe : st0.cardK.toNat ≤ P0.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ pwq1MaxM)
    (hmd1 : 1 ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P0.p + 2)
    (hCs : PwqCsConstsOk P0.n st0.nCoeffHi st0.etaN)
    (hMinEff : pwq1HasMinEff st0.flags = true → f64IsFinite st0.deltaMin = true ∧
      0 < f64ValRat st0.deltaMin)
    (hValidE : PwqValidProb (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hLam0Ok : ∀ j : Fin P0.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64))
    (hPtE : PwqPtEq stE st0)
    (hWfE : PwqBufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hmE : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stE sbE ⋆ R) mE)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hlcLe : stE.leavesChecked.toNat ≤ evBV.toNat)
    (hmdOk : 0 < stE.leavesChecked.toNat → f64IsFinite stE.minDLo = true)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : PwqColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hInvE : PwqPoolInv (pwqUnifiedProbWithHi P0 hiE hboxE) ch
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodePwqStack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat))
    (ihev : ∀ (ys : BitVec 64 × PUnit) (m' : Mem 64),
      st0.nEvents.toNat - ys.1.toNat < st0.nEvents.toNat - evBV.toNat →
      ReplayEvInv probPtr stPtr ps pb0 P0 ch (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0 clenW (f64ValRat (certWs.getD 2 0#64)) R ys.1.toNat m' →
      Jev ys m')
    (hQFail : ReplayFailQ probPtr stPtr ps pb0 P0 st0 R Q) :
    wp Γ Q X (replayBodySub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p (Jev, ()) evBV)
      mE := by
  unfold replayBodySub
  have hmEU := replay_unpSt stE sbE mE hmE
  obtain ⟨_, _, ⟨RwE, hRwE⟩⟩ :=
    pwqCertRo_lift (P := PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stE sbE) hmE hRo
  by_cases hCurGe : clenW.toNat ≤ stE.curPos.toNat
  · sym => fsteps; tactic =>
      exact hQFail pbE { stE with cert := { stE.cert with err_code := 8#64 } } sbE _ hPtE
        hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2.2.2.2.2 hWfE
        (replay_packSt stE sbE 8#64 stE.sp stE.curPos sbE.stackAssignBs sbE.stackMmWs _ (by fperm!))
  have hcurLt : stE.curPos.toNat < certWs.length := hclenEq ▸ Nat.lt_of_not_ge hCurGe
  have hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1 :=
    bv64_add1_toNat stE.curPos
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hcurLt hclen58))
        (by decide : 2 ^ 58 + 1 < 2 ^ 64))
  have hev1 : (evBV + 1).toNat = evBV.toNat + 1 :=
    bv64_add1_toNat evBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hevCur (Nat.lt_trans hcurLt hclen58)))
        (by decide : 2 ^ 58 + 1 < 2 ^ 64))
  let stE1 : BwenPwqStateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hTagEq : certWs.getD stE.curPos.toNat 0#64 = certWs[stE.curPos.toNat]'hcurLt :=
    (getElem_eq_getD certWs 0#64 hcurLt rfl).symm
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      have hJevN : ∀ m', ReplayEvInv probPtr stPtr ps pb0 P0 ch
          (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
          (fun k => if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0 clenW (f64ValRat (certWs.getD 2 0#64)) R (evBV.toNat + 1) m' → J () m' := by
        intro m' hInv'
        apply hJ () m'
        sym =>
          fsteps_nogrp
          · tactic => rw [hev1]; exact n_sub_succ_lt hevLt
          · tactic => rw [hev1]; exact hInv'
      clear hJ
      refine wp_with_mem (P := fun mCur => (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos,
          ps.pWNeg, ps.pDLo, ps.pDHi, ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
        repStCells stPtr stE stE.cert.err_code stE.sp (stE.curPos + 1#64) ⋆
        array (t := i8) stE.pStackAssign sbE.stackAssignBs ⋆
        array64 stE.pStackMm sbE.stackMmWs ⋆ repBufShield ps pbE stE sbE ⋆ R) mCur)
        (by fperm!) fun mCur hmCur => ?_
      have hmE1 : (PwqProbMem probPtr ps pbE ⋆ PwqStateMem stPtr stE1 sbE ⋆ R) mCur :=
        replay_packSt stE sbE stE.cert.err_code stE.sp (stE.curPos + 1#64)
          sbE.stackAssignBs sbE.stackMmWs mCur hmCur
      sym =>
        fsteps_nogrp
        · ftactic =>
            fsplit_wp (replay_tag1_wp hSparse hPoolIns hRo hPbEq hValE hRefE hlam0L hcompL
              hclenEq hclen58 hKLe hM1 hMM hMinEff hLam0Ok hPtE hWfE hevLt hevCur hcurLt hcur1
              hlcLe hmdOk hplE hspE hCnE hPFinE hInvE hmE1 hJevN hQFail)
        · ftactic =>
            fsplit_wp (replay_tags2to12_wp hBranch hInfCol hDualLeaf hScreen hObbt hRo hPbEq hValE
              hRefE hObbtHyp hlam0L hcompL hclenEq hclenHdr hclen58 htolF htolNN hStrEq hKLe hM1
              hMM hmd1 hmdLe hCs hMinEff hValidE hlam0Fin hPtE hWfE hevLt hevCur hcurLt hcur1
              hTagEq hlcLe hmdOk hplE hspE hCnE hPFinE hInvE hmE1 hJevN hQFail)

public theorem pwq1_replay_stream_wp (Γ : Env)
    (hSparse : Γ.Has "pwq1_sparse_primal_upper" pwq1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "pwq1_pool_insert" pwq1PoolInsertSpec)
    (hBranch : Γ.Has "pwq1_step_branch_sos1" pwq1StepBranchSos1Spec)
    (hInfCol : Γ.Has "pwq1_step_infeas_collapse" pwq1StepInfeasCollapseSpec)
    (hDualLeaf : Γ.Has "pwq1_step_dual_leaf" pwq1StepDualLeafSpec)
    (hScreen : Γ.Has "pwq1_step_screen" pwq1StepScreenSpec)
    (hObbt : Γ.Has "pwq1_step_obbt" pwq1StepObbtSpec) :
    ∀ xs m Q X, pwq1ReplayStreamSpec xs m Q X →
      Func.wp Γ pwq1_replay_stream_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, lam0Ws, compWs, certWs, st0, sb0, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclenHdr, hclen58, _hFlagsEq, _hNeEq, _hcurHdr, hcurLe, htolF, htolNN, hsbWf,
     hStrEq, hKLe, hM1, hMM, hmd1, hmdLe, hpl0, hlc0, hCs, hCn0, hObbtHyp, hMinEff,
     ⟨hValid, hlam0Fin⟩, hQ⟩
  unfold Func.wp pwq1_replay_stream_body
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if pwq1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat (certWs.getD 2 0#64)
  have hPp := hVal.hp; have hpM := hVal.hpM
  have hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
      0 ≤ f64ValRat (lam0Ws.getD j.val 0#64) :=
    fun j => ⟨hlam0Fin j, (hValid.2.2.2.2.1 j).2.2⟩
  have hmU0 := replay_unpSt st0 sb0 mem hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) mJ =>
          ∃ sa : List (BitVec 8),
            (array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
                ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi] ⋆
              repStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos ⋆
              array (t := i8) st0.pStackAssign sa ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
              repBufShield ps pb st0 sb0 ⋆ R) mJ ∧
            sa.length = st0.maxDepth.toNat * bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            ∀ k < jBV.toNat, sa.getD k 0#8 = 0#8)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun Jj hJj => by
          sym => fsteps; tactic =>
            exact ⟨sb0.stackAssignBs, hmU0, hsbWf.2.2.2.2.2.1, Nat.zero_le _,
              fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun Jj (jBV, ()) mJ ⟨sa, hmJ, hsaL, hjLe, hsaZero⟩ ihj => ?_)
      by_cases hjDone : P.p ≤ jBV.toNat
      · have hjNotLt : ¬ jBV.toNat < ps.p.toNat := hPp.symm ▸ Nat.not_lt_of_ge hjDone
        have h0Mm : 0 < sb0.stackMmWs.length := hsbWf.2.2.2.2.2.2.1.symm ▸ hmd1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (evBV, ()) mE =>
                ReplayEvInv probPtr stPtr ps pb P ch lam0 compId st0 clenW tol R evBV.toNat mE)
              (fun (evBV, ()) _ => st0.nEvents.toNat - evBV.toNat)
              (fun Jev hJev => by
                sym => fsteps; tactic =>
                  let st1 : BwenPwqStateStruct := { st0 with sp := 1#64 }
                  let sb1 : PwqBufs :=
                    { sb0 with stackAssignBs := sa, stackMmWs := sb0.stackMmWs.set 0 0#64 }
                  have hWf1 : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 :=
                    ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
                     hsaL, by rw [List.length_set]; exact hsbWf.2.2.2.2.2.2.1,
                     hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
                     hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
                     hsbWf.2.2.2.2.2.2.2.2.2.2.2.2⟩
                  have hNode0 : decodePwqNode P.p st0.stride.toNat sa (sb0.stackMmWs.set 0 0#64) 0 =
                      pwqRootNode P.p := by
                    unfold decodePwqNode pwqRootNode; congr 1
                    · funext k; simp only [Nat.zero_mul, Nat.zero_add]
                      exact hsaZero k.val (Nat.lt_of_lt_of_le k.isLt hjDone)
                    · rw [list_set_getD_eq _ _ _ _ _ h0Mm]; rfl
                  have hSt1 : decodePwqStack P.p st0.stride.toNat sa (sb0.stackMmWs.set 0 0#64)
                      st1.sp.toNat = [pwqRootNode P.p] := by
                    dsimp only [st1]; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]
                    change [decodePwqNode P.p st0.stride.toNat sa (sb0.stackMmWs.set 0 0#64) 0] = _
                    rw [hNode0]
                  have hEmpty : decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat =
                      TopMPool.empty := by
                    dsimp only [st1]; rw [hpl0]; rfl
                  refine ⟨P.hi, P.hbox, pb, st1, sb1,
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hVal.hhiL, fun _ => rfl⟩,
                    hVal, pwqObbtBoxRefines_init hValid, pwqPtEq_refl st0, hWf1,
                    replay_packSt st0 sb0 st0.cert.err_code 1#64 st0.curPos sa
                      (sb0.stackMmWs.set 0 0#64) _ (by fperm!),
                    Nat.zero_le _, Nat.zero_le _, hcurLe,
                    by dsimp only [st1]; rw [hlc0]; exact Nat.le_refl 0,
                    fun h => by dsimp only [st1] at h; rw [hlc0] at h; exact absurd h (by decide),
                    by dsimp only [st1]; rw [hpl0]; exact Nat.zero_le _,
                    by dsimp only [st1]; exact hmd1, hCn0,
                    fun a ha => by dsimp only [st1] at ha; rw [hpl0] at ha
                                   exact absurd ha (Nat.not_lt_zero _),
                    by dsimp only [st1, sb1]; rw [hSt1, hEmpty]
                       exact pwqPoolInv_init _ ch lam0 st0.flags st0.cardK.toNat
                         (f64ValRat st0.deltaMin) compId st0.poolM.toNat tol⟩)
              (fun Jev (evBV, ()) mE ⟨hiE, hboxE, pbE, stE, sbE, hPbEq, hValE, hRefE, hPtE, hWfE,
                hmE, _hevLe, hevCur, _hcurE, hlcLe, hmdOk, hplE, hspE, hCnE, hPFinE, hInvE⟩
                ihev => ?_)
            clear hmJ hmU0 hm
            have hEvPtr : stE.nEvents = st0.nEvents := pt_nEvents hPtE
            have hmEU := replay_unpSt stE sbE mE hmE
            have hValidE := pwqUnifiedProbWithHi_validProb (hbox' := hboxE) hValid
              (fun j => (hRefE.1 j).2)
            have hQFail : ReplayFailQ probPtr stPtr ps pb P st0 R Q :=
              fun pb' st' sb' m' h1 hx hy hwp hwn hdl hdh hlp hln hrho hlo hhi hno h2 h3 =>
                hQ false pb' st' sb' m' h1 hx hy hwp hwn hdl hdh hlp hln hrho hlo hhi hno h2 h3
                  (fun h => nomatch h)
            by_cases hevDone : st0.nEvents.toNat ≤ evBV.toNat
            · have hevDoneE : ¬ evBV.toNat < stE.nEvents.toNat :=
                hEvPtr.symm ▸ Nat.not_lt_of_ge hevDone
              sym =>
                fstep; fstep; fstep; fstep
                ftactic =>
                  fsplit_wp (replay_exit_wp (X := X) hPbEq hValE hRefE hPtE hWfE hmE hplE hCnE
                    hPFinE hInvE hQ)
            · have hevLt : evBV.toNat < st0.nEvents.toNat := Nat.lt_of_not_ge hevDone
              have hevLtE : evBV.toNat < stE.nEvents.toNat := hEvPtr.symm ▸ hevLt
              sym =>
                fstep; fstep; fstep; fstep
                ftactic =>
                  fsplit_wp (replay_body_wp hSparse hPoolIns hBranch hInfCol hDualLeaf hScreen
                    hObbt hRo hPbEq hValE hRefE hObbtHyp hlam0L hcompL hclenEq hclenHdr hclen58
                    htolF htolNN hStrEq hKLe hM1 hMM hmd1 hmdLe hCs hMinEff hValidE hlam0Fin
                    hLam0Ok hPtE hWfE hmE hevLt hevCur hlcLe hmdOk hplE hspE hCnE hPFinE hInvE
                    ihev hQFail)
      · have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
        have hjLtPs : jBV.toNat < ps.p.toNat := hPp.symm ▸ hjLt
        have hj1 : (jBV + 1).toNat = jBV.toNat + 1 :=
          bv64_add1_toNat jBV (Nat.lt_trans (Nat.succ_lt_succ hjLt)
            (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpM 1) (by decide)))
        have hjLtSa : jBV.toNat < sa.length := by
          rw [hsaL]
          have h2 := Nat.mul_le_mul_right (bwenAlign8 P.p) hmd1
          rw [Nat.one_mul] at h2
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hjLt (n_le_align8 P.p)) h2
        sym =>
          fsteps_nogrp
          · tactic => rw [hj1]; exact n_sub_succ_lt hjLt
          · tactic =>
              refine ⟨sa.set jBV.toNat 0#8, by framecalc, by rw [List.length_set, hsaL],
                by rw [hj1]; exact hjLt, fun k hk => ?_⟩
              rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjLtSa]
              by_cases hkj : k = jBV.toNat
              · rw [ite_eq_left hkj]
              · rw [ite_eq_right hkj]
                exact hsaZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

#assert_std3 pwq1_replay_stream_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.ReplayStream
