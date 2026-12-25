/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ReplayHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdReplay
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
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayStream

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdReplay
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit (d_true n_sub_succ_lt
  wp_with_mem)

/-! ## 1. Pure Nat Micro-Kit, `L0C1PtEq` Accessors, Replay Postconditions & Loop Invariants -/

private theorem n_le_lt58_add1_lt60 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c < d) (h4 : d < 2 ^ 58) : a + 1 < 2 ^ 60 :=
  Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans h3 h4)))
    (d_true rfl : 2 ^ 58 + 1 < 2 ^ 60)
private theorem n_le_lt58_lt60 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c < d) (h4 : d < 2 ^ 58) : a < 2 ^ 60 :=
  Nat.lt_of_le_of_lt (Nat.le_succ _) (n_le_lt58_add1_lt60 h1 h2 h3 h4)
private theorem pt_pTmpBeta {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.pTmpBeta = b.pTmpBeta := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_flags {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.flags = b.flags := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_cardK {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.cardK = b.cardK := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_poolM {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.poolM = b.poolM := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_maxDepth {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.maxDepth = b.maxDepth := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_nComps {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.nComps = b.nComps := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_nEvents {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.nEvents = b.nEvents := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_stride {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.stride = b.stride := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_deltaMin {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.deltaMin = b.deltaMin := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_nCoeffHi {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.nCoeffHi = b.nCoeffHi := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_etaN {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.etaN = b.etaN := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

fc_unfold repStCells
fc_unfold repExitCells

private def ReplayFailQ (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (P : UnifiedProb) (st0 : BwenL0C1StateStruct) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
    L0C1PtEq st' st0 → L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' → Q (false, ()) m'

private def ReplayEvInvRel (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat)
    (R : Mem 64 → Prop) (poolRel : BitVec 64 → List (BitVec 64) → List (BitVec 64) → Prop)
    (lastScrValid : Bool) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs) (tileLeaves : List (L0C1TileLeaf P.p)),
    L0C1PtEq stE st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE ∧
    poolRel stE.poolLen sbE.poolPHiWs sbE.poolBetaWs ∧
    ev ≤ st0.nEvents.toNat ∧ ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ ev ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    (l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - ev) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs) ∧
    TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileLeaves ∧
    L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
      tileLeaves (l0c1FrontierExtra P.n P.p certWs) ∧
    (lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound P lam0
        (decodeL0C1Node P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)

private abbrev ReplayEvInvSame (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat)
    (R : Mem 64 → Prop) (pLen0 : BitVec 64) (pPhi0 pBeta0 : List (BitVec 64)) :=
  ReplayEvInvRel probPtr stPtr ps pb P lam0 compId certWs st0 clenW tol R
    (fun pl pPhi pBeta => pl = pLen0 ∧ pPhi = pPhi0 ∧ pBeta = pBeta0)

private abbrev ReplayEvInvMono (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat)
    (R : Mem 64 → Prop) (oldPool : TopMPool P.p) :=
  ReplayEvInvRel probPtr stPtr ps pb P lam0 compId certWs st0 clenW tol R
    (fun pl pPhi pBeta => oldPool.len = st0.poolM.toNat → 0 < st0.poolM.toNat →
      let newPool := decodePool P.p pPhi pBeta pl.toNat
      newPool.len = st0.poolM.toNat ∧
      newPool.pHi (st0.poolM.toNat - 1) ≤ oldPool.pHi (st0.poolM.toNat - 1))

private def ReplayEvInvNoPsd (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb0 : L0C1ProbBufs) (P0 : UnifiedProb) (lam0 : RVec P0.p) (compId : Fin P0.p → Nat)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (clenW : BitVec 64) (tol : Rat)
    (R : Mem 64 → Prop) (lastScrValid : Bool) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (hiE : Fin P0.p → Option Rat) (hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true)
    (pbE : L0C1ProbBufs) (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs)
    (tileLeaves : List (L0C1TileLeaf P0.p)),
    pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧ pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
    pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = P0.p ∧
    (l0c1HasObbt st0.flags = false → pbE.hiWs = pb0.hiWs) ∧
    ValidatedL0C1Prob ps pbE (unifiedProbWithHi P0 hiE hboxE) ∧
    ObbtBoxRefines P0 lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol hiE ∧
    L0C1PtEq stE st0 ∧ L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE ∧
    ev ≤ st0.nEvents.toNat ∧ ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ ev ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    (l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P0.n P0.p certWs (st0.nEvents.toNat - ev) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P0.n P0.p certWs) ∧
    TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileLeaves ∧
    L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE) lam0 st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin) compId st0.poolM.toNat
      (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
      tileLeaves (l0c1FrontierExtra P0.n P0.p certWs) ∧
    (lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound (unifiedProbWithHi P0 hiE hboxE) lam0
        (decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)

private def ReplayEvInv (probPtr stPtr psdPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb0 : L0C1ProbBufs) (P0 : UnifiedProb) (lam0 : RVec P0.p) (compId : Fin P0.p → Nat)
    (certWs : List (BitVec 64)) (st0 : BwenL0C1StateStruct) (psd0 : BwenL0C1PsdStateStruct)
    (clenW : BitVec 64) (tol : Rat) (R : Mem 64 → Prop)
    (lastScrValid : Bool) (ev : Nat) (mE : Mem 64) : Prop :=
  ∃ (hiE : Fin P0.p → Option Rat) (hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true)
    (pbE : L0C1ProbBufs) (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs)
    (psdE : BwenL0C1PsdStateStruct) (psdbE : L0C1PsdBufs)
    (tileLeaves : List (L0C1TileLeaf P0.p)),
    pbE.xWs = pb0.xWs ∧ pbE.yWs = pb0.yWs ∧ pbE.lpWs = pb0.lpWs ∧ pbE.lnWs = pb0.lnWs ∧
    pbE.rhoWs = pb0.rhoWs ∧ pbE.loWs = pb0.loWs ∧ pbE.hiWs.length = P0.p ∧
    (l0c1HasObbt st0.flags = false → pbE.hiWs = pb0.hiWs) ∧
    ValidatedL0C1Prob ps pbE (unifiedProbWithHi P0 hiE hboxE) ∧
    ObbtBoxRefines P0 lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol hiE ∧
    L0C1PtEq stE st0 ∧ L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
    L0C1PsdPtEq psdE psd0 ∧
    (psdPtr ≠ 0#64 →
      L0C1PsdBufsWf psd0.mCap.toNat psdbE ∧ PsdActiveInv P0 psdE psdbE stE.sp.toNat) ∧
    (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆
      L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mE ∧
    ev ≤ st0.nEvents.toNat ∧ ev ≤ stE.curPos.toNat ∧ stE.curPos.toNat ≤ clenW.toNat ∧
    stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ ev ∧
    stE.poolLen.toNat ≤ st0.poolM.toNat ∧ stE.sp.toNat ≤ st0.maxDepth.toNat ∧
    ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs ∧
    PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs ∧
    (l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P0.n P0.p certWs (st0.nEvents.toNat - ev) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P0.n P0.p certWs) ∧
    TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileLeaves ∧
    L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE) lam0 st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin) compId st0.poolM.toNat
      (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat) tol
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
      tileLeaves (l0c1FrontierExtra P0.n P0.p certWs) ∧
    (lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound (unifiedProbWithHi P0 hiE hboxE) lam0
        (decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)

private def ReplayFlushed (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (pb : L0C1ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p) (compId : Fin P.p → Nat)
    (certWs : List (BitVec 64)) (st0 stE : BwenL0C1StateStruct) (sbE : L0C1Bufs)
    (tol : Rat) (evBV : BitVec 64) (R : Mem 64 → Prop)
    (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs) (mA : Mem 64) : Prop :=
  L0C1PtEq stA st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
  (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA ∧
  stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧ sbA.poolBetaWs = sbE.poolBetaWs ∧
  stA.tileCnt = 0#64 ∧ stA.curPos = stE.curPos + 1#64 ∧
  stA.poolLen.toNat ≤ st0.poolM.toNat ∧ stA.sp.toNat ≤ st0.maxDepth.toNat ∧
  stA.leavesChecked.toNat ≤ evBV.toNat ∧ ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
  PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs ∧
  L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
    st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
    tol (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) []
    (l0c1FrontierExtra P.n P.p certWs)

private theorem tileBufMatches_nil {n p stride : Nat} (sb : L0C1Bufs) :
    TileBufMatches n p stride sb 0 [] :=
  ⟨Nat.zero_le _, rfl, fun _ h => nomatch h⟩

/-! ## 2. Subexpression Anchors -/

private c0_subexpr! replayBodySub from l0c1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzT]
private c0_subexpr! replayTags2to14Sub from l0c1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF]
private c0_subexpr! replayTags3to14Sub from replayTags2to14Sub at [entry, to_jnz 1, jnzF]
private c0_subexpr! replayTags6to14Sub from replayTags3to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! replayTags9to14Sub from replayTags6to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! replayTags11to14Sub from replayTags9to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! replayTags13to14Sub from replayTags11to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF]
private c0_subexpr! replayTag15Sub from replayTags13to14Sub at
  [entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, entry, to_jnz 1, jnzT]
private c0_subexpr! replayTag1Sub from replayBodySub at
  [to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT]
private c0_subexpr! replayTag1PostFlushSub from replayTag1Sub at [body 0]
private c0_subexpr! replayTag1PoolInsSub from replayTag1PostFlushSub at
  [after_call "l0c1_sparse_primal_upper", to_jnz 1, jnzT]

/-! ## 3. Tag Dispatch Helpers (`tags 13..16`, `11..16`, `9..16`, `6..16`, `2..16`, `1`) -/

private theorem replay_tags13to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (hFlagsEq : st0.flags = certWs.getD 3 0#64)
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
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      certWs st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hTags18to21 : ∀ (J15 : Cont [.bool]),
      (∀ (b : Bool) m', JevN (b, ()) m' → J15 (b, ()) m') →
      wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
        tagBV (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags13to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      tagBV (JevN, ())) mCur := by
  unfold replayTags13to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  sym =>
    fstep; ftactic =>
      let Jouter := J
      have hTag15W : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => hTag15 J15 hT15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hTags18W : ∀ (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun J15 hTo => hTags18to21 J15 (fun b m' hm =>
          hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJmc : (tagBV = 13#64 ∨ tagBV = 14#64) → J () mCur := by
            intro hTagMc
            apply hJ () mCur
            refine wp_join_group (ts := [])
              (fun () mA => ∃ stA sbA,
                ReplayFlushed probPtr stPtr ps pb P lam0 compId certWs st0 stE sbE tol evBV R
                  stA sbA mA)
              (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA, hplA,
                hspA, hlcA, hCnA, hPFinA, hInvA⟩ => by
                refine head_wp_call (vs :=
                  (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
                  (hMulticut _ mA _ X
                    ⟨ps, pb, P, lam0Ws, compWs, certWs, stA, sbA, l0c1FrontierExtra P.n P.p certWs,
                      R, hmA, pt_flags hPtA ▸ hRo, hVal, hlam0L, pt_flags hPtA ▸ hcompL,
                      hclenEq, hclenHdr, hclen58, hcurA ▸ hcur1Le,
                      htolEq ▸ htolF, htolEq ▸ htolNN,
                      pt_poolM hPtA ▸ pt_maxDepth hPtA ▸ hWfA, pt_stride hPtA ▸ hStrEq,
                      pt_cardK hPtA ▸ hKLe, pt_poolM hPtA ▸ hM1, pt_poolM hPtA ▸ hMM,
                      pt_poolM hPtA ▸ hplA, pt_maxDepth hPtA ▸ hspA, pt_maxDepth hPtA ▸ hmdLe,
                      htc0, n_le_lt58_add1_lt60 hlcA hevCur hcurLt hclen58,
                      pt_nCoeffHi hPtA ▸ pt_etaN hPtA ▸ hCs, hCnA, hPFinA,
                      ⟨pt_flags hPtA ▸ pt_nComps hPtA ▸ hValid, hlam0Fin,
                        by rw [pt_flags hPtA, pt_cardK hPtA, pt_poolM hPtA, pt_stride hPtA,
                            pt_deltaMin hPtA, ← htolEq]; exact hInvA⟩,
                      fun okM stM sbM mM hPtM hplM htcM hspM hPhiM hBetaM hWfM hmM hPostM => ?_⟩)
                have hPtMA := l0c1PtEq_trans hPtM hPtA
                have hWfM0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbM := by
                  rwa [pt_poolM hPtA, pt_maxDepth hPtA] at hWfM
                cases okM
                · sym => fsteps; tactic => exact hQ stM sbM mM hPtMA hWfM0 hmM
                obtain ⟨hcurM, hcurL, hcurBody, hCnM, hlcM, hInvM, hScr14⟩ := hPostM rfl
                have hPrevTag : certWs.getD (stA.curPos.toNat - 1) 0#64 = tagBV := by
                  rw [hcurA, hcur1, Nat.add_sub_cancel, hTagEq]
                have hBodyEq : stM.curPos.toNat =
                    stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                      (stE.curPos.toNat + 1) := by
                  have h1 := hcurBody (by rw [hPrevTag]; exact hTagMc)
                  rw [hPrevTag, hcurA, hcur1] at h1; exact h1
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine ⟨stM, sbM, [], hPtMA, hWfM0, hmM,
                      ⟨hplM.trans hplA0, hPhiM.trans hPhiA0, hBetaM.trans hBetaA0⟩,
                      Nat.succ_le_of_lt hevLt,
                      (by rw [hcurA] at hcurM; exact Nat.le_trans hev1Cur hcurM), hcurL,
                      by rw [htcM, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                         exact Nat.le_trans hlcM (Nat.add_le_add_right hlcA 1),
                      hplM ▸ hplA, pt_maxDepth hPtA ▸ hspM, hCnM,
                      by rw [hplM, hPhiM, hBetaM]; exact hPFinA,
                      fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                      htcM ▸ tileBufMatches_nil sbM, ?_, ?_⟩
                    · rw [pt_flags hPtA, pt_cardK hPtA, pt_poolM hPtA, pt_stride hPtM,
                        pt_stride hPtA, pt_deltaMin hPtA, ← htolEq] at hInvM
                      exact hInvM
                    · intro h14
                      have hTag14 : tagBV = 14#64 := of_decide_eq_true h14
                      obtain ⟨hspPos, hCdb⟩ := hScr14 (hPrevTag.trans hTag14)
                      rw [pt_stride hPtM, pt_stride hPtA] at hCdb
                      exact ⟨htcM, hspPos, hCdb⟩)
              (fun Jfl hJfl => ?_)
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                    (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq
                      hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE
                      (n_le_lt58_lt60 hlcTc hevCur hcurLt hclen58) hCnE hTileME hInvE _
                      fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                        hPostT => ?_)
                  cases okT
                  · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
                  obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
                  sym => fsteps; tactic =>
                    exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT,
                      hplT ▸ hplE, hspT ▸ hspE, hlcE.symm ▸ hlcTc, hCnT,
                      by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hInvT⟩
              · tactic =>
                  have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                    have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                    change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
                  have htlNil : tileE = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                  rw [htlNil] at hInvE
                  exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
                    Nat.le_trans (Nat.le_add_right _ _) hlcTc, hCnE, hPoolFinE, hInvE⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · -- `tag == 15` / `tag == 16` / unknown tag:
              ftactic =>
                refine wp_join_group (ts := [.bool])
                  (fun (b, ()) mN => Jouter (b, ()) mN)
                  (fun _ (b, ()) mN hN => by clear hJtriv; sym => fsteps_nogrp; tactic => exact hN)
                  (fun J15 hJ15 => ?_)
                sym =>
                  fsteps_nogrp
                  · -- `tag == 15` (`OP_OBBT_TIGHTEN`): delegate to `hTag15W`!
                    ftactic =>
                      have hTag15' : tagBV = 15#64 := by assumption
                      fsplit_wp (hTag15W J15 hTag15' (fun m' hm => hJ15 (false, ()) m' hm))
                  · -- `tag == 16` (`OP_FRONTIER_DEFER`) or `tags 18..21` / unknown tag:
                    ftactic =>
                      refine wp_join_group (ts := [.bool])
                        (fun (b, ()) mN => Jouter (b, ()) mN)
                        (fun _ (b, ()) mN hN => by
                          clear hJtriv; sym => fsteps_nogrp; tactic => exact hN)
                        (fun J16 hJ16 => ?_)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hTag16 : tagBV = 16#64 := by assumption
                            refine wp_join_group (ts := [])
                              (fun () mA => ∃ stA sbA,
                                ReplayFlushed probPtr stPtr ps pb P lam0 compId certWs st0 stE
                                  sbE tol evBV R stA sbA mA)
                              (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0,
                                hcurA, hplA, hspA, hlcA, hCnA, hPFinA, hInvA⟩ => by
                                have hCertRoA : ∀ mR, (L0C1ProbMem probPtr ps pb ⋆ R) mR →
                                    ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR := by
                                  intro mR hmR
                                  rcases sep_iff.mp hmR with ⟨mP, mR0, rfl, hd, hP, hR0⟩
                                  obtain ⟨Rw, hRw⟩ := hCertRo mR0 hR0
                                  exact ⟨L0C1ProbMem probPtr ps pb ⋆ Rw, by
                                    have h1 := sep_iff.mpr ⟨mP, mR0, rfl, hd, hP, hRw⟩; fperm h1⟩
                                refine head_wp_call (vs := (ps.p, certWPtr, clenW, stPtr, ())) rfl
                                  (hDefer _ mA _ X
                                    ⟨P.n, P.p, certWs, stA, sbA, L0C1ProbMem probPtr ps pb ⋆ R,
                                      by fperm hmA, hCertRoA, hPp, hVal.hp1, hpM, hclenEq,
                                      hclen58, hcurA ▸ hcur1Le,
                                      pt_poolM hPtA ▸ pt_maxDepth hPtA ▸ hWfA,
                                      pt_stride hPtA ▸ hStrEq, pt_maxDepth hPtA ▸ hspA,
                                      pt_maxDepth hPtA ▸ hmdLe,
                                      n_le_lt58_add1_lt60 hlcA hevCur hcurLt hclen58,
                                      fun okD stD mD hPtD hplD htcD hmdD hspD hmD hPostD => ?_⟩)
                                have hPtDA := l0c1PtEq_trans hPtD hPtA
                                have hmD' :
                                    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stD sbA ⋆ R)
                                      mD := by fperm hmD
                                cases okD
                                · sym => fsteps; tactic => exact hQ stD sbA mD hPtDA hWfA hmD'
                                obtain ⟨hDefFl, hspPos, _, hspDec, hlcInc, hcurBody, hcurL,
                                  hTopDefer⟩ := hPostD rfl
                                have hDefFl0 : l0c1HasShardDefer st0.flags = true := by
                                  rwa [pt_flags hPtA] at hDefFl
                                have hBodyEq : stD.curPos.toNat =
                                    stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                                      (stE.curPos.toNat + 1) := by
                                  rw [hcurA, hcur1] at hcurBody; rw [hTag16]; exact hcurBody
                                have hDeferMem : l0c1DeferNodeAt P.p certWs (stE.curPos.toNat + 1) ∈
                                    l0c1DeferredNodes P.n P.p certWs :=
                                  extractDefers_tag16_head hevLt (hTagEq.trans hTag16)
                                    (hDeferSub hDefFl0)
                                sym =>
                                  fsteps_nogrp
                                  tactic =>
                                    apply hJtriv false mD
                                    refine ⟨stD, sbA, [], hPtDA, hWfA, hmD',
                                      ⟨hplD.trans hplA0, hPhiA0, hBetaA0⟩, Nat.succ_le_of_lt hevLt,
                                      Nat.le_trans hev1Cur (hcur1 ▸ hBodyEq ▸ Nat.le_add_right _ _),
                                      hcurL,
                                      by rw [hlcInc, htcD, htc0,
                                          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                                         exact Nat.add_le_add_right hlcA 1,
                                      hplD ▸ hplA, pt_maxDepth hPtA ▸ hspD, hCnA,
                                      by rw [hplD]; exact hPFinA,
                                      fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf)
                                        hBodyEq,
                                      by rw [htcD, htc0]; exact tileBufMatches_nil sbA, ?_,
                                      fun h => nomatch h⟩
                                    rw [hplD, hspDec]
                                    have hStackCons : decodeL0C1Stack P.p st0.stride.toNat
                                        sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat =
                                        decodeL0C1Node P.p st0.stride.toNat sbA.stackAssignBs
                                          sbA.stackMmWs (stA.sp.toNat - 1) ::
                                        decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs
                                          sbA.stackMmWs (stA.sp.toNat - 1) := by
                                      rw [← Nat.sub_add_cancel hspPos]; rfl
                                    rw [hStackCons] at hInvA
                                    refine l0c1_poolInv_defer hInvA fun β hCons => Or.inr ⟨?_, ?_⟩
                                    · rwa [← hFlagsEq]
                                    · refine ⟨l0c1DeferNodeAt P.p certWs (stE.curPos.toNat + 1),
                                        hDeferMem, ?_⟩
                                      rw [pt_stride hPtA, hcurA, hcur1] at hTopDefer
                                      rwa [← hTopDefer])
                              (fun Jfl hJfl => ?_)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine head_wp_call
                                    (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                                    (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF
                                      htolNN hStrEq hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE
                                      hmE1 hplE (n_le_lt58_lt60 hlcTc hevCur hcurLt hclen58) hCnE
                                      hTileME hInvE _ fun okT stT sbT mT hPtT hWfT hmT hplT hspT
                                        hcurT hPhiT hBetaT _ _ hPostT => ?_)
                                  cases okT
                                  · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
                                  obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
                                  sym => fsteps; tactic =>
                                    exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0,
                                      hcurT, hplT ▸ hplE, hspT ▸ hspE, hlcE.symm ▸ hlcTc, hCnT,
                                      by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hInvT⟩
                              · tactic =>
                                  have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                                    have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by
                                      assumption
                                    change ¬(0 < stE.tileCnt.toNat) at hng
                                    exact Nat.eq_zero_of_not_pos hng)
                                  have htlNil : tileE = [] :=
                                    List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                                  rw [htlNil] at hInvE
                                  exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl,
                                    hplE, hspE, Nat.le_trans (Nat.le_add_right _ _) hlcTc,
                                    hCnE, hPoolFinE, hInvE⟩
                        · ftactic =>
                            fsplit_wp (hTags18W J16 (fun b m' hm => hJ16 (b, ()) m' hm))

private theorem replay_tags11to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)} {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58) (hFlagsEq : st0.flags = certWs.getD 3 0#64)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2) (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0) (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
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
      certWs st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hTags18to21 : ∀ (J15 : Cont [.bool]),
      (∀ (b : Bool) m', JevN (b, ()) m' → J15 (b, ()) m') →
      wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
        tagBV (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags11to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      lastScrValid tagBV (JevN, ())) mCur := by
  unfold replayTags11to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => hTag15 J15 hT15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hTags18W : ∀ (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun J15 hTo => hTags18to21 J15 (fun b m' hm =>
          hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fstep; ftactic =>
          have hJscr : (tagBV = 11#64 ∨ tagBV = 12#64) → J () mCur := by
            intro hTagScr
            apply hJ () mCur
            refine wp_join_group (ts := [])
              (fun () mG => mG = mCur ∧ (tagBV = 12#64 → lastScrValid = true))
              (fun _ () mG ⟨hmG, hRescr⟩ => by
                subst hmG
                refine wp_join_group (ts := [])
                  (fun () mA => ∃ stA sbA,
                    ReplayFlushed probPtr stPtr ps pb P lam0 compId certWs st0 stE sbE tol evBV R
                      stA sbA mA ∧
                    (tagBV = 12#64 →
                      CachedDualBound P lam0
                        (decodeL0C1Node P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                          (stA.sp.toNat - 1))
                        (sbA.tileF64Ws.getD 0 0#64) sbA.cjWs))
                  (fun _ () mA ⟨stA, sbA, ⟨hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA,
                    hplA, hspA, hlcA, hCnA, hPFinA, hInvA⟩, hCdb12⟩ => by
                    refine head_wp_call (vs :=
                      (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
                      (hScreen _ mA _ X
                        ⟨ps, pb, P, lam0Ws, compWs, certWs, stA, sbA, tol,
                          l0c1FrontierExtra P.n P.p certWs, R, hmA,
                          pt_flags hPtA ▸ hRo, hVal, hlam0L, pt_flags hPtA ▸ hcompL,
                          hclenEq, hclen58, by rw [hcurA, hcur1]; exact Nat.le_add_left 1 _,
                          hcurA ▸ hcur1Le, pt_poolM hPtA ▸ pt_maxDepth hPtA ▸ hWfA,
                          pt_stride hPtA ▸ hStrEq, pt_cardK hPtA ▸ hKLe,
                          pt_poolM hPtA ▸ hM1, pt_poolM hPtA ▸ hMM,
                          pt_poolM hPtA ▸ hplA, pt_maxDepth hPtA ▸ hspA, pt_maxDepth hPtA ▸ hmdLe,
                          htc0, htolNN, pt_nCoeffHi hPtA ▸ pt_etaN hPtA ▸ hCs, hCnA, hPFinA,
                          ⟨pt_flags hPtA ▸ pt_nComps hPtA ▸ hValid, hlam0Fin,
                            by rw [pt_flags hPtA, pt_cardK hPtA, pt_poolM hPtA, pt_stride hPtA,
                                pt_deltaMin hPtA]; exact hInvA,
                            fun h12 _ => by
                              rw [hcurA, hcur1, Nat.add_sub_cancel, hTagEq] at h12
                              rw [pt_stride hPtA]; exact hCdb12 h12⟩,
                          fun okC stC sbC mC hPtC hplC hspC htcC hlcC hmdC hPhiC hBetaC hWfC
                            hmC hPostC => ?_⟩)
                    have hPtCA := l0c1PtEq_trans hPtC hPtA
                    have hWfC0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbC := by
                      rwa [pt_poolM hPtA, pt_maxDepth hPtA] at hWfC
                    cases okC
                    · sym => fsteps; tactic => exact hQ stC sbC mC hPtCA hWfC0 hmC
                    obtain ⟨hspPosC, hcurM, hcurL, hcurBody, hCnC, hInvC, hCachedC⟩ := hPostC rfl
                    have hPrevTag : certWs.getD (stA.curPos.toNat - 1) 0#64 = tagBV := by
                      rw [hcurA, hcur1, Nat.add_sub_cancel, hTagEq]
                    have hBodyEq : stC.curPos.toNat =
                        stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                          (stE.curPos.toNat + 1) := by
                      have h1 := hcurBody (by rw [hPrevTag]; exact hTagScr)
                      rw [hPrevTag, hcurA, hcur1] at h1; exact h1
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        refine ⟨stC, sbC, [], hPtCA, hWfC0, hmC,
                          ⟨hplC.trans hplA0, hPhiC.trans hPhiA0, hBetaC.trans hBetaA0⟩,
                          Nat.succ_le_of_lt hevLt,
                          (by rw [hcurA] at hcurM; exact Nat.le_trans hev1Cur hcurM), hcurL,
                          by rw [hlcC, htcC, show (0#64 : BitVec 64).toNat = 0 from rfl,
                              Nat.add_zero]; exact Nat.le_trans hlcA (Nat.le_succ _),
                          hplC ▸ hplA, hspC ▸ hspA, hCnC,
                          by rw [hplC, hPhiC, hBetaC]; exact hPFinA,
                          fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                          htcC ▸ tileBufMatches_nil sbC, ?_, ?_⟩
                        · rw [pt_flags hPtA, pt_cardK hPtA, pt_poolM hPtA, pt_stride hPtC,
                            pt_stride hPtA, pt_deltaMin hPtA] at hInvC
                          exact hInvC
                        · intro _
                          rw [pt_stride hPtC, pt_stride hPtA] at hCachedC
                          exact ⟨htcC, hspPosC, hCachedC⟩)
                  (fun Jfl hJfl => ?_)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hTcGt : 0 < stE.tileCnt.toNat := by assumption
                      refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                        (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq
                          hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE
                          (n_le_lt58_lt60 hlcTc hevCur hcurLt hclen58) hCnE hTileME hInvE _
                          fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                            hPostT => ?_)
                      cases okT
                      · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
                      obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
                      sym => fsteps; tactic =>
                        refine ⟨stT, sbT, ⟨hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT,
                          hplT ▸ hplE, hspT ▸ hspE, hlcE.symm ▸ hlcTc, hCnT,
                          by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hInvT⟩, fun h12 => ?_⟩
                        have h0 := (hLastScr (hRescr h12)).1
                        rw [h0] at hTcGt; simp at hTcGt
                  · tactic =>
                      have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                        have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                        change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
                      have htlNil : tileE = [] :=
                        List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                      rw [htlNil] at hInvE
                      exact ⟨stE1, sbE, ⟨hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
                        Nat.le_trans (Nat.le_add_right _ _) hlcTc, hCnE, hPoolFinE, hInvE⟩,
                        fun h12 => (hLastScr (hRescr h12)).2.2⟩)
              (fun Jg hJg => ?_)
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨rfl, fun _ => by assumption⟩
              · tactic =>
                  exact hQ { stE1 with cert := { stE1.cert with err_code := 8#64 } } sbE _
                    hPtE1 hWfE (replay_packSt stE1 sbE 8#64 stE1.sp stE1.tileCnt stE1.curPos
                      sbE.stackAssignBs sbE.stackMmWs _ (by fperm!))
              · tactic => exact ⟨rfl, fun h12 => absurd h12 (by assumption)⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · ftactic =>
                fsplit_wp (replay_tags13to14_wp hCheckTile hMulticut hDefer
                  hRo hDualRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq hclenHdr hclen58
                  hFlagsEq htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hDeferSub hTileME hInvE hmE1 hJtriv hTag15W hTags18W hQ)

private theorem replay_tags9to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
    {lastScrValid : Bool} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)} {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64} {JevN : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58) (hFlagsEq : st0.flags = certWs.getD 3 0#64)
    (htolEq : tolBit = certWs.getD 2 0#64)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2) (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPtE : L0C1PtEq stE st0) (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat) (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTagEq : certWs.getD stE.curPos.toNat 0#64 = tagBV)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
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
      certWs st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hTags18to21 : ∀ (J15 : Cont [.bool]),
      (∀ (b : Bool) m', JevN (b, ()) m' → J15 (b, ()) m') →
      wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
        tagBV (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags9to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      lastScrValid tagBV (JevN, ())) mCur := by
  unfold replayTags9to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => hTag15 J15 hT15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hTags18W : ∀ (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun J15 hTo => hTags18to21 J15 (fun b m' hm =>
          hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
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
                ⟨ps, pb, P, lam0, compId, certWs, stE1, sbE, tileE, tol,
                  l0c1FrontierExtra P.n P.p certWs, R, hmE1, hCertRo,
                  hTagLf, hVal, hclenEq, hclen58, hcur1Le,
                  pt_poolM hPtE ▸ pt_maxDepth hPtE ▸ hWfE, pt_stride hPtE ▸ hStrEq,
                  pt_maxDepth hPtE ▸ hspE, pt_maxDepth hPtE ▸ hmdLe, pt_cardK hPtE ▸ hKLe,
                  pt_poolM hPtE ▸ hM1, pt_poolM hPtE ▸ hMM, pt_poolM hPtE ▸ hplE,
                  hPoolFinE, pt_stride hPtE ▸ hTileME,
                  by rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtE,
                      pt_deltaMin hPtE]; exact hInvE,
                  fun okL stL sbL mL hPtL hplL hlcL hmdL hspL hPhiL hBetaL hCnHL hCnOL hSaL hSmL
                    hWfL hmL hPostL => ?_⟩)
            have hPtLE := l0c1PtEq_trans hPtL hPtE1
            have hWfL0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbL := by
              rwa [pt_poolM hPtE, pt_maxDepth hPtE] at hWfL
            cases okL
            · sym => fsteps; tactic => exact hQ stL sbL mL hPtLE hWfL0 hmL
            obtain ⟨hcurM, hcurL, hcurBody, htcInc, tileL, hTmL, hInvL⟩ := hPostL rfl
            have hBodyEq : stL.curPos.toNat =
                stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                  (stE.curPos.toNat + 1) := by
              dsimp only [stE1] at hcurBody; rw [hcur1] at hcurBody; exact hcurBody
            rw [pt_stride hPtL, pt_stride hPtE] at hTmL
            rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtL,
              pt_stride hPtE, pt_deltaMin hPtE] at hInvL
            have hmLU := replay_unpSt stL sbL mL hmL
            have hspL0 : stL.sp.toNat ≤ st0.maxDepth.toNat := pt_maxDepth hPtE ▸ hspL
            have hlcTcL : stL.leavesChecked.toNat + stL.tileCnt.toNat ≤ evBV.toNat + 1 := by
              rw [hlcL, htcInc]; exact Nat.add_assoc _ _ 1 ▸ Nat.add_le_add_right hlcTc 1
            sym =>
              fsteps_nogrp; fstep; ftactic =>
                have hJfl : ∀ m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0 clenW
                    tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs false (evBV.toNat + 1) m' →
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
                          (Nat.lt_of_le_of_lt hlcTcL
                            (n_le_lt58_add1_lt60 (Nat.le_refl _) hevCur hcurLt hclen58))
                          (by rw [hCnHL, hCnOL]; exact hCnE) hTmL hInvL _
                          fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                            hPostT => ?_)
                      cases okT
                      · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
                      obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact ⟨stT, sbT, [], hPtT, hWfT, hmT,
                            ⟨hplT.trans hplL, hPhiT.trans hPhiL, hBetaT.trans hBetaL⟩,
                            Nat.succ_le_of_lt hevLt, hcurT.symm ▸ Nat.le_trans hev1Cur hcurM,
                            hcurT ▸ hcurL,
                            by rw [hlcE, htc0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                                Nat.add_zero]; exact hlcTcL,
                            hplT ▸ hplL ▸ hplE, hspT ▸ hspL0, hCnT,
                            by rw [hplT, hPhiT, hBetaT, hplL, hPhiL, hBetaL]; exact hPoolFinE,
                            fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf)
                              (by rw [hcurT]; exact hBodyEq),
                            htc0 ▸ tileBufMatches_nil sbT, hInvT, fun h => nomatch h⟩
                  · -- `stL.tileCnt != 16`: keep buffered tile!
                    tactic =>
                      exact ⟨stL, sbL, tileL, hPtLE, hWfL0, hmL, ⟨hplL, hPhiL, hBetaL⟩,
                        Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurM, hcurL, hlcTcL,
                        hplL ▸ hplE, hspL0, by rw [hCnHL, hCnOL]; exact hCnE,
                        by rw [hplL, hPhiL, hBetaL]; exact hPoolFinE,
                        fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                        hTmL, hInvL, fun h => nomatch h⟩
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · ftactic =>
                fsplit_wp (replay_tags11to14_wp hCheckTile hScreen hMulticut hDefer
                  hRo hDualRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq hclenHdr hclen58
                  hFlagsEq htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hDeferSub hTileME hInvE hLastScr hmE1 hJtriv hTag15W hTags18W hQ)

private theorem replay_tags6to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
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
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (hFlagsEq : st0.flags = certWs.getD 3 0#64)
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
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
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
      certWs st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hTags18to21 : ∀ (J15 : Cont [.bool]),
      (∀ (b : Bool) m', JevN (b, ()) m' → J15 (b, ()) m') →
      wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
        tagBV (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags6to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      lastScrValid tagBV (JevN, ())) mCur := by
  unfold replayTags6to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => hTag15 J15 hT15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hTags18W : ∀ (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun J15 hTo => hTags18to21 J15 (fun b m' hm =>
          hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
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
                ⟨ps, pb, P, lam0, compId, stE1, sbE, tileE, tol,
                  l0c1FrontierExtra P.n P.p certWs, R, hmE1, hTagIc, hVal,
                  pt_poolM hPtE ▸ pt_maxDepth hPtE ▸ hWfE, pt_stride hPtE ▸ hStrEq,
                  pt_maxDepth hPtE ▸ hspE, pt_maxDepth hPtE ▸ hmdLe, pt_cardK hPtE ▸ hKLe,
                  pt_flags hPtE ▸ pt_deltaMin hPtE ▸ hMinEff, pt_stride hPtE ▸ hTileME,
                  by rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtE,
                      pt_deltaMin hPtE]; exact hInvE,
                  fun okI stI sbI mI hPtI hplI htcI hcurI hlcI hmdI hspI hPhiI hBetaI hCnHI hCnOI
                    hSmI hTaI hThI hTfI hTuI hWfI hmI hPostI => ?_⟩)
            have hPtIE := l0c1PtEq_trans hPtI hPtE1
            have hWfI0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbI := by
              rwa [pt_poolM hPtE, pt_maxDepth hPtE] at hWfI
            cases okI
            · sym => fsteps; tactic => exact hQ stI sbI mI hPtIE hWfI0 hmI
            have hInvI := hPostI rfl
            have hBodyEq : stI.curPos.toNat =
                stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                  (stE.curPos.toNat + 1) := by
              rw [hcurI, opBodyWords_tag678 hTagIc, Nat.add_zero]; dsimp only [stE1]; rw [hcur1]
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨stI, sbI, tileE, hPtIE, hWfI0, hmI, ⟨hplI, hPhiI, hBetaI⟩,
                  Nat.succ_le_of_lt hevLt, hcurI.symm ▸ hev1Cur, hcurI ▸ hcur1Le,
                  by rw [hlcI, htcI]; exact Nat.le_trans hlcTc (Nat.le_succ _),
                  hplI ▸ hplE, pt_maxDepth hPtE ▸ hspI,
                  by rw [hCnHI, hCnOI]; exact hCnE,
                  by rw [hplI, hPhiI, hBetaI]; exact hPoolFinE,
                  fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                  by rw [htcI]; unfold TileBufMatches at hTileME ⊢; rw [hTaI, hTfI,
                    hTuI]; exact hTileME, ?_, fun h => nomatch h⟩
                rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtI,
                  pt_stride hPtE, pt_deltaMin hPtE] at hInvI
                exact hInvI
          clear hJ
          sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (Or.inl (by assumption))
            · tactic => exact Or.inr (Or.inr (by assumption))
            · ftactic =>
                fsplit_wp (replay_tags9to14_wp hCheckTile hScreen hMulticut hBufLeaf hDefer
                  hRo hDualRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq hclenHdr hclen58
                  hFlagsEq htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin
                  hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE hPoolFinE
                  hDeferSub hTileME hInvE hLastScr hmE1 hJtriv hTag15W hTags18W hQ)

private theorem replay_tags2to14_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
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
    (hFlagsEq : st0.flags = certWs.getD 3 0#64)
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
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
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
      certWs st0 clenW (f64ValRat tolBit) R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hTag15 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
      (∀ m', JevN (false, ()) m' → J15 (false, ()) m') →
      wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur)
    (hTags18to21 : ∀ (J15 : Cont [.bool]),
      (∀ (b : Bool) m', JevN (b, ()) m' → J15 (b, ()) m') →
      wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
        tagBV (J15, ())) mCur)
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTags2to14Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      lastScrValid tagBV (JevN, ())) mCur := by
  unfold replayTags2to14Sub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  sym =>
    fstep; ftactic =>
      have hTag15W : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => hTag15 J15 hT15 (fun m' hm =>
          hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hTags18W : ∀ (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun J15 hTo => hTags18to21 J15 (fun b m' hm =>
          hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
      have hJtriv : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId certWs st0
          clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
        intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `tag == 2` (`OP_BRANCH`): call `l0c1_step_branch`!
          ftactic =>
            have hTag2 : tagBV = 2#64 := by assumption
            refine head_wp_call (vs := (ps.p, compPtr, certWPtr, clenW, stPtr, ())) rfl
              (hBranch _ _ _ X
                ⟨P, lam0, compWs, certWs, stE1, sbE, tileE, tol,
                  l0c1FrontierExtra P.n P.p certWs, L0C1ProbMem probPtr ps pb ⋆ R,
                  by fperm hmE1,
                  fun mR hmR => stepRo_lift (P := L0C1ProbMem probPtr ps pb) hmR
                    (pt_flags hPtE ▸ hStepRo),
                  hPp, hVal.hp1, hpM, pt_flags hPtE ▸ hcompL,
                  hclenEq, hclen58, hcur1Le,
                  pt_poolM hPtE ▸ pt_maxDepth hPtE ▸ hWfE, pt_stride hPtE ▸ hStrEq,
                  pt_maxDepth hPtE ▸ hspE, pt_maxDepth hPtE ▸ hmdLe, pt_stride hPtE ▸ hTileME,
                  by rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtE,
                      pt_deltaMin hPtE]; exact hInvE,
                  fun okB stB sbB mB hPtB hplB htcB hlcB hmdB hspB hPhiB hBetaB hCnHB hCnOB
                    hTaB hThB hTfB hTuB hWfB hmB hPostB => ?_⟩)
            have hPtBE := l0c1PtEq_trans hPtB hPtE1
            have hWfB0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbB := by
              rwa [pt_poolM hPtE, pt_maxDepth hPtE] at hWfB
            have hmB' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stB sbB ⋆ R) mB := by
              fperm hmB
            cases okB
            · sym => fsteps; tactic => exact hQ stB sbB mB hPtBE hWfB0 hmB'
            obtain ⟨hcurM, hcurL, hcurBody, hInvB⟩ := hPostB rfl
            have hBodyEq : stB.curPos.toNat =
                stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                  (stE.curPos.toNat + 1) := by
              dsimp only [stE1] at hcurBody; rw [hcur1] at hcurBody
              rw [hTag2]; simpa [l0c1OpBodyWords] using hcurBody
            sym =>
              fsteps_nogrp
              tactic =>
                refine ⟨stB, sbB, tileE, hPtBE, hWfB0, hmB', ⟨hplB, hPhiB, hBetaB⟩,
                  Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurM, hcurL,
                  by rw [hlcB, htcB]; exact Nat.le_trans hlcTc (Nat.le_succ _),
                  hplB ▸ hplE, pt_maxDepth hPtE ▸ hspB,
                  by rw [hCnHB, hCnOB]; exact hCnE,
                  by rw [hplB, hPhiB, hBetaB]; exact hPoolFinE,
                  fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                  by rw [htcB]; unfold TileBufMatches at hTileME ⊢; rw [hTaB, hTfB,
                    hTuB]; exact hTileME, ?_, fun h => nomatch h⟩
                rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtB,
                  pt_stride hPtE, pt_deltaMin hPtE] at hInvB
                exact hInvB
        · -- `tag == 3..16 + else`: step `tag == 3 || 4 || 5` (`l0c1_step_sos1`), delegate 6..16!
          fstep; ftactic =>
            have hTag15W2 : ∀ (J15 : Cont [.bool]), tagBV = 15#64 →
                (∀ m', J (false, ()) m' → J15 (false, ()) m') →
                wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ()))
                  mCur :=
              fun J15 hT15 hTo => hTag15W J15 hT15 (fun m' hm =>
                hTo m' (by apply hJ (false, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
            have hTags18W2 : ∀ (J15 : Cont [.bool]),
                (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
                wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p
                  tolBit psdPtr tagBV (J15, ())) mCur :=
              fun J15 hTo => hTags18W J15 (fun b m' hm =>
                hTo b m' (by apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hm))
            have hJtriv2 : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pb P lam0 compId
                certWs st0 clenW tol R stE.poolLen sbE.poolPHiWs sbE.poolBetaWs
                b (evBV.toNat + 1) m' → J (b, ()) m' := by
              intro b m' hInv'; apply hJ (b, ()) m'; sym => fsteps_nogrp; tactic => exact hInv'
            clear hJ hJtriv hTag15W hTags18W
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
                        l0c1FrontierExtra P.n P.p certWs, L0C1ProbMem probPtr ps pb ⋆ R,
                        by dsimp only [stE1]; fperm hmE1,
                        fun mR hmR => stepRo_lift (P := L0C1ProbMem probPtr ps pb) hmR
                          (pt_flags hPtE ▸ hStepRo),
                        hTagSos, hPp, hVal.hp1, hpM, pt_flags hPtE ▸ hcompL,
                        hclenEq, hclen58, hcur1Le,
                        pt_poolM hPtE ▸ pt_maxDepth hPtE ▸ hWfE, pt_stride hPtE ▸ hStrEq,
                        pt_maxDepth hPtE ▸ hspE, pt_maxDepth hPtE ▸ hmdLe,
                        pt_stride hPtE ▸ hTileME,
                        by rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtE,
                            pt_deltaMin hPtE]; exact hInvE,
                        fun okS stS sbS mS hPtS hplS htcS hlcS hmdS hspS hPhiS hBetaS hCnHS hCnOS
                          hTaS hThS hTfS hTuS hWfS hmS hPostS => ?_⟩)
                  have hPtSE := l0c1PtEq_trans hPtS hPtE1
                  have hWfS0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbS := by
                    rwa [pt_poolM hPtE, pt_maxDepth hPtE] at hWfS
                  have hmS' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stS sbS ⋆ R) mS := by
                    fperm hmS
                  cases okS
                  · sym => fsteps; tactic => exact hQ stS sbS mS hPtSE hWfS0 hmS'
                  obtain ⟨hcurM, hcurL, hcurBody, hInvS⟩ := hPostS rfl
                  have hBodyEq : stS.curPos.toNat =
                      stE.curPos.toNat + 1 + l0c1OpBodyWords P.n P.p certWs tagBV
                        (stE.curPos.toNat + 1) := by
                    dsimp only [stE1] at hcurBody; rw [hcur1] at hcurBody; exact hcurBody
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ⟨stS, sbS, tileE, hPtSE, hWfS0, hmS', ⟨hplS, hPhiS, hBetaS⟩,
                        Nat.succ_le_of_lt hevLt, Nat.le_trans hev1Cur hcurM, hcurL,
                        by rw [hlcS, htcS]; exact Nat.le_trans hlcTc (Nat.le_succ _),
                        hplS ▸ hplE, pt_maxDepth hPtE ▸ hspS,
                        by rw [hCnHS, hCnOS]; exact hCnE,
                        by rw [hplS, hPhiS, hBetaS]; exact hPoolFinE,
                        fun hdf => extractDefers_step_sub hevLt hTagEq (hDeferSub hdf) hBodyEq,
                        by rw [htcS]; unfold TileBufMatches at hTileME ⊢; rw [hTaS, hTfS,
                          hTuS]; exact hTileME, ?_, fun h => nomatch h⟩
                      rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_stride hPtS,
                        pt_stride hPtE, pt_deltaMin hPtE] at hInvS
                      exact hInvS
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic => exact Or.inl (by assumption)
                  · tactic => exact Or.inr (Or.inl (by assumption))
                  · tactic => exact Or.inr (Or.inr (by assumption))
                  · ftactic =>
                      fsplit_wp (replay_tags6to14_wp hCheckTile hScreen hMulticut hInfCol hBufLeaf
                        hDefer hRo hDualRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq hclenHdr
                        hclen58 hFlagsEq htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hMinEff
                        hValid hlam0Fin hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE
                        hCnE hPoolFinE hDeferSub hTileME hInvE hLastScr hmE1 hJtriv hTag15W2
                        hTags18W2 hQ)

private theorem replay_tag1_pool_ins_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    {probPtr clenW stPtr tolBit evBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE stA stS : BwenL0C1StateStruct} {sbA sbS : L0C1Bufs}
    {R : Mem 64 → Prop} {mS : Mem 64}
    {JevN : Cont [.bool]}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hevLt : evBV.toNat < st0.nEvents.toNat) (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTag1 : certWs.getD stE.curPos.toNat 0#64 = 1#64)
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
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) []
      (l0c1FrontierExtra P.n P.p certWs))
    (hplS : stS.poolLen = stA.poolLen) (hspS : stS.sp = stA.sp)
    (htcS : stS.tileCnt = stA.tileCnt) (hlcS : stS.leavesChecked = stA.leavesChecked)
    (hPhiS : sbS.poolPHiWs = sbA.poolPHiWs) (hBetaS : sbS.poolBetaWs = sbA.poolBetaWs)
    (hCnHS : sbS.colNormHiWs = sbA.colNormHiWs) (hCnOS : sbS.colNormOkBs = sbA.colNormOkBs)
    (hSaS : sbS.stackAssignBs = sbA.stackAssignBs) (hSmS : sbS.stackMmWs = sbA.stackMmWs)
    (hcurMono : stA.curPos.toNat ≤ stS.curPos.toNat)
    (hcurSL : stS.curPos.toNat ≤ clenW.toNat)
    (hcurBody : stS.curPos.toNat = stA.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 1#64
      stA.curPos.toNat)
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
      certWs st0 clenW (f64ValRat tolBit) R
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      b (evBV.toNat + 1) m' → JevN (b, ()) m') :
    wp Γ Q X (replayTag1PoolInsSub stPtr ps.p (JevN, ())) mS := by
  unfold replayTag1PoolInsSub
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hmSU := replay_unpSt stS sbS mS hmS
  have hpoolMSA : stS.poolM = st0.poolM := pt_poolM hPtSA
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
        unfold L0C1StateMem at hmS; dsimp only [Rins]; fperm hmS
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
              exact fun a b ha hb hne => hInvA.1.2.2.1 a b (hlenE.symm ▸ ha) (hlenE.symm ▸ hb) hne,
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
              have h := hInvA.1.2.2.2 a b hab (hlenE.symm ▸ hb)
              rwa [hpHiAt a (Nat.lt_of_le_of_lt hab hb), hpHiAt b hb] at h,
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
            by unfold L0C1StateMem; dsimp only [stP, sbP, Rins] at hmP ⊢; fperm hmP,
            fun hfull hMpos => obbt_poolInsert_top_mono hInvA.1.2.2.2 hStep hfull hMpos,
            Nat.succ_le_of_lt hevLt,
            Nat.le_trans hev1Cur (hcurA ▸ hcurMono), hcurSL,
            by dsimp only [stP]; rw [hlcS, htcS, htc0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                Nat.add_zero]; exact Nat.le_trans hlcA (Nat.le_succ _),
            by dsimp only [stP]; rwa [hpoolMSA] at hretLe,
            by dsimp only [stP]; rw [hspS]; exact hspA,
            by dsimp only [sbP]; rw [hCnHS, hCnOS]; exact hCnA,
            by dsimp only [stP, sbP]; rwa [hPp] at hPFin',
            fun hdf => extractDefers_step_sub hevLt hTag1 (hDeferSub hdf) (by
              dsimp only [stP]; rw [hcurA] at hcurBody; dsimp only at hcurBody
              rw [hcur1] at hcurBody; exact hcurBody),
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
    (hTag1 : certWs.getD stE.curPos.toNat 0#64 = 1#64)
    (hPtA : L0C1PtEq stA st0)
    (hWfA : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA)
    (hmA : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆ R) mA)
    (htc0 : stA.tileCnt = 0#64) (hcurA : stA.curPos = (
      { stE with curPos := stE.curPos + 1#64 } : BwenL0C1StateStruct).curPos)
    (hplA : stA.poolLen.toNat ≤ st0.poolM.toNat) (hspA : stA.sp.toNat ≤ st0.maxDepth.toNat)
    (hlcA : stA.leavesChecked.toNat ≤ evBV.toNat)
    (hCnA : ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs)
    (hPFinA : PoolWordsFinite P.p stA.poolLen.toNat sbA.poolPHiWs sbA.poolBetaWs)
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hInvA : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs stA.sp.toNat) []
      (l0c1FrontierExtra P.n P.p certWs))
    (hJevN : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      certWs st0 clenW (f64ValRat tolBit) R
      (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
      b (evBV.toNat + 1) m' → JevN (b, ()) m')
    (hQ : ReplayFailQ probPtr stPtr ps pb P st0 R Q) :
    wp Γ Q X (replayTag1PostFlushSub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p (JevN,
      ())) mA := by
  unfold replayTag1PostFlushSub
  have hcur1Le : ({ stE with curPos := stE.curPos + 1#64 } : BwenL0C1StateStruct).curPos.toNat ≤
      clenW.toNat := hcur1 ▸ Nat.succ_le_of_lt hcurLt
  have hFlA := pt_flags hPtA; have hKA := pt_cardK hPtA; have hMA := pt_poolM hPtA
  have hMdA := pt_maxDepth hPtA; have hDmA := pt_deltaMin hPtA
  have hNcA := pt_nCoeffHi hPtA; have hEtA := pt_etaN hPtA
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
  obtain ⟨hcurMono, hcurSL, hcurBody, hpHiF, htbFin, hFeas, hObjLe⟩ := hPostS rfl
  sym =>
    fstep; ftactic =>
      fsplit_wp (replay_tag1_pool_ins_wp (X := X) hPoolIns hVal hPp hpM hM1 hMM hevLt hevCur hcur1
        hTag1 hFlA hKA hDmA hPtSA hWfS0 hmS htc0 hcurA hplA hspA hlcA hCnA hPFinA hDeferSub hInvA
        hplS hspS htcS hlcS hPhiS hBetaS hCnHS hCnOS hSaS hSmS
        hcurMono hcurSL hcurBody hpHiF htbFin hFeas hObjLe hJevN)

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
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - evBV.toNat) stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P.n P.p certWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
    (hcurLt : stE.curPos.toNat < clenW.toNat)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hTag1 : certWs.getD stE.curPos.toNat 0#64 = 1#64)
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJevN : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pb P
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      certWs st0 clenW (f64ValRat tolBit) R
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
    (fun () mA => ∃ stA sbA,
      ReplayFlushed probPtr stPtr ps pb P lam0 compId certWs st0 stE sbE tol evBV R stA sbA mA)
    (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA0, hPhiA0, hBetaA0, htc0, hcurA, hplA, hspA, hlcA,
      hCnA, hPFinA, hInvA⟩ => by
      fsplit_wp (replay_tag1_post_flush_wp hSparse hPoolIns hRo hVal hPp hpM hlam0L hcompL
        hclenEq hclen58 hKLe hM1 hMM hCs hMinEff hLam0Ok hevLt hevCur hcurLt hcur1 hTag1
        hPtA hWfA hmA htc0 hcurA hplA hspA hlcA hCnA hPFinA hDeferSub hInvA
        (fun b m' h => hJevN b m' (by rwa [hplA0, hPhiA0, hBetaA0] at h)) hQ))
    (fun Jfl hJfl => ?_)
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
          (replay_call_flush hCheckTile hDualRo hVal hlam0L hcompL htolF htolNN hStrEq hKLe hM1 hMM
            hCs hValid hlam0Fin hPtE1 hWfE hmE1 hplE
            (n_le_lt58_lt60 hlcTc hevCur (hclenEq ▸ hcurLt) hclen58) hCnE
            hTileME hInvE _ fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
              hPostT => ?_)
        cases okT
        · sym => fsteps; tactic => exact hQ stT sbT mT hPtT hWfT hmT
        obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
        sym => fsteps; tactic =>
          exact ⟨stT, sbT, hPtT, hWfT, hmT, hplT, hPhiT, hBetaT, htc0, hcurT, hplT ▸ hplE,
            hspT ▸ hspE, hlcE.symm ▸ hlcTc, hCnT,
            by rw [hplT, hPhiT, hBetaT]; exact hPoolFinE, hInvT⟩
    · tactic =>
        have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
          have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
          change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
        have htlNil : tileE = [] := List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
        rw [htlNil] at hInvE
        exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, htc0, rfl, hplE, hspE,
          Nat.le_trans (Nat.le_add_right _ _) hlcTc, hCnE, hPoolFinE, hInvE⟩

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
    (hTag15 : certWs.getD stE.curPos.toNat 0#64 = 15#64)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P0.n P0.p certWs (st0.nEvents.toNat - evBV.toNat)
        stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P0.n P0.p certWs)
    (hTileME : TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P0.n P0.p certWs))
    (hmE1 : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr
      { stE with curPos := stE.curPos + 1#64 } sbE ⋆ R) mCur)
    (hJ15 : ∀ m', ReplayEvInvNoPsd probPtr stPtr ps pb0 P0
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      certWs st0 clenW (f64ValRat tolBit) R false (evBV.toNat + 1) m' → J15 (false, ()) m')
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
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat :=
    hcur1 ▸ Nat.succ_le_of_lt (hclenEq.symm ▸ hcurLt)
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ())) rfl
    (hStepObbt _ mCur _ X
      ⟨ps, pbE, PEff, lam0Ws, compWs, certWs, stE1, sbE, R, hmE1,
        pt_flags hPtE ▸ hRo, hValE, hlam0L, pt_flags hPtE ▸ hcompL,
        hclenEq, hclen58, hcur1Le, pt_poolM hPtE ▸ pt_maxDepth hPtE ▸ hWfE,
        pt_stride hPtE ▸ hStrEq, pt_cardK hPtE ▸ hKLe, pt_poolM hPtE ▸ hM1,
        pt_poolM hPtE ▸ hMM, pt_poolM hPtE ▸ hplE, pt_maxDepth hPtE ▸ hspE,
        pt_maxDepth hPtE ▸ hmd1, pt_maxDepth hPtE ▸ hmdLe,
        pt_nCoeffHi hPtE ▸ pt_etaN hPtE ▸ hCs, hCnE, hPoolFinE,
        fun hob => by rw [pt_flags hPtE] at hob; rw [pt_pTmpBeta hPtE]; exact hObbtHyp hob,
        ⟨pt_flags hPtE ▸ pt_nComps hPtE ▸ hValidE, hlam0Fin⟩,
        fun okO pbO stO sbO mO hPtO hplO hspO htcO hlcO hmdO
          hxO hyO hlpO hlnO hrhoO hloO hhiOL hNoObbtO hPhiO hBetaO hSaO hSmO hWfO hmO hPostO => ?_⟩)
  have hPtOE := l0c1PtEq_trans hPtO hPtE1
  have hWfO0 : L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sbO := by
    rwa [pt_poolM hPtE, pt_maxDepth hPtE] at hWfO
  have hPbOEq : pbO.xWs = pb0.xWs ∧ pbO.yWs = pb0.yWs ∧ pbO.lpWs = pb0.lpWs ∧
      pbO.lnWs = pb0.lnWs ∧ pbO.rhoWs = pb0.rhoWs ∧ pbO.loWs = pb0.loWs ∧
      pbO.hiWs.length = P0.p ∧ (l0c1HasObbt st0.flags = false → pbO.hiWs = pb0.hiWs) :=
    ⟨hxO.trans hPbEq.1, hyO.trans hPbEq.2.1, hlpO.trans hPbEq.2.2.1, hlnO.trans hPbEq.2.2.2.1,
     hrhoO.trans hPbEq.2.2.2.2.1, hloO.trans hPbEq.2.2.2.2.2.1, hhiOL,
     fun hno => (hNoObbtO (by rw [pt_flags hPtE]; exact hno)).trans (hPbEq.2.2.2.2.2.2.2 hno)⟩
  cases okO
  · sym => fsteps; tactic =>
      exact hQFail pbO stO sbO mO hPtOE hPbOEq.1 hPbOEq.2.1 hPbOEq.2.2.1 hPbOEq.2.2.2.1
        hPbOEq.2.2.2.2.1 hPbOEq.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.1 hPbOEq.2.2.2.2.2.2.2 hWfO0 hmO
  obtain ⟨_, hsp1, htc0, hlc0, hplM, _, hcurMono, hcurL, hcurBody, hCnO,
    hi', hbox', hValO, hhiLe', hSoundO⟩ := hPostO rfl
  have hBodyEq : stO.curPos.toNat =
      stE.curPos.toNat + 1 + l0c1OpBodyWords P0.n P0.p certWs 15#64 (stE.curPos.toNat + 1) := by
    dsimp only [stE1] at hcurBody; rw [hcur1] at hcurBody; exact hcurBody
  have htc0N : stE.tileCnt.toNat = 0 := by change stE.tileCnt = 0#64 at htc0; rw [htc0]; rfl
  have hplMN : stE.poolLen.toNat = st0.poolM.toNat := by
    change stE.poolLen = stE.poolM at hplM; rw [hplM, pt_poolM hPtE]
  have htlNil : tileE = [] := List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0N])
  rw [htlNil] at hInvE
  have hfull : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).len =
      st0.poolM.toNat := by simp [decodePool, TopMPool.len, hplMN]
  have hpCutEq : (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).pHi
      (st0.poolM.toNat - 1) = f64ValRat (sbE.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
    simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD, hplMN,
      Nat.sub_lt hM1 (d_true rfl : 0 < 1), decodePoolEntry]
  have hSoundE : ∀ β : RVec P0.p,
      L0C1Feas PEff st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
      unifiedL0Obj P0 lam0 β ≤
        (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat).pHi
          (st0.poolM.toNat - 1) →
      ∀ j : Fin P0.p, hiSat (hi' j) (β j) := by
    intro β hF hO
    rw [hpCutEq] at hO
    rw [pt_flags hPtE, pt_cardK hPtE, pt_poolM hPtE, pt_deltaMin hPtE] at hSoundO
    exact hSoundO β hF hO
  have hRefO := obbtBoxRefines_step htolNN hRefE hfull hM1 hhiLe' hSoundE
  have hInvO := obbt_poolInv_tighten_gen (P := P0) (hbox2 := hbox') hInvE hfull hM1
    (fun j => (hhiLe' j).1) hSoundE
  sym =>
    fsteps_nogrp
    tactic =>
      refine ⟨hi', hbox', pbO, stO, sbO, [], hPbOEq.1, hPbOEq.2.1, hPbOEq.2.2.1,
        hPbOEq.2.2.2.1, hPbOEq.2.2.2.2.1, hPbOEq.2.2.2.2.2.1, hPbOEq.2.2.2.2.2.2.1,
        hPbOEq.2.2.2.2.2.2.2, hValO, by rw [hplO, hPhiO, hBetaO]; exact hRefO, hPtOE, hWfO0,
        hmO, Nat.succ_le_of_lt hevLt,
        Nat.le_trans (hcur1 ▸ Nat.add_le_add_right hevCur 1) hcurMono, hcurL,
        by rw [hlcO, htcO]; exact Nat.le_trans hlcTc (Nat.le_succ _),
        hplO ▸ hplE, hspO ▸ hspE, hCnO, by rw [hplO, hPhiO, hBetaO]; exact hPoolFinE,
        fun hdf => extractDefers_step_sub hevLt hTag15 (hDeferSub hdf) hBodyEq,
        by rw [htcO]; exact htc0 ▸ tileBufMatches_nil sbO,
        by rw [hplO, hPhiO, hBetaO, hspO, hSaO, hSmO]; exact hInvO,
        fun h => nomatch h⟩

/-! ## 4. Loop Body & Top-Level `l0c1_replay_stream_wp` (Function 18) -/

private theorem replay_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hStepObbt : Γ.Has "l0c1_step_obbt" l0c1StepObbtSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    (hStepNodePsd : Γ.Has "l0c1_step_node_psd" l0c1StepNodePsdSpec)
    (hPsdFillCj : Γ.Has "l0c1_psd_fill_cj" l0c1PsdFillCjSpec)
    (hFinishPrune : Γ.Has "l0c1_psd_finish_prune" l0c1PsdFinishPruneSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV : BitVec 64}
    {lastScrValid : Bool} {ps : BwenL0C1ProbStruct} {pb0 pbE : L0C1ProbBufs} {P0 : UnifiedProb}
    {hiE : Fin P0.p → Option Rat} {hboxE : ∀ j, optBoundLe (P0.lo j) (hiE j) = true}
    {lam0Ws compWs certWs : List (BitVec 64)} {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {psd0 psdE : BwenL0C1PsdStateStruct} {psdbE : L0C1PsdBufs}
    {tileE : List (L0C1TileLeaf P0.p)} {R : Mem 64 → Prop} {mE : Mem 64} {Jev : Cont [.bool, i64]}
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
    (hPsdFlagHyp : l0c1HasNodePsd st0.flags = true →
      l0c1HasShardDefer st0.flags = false ∧
      (psdPtr ≠ 0#64 →
        (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
        psd0.mCap.toNat ≤ l0c1PsdMc P0.n P0.p))
    (hMCapCases : psdPtr ≠ 0#64 →
      (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧ psd0.mCap.toNat ≤ l0c1PsdMc P0.n P0.p)
    (hPsdPtE : L0C1PsdPtEq psdE psd0)
    (hPsdInvE : psdPtr ≠ 0#64 →
      L0C1PsdBufsWf psd0.mCap.toNat psdbE ∧ PsdActiveInv P0 psdE psdbE stE.sp.toNat)
    (hPp : ps.p.toNat = P0.p) (hpM : P0.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P0.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P0.p)
    (hclenEq : clenW.toNat = certWs.length) (hclenHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (hFlagsEq : st0.flags = certWs.getD 3 0#64)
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
    (hmE : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆
      L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mE)
    (hevDone : ¬ st0.nEvents.toNat ≤ evBV.toNat)
    (_hevLe : evBV.toNat ≤ st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P0 pbE sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P0.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hDeferSub : l0c1HasShardDefer st0.flags = true →
      ∀ dn ∈ l0c1ExtractDefersAux P0.n P0.p certWs (st0.nEvents.toNat - evBV.toNat)
        stE.curPos.toNat,
        dn ∈ l0c1DeferredNodes P0.n P0.p certWs)
    (hTileME : TileBufMatches P0.n P0.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv (unifiedProbWithHi P0 hiE hboxE)
      (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P0.n P0.p certWs))
    (hLastScr : lastScrValid = true →
      stE.tileCnt = 0#64 ∧ 0 < stE.sp.toNat ∧
      CachedDualBound (unifiedProbWithHi P0 hiE hboxE) (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (decodeL0C1Node P0.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
        (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs)
    (ihev : ∀ (ys : Bool × BitVec 64 × PUnit) (m' : Mem 64),
      st0.nEvents.toNat - ys.2.1.toNat < st0.nEvents.toNat - evBV.toNat →
      ReplayEvInv probPtr stPtr psdPtr ps pb0 P0 (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        certWs st0 psd0 clenW (f64ValRat tolBit) R ys.1 ys.2.1.toNat m' →
      Jev ys m')
    (hQFail : ∀ (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs → pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
      pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
      L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (replayBodySub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      (Jev, ()) lastScrValid evBV) mE := by
  unfold replayBodySub
  let PEff := unifiedProbWithHi P0 hiE hboxE
  let lam0 : RVec P0.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P0.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tol : Rat := f64ValRat tolBit
  let RpsdE : Mem 64 → Prop := L0C1PsdOptMem psdPtr psdE psdbE ⋆ R
  have hRoP : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs RpsdE :=
    fun mR hmR => certRo_lift (P := L0C1PsdOptMem psdPtr psdE psdbE) hmR hRo
  have hDualRoP : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs RpsdE :=
    fun mR hmR => dualRo_lift (P := L0C1PsdOptMem psdPtr psdE psdbE) hmR hDualRo
  have hStepRoP : L0C1StepRo st0.flags compPtr certWPtr compWs certWs RpsdE :=
    fun mR hmR => stepRo_lift (P := L0C1PsdOptMem psdPtr psdE psdbE) hmR hStepRo
  have hCertRoP : ∀ mR, RpsdE mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR :=
    fun mR h => (hRoP mR h).2.2
  have hmEP : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE ⋆ RpsdE) mE := by
    dsimp only [RpsdE]; fperm hmE
  have hQEff : ReplayFailQ probPtr stPtr ps pbE PEff st0 RpsdE Q :=
    fun st' sb' m' hPt' hWf' hm' =>
      hQFail pbE st' sb' psdE psdbE m' hPt' hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1
        hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hWf'
        hPsdPtE (fun hne => (hPsdInvE hne).1) (by dsimp only [RpsdE] at hm'; fperm hm')
  have hmEU := replay_unpSt stE sbE mE hmEP
  have hevLt : evBV.toNat < st0.nEvents.toNat := Nat.lt_of_not_ge hevDone
  have hRoE := certRo_lift (P := L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE sbE) hmEP hRoP
  obtain ⟨_, _, ⟨RwE, hRwE⟩⟩ := hRoE
  by_cases hCurGe : clenW.toNat ≤ stE.curPos.toNat
  · sym => fsteps; tactic =>
      rename_i mBad hmBad0
      have hmBad := replay_packSt stE sbE 8#64 stE.sp stE.tileCnt stE.curPos
        sbE.stackAssignBs sbE.stackMmWs mBad (by fperm hmBad0)
      exact hQFail pbE { stE with cert := { stE.cert with err_code := 8#64 } } sbE psdE psdbE
        mBad hPtE
        hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
        hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hWfE hPsdPtE (fun hne => (hPsdInvE hne).1)
        (by dsimp only [RpsdE] at hmBad; fperm hmBad)
  have hcurLt : stE.curPos.toNat < certWs.length := hclenEq ▸ Nat.lt_of_not_ge hCurGe
  have hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1 :=
    bv64_add1_toNat stE.curPos
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hcurLt hclen58))
        (d_true rfl : 2 ^ 58 + 1 < 2 ^ 64))
  have hev1 : (evBV + 1).toNat = evBV.toNat + 1 :=
    bv64_add1_toNat evBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hevCur (Nat.lt_trans hcurLt hclen58)))
        (d_true rfl : 2 ^ 58 + 1 < 2 ^ 64))
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hTagEq : certWs.getD stE.curPos.toNat 0#64 = certWs[stE.curPos.toNat]'hcurLt :=
    (getElem_eq_getD certWs 0#64 hcurLt rfl).symm
  sym =>
    fsteps_nogrp; fstep
    ftactic =>
      have hJevPop : ∀ (b : Bool) (oldSp : Nat)
          (hi' : Fin P0.p → Option Rat) (hbox' : ∀ j, optBoundLe (P0.lo j) (hi' j) = true)
          (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
          (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs)
          (tl' : List (L0C1TileLeaf P0.p)) (m' : Mem 64),
          pb'.xWs = pb0.xWs → pb'.yWs = pb0.yWs → pb'.lpWs = pb0.lpWs → pb'.lnWs = pb0.lnWs →
          pb'.rhoWs = pb0.rhoWs → pb'.loWs = pb0.loWs → pb'.hiWs.length = P0.p →
          (l0c1HasObbt st0.flags = false → pb'.hiWs = pb0.hiWs) →
          ValidatedL0C1Prob ps pb' (unifiedProbWithHi P0 hi' hbox') →
          ObbtBoxRefines P0 lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat (decodePool P0.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
            tol hi' →
          L0C1PtEq st' st0 → L0C1BufsWf P0.n P0.p st0.poolM.toNat st0.maxDepth.toNat sb' →
          L0C1PsdPtEq psd' psd0 →
          (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧
            PsdActiveInv P0 psd' psdb' oldSp) →
          (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
            L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
          evBV.toNat + 1 ≤ st0.nEvents.toNat →
          evBV.toNat + 1 ≤ st'.curPos.toNat → st'.curPos.toNat ≤ clenW.toNat →
          st'.leavesChecked.toNat + st'.tileCnt.toNat ≤ evBV.toNat + 1 →
          st'.poolLen.toNat ≤ st0.poolM.toNat → st'.sp.toNat ≤ st0.maxDepth.toNat →
          ColNormCacheOk P0 pb' sb'.colNormHiWs sb'.colNormOkBs →
          PoolWordsFinite P0.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
          (l0c1HasShardDefer st0.flags = true →
            ∀ dn ∈ l0c1ExtractDefersAux P0.n P0.p certWs (st0.nEvents.toNat - (evBV.toNat + 1))
              st'.curPos.toNat, dn ∈ l0c1DeferredNodes P0.n P0.p certWs) →
          TileBufMatches P0.n P0.p st0.stride.toNat sb' st'.tileCnt.toNat tl' →
          L0C1PoolInv (unifiedProbWithHi P0 hi' hbox') lam0 st0.flags st0.cardK.toNat
            (f64ValRat st0.deltaMin) compId st0.poolM.toNat
            (decodePool P0.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
            (decodeL0C1Stack P0.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
            tl' (l0c1FrontierExtra P0.n P0.p certWs) →
          (b = true →
            st'.tileCnt = 0#64 ∧ 0 < st'.sp.toNat ∧
            CachedDualBound (unifiedProbWithHi P0 hi' hbox') lam0
              (decodeL0C1Node P0.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                (st'.sp.toNat - 1)) (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
          J (b, ()) m' := by
        intro b oldSp hi' hbox' pb' st' sb' psd' psdb' tl' m'
          hx' hy' hlp' hln' hrho' hlo' hhiL' hnoOb' hVal' hRef' hPt' hWf' hPsdPt' hPsdInv' hm'
          h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        apply hJ (b, ()) m'
        fsplit_wp (replay_pop_scope_wp (X := X) hevLt hev1 hPsdPt' hPsdInv' hm'
          fun psd'' m'' hDec hPsdPt'' hPsdInv'' hm'' =>
            ihev (b, evBV + 1#64, ()) m'' hDec
              ⟨hi', hbox', pb', st', sb', psd'', psdb', tl',
                hx', hy', hlp', hln', hrho', hlo', hhiL', hnoOb', hVal', hRef',
                hPt', hWf', hPsdPt'', hPsdInv'', hm'',
                hev1 ▸ h4, hev1 ▸ h5, h6, hev1 ▸ h7, h8, h9, h10, h11, hev1 ▸ h12, h13, h14, h15⟩)
      have hJevSame : ∀ (b : Bool) m', ReplayEvInvSame probPtr stPtr ps pbE PEff lam0 compId certWs
          st0 clenW tol RpsdE stE.poolLen sbE.poolPHiWs sbE.poolBetaWs b (evBV.toNat + 1) m' →
          J (b, ()) m' := by
        intro b m' ⟨st', sb', tl', h1, h2, h3, ⟨hplS, hPhiS, hBetaS⟩, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15⟩
        exact hJevPop b stE.sp.toNat hiE hboxE pbE st' sb' psdE psdbE tl' m'
          hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
          hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hVal
          (by rw [hplS, hPhiS, hBetaS]; exact hRefE)
          h1 h2 hPsdPtE hPsdInvE (by dsimp only [RpsdE] at h3; fperm h3)
          h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      have hJevMono : ∀ (b : Bool) m', ReplayEvInvMono probPtr stPtr ps pbE PEff lam0 compId certWs
          st0 clenW tol RpsdE (decodePool P0.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
          b (evBV.toNat + 1) m' → J (b, ()) m' := by
        intro b m' ⟨st', sb', tl', h1, h2, h3, hMono, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15⟩
        exact hJevPop b stE.sp.toNat hiE hboxE pbE st' sb' psdE psdbE tl' m'
          hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
          hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hVal
          (obbtBoxRefines_pool_mono hRefE hMono)
          h1 h2 hPsdPtE hPsdInvE (by dsimp only [RpsdE] at h3; fperm h3)
          h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      clear hJ
      refine wp_with_mem fun mCur hmCur => ?_
      have hmE1 : (L0C1ProbMem probPtr ps pbE ⋆ L0C1StateMem stPtr stE1 sbE ⋆ RpsdE) mCur :=
        replay_packSt stE sbE stE.cert.err_code stE.sp stE.tileCnt (stE.curPos + 1#64)
          sbE.stackAssignBs sbE.stackMmWs mCur (by rw [hmCur]; fperm!)
      have hTag15 : ∀ (J15 : Cont [.bool]), certWs[stE.curPos.toNat]'hcurLt = 15#64 →
          (∀ m', J (false, ()) m' → J15 (false, ()) m') →
          wp Γ Q X (replayTag15Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr (J15, ())) mCur :=
        fun J15 hT15 hTo => replay_tag15_wp hStepObbt hRoP hPbEq hVal hRefE hObbtHyp hlam0L
          hcompL hclenEq hclen58 htolNN hStrEq hKLe hM1 hMM hmd1 hmdLe hCs hValid hlam0Fin
          hPtE hWfE hevLt hevCur hcurLt hcur1 (hTagEq.trans hT15) hlcTc hplE hspE hCnE
          hPoolFinE hDeferSub hTileME hInvE hmE1
          (fun m' ⟨hi', hbox', pb', st', sb', tl', hx', hy', hlp', hln', hrho', hlo', hhiL',
            hnoOb', hVal', hRef', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
            h14, h15⟩ =>
            hTo m' (hJevPop false stE.sp.toNat hi' hbox' pb' st' sb' psdE psdbE tl' m'
              hx' hy' hlp' hln' hrho' hlo' hhiL' hnoOb' hVal' hRef' h1 h2 hPsdPtE hPsdInvE
              (by dsimp only [RpsdE] at h3; fperm h3)
              h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15))
          (fun pb' st' sb' m' h1 hx hy hlp hln hrho hlo hhi hno h2 h3 =>
            hQFail pb' st' sb' psdE psdbE m' h1 hx hy hlp hln hrho hlo hhi hno h2
              hPsdPtE (fun hne => (hPsdInvE hne).1)
              (by dsimp only [RpsdE] at h3; fperm h3))
      have hTags18 : ∀ (tagBV : BitVec 64) (J15 : Cont [.bool]),
          (∀ (b : Bool) m', J (b, ()) m' → J15 (b, ()) m') →
          wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit
            psdPtr tagBV (J15, ())) mCur :=
        fun _ J15 hTo => replay_tags18to21_wp hCheckTile hEvalCj hApplyScr hStepNodePsd
          hPsdFillCj hFinishPrune hRo hDualRo hCertRo hVal hPp hpM hlam0L hcompL hclenEq
          hclen58 htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hValid hlam0Fin hPsdFlagHyp
          hPsdPtE (fun hne => ⟨(hMCapCases hne).1, (hMCapCases hne).2, (hPsdInvE hne).1,
            psdActiveInv_withHi (hPsdInvE hne).2⟩)
          hPtE hWfE hevLt hevCur hcurLt hcur1 hlcTc hplE hspE hCnE hPoolFinE hTileME hInvE
          (by dsimp only [RpsdE] at hmE1; fperm hmE1)
          (fun b st' sb' psd' psdb' m' h1 h2 hplS hPhiS hBetaS hPsdPt' hPsdInv' hm'
            h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
            hTo b m' (hJevPop b st'.sp.toNat hiE hboxE pbE st' sb' psd' psdb' [] m'
              hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1 hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1
              hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2 hVal
              (by rw [hplS, hPhiS, hBetaS]; exact hRefE)
              h1 h2 hPsdPt' hPsdInv' hm' h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15))
          (fun st' sb' psd' psdb' m' h1 h2 hPsdPt' hpsdbWf' hm' =>
            hQFail pbE st' sb' psd' psdb' m' h1 hPbEq.1 hPbEq.2.1 hPbEq.2.2.1 hPbEq.2.2.2.1
              hPbEq.2.2.2.2.1 hPbEq.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.1 hPbEq.2.2.2.2.2.2.2
              h2 hPsdPt' hpsdbWf' hm')
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcurLtW : stE.curPos.toNat < clenW.toNat := by rw [hclenEq]; exact hcurLt
            have hTag1 : certWs.getD stE.curPos.toNat 0#64 = 1#64 :=
              hTagEq.trans (by assumption)
            fsplit_wp (replay_tag1_wp hSparse hPoolIns hCheckTile hRoP hDualRoP hVal hPp hpM
              hlam0L hcompL hclenEq hclen58 htolF htolNN hStrEq hKLe hM1 hMM hCs hMinEff
              hValid hlam0Fin hLam0Ok hPtE hWfE hevLt hevCur hlcTc hplE hspE hCnE
              hPoolFinE hDeferSub hTileME hInvE hcurLtW hcur1 hTag1 hmE1 hJevMono hQEff)
        · ftactic =>
            fsplit_wp (replay_tags2to14_wp hCheckTile hScreen hMulticut hBranch hSos1 hInfCol
              hBufLeaf hDefer hRoP hDualRoP hStepRoP hCertRoP hVal hPp hpM hlam0L hcompL hclenEq
              hclenHdr hclen58 hFlagsEq htolEq htolF htolNN hStrEq hKLe hM1 hMM hmdLe hCs hMinEff
              hValid hlam0Fin hPtE hWfE hevLt hevCur hcurLt hcur1 hTagEq hlcTc hplE hspE hCnE
              hPoolFinE hDeferSub hTileME hInvE hLastScr hmE1 hJevSame
              (hTag15) (hTags18 _) hQEff)

public theorem l0c1_replay_stream_wp (Γ : Env)
    (hSparse : Γ.Has "l0c1_sparse_primal_upper" l0c1SparsePrimalUpperSpec)
    (hPoolIns : Γ.Has "l0c1_pool_insert" l0c1PoolInsertSpec)
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    (hScreen : Γ.Has "l0c1_screen_top" l0c1ScreenTopSpec)
    (hMulticut : Γ.Has "l0c1_step_multicut" l0c1StepMulticutSpec)
    (hBranch : Γ.Has "l0c1_step_branch" l0c1StepBranchSpec)
    (hSos1 : Γ.Has "l0c1_step_sos1" l0c1StepSos1Spec)
    (hInfCol : Γ.Has "l0c1_step_infeas_collapse" l0c1StepInfeasCollapseSpec)
    (hBufLeaf : Γ.Has "l0c1_step_buffer_leaf" l0c1StepBufferLeafSpec)
    (hStepObbt : Γ.Has "l0c1_step_obbt" l0c1StepObbtSpec)
    (hInitRoot : Γ.Has "l0c1_init_root_node" l0c1InitRootNodeSpec)
    (hDefer : Γ.Has "l0c1_step_frontier_defer" l0c1StepFrontierDeferSpec)
    (hStepNodePsd : Γ.Has "l0c1_step_node_psd" l0c1StepNodePsdSpec)
    (hPsdFillCj : Γ.Has "l0c1_psd_fill_cj" l0c1PsdFillCjSpec)
    (hFinishPrune : Γ.Has "l0c1_psd_finish_prune" l0c1PsdFinishPruneSpec) :
    ∀ xs m Q X, l0c1ReplayStreamSpec xs m Q X →
      Func.wp Γ l0c1_replay_stream_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, psd0, psdb0, R, hm, hRo, hVal, hlam0L, hcompL,
     hclenEq, hclenHdr, hclen58, hFlagsEq, hNeEq, hcurHdr, hcurLe, htolF, htolNN, hsbWf, hStrEq,
     hKLe, hM1, hMM, hmd1, hmdLe, hpl0, hlc0, hCs, hCn0, hObbtHyp, hPsdHyp, hMinEff,
     ⟨hValid, hlam0Fin⟩, hQ⟩
  unfold Func.wp l0c1_replay_stream_body
  let psdPtr := l0c1PsdPtr P.p st0.flags st0.pTmpBeta
  let Rpsd0 : Mem 64 → Prop := L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let tolBit := certWs.getD 2 0#64; let tol : Rat := f64ValRat tolBit
  have hPp := hVal.hp; have hpM := hVal.hpM; have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hPsdPtSelf : L0C1PsdPtEq psd0 psd0 := l0c1PsdPtEq_refl psd0
  have hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R := certRo_to_dualRo hRo
  have hStepRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R := certRo_to_stepRo hRo
  have hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR := fun mR h => (hRo mR h).2.2
  have hHasPsdOfNe : psdPtr ≠ 0#64 → l0c1HasNodePsd st0.flags = true := fun hne => by
    dsimp only [psdPtr] at hne; unfold l0c1PsdPtr at hne
    by_cases h : l0c1HasNodePsd st0.flags = true
    · exact h
    · simp [h] at hne
  have hLam0Ok : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
    0 ≤ f64ValRat (lam0Ws.getD j.val 0#64) :=
    fun j => ⟨hlam0Fin j, (hValid.2.2.2.1 j).2.2⟩
  have hRoP0 : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs Rpsd0 :=
    fun mR hmR => certRo_lift (P := L0C1PsdOptMem psdPtr psd0 psdb0) hmR hRo
  have hRoInit := certRo_lift (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)
    (by dsimp only [Rpsd0, psdPtr]; fperm hm) hRoP0
  obtain ⟨_, _, ⟨Rw0, hRw0⟩⟩ := hRoInit
  have h2lt : 2 < certWs.length := Nat.lt_of_lt_of_le (d_true rfl : 2 < l0c1HdrWords) hclenHdr
  have hmHdrU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
      cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
      cell64 (stPtr + 272#64) st0.leavesChecked ⋆ cell64 (stPtr + 304#64) st0.minDLo ⋆
      cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
        array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆
        array64 stPtr [st0.cert.certified, st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi] ⋆
        array64 (stPtr + 40#64) [st0.cert.tmp_lo, st0.cert.tmp_hi] ⋆
        array64 (stPtr + 64#64) [st0.pPoolBeta, st0.pWork2n, st0.pColNormHi, st0.pColNormOk,
          st0.pStackAssign, st0.pStackMm, st0.pTileAssign, st0.pTileTheta, st0.pTileF64,
          st0.pTileU64, st0.pTileClG, st0.pTileMpMax, st0.pTileMpCnt, st0.pCjBuf] ⋆
        array64 (stPtr + 192#64) [st0.cardK, st0.poolM, st0.maxDepth, st0.nComps, st0.nEvents,
          st0.stride] ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
        array64 (stPtr + 280#64) [st0.deltaMin, st0.nCoeffHi, st0.etaN] ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
        array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
        array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
        array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
        L0C1PsdOptMem psdPtr psd0 psdb0 ⋆ R)) mem := by
    have hm0 := hm
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm0
    rw [l0c1StMem_split_repExit] at hm0; unfold repExitCells repExitShield at hm0
    unfold Shield at hm0 ⊢
    have hSplit14 : array64 (stPtr + 64#64)
        [st0.pPoolBeta, st0.pWork2n, st0.pColNormHi, st0.pColNormOk,
         st0.pStackAssign, st0.pStackMm, st0.pTileAssign, st0.pTileTheta, st0.pTileF64,
         st0.pTileU64, st0.pTileClG, st0.pTileMpMax, st0.pTileMpCnt, st0.pCjBuf, st0.pTmpBeta] =
        (array64 (stPtr + 64#64) [st0.pPoolBeta, st0.pWork2n, st0.pColNormHi, st0.pColNormOk,
          st0.pStackAssign, st0.pStackMm, st0.pTileAssign, st0.pTileTheta, st0.pTileF64,
          st0.pTileU64, st0.pTileClG, st0.pTileMpMax, st0.pTileMpCnt, st0.pCjBuf] ⋆
         cell64 (stPtr + 176#64) st0.pTmpBeta) := by
      have happ := array64_append (stPtr + 64#64)
        [st0.pPoolBeta, st0.pWork2n, st0.pColNormHi, st0.pColNormOk,
         st0.pStackAssign, st0.pStackMm, st0.pTileAssign, st0.pTileTheta, st0.pTileF64,
         st0.pTileU64, st0.pTileClG, st0.pTileMpMax, st0.pTileMpCnt, st0.pCjBuf]
        [st0.pTmpBeta]
      dsimp only [List.append_eq, List.append, List.length] at happ
      have hOff : (stPtr + 64#64) + BitVec.ofNat 64 (8 * 14) = stPtr + 176#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [hOff] at happ
      exact happ.trans (by
        change (_ ⋆ (cell64 (stPtr + 176#64) st0.pTmpBeta ⋆ emp)) = _; rw [sep_emp])
    rw [hSplit14] at hm0; dsimp only [psdPtr]; fperm hm0
  have hCompLt : l0c1HasCompDist st0.flags = true →
      compWs.length = P.p ∧ ∀ j : Fin P.p, (compWs.getD j.val 0#64).toNat < P.p := by
    intro hcd; refine ⟨hcompL hcd, fun j => ?_⟩
    have h1 := hValid.2.2.2.2; simp only [hcd, ↓reduceIte] at h1
    exact Nat.lt_of_lt_of_le (h1.2.2 j) h1.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i64])
        (fun (psdV, ()) => psdV = psdPtr)
        (fun _ (psdV, ()) hPsdVEq => ?_)
        (fun Jp hJp => by
          sym =>
            fsteps
            · tactic =>
                exact (l0c1PsdPtr_no_psd (p := P.p) (flags := st0.flags)
                  (pTmpBeta := st0.pTmpBeta) (by assumption)).symm
            · tactic =>
                exact (l0c1PsdPtr_yes_obbt (flags := st0.flags) (pTmpBeta := st0.pTmpBeta)
                  hPp hpM (by assumption) (by assumption)).symm
            · tactic =>
                change st0.pTmpBeta + (ps.p + 0#64) * 8#64 = psdPtr
                rw [BitVec.add_zero]
                exact (l0c1PsdPtr_no_obbt (flags := st0.flags) (pTmpBeta := st0.pTmpBeta)
                  hPp hpM (by assumption) (by assumption)).symm)
      subst hPsdVEq
      clear hmHdrU hRw0
      refine head_wp_call (vs := (ps.p, compPtr, certWPtr, clenW, stPtr, ())) rfl
        (hInitRoot _ mem _ X
          ⟨P, compWs, certWs, st0, sb0, L0C1ProbMem probPtr ps pb ⋆ Rpsd0,
            by dsimp only [Rpsd0, psdPtr]; fperm hm,
            fun mR hmR => stepRo_lift (P := L0C1ProbMem probPtr ps pb ⋆
              L0C1PsdOptMem psdPtr psd0 psdb0) (by dsimp only [Rpsd0] at hmR; fperm hmR) hStepRo,
            hPp, hVal.hp1, hpM, hCompLt, hclenEq, hclen58, hcurHdr, hcurLe, hsbWf, hStrEq,
            hmd1, hmdLe, hKLe,
            fun okI stI sbI mI hPtI hplI htcI hlcI hmdI hPhiI hBetaI hCnHI hCnOI hWfI hmI
              hPostI => ?_⟩)
      have hmI' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stI sbI ⋆ Rpsd0) mI := by
        fperm hmI
      cases okI
      · sym => fsteps; tactic =>
          exact hQ false pb stI sbI psd0 psdb0 mI hPtI rfl rfl rfl rfl rfl rfl hVal.hhiL
            (fun _ => rfl) hWfI hPsdPtSelf
            (fun hne => ((hPsdHyp (hHasPsdOfNe hne)).2 hne).2.2.1)
            (by dsimp only [Rpsd0] at hmI'; fperm hmI') (fun h => nomatch h)
      obtain ⟨hsp1I, hcurStartI, hcurLeI, hNodeEqI, hNodeWfI⟩ := hPostI rfl
      have hmIU := replay_unpSt stI sbI mI hmI'
      let st1 : BwenL0C1StateStruct := { stI with tileCnt := 0#64 }
      have hPt1 : L0C1PtEq st1 st0 := hPtI
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [.bool, i64])
            (fun (lastScrValid, evBV, ()) mE =>
              ReplayEvInv probPtr stPtr psdPtr ps pb P lam0 compId certWs st0 psd0 clenW tol R
                lastScrValid evBV.toNat mE)
            (fun (_, evBV, ()) _ => st0.nEvents.toNat - evBV.toNat)
            (fun Jev hJev => by
              sym => fsteps; tactic =>
                rename_i mInitLoop hmInitLoop
                have hm1P : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sbI ⋆ Rpsd0)
                    mInitLoop :=
                  replay_packSt stI sbI stI.cert.err_code stI.sp 0#64 stI.curPos sbI.stackAssignBs
                    sbI.stackMmWs mInitLoop (by fperm hmInitLoop)
                refine ⟨P.hi, P.hbox, pb, st1, sbI, psd0, psdb0, [], rfl, rfl, rfl, rfl, rfl, rfl,
                  hVal.hhiL, fun _ => rfl, hVal, obbtBoxRefines_init hValid, hPt1, hWfI,
                  hPsdPtSelf,
                  fun hne => ⟨((hPsdHyp (hHasPsdOfNe hne)).2 hne).2.2.1,
                    psdActiveInv_mono_sp ((hPsdHyp (hHasPsdOfNe hne)).2 hne).2.2.2 (Nat.zero_le _)⟩,
                  by dsimp only [Rpsd0] at hm1P; fperm hm1P,
                  Nat.zero_le _, Nat.zero_le _, hcurLeI, by dsimp only [st1]; rw [hlcI, hlc0]; simp,
                  by dsimp only [st1]; rw [hplI, hpl0]; simp,
                  by dsimp only [st1]; rw [hsp1I]; exact hmd1,
                  by rw [hCnHI, hCnOI]; exact hCn0,
                  fun a ha => by dsimp only [st1] at ha; rw [hplI, hpl0] at ha; simp at ha,
                  fun hdf => extractDefers_init_sub hFlagsEq hNeEq hcurStartI hdf,
                  tileBufMatches_nil sbI, ?_, fun h => nomatch h⟩
                have hSt1 : decodeL0C1Stack P.p st0.stride.toNat sbI.stackAssignBs sbI.stackMmWs
                    st1.sp.toNat = [l0c1InitNode P.p st0.flags certWs] := by
                  dsimp only [st1]; rw [hsp1I, show (1#64 : BitVec 64).toNat = 1 from rfl]
                  change [decodeL0C1Node P.p st0.stride.toNat sbI.stackAssignBs sbI.stackMmWs 0] = _
                  congr 1
                dsimp only [st1]; rw [hplI, hpl0, hSt1]
                have h0Pool : L0C1PoolInv (unifiedProbWithHi P P.hi P.hbox) lam0 st0.flags
                    st0.cardK.toNat (f64ValRat st0.deltaMin) compId st0.poolM.toNat
                    TopMPool.empty tol [l0c1InitNode P.p st0.flags certWs] []
                    (l0c1FrontierExtra P.n P.p certWs) :=
                  l0c1_poolInv_init_node hNodeWfI fun β => by
                    by_cases hCons : L0C1NodeConsistent (l0c1InitNode P.p st0.flags certWs) β
                    · exact Or.inl hCons
                    · right; left
                      by_cases hsi : l0c1HasShardInit st0.flags = true
                      · exact ⟨by rwa [← hFlagsEq], by rwa [← hFlagsEq]⟩
                      · exfalso
                        have hsiF : l0c1HasShardInit st0.flags = false :=
                          Bool.eq_false_iff.mpr hsi
                        unfold l0c1InitNode at hCons
                        simp only [hsiF, Bool.false_eq_true, ↓reduceIte] at hCons
                        refine hCons ⟨(fun _ h1 => by cases h1), (fun _ h2 => by cases h2),
                          fun g hg => ?_⟩
                        have hz : (((0#64 : BitVec 64) >>> g.val) &&& 1#64) = 0#64 := by
                          apply BitVec.eq_of_toNat_eq; simp
                        dsimp only [l0c1RootNode] at hg; rw [hz] at hg; cases hg
                refine ⟨⟨Nat.zero_le _, fun _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ _ _ h => (by cases h)⟩, h0Pool.2.1, h0Pool.2.2.1, fun β hβ => ?_⟩
                rcases h0Pool.2.2.2 β hβ with ⟨a, ha, _⟩ | hrest
                · cases ha
                · exact Or.inr hrest)
            (fun Jev (lastScrValid, evBV, ()) mE ⟨hiE, hboxE, pbE, stE, sbE, psdE, psdbE, tileE,
              hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiEL, hnoObE, hValE, hRefE,
              hPtE, hWfE, hPsdPtE, hPsdInvE, hmE, hevLe, hevCur, hcurE, hlcTc, hplE, hspE, hCnE,
              hPoolFinE, hDeferSub, hTileME, hInvE, hLastScr⟩ ihev => ?_)
          clear hmIU hmI' hmI hm
          let RpsdE : Mem 64 → Prop := L0C1PsdOptMem psdPtr psdE psdbE ⋆ R
          have hEvPtr : stE.nEvents = st0.nEvents := pt_nEvents hPtE
          have hmEU := replay_unpSt stE sbE mE (by fperm hmE)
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
                stE.sp.toNat) tileE (l0c1FrontierExtra P.n P.p certWs) := by rwa [htolEq]
          have hPbEq : pbE.xWs = pb.xWs ∧ pbE.yWs = pb.yWs ∧ pbE.lpWs = pb.lpWs ∧
              pbE.lnWs = pb.lnWs ∧ pbE.rhoWs = pb.rhoWs ∧ pbE.loWs = pb.loWs ∧
              pbE.hiWs.length = P.p ∧ (l0c1HasObbt st0.flags = false → pbE.hiWs = pb.hiWs) :=
            ⟨hxE, hyE, hlpE, hlnE, hrhoE, hloE, hhiEL, hnoObE⟩
          have hQFail : ∀ (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
              (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs)
              (m' : Mem 64), L0C1PtEq st' st0 →
              pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
              pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
              (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
              L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
              L0C1PsdPtEq psd' psd0 →
              (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
              (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
                L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
              Q (false, ()) m' :=
            fun pb' st' sb' psd' psdb' m' h1 hx hy hlp hln hrho hlo hhi hno h2 h3 h4 h5 =>
              hQ false pb' st' sb' psd' psdb' m' h1 hx hy hlp hln hrho hlo hhi hno h2 h3 h4 h5
                (fun h => nomatch h)
          have hQ' : ReplayPostQ probPtr stPtr ps pbE PEff lam0Ws compWs certWs st0
              (certWs[2]'h2lt) stE.poolLen sbE.poolPHiWs sbE.poolBetaWs RpsdE Q :=
            fun ok st' sb' m' h1 h2 h3 h4 => by
              refine hQ ok pbE st' sb' psdE psdbE m' h1 hxE hyE hlpE hlnE hrhoE hloE hhiEL hnoObE
                h2 hPsdPtE (fun hne => (hPsdInvE hne).1)
                (by dsimp only [RpsdE] at h3; fperm h3) ?_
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
              ReplayEvInv probPtr stPtr psdPtr ps pb P lam0 compId certWs st0 psd0 clenW
                (f64ValRat (certWs[2]'h2lt)) R ys.1 ys.2.1.toNat m' →
              Jev ys m' := fun ys m' h1 h2 =>
            ihev ys m' h1 (by dsimp only [tol]; rw [← htolEq]; exact h2)
          by_cases hevDone : st0.nEvents.toNat ≤ evBV.toNat
          · have hevDoneE : ¬ evBV.toNat < stE.nEvents.toNat := by
              rw [hEvPtr]; exact Nat.not_lt_of_ge hevDone
            sym =>
              fstep; fstep; fstep; fstep
              ftactic =>
                have hDualRoE : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs RpsdE :=
                  fun mR hmR => dualRo_lift (P := L0C1PsdOptMem psdPtr psdE psdbE) hmR hDualRo
                have hExit := replay_exit_wp (X := X) hCheckTile hDualRoE hValE hlam0L hcompL
                  hclenEq hclen58 htolF' htolNN' hStrEq hKLe hM1 hMM hCs hValidE hlam0Fin
                  hPtE hWfE (by dsimp only [RpsdE]; fperm hmE) (Nat.le_trans hlcTc hevCur)
                  hcurE hplE hspE hCnE hPoolFinE hTileME hInvE' hQ'
                fsplit_wp hExit
          · have hevLtE : evBV.toNat < stE.nEvents.toNat := by
              rw [hEvPtr]; exact Nat.lt_of_not_ge hevDone
            sym =>
              fstep; fstep; fstep; fstep
              ftactic =>
                fsplit_wp (replay_body_wp hSparse hPoolIns hCheckTile hEvalCj hApplyScr hScreen
                  hMulticut hBranch hSos1 hInfCol hBufLeaf hStepObbt hDefer
                  hStepNodePsd hPsdFillCj hFinishPrune
                  hRo hDualRo hStepRo hCertRo hPbEq hValE hRefE' hObbtHyp
                  (fun hp => ⟨(hPsdHyp hp).1, fun hne => ⟨((hPsdHyp hp).2 hne).1,
                    ((hPsdHyp hp).2 hne).2.1⟩⟩)
                  (fun hne => ⟨((hPsdHyp (hHasPsdOfNe hne)).2 hne).1,
                    ((hPsdHyp (hHasPsdOfNe hne)).2 hne).2.1⟩)
                  hPsdPtE hPsdInvE
                  hPp hpM hlam0L hcompL hclenEq hclenHdr hclen58 hFlagsEq htolEq htolF' htolNN'
                  hStrEq hKLe hM1 hMM hmd1 hmdLe hCs hMinEff hValidE hlam0Fin hLam0Ok hPtE hWfE
                  hmE hevDone hevLe hevCur hlcTc hplE hspE hCnE hPoolFinE hDeferSub hTileME hInvE'
                  hLastScr ihev' hQFail)
#assert_std3 l0c1_replay_stream_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayStream
