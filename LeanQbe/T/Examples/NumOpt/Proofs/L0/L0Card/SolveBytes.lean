/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.ArenaInit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.SolveBytes`: Byte-Level `bwen_l0_card_solve_bytes` WP Proof (`<= std3`)

Verifies `bwen_l0_card_solve_bytes` against `bwenL0CardSolveBytesSpec` (Extension 1 `M = 1` and
Extension 3 Top-`M` Rashomon diverse pool with optional untrusted Stage-1 warm-pool seed).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Sub-AST Slices for `bwen_l0_card_solve_bytes` -/

private c0_subexpr! solveMidInitHdrSub from bwen_l0_card_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! solveAfterInitHdrSub from solveMidInitHdrSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

private c0_subexpr! solvePostTempParseSub from solveAfterInitHdrSub at
  [to_jnz 3, jnzF]

private c0_subexpr! solveBeforeWorkSub from solvePostTempParseSub at
  [to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr! solveAfterWorkSub from solveBeforeWorkSub at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]

private c0_subexpr! solvePostSlabSub from solveAfterWorkSub at
  [to_group 1, body 0]

private c0_subexpr! solveParse2Sub from solvePostSlabSub at
  [to_group 1]

private c0_subexpr! solvePostValSub from solveParse2Sub at
  [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! solveWarmSub from solvePostValSub at
  [to_group 1]

private c0_subexpr! solvePostWarmSub from solveWarmSub at
  [body 0]

private c0_subexpr! solveEpilogueSub from solvePostWarmSub at
  [to_call "bwen_l0_card_dfs_core", callSkip 1]

/-! ## 2. Bottom-Up WP Lemmas: Epilogue, DFS Call, Warm-Pool Loop -/

private theorem solve_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr poolMBV stPtr hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64} {okD : Bool}
    {stF : BwenL0CardStateStruct} {pHiWs : List (BitVec 64)} {Rfin : Mem 64 → Prop} {mF : Mem 64}
    (hpHiLen : pHiWs.length = poolMBV.toNat)
    (hPlenLe : stF.poolLen.toNat ≤ poolMBV.toNat)
    (hPoolMLe : poolMBV.toNat ≤ l0CardMaxM)
    (hmF : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stF ⋆ array64 stF.pPoolPHi pHiWs ⋆ OpaqueFrame Rfin) mF)
    (hQ : ∀ (bestP worstP : BitVec 64) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, bestP, worstP,
         stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
      (1 ≤ stF.poolLen.toNat →
        bestP = pHiWs.getD 0 0#64 ∧ worstP = pHiWs.getD (stF.poolLen.toNat - 1) 0#64) →
      (array64 workPtr hdrOut ⋆ BwenL0CardStateMem stPtr stF ⋆
        array64 stF.pPoolPHi pHiWs ⋆ OpaqueFrame Rfin) m' →
      Q (rc, ()) m') :
    wp Γ Q X (solveEpilogueSub workPtr poolMBV stPtr okD) mF := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append] at hmF
  have hM64 : poolMBV.toNat ≤ 64 := hPoolMLe
  unfold solveEpilogueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [f64])
        (fun (bestP, ()) => 1 ≤ stF.poolLen.toNat → bestP = pHiWs.getD 0 0#64)
        (fun _ (bestP, ()) hBest => ?_) (fun J hJ => ?_)
      · refine wp_join_same (ts := [f64])
          (fun (worstP, ()) =>
            1 ≤ stF.poolLen.toNat → worstP = pHiWs.getD (stF.poolLen.toNat - 1) 0#64)
          (fun _ (worstP, ()) hWorst => ?_) (fun J2 hJ2 => ?_)
        · cases okD <;> (
            sym =>
              fsteps
              tactic =>
                refine hQ bestP worstP _ (fun h1 => ⟨hBest h1, hWorst h1⟩) ?_
                unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                simp only [List.cons_append, List.nil_append, ↓reduceIte, Bool.false_eq_true]
                framecalc)
        · sym =>
            fsteps_nogrp
            · tactic =>
                intro h1
                exact getElem_eq_getD pHiWs 0#64 (by omega) rfl
            · tactic =>
                intro h1
                have h0 : ¬((0 : BitVec 64).toNat < stF.poolLen.toNat) := by assumption
                simp at h0; omega
      · sym =>
          fsteps_nogrp
          · tactic =>
              intro h1
              exact getElem_eq_getD pHiWs 0#64 (by omega) rfl
          · tactic =>
              intro h1
              have h0 : ¬((0 : BitVec 64).toNat < stF.poolLen.toNat) := by assumption
              simp at h0; omega

private theorem solve_post_warm_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hStM : st0.poolM = poolMBV) (hKLe : st0.cardK.toNat ≤ P.p)
    (hPlenLe : st0.poolLen.toNat ≤ poolMBV.toNat)
    (hWf0 : L0CardBufsWf P.n P.p poolMBV.toNat sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFin0 : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid0 : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) poolMBV.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat))
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆ OpaqueFrame Rrest) m0)
    (hQ : ∀ (okD : Bool) (bestP worstP : BitVec 64)
      (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, bestP, worstP,
         stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
      L0CardBufsWf P.n P.p poolMBV.toNat sbF →
      L0CardPtEq stF st0 →
      stF.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ L0CardStateMem stPtr stF sbF ⋆ OpaqueFrame Rrest) m' →
      (okD = true →
        1 ≤ stF.poolLen.toNat ∧
        f64IsFinite stF.minDLo = true ∧
        f64IsFinite bestP = true ∧
        f64IsFinite worstP = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) poolMBV.toNat
          (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat)
          (f64ValRat tol) []) →
      Q (rc, ()) m') :
    wp Γ Q X (solvePostWarmSub workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr) m0 := by
  unfold solvePostWarmSub
  refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
    (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m0 _ X
      ⟨ps2, pb2, P, lam0, lam0Ws, st0, sb0, poolMBV.toNat,
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest,
        sep_cast hm0 (by ac_rfl), hValP, hL0P, hM1, hMM, by rw [hStM], hKLe, hPlenLe, hWf0,
        hlam0L, hlamVal, htolF, htolNN, hFin0, hValid0,
        fun okD stF sbF mF hWfF hPtF hPlenF hFinF hmF hokD => ?_⟩)
  let Rfin : Mem 64 → Prop :=
    ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 stF.pPoolBeta sbF.poolBetaWs ⋆ array64 stF.pBetaCand sbF.betaCandWs ⋆
      array64 stF.pThetaCand sbF.thetaCandWs ⋆ array64 stF.pRCand sbF.rCandWs ⋆
      array64 stF.pWork2n sbF.w2nWs ⋆ array64 stF.pCjBuf sbF.cjWs ⋆
      array64 stF.pGBuf sbF.gWs ⋆ array (t := i8) stF.pCurAssign sbF.curAssignBs ⋆
      array (t := i8) stF.pStackBuf sbF.stackBs ⋆ OpaqueFrame Rrest
  have hmFEp : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stF ⋆ array64 stF.pPoolPHi sbF.poolPHiWs ⋆
      OpaqueFrame Rfin) mF := by
    unfold L0CardStateMem at hmF
    unfold OpaqueFrame; dsimp only [Rfin]; exact sep_cast hmF (by ac_rfl)
  have hQEp : ∀ (bestP worstP : BitVec 64) (m' : Mem 64),
      (1 ≤ stF.poolLen.toNat →
        bestP = sbF.poolPHiWs.getD 0 0#64 ∧
        worstP = sbF.poolPHiWs.getD (stF.poolLen.toNat - 1) 0#64) →
      (array64 workPtr [if okD then 1#64 else 0#64, stF.minDLo, bestP, worstP,
          stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV] ⋆
        BwenL0CardStateMem stPtr stF ⋆ array64 stF.pPoolPHi sbF.poolPHiWs ⋆
        OpaqueFrame Rfin) m' →
      Q (if okD then 1#64 else 0#64, ()) m' := by
    intro bestP worstP m' hBW hm'
    refine hQ okD bestP worstP stF sbF m' hWfF hPtF hPlenF hFinF ?_ (fun h1 => ?_)
    · unfold OpaqueFrame at hm'; dsimp only [Rfin] at hm'
      unfold L0CardStateMem; exact sep_cast hm' (by ac_rfl)
    · obtain ⟨hLen1, hMinDF, hInv⟩ := hokD h1
      obtain ⟨hB, hW⟩ := hBW hLen1
      exact ⟨hLen1, hMinDF, hB ▸ (hFinF 0 (by omega)).1,
        hW ▸ (hFinF (stF.poolLen.toNat - 1) (by omega)).1, hInv⟩
  have hCallEp := solve_epilogue_wp (Γ := Γ) (Q := Q) (X := X) hWfF.1 hPlenF hMM hmFEp hQEp
  fsplit_wp hCallEp

private theorem solve_warm_rejoin_mem {workPtr lam0Ptr probPtrW stPtr warmBase wi pBV
    hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb}
    {lam0Ws warmBetaWs pHiX pBetaX : List (BitVec 64)}
    {st1 stX : BwenL0CardStateStruct} {sb1 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {mX : Mem 64}
    (hPtX : L0CardPtEq stX st1)
    (hWarmSplit :
      array64 warmBase warmBetaWs =
        (array64 (warmBase + wi * pBV * 8#64) ((warmBetaWs.drop (wi.toNat * P.p)).take P.p) ⋆
          (array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
           array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
             (warmBetaWs.drop (wi.toNat * P.p + P.p)))))
    (hmX :
      (BwenL0CardStateMem stPtr stX ⋆
        array64 st1.pPoolPHi pHiX ⋆ array64 st1.pPoolBeta pBetaX ⋆
        array64 (warmBase + wi * pBV * 8#64) ((warmBetaWs.drop (wi.toNat * P.p)).take P.p) ⋆
        ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        array64 st1.pBetaCand sb1.betaCandWs ⋆ array64 st1.pThetaCand sb1.thetaCandWs ⋆
        array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
        array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
        array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
        array (t := i8) st1.pStackBuf sb1.stackBs ⋆
        OpaqueFrame (array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
          array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
            (warmBetaWs.drop (wi.toNat * P.p + P.p)) ⋆ OpaqueFrame Rrest)) mX) :
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr stX { sb1 with poolPHiWs := pHiX, poolBetaWs := pBetaX } ⋆
      OpaqueFrame ((if true then array64 warmBase warmBetaWs else emp) ⋆
        OpaqueFrame Rrest)) mX := by
  unfold OpaqueFrame at hmX ⊢
  simp only [↓reduceIte]
  rw [hWarmSplit]
  unfold L0CardStateMem
  rw [hPtX.1, hPtX.2.1, hPtX.2.2.1, hPtX.2.2.2.1, hPtX.2.2.2.2.1,
    hPtX.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.2.1,
    hPtX.2.2.2.2.2.2.2.2.1, hPtX.2.2.2.2.2.2.2.2.2.1]
  exact sep_cast hmX (by ac_rfl)

private theorem solve_warm_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr pBV tol flags kBV poolMBV maxNodes warmCntBV lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws warmBetaWs : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpBV : pBV.toNat = P.p)
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hStK : st0.cardK = kBV) (hStM : st0.poolM = poolMBV) (hKLe : kBV.toNat ≤ P.p)
    (hPlen0 : st0.poolLen = 0#64)
    (hWf0 : L0CardBufsWf P.n P.p poolMBV.toNat sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ poolMBV.toNat ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) m0)
    (hQ : ∀ (okD : Bool) (bestP worstP : BitVec 64)
      (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, bestP, worstP,
         stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
      L0CardBufsWf P.n P.p poolMBV.toNat sbF →
      L0CardPtEq stF st0 →
      stF.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ L0CardStateMem stPtr stF sbF ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame Rrest) m' →
      (okD = true →
        1 ≤ stF.poolLen.toNat ∧
        f64IsFinite stF.minDLo = true ∧
        f64IsFinite bestP = true ∧
        f64IsFinite worstP = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) poolMBV.toNat
          (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat)
          (f64ValRat tol) []) →
      Q (rc, ()) m') :
    wp Γ Q X (solveWarmSub cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard
      maxNodes warmCntBV lam0Ptr probPtrW stPtr) m0 := by
  let mode := decodeCardMode flags kBV.toNat
  let warmBase := cfgPtr + 32#64 + pBV * 8#64 + 8#64
  let RwarmTail : Mem 64 → Prop :=
    (if hasWarm then array64 warmBase warmBetaWs else emp) ⋆ OpaqueFrame Rrest
  let PostWarmPred : Mem 64 → Prop := fun m1 =>
    ∃ (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs),
      L0CardBufsWf P.n P.p poolMBV.toNat sb1 ∧ L0CardPtEq st1 st0 ∧
      st1.poolLen.toNat ≤ poolMBV.toNat ∧
      PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 mode poolMBV.toNat
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat) ∧
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ OpaqueFrame RwarmTail) m1
  unfold solveWarmSub
  refine wp_join0 PostWarmPred (fun _ m1 hm1 => ?_) (fun J hJ => ?_)
  · rcases hm1 with ⟨st1, sb1, hWf1, hPt1, hPlen1, hFin1, hValid1, hm1'⟩
    have hCall := solve_post_warm_wp (X := X) (maxNodes := maxNodes)
      hDfs hValP hL0P hM1 hMM (hPt1.2.2.2.2.2.2.2.2.2.2.2.trans hStM)
      (by rw [hPt1.2.2.2.2.2.2.2.2.2.2.1, hStK]; exact hKLe)
      hPlen1 hWf1 hlam0L hlamVal htolF htolNN hFin1
      (by rw [hPt1.2.2.2.2.2.2.2.2.2.2.1, hStK]; exact hValid1) hm1'
      (fun okD bestP worstP stF sbF m' hWfF hPtF hPlenF hFinF hm' hokD =>
        hQ okD bestP worstP stF sbF m' hWfF (l0CardPtEq_trans hPtF hPt1) hPlenF hFinF
          (by unfold OpaqueFrame at hm'; dsimp only [RwarmTail, warmBase] at hm'
              exact sep_cast hm' (by ac_rfl))
          (fun h1 => by have := hokD h1; rwa [hPt1.2.2.2.2.2.2.2.2.2.2.1, hStK] at this))
    fsplit_wp hCall
  · have hInitPost : PostWarmPred m0 := by
      refine ⟨st0, sb0, hWf0, l0CardPtEq_refl st0, by rw [hPlen0]; exact Nat.zero_le _,
        fun a ha => by rw [hPlen0] at ha; simp at ha, ?_, ?_⟩
      · rw [hPlen0]; exact unifiedL0_topm_empty_valid P lam0 mode poolMBV.toNat
      · unfold OpaqueFrame; dsimp only [RwarmTail, warmBase]; exact sep_cast hm0 (by ac_rfl)
    cases hasWarm
    · sym => fsteps_nogrp
    · obtain ⟨hWcntLe, hWbetaLen⟩ := hWarmCfg rfl
      have hWcntMaxP : warmCntBV.toNat ≤ l0CardMaxP := by
        unfold l0CardMaxM at hMM; unfold l0CardMaxP; omega
      have hP1 : 1 ≤ P.p := P.hp.1
      have hPMax : P.p ≤ l0CardMaxP := hL0P.2.2.1
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_mu (ts := [i64])
            (fun (wi, ()) mL => wi.toNat ≤ warmCntBV.toNat ∧ PostWarmPred mL)
            (fun (wi, ()) => warmCntBV.toNat - wi.toNat)
            (fun Jw hJw => ?_) (fun Jw (wi, ()) mL hInv ihW => ?_)
          · sym =>
              fsteps_nogrp
              tactic => exact ⟨Nat.zero_le _, hInitPost⟩
          · rcases hInv with ⟨hwiLe, stC, sbC, hWfC, hPtC, hPlenC, hFinC, hValidC, hmC⟩
            sym =>
              fsteps_nogrp
              · fstep
                ftactic =>
                  have hwiLt : wi.toNat < warmCntBV.toNat := by assumption
                  have hwi1 : (wi + 1).toNat = wi.toNat + 1 :=
                    bv64_add1_toNat wi (by unfold l0CardMaxP at hWcntMaxP; omega)
                  have hJnext : ∀ (mN : Mem 64), PostWarmPred mN → J () mN := by
                    intro mN hmN; apply hJ () mN
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hwi1]; omega
                      · tactic => exact ⟨by rw [hwi1]; omega, hmN⟩
                  clear hJ
                  let wbWs := (warmBetaWs.drop (wi.toNat * P.p)).take P.p
                  have hwbLen : wbWs.length = P.p := row_take_len hWbetaLen hwiLt
                  have hwbLenBV : wbWs.length = pBV.toNat := by omega
                  have hWarmSplit := array64_row_split_eq (base := warmBase) (ws := warmBetaWs)
                    (aBV := wi) (pBV := pBV) hWbetaLen hwiLt hpBV hWcntMaxP hPMax
                  let RwbOut : Mem 64 → Prop :=
                    array64 warmBase (warmBetaWs.take (wi.toNat * P.p)) ⋆
                    array64 (warmBase + BitVec.ofNat 64 (8 * (wi.toNat * P.p + P.p)))
                      (warmBetaWs.drop (wi.toNat * P.p + P.p)) ⋆ OpaqueFrame Rrest
                  let RstTail : Mem 64 → Prop :=
                    array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                    array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
                    array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pThetaCand sbC.thetaCandWs ⋆
                    array64 stC.pRCand sbC.rCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
                    array64 stC.pGBuf sbC.gWs ⋆ array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
                    array (t := i8) stC.pStackBuf sbC.stackBs ⋆ OpaqueFrame RwbOut
                  have hmSplit :
                      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                        array64 (warmBase + wi * pBV * 8#64) wbWs ⋆
                        array64 stC.pWork2n sbC.w2nWs ⋆ BwenCertOutMem stPtr stC.cert ⋆
                        array64 (stPtr + 72#64)
                          [stC.pPoolPHi, stC.pPoolBeta, stC.pBetaCand, stC.pThetaCand, stC.pRCand,
                           stC.pWork2n, stC.pCjBuf, stC.pGBuf, stC.pCurAssign, stC.pStackBuf,
                           stC.cardK, stC.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
                        OpaqueFrame RstTail) mL := by
                    dsimp only [RwarmTail, RstTail, RwbOut, wbWs] at hmC ⊢
                    unfold OpaqueFrame at hmC ⊢
                    simp only [↓reduceIte] at hmC
                    rw [hWarmSplit] at hmC
                    unfold L0CardStateMem at hmC
                    rw [cardStateMem_split_cert stPtr stC] at hmC
                    exact sep_cast hmC (by ac_rfl)
                  clear hmC
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call
                        (vs := (probPtrW, lam0Ptr, warmBase + wi * pBV * 8#64, stC.pWork2n,
                          stPtr, ())) rfl
                        (hPrimal (probPtrW, lam0Ptr, warmBase + wi * pBV * 8#64, stC.pWork2n,
                          stPtr, ()) _ _ X
                          ⟨ps2, pb2, P, lam0, lam0Ws, wbWs, sbC.w2nWs, stC.cert,
                            array64 (stPtr + 72#64)
                              [stC.pPoolPHi, stC.pPoolBeta, stC.pBetaCand, stC.pThetaCand,
                               stC.pRCand, stC.pWork2n, stC.pCjBuf, stC.pGBuf, stC.pCurAssign,
                               stC.pStackBuf, stC.cardK, stC.poolM, stC.poolLen, stC.minDLo,
                               stC.nodesExplored] ⋆ OpaqueFrame RstTail,
                            sep_cast hmSplit (by ac_rfl), hValP, hL0P, hlam0L, hwbLen,
                            hWfC.2.2.2.2.2.1, hlamVal,
                            fun okP w2n' out' m1 hw2nL' hm1 hokP => ?_⟩)
                      let st1 : BwenL0CardStateStruct := { stC with cert := out' }
                      let sb1 : L0CardBufs := { sbC with w2nWs := w2n' }
                      have hWf1 : L0CardBufsWf P.n P.p poolMBV.toNat sb1 :=
                        ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hw2nL',
                         hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1,
                         hWfC.2.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.2⟩
                      have hRejoin1 : ∀ (mX : Mem 64) (stX : BwenL0CardStateStruct)
                          (pHiX pBetaX : List (BitVec 64)),
                          L0CardPtEq stX st1 →
                          pHiX.length = poolMBV.toNat → pBetaX.length = poolMBV.toNat * P.p →
                          stX.poolLen.toNat ≤ poolMBV.toNat →
                          PoolWordsFinite P.p stX.poolLen.toNat pHiX pBetaX →
                          UnifiedTopMPoolValid P lam0 mode poolMBV.toNat
                            (decodePool P.p pHiX pBetaX stX.poolLen.toNat) →
                          (BwenL0CardStateMem stPtr stX ⋆
                            array64 st1.pPoolPHi pHiX ⋆ array64 st1.pPoolBeta pBetaX ⋆
                            array64 (warmBase + wi * pBV * 8#64) wbWs ⋆
                            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                            array64 st1.pBetaCand sb1.betaCandWs ⋆
                            array64 st1.pThetaCand sb1.thetaCandWs ⋆
                            array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
                            array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
                            array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                            array (t := i8) st1.pStackBuf sb1.stackBs ⋆
                            OpaqueFrame RwbOut) mX →
                          PostWarmPred mX := fun mX stX pHiX pBetaX hPtX hpH hpB hPl hF hV hmX =>
                        ⟨stX, { sb1 with poolPHiWs := pHiX, poolBetaWs := pBetaX },
                          ⟨hpH, hpB, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1, hWf1.2.2.2.2.2.1,
                           hWf1.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.1,
                           hWf1.2.2.2.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.2.2.2⟩,
                          l0CardPtEq_trans hPtX hPtC, hPl, hF, hV,
                          solve_warm_rejoin_mem hPtX hWarmSplit hmX⟩
                      have hm1Pack :
                          (BwenL0CardStateMem stPtr st1 ⋆
                            array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                            array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                            array64 (warmBase + wi * pBV * 8#64) wbWs ⋆
                            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                            array64 st1.pBetaCand sb1.betaCandWs ⋆
                            array64 st1.pThetaCand sb1.thetaCandWs ⋆
                            array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
                            array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
                            array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                            array (t := i8) st1.pStackBuf sb1.stackBs ⋆
                            OpaqueFrame RwbOut) m1 := by
                        rw [cardStateMem_split_cert stPtr st1]
                        unfold OpaqueFrame at hm1; dsimp only [RstTail] at hm1
                        dsimp only [st1, sb1]; exact sep_cast hm1 (by ac_rfl)
                      have hPost1 : PostWarmPred m1 :=
                        hRejoin1 m1 st1 sb1.poolPHiWs sb1.poolBetaWs (l0CardPtEq_refl st1)
                          hWf1.1 hWf1.2.1 hPlenC hFinC hValidC hm1Pack
                      cases okP
                      · sym =>
                          fsteps_nogrp
                          tactic => exact hPost1
                      · obtain ⟨hPHiF, hWbFin, hBox, hObj⟩ := hokP rfl
                        let β : RVec P.p := fun j => f64ValRat (wbWs.getD j.val 0#64)
                        let Rsupp : Mem 64 → Prop :=
                          BwenL0CardStateMem stPtr st1 ⋆
                            array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                            array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                            array64 st1.pBetaCand sb1.betaCandWs ⋆
                            array64 st1.pThetaCand sb1.thetaCandWs ⋆
                            array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
                            array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
                            array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                            array (t := i8) st1.pStackBuf sb1.stackBs ⋆ OpaqueFrame RwbOut
                        have hm1Supp : (array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64 +
                            wi * pBV * 8#64) wbWs ⋆ OpaqueFrame Rsupp) m1 := by
                          unfold OpaqueFrame; dsimp only [Rsupp, warmBase] at hm1Pack ⊢
                          exact sep_cast hm1Pack (by ac_rfl)
                        clear hm1 hm1Pack
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_loop_inv_same (ts := [i64, i64])
                              (fun (supp, j, ()) =>
                                j.toNat ≤ P.p ∧ supp.toNat ≤ j.toNat ∧
                                supp.toNat = finCount (fun k : Fin P.p =>
                                  (decide (k.val < j.toNat)) &&
                                    (if β k = 0 then false else true)))
                              (fun (_, j, ()) => P.p - j.toNat)
                              (fun Js hJs => ?_) (fun Js (supp, j, ()) hInvS ihS => ?_)
                            · sym =>
                                fsteps_nogrp
                                tactic =>
                                  exact ⟨Nat.zero_le _, Nat.le_refl _,
                                    (finCount_range_zero _).symm⟩
                            · rcases hInvS with ⟨hjLe, hsuppLe, hsuppEq⟩
                              sym =>
                                fsteps_nogrp
                                · fstep
                                  ftactic =>
                                    have hjLt : j.toNat < P.p := by omega
                                    have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                      bv64_add1_toNat j (by unfold l0CardMaxP at hPMax; omega)
                                    have hJinc : ∀ supp' : BitVec 64,
                                        supp'.toNat ≤ j.toNat + 1 →
                                        supp'.toNat = finCount (fun k : Fin P.p =>
                                          (decide (k.val < j.toNat + 1)) &&
                                            (if β k = 0 then false else true)) →
                                        J (supp', ()) m1 := by
                                      intro supp' hle' heq'; apply hJ (supp', ()) m1
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1]; omega
                                        · tactic =>
                                            exact ⟨by rw [hj1]; omega, by rw [hj1]; exact hle',
                                              by rw [hj1]; exact heq'⟩
                                    clear hJ
                                    have hwbE : wbWs[j.toNat]'(by omega) =
                                        wbWs.getD j.toNat 0#64 :=
                                      getElem_eq_getD wbWs 0#64 (by omega) rfl
                                    have hbf : f64IsFinite (wbWs[j.toNat]'(by omega)) = true := by
                                      rw [hwbE]; exact hWbFin ⟨j.toNat, hjLt⟩
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have hs1 : (supp + 1).toNat = supp.toNat + 1 :=
                                            bv64_add1_toNat supp
                                              (by unfold l0CardMaxP at hPMax; omega)
                                          omega
                                      · tactic =>
                                          have hne : fcmpLeaf .ne .d
                                              (wbWs[j.toNat]'(by omega)) 0#64 = true := by
                                            assumption
                                          have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 := by
                                            dsimp only [β]; rw [← hwbE]
                                            exact (fcmpLeaf_ne_zero_iff hbf).mp hne
                                          have hs1 : (supp + 1).toNat = supp.toNat + 1 :=
                                            bv64_add1_toNat supp
                                              (by unfold l0CardMaxP at hPMax; omega)
                                          rw [hs1, hsuppEq, finCount_range_step _ hjLt]
                                          simp [hnz]
                                      · tactic => omega
                                      · tactic =>
                                          have hne : fcmpLeaf .ne .d
                                              (wbWs[j.toNat]'(by omega)) 0#64 = false := by
                                            assumption
                                          have hz : β ⟨j.toNat, hjLt⟩ = 0 := by
                                            dsimp only [β]; rw [← hwbE]
                                            by_cases h0 : f64ValRat (wbWs[j.toNat]'(by omega)) = 0
                                            · exact h0
                                            · exfalso
                                              have := (fcmpLeaf_ne_zero_iff hbf).mpr h0
                                              rw [this] at hne; cases hne
                                          rw [hsuppEq, finCount_range_step _ hjLt]
                                          simp [hz]
                                · ftactic =>
                                    have hjEq : j.toNat = P.p := by omega
                                    have hSuppFinal : supp.toNat = supportCount β := by
                                      rw [hsuppEq, hjEq]; exact finCount_range_full _
                                    refine wp_join_same (ts := [i32])
                                      (fun (cOk32, ()) => cOk32 ≠ 0#32 → CardFeas mode β)
                                      (fun _ (cOk32, ()) hCardImp => ?_) (fun Jc hJc => ?_)
                                    · sym =>
                                        fsteps_nogrp
                                        fstep
                                        ftactic =>
                                          have hJins : ∀ m2, PostWarmPred m2 → J () m2 := by
                                            intro m2 hm2; apply hJ () m2; exact hJnext m2 hm2
                                          clear hJ
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hCardFeas : CardFeas mode β :=
                                                  hCardImp (by assumption)
                                                let Rins : Mem 64 → Prop :=
                                                  ProbMem probPtrW ps2 pb2 ⋆
                                                    array64 lam0Ptr lam0Ws ⋆
                                                    array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5,
                                                      hw6, hw7] ⋆
                                                    array64 st1.pBetaCand sb1.betaCandWs ⋆
                                                    array64 st1.pThetaCand sb1.thetaCandWs ⋆
                                                    array64 st1.pRCand sb1.rCandWs ⋆
                                                    array64 st1.pWork2n sb1.w2nWs ⋆
                                                    array64 st1.pCjBuf sb1.cjWs ⋆
                                                    array64 st1.pGBuf sb1.gWs ⋆
                                                    array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                                                    array (t := i8) st1.pStackBuf sb1.stackBs ⋆
                                                    OpaqueFrame RwbOut
                                                have hm1Ins :
                                                    (array64 stPtr st1.toWords ⋆
                                                      array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                                                      array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                                                      array64 (warmBase + wi * pBV * 8#64) wbWs ⋆
                                                      OpaqueFrame Rins) m1 := by
                                                  dsimp only [Rsupp, Rins, warmBase] at hm1Supp ⊢
                                                  unfold OpaqueFrame at hm1Supp ⊢
                                                  unfold BwenL0CardStateMem at hm1Supp
                                                  exact sep_cast hm1Supp (by ac_rfl)
                                                unfold BwenL0CardStateStruct.toWords
                                                  BwenCertOutStruct.toWords at hm1Ins
                                                simp only [List.cons_append, List.nil_append]
                                                  at hm1Ins
                                                clear hm1Supp
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine head_wp_call
                                                      (vs := (stPtr, warmBase + wi * pBV * 8#64,
                                                        out'.P_hi, pBV, poolMBV, ())) rfl
                                                      (hPoolIns (stPtr,
                                                          warmBase + wi * pBV * 8#64, out'.P_hi,
                                                          pBV, poolMBV, ()) m1 _ X
                                                        ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs, wbWs,
                                                          OpaqueFrame Rins,
                                                          by unfold BwenL0CardStateMem
                                                               BwenL0CardStateStruct.toWords
                                                               BwenCertOutStruct.toWords
                                                             simp only [List.cons_append,
                                                               List.nil_append]
                                                             exact hm1Ins,
                                                          by omega, by omega, hM1, hMM, hPlenC,
                                                          hWf1.1, by rw [hpBV]; exact hWf1.2.1,
                                                          by rw [hpBV]; exact hwbLen,
                                                          by rw [hpBV]; exact hFinC, hPHiF,
                                                          fun j => hWbFin ⟨j.val, by omega⟩,
                                                          fun retLen pHi' pBeta' m2 hpHi' hpBeta'
                                                            _ hRetLe hFin' hm2 hPoolCase => ?_⟩)
                                                    have hpBeta'' :
                                                        pBeta'.length = poolMBV.toNat * P.p := by
                                                      rwa [hpBV] at hpBeta'
                                                    have hFin'' :
                                                        PoolWordsFinite P.p retLen.toNat pHi'
                                                          pBeta' := by
                                                      rwa [hpBV] at hFin'
                                                    have hValid' :=
                                                      pool_valid_of_insert_case hpBV hValidC hBox
                                                        hCardFeas hObj hPoolCase
                                                    sym =>
                                                      fsteps_nogrp
                                                      tactic =>
                                                        refine hRejoin1 m2
                                                          { st1 with poolLen := retLen } pHi' pBeta'
                                                          (l0CardPtEq_refl st1) hpHi' hpBeta''
                                                          hRetLe hFin'' hValid' ?_
                                                        unfold OpaqueFrame at hm2
                                                        dsimp only [Rins] at hm2
                                                        exact sep_cast hm2 (by ac_rfl)
                                            · tactic => exact hPost1
                                    · cases exactCard
                                      · sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            intro hne
                                            have hle : supp.toNat ≤ kBV.toNat := by
                                              cases hule : supp.ule kBV
                                              · rw [hule] at hne; exact absurd rfl hne
                                              · simpa [BitVec.ule] using hule
                                            dsimp only [mode, decodeCardMode]
                                            have hf0 : ((flags &&& 1#64) != 0#64) = false :=
                                              hExactEq.symm
                                            rw [hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
                                            unfold CardFeas; omega
                                      · sym =>
                                          fsteps_nogrp
                                          tactic =>
                                            intro hne
                                            have heq : supp = kBV := by
                                              cases hbe : (supp == kBV)
                                              · rw [hbe] at hne; exact absurd rfl hne
                                              · exact beq_iff_eq.mp hbe
                                            dsimp only [mode, decodeCardMode]
                                            have hf1 : ((flags &&& 1#64) != 0#64) = true :=
                                              hExactEq.symm
                                            rw [hf1]; simp only [↓reduceIte]
                                            unfold CardFeas; rw [← hSuppFinal, heq]
              · tactic => exact ⟨stC, sbC, hWfC, hPtC, hPlenC, hFinC, hValidC, hmC⟩

/-! ## 3. State Init, Second Parse/Validate, Slab Setup, & Entrypoint -/

private theorem solve_post_val_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr pBV tol flags kBV poolMBV maxNodes warmCntBV lam0Ptr
      poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws warmBetaWs pHiW pBetaW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {Rrest : Mem 64 → Prop} {m2 : Mem 64}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpBV : pBV.toNat = P.p)
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM) (hKLe : kBV.toNat ≤ P.p)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ poolMBV.toNat ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hpHiL : pHiW.length = poolMBV.toNat) (hpBetaL : pBetaW.length = poolMBV.toNat * P.p)
    (hw2L : w2nW.length = 2 * P.n) (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n)
    (hrcL : rcW.length = P.n) (hcjL : cjW.length = P.p) (hgL : gW.length = P.p)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
    (hm2 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
        sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
      array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
      array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) m2)
    (hQ : ∀ (okD : Bool) (bestP worstP : BitVec 64)
      (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let rc : BitVec 64 := if okD then 1#64 else 0#64
      let hdrOut : List (BitVec 64) :=
        [rc, stF.minDLo, bestP, worstP,
         stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
      L0CardBufsWf P.n P.p poolMBV.toNat sbF →
      stF.pPoolPHi = poolPHiPtr ∧ stF.pPoolBeta = poolBetaPtr ∧
      stF.pBetaCand = bCandPtr ∧ stF.pThetaCand = tCandPtr ∧
      stF.pRCand = rCandPtr ∧ stF.pWork2n = w2nPtr ∧
      stF.pCjBuf = cjPtr ∧ stF.pGBuf = gPtr ∧
      stF.pCurAssign = curAssignPtr ∧ stF.pStackBuf = stackBufPtr →
      stF.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ BwenL0CardStateMem stPtr stF ⋆
        array64 poolPHiPtr sbF.poolPHiWs ⋆ array64 poolBetaPtr sbF.poolBetaWs ⋆
        array64 bCandPtr sbF.betaCandWs ⋆ array64 tCandPtr sbF.thetaCandWs ⋆
        array64 rCandPtr sbF.rCandWs ⋆ array64 w2nPtr sbF.w2nWs ⋆
        array64 cjPtr sbF.cjWs ⋆ array64 gPtr sbF.gWs ⋆
        array (t := i8) curAssignPtr sbF.curAssignBs ⋆
        array (t := i8) stackBufPtr sbF.stackBs ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame Rrest) m' →
      (okD = true →
        1 ≤ stF.poolLen.toNat ∧
        f64IsFinite stF.minDLo = true ∧
        f64IsFinite bestP = true ∧
        f64IsFinite worstP = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) poolMBV.toNat
          (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat)
          (f64ValRat tol) []) →
      Q (rc, ()) m') :
    wp Γ Q X (solvePostValSub cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm exactCard
      maxNodes warmCntBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr
      rCandPtr cjPtr gPtr curAssignPtr stackBufPtr) m2 := by
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := poolPHiPtr, pPoolBeta := poolBetaPtr, pBetaCand := bCandPtr,
      pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
      pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
      cardK := kBV, poolM := poolMBV, poolLen := 0#64, minDLo := ivPInfBits,
      nodesExplored := 0#64 }
  let sbInit : L0CardBufs :=
    { poolPHiWs := pHiW, poolBetaWs := pBetaW, betaCandWs := bcW, thetaCandWs := tcW,
      rCandWs := rcW, w2nWs := w2nW, cjWs := cjW, gWs := gW,
      curAssignBs := curB, stackBs := stkB }
  let Rst : Mem 64 → Prop :=
    ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
      array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
      array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest
  have hm2St : (array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
      sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      OpaqueFrame Rst) m2 := by
    unfold OpaqueFrame; dsimp only [Rst]; exact sep_cast hm2 (by ac_rfl)
  clear hm2
  unfold solvePostValSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_with_mem (P := ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          L0CardStateMem stPtr stInit sbInit ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame Rrest) ?_ (fun mInit hmInit => ?_)
      · suffices h1 : (BwenL0CardStateMem stPtr stInit ⋆ OpaqueFrame Rst) _ by
          unfold OpaqueFrame at h1; dsimp only [Rst] at h1
          unfold L0CardStateMem; dsimp only [stInit, sbInit]
          exact sep_cast h1 (by ac_rfl)
        unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
        simp only [List.cons_append, List.nil_append]
        dsimp only [stInit, ivNInfBits, ivPInfBits]; framecalc
      · have hCall := solve_warm_wp (X := X) (maxNodes := maxNodes) (warmCntBV := warmCntBV)
          hPrimal hPoolIns hDfs hpBV hExactEq hValP hL0P hM1 hMM rfl rfl hKLe rfl
          ⟨hpHiL, hpBetaL, hbcL, htcL, hrcL, hw2L, hcjL, hgL, hcurL, hstkL⟩
          hlam0L hlamVal htolF htolNN hWarmCfg hmInit
          (fun okD bestP worstP stF sbF m' hWfF hPtF hPlenF hFinF hm' hokD =>
            hQ okD bestP worstP stF sbF m' hWfF
              ⟨hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1, hPtF.2.2.2.2.2.1,
               hPtF.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.2.1,
               hPtF.2.2.2.2.2.2.2.2.2.1⟩
              hPlenF hFinF
              (by unfold L0CardStateMem at hm'
                  rw [hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1,
                    hPtF.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.1,
                    hPtF.2.2.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.2.2.1] at hm'
                  dsimp only [stInit] at hm'
                  exact sep_cast hm' (by ac_rfl))
              hokD)
        fsplit_wp hCall

private theorem solve_parse2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr pBV tol flags kBV poolMBV maxNodes warmCntBV lam0Ptr
      poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {hasWarm exactCard : Bool}
    {n p : Nat} {pBs : List UInt8}
    {pws1 lam0Ws warmBetaWs pHiW pBetaW probW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {RcfgTail : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hpBV : pBV.toNat = p)
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM) (hKLe : kBV.toNat ≤ p)
    (hlam0L : lam0Ws.length = p) (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ poolMBV.toNat ∧ warmBetaWs.length = warmCntBV.toNat * p)
    (hpHiL : pHiW.length = poolMBV.toNat) (hpBetaL : pBetaW.length = poolMBV.toNat * p)
    (hpL : probW.length = 13) (hw2L : w2nW.length = 2 * n)
    (hbcL : bcW.length = p) (htcL : tcW.length = n) (hrcL : rcW.length = n)
    (hcjL : cjW.length = p) (hgL : gW.length = p)
    (hcurL : curB.length = bwenAlign8 p) (hstkL : stkB.length = (p + 2) * bwenAlign8 p)
    (hm0 : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
        sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
      array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
      array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame RcfgTail) m0)
    (hQ : ∀ (rc : BitVec 64)
      (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → pHi'.length = poolMBV.toNat → pBeta'.length = poolMBV.toNat * p →
      prob'.length = 13 → st'.length = 24 → w2n'.length = 2 * n →
      bc'.length = p → tc'.length = n → rc'.length = n → cj'.length = p → g'.length = p →
      cur'.length = bwenAlign8 p → stk'.length = (p + 2) * bwenAlign8 p →
      (bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdr' ⋆ array64 poolPHiPtr pHi' ⋆ array64 poolBetaPtr pBeta' ⋆
        array64 probPtrW prob' ⋆ array64 stPtr st' ⋆ array64 w2nPtr w2n' ⋆
        array64 bCandPtr bc' ⋆ array64 tCandPtr tc' ⋆ array64 rCandPtr rc' ⋆
        array64 cjPtr cj' ⋆ array64 gPtr g' ⋆
        array (t := i8) curAssignPtr cur' ⋆ array (t := i8) stackBufPtr stk' ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame RcfgTail) m1 →
      (rc = 1#64 →
        ∃ (pws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p) (poolLen : Nat),
          bytes64 pws = pBs ∧ decodeProbWords pws = some P ∧ L0CardValidProb P lam0 ∧ P.p = p ∧
          (∀ j : Fin P.p,
            f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧
            f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) ∧
          hdr'.getD 0 0#64 = 1#64 ∧
          f64IsFinite (hdr'.getD 1 0#64) = true ∧
          f64IsFinite (hdr'.getD 2 0#64) = true ∧
          f64IsFinite (hdr'.getD 3 0#64) = true ∧
          hdr'.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
          hdr'.getD 7 0#64 = BitVec.ofNat 64 poolMBV.toNat ∧
          1 ≤ poolLen ∧ poolLen ≤ poolMBV.toNat ∧
          PoolWordsFinite P.p poolLen pHi' pBeta' ∧
          UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) poolMBV.toNat
            (decodePool P.p pHi' pBeta' poolLen) (f64ValRat tol) []) →
      Q (rc, ()) m1) :
    wp Γ Q X (solveParse2Sub probPtr plen cfgPtr workPtr pBV tol flags kBV poolMBV hasWarm
      exactCard maxNodes warmCntBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr
      bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let stW : List (BitVec 64) :=
    [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
     sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23]
  let RwarmOpt : Mem 64 → Prop :=
    (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame RcfgTail
  let Rslab : Mem 64 → Prop :=
    array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ array64 stPtr stW ⋆
      array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
      array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
      array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ RwarmOpt
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    unfold OpaqueFrame; dsimp only [Rslab, RwarmOpt, hdrW, stW]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold solveParse2Sub
  sym =>
    fstep
    ftactic =>
      have hJbad : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64),
          prob'.length = 13 →
          (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rslab) m1 → J () m1 := by
        intro prob' m1 hp' hm1
        unfold OpaqueFrame at hm1; dsimp only [Rslab] at hm1
        let Rjb : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 probPtrW prob' ⋆
            array64 stPtr stW ⋆ array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
            array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
            array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
            array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ RwarmOpt
        have hm1Pack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
            OpaqueFrame Rjb) m1 := by
          unfold OpaqueFrame; dsimp only [Rjb, hdrW] at *; exact sep_cast hm1 (by ac_rfl)
        clear hm1
        apply hJ () m1
        sym =>
          fsteps
          tactic =>
            let hdrErr : List (BitVec 64) := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]
            refine hQ 0#64 hdrErr pHiW pBetaW prob' stW w2nW bcW tcW rcW cjW gW curB stkB _
              (Or.inl rfl) rfl hpHiL hpBetaL hp' rfl hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL ?_
              (fun h => by cases h)
            suffices h1 : (array64 workPtr hdrErr ⋆ OpaqueFrame Rjb) _ by
              unfold OpaqueFrame at h1; dsimp only [Rjb, RwarmOpt] at h1
              exact sep_cast h1 (by ac_rfl)
            dsimp only [hdrErr]; framecalc
      clear hJ
      refine head_wp_call (vs := (probPtr, plen, probPtrW, ())) rfl
        (hParse (probPtr, plen, probPtrW, ()) _ _ X
          ⟨pBs, bwenProbStruct_ofWords probW, OpaqueFrame Rslab,
            by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords probW hpL]; exact hmSlab,
            hpLen.symm, hp60, fun okP2 ps2 m2 hm2 _ hokP2 => ?_⟩)
      cases okP2
      · sym =>
          fsteps_nogrp
          tactic => unfold BwenProbMem at hm2; exact hJbad ps2.toWords m2 rfl hm2
      obtain ⟨_, pws2, pb2, _, hPws2, hLay2, _, _⟩ := hokP2 rfl
      have hpwsEq : pws2 = pws1 := bytes64_inj (hPws2.trans hPws1.symm)
      have hn2Eq : ps2.n.toNat = n := by rw [hLay2.2.2.2.2.1, hpwsEq, hnEq1]
      have hp2Eq : ps2.p.toNat = p := by rw [hLay2.2.2.2.2.2.1, hpwsEq, hpEq1]
      obtain ⟨Rtail, hCarve0, hUnCarve0⟩ := bwn1_probBuf_split (R := emp) hLay2
      have hCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m →
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m := by
        intro Rf m hm; rw [← hPws2] at hm
        have hm' : ((bytes probPtr (bytes64 pws2) ⋆ BwenProbMem probPtrW ps2 ⋆ emp) ⋆ Rf) m := by
          rw [sep_emp]; exact sep_cast hm (by ac_rfl)
        exact sep_cast (sep_mono hCarve0 hm') (by ac_rfl)
      have hUnCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m := by
        intro Rf m hm
        have hm' : ((ProbMem probPtrW ps2 pb2 ⋆ Rtail) ⋆ Rf) m := sep_cast hm (by ac_rfl)
        have hm'' := sep_mono hUnCarve0 hm'
        rw [sep_emp, hPws2] at hm''
        exact sep_cast hm'' (by ac_rfl)
      have hm2Carved := hCarveAny hm2
      have hps2Lens : ps2.n.toNat ≤ bwenMaxDim → ps2.p.toNat ≤ bwenMaxDim →
          pb2.xWs.length = ps2.n.toNat * ps2.p.toNat ∧ pb2.yWs.length = ps2.n.toNat ∧
          pb2.lpWs.length = ps2.p.toNat ∧ pb2.lnWs.length = ps2.p.toNat ∧
          pb2.rhoWs.length = ps2.p.toNat ∧ pb2.loWs.length = ps2.p.toNat ∧
          pb2.hiWs.length = ps2.p.toNat ∧ lam0Ws.length = ps2.p.toNat ∧
          (ps2.nGroups.toNat > 0 → ps2.nGroups.toNat ≤ ps2.p.toNat →
            pb2.gPtrWs.length = ps2.nGroups.toNat + 1 ∧
            pb2.gKindWs.length = ps2.nGroups.toNat ∧ pb2.gWws.length = ps2.nGroups.toNat) := by
        intro _ _
        have hL := parsedProbLayout_lens hLay2
        exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.1, by rw [hp2Eq]; exact hlam0L, hL.2.2.2.2.2.2.2⟩
      let RvalRest : Mem 64 → Prop :=
        Rtail ⋆ array64 workPtr hdrW ⋆ array64 stPtr stW ⋆
          array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
          array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
          array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
          array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆ RwarmOpt
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (probPtrW, lam0Ptr, ())) rfl
            (hVal (probPtrW, lam0Ptr, ()) m2 _ X
              ⟨ps2, pb2, lam0Ws, OpaqueFrame RvalRest,
                by unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, RvalRest] at hm2Carved ⊢
                   exact sep_cast hm2Carved (by ac_rfl),
                hps2Lens, fun okV hokV => ?_⟩)
          cases okV
          · sym =>
              fsteps_nogrp
              tactic =>
                have hm2Back := hUnCarveAny hm2Carved
                unfold BwenProbMem at hm2Back; exact hJbad ps2.toWords m2 rfl hm2Back
          obtain ⟨P, lam0, hValP, hL0P, hlamVal⟩ := hokV rfl
          have hPnEq : P.n = n := by rw [← hValP.1, hn2Eq]
          have hPpEq : P.p = p := by rw [← hValP.2.1, hp2Eq]
          let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
          have hm2Val : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
                sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
              array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
              array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
              array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
              array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
              (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
              OpaqueFrame Rrest) m2 := by
            unfold OpaqueFrame at hm2Carved ⊢
            dsimp only [Rslab, RwarmOpt, Rrest, hdrW, stW] at *
            exact sep_cast hm2Carved (by ac_rfl)
          have hCallPost := solve_post_val_wp (X := X) (maxNodes := maxNodes)
            (warmCntBV := warmCntBV) hPrimal hPoolIns hDfs (by rw [hPpEq]; exact hpBV) hExactEq
            hValP hL0P hM1 hMM (by rw [hPpEq]; exact hKLe)
            (by rw [hPpEq]; exact hlam0L) hlamVal htolF htolNN
            (fun hw => by rw [hPpEq]; exact hWarmCfg hw)
            hpHiL (by rw [hPpEq]; exact hpBetaL) (by rw [hPnEq]; exact hw2L)
            (by rw [hPpEq]; exact hbcL) (by rw [hPnEq]; exact htcL) (by rw [hPnEq]; exact hrcL)
            (by rw [hPpEq]; exact hcjL) (by rw [hPpEq]; exact hgL)
            (by rw [hPpEq]; exact hcurL) (by rw [hPpEq]; exact hstkL) hm2Val
            (fun okD bestP worstP stF sbF m' hWfF _ hPlenF hFinF hm' hokD => by
              unfold OpaqueFrame at hm'; dsimp only [Rrest] at hm'
              let hdrOut : List (BitVec 64) :=
                [if okD then 1#64 else 0#64, stF.minDLo, bestP, worstP,
                 stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
              have h1 : (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆
                  (array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrOut ⋆
                    BwenL0CardStateMem stPtr stF ⋆
                    array64 poolPHiPtr sbF.poolPHiWs ⋆ array64 poolBetaPtr sbF.poolBetaWs ⋆
                    array64 bCandPtr sbF.betaCandWs ⋆ array64 tCandPtr sbF.thetaCandWs ⋆
                    array64 rCandPtr sbF.rCandWs ⋆ array64 w2nPtr sbF.w2nWs ⋆
                    array64 cjPtr sbF.cjWs ⋆ array64 gPtr sbF.gWs ⋆
                    array (t := i8) curAssignPtr sbF.curAssignBs ⋆
                    array (t := i8) stackBufPtr sbF.stackBs ⋆
                    (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs
                     else emp) ⋆
                    OpaqueFrame RcfgTail)) m' :=
                sep_cast hm' (by ac_rfl)
              have h2 := hUnCarveAny h1
              unfold BwenProbMem BwenL0CardStateMem at h2
              cases okD
              · exact hQ 0#64 hdrOut sbF.poolPHiWs sbF.poolBetaWs ps2.toWords stF.toWords
                  sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs
                  sbF.curAssignBs sbF.stackBs m' (Or.inl rfl) rfl hWfF.1
                  (by rw [← hPpEq]; exact hWfF.2.1) rfl rfl
                  (by rw [← hPnEq]; exact hWfF.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.1)
                  (by rw [← hPnEq]; exact hWfF.2.2.2.1)
                  (by rw [← hPnEq]; exact hWfF.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.2)
                  (sep_cast h2 (by ac_rfl)) (fun h => by cases h)
              · exact hQ 1#64 hdrOut sbF.poolPHiWs sbF.poolBetaWs ps2.toWords stF.toWords
                  sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs
                  sbF.curAssignBs sbF.stackBs m' (Or.inr rfl) rfl hWfF.1
                  (by rw [← hPpEq]; exact hWfF.2.1) rfl rfl
                  (by rw [← hPnEq]; exact hWfF.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.1)
                  (by rw [← hPnEq]; exact hWfF.2.2.2.1)
                  (by rw [← hPnEq]; exact hWfF.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.1)
                  (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.2)
                  (sep_cast h2 (by ac_rfl))
                  (fun _ =>
                    have hDec : decodeProbWords pws2 = some P := by
                      obtain ⟨P', hn', hp', hng', hdec, hX, hy, hc, hgp, hgk⟩ :=
                        decodeProbWords_of_parsed_validated hLay2 hValP
                      rw [unifiedProb_eq_of_fields hn' hp' hng' hX hy hc hgp hgk] at hdec
                      exact hdec
                    have ⟨hLen1, hMinDF, hBestF, hWorstF, hInv⟩ := hokD rfl
                    ⟨pws2, P, lam0, stF.poolLen.toNat, hPws2, hDec, hL0P, hPpEq, hlamVal,
                      rfl, hMinDF, hBestF, hWorstF, by simp [hdrOut], by simp [hdrOut],
                      hLen1, hPlenF, hFinF, hInv⟩))
          clear hm2Carved hm2Val
          sym =>
            fsteps_nogrp
            ftactic => fsplit_wp hCallPost

private theorem solve_post_slab_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr a104 a192 nBV pBV tol flags kBV poolMBV maxNodes
      warmCntBV : BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBsCur : List UInt8} {pws1 cws : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : nBV = pws1.getD 2 0#64) (hpEq1 : pBV = pws1.getD 3 0#64)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hFlagsPath0 : (flags &&& 8#64) = 0#64)
    (hPoolMEq : poolMBV = (flags >>> 8) &&& 255#64)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hKLe : kBV.toNat ≤ pBV.toNat)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hwGeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cBs)
    (hcwsGet0 : cws.getD 0 0#64 = tol)
    (hcwsGet2 : cws.getD 2 0#64 = flags)
    (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hcwsShape : if hasWarm then
        cws.getD (4 + pBV.toNat) 0#64 = warmCntBV ∧
        warmCntBV.toNat ≤ poolMBV.toNat ∧
        cws.length = 5 + pBV.toNat + warmCntBV.toNat * pBV.toNat
      else cws.length = 4 + pBV.toNat)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBsCur.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solvePostSlabSub probPtr plen cfgPtr workPtr a104 a192 nBV pBV tol flags kBV
      poolMBV hasWarm exactCard maxNodes warmCntBV) m0 := by
  subst ha104 ha192
  let n := nBV.toNat; let p := pBV.toNat; let M := poolMBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  have hcwsGe4p : 4 + p ≤ cws.length := by
    cases hasWarm <;> simp at hcwsShape <;> omega
  have hcwsLt64 : 8 * cws.length ≤ 2 ^ 64 := by
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
      unfold l0CardMaxP at hpM; omega
    · simp only [↓reduceIte] at hcwsShape
      unfold l0CardMaxP at hpM; unfold l0CardMaxM at hMM
      have hmul : warmCntBV.toNat * pBV.toNat ≤ 64 * 16384 := Nat.mul_le_mul (by omega) hpM
      omega
  let lam0Ws := (cws.drop 4).take p
  let warmBetaWs := cws.drop (5 + p)
  have hlam0L : lam0Ws.length = p := by dsimp only [lam0Ws, p]; simp; omega
  have hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ M ∧ warmBetaWs.length = warmCntBV.toNat * p := by
    intro hw; simp only [hw, ↓reduceIte] at hcwsShape
    exact ⟨hcwsShape.2.1, by dsimp only [warmBetaWs, p]; simp; omega⟩
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 (cfgPtr + 32#64) lam0Ws ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        (array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
           else emp))) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcwsLt64,
      array64_split_at cfgPtr cws 4 (by omega)]
    have h32 : BitVec.ofNat 64 (8 * 4) = 32#64 := rfl
    rw [h32, array64_split_at (cfgPtr + 32#64) (cws.drop 4) p (by simp; omega), List.drop_drop]
    have hp8Addr : cfgPtr + 32#64 + BitVec.ofNat 64 (8 * p) = cfgPtr + 32#64 + pBV * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq
      unfold l0CardMaxP at hpM
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hp8Addr]
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape ⊢
      have hNil : cws.drop (4 + p) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp; omega
      rw [hNil, array64_nil, sep_emp, sep_emp]; ac_rfl
    · simp only [↓reduceIte] at hcwsShape ⊢
      rw [array64_split_at (cfgPtr + 32#64 + pBV * 8#64) (cws.drop (4 + p)) 1 (by simp; omega),
        List.drop_drop]
      have htk1 : (cws.drop (4 + p)).take 1 = [cws.getD (4 + p) 0#64] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 + p < cws.length),
          Option.getD_some]
      have h8 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
      have h5p : 4 + p + 1 = 5 + p := by omega
      rw [htk1, h8, h5p]; dsimp only [lam0Ws, warmBetaWs]; ac_rfl
  obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
    hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, _,
    hSlabSplit, hSlabRejoin⟩ :=
    l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 0)
      hn1 hnM hp1 hpM hM1 (Or.inl ⟨rfl, hMM⟩) hwGeNeed hw60 hwMod8
  rcases hdrW with _ | ⟨hw0, _ | ⟨hw1, _ | ⟨hw2, _ | ⟨hw3, _ | ⟨hw4, _ | ⟨hw5, _ | ⟨hw6,
    _ | ⟨hw7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhL
  rcases stW with _ | ⟨sw0, _ | ⟨sw1, _ | ⟨sw2, _ | ⟨sw3, _ | ⟨sw4, _ | ⟨sw5, _ | ⟨sw6,
    _ | ⟨sw7, _ | ⟨sw8, _ | ⟨sw9, _ | ⟨sw10, _ | ⟨sw11, _ | ⟨sw12, _ | ⟨sw13, _ | ⟨sw14,
    _ | ⟨sw15, _ | ⟨sw16, _ | ⟨sw17, _ | ⟨sw18, _ | ⟨sw19, _ | ⟨sw20, _ | ⟨sw21, _ | ⟨sw22,
    _ | ⟨sw23, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hstL
  unfold solvePostSlabSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (slotsBV := poolMBV) hnM hpM
        (by unfold l0CardMaxM at hMM; unfold l0CardMaxP; omega)
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64] else emp) ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      have hm0Pack : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
          array64 (cfgPtr + 32#64) lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9,
            sw10, sw11, sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame RcfgTail) m0 := by
        unfold OpaqueFrame; dsimp only [RcfgTail]
        rw [hSlabSplit, hCfgSplit] at hm0
        dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
          oEnd, stride, n, p, M] at hm0 ⊢
        exact sep_cast hm0 (by ac_rfl)
      have hCallP2 := solve_parse2_wp (X := X) (maxNodes := maxNodes) (warmCntBV := warmCntBV)
        hParse hVal hPrimal hPoolIns hDfs hpLen hp60 hPws1
        (by rw [← hnEq1]) (by rw [← hpEq1]) rfl hExactEq hM1 hMM hKLe hlam0L htolF htolNN hWarmCfg
        hpHiL hpBetaL hpL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL hm0Pack
        (fun rc hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk' m1
            hrc hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk' hm1 hWit => by
          obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
            hSlabRejoin hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
              hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk'
          refine hQ rc wBs' m1 hL' hrc ?_ (fun h1 => ?_)
          · unfold OpaqueFrame at hm1; dsimp only [RcfgTail] at hm1
            rw [hEq', hCfgSplit]
            dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
              oEnd, stride, n, p, M] at hm1 ⊢
            exact sep_cast hm1 (by ac_rfl)
          · obtain ⟨pws, P, lam0, poolLen, hpws, hdec, hL0, hPpEq, hlamV, h0, h1F, h2F, h3F, h6, h7,
              hLen1, hPlenLe, hFin, hInv⟩ := hWit h1
            refine ⟨pws, cws, hdr', pHi', pBeta', P, lam0, tol, cws.getD 1 0#64, flags, kBV,
              poolLen, M, hpws, hcwsB, hTakeH.symm, hTakePHi.symm,
              by rw [hPpEq]; exact hTakePBeta.symm, hdec, hL0, hcwsGet0, rfl, hcwsGet2, hcwsGet3,
              htolF, htolNN, hFlagsPath0, by dsimp only [M]; rw [hPoolMEq], hM1, hMM, by omega,
              ?_, ?_, hh', h0, h1F, h2F, h3F, h6, h7, hpHi', by rw [hPpEq]; exact hpBeta',
              hLen1, hPlenLe, hFin, hInv⟩
            · cases hasWarm
              · have hf0 : ((flags &&& 4#64) == 0#64) = true := by
                  have : ((flags &&& 4#64) != 0#64) = false := hHasWarmEq.symm
                  simpa [bne] using this
                simp only [hf0, ↓reduceIte]
                simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
                omega
              · have hf1 : ((flags &&& 4#64) == 0#64) = false := by
                  have : ((flags &&& 4#64) != 0#64) = true := hHasWarmEq.symm
                  simpa [bne] using this
                simp only [hf1, Bool.false_eq_true, ↓reduceIte]
                simp only [↓reduceIte] at hcwsShape
                refine ⟨warmCntBV.toNat, ?_, hcwsShape.2.1, ?_⟩
                · rw [hPpEq, hcwsShape.1]; simp
                · rw [hPpEq]; exact hcwsShape.2.2
            · intro j
              have hlamJ := hlamV j
              have hget : cws.getD (4 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
                have hj : j.val < p := by omega
                simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_take,
                  List.getElem?_drop, hj, ↓reduceIte]
              rw [hget]; exact hlamJ)
      rw [hOffEqs.1, hOffEqs.2.1, hOffEqs.2.2.1, hOffEqs.2.2.2.1, hOffEqs.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.2.2]
      fsplit_wp hCallP2

private theorem solve_after_work_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr a104 a192 nBV pBV tol flags kBV poolMBV maxNodes : BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBs : List UInt8} {pws1 cws hdrCur tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : nBV = pws1.getD 2 0#64) (hpEq1 : pBV = pws1.getD 3 0#64)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hFlagsPath0 : (flags &&& 8#64) = 0#64)
    (hPoolMEq : poolMBV = (flags >>> 8) &&& 255#64)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hKLe : kBV.toNat ≤ pBV.toNat)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hwGeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBs.length)
    (hcwsB : bytes64 cws = cBs) (hcwsGe4 : 4 ≤ cws.length)
    (hcwsGet0 : cws.getD 0 0#64 = tol) (hcwsGet2 : cws.getD 2 0#64 = flags)
    (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solveAfterWorkSub probPtr plen cfgPtr clen workPtr a104 a192 nBV pBV tol flags
      kBV poolMBV hasWarm exactCard maxNodes) m0 := by
  subst ha104 ha192
  rcases hdrCur with _ | ⟨hw0, _ | ⟨hw1, _ | ⟨hw2, _ | ⟨hw3, _ | ⟨hw4, _ | ⟨hw5, _ | ⟨hw6,
    _ | ⟨hw7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdrL
  let hdrCur : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let Rerr : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  have hm0Err : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      OpaqueFrame Rerr) m0 := by
    unfold OpaqueFrame; dsimp only [Rerr]; exact sep_cast hm0 (by ac_rfl)
  have hRetErr : ∀ m1,
      (array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆ OpaqueFrame Rerr) m1 →
      Q (0#64, ()) m1 := by
    intro m1 hm1
    unfold OpaqueFrame at hm1; dsimp only [Rerr] at hm1
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]) (tmpP := tmpP) rfl htmpL hwGe168 hw60
    refine hQ 0#64 _ m1 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm1 (by ac_rfl)
  have hcwsLen8 : cws.length * 8 = clen.toNat := by
    have := congrArg List.length hcwsB; rw [bytes64_length_eq] at this; omega
  unfold solveAfterWorkSub
  refine wp_join_same (ts := [i64])
    (fun (warmCntBV, ()) =>
      if hasWarm then
        cws.getD (4 + pBV.toNat) 0#64 = warmCntBV ∧
        warmCntBV.toNat ≤ poolMBV.toNat ∧
        cws.length = 5 + pBV.toNat + warmCntBV.toNat * pBV.toNat
      else cws.length = 4 + pBV.toNat)
    (fun _ (warmCntBV, ()) hcwsShape => ?_)
    (fun J hJ => ?_)
  · obtain ⟨hwCurL, _, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      (hdr := hdrCur) (tmpP := tmpP) rfl htmpL hwGe168 hw60
    have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes workPtr (bytes64 hdrCur ++ bytes64 tmpP ++ wBs.drop 168) ⋆ R) m0 := by
      rw [hEqW]; dsimp only [hdrCur]; exact sep_cast hm0 (by ac_rfl)
    have hCallSlab := solve_post_slab_wp (X := X) (maxNodes := maxNodes)
      (warmCntBV := warmCntBV) hParse hVal hPrimal hPoolIns hDfs rfl rfl hpLen hp60 hPws1
      hnEq1 hpEq1 hn1 hnM hp1 hpM hFlagsPath0 hPoolMEq hM1 hMM hKLe hHasWarmEq hExactEq
      (hwCurL.symm ▸ hwGeNeed) (hwCurL.symm ▸ hwMod8) (hwCurL.symm ▸ hw60) hcwsB
      hcwsGet0 hcwsGet2 hcwsGet3 htolF htolNN hcwsShape hmCur
      (fun rc wOut m' hL' hrc hm' hw => hQ rc wOut m' (hL'.trans hwCurL) hrc hm' hw)
    fsplit_wp hCallSlab
  · cases hasWarm
    · sym =>
        fsteps
        · tactic => exact hRetErr _ (by framecalc)
        · tactic =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hEq : clen = 32#64 + pBV * 8#64 := by assumption
            have h2 := congrArg BitVec.toNat hEq
            unfold l0CardMaxP at hpM
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h2
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
            omega
    · sym =>
        fsteps_nogrp
        · fsteps
          tactic => exact hRetErr _ (by framecalc)
        · ftactic =>
            have hGe : 40 + pBV.toNat * 8 ≤ clen.toNat := by
              have h1 : (32 + pBV.toNat * 8 + 8) % 2 ^ 64 ≤ clen.toNat := by assumption
              unfold l0CardMaxP at hpM; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
            have hcwsGe5p : 5 + pBV.toNat ≤ cws.length := by omega
            have hCfgCell : bytes cfgPtr cBs =
                (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + pBV.toNat) 0#64) ⋆
                  (array64 cfgPtr (cws.take (4 + pBV.toNat)) ⋆
                   array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)))
                     (cws.drop (5 + pBV.toNat)))) := by
              rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws (by omega),
                array64_split_at cfgPtr cws (4 + pBV.toNat) (by omega),
                array64_split_at (cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)))
                  (cws.drop (4 + pBV.toNat)) 1 (by simp; omega), List.drop_drop]
              have htk1 : (cws.drop (4 + pBV.toNat)).take 1 = [cws.getD (4 + pBV.toNat) 0#64] := by
                apply List.ext_getElem (by simp; omega)
                intro i hi1 hi2
                have hi0 : i = 0 := by simp at hi2; omega
                subst hi0
                simp only [List.getElem_take, List.getElem_drop, Nat.add_zero,
                  List.getElem_cons_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : 4 + pBV.toNat < cws.length),
                  Option.getD_some]
              have hA1 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) =
                  cfgPtr + (32#64 + pBV * 8#64) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                unfold l0CardMaxP at hpM
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              have hA2 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) +
                  BitVec.ofNat 64 (8 * 1) = cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                unfold l0CardMaxP at hpM
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              have h5p : 4 + pBV.toNat + 1 = 5 + pBV.toNat := by omega
              rw [htk1, hA2, hA1, h5p, array64_cons, array64_nil, sep_emp]; ac_rfl
            let Rcell : Mem 64 → Prop :=
              bytes probPtr pBs ⋆ array64 cfgPtr (cws.take (4 + pBV.toNat)) ⋆
                array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)))
                  (cws.drop (5 + pBV.toNat)) ⋆
                array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                array64 (workPtr + 64#64) tmpP ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
            have hmCell : (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + pBV.toNat) 0#64) ⋆
                OpaqueFrame Rcell) m0 := by
              unfold OpaqueFrame; dsimp only [Rcell]
              rw [hCfgCell] at hm0; exact sep_cast hm0 (by ac_rfl)
            clear hm0 hm0Err
            sym =>
              fsteps_nogrp
              fstep
              ftactic =>
                have hJbadW : J () m0 := by
                  apply hJ () m0
                  have hm0E : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                      OpaqueFrame Rerr) m0 := by
                    unfold OpaqueFrame at hmCell ⊢; dsimp only [Rcell, Rerr] at hmCell ⊢
                    rw [hCfgCell]; exact sep_cast hmCell (by ac_rfl)
                  clear hmCell
                  sym =>
                    fsteps
                    tactic => exact hRetErr _ (by framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp
                  tactic =>
                    have hwLeM : (cws.getD (4 + pBV.toNat) 0#64).toNat ≤ poolMBV.toNat := by
                      have : ¬(poolMBV.toNat < (cws.getD (4 + pBV.toNat) 0#64).toNat) := by
                        assumption
                      omega
                    have hclEq : clen = 32#64 + pBV * 8#64 + 8#64 +
                        cws.getD (4 + pBV.toNat) 0#64 * pBV * 8#64 := by assumption
                    have h2 := congrArg BitVec.toNat hclEq
                    unfold l0CardMaxP at hpM; unfold l0CardMaxM at hMM
                    have hmul : (cws.getD (4 + pBV.toNat) 0#64).toNat * pBV.toNat ≤
                        64 * 16384 := Nat.mul_le_mul (by omega) hpM
                    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h2
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
                    simp only [↓reduceIte]
                    exact ⟨trivial, hwLeM, by omega⟩

private theorem solve_before_work_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV poolMBV
      maxNodes : BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBs : List UInt8} {pws1 cws hdrCur tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : nBV = pws1.getD 2 0#64) (hpEq1 : pBV = pws1.getD 3 0#64)
    (hFlagsPath0 : (flags &&& 8#64) = 0#64)
    (hPoolMEq : poolMBV = (flags >>> 8) &&& 255#64)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hKLe : kBV.toNat ≤ pBV.toNat)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hcwsB : bytes64 cws = cBs) (hcwsGe4 : 4 ≤ cws.length)
    (hcwsGet0 : cws.getD 0 0#64 = tol) (hcwsGet2 : cws.getD 2 0#64 = flags)
    (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solveBeforeWorkSub probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags
      kBV poolMBV hasWarm exactCard maxNodes) m1 := by
  have hRet0 : Q (0#64, ()) m1 := by
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      hhdrL htmpL hwGe168 hw60
    refine hQ 0#64 _ m1 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm1 (by ac_rfl)
  unfold solveBeforeWorkSub
  sym =>
    fcall hWork
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hNeedNe0 :
            bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≠ 0 := by
          intro h0
          have hne : BitVec.ofNat 64
              (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0) ≠ 0#64 := by assumption
          rw [h0] at hne; exact hne rfl
        have hn1 : 1 ≤ nBV.toNat := by
          by_cases h : nBV.toNat = 0
          · exact absurd (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inl h)) hNeedNe0
          · omega
        have hp1 : 1 ≤ pBV.toNat := by
          by_cases h : pBV.toNat = 0
          · exact absurd (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h))) hNeedNe0
          · omega
        have hnM : nBV.toNat ≤ bwenMaxDim := by
          by_cases h : nBV.toNat > bwenMaxDim
          · exact absurd (bwenL0CardWorkBytes_eq_zero_of_bad
              (Or.inr (Or.inr (Or.inr (Or.inl h))))) hNeedNe0
          · omega
        have hpM : pBV.toNat ≤ l0CardMaxP := by
          by_cases h : pBV.toNat > l0CardMaxP
          · exact absurd (bwenL0CardWorkBytes_eq_zero_of_bad
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hNeedNe0
          · omega
        have hNeedLt64 :
            bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 < 2 ^ 64 :=
          Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM
            (by unfold l0CardMaxM at hMM; unfold l0CardMaxP; omega)) (by decide)
        have hwLeNeed :
            bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBs.length := by
          have h1 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 % 2 ^ 64 ≤
              wlen.toNat := by assumption
          rw [Nat.mod_eq_of_lt hNeedLt64] at h1; omega
        have hCallAfter := solve_after_work_wp (X := X) (maxNodes := maxNodes)
          (hasWarm := hasWarm) (exactCard := exactCard)
          hParse hVal hPrimal hPoolIns hDfs ha104 ha192 hpLen hcLen hp60 hc60 hw60
          hwMod8 hwGe168 hPws1 hnEq1 hpEq1 hn1 hnM hp1 hpM
          hFlagsPath0 hPoolMEq hM1 hMM hKLe hHasWarmEq hExactEq
          hwLeNeed hcwsB hcwsGe4 hcwsGet0 hcwsGet2 hcwsGet3 htolF htolNN hhdrL htmpL hm1 hQ
        fsplit_wp hCallAfter

set_option maxRecDepth 2000 in
private theorem solve_post_temp_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a192 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solvePostTempParseSub probPtr plen cfgPtr clen workPtr wlen a104 a192) m0 := by
  subst ha104 ha192
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ := split_work_tmp_prob (workPtr := workPtr) hwGe168 hw60
  obtain ⟨cws, _, hcwsGe4, hcwsB, hCfgHdr⟩ := split_cfg_hdr4 (cfgPtr := cfgPtr) hcGe32 hcMod8 hc60
  have hRet0Tmp : ∀ (hdr tmpP : List (BitVec 64)) (m1 : Mem 64),
      hdr.length = 8 → tmpP.length = 13 →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdr ⋆ array64 (workPtr + 64#64) tmpP ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      Q (0#64, ()) m1 := by
    intro hdr tmpP m1 hL hTL hm1
    obtain ⟨hlen', _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      hL hTL hwGe168 hw60
    refine hQ 0#64 _ m1 hlen' (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm1 (by ac_rfl)
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    rw [hTmpSplit] at hm0; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold solvePostTempParseSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
        (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
          ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
            by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]
               exact hmParse1,
            hpLen.symm, hp60, fun okP1 ps1 m1 hm1 _ hokP1 => ?_⟩)
      unfold BwenProbMem at hm1
      let Rtp : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      cases okP1
      · let Rtp1 : Mem 64 → Prop := array64 (workPtr + 64#64) ps1.toWords ⋆ OpaqueFrame Rtp
        have hm1W : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
            0#64, 0#64, 0#64] ⋆ OpaqueFrame Rtp1) m1 := by
          dsimp only [Rtp1, Rtp, initHdr] at *; unfold OpaqueFrame at *
          exact sep_cast hm1 (by ac_rfl)
        clear hm1
        sym =>
          fsteps
          tactic =>
            let hErr : List (BitVec 64) :=
              [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
            refine hRet0Tmp hErr ps1.toWords _ rfl rfl ?_
            suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame Rtp1) _ by
              dsimp only [Rtp1, Rtp] at h1; unfold OpaqueFrame at h1; exact sep_cast h1 (by ac_rfl)
            dsimp only [hErr]; framecalc
      obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
      let Rcf : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
          array64 workPtr initHdr ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      have hm1Read :
          (array64 (workPtr + 64#64) ps1.toWords ⋆
            array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
            OpaqueFrame Rcf) m1 := by
        unfold OpaqueFrame; dsimp only [Rcf]; rw [hCfgHdr] at hm1; exact sep_cast hm1 (by ac_rfl)
      unfold BwenProbStruct.toWords at hm1Read
      clear hm1
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJbadCfg : J () m1 := by
            let RcfgErr : Mem 64 → Prop :=
              bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                array64 (workPtr + 64#64) ps1.toWords ⋆
                bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
            have hmErr : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
                bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ OpaqueFrame RcfgErr) m1 := by
              unfold OpaqueFrame at hm1Read ⊢; dsimp only [Rcf, RcfgErr, initHdr] at hm1Read ⊢
              unfold BwenProbStruct.toWords; rw [hCfgHdr]; exact sep_cast hm1Read (by ac_rfl)
            apply hJ () m1
            clear hm1Read
            sym =>
              fsteps
              tactic =>
                let hErr : List (BitVec 64) :=
                  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
                refine hRet0Tmp hErr ps1.toWords _ rfl rfl ?_
                suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame RcfgErr) _ by
                  unfold OpaqueFrame at h1; dsimp only [RcfgErr] at h1
                  exact sep_cast h1 (by ac_rfl)
                dsimp only [hErr]; framecalc
          clear hJ
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have htolF : f64IsFinite (cws.getD 0 0#64) = true :=
                  (f64IsFinite_iff_expMask _).mpr (by assumption)
                have htolNN : 0 ≤ f64ValRat (cws.getD 0 0#64) :=
                  (fcmpLeaf_ge_zero_iff htolF).mp (by assumption)
                have hFlagsPath0 : (cws.getD 2 0#64 &&& 8#64) = 0#64 := by assumption
                let poolMBV : BitVec 64 := (cws.getD 2 0#64 >>> 8) &&& 255#64
                have hM1 : 1 ≤ poolMBV.toNat := by
                  have hne : poolMBV ≠ 0#64 := by assumption
                  by_cases h0 : poolMBV.toNat = 0
                  · exfalso; exact hne (BitVec.eq_of_toNat_eq (by simpa using h0))
                  · omega
                have hMM : poolMBV.toNat ≤ l0CardMaxM := by
                  have hng : (cws.getD 2 0#64).toNat / 256 % 256 ≤ 64 := by assumption
                  have hpeq : poolMBV.toNat = (cws.getD 2 0#64).toNat / 256 % 256 := by
                    dsimp only [poolMBV]
                    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
                    have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
                    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
                  unfold l0CardMaxM; omega
                have hKLe : (cws.getD 3 0#64).toNat ≤ ps1.p.toNat := by
                  have hng : ¬(ps1.p.toNat < (cws.getD 3 0#64).toNat) := by assumption
                  omega
                have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                    array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                    bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 := by
                  unfold OpaqueFrame at hm1Read; dsimp only [Rcf] at hm1Read
                  unfold BwenProbStruct.toWords; rw [hCfgHdr]
                  exact sep_cast hm1Read (by ac_rfl)
                have hJmax : ∀ maxNodes : BitVec 64, J (maxNodes, ()) m1 := by
                  intro maxNodes
                  apply hJ (maxNodes, ()) m1
                  have hCallBW := solve_before_work_wp (X := X) (maxNodes := maxNodes)
                    (hasWarm := decide ((cws.getD 2 0#64 &&& 4#64) ≠ 0#64))
                    (exactCard := decide ((cws.getD 2 0#64 &&& 1#64) ≠ 0#64))
                    hParse hWork hVal hPrimal hPoolIns hDfs rfl rfl hpLen hcLen hwLen
                    hp60 hc60 hw60 hwMod8 hwGe168 hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1
                    hFlagsPath0 rfl hM1 hMM hKLe
                    (by generalize cws.getD 2 0#64 &&& 4#64 = x; by_cases h : x = 0#64 <;> simp [h])
                    (by generalize cws.getD 2 0#64 &&& 1#64 = x; by_cases h : x = 0#64 <;> simp [h])
                    hcwsB hcwsGe4 rfl rfl rfl htolF htolNN rfl rfl hmAfter hQ
                  fsplit_wp hCallBW
                clear hJ hm1Read hmAfter
                sym => fsteps_nogrp

set_option maxRecDepth 2000 in
private theorem solve_after_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe64 : 64 ≤ wBs.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solveAfterInitHdrSub probPtr plen cfgPtr clen workPtr wlen) m0 := by
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0 : Q (0#64, ()) m0 := by
    obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
      (hdr := initHdr) rfl hwGe64 hw60
    refine hQ 0#64 _ m0 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
  unfold solveAfterInitHdrSub
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hwGe168 : 168 ≤ wBs.length := by
          have h1 : 168 ≤ wlen.toNat := by assumption
          omega
        have hcGe32 : 32 ≤ cBs.length := by
          have h1 : ¬(clen.toNat < 32) := by assumption
          omega
        have hcMod8 : cBs.length % 8 = 0 := by
          have h1 := toNat_mod8_of_and7 clen (by assumption); omega
        have hCallTP := solve_post_temp_parse_wp (X := X) hParse hWork hVal hPrimal hPoolIns hDfs
          rfl rfl hpLen hcLen hwLen hp60 hc60 hw60 hwMod8 hwGe168 hcGe32 hcMod8 hm0 hQ
        fsplit_wp hCallTP

set_option maxRecDepth 2000 in
private theorem solve_mid_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen h4 h5 h6 h7 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwMod8 : wBs.length % 8 = 0) (hwGe64 : 64 ≤ wBs.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (solveMidInitHdrSub probPtr plen cfgPtr clen workPtr wlen) m0 := by
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  unfold solveMidInitHdrSub
  sym =>
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mNext => (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mNext)
        (fun _ mNext hmNext => ?_) (fun J hJ => ?_)
      · have hmNext' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
            bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
            bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext := by
          unfold OpaqueFrame at hmNext; dsimp only [Rh0, initHdr] at hmNext
          exact sep_cast hmNext (by ac_rfl)
        have hCallAI := solve_after_init_hdr_wp (X := X) hParse hWork hVal hPrimal hPoolIns
          hDfs hpLen hcLen hwLen hp60 hc60 hw60 hwMod8 hwGe64 hmNext' hQ
        fsplit_wp hCallAI
      · sym =>
          fsteps_nogrp
          tactic => dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; assumption

/-- Arena `BWN1` parser WP proof for `bwen_l0_card_parse_prob_arena` (`<= std3`), reusing
`Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp` directly via definitional body equality! -/
public theorem bwen_l0_card_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0CardParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_card_parse_prob_arena_body xs m Q X :=
  Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp Γ hSz

set_option maxRecDepth 2000 in
public theorem bwen_l0_card_solve_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp bwen_l0_card_solve_arena_body
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · ftactic =>
        have hwGe64 : 64 ≤ wBs.length := by
          have h1 : ¬(wlen.toNat < 64) := by assumption
          omega
        have hwMod8 : wBs.length % 8 = 0 := by
          have h1 := toNat_mod8_of_and7 wlen (by assumption); omega
        obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
        rcases hdr0 with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
          _ | ⟨h7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdr0L
        let Rh0 : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
        have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
          unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by ac_rfl)
        clear hm hHdrSplit
        sym =>
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp
          fstep; fsteps_nogrp
          ftactic =>
            refine wp_join0 (fun mMid => (array64 workPtr [0#64, ivNInfBits, ivPInfBits,
                ivPInfBits, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mMid)
              (fun _ mMid hmMid => ?_) (fun J hJ => ?_)
            · have hCallMid := solve_mid_init_hdr_wp (X := X) hParse hWork hVal hPrimal hPoolIns
                hDfs hpLen.symm hcLen.symm hwLen.symm hp60 hc60 hw60 hwMod8 hwGe64 hmMid hQ
              fsplit_wp hCallMid
            · sym =>
                fsteps_nogrp
                fstep; fsteps_nogrp
                tactic => dsimp only [ivNInfBits, ivPInfBits]; assumption

set_option maxHeartbeats 600000 in
/-- Thin C/ABI wrapper `bwen_l0_card_solve_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_card_solve_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_card_solve_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp bwen_l0_card_solve_bytes_body
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  by_cases hw0 : workPtr = 0#64
  · subst hw0; sym => fsteps; tactic => exact hRet0Same
  by_cases hwLt64 : wlen.toNat < 64
  · sym => fsteps; tactic => exact hRet0Same
  by_cases hwAl : ((workPtr ||| wlen) &&& 7#64) ≠ 0#64
  · sym => fsteps; tactic => exact hRet0Same
  replace hwAl : ((workPtr ||| wlen) &&& 7#64) = 0#64 := Classical.not_not.mp hwAl
  have hwGe64 : 64 ≤ wBs.length := by omega
  obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
  rcases hdr0 with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
    _ | ⟨h7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdr0L
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0Init : ∀ m', (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) m' → Q (0#64, ()) m' := by
    intro m' hm'
    unfold OpaqueFrame at hm'; dsimp only [Rh0] at hm'
    obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
      (hdr := initHdr) rfl hwGe64 hw60
    refine hQ 0#64 _ m' hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm' (by ac_rfl)
  have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
    unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm; exact sep_cast hm (by ac_rfl)
  clear hRet0Same hHdrSplit
  by_cases hp0 : probPtr = 0#64
  · clear hm; subst hp0
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_; dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]
        framecalc
  by_cases hc0 : cfgPtr = 0#64
  · clear hm; subst hc0
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_; dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]
        framecalc
  by_cases hcLt32 : clen.toNat < 32
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_; dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]
        framecalc
  by_cases hpAl : ((probPtr ||| plen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_; dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]
        framecalc
  by_cases hcAl : ((cfgPtr ||| clen) &&& 7#64) ≠ 0#64
  · clear hm
    sym =>
      fsteps
      tactic =>
        refine hRet0Init _ ?_; dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]
        framecalc
  clear hmH0 hRet0Init
  replace hpAl : ((probPtr ||| plen) &&& 7#64) = 0#64 := Classical.not_not.mp hpAl
  replace hcAl : ((cfgPtr ||| clen) &&& 7#64) = 0#64 := Classical.not_not.mp hcAl
  sym =>
    fsteps
    ftactic =>
      exact head_wp_call (vs := (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())) rfl
        (hArena (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem _ X
          ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩)

#assert_std3 bwen_l0_card_parse_prob_arena_wp
#assert_std3 bwen_l0_card_solve_arena_wp
#assert_std3 bwen_l0_card_solve_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
