/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.SolveArenaTailComp`: Arena Completeness Tail WP (`sa_parse2_comp_wp`)

Proves `bwen_l0_card_solve_arena_comp_wp` against `bwenL0CardSolveArenaCompSpec` (`M = 1`, BOTH
`.atMost K` & `.exact K`, unconditional `rc = 1#64` + `BwenL0CardBytesWitness` under
`BwenL0CardCompletePre`, `<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaTailComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Sub-AST Slices for `bwen_l0_card_solve_arena` -/

c0_subexpr! saMidInitHdrSub from bwen_l0_card_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! saAfterInitHdrSub from saMidInitHdrSub at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! saPostTempParseSub from saAfterInitHdrSub at [to_jnz 3, jnzF]

c0_subexpr! saBeforeWorkSub from saPostTempParseSub at
  [to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

c0_subexpr! saAfterWorkSub from saBeforeWorkSub at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]

c0_subexpr! saPostSlabSub from saAfterWorkSub at [to_group 1, body 0]

c0_subexpr! saParse2Sub from saPostSlabSub at [to_group 1]

c0_subexpr! saPostValSub from saParse2Sub at
  [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]

c0_subexpr! saWarmSub from saPostValSub at [to_group 1]

c0_subexpr! saPostWarmSub from saWarmSub at [body 0]

c0_subexpr! saEpilogueSub from saPostWarmSub at
  [to_call "bwen_l0_card_dfs_core", callSkip 1]

/-! ## 2. Pure Arithmetic Helpers for Arena Completeness -/

public theorem bv64_add_ne_zero_of_no_wrap {base : BitVec 64} {off len : Nat}
    (hPos : 0 < off) (hLe : off ≤ len) (hNoWrap : base.toNat + len < 2 ^ 64) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

public theorem and7_eq_zero_of_mod8 {x : BitVec 64} (h : x.toNat % 8 = 0) :
    (x &&& 7#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]; exact h

public theorem work_bytes_ge_168 {n p : Nat} (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim)
    (hp1 : 1 ≤ p) (hpM : p ≤ l0CardMaxP) :
    168 ≤ bwenL0CardWorkBytes n p 1 0 := by
  unfold bwenL0CardWorkBytes bwenOutHdrBytes bwenAlign8
  have h1 : (n == 0 || p == 0 || 1 == 0 || decide (n > bwenMaxDim) ||
      decide (p > l0CardMaxP)) = false := by
    unfold bwenMaxDim l0CardMaxP at *; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not]; omega
  have h2 : (0 &&& 8 == 0 && decide (1 > l0CardMaxM)) = false := by decide
  have h3 : (0 &&& 8 != 0 && decide (1 > p)) = false := by simp
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; omega

public theorem work_bytes_gt_oProb {n p : Nat} (hn1 : 1 ≤ n) (hnM : n ≤ bwenMaxDim)
    (hp1 : 1 ≤ p) (hpM : p ≤ l0CardMaxP) :
    bwenOutHdrBytes + 8 + p * 8 ≤ bwenL0CardWorkBytes n p 1 0 := by
  unfold bwenL0CardWorkBytes bwenOutHdrBytes bwenAlign8
  have h1 : (n == 0 || p == 0 || 1 == 0 || decide (n > bwenMaxDim) ||
      decide (p > l0CardMaxP)) = false := by
    unfold bwenMaxDim l0CardMaxP at *; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not]; omega
  have h2 : (0 &&& 8 == 0 && decide (1 > l0CardMaxM)) = false := by decide
  have h3 : (0 &&& 8 != 0 && decide (1 > p)) = false := by simp
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## 3. Bottom-Up Completeness WP Lemmas (`rc = 1#64` Guaranteed) -/

private theorem sa_epilogue_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr stPtr hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {stF : BwenL0CardStateStruct} {pHiWs : List (BitVec 64)} {Rfin : Mem 64 → Prop} {mF : Mem 64}
    (hpHiLen : pHiWs.length = 1) (hLen1 : stF.poolLen = 1#64)
    (hmF : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stF ⋆ array64 stF.pPoolPHi pHiWs ⋆ OpaqueFrame Rfin) mF)
    (hQ : ∀ m' : Mem 64,
      let pHi0 := pHiWs.getD 0 0#64
      let hdrOut : List (BitVec 64) :=
        [1#64, stF.minDLo, pHi0, pHi0, stF.cert.errCode, stF.nodesExplored, 1#64, 1#64]
      (array64 workPtr hdrOut ⋆ BwenL0CardStateMem stPtr stF ⋆
        array64 stF.pPoolPHi pHiWs ⋆ OpaqueFrame Rfin) m' →
      Q (1#64, ()) m') :
    wp Γ Q X (saEpilogueSub workPtr 1#64 stPtr true) mF := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append, hLen1] at hmF
  have hPhiE : pHiWs[0]'(by omega) = pHiWs.getD 0 0#64 :=
    getElem_eq_getD pHiWs 0#64 (by omega) rfl
  unfold saEpilogueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [f64]) (fun (bestP, ()) => bestP = pHiWs.getD 0 0#64)
        (fun _ (bestP, ()) hBest => ?_) (fun J hJ => by
          sym => fsteps_nogrp; tactic => exact hPhiE)
      refine wp_join_same (ts := [f64]) (fun (worstP, ()) => worstP = pHiWs.getD 0 0#64)
        (fun _ (worstP, ()) hWorst => ?_) (fun J2 hJ2 => by
          sym => fsteps_nogrp; tactic => exact hPhiE)
      subst hBest hWorst
      sym =>
        fsteps
        tactic =>
          unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
          simp only [List.cons_append, List.nil_append, hLen1]; framecalc

private theorem sa_post_warm_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr tol flags maxNodes lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hStM : st0.poolM = 1#64) (hKLe : st0.cardK.toNat ≤ P.p)
    (hPlenLe : st0.poolLen.toNat ≤ 1) (hWf0 : L0CardBufsWf P.n P.p 1 sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hFin0 : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid0 : UnifiedTopMPoolValid P lam0 (decodeCardMode flags st0.cardK.toNat) 1
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat))
    (hBudgMax : cardTreeBound P.p st0.cardK.toNat ≤ maxNodes.toNat)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hEffIt : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ l0CardEffLeafIters flags)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags st0.cardK.toNat) β_feas)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆ OpaqueFrame Rrest) m0)
    (hQ : ∀ (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let pHi0 := sbF.poolPHiWs.getD 0 0#64
      let hdrOut : List (BitVec 64) :=
        [1#64, stF.minDLo, pHi0, pHi0, stF.cert.errCode, stF.nodesExplored, 1#64, 1#64]
      L0CardBufsWf P.n P.p 1 sbF → L0CardPtEq stF st0 →
      stF.poolLen = 1#64 → PoolWordsFinite P.p 1 sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ L0CardStateMem stPtr stF sbF ⋆ OpaqueFrame Rrest) m' →
      f64IsFinite stF.minDLo = true → f64IsFinite pHi0 = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) 1
        (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs 1) (f64ValRat tol) [] →
      Q (1#64, ()) m') :
    wp Γ Q X (saPostWarmSub workPtr tol flags 1#64 maxNodes lam0Ptr probPtrW stPtr) m0 := by
  unfold saPostWarmSub
  refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
    (hDfsC (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m0 _ X
      ⟨ps2, pb2, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
        lam0Ws, st0, sb0,
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest,
        sep_cast hm0 (by sep_perm), hValP, hL0P, hReg, hStM, hKLe, hPlenLe, hWf0,
        hlam0L, hlamVal, htolF, htolNN, hFin0, hValid0, hBudgMax, hFloor, hEffIt,
        hFeasBox, hFeasCard,
        fun stF sbF mF hWfF hPtF hLen1 hFinF hmF hMinDF hInv => ?_⟩)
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
    unfold L0CardStateMem at hmF; unfold OpaqueFrame; dsimp only [Rfin]
    exact sep_cast hmF (by sep_perm)
  fsplit_wp (sa_epilogue_comp_wp (Γ := Γ) (Q := Q) (X := X) hWfF.1 hLen1 hmFEp fun m' hm' => by
    refine hQ stF sbF m' hWfF hPtF hLen1 hFinF ?_ hMinDF (hFinF 0 (by decide)).1 hInv
    unfold OpaqueFrame at hm'; dsimp only [Rfin] at hm'
    unfold L0CardStateMem; exact sep_cast hm' (by sep_perm))

private theorem sa_warm_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr pBV tol flags kBV maxNodes warmCntBV lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws warmBetaWs : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec)
    (hpBV : pBV.toNat = P.p) (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hStM : st0.poolM = 1#64) (hStK : st0.cardK = kBV)
    (hKLe : kBV.toNat ≤ P.p) (hPlen0 : st0.poolLen = 0#64)
    (hWf0 : L0CardBufsWf P.n P.p 1 sb0) (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hBudgMax : cardTreeBound P.p kBV.toNat ≤ maxNodes.toNat)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hEffIt : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ l0CardEffLeafIters flags)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags kBV.toNat) β_feas)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ 1 ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) m0)
    (hQ : ∀ (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let pHi0 := sbF.poolPHiWs.getD 0 0#64
      let hdrOut : List (BitVec 64) :=
        [1#64, stF.minDLo, pHi0, pHi0, stF.cert.errCode, stF.nodesExplored, 1#64, 1#64]
      L0CardBufsWf P.n P.p 1 sbF → L0CardPtEq stF st0 →
      stF.poolLen = 1#64 → PoolWordsFinite P.p 1 sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdrOut ⋆ L0CardStateMem stPtr stF sbF ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame Rrest) m' →
      f64IsFinite stF.minDLo = true → f64IsFinite pHi0 = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) 1
        (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs 1) (f64ValRat tol) [] →
      Q (1#64, ()) m') :
    wp Γ Q X (saWarmSub cfgPtr workPtr pBV tol flags kBV 1#64 hasWarm exactCard
      maxNodes warmCntBV lam0Ptr probPtrW stPtr) m0 := by
  let mode := decodeCardMode flags kBV.toNat
  let warmBase : BitVec 64 := cfgPtr + 32#64 + pBV * 8#64 + 8#64
  have hPp1 : 1 ≤ P.p := P.hp.1
  have hPpMax : P.p ≤ l0CardMaxP := hL0P.2.2.1
  have hFinInit : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs := by
    intro a ha; rw [hPlen0] at ha; simp at ha
  have hValidInit : UnifiedTopMPoolValid P lam0 mode 1
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) := by
    rw [hPlen0]; exact unifiedL0_topm_empty_valid P lam0 mode 1
  let PostWarmPred : Mem 64 → Prop := fun mP =>
    ∃ (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs),
      L0CardBufsWf P.n P.p 1 sb1 ∧ L0CardPtEq st1 st0 ∧ st1.poolLen.toNat ≤ 1 ∧
      PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs ∧
      UnifiedTopMPoolValid P lam0 mode 1
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat) ∧
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆
        (if hasWarm then array64 warmBase warmBetaWs else emp) ⋆
        OpaqueFrame Rrest) mP
  unfold saWarmSub
  refine wp_join0 PostWarmPred (fun _ mP hPost => ?_) (fun Jw hJw => ?_)
  · rcases hPost with ⟨st1, sb1, hWf1, hPt1, hPlen1, hFin1, hValid1, hm1⟩
    let Rw : Mem 64 → Prop :=
      (if hasWarm then array64 warmBase warmBetaWs else emp) ⋆ OpaqueFrame Rrest
    have hm1' : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆ OpaqueFrame Rw) mP := by
      unfold OpaqueFrame; dsimp only [Rw]; exact sep_cast hm1 (by sep_perm)
    have hSt1M : st1.poolM = 1#64 := hPt1.2.2.2.2.2.2.2.2.2.2.2.trans hStM
    have hSt1K : st1.cardK = kBV := hPt1.2.2.2.2.2.2.2.2.2.2.1.trans hStK
    have hCall := sa_post_warm_comp_wp (X := X) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
      (Rg := Rg) (M_lam0 := M_lam0) (β_feas := β_feas) (st0 := st1) (sb0 := sb1) (Rrest := Rw)
      hDfsC hValP hL0P hReg hSt1M (by rw [hSt1K]; exact hKLe) hPlen1 hWf1 hlam0L hlamVal
      htolF htolNN hFin1 (by rw [hSt1K]; exact hValid1) (by rw [hSt1K]; exact hBudgMax)
      hFloor hEffIt hFeasBox (by rw [hSt1K]; exact hFeasCard) hm1'
      (fun stF sbF m' hWfF hPtF hLen1 hFinF hm' hMinDF hPHi0F hInv =>
        hQ stF sbF m' hWfF (l0CardPtEq_trans hPtF hPt1) hLen1 hFinF
          (by unfold OpaqueFrame at hm'; dsimp only [Rw] at hm'; exact sep_cast hm' (by sep_perm))
          hMinDF hPHi0F (by rw [← hSt1K]; exact hInv))
    fsplit_wp hCall
  · cases hasWarm
    · sym =>
        fsteps_nogrp
        tactic =>
          exact ⟨st0, sb0, hWf0, l0CardPtEq_refl st0, by rw [hPlen0]; decide,
            hFinInit, hValidInit, hm0⟩
    · obtain ⟨hwcLe1, hwbLen0⟩ := hWarmCfg rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv_mu (ts := [i64])
            (fun (wi, ()) mC => wi.toNat ≤ warmCntBV.toNat ∧ PostWarmPred mC)
            (fun (wi, ()) => warmCntBV.toNat - wi.toNat)
            (fun Jl hJl => by
              sym => fsteps_nogrp; tactic =>
                exact ⟨Nat.zero_le _, st0, sb0, hWf0, l0CardPtEq_refl st0,
                  by rw [hPlen0]; decide, hFinInit, hValidInit, hm0⟩)
            (fun Jl (wi, ()) mC ⟨hwiLe, stC, sbC, hWfC, hPtC, hPlenC, hFinC, hValidC, hmC⟩ ih => ?_)
          sym =>
            fsteps_nogrp
            · fstep
              ftactic =>
                have hwiLt : wi.toNat < warmCntBV.toNat := by assumption
                have hwi0 : wi = 0#64 := BitVec.eq_of_toNat_eq (by change wi.toNat = 0; omega)
                have hwc1 : warmCntBV.toNat = 1 := by omega
                subst hwi0
                have hwbLen : warmBetaWs.length = P.p := by rw [hwbLen0, hwc1, Nat.one_mul]
                have h0m : (0#64 : BitVec 64) * pBV * 8#64 = 0#64 := by bv_omega
                have hAddr0 : warmBase + (0#64 : BitVec 64) * pBV * 8#64 = warmBase := by
                  rw [h0m, BitVec.add_zero]
                have hJnext : ∀ m2, PostWarmPred m2 → J () m2 := fun m2 hm2 =>
                  hJ () m2 (by
                    sym =>
                      fsteps_nogrp
                      · tactic => change warmCntBV.toNat - 1 < warmCntBV.toNat - 0; omega
                      · tactic => exact ⟨by change 1 ≤ warmCntBV.toNat; omega, hm2⟩)
                clear hJ
                let Rpr : Mem 64 → Prop :=
                  array64 (stPtr + 72#64)
                    [stC.pPoolPHi, stC.pPoolBeta, stC.pBetaCand, stC.pThetaCand, stC.pRCand,
                     stC.pWork2n, stC.pCjBuf, stC.pGBuf, stC.pCurAssign, stC.pStackBuf, stC.cardK,
                     stC.poolM, stC.poolLen, stC.minDLo, stC.nodesExplored] ⋆
                  array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                  array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
                  array64 stC.pBetaCand sbC.betaCandWs ⋆ array64 stC.pThetaCand sbC.thetaCandWs ⋆
                  array64 stC.pRCand sbC.rCandWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
                  array64 stC.pGBuf sbC.gWs ⋆ array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
                  array (t := i8) stC.pStackBuf sbC.stackBs ⋆ OpaqueFrame Rrest
                have hmCSt : (array64 stPtr stC.toWords ⋆
                    OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                      array64 stC.pPoolPHi sbC.poolPHiWs ⋆ array64 stC.pPoolBeta sbC.poolBetaWs ⋆
                      array64 stC.pBetaCand sbC.betaCandWs ⋆
                      array64 stC.pThetaCand sbC.thetaCandWs ⋆ array64 stC.pRCand sbC.rCandWs ⋆
                      array64 stC.pWork2n sbC.w2nWs ⋆ array64 stC.pCjBuf sbC.cjWs ⋆
                      array64 stC.pGBuf sbC.gWs ⋆ array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
                      array (t := i8) stC.pStackBuf sbC.stackBs ⋆
                      array64 warmBase warmBetaWs ⋆ OpaqueFrame Rrest)) mC := by
                  unfold L0CardStateMem BwenL0CardStateMem at hmC; unfold OpaqueFrame at hmC ⊢
                  simp only [↓reduceIte] at hmC; exact sep_cast hmC (by sep_perm)
                unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmCSt
                simp only [List.cons_append, List.nil_append] at hmCSt
                clear hmC
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hmPrCall : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                        array64 warmBase warmBetaWs ⋆ array64 stC.pWork2n sbC.w2nWs ⋆
                        BwenCertOutMem stPtr stC.cert ⋆ OpaqueFrame Rpr) mC := by
                      have h1 : (BwenL0CardStateMem stPtr stC ⋆
                          (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                            array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                            array64 stC.pPoolPHi sbC.poolPHiWs ⋆
                            array64 stC.pPoolBeta sbC.poolBetaWs ⋆
                            array64 stC.pBetaCand sbC.betaCandWs ⋆
                            array64 stC.pThetaCand sbC.thetaCandWs ⋆
                            array64 stC.pRCand sbC.rCandWs ⋆ array64 stC.pWork2n sbC.w2nWs ⋆
                            array64 stC.pCjBuf sbC.cjWs ⋆ array64 stC.pGBuf sbC.gWs ⋆
                            array (t := i8) stC.pCurAssign sbC.curAssignBs ⋆
                            array (t := i8) stC.pStackBuf sbC.stackBs ⋆
                            array64 warmBase warmBetaWs ⋆ OpaqueFrame Rrest)) mC := by
                        unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                          BwenCertOutStruct.toWords
                        simp only [List.cons_append, List.nil_append]
                        unfold OpaqueFrame at hmCSt; exact hmCSt
                      rw [cardStateMem_split_cert] at h1
                      unfold OpaqueFrame; dsimp only [Rpr]; exact sep_cast h1 (by sep_perm)
                    clear hmCSt
                    refine head_wp_call
                      (vs := (probPtrW, lam0Ptr, warmBase, stC.pWork2n, stPtr, ()))
                      (by change (probPtrW, lam0Ptr, warmBase + 0#64 * pBV * 8#64,
                            stC.pWork2n, stPtr, ()) = _; rw [hAddr0])
                      (hPrimal (probPtrW, lam0Ptr, warmBase, stC.pWork2n, stPtr, ()) mC _ X
                        ⟨ps2, pb2, P, lam0, lam0Ws, warmBetaWs, sbC.w2nWs, stC.cert,
                          OpaqueFrame Rpr, hmPrCall, hValP, hL0P, hlam0L, hwbLen,
                          hWfC.2.2.2.2.2.1, hlamVal, fun okPr w2n' out' m1 hw2n' hm1 hokPr => ?_⟩)
                    let st1 : BwenL0CardStateStruct := { stC with cert := out' }
                    let sb1 : L0CardBufs := { sbC with w2nWs := w2n' }
                    have hWf1 : L0CardBufsWf P.n P.p 1 sb1 :=
                      ⟨hWfC.1, hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1, hWfC.2.2.2.2.1, hw2n',
                        hWfC.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.1, hWfC.2.2.2.2.2.2.2.2.1,
                        hWfC.2.2.2.2.2.2.2.2.2⟩
                    have hPost1 : PostWarmPred m1 := by
                      refine ⟨st1, sb1, hWf1, hPtC, hPlenC, hFinC, hValidC, ?_⟩
                      unfold OpaqueFrame at hm1; dsimp only [Rpr] at hm1
                      simp only [↓reduceIte]
                      unfold L0CardStateMem; rw [cardStateMem_split_cert]
                      exact sep_cast hm1 (by sep_perm)
                    cases okPr
                    · sym => fsteps_nogrp
                    ·
                          obtain ⟨hPHiF, hWbFin, hBox, hObj⟩ := hokPr rfl
                          let β : RVec P.p := fun j => f64ValRat (warmBetaWs.getD j.val 0#64)
                          let Rsupp : Mem 64 → Prop :=
                            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                              BwenL0CardStateMem stPtr st1 ⋆
                              array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                              array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                              array64 st1.pBetaCand sb1.betaCandWs ⋆
                              array64 st1.pThetaCand sb1.thetaCandWs ⋆
                              array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
                              array64 st1.pCjBuf sb1.cjWs ⋆ array64 st1.pGBuf sb1.gWs ⋆
                              array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
                              array (t := i8) st1.pStackBuf sb1.stackBs ⋆ OpaqueFrame Rrest
                          have hm1Supp : (array64 warmBase warmBetaWs ⋆ OpaqueFrame Rsupp) m1 := by
                            unfold OpaqueFrame at hm1 ⊢; dsimp only [Rpr, Rsupp] at hm1 ⊢
                            rw [cardStateMem_split_cert]; exact sep_cast hm1 (by sep_perm)
                          clear hm1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_loop_inv_same (ts := [i64, i64])
                                (fun (supp, j, ()) => j.toNat ≤ P.p ∧
                                  supp.toNat = finCount (fun q : Fin P.p =>
                                    decide (q.val < j.toNat) && (if β q = 0 then false else true)))
                                (fun (_, j, ()) => P.p - j.toNat)
                                (fun Js hJs => by
                                  sym => fsteps_nogrp; tactic =>
                                    exact ⟨Nat.zero_le _, (finCount_range_zero _).symm⟩)
                                (fun Js (supp, j, ()) ⟨hjLe, hsuppEq⟩ ihS => ?_)
                              sym =>
                                fsteps_nogrp
                                · fstep
                                  ftactic =>
                                    have hjLt : j.toNat < P.p := by omega
                                    have hj1 := bv64_add1_toNat j
                                      (by unfold l0CardMaxP at hPpMax; omega)
                                    have hsuppLe : supp.toNat ≤ P.p := by
                                      rw [hsuppEq]; exact finCount_le_card _
                                    have hsupp1 := bv64_add1_toNat supp
                                      (by unfold l0CardMaxP at hPpMax; omega)
                                    have hJsp : ∀ sN : BitVec 64,
                                        sN.toNat = finCount (fun q : Fin P.p =>
                                          decide (q.val < j.toNat + 1) &&
                                            (if β q = 0 then false else true)) →
                                        J (sN, ()) m1 := fun sN hsN =>
                                      hJ (sN, ()) m1 (by
                                        sym =>
                                          fsteps_nogrp
                                          · tactic => rw [hj1]; omega
                                          · tactic => rw [hj1]; exact ⟨by omega, hsN⟩)
                                    clear hJ
                                    have hwbE := getElem_eq_getD warmBetaWs 0#64
                                      (show j.toNat < warmBetaWs.length by omega) rfl
                                    have hbf : f64IsFinite (warmBetaWs[j.toNat]'(by omega)) =
                                        true := hwbE ▸ hWbFin ⟨j.toNat, hjLt⟩
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 := by
                                            dsimp only [β]; rw [← hwbE]
                                            exact (fcmpLeaf_ne_zero_iff hbf).mp (by assumption)
                                          rw [hsupp1, hsuppEq, finCount_range_step _ hjLt]
                                          simp [hnz]
                                      · tactic =>
                                          have hne : fcmpLeaf .ne .d
                                              (warmBetaWs[j.toNat]'(by omega)) 0#64 = false :=
                                            by assumption
                                          have hz : β ⟨j.toNat, hjLt⟩ = 0 := by
                                            dsimp only [β]; rw [← hwbE]
                                            exact Classical.byContradiction fun h0 =>
                                              Bool.noConfusion
                                                (((fcmpLeaf_ne_zero_iff hbf).mpr h0).symm.trans hne)
                                          rw [hsuppEq, finCount_range_step _ hjLt]; simp [hz]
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
                                          have hJins : ∀ m2, PostWarmPred m2 → J () m2 :=
                                            fun m2 hm2 => hJ () m2 (hJnext m2 hm2)
                                          clear hJ
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hCardFeas := hCardImp (by assumption)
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
                                                    array (t := i8) st1.pCurAssign
                                                      sb1.curAssignBs ⋆
                                                    array (t := i8) st1.pStackBuf sb1.stackBs ⋆
                                                    OpaqueFrame Rrest
                                                have hm1Ins : (array64 stPtr st1.toWords ⋆
                                                    array64 st1.pPoolPHi sb1.poolPHiWs ⋆
                                                    array64 st1.pPoolBeta sb1.poolBetaWs ⋆
                                                    array64 warmBase warmBetaWs ⋆
                                                    OpaqueFrame Rins) m1 := by
                                                  unfold OpaqueFrame at hm1Supp ⊢
                                                  dsimp only [Rsupp, Rins] at hm1Supp ⊢
                                                  unfold BwenL0CardStateMem at hm1Supp
                                                  exact sep_cast hm1Supp (by sep_perm)
                                                unfold BwenL0CardStateStruct.toWords
                                                  BwenCertOutStruct.toWords at hm1Ins
                                                simp only [List.cons_append, List.nil_append]
                                                  at hm1Ins
                                                clear hm1Supp
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine head_wp_call
                                                      (vs := (stPtr, warmBase, out'.P_hi, pBV,
                                                        1#64, ()))
                                                      (by change (stPtr,
                                                            warmBase + 0#64 * pBV * 8#64,
                                                            out'.P_hi, pBV, 1#64, ()) = _;
                                                          rw [hAddr0])
                                                      (hPoolIns (stPtr, warmBase, out'.P_hi, pBV,
                                                        1#64, ()) m1 _ X
                                                        ⟨st1, sb1.poolPHiWs, sb1.poolBetaWs,
                                                          warmBetaWs, OpaqueFrame Rins,
                                                          by unfold BwenL0CardStateMem
                                                               BwenL0CardStateStruct.toWords
                                                               BwenCertOutStruct.toWords
                                                             simp only [List.cons_append,
                                                               List.nil_append]
                                                             exact hm1Ins,
                                                          by omega, by omega, by decide, by decide,
                                                          hPlenC, hWf1.1,
                                                          by rw [hpBV]; simpa using hWf1.2.1,
                                                          by rw [hpBV]; exact hwbLen,
                                                          by rw [hpBV]; exact hFinC, hPHiF,
                                                          fun j => hWbFin ⟨j.val, by omega⟩,
                                                          fun retLen pHi' pBeta' m2 hpHi' hpBeta'
                                                            _ hRetLe hFin' hm2 hPoolCase => ?_⟩)
                                                    have hpBeta'' : pBeta'.length = 1 * P.p := by
                                                      rw [hpBV] at hpBeta'; exact hpBeta'
                                                    have hFin'' : PoolWordsFinite P.p retLen.toNat
                                                        pHi' pBeta' := by rwa [hpBV] at hFin'
                                                    have hValid' := pool_valid_of_insert_case
                                                      (M := 1) hpBV hValidC hBox
                                                      hCardFeas hObj hPoolCase
                                                    sym =>
                                                      fsteps_nogrp
                                                      tactic =>
                                                        let sb2 : L0CardBufs :=
                                                          { sb1 with
                                                            poolPHiWs := pHi',
                                                            poolBetaWs := pBeta' }
                                                        refine
                                                          ⟨{ st1 with poolLen := retLen }, sb2,
                                                            ⟨hpHi', hpBeta'', hWf1.2.2.1,
                                                              hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                                                              hWf1.2.2.2.2.2.1, hWf1.2.2.2.2.2.2.1,
                                                              hWf1.2.2.2.2.2.2.2.1,
                                                              hWf1.2.2.2.2.2.2.2.2.1,
                                                              hWf1.2.2.2.2.2.2.2.2.2⟩,
                                                            hPtC, hRetLe, hFin'', hValid', ?_⟩
                                                        unfold OpaqueFrame at hm2
                                                        dsimp only [Rins] at hm2
                                                        simp only [↓reduceIte]
                                                        unfold L0CardStateMem
                                                        exact sep_cast hm2 (by sep_perm)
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

private theorem sa_post_val_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr pBV tol flags kBV maxNodes warmCntBV lam0Ptr
      poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws warmBetaWs pHiW pBetaW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {Rrest : Mem 64 → Prop} {m2 : Mem 64}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec)
    (hpBV : pBV.toNat = P.p) (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hKLe : kBV.toNat ≤ P.p) (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hBudgMax : cardTreeBound P.p kBV.toNat ≤ maxNodes.toNat)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hEffIt : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ l0CardEffLeafIters flags)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags kBV.toNat) β_feas)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ 1 ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hpHiL : pHiW.length = 1) (hpBetaL : pBetaW.length = 1 * P.p)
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
    (hQ : ∀ (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (m' : Mem 64),
      let pHi0 := sbF.poolPHiWs.getD 0 0#64
      let hdrOut : List (BitVec 64) :=
        [1#64, stF.minDLo, pHi0, pHi0, stF.cert.errCode, stF.nodesExplored, 1#64, 1#64]
      L0CardBufsWf P.n P.p 1 sbF →
      stF.pPoolPHi = poolPHiPtr ∧ stF.pPoolBeta = poolBetaPtr ∧
      stF.pBetaCand = bCandPtr ∧ stF.pThetaCand = tCandPtr ∧
      stF.pRCand = rCandPtr ∧ stF.pWork2n = w2nPtr ∧
      stF.pCjBuf = cjPtr ∧ stF.pGBuf = gPtr ∧
      stF.pCurAssign = curAssignPtr ∧ stF.pStackBuf = stackBufPtr →
      stF.poolLen = 1#64 → PoolWordsFinite P.p 1 sbF.poolPHiWs sbF.poolBetaWs →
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
      f64IsFinite stF.minDLo = true → f64IsFinite pHi0 = true →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) 1
        (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs 1) (f64ValRat tol) [] →
      Q (1#64, ()) m') :
    wp Γ Q X (saPostValSub cfgPtr workPtr pBV tol flags kBV 1#64 hasWarm exactCard
      maxNodes warmCntBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr
      rCandPtr cjPtr gPtr curAssignPtr stackBufPtr) m2 := by
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := poolPHiPtr, pPoolBeta := poolBetaPtr, pBetaCand := bCandPtr,
      pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
      pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
      cardK := kBV, poolM := 1#64, poolLen := 0#64, minDLo := ivPInfBits,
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
    unfold OpaqueFrame; dsimp only [Rst]; exact sep_cast hm2 (by sep_perm)
  clear hm2; unfold saPostValSub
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
          unfold L0CardStateMem; dsimp only [stInit, sbInit]; exact sep_cast h1 (by sep_perm)
        unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
        simp only [List.cons_append, List.nil_append]
        dsimp only [stInit, ivNInfBits, ivPInfBits]; framecalc
      · have hCall := sa_warm_comp_wp (X := X) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
          (Rg := Rg) (M_lam0 := M_lam0) (β_feas := β_feas) (maxNodes := maxNodes)
          (warmCntBV := warmCntBV)
          hPrimal hPoolIns hDfsC hpBV hExactEq hValP hL0P hReg rfl rfl hKLe rfl
          ⟨hpHiL, hpBetaL, hbcL, htcL, hrcL, hw2L, hcjL, hgL, hcurL, hstkL⟩
          hlam0L hlamVal htolF htolNN hBudgMax hFloor hEffIt hFeasBox hFeasCard hWarmCfg hmInit
          (fun stF sbF m' hWfF hPtF hLen1 hFinF hm' hMinDF hPHi0F hInv =>
            hQ stF sbF m' hWfF
              ⟨hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1, hPtF.2.2.2.2.2.1,
               hPtF.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.2.1,
               hPtF.2.2.2.2.2.2.2.2.2.1⟩
              hLen1 hFinF
              (by unfold L0CardStateMem at hm'
                  rw [hPtF.1, hPtF.2.1, hPtF.2.2.1, hPtF.2.2.2.1, hPtF.2.2.2.2.1,
                    hPtF.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.1,
                    hPtF.2.2.2.2.2.2.2.2.1, hPtF.2.2.2.2.2.2.2.2.2.1] at hm'
                  dsimp only [stInit] at hm'; exact sep_cast hm' (by sep_perm))
              hMinDF hPHi0F hInv)
        fsplit_wp hCall

public theorem sa_parse2_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr pBV tol flags kBV maxNodes warmCntBV lam0Ptr
      poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs : List UInt8} {pws : List (BitVec 64)} {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {β_feas : RVec P.p}
    {lam0Ws warmBetaWs pHiW pBetaW probW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {RcfgTail : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hProbPtrNe0 : probPtrW ≠ 0#64) (hLamPtrNe0 : lam0Ptr ≠ 0#64)
    (hPws : bytes64 pws = pBs) (hdecP : decodeProbWords pws = some P)
    (hL0P : L0CardValidProb P lam0)
    (hReg : L0CardCompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hpBV : pBV.toNat = P.p) (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hKLe : kBV.toNat ≤ P.p) (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hBudgMax : cardTreeBound P.p kBV.toNat ≤ maxNodes.toNat)
    (hFloor : l0CardCompleteFpFloor Rg M_lam0 < f64ValRat tol)
    (hEffIt : l0CardCompleteIterBound Rg M_lam0 (f64ValRat tol) ≤ l0CardEffLeafIters flags)
    (hFeasBox : P.BoxFeas β_feas)
    (hFeasCard : CardFeas (decodeCardMode flags kBV.toNat) β_feas)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ 1 ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hpHiL : pHiW.length = 1) (hpBetaL : pBetaW.length = 1 * P.p)
    (hpL : probW.length = 13) (hw2L : w2nW.length = 2 * P.n)
    (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n) (hrcL : rcW.length = P.n)
    (hcjL : cjW.length = P.p) (hgL : gW.length = P.p)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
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
    (hQ : ∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m1 : Mem 64),
      hdr'.length = 8 → pHi'.length = 1 → pBeta'.length = 1 * P.p →
      prob'.length = 13 → st'.length = 24 → w2n'.length = 2 * P.n →
      bc'.length = P.p → tc'.length = P.n → rc'.length = P.n → cj'.length = P.p → g'.length = P.p →
      cur'.length = bwenAlign8 P.p → stk'.length = (P.p + 2) * bwenAlign8 P.p →
      (bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdr' ⋆ array64 poolPHiPtr pHi' ⋆ array64 poolBetaPtr pBeta' ⋆
        array64 probPtrW prob' ⋆ array64 stPtr st' ⋆ array64 w2nPtr w2n' ⋆
        array64 bCandPtr bc' ⋆ array64 tCandPtr tc' ⋆ array64 rCandPtr rc' ⋆
        array64 cjPtr cj' ⋆ array64 gPtr g' ⋆
        array (t := i8) curAssignPtr cur' ⋆ array (t := i8) stackBufPtr stk' ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame RcfgTail) m1 →
      hdr'.getD 0 0#64 = 1#64 →
      f64IsFinite (hdr'.getD 1 0#64) = true → f64IsFinite (hdr'.getD 2 0#64) = true →
      f64IsFinite (hdr'.getD 3 0#64) = true →
      hdr'.getD 6 0#64 = 1#64 → hdr'.getD 7 0#64 = 1#64 →
      PoolWordsFinite P.p 1 pHi' pBeta' →
      UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags kBV.toNat) 1
        (decodePool P.p pHi' pBeta' 1) (f64ValRat tol) [] →
      Q (1#64, ()) m1) :
    wp Γ Q X (saParse2Sub probPtr plen cfgPtr workPtr pBV tol flags kBV 1#64 hasWarm exactCard
      maxNodes warmCntBV lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr
      rCandPtr cjPtr gPtr curAssignPtr stackBufPtr) m0 := by
  have hpMod8 : (plen &&& 7#64) = 0#64 := by
    have hL : pBs.length = 8 * pws.length := by rw [← hPws, bytes64_length_eq]
    exact and7_eq_zero_of_mod8 (by omega)
  let Rslab : Mem 64 → Prop :=
    array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
        sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
      array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
      array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
      array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame RcfgTail
  unfold saParse2Sub
  sym =>
    fstep
    ftactic =>
      clear hJ
      refine head_wp_call (vs := (probPtr, plen, probPtrW, ())) rfl
        (hParse (probPtr, plen, probPtrW, ()) m0 _ X
          ⟨pBs, bwenProbStruct_ofWords probW, OpaqueFrame Rslab,
            by unfold BwenProbMem OpaqueFrame; dsimp only [Rslab]
               rw [bwenProbStruct_ofWords_toWords probW hpL]; exact sep_cast hm0 (by sep_perm),
            hpLen.symm, hp60, fun okP2 ps2 m2 hm2 hokP2Comp hokP2 => ?_⟩)
      have hokP2T : okP2 = true := hokP2Comp hProbPtrNe0 hpMod8 ⟨pws, P, hPws, hdecP⟩
      subst hokP2T
      obtain ⟨_, pws2, pb2, _, hPws2, hLay2, _, _⟩ := hokP2 rfl
      have hpwsEq : pws2 = pws := bytes64_inj (hPws2.trans hPws.symm)
      subst hpwsEq
      have hValP : ValidatedProb ps2 pb2 P :=
        Solver.SolveEntry.validatedProb_of_parsed_decode hLay2 hdecP (by rwa [hPws2])
      obtain ⟨Rtail, hCarve0, hUnCarve0⟩ := bwn1_probBuf_split (R := emp) hLay2
      have hCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m →
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m := by
        intro Rf m hm; rw [← hPws2] at hm
        have hm' : ((bytes probPtr (bytes64 pws2) ⋆ BwenProbMem probPtrW ps2 ⋆ emp) ⋆ Rf) m := by
          rw [sep_emp]; exact sep_cast hm (by sep_perm)
        exact sep_cast (sep_mono hCarve0 hm') (by sep_perm)
      have hUnCarveAny : ∀ {Rf : Mem 64 → Prop} {m : Mem 64},
          (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
          (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m := by
        intro Rf m hm
        have hm' : ((ProbMem probPtrW ps2 pb2 ⋆ Rtail) ⋆ Rf) m := sep_cast hm (by sep_perm)
        have hm'' := sep_mono hUnCarve0 hm'
        rw [sep_emp, hPws2] at hm''
        exact sep_cast hm'' (by sep_perm)
      have hm2Carved := hCarveAny hm2
      let RvalRest : Mem 64 → Prop :=
        Rtail ⋆ array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
            sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
          array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
          array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
          array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
          array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame RcfgTail
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call (vs := (probPtrW, lam0Ptr, ())) rfl
            (hValC (probPtrW, lam0Ptr, ()) m2 _ X
              ⟨ps2, pb2, P, lam0, lam0Ws, OpaqueFrame RvalRest,
                by unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, RvalRest] at hm2Carved ⊢
                   exact sep_cast hm2Carved (by sep_perm),
                hProbPtrNe0, hLamPtrNe0, hValP, hL0P, hlam0L, hlamVal, ?_⟩)
          let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
          have hm2Op : OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
                sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
              array64 poolPHiPtr pHiW ⋆ array64 poolBetaPtr pBetaW ⋆
              array64 bCandPtr bcW ⋆ array64 tCandPtr tcW ⋆ array64 rCandPtr rcW ⋆
              array64 w2nPtr w2nW ⋆ array64 cjPtr cjW ⋆ array64 gPtr gW ⋆
              array (t := i8) curAssignPtr curB ⋆ array (t := i8) stackBufPtr stkB ⋆
              (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
              OpaqueFrame Rrest) m2 := by
            unfold OpaqueFrame at hm2Carved ⊢; dsimp only [Rslab, Rrest] at hm2Carved ⊢
            exact sep_cast hm2Carved (by sep_perm)
          clear hm2Carved hm2
          sym =>
            fstep
            ftactic =>
              have hCall := sa_post_val_comp_wp (X := X) (hlo := hlo) (hhi := hhi) (hcurv := hcurv)
                (Rg := Rg) (M_lam0 := M_lam0) (β_feas := β_feas) (maxNodes := maxNodes)
                (warmCntBV := warmCntBV) hPrimal hPoolIns hDfsC hpBV hExactEq hValP hL0P hReg hKLe
                hlam0L hlamVal htolF htolNN hBudgMax hFloor hEffIt hFeasBox hFeasCard hWarmCfg
                hpHiL hpBetaL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
                (by unfold OpaqueFrame at hm2Op; exact hm2Op)
                (fun stF sbF m' hWfF _ hLen1 hFinF hm' hMinDF hPHi0F hInv => by
                  let pHi0 := sbF.poolPHiWs.getD 0 0#64
                  let hdrOut : List (BitVec 64) :=
                    [1#64, stF.minDLo, pHi0, pHi0, stF.cert.errCode, stF.nodesExplored, 1#64, 1#64]
                  unfold OpaqueFrame at hm'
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
                    sep_cast hm' (by sep_perm [OpaqueFrame])
                  have hm'Final : (bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆
                      array64 workPtr hdrOut ⋆ array64 poolPHiPtr sbF.poolPHiWs ⋆
                      array64 poolBetaPtr sbF.poolBetaWs ⋆ array64 probPtrW ps2.toWords ⋆
                      array64 stPtr stF.toWords ⋆ array64 w2nPtr sbF.w2nWs ⋆
                      array64 bCandPtr sbF.betaCandWs ⋆ array64 tCandPtr sbF.thetaCandWs ⋆
                      array64 rCandPtr sbF.rCandWs ⋆ array64 cjPtr sbF.cjWs ⋆
                      array64 gPtr sbF.gWs ⋆ array (t := i8) curAssignPtr sbF.curAssignBs ⋆
                      array (t := i8) stackBufPtr sbF.stackBs ⋆
                      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs
                        else emp) ⋆
                      OpaqueFrame RcfgTail) m' := by
                    have hUn := hUnCarveAny h1
                    unfold BwenProbMem BwenL0CardStateMem at hUn
                    exact sep_cast hUn (by sep_perm)
                  exact hQ hdrOut sbF.poolPHiWs sbF.poolBetaWs ps2.toWords stF.toWords sbF.w2nWs
                    sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs sbF.curAssignBs
                    sbF.stackBs m' rfl hWfF.1 hWfF.2.1 rfl rfl hWfF.2.2.2.2.2.1 hWfF.2.2.1
                    hWfF.2.2.2.1 hWfF.2.2.2.2.1 hWfF.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.1
                    hWfF.2.2.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.2.2 hm'Final
                    rfl hMinDF hPHi0F hPHi0F rfl rfl hFinF hInv)
              fsplit_wp hCall


#assert_std3 sa_parse2_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaTailComp
