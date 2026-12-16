/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.PathEntry`: Byte-Level Entrypoint WP Proofs (`<= std3`)

Verifies BOTH canonical 6-arg `buf2Out` byte entrypoints of `bwen_l0_card_solver.h`:
1. `bwen_l0_card_solve_bytes_wp` (proved in `Proofs/L0Card/SolveBytes.lean`, re-exported here).
2. `bwen_l0_card_path_bytes_wp` against `bwenL0CardPathBytesSpec` (Extension 2 exact
   cardinality path `q = 1..Q` with warm-start continuation and `tol`-monotonicity).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry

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

/-! ## 1. `bwen_l0_card_parse_prob_arena_wp` & `solve_*_wp` (Re-exported from `SolveBytes`) -/

public theorem bwen_l0_card_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0CardParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_card_parse_prob_arena_body xs m Q X :=
  SolveBytes.bwen_l0_card_parse_prob_arena_wp Γ hSz

public theorem bwen_l0_card_solve_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X :=
  SolveBytes.bwen_l0_card_solve_arena_wp Γ hParse hWork hVal hPrimal hPoolIns hDfs

public theorem bwen_l0_card_solve_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_solve_arena" bwenL0CardSolveBytesSpec) :
    ∀ xs m Q X, bwenL0CardSolveBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_bytes_body xs m Q X :=
  SolveBytes.bwen_l0_card_solve_bytes_wp Γ hArena

/-! ## 2. Pure Helpers, 9-Slice Decomposition & Loop Framing Helpers -/

private theorem nat_le_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans h (by decide))

private theorem list_cons_of_len {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ x tl, xs = x :: tl ∧ tl.length = n := by
  cases xs with
  | nil => cases h
  | cons x tl => exact ⟨x, tl, rfl, Nat.succ.inj h⟩

private theorem list_len8_elim {α : Type} (xs : List α) (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  obtain ⟨x0, t1, rfl, h1⟩ := list_cons_of_len h; obtain ⟨x1, t2, rfl, h2⟩ := list_cons_of_len h1
  obtain ⟨x2, t3, rfl, h3⟩ := list_cons_of_len h2; obtain ⟨x3, t4, rfl, h4⟩ := list_cons_of_len h3
  obtain ⟨x4, t5, rfl, h5⟩ := list_cons_of_len h4; obtain ⟨x5, t6, rfl, h6⟩ := list_cons_of_len h5
  obtain ⟨x6, t7, rfl, h7⟩ := list_cons_of_len h6; obtain ⟨x7, t8, rfl, h8⟩ := list_cons_of_len h7
  rw [List.eq_nil_of_length_eq_zero h8]
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private theorem list_len24_elim {α : Type} (xs : List α) (h : xs.length = 24) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
            x18, x19, x20, x21, x22, x23] := by
  have h8 : 8 ≤ xs.length := h ▸ (by decide : 8 ≤ 24)
  have h16 : 8 ≤ (xs.drop 8).length := by rw [List.length_drop, h]; decide
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, ha⟩ :=
    list_len8_elim (xs.take 8) (List.length_take_of_le h8)
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15, hb⟩ :=
    list_len8_elim ((xs.drop 8).take 8) (List.length_take_of_le h16)
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23, hc⟩ :=
    list_len8_elim (xs.drop 16) (by rw [List.length_drop, h])
  have heq : xs = xs.take 8 ++ (xs.drop 8).take 8 ++ xs.drop 16 := by
    rw [List.append_assoc, show xs.drop 16 = (xs.drop 8).drop 8 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [ha, hb, hc] at heq
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
    x18, x19, x20, x21, x22, x23, heq⟩

private theorem bv64_sub1_toNat {x : BitVec 64} (hx : 1 ≤ x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by show (1 : BitVec 64).toNat ≤ x.toNat; exact hx)]; rfl

private c0_subexpr_slice! pathUpperHalf from bwen_l0_card_path_arena_body at []
  cut [k_bw at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, body 0, to_group 1, body 0,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr! pathLowerHalf from bwen_l0_card_path_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr_slice! pTop from pathUpperHalf at []
  cut [k at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! pMidInit from pathUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! pAfterInit from pathUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! pAfterTmp from pathUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr_slice! pBeforeWork from pathLowerHalf at []
  cut [k at [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]]

private c0_subexpr_slice! pPostSlab from pathLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]
  cut [k at [to_group 1]]

private c0_subexpr_slice! pParse2 from pathLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF, to_group 1]
  cut [k at [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! pPostVal from pathLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]
  cut [k at [to_group 1]]

private c0_subexpr! pLoop from pathLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1]

private c0_subexpr! pathStepFailSub from pLoop at
  [body 0, to_jnz 1, jnzT, to_group 1, body 0, to_call "bwen_l0_card_dfs_core", callSkip 1,
   to_group 1, body 0]

private c0_subexpr! pathEpilogueSub from pLoop at
  [body 0, to_jnz 1, jnzF]

private theorem path_body_decomp (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_card_path_arena_body Val Cont (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
      pTop workPtr wlen (
      pMidInit workPtr (
      pAfterInit probPtr plen clen workPtr wlen (fun a104 a192 nBV pBV =>
      pAfterTmp cfgPtr clen workPtr pBV (fun tol flags qBV maxNodes =>
      pBeforeWork wlen nBV pBV qBV (
      pPostSlab cfgPtr workPtr a104 a192 nBV pBV qBV
        (fun lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
            cjPtr gPtr curAssignPtr stackBufPtr =>
      pParse2 probPtr plen workPtr lam0Ptr probPtrW (
      pPostVal flags stPtr w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr
        (fun dfsFlags =>
      pLoop workPtr pBV tol qBV maxNodes lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
        dfsFlags)))))))) := by
  c0_ast_rfl

private theorem path_step_rejoin_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV pHiNew hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb}
    {lam0Ws pHiC pBetaC : List (BitVec 64)}
    {stInit stF : BwenL0CardStateStruct} {sbF : L0CardBufs}
    {Rrest : Mem 64 → Prop} {mF : Mem 64}
    (hsp : sbF.poolPHiWs = [pHiNew])
    (hPtPHi : stF.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stF.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stF.pBetaCand = stInit.pBetaCand) (hPtTC : stF.pThetaCand = stInit.pThetaCand)
    (hPtRC : stF.pRCand = stInit.pRCand) (hPtW2 : stF.pWork2n = stInit.pWork2n)
    (hPtCj : stF.pCjBuf = stInit.pCjBuf) (hPtG : stF.pGBuf = stInit.pGBuf)
    (hPtCur : stF.pCurAssign = stInit.pCurAssign) (hPtStk : stF.pStackBuf = stInit.pStackBuf)
    (hPHiRejoin :
      (array64 (pathPHiPtr + idxBV * 8#64) [pHiNew] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1)))) =
      array64 pathPHiPtr (pHiC.set idxBV.toNat pHiNew))
    (hPBetaRejoin :
      (array64 (pathBetaPtr + idxBV * pBV * 8#64) sbF.poolBetaWs ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p)))) =
      array64 pathBetaPtr
        (pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
          pBetaC.drop (idxBV.toNat * P.p + P.p)))
    (hmF :
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr stF sbF ⋆
        OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
           array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
             (pHiC.drop (idxBV.toNat + 1))) ⋆
          (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
           array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
             (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
          OpaqueFrame Rrest)) mF) :
    (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr stF.toWords ⋆
      OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 pathPHiPtr (pHiC.set idxBV.toNat pHiNew) ⋆
        array64 pathBetaPtr
          (pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
            pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
        array64 stInit.pBetaCand sbF.betaCandWs ⋆ array64 stInit.pThetaCand sbF.thetaCandWs ⋆
        array64 stInit.pRCand sbF.rCandWs ⋆ array64 stInit.pWork2n sbF.w2nWs ⋆
        array64 stInit.pCjBuf sbF.cjWs ⋆ array64 stInit.pGBuf sbF.gWs ⋆
        array (t := i8) stInit.pCurAssign sbF.curAssignBs ⋆
        array (t := i8) stInit.pStackBuf sbF.stackBs ⋆ OpaqueFrame Rrest)) mF := by
  unfold L0CardStateMem BwenL0CardStateMem at hmF
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk, hsp] at hmF
  unfold OpaqueFrame at hmF ⊢
  rw [← hPHiRejoin, ← hPBetaRejoin]
  exact sep_cast hmF (by ac_rfl)

private theorem path_warm_rejoin_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {Q : Nat}
    {lam0Ws pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64)}
    {curC stkC : List (BitVec 8)} {stInit stMid : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hpHiL : pHiC.length = Q) (hpBetaL : pBetaC.length = Q * P.p)
    (hidxPos : 0 < idxBV.toNat) (hidxLtQ : idxBV.toNat < Q)
    (hpBV : pBV.toNat = P.p) (hQMax : Q ≤ l0CardMaxP) (hPMax : P.p ≤ l0CardMaxP)
    (hPtPHi : stMid.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stMid.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stMid.pBetaCand = stInit.pBetaCand) (hPtTC : stMid.pThetaCand = stInit.pThetaCand)
    (hPtRC : stMid.pRCand = stInit.pRCand) (hPtW2 : stMid.pWork2n = stInit.pWork2n)
    (hPtCj : stMid.pCjBuf = stInit.pCjBuf) (hPtG : stMid.pGBuf = stInit.pGBuf)
    (hPtCur : stMid.pCurAssign = stInit.pCurAssign) (hPtStk : stMid.pStackBuf = stInit.pStackBuf)
    (hmSt1 :
      let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
      let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
      (BwenL0CardStateMem stPtr { stMid with poolLen := 1#64 } ⋆
        OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 pathPHiPtr (pHiC.set idxBV.toNat pHiPrev) ⋆
          array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
          array64 (pathBetaPtr + idxBV * pBV * 8#64) prevRow ⋆
          array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
          array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
            (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
          array64 stInit.pBetaCand bcC ⋆ array64 stInit.pThetaCand tcC ⋆
          array64 stInit.pRCand rcC ⋆ array64 stInit.pWork2n w2nC ⋆
          array64 stInit.pCjBuf cjC ⋆ array64 stInit.pGBuf gC ⋆
          array (t := i8) stInit.pCurAssign curC ⋆
          array (t := i8) stInit.pStackBuf stkC ⋆ OpaqueFrame Rrest)) m1) :
    let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
    let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
    let sbD : L0CardBufs :=
      { poolPHiWs := [pHiPrev], poolBetaWs := prevRow, betaCandWs := bcC,
        thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
        curAssignBs := curC, stackBs := stkC }
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr { stMid with poolLen := 1#64 } sbD ⋆
      OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1))) ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
        OpaqueFrame Rrest)) m1 := by
  dsimp only at hmSt1 ⊢
  unfold OpaqueFrame at hmSt1 ⊢
  have hPHi1 := array64_slot_rejoin (base := pathPHiPtr) (ws := pHiC) (aBV := idxBV)
    (v := pHiC.getD (idxBV.toNat - 1) 0#64) hpHiL hidxLtQ hQMax
  rw [← hPHi1.2.2] at hmSt1
  have hMerge := array64_take_adj_merge (base := pathBetaPtr) (ws := pBetaC) (idxBV := idxBV)
    (pBV := pBV) hpBetaL hidxPos hidxLtQ hpBV hQMax hPMax
  unfold L0CardStateMem; dsimp only
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk] at hmSt1 ⊢
  rw [← hMerge]
  exact sep_cast hmSt1 (by ac_rfl)

private theorem path_q1_init_mem {workPtr lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
    idxBV pBV hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {Q : Nat}
    {lam0Ws pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64)}
    {curC stkC : List (BitVec 8)} {stInit stMid : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m1 : Mem 64}
    (hpHiL : pHiC.length = Q) (hpBetaL : pBetaC.length = Q * P.p)
    (hidxLtQ : idxBV.toNat < Q) (hpBV : pBV.toNat = P.p)
    (hQMax : Q ≤ l0CardMaxP) (hPMax : P.p ≤ l0CardMaxP)
    (hPtPHi : stMid.pPoolPHi = pathPHiPtr + idxBV * 8)
    (hPtPBeta : stMid.pPoolBeta = pathBetaPtr + idxBV * pBV * 8)
    (hPtBC : stMid.pBetaCand = stInit.pBetaCand) (hPtTC : stMid.pThetaCand = stInit.pThetaCand)
    (hPtRC : stMid.pRCand = stInit.pRCand) (hPtW2 : stMid.pWork2n = stInit.pWork2n)
    (hPtCj : stMid.pCjBuf = stInit.pCjBuf) (hPtG : stMid.pGBuf = stInit.pGBuf)
    (hPtCur : stMid.pCurAssign = stInit.pCurAssign) (hPtStk : stMid.pStackBuf = stInit.pStackBuf)
    (hmSt0 :
      (BwenL0CardStateMem stPtr { stMid with poolLen := 0#64 } ⋆
        OpaqueFrame (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
          array64 stInit.pBetaCand bcC ⋆ array64 stInit.pThetaCand tcC ⋆
          array64 stInit.pRCand rcC ⋆ array64 stInit.pWork2n w2nC ⋆
          array64 stInit.pCjBuf cjC ⋆ array64 stInit.pGBuf gC ⋆
          array (t := i8) stInit.pCurAssign curC ⋆ array (t := i8) stInit.pStackBuf stkC ⋆
          OpaqueFrame Rrest)) m1) :
    let sbD : L0CardBufs :=
      { poolPHiWs := [pHiC.getD idxBV.toNat 0#64],
        poolBetaWs := (pBetaC.drop (idxBV.toNat * P.p)).take P.p,
        betaCandWs := bcC, thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC,
        cjWs := cjC, gWs := gC, curAssignBs := curC, stackBs := stkC }
    (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      L0CardStateMem stPtr { stMid with poolLen := 0#64 } sbD ⋆
      OpaqueFrame (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        (array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
         array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
           (pHiC.drop (idxBV.toNat + 1))) ⋆
        (array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
         array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
           (pBetaC.drop (idxBV.toNat * P.p + P.p))) ⋆
        OpaqueFrame Rrest)) m1 := by
  dsimp only; unfold OpaqueFrame at hmSt0 ⊢
  rw [array64_slot_split_eq (aBV := idxBV) hpHiL hidxLtQ hQMax,
    array64_row_split_eq (aBV := idxBV) (pBV := pBV) hpBetaL hidxLtQ hpBV hQMax hPMax] at hmSt0
  unfold L0CardStateMem; dsimp only
  rw [hPtPHi, hPtPBeta, hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk] at hmSt0 ⊢
  exact sep_cast hmSt0 (by ac_rfl)

private theorem list_eq_of_getD_eq {xs ys : List (BitVec 64)} {n : Nat}
    (hx : xs.length = n) (hy : ys.length = n)
    (heq : ∀ k : Nat, k < n → xs.getD k 0#64 = ys.getD k 0#64) : xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro k hk1 hk2
  have h1 := heq k (hx ▸ hk1)
  rw [← getElem_eq_getD xs 0#64 hk1 rfl, ← getElem_eq_getD ys 0#64 hk2 rfl] at h1
  exact h1

/-! ## 3. Bottom-Up WP Lemmas for `bwen_l0_card_path_bytes` -/

private theorem path_step_fail_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {workPtr stPtr idxBV totalNodes' hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {stF : BwenL0CardStateStruct} {Rfail : Mem 64 → Prop} {mF : Mem 64}
    (hmF : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 stPtr stF.toWords ⋆ OpaqueFrame Rfail) mF)
    (hQ : ∀ m' : Mem 64,
      (array64 workPtr [0#64, idxBV, hw2, hw3, stF.cert.errCode, totalNodes', hw6, hw7] ⋆
        array64 stPtr stF.toWords ⋆ OpaqueFrame Rfail) m' →
      Qpost (0#64, ()) m') :
    wp Γ Qpost X (pathStepFailSub workPtr stPtr idxBV totalNodes') mF := by
  unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append] at hmF
  unfold pathStepFailSub
  sym =>
    fsteps
    tactic =>
      unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
      simp only [List.cons_append, List.nil_append]; framecalc

private theorem path_epilogue_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {workPtr qBV pathPHiPtr totalNodes hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {pHiC : List (BitVec 64)} {Rexit : Mem 64 → Prop} {mL : Mem 64}
    (hQ1 : 1 ≤ qBV.toNat) (hpHiL : pHiC.length = qBV.toNat)
    (hmExit : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 pathPHiPtr pHiC ⋆ OpaqueFrame Rexit) mL)
    (hQ : ∀ m' : Mem 64,
      let hdrOk : List (BitVec 64) :=
        [1#64, qBV, pHiC[0]'(hpHiL.symm ▸ hQ1),
         pHiC[(qBV - 1).toNat]'(by
           rw [bv64_sub1_toNat hQ1, hpHiL]; exact Nat.sub_lt hQ1 (by decide)),
         0#64, totalNodes, hw6, hw7]
      (array64 workPtr hdrOk ⋆ array64 pathPHiPtr pHiC ⋆ OpaqueFrame Rexit) m' →
      Qpost (1#64, ()) m') :
    wp Γ Qpost X (pathEpilogueSub workPtr qBV pathPHiPtr totalNodes) mL := by
  have hQm1 : (qBV - 1).toNat = qBV.toNat - 1 := bv64_sub1_toNat hQ1
  unfold pathEpilogueSub
  sym =>
    fsteps
    tactic => framecalc

private def copyF64LoopExpr (prevPtr curPtr pBV : Val i64)
    (kAfter : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js =>
      Blocks.cons
        (fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var p.fst, Arg.var pBV, ())⟩
            fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p2 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var curPtr, Arg.var p2.fst, ())⟩ fun p3 =>
             Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 8, ())⟩ fun p4 =>
             Expr.let_ ⟨OpCode.add i64, (Arg.var prevPtr, Arg.var p4.fst, ())⟩ fun p5 =>
             Expr.load f64 (Arg.var p5.fst) fun ld =>
             Expr.store (Arg.var ld) (Arg.var p3.fst)
               (Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p6 =>
                Expr.jump Js.fst (Arg.var p6.fst, ())))
            kAfter)
        Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem path_copy_f64_loop_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {prevPtr curPtr pBV : BitVec 64} {prevRow curRow0 : List (BitVec 64)}
    {RcopyLoop : Mem 64 → Prop} {kAfter : Expr Val Cont [i64]} {m0 : Mem 64}
    (hpMax : pBV.toNat ≤ l0CardMaxP)
    (hPrevL : prevRow.length = pBV.toNat) (hCur0L : curRow0.length = pBV.toNat)
    (hm0 : (array64 prevPtr prevRow ⋆ array64 curPtr curRow0 ⋆ OpaqueFrame RcopyLoop) m0)
    (hk : ∀ mC : Mem 64,
      (array64 prevPtr prevRow ⋆ array64 curPtr prevRow ⋆ OpaqueFrame RcopyLoop) mC →
      wp Γ Qpost X kAfter mC) :
    wp Γ Qpost X (copyF64LoopExpr prevPtr curPtr pBV kAfter) m0 := by
  unfold copyF64LoopExpr
  refine wp_loop_inv_mu (ts := [i64])
    (fun (j, ()) mC =>
      j.toNat ≤ pBV.toNat ∧
      ∃ curRow : List (BitVec 64), curRow.length = pBV.toNat ∧
        (∀ k : Nat, k < j.toNat → curRow.getD k 0#64 = prevRow.getD k 0#64) ∧
        (array64 prevPtr prevRow ⋆ array64 curPtr curRow ⋆ OpaqueFrame RcopyLoop) mC)
    (fun (j, ()) => pBV.toNat - j.toNat)
    (fun Jc hJc => ?_) (fun Jc (j, ()) mC hInvC ihC => ?_)
  · sym =>
      fsteps_nogrp
      tactic => exact ⟨Nat.zero_le _, curRow0, hCur0L, fun k hk => by simp at hk, hm0⟩
  · rcases hInvC with ⟨hjLe, curRow, hCurL, hCurEq, hmC⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          have hjLt : j.toNat < pBV.toNat := by assumption
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            bv64_add1_toNat j (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpMax (by decide)))
          rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
      · tactic =>
          have hjLt : j.toNat < pBV.toNat := by assumption
          have hj1 : (j + 1).toNat = j.toNat + 1 :=
            bv64_add1_toNat j (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpMax (by decide)))
          refine ⟨by rw [hj1]; exact hjLt,
            curRow.set j.toNat (prevRow[j.toNat]'(hPrevL.symm ▸ hjLt)),
            by rw [List.length_set, hCurL], fun k hk => ?_, by framecalc⟩
          rw [hj1] at hk
          rw [list_set_getD_eq curRow 0#64 j.toNat k _ (hCurL.symm ▸ hjLt)]
          by_cases hkj : k = j.toNat
          · subst hkj; simp only [↓reduceIte]
            exact getElem_eq_getD prevRow 0#64 (hPrevL.symm ▸ hjLt) rfl
          · simp only [hkj, ↓reduceIte]
            exact hCurEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
      · tactic =>
          have hjGe : pBV.toNat ≤ j.toNat := Nat.le_of_not_lt (by assumption)
          have hCurIsPrev : curRow = prevRow :=
            list_eq_of_getD_eq hCurL hPrevL (fun k hk => hCurEq k (Nat.lt_of_lt_of_le hk hjGe))
          subst hCurIsPrev; exact hk mC hmC

private def setPoolLenJumpExpr (stPtr : Val i64) (v : BitVec 64)
    (Jd : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var stPtr, Arg.imm 168, ())⟩ fun p =>
  Expr.store (t := i64) (Arg.imm v) (Arg.var p.fst) (Expr.jump Jd ())

private theorem set_pool_len_jump_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {stPtr v : BitVec 64} {stMid : BwenL0CardStateStruct} {R : Mem 64 → Prop}
    {Jd : Cont []} {m0 : Mem 64}
    (hm0 : (BwenL0CardStateMem stPtr stMid ⋆ OpaqueFrame R) m0)
    (hJd : ∀ m1, (BwenL0CardStateMem stPtr { stMid with poolLen := v } ⋆ OpaqueFrame R) m1 →
      Jd () m1) :
    wp Γ Qpost X (setPoolLenJumpExpr stPtr v Jd) m0 := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm0
  simp only [List.cons_append, List.nil_append] at hm0
  unfold setPoolLenJumpExpr
  sym =>
    fsteps_nogrp
    tactic =>
      unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
      simp only [List.cons_append, List.nil_append]; assumption

private theorem path_loop_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {workPtr pBV tol qBV maxNodes lam0Ptr pathPHiPtr pathBetaPtr probPtrW stPtr
      stepFlags hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws pHiW pBetaW w2nW bcW tcW rcW cjW gW : List (BitVec 64)}
    {curB stkB : List (BitVec 8)} {stInit : BwenL0CardStateStruct}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hpBV : pBV.toNat = P.p)
    (hStepMode : ∀ q : Nat, decodeCardMode stepFlags q = .atMost q)
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hQ1 : 1 ≤ qBV.toNat) (hQP : qBV.toNat ≤ P.p)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpHiL : pHiW.length = qBV.toNat) (hpBetaL : pBetaW.length = qBV.toNat * P.p)
    (hw2L : w2nW.length = 2 * P.n) (hbcL : bcW.length = P.p) (htcL : tcW.length = P.n)
    (hrcL : rcW.length = P.n) (hcjL : cjW.length = P.p) (hgL : gW.length = P.p)
    (hcurL : curB.length = bwenAlign8 P.p) (hstkL : stkB.length = (P.p + 2) * bwenAlign8 P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem stPtr stInit ⋆
      array64 pathPHiPtr pHiW ⋆ array64 pathBetaPtr pBetaW ⋆
      array64 stInit.pBetaCand bcW ⋆ array64 stInit.pThetaCand tcW ⋆
      array64 stInit.pRCand rcW ⋆ array64 stInit.pWork2n w2nW ⋆
      array64 stInit.pCjBuf cjW ⋆ array64 stInit.pGBuf gW ⋆
      array (t := i8) stInit.pCurAssign curB ⋆ array (t := i8) stInit.pStackBuf stkB ⋆
      OpaqueFrame Rrest) m0)
    (hQ : ∀ (rc : BitVec 64)
      (hdr' pHi' pBeta' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
      (cur' stk' : List (BitVec 8)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      hdr'.length = 8 → pHi'.length = qBV.toNat → pBeta'.length = qBV.toNat * P.p →
      st'.length = 24 → w2n'.length = 2 * P.n → bc'.length = P.p →
      tc'.length = P.n → rc'.length = P.n → cj'.length = P.p → g'.length = P.p →
      cur'.length = bwenAlign8 P.p → stk'.length = (P.p + 2) * bwenAlign8 P.p →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr hdr' ⋆ array64 stPtr st' ⋆
        array64 pathPHiPtr pHi' ⋆ array64 pathBetaPtr pBeta' ⋆
        array64 stInit.pBetaCand bc' ⋆ array64 stInit.pThetaCand tc' ⋆
        array64 stInit.pRCand rc' ⋆ array64 stInit.pWork2n w2n' ⋆
        array64 stInit.pCjBuf cj' ⋆ array64 stInit.pGBuf g' ⋆
        array (t := i8) stInit.pCurAssign cur' ⋆ array (t := i8) stInit.pStackBuf stk' ⋆
        OpaqueFrame Rrest) m' →
      (rc = 1#64 →
        hdr'.getD 0 0#64 = 1#64 ∧ hdr'.getD 1 0#64 = qBV ∧
        hdr'.getD 6 0#64 = hw6 ∧ hdr'.getD 7 0#64 = hw7 ∧
        PoolWordsFinite P.p qBV.toNat pHi' pBeta' ∧
        UnifiedL0CardPathCertified P lam0 qBV.toNat (f64ValRat tol)
          (fun q => f64ValRat (pHi'.getD (q - 1) 0#64))
          (fun q j => f64ValRat (pBeta'.getD ((q - 1) * P.p + j.val) 0#64))) →
      Qpost (rc, ()) m') :
    wp Γ Qpost X (pLoop workPtr pBV tol qBV maxNodes lam0Ptr pathPHiPtr pathBetaPtr
      probPtrW stPtr stepFlags) m0 := by
  have hPMax : P.p ≤ l0CardMaxP := hL0P.2.2.1
  have hQMax : qBV.toNat ≤ l0CardMaxP := Nat.le_trans hQP hPMax
  let Rbufs8 (w2n bc tc rc cj g : List (BitVec 64)) (cur stk : List (BitVec 8)) : Mem 64 → Prop :=
    array64 stInit.pBetaCand bc ⋆ array64 stInit.pThetaCand tc ⋆ array64 stInit.pRCand rc ⋆
      array64 stInit.pWork2n w2n ⋆ array64 stInit.pCjBuf cj ⋆ array64 stInit.pGBuf g ⋆
      array (t := i8) stInit.pCurAssign cur ⋆ array (t := i8) stInit.pStackBuf stk ⋆
      OpaqueFrame Rrest
  let LoopInv : Tup Val [i64, i64] → Mem 64 → Prop := fun (_totalNodes, q, ()) mL =>
    1 ≤ q.toNat ∧ q.toNat ≤ qBV.toNat + 1 ∧
    ∃ (pHiC pBetaC w2nC bcC tcC rcC cjC gC : List (BitVec 64))
      (curC stkC : List (BitVec 8)) (stC : BwenL0CardStateStruct),
      pHiC.length = qBV.toNat ∧ pBetaC.length = qBV.toNat * P.p ∧
      w2nC.length = 2 * P.n ∧ bcC.length = P.p ∧ tcC.length = P.n ∧ rcC.length = P.n ∧
      cjC.length = P.p ∧ gC.length = P.p ∧
      curC.length = bwenAlign8 P.p ∧ stkC.length = (P.p + 2) * bwenAlign8 P.p ∧
      stC.pBetaCand = stInit.pBetaCand ∧ stC.pThetaCand = stInit.pThetaCand ∧
      stC.pRCand = stInit.pRCand ∧ stC.pWork2n = stInit.pWork2n ∧
      stC.pCjBuf = stInit.pCjBuf ∧ stC.pGBuf = stInit.pGBuf ∧
      stC.pCurAssign = stInit.pCurAssign ∧ stC.pStackBuf = stInit.pStackBuf ∧
      PoolWordsFinite P.p (q.toNat - 1) pHiC pBetaC ∧
      UnifiedL0CardPathCertified P lam0 (q.toNat - 1) (f64ValRat tol)
        (fun k => f64ValRat (pHiC.getD (k - 1) 0#64))
        (fun k j => f64ValRat (pBetaC.getD ((k - 1) * P.p + j.val) 0#64)) ∧
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        BwenL0CardStateMem stPtr stC ⋆ array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
        Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC) mL
  unfold pLoop
  refine wp_loop_inv_mu (ts := [i64, i64]) LoopInv (fun (_, q, ()) => qBV.toNat + 1 - q.toNat)
    (fun Jl hJl => ?_) (fun Jl (totalNodes, q, ()) mL hInv ihL => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        have h1BV : (1 : BitVec 64).toNat = 1 := rfl
        refine ⟨by decide, by rw [h1BV]; exact Nat.le_succ_of_le hQ1, pHiW, pBetaW, w2nW, bcW, tcW,
          rcW, cjW, gW, curB, stkB, stInit, hpHiL, hpBetaL, hw2L, hbcL, htcL, hrcL, hcjL, hgL,
          hcurL, hstkL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun a ha => by rw [h1BV] at ha; exact absurd ha (Nat.not_lt_zero _),
          fun k hk1 hk2 => by rw [h1BV] at hk2; exact absurd (Nat.le_trans hk1 hk2) (by decide),
          by dsimp only [Rbufs8]; exact sep_cast hm0 (by fperm)⟩
  · rcases hInv with ⟨hq1, hqLe, pHiC, pBetaC, w2nC, bcC, tcC, rcC, cjC, gC, curC, stkC, stC,
      hpHiL', hpBetaL', hw2L', hbcL', htcL', hrcL', hcjL', hgL', hcurL', hstkL',
      hPtBC, hPtTC, hPtRC, hPtW2, hPtCj, hPtG, hPtCur, hPtStk, hFinPrev, hCertPrev, hmL⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hqLeQ : q.toNat ≤ qBV.toNat := by assumption
          let idxBV : BitVec 64 := q - 1
          have hidxNat : idxBV.toNat = q.toNat - 1 := bv64_sub1_toNat hq1
          have hidxLtQ : idxBV.toNat < qBV.toNat :=
            hidxNat ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hq1 (by decide)) hqLeQ
          have hq1Nat : (q + 1).toNat = q.toNat + 1 :=
            bv64_add1_toNat q (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqLeQ 1)
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right hQMax 1) (by decide)))
          let RstOut : Mem 64 → Prop :=
            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              array64 pathPHiPtr pHiC ⋆ array64 pathBetaPtr pBetaC ⋆
              Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
          have hmLSt : (array64 stPtr stC.toWords ⋆ OpaqueFrame RstOut) mL := by
            unfold OpaqueFrame; dsimp only [RstOut]; unfold BwenL0CardStateMem at hmL
            exact sep_cast hmL (by ac_rfl)
          unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmLSt
          simp only [List.cons_append, List.nil_append] at hmLSt
          clear hmL
          sym =>
            fsteps_nogrp
            ftactic =>
              let stMid : BwenL0CardStateStruct :=
                { stC with
                  pPoolPHi := pathPHiPtr + idxBV * 8
                  pPoolBeta := pathBetaPtr + idxBV * pBV * 8
                  cardK := q, poolM := 1#64 }
              refine wp_with_mem (P := BwenL0CardStateMem stPtr stMid ⋆ OpaqueFrame RstOut)
                (by unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                      BwenCertOutStruct.toWords
                    simp only [List.cons_append, List.nil_append]
                    dsimp only [stMid, idxBV]; assumption)
                (fun mMid hmMid => ?_)
              let RslotPHi : Mem 64 → Prop :=
                array64 pathPHiPtr (pHiC.take idxBV.toNat) ⋆
                array64 (pathPHiPtr + BitVec.ofNat 64 (8 * (idxBV.toNat + 1)))
                  (pHiC.drop (idxBV.toNat + 1))
              let RslotBeta : Mem 64 → Prop :=
                array64 pathBetaPtr (pBetaC.take (idxBV.toNat * P.p)) ⋆
                array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
                  (pBetaC.drop (idxBV.toNat * P.p + P.p))
              let RstepFrame : Mem 64 → Prop :=
                array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                RslotPHi ⋆ RslotBeta ⋆ OpaqueFrame Rrest
              let PreDfsPred : Mem 64 → Prop := fun mD =>
                ∃ (poolLenBit pHiSlot : BitVec 64) (rowSlot : List (BitVec 64)),
                  let stD : BwenL0CardStateStruct := { stMid with poolLen := poolLenBit }
                  let sbD : L0CardBufs :=
                    { poolPHiWs := [pHiSlot], poolBetaWs := rowSlot, betaCandWs := bcC,
                      thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
                      curAssignBs := curC, stackBs := stkC }
                  poolLenBit.toNat ≤ 1 ∧ rowSlot.length = P.p ∧
                  PoolWordsFinite P.p poolLenBit.toNat [pHiSlot] rowSlot ∧
                  UnifiedTopMPoolValid P lam0 (decodeCardMode stepFlags q.toNat) 1
                    (decodePool P.p [pHiSlot] rowSlot poolLenBit.toNat) ∧
                  (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0CardStateMem stPtr stD sbD ⋆ OpaqueFrame RstepFrame) mD
              refine wp_join0 PreDfsPred (fun _ mD hmD => ?_) (fun Jd hJd => ?_)
              · rcases hmD with ⟨poolLenBit, pHiSlot, rowSlot, hPlenD, hRowL, hFinD, hValD, hmD'⟩
                let stD : BwenL0CardStateStruct := { stMid with poolLen := poolLenBit }
                let sbD : L0CardBufs :=
                  { poolPHiWs := [pHiSlot], poolBetaWs := rowSlot, betaCandWs := bcC,
                    thetaCandWs := tcC, rCandWs := rcC, w2nWs := w2nC, cjWs := cjC, gWs := gC,
                    curAssignBs := curC, stackBs := stkC }
                refine head_wp_call
                  (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, stepFlags, ())) rfl
                  (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, stepFlags, ()) mD _ X
                    ⟨ps2, pb2, P, lam0, lam0Ws, stD, sbD, 1, OpaqueFrame RstepFrame, hmD',
                      hValP, hL0P, by decide, by unfold l0CardMaxM; decide, rfl,
                      Nat.le_trans hqLeQ hQP, hPlenD,
                      ⟨rfl, by simp [sbD, hRowL], hbcL', htcL', hrcL', hw2L', hcjL', hgL',
                        hcurL', hstkL'⟩,
                      hlam0L, hlamVal, htolF, htolNN, hFinD, hValD,
                      fun stepOk stF sbF mF hWfF hPtF hPlenF hFinF hmF hStepOk => ?_⟩)
                have hpHi1 : sbF.poolPHiWs.length = 1 := hWfF.1
                rcases hsp : sbF.poolPHiWs with _ | ⟨pHiNew, _ | ⟨_, _⟩⟩ <;> simp [hsp] at hpHi1
                have hpBetaRowL : sbF.poolBetaWs.length = P.p := by
                  have := hWfF.2.1; simp at this; exact this
                obtain ⟨hpHiC'L, hpHiC'Get, hPHiRejoin⟩ :=
                  array64_slot_rejoin (base := pathPHiPtr) (ws := pHiC) (aBV := idxBV)
                    (v := pHiNew) hpHiL' hidxLtQ hQMax
                obtain ⟨hpBetaC'L, hpBetaC'Get, hPBetaRejoin⟩ :=
                  array64_row_rejoin (base := pathBetaPtr) (ws := pBetaC) (rowNew := sbF.poolBetaWs)
                    (aBV := idxBV) (pBV := pBV) hpBetaL' hpBetaRowL hidxLtQ hpBV hQMax hPMax
                let pHiC' := pHiC.set idxBV.toNat pHiNew
                let pBetaC' := pBetaC.take (idxBV.toNat * P.p) ++ sbF.poolBetaWs ++
                  pBetaC.drop (idxBV.toNat * P.p + P.p)
                have hPtBC' : stF.pBetaCand = stInit.pBetaCand := hPtF.2.2.1.trans hPtBC
                have hPtTC' : stF.pThetaCand = stInit.pThetaCand := hPtF.2.2.2.1.trans hPtTC
                have hPtRC' : stF.pRCand = stInit.pRCand := hPtF.2.2.2.2.1.trans hPtRC
                have hPtW2' : stF.pWork2n = stInit.pWork2n := hPtF.2.2.2.2.2.1.trans hPtW2
                have hPtCj' : stF.pCjBuf = stInit.pCjBuf := hPtF.2.2.2.2.2.2.1.trans hPtCj
                have hPtG' : stF.pGBuf = stInit.pGBuf := hPtF.2.2.2.2.2.2.2.1.trans hPtG
                have hPtCur' : stF.pCurAssign = stInit.pCurAssign :=
                  hPtF.2.2.2.2.2.2.2.2.1.trans hPtCur
                have hPtStk' : stF.pStackBuf = stInit.pStackBuf :=
                  hPtF.2.2.2.2.2.2.2.2.2.1.trans hPtStk
                let RafterStep : Mem 64 → Prop :=
                  ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                    array64 pathPHiPtr pHiC' ⋆ array64 pathBetaPtr pBetaC' ⋆
                    Rbufs8 sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs
                      sbF.cjWs sbF.gWs sbF.curAssignBs sbF.stackBs
                have hmFPack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                    array64 stPtr stF.toWords ⋆ OpaqueFrame RafterStep) mF := by
                  have h1 := path_step_rejoin_mem hsp hPtF.1 hPtF.2.1 hPtBC' hPtTC' hPtRC' hPtW2'
                    hPtCj' hPtG' hPtCur' hPtStk' hPHiRejoin hPBetaRejoin hmF
                  dsimp only [RafterStep, Rbufs8, pHiC', pBetaC']
                  exact sep_cast h1 (by ac_rfl)
                unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmFPack
                simp only [List.cons_append, List.nil_append] at hmFPack
                clear hmF hmD' hmMid hmLSt
                sym =>
                  fsteps_nogrp
                  fstep
                  ftactic =>
                    have hJfail : J () mF := by
                      apply hJ () mF
                      have hmFUnf : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                          array64 stPtr stF.toWords ⋆ OpaqueFrame RafterStep) mF := by
                        unfold BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
                        simp only [List.cons_append, List.nil_append]; exact hmFPack
                      have hCallFail := path_step_fail_wp (Γ := Γ) (X := X) (idxBV := idxBV)
                        (totalNodes' := totalNodes + stF.nodesExplored) hmFUnf
                        (fun m' hm' => by
                          let hdrFail : List (BitVec 64) :=
                            [0#64, idxBV, hw2, hw3, stF.cert.errCode,
                             totalNodes + stF.nodesExplored, hw6, hw7]
                          refine hQ 0#64 hdrFail pHiC' pBetaC' stF.toWords sbF.w2nWs sbF.betaCandWs
                            sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs sbF.curAssignBs
                            sbF.stackBs m' (Or.inl rfl) rfl hpHiC'L hpBetaC'L rfl
                            hWfF.2.2.2.2.2.1 hWfF.2.2.1 hWfF.2.2.2.1 hWfF.2.2.2.2.1
                            hWfF.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.1 hWfF.2.2.2.2.2.2.2.2.1
                            hWfF.2.2.2.2.2.2.2.2.2 ?_ (fun h => by cases h)
                          unfold OpaqueFrame at hm'; dsimp only [RafterStep, Rbufs8] at hm'
                          exact sep_cast hm' (by ac_rfl))
                      fsplit_wp hCallFail
                    clear hJ
                    cases stepOk
                    · sym => fsteps_nogrp
                    · sym =>
                        fsteps_nogrp
                        · tactic =>
                            rw [hq1Nat]
                            exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hqLeQ) (Nat.lt_succ_self _)
                        · tactic =>
                            have hPlen1 : stF.poolLen = 1#64 := by assumption
                            have hInv1 := (hStepOk rfl).2.2
                            rw [hStepMode q.toNat, hsp, hPlen1] at hInv1
                            have hFin1 : PoolWordsFinite P.p 1 [pHiNew] sbF.poolBetaWs := by
                              rw [hsp, hPlen1] at hFinF; exact hFinF
                            obtain ⟨hFinNext, hCertNext⟩ := path_step_preserve_certified
                              (pHiC' := pHiC') (pBetaC' := pBetaC') hq1 hqLeQ
                              (by dsimp only [pHiC']; rw [hidxNat] at hpHiC'Get ⊢; exact hpHiC'Get)
                              (by dsimp only [pBetaC']; rw [hidxNat] at hpBetaC'Get ⊢
                                  exact hpBetaC'Get)
                              hFinPrev hCertPrev hFin1 hInv1
                            refine ⟨by rw [hq1Nat]; exact Nat.le_add_left 1 q.toNat,
                              by rw [hq1Nat]; exact Nat.add_le_add_right hqLeQ 1,
                              pHiC', pBetaC', sbF.w2nWs, sbF.betaCandWs, sbF.thetaCandWs,
                              sbF.rCandWs, sbF.cjWs, sbF.gWs, sbF.curAssignBs, sbF.stackBs, stF,
                              hpHiC'L, hpBetaC'L, hWfF.2.2.2.2.2.1, hWfF.2.2.1, hWfF.2.2.2.1,
                              hWfF.2.2.2.2.1, hWfF.2.2.2.2.2.2.1, hWfF.2.2.2.2.2.2.2.1,
                              hWfF.2.2.2.2.2.2.2.2.1, hWfF.2.2.2.2.2.2.2.2.2,
                              hPtBC', hPtTC', hPtRC', hPtW2', hPtCj', hPtG', hPtCur', hPtStk',
                              by rw [hq1Nat, Nat.add_sub_cancel]; exact hFinNext,
                              by rw [hq1Nat, Nat.add_sub_cancel]; exact hCertNext, ?_⟩
                            unfold OpaqueFrame at hmFPack; dsimp only [RafterStep] at hmFPack
                            unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords
                              BwenCertOutStruct.toWords
                            simp only [List.cons_append, List.nil_append]
                            exact sep_cast hmFPack (by ac_rfl)
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine set_pool_len_jump_wp hmMid (fun m1 hm1 => hJd m1 ?_)
                      refine ⟨0#64, pHiC.getD idxBV.toNat 0#64,
                        (pBetaC.drop (idxBV.toNat * P.p)).take P.p,
                        by decide, row_take_len hpBetaL' hidxLtQ,
                        fun a ha => by simp at ha,
                        by rw [hStepMode q.toNat]
                           exact unifiedL0_topm_empty_valid P lam0 (.atMost q.toNat) 1,
                        path_q1_init_mem hpHiL' hpBetaL' hidxLtQ hpBV hQMax hPMax rfl rfl
                          hPtBC hPtTC hPtRC hPtW2 hPtCj hPtG hPtCur hPtStk
                          (by dsimp only [RstOut, Rbufs8] at hm1
                              unfold OpaqueFrame at hm1 ⊢; exact sep_cast hm1 (by ac_rfl))⟩
                  · ftactic =>
                      have hqNe1 : q ≠ 1#64 := by assumption
                      have hqGe2 : 2 ≤ q.toNat := by
                        have hne1 : q.toNat ≠ 1 := fun h1 => hqNe1 (BitVec.eq_of_toNat_eq h1)
                        exact Nat.lt_of_le_of_ne hq1 (Ne.symm hne1)
                      have hidxPos : 0 < idxBV.toNat :=
                        hidxNat ▸ Nat.sub_pos_of_lt hqGe2
                      have hidxM1LtQ : idxBV.toNat - 1 < qBV.toNat :=
                        Nat.lt_trans (Nat.sub_lt hidxPos (by decide)) hidxLtQ
                      have hqM2Eq : q.toNat - 2 = idxBV.toNat - 1 := by
                        rw [hidxNat, Nat.sub_sub]
                      have hqM2Lt : q.toNat - 2 < pHiC.length :=
                        hpHiL'.symm ▸ (hqM2Eq.symm ▸ hidxM1LtQ)
                      let prevRow := (pBetaC.drop ((idxBV.toNat - 1) * P.p)).take P.p
                      let curRow0 := (pBetaC.drop (idxBV.toNat * P.p)).take P.p
                      have hPrevRowL : prevRow.length = P.p := row_take_len hpBetaL' hidxM1LtQ
                      have hCurRow0L : curRow0.length = P.p := row_take_len hpBetaL' hidxLtQ
                      have hAdjSplit := array64_adj_rows_split_eq (base := pathBetaPtr)
                        (ws := pBetaC) (posBV := idxBV) (pBV := pBV) hpBetaL' hidxPos hidxLtQ
                        hpBV hQMax hPMax
                      let RcopyRest : Mem 64 → Prop :=
                        ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                          BwenL0CardStateMem stPtr stMid ⋆
                          array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
                          array64 (pathBetaPtr + BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
                            (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
                          Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
                      have hmPreCopy : (array64 pathPHiPtr pHiC ⋆
                          array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
                          array64 (pathBetaPtr + idxBV * pBV * 8#64) curRow0 ⋆
                          OpaqueFrame RcopyRest) mMid := by
                        dsimp only [RstOut, RcopyRest, prevRow, curRow0] at hmMid ⊢
                        unfold OpaqueFrame at hmMid ⊢
                        rw [hAdjSplit] at hmMid; exact sep_cast hmMid (by ac_rfl)
                      clear hmMid hmLSt
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let pHiPrev := pHiC.getD (idxBV.toNat - 1) 0#64
                          let pHiC1 := pHiC.set idxBV.toNat pHiPrev
                          have hSetEq :
                              pHiC.set (q.toNat - 1) (pHiC[q.toNat - 2]'hqM2Lt) = pHiC1 := by
                            dsimp only [pHiC1, pHiPrev]
                            rw [hidxNat, getElem_eq_getD pHiC 0#64 hqM2Lt (hidxNat ▸ hqM2Eq)]
                          let RcopyLoop : Mem 64 → Prop :=
                            array64 pathPHiPtr pHiC1 ⋆ OpaqueFrame RcopyRest
                          refine wp_with_mem
                            (P := array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
                              array64 (pathBetaPtr + idxBV * pBV * 8#64) curRow0 ⋆
                              OpaqueFrame RcopyLoop)
                            (by dsimp only [RcopyLoop]; unfold OpaqueFrame
                                suffices h1 : (array64 pathPHiPtr
                                    (pHiC.set (q.toNat - 1) (pHiC[q.toNat - 2]'hqM2Lt)) ⋆
                                    array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
                                    array64 (pathBetaPtr + idxBV * pBV * 8#64) curRow0 ⋆
                                    OpaqueFrame RcopyRest) _ by
                                  rw [hSetEq] at h1; exact sep_cast h1 (by ac_rfl)
                                framecalc)
                            (fun mCp0 hmCopy0 => ?_)
                          refine path_copy_f64_loop_wp (hpBV.symm ▸ hPMax)
                            (hPrevRowL.trans hpBV.symm) (hCurRow0L.trans hpBV.symm) hmCopy0
                            (fun mC hmC => ?_)
                          let Rst1 : Mem 64 → Prop :=
                            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
                              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
                              array64 pathPHiPtr pHiC1 ⋆
                              array64 (pathBetaPtr + (idxBV - 1#64) * pBV * 8#64) prevRow ⋆
                              array64 (pathBetaPtr + idxBV * pBV * 8#64) prevRow ⋆
                              array64 pathBetaPtr (pBetaC.take ((idxBV.toNat - 1) * P.p)) ⋆
                              array64 (pathBetaPtr +
                                  BitVec.ofNat 64 (8 * (idxBV.toNat * P.p + P.p)))
                                (pBetaC.drop (idxBV.toNat * P.p + P.p)) ⋆
                              Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
                          have hmForLen1 : (BwenL0CardStateMem stPtr stMid ⋆
                              OpaqueFrame Rst1) mC := by
                            dsimp only [RcopyLoop, RcopyRest, Rst1, idxBV] at hmC ⊢
                            unfold OpaqueFrame at hmC ⊢
                            exact sep_cast hmC (by ac_rfl)
                          refine set_pool_len_jump_wp hmForLen1 (fun m1 hm1 => hJd m1 ?_)
                          obtain ⟨hFinW, hValW⟩ := path_warm_prev_valid (q := q.toNat)
                            hqGe2 hFinPrev hCertPrev
                          refine ⟨1#64, pHiPrev, prevRow, by decide, hPrevRowL,
                            by simpa [pHiPrev, prevRow, hidxNat] using hFinW,
                            by rw [hStepMode q.toNat]
                               simpa [pHiPrev, prevRow, hidxNat] using hValW,
                            path_warm_rejoin_mem hpHiL' hpBetaL' hidxPos hidxLtQ
                              hpBV hQMax hPMax rfl rfl hPtBC hPtTC hPtRC hPtW2 hPtCj
                              hPtG hPtCur hPtStk
                              (by dsimp only [Rst1, Rbufs8, pHiC1, pHiPrev, prevRow] at hm1
                                  unfold OpaqueFrame at hm1 ⊢; exact sep_cast hm1 (by ac_rfl))⟩
      · ftactic =>
          have hqGtQ : qBV.toNat < q.toNat := Nat.lt_of_not_ge (by assumption)
          have hqEq : q.toNat = qBV.toNat + 1 := Nat.le_antisymm hqLe hqGtQ
          have hqM1 : q.toNat - 1 = qBV.toNat := by rw [hqEq, Nat.add_sub_cancel]
          rw [hqM1] at hFinPrev hCertPrev
          let Rexit : Mem 64 → Prop :=
            ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              BwenL0CardStateMem stPtr stC ⋆ array64 pathBetaPtr pBetaC ⋆
              Rbufs8 w2nC bcC tcC rcC cjC gC curC stkC
          have hmExit : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              array64 pathPHiPtr pHiC ⋆ OpaqueFrame Rexit) mL := by
            unfold OpaqueFrame; dsimp only [Rexit]; exact sep_cast hmL (by ac_rfl)
          clear hmL
          have hCallEp := path_epilogue_wp (Γ := Γ) (X := X) (totalNodes := totalNodes)
            hQ1 hpHiL' hmExit (fun m' hm' => by
              let hdrOk : List (BitVec 64) :=
                [1#64, qBV, pHiC[0]'(hpHiL'.symm ▸ hQ1),
                 pHiC[(qBV - 1).toNat]'(by
                   rw [bv64_sub1_toNat hQ1, hpHiL']; exact Nat.sub_lt hQ1 (by decide)),
                 0#64, totalNodes, hw6, hw7]
              refine hQ 1#64 hdrOk pHiC pBetaC stC.toWords w2nC bcC tcC rcC cjC gC curC stkC m'
                (Or.inr rfl) rfl hpHiL' hpBetaL' rfl hw2L' hbcL' htcL' hrcL' hcjL' hgL' hcurL'
                hstkL' ?_ (fun _ => ⟨rfl, rfl, rfl, rfl, hFinPrev, hCertPrev⟩)
              unfold OpaqueFrame at hm'; dsimp only [Rexit, Rbufs8] at hm'
              unfold BwenL0CardStateMem at hm'; exact sep_cast hm' (by ac_rfl))
          fsplit_wp hCallEp

private theorem path_post_val_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {flags stPtr w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr stackBufPtr
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {Rst : Mem 64 → Prop} {m2 : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hm2 : (array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
      sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      OpaqueFrame Rst) m2)
    (hk : ∀ (mInit : Mem 64),
      let stInit : BwenL0CardStateStruct :=
        { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                    rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                    screenedCount := 0#64, errCode := 0#64 }
          pPoolPHi := sw9, pPoolBeta := sw10, pBetaCand := bCandPtr,
          pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
          pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
          cardK := sw19, poolM := sw20, poolLen := sw21, minDLo := sw22, nodesExplored := sw23 }
      (BwenL0CardStateMem stPtr stInit ⋆ OpaqueFrame Rst) mInit →
      wp Γ Qpost X (k (flags &&& ~~~8#64)) mInit) :
    wp Γ Qpost X (pPostVal flags stPtr w2nPtr bCandPtr tCandPtr rCandPtr cjPtr gPtr curAssignPtr
      stackBufPtr k) m2 := by
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := sw9, pPoolBeta := sw10, pBetaCand := bCandPtr,
      pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
      pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
      cardK := sw19, poolM := sw20, poolLen := sw21, minDLo := sw22, nodesExplored := sw23 }
  unfold pPostVal
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hk _ ?_
      unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
      simp only [List.cons_append, List.nil_append]
      dsimp only [stInit, ivNInfBits, ivPInfBits]; framecalc

private theorem path_parse2_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr plen workPtr lam0Ptr probPtrW
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {n p : Nat} {pBs : List UInt8} {pws1 lam0Ws probW : List (BitVec 64)}
    {Rother : Mem 64 → Prop} {m0 : Mem 64} {k : Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hPws1 : bytes64 pws1 = pBs)
    (hnEq1 : (pws1.getD 2 0#64).toNat = n) (hpEq1 : (pws1.getD 3 0#64).toNat = p)
    (hlam0L : lam0Ws.length = p) (hpL : probW.length = 13)
    (hm0 : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) m0)
    (hErr : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) m1 →
      Qpost (0#64, ()) m1)
    (hk : ∀ (ps2 : BwenProbStruct) (pb2 : ProbBufs) (pws2 : List (BitVec 64))
      (P : UnifiedProb) (lam0 : RVec P.p) (Rtail : Mem 64 → Prop) (m2 : Mem 64),
      bytes64 pws2 = pBs → ParsedProbLayout probPtr pws2 ps2 pb2 →
      ValidatedProb ps2 pb2 P → L0CardValidProb P lam0 → P.n = n → P.p = p →
      (∀ j : Fin P.p,
        f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j) →
      (∀ {Rf : Mem 64 → Prop} {m : Mem 64},
        (ProbMem probPtrW ps2 pb2 ⋆ Rtail ⋆ Rf) m →
        (bytes probPtr pBs ⋆ BwenProbMem probPtrW ps2 ⋆ Rf) m) →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        Rtail ⋆ OpaqueFrame Rother) m2 →
      wp Γ Qpost X k m2) :
    wp Γ Qpost X (pParse2 probPtr plen workPtr lam0Ptr probPtrW k) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let Rslab : Mem 64 → Prop := array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    unfold OpaqueFrame; dsimp only [Rslab, hdrW]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold pParse2
  sym =>
    fstep
    ftactic =>
      have hJbad : ∀ (prob' : List (BitVec 64)) (m1 : Mem 64),
          prob'.length = 13 →
          (bytes probPtr pBs ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rslab) m1 → J () m1 := by
        intro prob' m1 hp' hm1
        unfold OpaqueFrame at hm1; dsimp only [Rslab] at hm1
        let Rjb : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ array64 lam0Ptr lam0Ws ⋆ array64 probPtrW prob' ⋆ OpaqueFrame Rother
        have hm1Pack : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
            OpaqueFrame Rjb) m1 := by
          unfold OpaqueFrame; dsimp only [Rjb, hdrW] at *; exact sep_cast hm1 (by ac_rfl)
        clear hm1
        apply hJ () m1
        sym =>
          fsteps
          tactic =>
            let hdrErr : List (BitVec 64) := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]
            refine hErr prob' _ hp' ?_
            suffices h1 : (array64 workPtr hdrErr ⋆ OpaqueFrame Rjb) _ by
              unfold OpaqueFrame at h1; dsimp only [Rjb] at h1; exact sep_cast h1 (by ac_rfl)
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
      let RvalRest : Mem 64 → Prop := Rtail ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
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
          have hm2Val : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
              array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
              Rtail ⋆ OpaqueFrame Rother) m2 := by
            unfold OpaqueFrame at hm2Carved; dsimp only [Rslab, hdrW] at hm2Carved
            exact sep_cast hm2Carved (by ac_rfl)
          clear hm2Carved
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hk ps2 pb2 pws2 P lam0 Rtail m2 hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal
                hUnCarveAny hm2Val

private theorem path_post_slab_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr a104 a192 nBV pBV qBV : BitVec 64}
    {pBs cBs wBsCur : List UInt8} {cws hdrNP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hQ1 : 1 ≤ qBV.toNat) (hQP : qBV.toNat ≤ pBV.toNat)
    (hwGeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hhdrCurEq : wBsCur.take bwenOutHdrBytes = bytes64 hdrNP)
    (hhdr6 : hdrNP.getD 6 0#64 = nBV) (hhdr7 : hdrNP.getD 7 0#64 = pBV)
    (hcwsB : bytes64 cws = cBs) (hcwsL : cws.length = 4 + pBV.toNat)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0)
    (hk : ∀ (hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64)
      (pHiW pBetaW probW w2nW bcW tcW rcW cjW gW : List (BitVec 64))
      (curB stkB : List (BitVec 8)) (tailB : List UInt8),
      let n := nBV.toNat; let p := pBV.toNat; let Q := qBV.toNat
      let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
      let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
      let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
      let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
      let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
      let oG := oCj + p * 8; let oCur := oG + p * 8
      let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
      let lam0Ws := cws.drop 4
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      hw6 = nBV → hw7 = pBV → lam0Ws.length = p →
      pHiW.length = Q → pBetaW.length = Q * p → probW.length = 13 →
      w2nW.length = 2 * n → bcW.length = p → tcW.length = n → rcW.length = n →
      cjW.length = p → gW.length = p → curB.length = stride → stkB.length = (p + 2) * stride →
      bytes cfgPtr cBs = (array64 cfgPtr (cws.take 4) ⋆ array64 (cfgPtr + 32#64) lam0Ws) →
      (∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
        (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → pHi'.length = Q → pBeta'.length = Q * p → prob'.length = 13 →
        st'.length = 24 → w2n'.length = 2 * n → bc'.length = p → tc'.length = n →
        rc'.length = n → cj'.length = p → g'.length = p → cur'.length = stride →
        stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8, wBs'.length = wBsCur.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * Q) = bytes64 pHi' ∧
          (wBs'.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * p)) = bytes64 pBeta' ∧
          bytes workPtr wBs' =
            (array64 workPtr hdr' ⋆ array64 (workPtr + BitVec.ofNat 64 oPHi) pHi' ⋆
              array64 (workPtr + BitVec.ofNat 64 oPBeta) pBeta' ⋆
              array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
              array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
              array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
              array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
              array64 (workPtr + BitVec.ofNat 64 oCj) cj' ⋆
              array64 (workPtr + BitVec.ofNat 64 oG) g' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
              bytes (workPtr + BitVec.ofNat 64 oEnd) tailB)) →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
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
        OpaqueFrame RcfgTail) m0 →
      wp Γ Qpost X (k (cfgPtr + 32#64) (workPtr + BitVec.ofNat 64 oPHi)
        (workPtr + BitVec.ofNat 64 oPBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCj)
        (workPtr + BitVec.ofNat 64 oG) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)) m0) :
    wp Γ Qpost X (pPostSlab cfgPtr workPtr a104 a192 nBV pBV qBV k) m0 := by
  subst ha104 ha192
  let n := nBV.toNat; let p := pBV.toNat; let Q := qBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  have hp16k : p ≤ 16384 := hpM
  have hcws8Le : 8 * cws.length ≤ 2 ^ 64 := by
    rw [hcwsL]; exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 4)) (by decide)
  have hcwsGe4 : 4 ≤ cws.length := hcwsL.symm ▸ Nat.le_add_right 4 p
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 cfgPtr (cws.take 4) ⋆ array64 (cfgPtr + 32#64) (cws.drop 4)) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcws8Le,
      array64_split_at cfgPtr cws 4 hcwsGe4]
  let lam0Ws := cws.drop 4
  have hlam0L : lam0Ws.length = p := by
    dsimp only [lam0Ws, p]; rw [List.length_drop, hcwsL, Nat.add_sub_cancel_left]
  obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
    hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, hHdrB,
    hSlabSplit, hSlabRejoin⟩ :=
    l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 8)
      hn1 hnM hp1 hpM hQ1 (Or.inr ⟨by decide, hQP⟩) hwGeNeed hw60 hwMod8
  have hHdrEqNP : hdrW = hdrNP := bytes64_inj (hHdrB.trans hhdrCurEq)
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrW hhL
  have hw6Eq : hw6 = nBV := by rw [← hHdrEqNP] at hhdr6; exact hhdr6
  have hw7Eq : hw7 = pBV := by rw [← hHdrEqNP] at hhdr7; exact hhdr7
  obtain ⟨sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13, sw14, sw15,
    sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23, rfl⟩ := list_len24_elim stW hstL
  unfold pPostSlab
  sym =>
    fsteps_nogrp
    ftactic =>
      have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (slotsBV := qBV) hnM hpM
        (Nat.le_trans hQP hpM)
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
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
          OpaqueFrame RcfgTail) m0 := by
        unfold OpaqueFrame; dsimp only [RcfgTail]
        rw [hSlabSplit, hCfgSplit] at hm0
        dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
          oEnd, stride, n, p, Q, lam0Ws] at hm0 ⊢
        exact sep_cast hm0 (by fperm)
      rw [hOffEqs.1, hOffEqs.2.1, hOffEqs.2.2.1, hOffEqs.2.2.2.1, hOffEqs.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.2.2]
      exact hk hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
        sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23
        pHiW pBetaW probW w2nW bcW tcW rcW cjW gW curB stkB tailB
        hw6Eq hw7Eq hlam0L hpHiL hpBetaL hpL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
        hCfgSplit hSlabRejoin hm0Pack

private theorem path_before_work_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen nBV pBV qBV : BitVec 64}
    {pBs cBs wBs : List UInt8} {cws hdrNP tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hwLen : wBs.length = wlen.toNat) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwGe168 : 168 ≤ wBs.length) (hQP : qBV.toNat ≤ pBV.toNat)
    (hcwsB : bytes64 cws = cBs) (hcLenEq : BitVec.ofNat 64 cBs.length = 32#64 + pBV * 8#64)
    (hhdrL : hdrNP.length = 8) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrNP ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (wBsCur : List UInt8),
      wBsCur.length = wBs.length → wBsCur.take bwenOutHdrBytes = bytes64 hdrNP →
      1 ≤ nBV.toNat → nBV.toNat ≤ bwenMaxDim → 1 ≤ pBV.toNat → pBV.toNat ≤ l0CardMaxP →
      bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≤ wBsCur.length →
      cws.length = 4 + pBV.toNat →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m1 →
      wp Γ Qpost X k m1) :
    wp Γ Qpost X (pBeforeWork wlen nBV pBV qBV k) m1 := by
  obtain ⟨hwCurL, hTakeHdr, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
    hhdrL htmpL hwGe168 hw60
  let wBsCur : List UInt8 := bytes64 hdrNP ++ bytes64 tmpP ++ wBs.drop 168
  have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m1 := by
    rw [hEqW]; exact sep_cast hm1 (by ac_rfl)
  have hRet0 : Qpost (0#64, ()) m1 :=
    hQ 0#64 wBsCur m1 hwCurL (Or.inl rfl) hmCur (fun h => by cases h)
  unfold pBeforeWork
  sym =>
    fcall hWork
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hNeedNe0 : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≠ 0 := by
          intro h0
          have hne : BitVec.ofNat 64
              (bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8) ≠ 0#64 := by assumption
          rw [h0] at hne; exact hne rfl
        have hn1 : 1 ≤ nBV.toNat := Nat.pos_of_ne_zero fun h =>
          hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inl h))
        have hp1 : 1 ≤ pBV.toNat := Nat.pos_of_ne_zero fun h =>
          hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inl h)))
        have hnM : nBV.toNat ≤ bwenMaxDim := Nat.le_of_not_lt fun h =>
          hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have hpM : pBV.toNat ≤ l0CardMaxP := Nat.le_of_not_lt fun h =>
          hNeedNe0 (bwenL0CardWorkBytes_eq_zero_of_bad
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        have hNeedLt64 : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 < 2 ^ 64 :=
          Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM (Nat.le_trans hQP hpM)) (by decide)
        have hwLeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 ≤ wBs.length := by
          have h1 : bwenL0CardWorkBytes nBV.toNat pBV.toNat qBV.toNat 8 % 2 ^ 64 ≤
              wlen.toNat := by assumption
          rw [Nat.mod_eq_of_lt hNeedLt64, ← hwLen] at h1; exact h1
        have hcwsL : cws.length = 4 + pBV.toNat := by
          have hc8 : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
          have h2 := congrArg BitVec.toNat hcLenEq
          have hp16k : pBV.toNat ≤ 16384 := hpM
          have hp8Lt : pBV.toNat * 8 < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
          have h32p8Lt : 32 + pBV.toNat * 8 < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) (by decide)
          have h8_4p : 8 * (4 + pBV.toNat) = 32 + pBV.toNat * 8 := by
            rw [Nat.mul_add 8 4 pBV.toNat, Nat.mul_comm 8 pBV.toNat]
          rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
            show (32#64 : BitVec 64).toNat = 32 from rfl,
            show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_trans hc60 (by decide)),
            Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, hc8, ← h8_4p] at h2
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h2
        exact hk wBsCur hwCurL hTakeHdr hn1 hnM hp1 hpM (hwCurL.symm ▸ hwLeNeed) hcwsL hmCur

private theorem path_after_tmp_parse_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr clen workPtr : BitVec 64}
    {pBs cBs wBs : List UInt8} {cws : List (BitVec 64)} {ps1 : BwenProbStruct}
    {R : Mem 64 → Prop} {mNP : Mem 64}
    {k : Val f64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hcLen : cBs.length = clen.toNat) (hw60 : wBs.length < 2 ^ 60) (hwGe168 : 168 ≤ wBs.length)
    (hCfgHdr : bytes cfgPtr cBs =
      (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
        array64 (cfgPtr + 32#64) (cws.drop 4)))
    (hmNP : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, ps1.n, ps1.p] ⋆
      array64 (workPtr + 64#64) ps1.toWords ⋆
      array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) mNP)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (maxNodes : BitVec 64),
      let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let qBV := cws.getD 3 0#64
      let hdrNP := [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
      (flags &&& 13#64) = 8#64 → ((flags >>> 8) &&& 255#64) = 1#64 →
      1 ≤ qBV.toNat → qBV.toNat ≤ ps1.p.toNat →
      BitVec.ofNat 64 cBs.length = 32#64 + ps1.p * 8#64 →
      f64IsFinite tol = true → 0 ≤ f64ValRat tol →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr hdrNP ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) mNP →
      wp Γ Qpost X (k tol flags qBV maxNodes) mNP) :
    wp Γ Qpost X (pAfterTmp cfgPtr clen workPtr ps1.p k) mNP := by
  let Rcf : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
  let hdrNP : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  unfold pAfterTmp
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJbadCfg : J () mNP := by
        let RcfgErr : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
            array64 (workPtr + 64#64) ps1.toWords ⋆
            bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
        have hmErr : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf,
            0#64, ps1.n, ps1.p] ⋆ OpaqueFrame RcfgErr) mNP := by
          dsimp only [Rcf, RcfgErr] at hmNP ⊢; unfold OpaqueFrame at hmNP ⊢
          rw [hCfgHdr]; exact sep_cast hmNP (by ac_rfl)
        apply hJ () mNP
        clear hmNP
        sym =>
          fsteps
          tactic =>
            let hErr : List (BitVec 64) :=
              [0#64, 0#64, ivPInfBits, ivPInfBits, 1#64, 0#64, ps1.n, ps1.p]
            obtain ⟨hlen', _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
              (hdr := hErr) (tmpP := ps1.toWords) rfl rfl hwGe168 hw60
            refine hQ 0#64 _ _ hlen' (Or.inl rfl) ?_ (fun h => by cases h)
            suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame RcfgErr) _ by
              unfold OpaqueFrame at h1; dsimp only [RcfgErr] at h1
              rw [hEq]; exact sep_cast h1 (by ac_rfl)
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
            have hFlags13 : (cws.getD 2 0#64 &&& 13#64) = 8#64 := by assumption
            have hPoolM1 : ((cws.getD 2 0#64 >>> 8) &&& 255#64) = 1#64 := by assumption
            have hQ1 : 1 ≤ (cws.getD 3 0#64).toNat := Nat.pos_of_ne_zero fun h0 => by
              have hne : cws.getD 3 0#64 ≠ 0#64 := by assumption
              exact hne (BitVec.eq_of_toNat_eq (by simpa using h0))
            have hQP : (cws.getD 3 0#64).toNat ≤ ps1.p.toNat := Nat.le_of_not_lt (by assumption)
            have hClenEq : BitVec.ofNat 64 cBs.length = 32#64 + ps1.p * 8#64 := by
              have h1 : clen = 32#64 + ps1.p * 8#64 := by assumption
              rw [hcLen, BitVec.ofNat_toNat]; exact h1
            have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                array64 workPtr hdrNP ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) mNP := by
              unfold OpaqueFrame at hmNP; dsimp only [Rcf, hdrNP] at hmNP ⊢
              rw [hCfgHdr]; exact sep_cast hmNP (by ac_rfl)
            have hJmax : ∀ maxNodes : BitVec 64, J (maxNodes, ()) mNP := fun maxNodes =>
              hJ (maxNodes, ()) mNP
                (hk maxNodes hFlags13 hPoolM1 hQ1 hQP hClenEq htolF htolNN hmAfter)
            clear hJ hmNP hmAfter
            sym => fsteps_nogrp

private theorem path_after_init_hdr_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwGe64 : 64 ≤ wBs.length)
    (hm0 : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (ps1 : BwenProbStruct) (pws1 cws : List (BitVec 64)) (mNP : Mem 64),
      168 ≤ wBs.length → bytes64 pws1 = pBs →
      ps1.n = pws1.getD 2 0#64 → ps1.p = pws1.getD 3 0#64 → bytes64 cws = cBs →
      bytes cfgPtr cBs =
        (array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
          array64 (cfgPtr + 32#64) (cws.drop 4)) →
      (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆
        array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
        OpaqueFrame (bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) mNP →
      wp Γ Qpost X (k 104#64 192#64 ps1.n ps1.p) mNP) :
    wp Γ Qpost X (pAfterInit probPtr plen clen workPtr wlen k) m0 := by
  let initHdr : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0 : Qpost (0#64, ()) m0 := by
    obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
      (hdr := initHdr) rfl hwGe64 hw60
    refine hQ 0#64 _ m0 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
  unfold pAfterInit
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hwGe168 : 168 ≤ wBs.length := hwLen ▸ (by assumption)
        have hcGe32 : 32 ≤ cBs.length := hcLen ▸ Nat.le_of_not_lt (by assumption)
        have hcMod8 : cBs.length % 8 = 0 := hcLen ▸ toNat_mod8_of_and7 clen (by assumption)
        obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ :=
          split_work_tmp_prob (workPtr := workPtr) hwGe168 hw60
        obtain ⟨cws, _, _, hcwsB, hCfgHdr⟩ :=
          split_cfg_hdr4 (cfgPtr := cfgPtr) hcGe32 hcMod8 hc60
        have hmParse1 :
            (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
              (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
                bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
          rw [hTmpSplit] at hm0; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
        clear hm0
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
          have hm1W : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf,
              0#64, 0#64, 0#64] ⋆ OpaqueFrame Rtp1) m1 := by
            dsimp only [Rtp1, Rtp, initHdr] at *; unfold OpaqueFrame at *
            exact sep_cast hm1 (by ac_rfl)
          clear hm1
          sym =>
            fsteps
            tactic =>
              let hErr : List (BitVec 64) :=
                [0#64, 0#64, ivPInfBits, ivPInfBits, 1#64, 0#64, 0#64, 0#64]
              obtain ⟨hlen', _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
                (hdr := hErr) (tmpP := ps1.toWords) rfl rfl hwGe168 hw60
              refine hQ 0#64 _ _ hlen' (Or.inl rfl) ?_ (fun h => by cases h)
              suffices h1 : (array64 workPtr hErr ⋆ OpaqueFrame Rtp1) _ by
                dsimp only [Rtp1, Rtp] at h1; unfold OpaqueFrame at h1
                rw [hEq]; exact sep_cast h1 (by ac_rfl)
              dsimp only [hErr]; framecalc
        obtain ⟨_, pws1, _, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
        let Rcf : Mem 64 → Prop :=
          bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
            bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
        have hm1Read :
            (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf,
                0#64, 0#64, 0#64] ⋆
              array64 (workPtr + 64#64) ps1.toWords ⋆
              array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
              OpaqueFrame Rcf) m1 := by
          unfold OpaqueFrame; dsimp only [Rcf, initHdr] at hm1 ⊢; rw [hCfgHdr] at hm1
          exact sep_cast hm1 (by ac_rfl)
        unfold BwenProbStruct.toWords at hm1Read
        clear hm1
        sym =>
          fsteps_nogrp
          fstep; fsteps_nogrp
          ftactic =>
            refine wp_join0 (fun mNP => (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits,
                bwenErrBadBuf, 0#64, ps1.n, ps1.p] ⋆
              array64 (workPtr + 64#64) ps1.toWords ⋆
              array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
              OpaqueFrame Rcf) mNP)
              (fun _ mNP hmNP =>
                hk ps1 pws1 cws mNP hwGe168 hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1
                  hcwsB hCfgHdr hmNP)
              (fun J hJ => ?_)
            sym =>
              fsteps_nogrp
              tactic =>
                unfold BwenProbStruct.toWords; dsimp only [ivPInfBits, bwenErrBadBuf]
                exact sep_cast (by assumption) (by ac_rfl)

private theorem path_mid_init_hdr_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr h4 h5 h6 h7 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64} {k : Expr Val Cont [i64]}
    (hm0 : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) m0)
    (hk : ∀ mNext,
      (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext →
      wp Γ Qpost X k mNext) :
    wp Γ Qpost X (pMidInit workPtr k) m0 := by
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  unfold pMidInit
  sym =>
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mNext => (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mNext)
        (fun _ mNext hmNext => ?_) (fun J hJ => ?_)
      · have hmNext' : (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits,
            bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
            bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext := by
          unfold OpaqueFrame at hmNext; dsimp only [Rh0, initHdr] at hmNext
          exact sep_cast hmNext (by ac_rfl)
        exact hk mNext hmNext'
      · sym =>
          fsteps_nogrp
          tactic => dsimp only [initHdr, ivPInfBits, bwenErrBadBuf]; assumption

private theorem path_top_wp {Γ : Env} {Qpost : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64} {k : Expr Val Cont [i64]}
    (hwLen : wlen.toNat = wBs.length) (hw60 : wBs.length < 2 ^ 60)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardPathBytesWitness pBs cBs wOut) →
      Qpost (rc, ()) m')
    (hk : ∀ (h4 h5 h6 h7 : BitVec 64) (mMid : Mem 64),
      wBs.length % 8 = 0 → 64 ≤ wBs.length →
      (array64 workPtr [0#64, 0#64, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
        OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) mMid →
      wp Γ Qpost X k mMid) :
    wp Γ Qpost X (pTop workPtr wlen k) mem := by
  have hRet0Same : Qpost (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  unfold pTop
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · ftactic =>
        have hwGe64 : 64 ≤ wBs.length := hwLen ▸ Nat.le_of_not_lt (by assumption)
        have hwMod8 : wBs.length % 8 = 0 := hwLen ▸ toNat_mod8_of_and7 wlen (by assumption)
        obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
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
          ftactic =>
            refine wp_join0 (fun mMid => (array64 workPtr [0#64, 0#64, ivPInfBits,
                ivPInfBits, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mMid)
              (fun _ mMid hmMid => hk h4 h5 h6 h7 mMid hwMod8 hwGe64 hmMid) (fun J hJ => ?_)
            sym =>
              fsteps_nogrp
              fstep; fsteps_nogrp
              tactic => dsimp only [ivPInfBits]; assumption

public theorem bwen_l0_card_path_arena_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec) :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_path_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Qpost X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp
  rw [path_body_decomp]
  refine path_top_wp hwLen hw60 hm hQ fun h4 h5 h6 h7 mMid hwMod8 hwGe64 hmMid => ?_
  refine path_mid_init_hdr_wp hmMid fun mInit hmInit => ?_
  refine path_after_init_hdr_wp hParse hpLen.symm hcLen.symm hwLen.symm hp60 hc60 hw60 hwGe64
    hmInit hQ fun ps1 pws1 cws mNP hwGe168 hPws1 hnW hpW hcwsB hCfgHdr hmNP => ?_
  refine path_after_tmp_parse_wp hcLen.symm hw60 hwGe168 hCfgHdr hmNP hQ
    fun maxNodes hFlags13 hPoolM1 hQ1 hQP hClenEq htolF htolNN hmAfter => ?_
  let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let qBV := cws.getD 3 0#64
  let hdrNP := [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n, ps1.p]
  refine path_before_work_wp hWork hwLen.symm hc60 hw60 hwGe168 hQP hcwsB hClenEq rfl rfl hmAfter
    hQ fun wBsCur hwCurL hTakeHdr hn1 hnM hp1 hpM hwLeNeed hcwsL hmCur => ?_
  refine path_post_slab_wp rfl rfl hn1 hnM hp1 hpM hQ1 hQP hwLeNeed (hwCurL.symm ▸ hwMod8)
    (hwCurL.symm ▸ hw60) hTakeHdr rfl rfl hcwsB hcwsL hmCur
    fun hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23
      pHiW pBetaW probW w2nW bcW tcW rcW cjW gW curB stkB tailB
      hw6Eq hw7Eq hlam0L hpHiL hpBetaL hpL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
      hCfgSplit hSlabRejoin hm0Pack => ?_
  let n := ps1.n.toNat; let p := ps1.p.toNat; let Q := qBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + Q * 8; let oProb := oPBeta + Q * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  let lam0Ws := cws.drop 4
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
  let Rother : Mem 64 → Prop :=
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
    array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆ OpaqueFrame RcfgTail
  have hmP2 : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) mNP := by
    dsimp only [Rother, RcfgTail] at hm0Pack ⊢; unfold OpaqueFrame at hm0Pack ⊢
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, Q, lam0Ws] at hm0Pack ⊢
    exact sep_cast hm0Pack (by fperm)
  have hErrP2 : ∀ (prob' : List (BitVec 64)) (mErr : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) mErr →
      Qpost (0#64, ()) mErr := by
    intro prob' mErr hp' hmErr
    let hdrErr := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]
    let stW := [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
      sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23]
    obtain ⟨wBs', hL', _, _, _, hEq'⟩ :=
      hSlabRejoin hdrErr pHiW pBetaW prob' stW w2nW bcW tcW rcW cjW gW curB stkB
        rfl hpHiL hpBetaL hp' rfl hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
    refine hQ 0#64 wBs' mErr (hL'.trans hwCurL) (Or.inl rfl) ?_ (fun h => by cases h)
    dsimp only [Rother, RcfgTail] at hmErr; unfold OpaqueFrame at hmErr
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, Q, lam0Ws, hdrErr, stW] at hmErr hEq' hCfgSplit ⊢
    rw [hEq', hCfgSplit]; exact sep_cast hmErr (by fperm)
  refine path_parse2_wp hParse hVal hpLen.symm hp60 hPws1 (by rw [← hnW]) (by rw [← hpW])
    hlam0L hpL hmP2 hErrP2
    fun ps2 pb2 pws2 P lam0 Rtail m2 hPws2 hLay2 hValP hL0P hPnEq hPpEq hlamVal hUnCarveAny
      hm2Val => ?_
  let Rrest : Mem 64 → Prop := Rtail ⋆ OpaqueFrame RcfgTail
  let Rst : Mem 64 → Prop :=
    ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆ array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
      array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
      array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
      array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
      array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
      array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆ OpaqueFrame Rrest
  have hm2St : (array64 (workPtr + BitVec.ofNat 64 oSt)
      [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
       sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      OpaqueFrame Rst) m2 := by
    dsimp only [Rother, Rst, Rrest, RcfgTail] at hm2Val ⊢; unfold OpaqueFrame at hm2Val ⊢
    exact sep_cast hm2Val (by fperm)
  refine path_post_val_wp hm2St fun mInit hmInitSt => ?_
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := sw9, pPoolBeta := sw10,
      pBetaCand := workPtr + BitVec.ofNat 64 oBCand, pThetaCand := workPtr + BitVec.ofNat 64 oTCand,
      pRCand := workPtr + BitVec.ofNat 64 oRCand, pWork2n := workPtr + BitVec.ofNat 64 oW2n,
      pCjBuf := workPtr + BitVec.ofNat 64 oCj, pGBuf := workPtr + BitVec.ofNat 64 oG,
      pCurAssign := workPtr + BitVec.ofNat 64 oCur, pStackBuf := workPtr + BitVec.ofNat 64 oStk,
      cardK := sw19, poolM := sw20, poolLen := sw21, minDLo := sw22, nodesExplored := sw23 }
  have hmLoop0 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stInit ⋆
      array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
      array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
      array64 stInit.pBetaCand bcW ⋆ array64 stInit.pThetaCand tcW ⋆
      array64 stInit.pRCand rcW ⋆ array64 stInit.pWork2n w2nW ⋆
      array64 stInit.pCjBuf cjW ⋆ array64 stInit.pGBuf gW ⋆
      array (t := i8) stInit.pCurAssign curB ⋆ array (t := i8) stInit.pStackBuf stkB ⋆
      OpaqueFrame Rrest) mInit := by
    dsimp only [Rst, Rrest, RcfgTail] at hmInitSt ⊢; unfold OpaqueFrame at hmInitSt ⊢
    dsimp only [stInit]; exact sep_cast hmInitSt (by fperm)
  refine path_loop_wp hDfs (by rw [hPpEq]) (decodeCardMode_path_step hFlags13) hValP hL0P hQ1
    (by rw [hPpEq]; exact hQP) (by rw [hPpEq]; exact hlam0L) hlamVal htolF htolNN hpHiL
    (by rw [hPpEq]; exact hpBetaL) (by rw [hPnEq]; exact hw2L) (by rw [hPpEq]; exact hbcL)
    (by rw [hPnEq]; exact htcL) (by rw [hPnEq]; exact hrcL) (by rw [hPpEq]; exact hcjL)
    (by rw [hPpEq]; exact hgL) (by rw [hPpEq]; exact hcurL) (by rw [hPpEq]; exact hstkL) hmLoop0
    fun rc hdr' pHi' pBeta' st' w2n' bc' tc' rc' cj' g' cur' stk' m'
      hrc hh' hpHi' hpBeta' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk' hm' hWit => ?_
  obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
    hSlabRejoin hdr' pHi' pBeta' ps2.toWords st' w2n' bc' tc' rc' cj' g' cur' stk'
      hh' hpHi' (by rw [← hPpEq]; exact hpBeta') rfl hst' (by rw [← hPnEq]; exact hw2')
      (by rw [← hPpEq]; exact hbc') (by rw [← hPnEq]; exact htc') (by rw [← hPnEq]; exact hrc')
      (by rw [← hPpEq]; exact hcj') (by rw [← hPpEq]; exact hg') (by rw [← hPpEq]; exact hcur')
      (by rw [← hPpEq]; exact hstk')
  refine hQ rc wBs' m' (hL'.trans hwCurL) hrc ?_ fun h1 => ?_
  · dsimp only [Rrest, RcfgTail, stInit] at hm'; unfold OpaqueFrame at hm'
    have h1 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆ Rtail ⋆
        (array64 (cfgPtr + 32#64) lam0Ws ⋆ array64 workPtr hdr' ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) st' ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) pHi' ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBeta' ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bc' ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tc' ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rc' ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2n' ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cj' ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) g' ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) cur' ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stk' ⋆
          array64 cfgPtr (cws.take 4) ⋆ bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R)) m' :=
      sep_cast hm' (by fperm)
    have h2 := hUnCarveAny h1; unfold BwenProbMem at h2
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, Q, lam0Ws] at h2 hEq' hCfgSplit ⊢
    rw [hEq', hCfgSplit]; exact sep_cast h2 (by fperm)
  · obtain ⟨h0, h1q, h6, h7, hFin, hCert⟩ := hWit h1
    have hDec : decodeProbWords pws2 = some P := by
      obtain ⟨P', hn', hp', hng', hdec, hX, hy, hc, hgp, hgk⟩ :=
        decodeProbWords_of_parsed_validated hLay2 hValP
      rw [unifiedProb_eq_of_fields hn' hp' hng' hX hy hc hgp hgk] at hdec; exact hdec
    have hHdr6 : hdr'.getD 6 0#64 = BitVec.ofNat 64 P.n := by
      rw [h6, hw6Eq, hPnEq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ps1.n.isLt]
    have hHdr7 : hdr'.getD 7 0#64 = BitVec.ofNat 64 P.p := by
      rw [h7, hw7Eq, hPpEq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ps1.p.isLt]
    refine ⟨pws2, cws, hdr', pHi', pBeta', P, lam0, tol, cws.getD 1 0#64, flags, qBV, Q,
      hPws2, hcwsB, hTakeH.symm, hTakePHi.symm, by rw [hPpEq]; exact hTakePBeta.symm,
      hDec, hL0P, hPpEq.symm ▸ hcwsL, rfl, rfl, rfl, rfl, htolF, htolNN, hFlags13,
      hPoolM1, rfl, hQ1, hPpEq.symm ▸ hQP, ?_, hh', h0, h1q, hHdr6, hHdr7, hpHi',
      hpBeta', hFin, hCert,
      fun q₁ q₂ hq1 hq12 hq2 => unifiedL0_card_path_monotone hCert hq1 hq12 hq2⟩
    intro j
    have hlamJ := hlamVal j
    have hget : cws.getD (4 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
      simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hget]; exact hlamJ

/-- Thin C/ABI wrapper `bwen_l0_card_path_bytes` WP proof (`<= std3`), delegating to
`bwen_l0_card_path_arena` after checking `NULL` and 8-byte pointer alignment. -/
public theorem bwen_l0_card_path_bytes_wp (Γ : Env)
    (hArena : Γ.Has "bwen_l0_card_path_arena" bwenL0CardPathBytesSpec) :
    ∀ xs m Q X, bwenL0CardPathBytesSpec xs m Q X →
      Func.wp Γ bwen_l0_card_path_bytes_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩
  unfold Func.wp bwen_l0_card_path_bytes_body
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · tactic => exact hRet0Same
    · fstep; ftactic =>
        have hwGe64 : 64 ≤ wBs.length := hwLen ▸ Nat.le_of_not_lt (by assumption)
        have hJbad : J () mem := by
          obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
          obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_len8_elim hdr0 hhdr0L
          let Rh0 : Mem 64 → Prop :=
            bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
          let initHdr : List (BitVec 64) :=
            [0#64, 0#64, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
          have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mem := by
            unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm
            exact sep_cast hm (by ac_rfl)
          apply hJ () mem
          clear hm hHdrSplit hRet0Same
          sym =>
            fsteps
            tactic =>
              obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
                (hdr := initHdr) rfl hwGe64 hw60
              refine hQ 0#64 _ _ hL (Or.inl rfl) ?_ (fun h => by cases h)
              suffices h1 : (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) _ by
                unfold OpaqueFrame at h1; dsimp only [Rh0] at h1
                rw [hEq]; exact sep_cast h1 (by ac_rfl)
              dsimp only [initHdr, ivPInfBits, bwenErrBadBuf]; framecalc
        clear hJ hRet0Same
        sym =>
          fsteps_nogrp
          ftactic =>
            exact head_wp_call (vs := (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())) rfl
              (hArena (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem _ X
                ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60, hQ⟩)

#assert_std3 bwen_l0_card_parse_prob_arena_wp
#assert_std3 bwen_l0_card_solve_arena_wp
#assert_std3 bwen_l0_card_solve_bytes_wp
#assert_std3 bwen_l0_card_path_arena_wp
#assert_std3 bwen_l0_card_path_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntry
