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

/-! ## 1. Pure Arithmetic Helpers & 12-Slice AST Decomposition -/

private theorem nat_lt_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem nat_le_pow64_of_pow60 {a : Nat} (h : a < 2 ^ 60) : a ≤ 2 ^ 64 :=
  Nat.le_of_lt (nat_lt_pow64_of_pow60 h)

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

private theorem list_take1_drop_eq {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    (xs.drop k).take 1 = [xs.getD k d] := by
  have hk1 : 1 ≤ (xs.drop k).length := by rw [List.length_drop]; exact Nat.sub_pos_of_lt hk
  apply List.ext_getElem (by rw [List.length_take_of_le hk1]; rfl)
  intro i hi1 hi2
  have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi2)
  subst hi0
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private c0_subexpr_slice! solveUpperHalf from bwen_l0_card_solve_arena_body at []
  cut [k_bw at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
    to_jnz 3, jnzF,
    to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr! solveLowerHalf from bwen_l0_card_solve_arena_body at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF,
   to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr_slice! sTop from solveUpperHalf at []
  cut [k at [to_jnz 2, jnzF,
    to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! sMidInit from solveUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private c0_subexpr_slice! sAfterInit from solveUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [k at [to_jnz 3, jnzF]]

private c0_subexpr_slice! sPostTemp from solveUpperHalf at
  [to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 3, jnzF]
  cut [k at [to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_group 1, entry,
    to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
    to_group 1, body 0]]

private c0_subexpr_slice! sBeforeWork from solveLowerHalf at []
  cut [k at [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]]

private c0_subexpr_slice! sAfterWork from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF]
  cut [k at [to_group 1, body 0]]

private c0_subexpr_slice! sPostSlab from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0]
  cut [k at [to_group 1]]

private c0_subexpr_slice! sParse2 from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1]
  cut [k at [entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
    to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]]

private c0_subexpr_slice! sPostVal from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT]
  cut [k at [to_group 1]]

private c0_subexpr_slice! sWarm from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1]
  cut [k at [body 0]]

private c0_subexpr_slice! sPostWarm from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0]
  cut [k at [to_call "bwen_l0_card_dfs_core", callSkip 1]]

private c0_subexpr! sEpilogue from solveLowerHalf at
  [to_call "bwen_l0_card_work_bytes", callSkip 1, to_jnz 2, jnzF,
   to_group 1, body 0, to_group 1,
   entry, to_call "bwen_l0_card_parse_prob_arena", callSkip 1, to_jnz 1, jnzT,
   to_call "bwen_l0_card_validate_prob", callSkip 1, to_jnz 1, jnzT,
   to_group 1, body 0,
   to_call "bwen_l0_card_dfs_core", callSkip 1]

private theorem solve_body_decomp (probPtr plen cfgPtr clen workPtr wlen : Val i64) :
    bwen_l0_card_solve_arena_body Val Cont (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) =
      sTop workPtr wlen (
      sMidInit workPtr (
      sAfterInit clen wlen (fun a104 a192 =>
      sPostTemp probPtr plen cfgPtr workPtr
        (fun nBV pBV tol flags kBV poolMBV hasWarm exactCard maxNodes =>
      sBeforeWork wlen nBV pBV poolMBV (
      sAfterWork cfgPtr clen workPtr pBV poolMBV hasWarm (fun warmCntBV =>
      sPostSlab cfgPtr workPtr a104 a192 nBV pBV poolMBV
        (fun lam0Ptr poolPHiPtr poolBetaPtr probPtrW stPtr w2nPtr bCandPtr tCandPtr rCandPtr
            cjPtr gPtr curAssignPtr stackBufPtr =>
      sParse2 probPtr plen workPtr lam0Ptr probPtrW (
      sPostVal kBV poolMBV poolPHiPtr poolBetaPtr stPtr w2nPtr bCandPtr tCandPtr rCandPtr
        cjPtr gPtr curAssignPtr stackBufPtr (
      sWarm cfgPtr pBV kBV poolMBV hasWarm exactCard warmCntBV lam0Ptr probPtrW stPtr (
      sPostWarm tol flags maxNodes lam0Ptr probPtrW stPtr (fun okD =>
      sEpilogue workPtr poolMBV stPtr okD))))))))))) := by
  c0_ast_rfl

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
    wp Γ Q X (sEpilogue workPtr poolMBV stPtr okD) mF := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hmF
  simp only [List.cons_append, List.nil_append] at hmF
  have hM64 : poolMBV.toNat ≤ 64 := hPoolMLe
  unfold sEpilogue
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
                have hlt : stF.poolLen.toNat - 1 < pHiWs.length :=
                  hpHiLen ▸ Nat.lt_of_lt_of_le (Nat.sub_lt h1 (by decide)) hPlenLe
                exact getElem_eq_getD pHiWs 0#64 hlt rfl
            · tactic =>
                intro h1
                have h0 : ¬((0 : BitVec 64).toNat < stF.poolLen.toNat) := by assumption
                exact absurd h1 h0
      · sym =>
          fsteps_nogrp
          · tactic =>
              intro h1
              have hlt : 0 < pHiWs.length := hpHiLen ▸ Nat.lt_of_lt_of_le h1 hPlenLe
              exact getElem_eq_getD pHiWs 0#64 hlt rfl
          · tactic =>
              intro h1
              have h0 : ¬((0 : BitVec 64).toNat < stF.poolLen.toNat) := by assumption
              exact absurd h1 h0

private theorem solve_post_warm_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr tol flags poolMBV maxNodes lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val Ty.bool → Expr Val Cont [i64]}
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
    (hk : ∀ (okD : Bool) (stF : BwenL0CardStateStruct) (sbF : L0CardBufs) (mF : Mem 64),
      L0CardBufsWf P.n P.p poolMBV.toNat sbF → L0CardPtEq stF st0 →
      stF.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        L0CardStateMem stPtr stF sbF ⋆
        (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest)) mF →
      (okD = true → 1 ≤ stF.poolLen.toNat ∧ f64IsFinite stF.minDLo = true ∧
        UnifiedL0TopMPoolInv P lam0 (decodeCardMode flags st0.cardK.toNat) poolMBV.toNat
          (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat) (f64ValRat tol) []) →
      wp Γ Q X (k okD) mF) :
    wp Γ Q X (sPostWarm tol flags maxNodes lam0Ptr probPtrW stPtr k) m0 := by
  unfold sPostWarm
  refine head_wp_call (vs := (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ())) rfl
    (hDfs (probPtrW, lam0Ptr, stPtr, tol, maxNodes, flags, ()) m0 _ X
      ⟨ps2, pb2, P, lam0, lam0Ws, st0, sb0, poolMBV.toNat,
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rrest,
        sep_cast hm0 (by ac_rfl), hValP, hL0P, hM1, hMM, by rw [hStM], hKLe, hPlenLe, hWf0,
        hlam0L, hlamVal, htolF, htolNN, hFin0, hValid0,
        fun okD stF sbF mF hWfF hPtF hPlenF hFinF hmF hokD =>
          hk okD stF sbF mF hWfF hPtF hPlenF hFinF hmF hokD⟩)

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
    {cfgPtr workPtr pBV flags kBV poolMBV warmCntBV lam0Ptr probPtrW stPtr
      hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 : BitVec 64}
    {hasWarm exactCard : Bool}
    {ps2 : BwenProbStruct} {pb2 : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws warmBetaWs : List (BitVec 64)} {st0 : BwenL0CardStateStruct} {sb0 : L0CardBufs}
    {Rrest : Mem 64 → Prop} {m0 : Mem 64}
    {k : Expr Val Cont [i64]}
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hpBV : pBV.toNat = P.p)
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hValP : ValidatedProb ps2 pb2 P) (hL0P : L0CardValidProb P lam0)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hPlen0 : st0.poolLen = 0#64)
    (hWf0 : L0CardBufsWf P.n P.p poolMBV.toNat sb0)
    (hlam0L : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ poolMBV.toNat ∧ warmBetaWs.length = warmCntBV.toNat * P.p)
    (hm0 : (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem stPtr st0 sb0 ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) m0)
    (hk : ∀ (st1 : BwenL0CardStateStruct) (sb1 : L0CardBufs) (m1 : Mem 64),
      L0CardBufsWf P.n P.p poolMBV.toNat sb1 → L0CardPtEq st1 st0 →
      st1.poolLen.toNat ≤ poolMBV.toNat →
      PoolWordsFinite P.p st1.poolLen.toNat sb1.poolPHiWs sb1.poolBetaWs →
      UnifiedTopMPoolValid P lam0 (decodeCardMode flags kBV.toNat) poolMBV.toNat
        (decodePool P.p sb1.poolPHiWs sb1.poolBetaWs st1.poolLen.toNat) →
      (ProbMem probPtrW ps2 pb2 ⋆ array64 lam0Ptr lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
        L0CardStateMem stPtr st1 sb1 ⋆
        OpaqueFrame ((if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs
          else emp) ⋆ OpaqueFrame Rrest)) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (sWarm cfgPtr pBV kBV poolMBV hasWarm exactCard warmCntBV lam0Ptr probPtrW stPtr
      k) m0 := by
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
  unfold sWarm
  refine wp_join0 PostWarmPred
    (fun _ m1 ⟨st1, sb1, hWf1, hPt1, hPlen1, hFin1, hValid1, hm1'⟩ =>
      hk st1 sb1 m1 hWf1 hPt1 hPlen1 hFin1 hValid1 hm1')
    (fun J hJ => ?_)
  have hInitPost : PostWarmPred m0 := by
    refine ⟨st0, sb0, hWf0, l0CardPtEq_refl st0, by rw [hPlen0]; exact Nat.zero_le _,
      fun a ha => by rw [hPlen0] at ha; exact absurd ha (Nat.not_lt_zero _), ?_, ?_⟩
    · rw [hPlen0]; exact unifiedL0_topm_empty_valid P lam0 mode poolMBV.toNat
    · unfold OpaqueFrame; dsimp only [RwarmTail, warmBase]; exact sep_cast hm0 (by ac_rfl)
  cases hasWarm
  · sym => fsteps_nogrp
  · obtain ⟨hWcntLe, hWbetaLen⟩ := hWarmCfg rfl
    have hWcntMaxP : warmCntBV.toNat ≤ l0CardMaxP :=
      Nat.le_trans hWcntLe (Nat.le_trans hMM (by decide))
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
                  bv64_add1_toNat wi (Nat.lt_of_le_of_lt hwiLt
                    (Nat.lt_of_le_of_lt hWcntMaxP (by decide)))
                have hJnext : ∀ (mN : Mem 64), PostWarmPred mN → J () mN := by
                  intro mN hmN; apply hJ () mN
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hwi1]; exact Nat.sub_lt_sub_left hwiLt (Nat.lt_succ_self _)
                    · tactic => exact ⟨by rw [hwi1]; exact hwiLt, hmN⟩
                clear hJ
                let wbWs := (warmBetaWs.drop (wi.toNat * P.p)).take P.p
                have hwbLen : wbWs.length = P.p := row_take_len hWbetaLen hwiLt
                have hwbLenBV : wbWs.length = pBV.toNat := hwbLen.trans hpBV.symm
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
                                  have hjLt : j.toNat < P.p := hpBV ▸ (by assumption)
                                  have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                    bv64_add1_toNat j (Nat.lt_of_le_of_lt hjLt
                                      (Nat.lt_of_le_of_lt hPMax (by decide)))
                                  have hs1 : (supp + 1).toNat = supp.toNat + 1 :=
                                    bv64_add1_toNat supp (Nat.lt_of_le_of_lt
                                      (Nat.lt_of_le_of_lt hsuppLe hjLt)
                                      (Nat.lt_of_le_of_lt hPMax (by decide)))
                                  have hJinc : ∀ supp' : BitVec 64,
                                      supp'.toNat ≤ j.toNat + 1 →
                                      supp'.toNat = finCount (fun k : Fin P.p =>
                                        (decide (k.val < j.toNat + 1)) &&
                                          (if β k = 0 then false else true)) →
                                      J (supp', ()) m1 := by
                                    intro supp' hle' heq'; apply hJ (supp', ()) m1
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          rw [hj1]
                                          exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
                                      · tactic =>
                                          exact ⟨by rw [hj1]; exact hjLt, by rw [hj1]; exact hle',
                                            by rw [hj1]; exact heq'⟩
                                  clear hJ
                                  have hjWb : j.toNat < wbWs.length := hwbLen ▸ hjLt
                                  have hwbE : wbWs[j.toNat]'hjWb = wbWs.getD j.toNat 0#64 :=
                                    getElem_eq_getD wbWs 0#64 hjWb rfl
                                  have hbf : f64IsFinite (wbWs[j.toNat]'hjWb) = true := by
                                    rw [hwbE]; exact hWbFin ⟨j.toNat, hjLt⟩
                                  sym =>
                                    fsteps_nogrp
                                    · tactic =>
                                        rw [hs1]; exact Nat.add_le_add_right hsuppLe 1
                                    · tactic =>
                                        have hne : fcmpLeaf .ne .d (wbWs[j.toNat]'hjWb) 0#64 =
                                            true := by assumption
                                        have hnz : β ⟨j.toNat, hjLt⟩ ≠ 0 := by
                                          dsimp only [β]; rw [← hwbE]
                                          exact (fcmpLeaf_ne_zero_iff hbf).mp hne
                                        rw [hs1, hsuppEq, finCount_range_step _ hjLt]
                                        simp [hnz]
                                    · tactic => exact Nat.le_succ_of_le hsuppLe
                                    · tactic =>
                                        have hne : fcmpLeaf .ne .d (wbWs[j.toNat]'hjWb) 0#64 =
                                            false := by assumption
                                        have hz : β ⟨j.toNat, hjLt⟩ = 0 := by
                                          dsimp only [β]; rw [← hwbE]
                                          by_cases h0 : f64ValRat (wbWs[j.toNat]'hjWb) = 0
                                          · exact h0
                                          · exfalso
                                            have := (fcmpLeaf_ne_zero_iff hbf).mpr h0
                                            rw [this] at hne; cases hne
                                        rw [hsuppEq, finCount_range_step _ hjLt]
                                        simp [hz]
                              · ftactic =>
                                  have hjGe : P.p ≤ j.toNat :=
                                    hpBV ▸ Nat.le_of_not_lt (by assumption)
                                  have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe hjGe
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
                                                        hpBV.symm ▸ hP1, hpBV.symm ▸ hPMax, hM1,
                                                        hMM, hPlenC, hWf1.1,
                                                        by rw [hpBV]; exact hWf1.2.1,
                                                        by rw [hpBV]; exact hwbLen,
                                                        by rw [hpBV]; exact hFinC, hPHiF,
                                                        fun j => hWbFin ⟨j.val, hpBV ▸ j.isLt⟩,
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
                                          unfold CardFeas; exact hSuppFinal ▸ hle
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
    {kBV poolMBV poolPHiPtr poolBetaPtr stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64}
    {Rst : Mem 64 → Prop} {m2 : Mem 64} {k : Expr Val Cont [i64]}
    (hm2 : (array64 stPtr [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
      sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      OpaqueFrame Rst) m2)
    (hk : ∀ (mInit : Mem 64),
      let stInit : BwenL0CardStateStruct :=
        { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                    rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                    screenedCount := 0#64, errCode := 0#64 }
          pPoolPHi := poolPHiPtr, pPoolBeta := poolBetaPtr, pBetaCand := bCandPtr,
          pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
          pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
          cardK := kBV, poolM := poolMBV, poolLen := 0#64, minDLo := ivPInfBits,
          nodesExplored := 0#64 }
      (BwenL0CardStateMem stPtr stInit ⋆ OpaqueFrame Rst) mInit →
      wp Γ Q X k mInit) :
    wp Γ Q X (sPostVal kBV poolMBV poolPHiPtr poolBetaPtr stPtr w2nPtr bCandPtr tCandPtr rCandPtr
      cjPtr gPtr curAssignPtr stackBufPtr k) m2 := by
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := poolPHiPtr, pPoolBeta := poolBetaPtr, pBetaCand := bCandPtr,
      pThetaCand := tCandPtr, pRCand := rCandPtr, pWork2n := w2nPtr,
      pCjBuf := cjPtr, pGBuf := gPtr, pCurAssign := curAssignPtr, pStackBuf := stackBufPtr,
      cardK := kBV, poolM := poolMBV, poolLen := 0#64, minDLo := ivPInfBits,
      nodesExplored := 0#64 }
  unfold sPostVal
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hk _ ?_
      unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
      simp only [List.cons_append, List.nil_append]
      dsimp only [stInit, ivNInfBits, ivPInfBits]; framecalc

private theorem solve_parse2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      Q (0#64, ()) m1)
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
      wp Γ Q X k m2) :
    wp Γ Q X (sParse2 probPtr plen workPtr lam0Ptr probPtrW k) m0 := by
  let hdrW : List (BitVec 64) := [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  let Rslab : Mem 64 → Prop := array64 lam0Ptr lam0Ws ⋆ array64 workPtr hdrW ⋆ OpaqueFrame Rother
  have hmSlab : (bytes probPtr pBs ⋆ array64 probPtrW probW ⋆ OpaqueFrame Rslab) m0 := by
    unfold OpaqueFrame; dsimp only [Rslab, hdrW]; exact sep_cast hm0 (by ac_rfl)
  clear hm0
  unfold sParse2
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

private theorem solve_post_slab_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cfgPtr workPtr a104 a192 nBV pBV poolMBV warmCntBV : BitVec 64}
    {hasWarm : Bool} {pBs cBs wBsCur : List UInt8} {cws : List (BitVec 64)}
    {probPtr : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hM1 : 1 ≤ poolMBV.toNat) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hwGeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cBs)
    (hcwsShape : if hasWarm then
        cws.getD (4 + pBV.toNat) 0#64 = warmCntBV ∧
        warmCntBV.toNat ≤ poolMBV.toNat ∧
        cws.length = 5 + pBV.toNat + warmCntBV.toNat * pBV.toNat
      else cws.length = 4 + pBV.toNat)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0)
    (hk : ∀ (hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23 : BitVec 64)
      (pHiW pBetaW probW w2nW bcW tcW rcW cjW gW : List (BitVec 64))
      (curB stkB : List (BitVec 8)) (tailB : List UInt8),
      let n := nBV.toNat; let p := pBV.toNat; let M := poolMBV.toNat
      let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
      let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
      let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
      let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
      let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
      let oG := oCj + p * 8; let oCur := oG + p * 8
      let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
      let lam0Ws := (cws.drop 4).take p
      let warmBetaWs := cws.drop (5 + p)
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64] else emp) ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      lam0Ws.length = p →
      (hasWarm = true → warmCntBV.toNat ≤ M ∧ warmBetaWs.length = warmCntBV.toNat * p) →
      pHiW.length = M → pBetaW.length = M * p → probW.length = 13 →
      w2nW.length = 2 * n → bcW.length = p → tcW.length = n → rcW.length = n →
      cjW.length = p → gW.length = p → curB.length = stride → stkB.length = (p + 2) * stride →
      bytes cfgPtr cBs =
        (array64 (cfgPtr + 32#64) lam0Ws ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          (array64 cfgPtr (cws.take 4) ⋆
            (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
             else emp))) →
      (∀ (hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' : List (BitVec 64))
        (cur' stk' : List (BitVec 8)),
        hdr'.length = 8 → pHi'.length = M → pBeta'.length = M * p → prob'.length = 13 →
        st'.length = 24 → w2n'.length = 2 * n → bc'.length = p → tc'.length = n →
        rc'.length = n → cj'.length = p → g'.length = p → cur'.length = stride →
        stk'.length = (p + 2) * stride →
        ∃ wBs' : List UInt8, wBs'.length = wBsCur.length ∧
          wBs'.take bwenOutHdrBytes = bytes64 hdr' ∧
          (wBs'.drop bwenOutHdrBytes).take (8 * M) = bytes64 pHi' ∧
          (wBs'.drop (bwenOutHdrBytes + 8 * M)).take (8 * (M * p)) = bytes64 pBeta' ∧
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
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        OpaqueFrame RcfgTail) m0 →
      wp Γ Q X (k (cfgPtr + 32#64) (workPtr + BitVec.ofNat 64 oPHi)
        (workPtr + BitVec.ofNat 64 oPBeta) (workPtr + BitVec.ofNat 64 oProb)
        (workPtr + BitVec.ofNat 64 oSt) (workPtr + BitVec.ofNat 64 oW2n)
        (workPtr + BitVec.ofNat 64 oBCand) (workPtr + BitVec.ofNat 64 oTCand)
        (workPtr + BitVec.ofNat 64 oRCand) (workPtr + BitVec.ofNat 64 oCj)
        (workPtr + BitVec.ofNat 64 oG) (workPtr + BitVec.ofNat 64 oCur)
        (workPtr + BitVec.ofNat 64 oStk)) m0) :
    wp Γ Q X (sPostSlab cfgPtr workPtr a104 a192 nBV pBV poolMBV k) m0 := by
  subst ha104 ha192
  let n := nBV.toNat; let p := pBV.toNat; let M := poolMBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  have hp16k : p ≤ 16384 := hpM; have hM64 : M ≤ 64 := hMM
  have hcwsGe4p : 4 + p ≤ cws.length := by
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
      exact Nat.le_of_eq hcwsShape.symm
    · simp only [↓reduceIte] at hcwsShape
      have h5 : 4 + p ≤ 5 + p := Nat.add_le_add_right (by decide : 4 ≤ 5) p
      exact hcwsShape.2.2 ▸ Nat.le_trans h5 (Nat.le_add_right _ _)
  have hcwsGe4 : 4 ≤ cws.length := Nat.le_trans (Nat.le_add_right 4 p) hcwsGe4p
  have hcwsLt64 : 8 * cws.length ≤ 2 ^ 64 := by
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
      rw [hcwsShape]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp16k 4)) (by decide)
    · simp only [↓reduceIte] at hcwsShape
      rw [hcwsShape.2.2]
      have hmul : warmCntBV.toNat * p ≤ 64 * 16384 :=
        Nat.mul_le_mul (Nat.le_trans hcwsShape.2.1 hM64) hp16k
      exact Nat.le_trans (Nat.mul_le_mul_left 8
        (Nat.add_le_add (Nat.add_le_add_left hp16k 5) hmul)) (by decide)
  let lam0Ws := (cws.drop 4).take p
  let warmBetaWs := cws.drop (5 + p)
  have hpD4 : p ≤ (cws.drop 4).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hcwsGe4p
  have hlam0L : lam0Ws.length = p := List.length_take_of_le hpD4
  have hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ M ∧ warmBetaWs.length = warmCntBV.toNat * p := by
    intro hw; simp only [hw, ↓reduceIte] at hcwsShape
    refine ⟨hcwsShape.2.1, ?_⟩
    dsimp only [warmBetaWs, p]; rw [List.length_drop, hcwsShape.2.2, Nat.add_sub_cancel_left]
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 (cfgPtr + 32#64) lam0Ws ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        (array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + p) 0#64]
           else emp))) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcwsLt64,
      array64_split_at cfgPtr cws 4 hcwsGe4]
    have h32 : BitVec.ofNat 64 (8 * 4) = 32#64 := rfl
    rw [h32, array64_split_at (cfgPtr + 32#64) (cws.drop 4) p hpD4, List.drop_drop]
    have hp8Lt : p * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
    have hp8Addr : cfgPtr + 32#64 + BitVec.ofNat 64 (8 * p) = cfgPtr + 32#64 + pBV * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mul_comm 8 p, Nat.mod_eq_of_lt hp8Lt]
    rw [hp8Addr]
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape ⊢
      have hNil : cws.drop (4 + p) = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hcwsShape)
      rw [hNil, array64_nil, sep_emp, sep_emp]; ac_rfl
    · simp only [↓reduceIte] at hcwsShape ⊢
      have h4pLt : 4 + p < cws.length := by
        rw [hcwsShape.2.2]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) p) (Nat.le_add_right _ _)
      have h1D : 1 ≤ (cws.drop (4 + p)).length := by
        rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
      rw [array64_split_at (cfgPtr + 32#64 + pBV * 8#64) (cws.drop (4 + p)) 1 h1D, List.drop_drop]
      have htk1 := list_take1_drop_eq cws 0#64 h4pLt
      have h8 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
      have h5p : 4 + p + 1 = 5 + p := by rw [Nat.add_right_comm]
      rw [htk1, h8, h5p]; dsimp only [lam0Ws, warmBetaWs]; ac_rfl
  obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
    hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, _,
    hSlabSplit, hSlabRejoin⟩ :=
    l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 0)
      hn1 hnM hp1 hpM hM1 (Or.inl ⟨rfl, hMM⟩) hwGeNeed hw60 hwMod8
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrW hhL
  obtain ⟨sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11, sw12, sw13, sw14, sw15,
    sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23, rfl⟩ := list_len24_elim stW hstL
  unfold sPostSlab
  sym =>
    fsteps_nogrp
    ftactic =>
      have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (slotsBV := poolMBV) hnM hpM
        (Nat.le_trans hMM (by decide))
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
      rw [hOffEqs.1, hOffEqs.2.1, hOffEqs.2.2.1, hOffEqs.2.2.2.1, hOffEqs.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.2.2]
      exact hk hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
        sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23
        pHiW pBetaW probW w2nW bcW tcW rcW cjW gW curB stkB tailB
        hlam0L hWarmCfg hpHiL hpBetaL hpL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
        hCfgSplit hSlabRejoin hm0Pack

private theorem solve_after_work_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr clen workPtr pBV poolMBV : BitVec 64}
    {hasWarm : Bool}
    {pBs cBs wBs : List UInt8} {cws hdrCur tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {k : Val i64 → Expr Val Cont [i64]}
    (hcLen : cBs.length = clen.toNat) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwGe168 : 168 ≤ wBs.length)
    (hpM : pBV.toNat ≤ l0CardMaxP) (hMM : poolMBV.toNat ≤ l0CardMaxM)
    (hcwsB : bytes64 cws = cBs) (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : ∀ (warmCntBV : BitVec 64) (wBsCur : List UInt8),
      wBsCur.length = wBs.length →
      (if hasWarm then
        cws.getD (4 + pBV.toNat) 0#64 = warmCntBV ∧
        warmCntBV.toNat ≤ poolMBV.toNat ∧
        cws.length = 5 + pBV.toNat + warmCntBV.toNat * pBV.toNat
      else cws.length = 4 + pBV.toNat) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0 →
      wp Γ Q X (k warmCntBV) m0) :
    wp Γ Q X (sAfterWork cfgPtr clen workPtr pBV poolMBV hasWarm k) m0 := by
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, rfl⟩ := list_len8_elim hdrCur hhdrL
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
  have hcwsLen8 : 8 * cws.length = clen.toNat := by
    have h1 := congrArg List.length hcwsB
    rw [bytes64_length_eq, hcLen] at h1; exact h1
  unfold sAfterWork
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
    exact hk warmCntBV _ hwCurL hcwsShape hmCur
  · cases hasWarm
    · sym =>
        fsteps
        · tactic => exact hRetErr _ (by framecalc)
        · tactic =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hp16k : pBV.toNat ≤ 16384 := hpM
            have hp8Lt : pBV.toNat * 8 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
            have h32p8Lt : 32 + pBV.toNat * 8 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) (by decide)
            have h8_4p : 8 * (4 + pBV.toNat) = 32 + pBV.toNat * 8 := by
              rw [Nat.mul_add 8 4 pBV.toNat, Nat.mul_comm 8 pBV.toNat]
            have hEq : clen = 32#64 + pBV * 8#64 := by assumption
            have h2 := congrArg BitVec.toNat hEq
            rw [BitVec.toNat_add, BitVec.toNat_mul,
              show (32#64 : BitVec 64).toNat = 32 from rfl,
              show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, ← hcwsLen8, ← h8_4p] at h2
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h2
    · sym =>
        fsteps_nogrp
        · fsteps
          tactic => exact hRetErr _ (by framecalc)
        · ftactic =>
            have hp16k : pBV.toNat ≤ 16384 := hpM; have hM64 : poolMBV.toNat ≤ 64 := hMM
            have hp8Lt : pBV.toNat * 8 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
            have h32p8Lt : 32 + pBV.toNat * 8 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) (by decide)
            have h40p8Lt : 32 + pBV.toNat * 8 + 8 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt (Nat.add_le_add_right
                (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) 8) (by decide)
            have h8_4p : 8 * (4 + pBV.toNat) = 32 + pBV.toNat * 8 := by
              rw [Nat.mul_add 8 4 pBV.toNat, Nat.mul_comm 8 pBV.toNat]
            have h8_5p : 8 * (5 + pBV.toNat) = 32 + pBV.toNat * 8 + 8 := by
              rw [Nat.mul_add 8 5 pBV.toNat, Nat.mul_comm 8 pBV.toNat, Nat.add_right_comm]
            have hGe : 8 * (5 + pBV.toNat) ≤ 8 * cws.length := by
              have h1 : (32 + pBV.toNat * 8 + 8) % 2 ^ 64 ≤ clen.toNat := by assumption
              rw [Nat.mod_eq_of_lt h40p8Lt, ← h8_5p, ← hcwsLen8] at h1
              exact h1
            have hcwsGe5p : 5 + pBV.toNat ≤ cws.length :=
              Nat.le_of_mul_le_mul_left hGe (by decide : 0 < 8)
            have h4pLt : 4 + pBV.toNat < cws.length :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 4 < 5) pBV.toNat) hcwsGe5p
            have h4pLe : 4 + pBV.toNat ≤ cws.length := Nat.le_of_lt h4pLt
            have h1D : 1 ≤ (cws.drop (4 + pBV.toNat)).length := by
              rw [List.length_drop]; exact Nat.sub_pos_of_lt h4pLt
            have hcws8Le : 8 * cws.length ≤ 2 ^ 64 := by
              rw [hcwsLen8, ← hcLen]; exact nat_le_pow64_of_pow60 hc60
            have hCfgCell : bytes cfgPtr cBs =
                (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + pBV.toNat) 0#64) ⋆
                  (array64 cfgPtr (cws.take (4 + pBV.toNat)) ⋆
                   array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)))
                     (cws.drop (5 + pBV.toNat)))) := by
              rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcws8Le,
                array64_split_at cfgPtr cws (4 + pBV.toNat) h4pLe,
                array64_split_at (cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)))
                  (cws.drop (4 + pBV.toNat)) 1 h1D, List.drop_drop]
              have htk1 := list_take1_drop_eq cws 0#64 h4pLt
              have hA1 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) =
                  cfgPtr + (32#64 + pBV * 8#64) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                  show (32#64 : BitVec 64).toNat = 32 from rfl,
                  show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt hp8Lt, h8_4p, Nat.mod_eq_of_lt h32p8Lt]
              have hA2 : cfgPtr + BitVec.ofNat 64 (8 * (4 + pBV.toNat)) +
                  BitVec.ofNat 64 (8 * 1) = cfgPtr + BitVec.ofNat 64 (8 * (5 + pBV.toNat)) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  h8_4p, h8_5p, Nat.mod_eq_of_lt h32p8Lt,
                  Nat.mod_eq_of_lt (by decide : 8 * 1 < 2 ^ 64), Nat.mod_eq_of_lt h40p8Lt]
              have h5p : 4 + pBV.toNat + 1 = 5 + pBV.toNat := by rw [Nat.add_right_comm]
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
                    let wc := cws.getD (4 + pBV.toNat) 0#64
                    have hwLeM : wc.toNat ≤ poolMBV.toNat := Nat.le_of_not_lt (by assumption)
                    have hclEq : clen = 32#64 + pBV * 8#64 + 8#64 + wc * pBV * 8#64 := by assumption
                    have h2 := congrArg BitVec.toNat hclEq
                    have hmul : wc.toNat * pBV.toNat ≤ 64 * 16384 :=
                      Nat.mul_le_mul (Nat.le_trans hwLeM hM64) hp16k
                    have hmulLt : wc.toNat * pBV.toNat < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt hmul (by decide)
                    have hmul8Lt : wc.toNat * pBV.toNat * 8 < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hmul) (by decide)
                    have hTotLt : 32 + pBV.toNat * 8 + 8 + wc.toNat * pBV.toNat * 8 < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right
                        (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hp16k) 32) 8)
                        (Nat.mul_le_mul_right 8 hmul)) (by decide)
                    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
                      BitVec.toNat_mul, BitVec.toNat_mul,
                      show (32#64 : BitVec 64).toNat = 32 from rfl,
                      show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt hp8Lt, Nat.mod_eq_of_lt h32p8Lt, Nat.mod_eq_of_lt h40p8Lt,
                      Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hmul8Lt,
                      Nat.mod_eq_of_lt hTotLt] at h2
                    have h8eq : 8 * cws.length = 8 * (5 + pBV.toNat + wc.toNat * pBV.toNat) := by
                      rw [hcwsLen8, h2, Nat.mul_add, h8_5p, Nat.mul_comm 8 (wc.toNat * pBV.toNat)]
                    simp only [↓reduceIte]
                    exact ⟨trivial, hwLeM, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h8eq⟩

private theorem solve_before_work_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen nBV pBV poolMBV : BitVec 64}
    {pBs cBs wBs : List UInt8} {hdrCur tmpP : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {k : Expr Val Cont [i64]}
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hwLen : wBs.length = wlen.toNat) (hw60 : wBs.length < 2 ^ 60) (hwGe168 : 168 ≤ wBs.length)
    (hMM : poolMBV.toNat ≤ l0CardMaxM) (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : 1 ≤ nBV.toNat → nBV.toNat ≤ bwenMaxDim → 1 ≤ pBV.toNat → pBV.toNat ≤ l0CardMaxP →
      bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBs.length →
      wp Γ Q X k m1) :
    wp Γ Q X (sBeforeWork wlen nBV pBV poolMBV k) m1 := by
  have hRet0 : Q (0#64, ()) m1 := by
    obtain ⟨hL, _, hEq⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      hhdrL htmpL hwGe168 hw60
    refine hQ 0#64 _ m1 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; exact sep_cast hm1 (by ac_rfl)
  unfold sBeforeWork
  sym =>
    fcall hWork
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hNeedNe0 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≠ 0 := by
          intro h0
          have hne : BitVec.ofNat 64
              (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0) ≠ 0#64 := by assumption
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
        have hNeedLt64 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 < 2 ^ 64 :=
          Nat.lt_trans (bwenL0CardWorkBytes_lt hnM hpM (Nat.le_trans hMM (by decide))) (by decide)
        have hwLeNeed : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 ≤ wBs.length := by
          have h1 : bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat 0 % 2 ^ 64 ≤
              wlen.toNat := by assumption
          rw [Nat.mod_eq_of_lt hNeedLt64, ← hwLen] at h1; exact h1
        exact hk hn1 hnM hp1 hpM hwLeNeed

private theorem solve_post_temp_parse_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Val f64 → Val i64 → Val i64 → Val i64 →
      Val Ty.bool → Val Ty.bool → Val i64 → Expr Val Cont [i64]}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hpLen : pBs.length = plen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hwGe168 : 168 ≤ wBs.length) (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : ∀ (ps1 : BwenProbStruct) (pws1 cws : List (BitVec 64)) (maxNodes : BitVec 64)
      (m1 : Mem 64),
      let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let kBV := cws.getD 3 0#64
      let poolMBV := (flags >>> 8) &&& 255#64
      bytes64 pws1 = pBs → ps1.n = pws1.getD 2 0#64 → ps1.p = pws1.getD 3 0#64 →
      (flags &&& 8#64) = 0#64 → 1 ≤ poolMBV.toNat → poolMBV.toNat ≤ l0CardMaxM →
      kBV.toNat ≤ ps1.p.toNat → bytes64 cws = cBs → 4 ≤ cws.length →
      f64IsFinite tol = true → 0 ≤ f64ValRat tol →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
          0#64, 0#64, 0#64] ⋆
        array64 (workPtr + 64#64) ps1.toWords ⋆
        bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 →
      wp Γ Q X (k ps1.n ps1.p tol flags kBV poolMBV
        ((flags &&& 4#64) != 0#64) ((flags &&& 1#64) != 0#64) maxNodes) m1) :
    wp Γ Q X (sPostTemp probPtr plen cfgPtr workPtr k) m0 := by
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
  unfold sPostTemp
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
                have hM1 : 1 ≤ poolMBV.toNat := Nat.pos_of_ne_zero fun h0 => by
                  have hne : poolMBV ≠ 0#64 := by assumption
                  exact hne (BitVec.eq_of_toNat_eq (by simpa using h0))
                have hMM : poolMBV.toNat ≤ l0CardMaxM := by
                  have hng : (cws.getD 2 0#64).toNat / 256 % 256 ≤ 64 := by assumption
                  have hpeq : poolMBV.toNat = (cws.getD 2 0#64).toNat / 256 % 256 := by
                    dsimp only [poolMBV]
                    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
                    have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
                    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
                  exact hpeq ▸ hng
                have hKLe : (cws.getD 3 0#64).toNat ≤ ps1.p.toNat :=
                  Nat.le_of_not_lt (by assumption)
                have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                    array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                    bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 := by
                  unfold OpaqueFrame at hm1Read; dsimp only [Rcf] at hm1Read
                  unfold BwenProbStruct.toWords; rw [hCfgHdr]
                  exact sep_cast hm1Read (by ac_rfl)
                have hJmax : ∀ maxNodes : BitVec 64, J (maxNodes, ()) m1 := fun maxNodes =>
                  hJ (maxNodes, ()) m1
                    (hk ps1 pws1 cws maxNodes m1 hPws1 hLay1.2.2.2.2.1 hLay1.2.2.2.2.2.1
                      hFlagsPath0 hM1 hMM hKLe hcwsB hcwsGe4 htolF htolNN hmAfter)
                clear hJ hm1Read hmAfter
                sym => fsteps_nogrp

private theorem solve_after_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hcLen : cBs.length = clen.toNat) (hwLen : wBs.length = wlen.toNat)
    (hw60 : wBs.length < 2 ^ 60) (hwGe64 : 64 ≤ wBs.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : 168 ≤ wBs.length → 32 ≤ cBs.length → cBs.length % 8 = 0 →
      wp Γ Q X (k 104#64 192#64) m0) :
    wp Γ Q X (sAfterInit clen wlen k) m0 := by
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  have hRet0 : Q (0#64, ()) m0 := by
    obtain ⟨hL, hEq⟩ := rejoin_work_hdr64 (workPtr := workPtr) (wBs := wBs)
      (hdr := initHdr) rfl hwGe64 hw60
    refine hQ 0#64 _ m0 hL (Or.inl rfl) ?_ (fun h => by cases h)
    rw [hEq]; dsimp only [initHdr]; exact sep_cast hm0 (by ac_rfl)
  unfold sAfterInit
  sym =>
    fsteps_nogrp
    · tactic => exact hRet0
    · tactic => exact hRet0
    · tactic => exact hRet0
    · ftactic =>
        have hwGe168 : 168 ≤ wBs.length := hwLen ▸ (by assumption)
        have hcGe32 : 32 ≤ cBs.length := hcLen ▸ Nat.le_of_not_lt (by assumption)
        have hcMod8 : cBs.length % 8 = 0 := hcLen ▸ toNat_mod8_of_and7 clen (by assumption)
        exact hk hwGe168 hcGe32 hcMod8

private theorem solve_mid_init_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr h4 h5 h6 h7 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64} {k : Expr Val Cont [i64]}
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) m0)
    (hk : ∀ mNext,
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆
        bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext →
      wp Γ Q X k mNext) :
    wp Γ Q X (sMidInit workPtr k) m0 := by
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  unfold sMidInit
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
        exact hk mNext hmNext'
      · sym =>
          fsteps_nogrp
          tactic => dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; assumption

private theorem solve_top_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr cfgPtr workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64} {k : Expr Val Cont [i64]}
    (hwLen : wlen.toNat = wBs.length) (hw60 : wBs.length < 2 ^ 60)
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wOut) →
      Q (rc, ()) m')
    (hk : ∀ (h4 h5 h6 h7 : BitVec 64) (mMid : Mem 64),
      wBs.length % 8 = 0 → 64 ≤ wBs.length →
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
        OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) mMid →
      wp Γ Q X k mMid) :
    wp Γ Q X (sTop workPtr wlen k) mem := by
  have hRet0Same : Q (0#64, ()) mem :=
    hQ 0#64 wBs mem rfl (Or.inl rfl) hm (fun h => by cases h)
  unfold sTop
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
          fstep; fsteps_nogrp
          ftactic =>
            refine wp_join0 (fun mMid => (array64 workPtr [0#64, ivNInfBits, ivPInfBits,
                ivPInfBits, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mMid)
              (fun _ mMid hmMid => hk h4 h5 h6 h7 mMid hwMod8 hwGe64 hmMid) (fun J hJ => ?_)
            sym =>
              fsteps_nogrp
              fstep; fsteps_nogrp
              tactic => dsimp only [ivNInfBits, ivPInfBits]; assumption

/-- Arena `BWN1` parser WP proof for `bwen_l0_card_parse_prob_arena` (`<= std3`), reusing
`Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp` directly via definitional body equality! -/
public theorem bwen_l0_card_parse_prob_arena_wp (Γ : Env)
    (hSz : Γ.Has "bwen_prob_bytes_size" bwenProbBytesSizeSpec) :
    ∀ xs m Q X, bwenL0CardParseProbArenaSpec xs m Q X →
      Func.wp Γ bwen_l0_card_parse_prob_arena_body xs m Q X :=
  Solver.ArenaInit.bwen_vsolv_parse_prob_arena_wp Γ hSz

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
  unfold Func.wp
  rw [solve_body_decomp]
  refine solve_top_wp hwLen hw60 hm hQ fun h4 h5 h6 h7 mMid hwMod8 hwGe64 hmMid => ?_
  refine solve_mid_init_hdr_wp hmMid fun mInit hmInit => ?_
  refine solve_after_init_hdr_wp hcLen.symm hwLen.symm hw60 hwGe64 hmInit hQ
    fun hwGe168 hcGe32 hcMod8 => ?_
  refine solve_post_temp_parse_wp hParse hpLen.symm hp60 hc60 hw60 hwGe168 hcGe32 hcMod8 hmInit hQ
    fun ps1 pws1 cws maxNodes m1 hPws1 hnEq1 hpEq1 hFlagsPath0 hM1 hMM hKLe hcwsB hcwsGe4
      htolF htolNN hm1 => ?_
  let tol := cws.getD 0 0#64; let flags := cws.getD 2 0#64; let kBV := cws.getD 3 0#64
  let poolMBV := (flags >>> 8) &&& 255#64
  let hasWarm := (flags &&& 4#64) != 0#64; let exactCard := (flags &&& 1#64) != 0#64
  refine solve_before_work_wp hWork hwLen.symm hw60 hwGe168 hMM rfl rfl hm1 hQ
    fun hn1 hnM hp1 hpM hwLeNeed => ?_
  refine solve_after_work_wp hcLen.symm hc60 hw60 hwGe168 hpM hMM hcwsB rfl rfl hm1 hQ
    fun warmCntBV wBsCur hwCurL hcwsShape hmCur => ?_
  refine solve_post_slab_wp rfl rfl hn1 hnM hp1 hpM hM1 hMM (hwCurL.symm ▸ hwLeNeed)
    (hwCurL.symm ▸ hwMod8) (hwCurL.symm ▸ hw60) hcwsB hcwsShape hmCur
    fun hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 sw0 sw1 sw2 sw3 sw4 sw5 sw6 sw7 sw8 sw9 sw10 sw11
      sw12 sw13 sw14 sw15 sw16 sw17 sw18 sw19 sw20 sw21 sw22 sw23
      pHiW pBetaW probW w2nW bcW tcW rcW cjW gW curB stkB tailB
      hlam0L hWarmCfg hpHiL hpBetaL hpL hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
      hCfgSplit hSlabRejoin hm0Pack => ?_
  let n := ps1.n.toNat; let p := ps1.p.toNat; let M := poolMBV.toNat
  let stride := bwenAlign8 p; let oPHi := bwenOutHdrBytes
  let oPBeta := oPHi + M * 8; let oProb := oPBeta + M * p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * n * 8; let oTCand := oBCand + p * 8
  let oRCand := oTCand + n * 8; let oCj := oRCand + n * 8
  let oG := oCj + p * 8; let oCur := oG + p * 8
  let oStk := oCur + stride; let oEnd := oStk + (p + 2) * stride
  let lam0Ws := (cws.drop 4).take p; let warmBetaWs := cws.drop (5 + p)
  let RcfgTail : Mem 64 → Prop :=
    array64 cfgPtr (cws.take 4) ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64) [cws.getD (4 + p) 0#64] else emp) ⋆
      bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
  let RwarmOpt : Mem 64 → Prop :=
    (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame RcfgTail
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
    array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆ RwarmOpt
  have hmP2 : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) m1 := by
    dsimp only [Rother, RwarmOpt, RcfgTail] at hm0Pack ⊢
    unfold OpaqueFrame at hm0Pack ⊢
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, M, lam0Ws, warmBetaWs, hasWarm] at hm0Pack ⊢
    exact sep_cast hm0Pack (by fperm)
  have hErrP2 : ∀ (prob' : List (BitVec 64)) (mErr : Mem 64), prob'.length = 13 →
      (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) prob' ⋆
        array64 (cfgPtr + 32#64) lam0Ws ⋆
        array64 workPtr [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7] ⋆ OpaqueFrame Rother) mErr →
      Q (0#64, ()) mErr := by
    intro prob' mErr hp' hmErr
    let hdrErr := [hw0, hw1, hw2, hw3, 1#64, hw5, hw6, hw7]
    let stW := [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
      sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23]
    obtain ⟨wBs', hL', _, _, _, hEq'⟩ :=
      hSlabRejoin hdrErr pHiW pBetaW prob' stW w2nW bcW tcW rcW cjW gW curB stkB
        rfl hpHiL hpBetaL hp' rfl hw2L hbcL htcL hrcL hcjL hgL hcurL hstkL
    refine hQ 0#64 wBs' mErr (hL'.trans hwCurL) (Or.inl rfl) ?_ (fun h => by cases h)
    dsimp only [Rother, RwarmOpt, RcfgTail] at hmErr; unfold OpaqueFrame at hmErr
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, M, lam0Ws, warmBetaWs, hdrErr, stW, hasWarm] at hmErr hEq' hCfgSplit ⊢
    rw [hEq', hCfgSplit]; exact sep_cast hmErr (by fperm)
  refine solve_parse2_wp hParse hVal hpLen.symm hp60 hPws1 (by rw [← hnEq1]) (by rw [← hpEq1])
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
      array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest
  have hm2St : (array64 (workPtr + BitVec.ofNat 64 oSt)
      [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8, sw9, sw10, sw11,
       sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22, sw23] ⋆
      OpaqueFrame Rst) m2 := by
    dsimp only [Rother, RwarmOpt, Rst, Rrest, RcfgTail] at hm2Val ⊢
    unfold OpaqueFrame at hm2Val ⊢
    exact sep_cast hm2Val (by fperm)
  refine solve_post_val_wp hm2St fun mInit hmInitSt => ?_
  let stInit : BwenL0CardStateStruct :=
    { cert := { D_lo := ivNInfBits, P_hi := ivPInfBits, gap_hi := ivPInfBits,
                rad_hi := ivPInfBits, tmp_lo := sw4, tmp_hi := sw5, certified := 0#64,
                screenedCount := 0#64, errCode := 0#64 }
      pPoolPHi := workPtr + BitVec.ofNat 64 oPHi, pPoolBeta := workPtr + BitVec.ofNat 64 oPBeta,
      pBetaCand := workPtr + BitVec.ofNat 64 oBCand, pThetaCand := workPtr + BitVec.ofNat 64 oTCand,
      pRCand := workPtr + BitVec.ofNat 64 oRCand, pWork2n := workPtr + BitVec.ofNat 64 oW2n,
      pCjBuf := workPtr + BitVec.ofNat 64 oCj, pGBuf := workPtr + BitVec.ofNat 64 oG,
      pCurAssign := workPtr + BitVec.ofNat 64 oCur, pStackBuf := workPtr + BitVec.ofNat 64 oStk,
      cardK := kBV, poolM := poolMBV, poolLen := 0#64, minDLo := ivPInfBits,
      nodesExplored := 0#64 }
  let sbInit : L0CardBufs :=
    { poolPHiWs := pHiW, poolBetaWs := pBetaW, betaCandWs := bcW, thetaCandWs := tcW,
      rCandWs := rcW, w2nWs := w2nW, cjWs := cjW, gWs := gW,
      curAssignBs := curB, stackBs := stkB }
  have hmWarm0 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆
      array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      L0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stInit sbInit ⋆
      (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest) mInit := by
    dsimp only [Rst, Rrest, RcfgTail] at hmInitSt ⊢; unfold OpaqueFrame at hmInitSt ⊢
    unfold L0CardStateMem; dsimp only [stInit, sbInit]; exact sep_cast hmInitSt (by fperm)
  refine solve_warm_wp (flags := flags) hPrimal hPoolIns (by rw [hPpEq]) rfl hValP hL0P hM1 hMM
    rfl ⟨hpHiL, by rw [hPpEq]; exact hpBetaL, by rw [hPpEq]; exact hbcL,
      by rw [hPnEq]; exact htcL, by rw [hPnEq]; exact hrcL, by rw [hPnEq]; exact hw2L,
      by rw [hPpEq]; exact hcjL, by rw [hPpEq]; exact hgL, by rw [hPpEq]; exact hcurL,
      by rw [hPpEq]; exact hstkL⟩
    (by rw [hPpEq]; exact hlam0L) hlamVal (fun hw => by rw [hPpEq]; exact hWarmCfg hw) hmWarm0
    fun st1 sb1 mW hWf1 hPt1 hPlen1 hFin1 hValid1 hmW => ?_
  have hSt1K : st1.cardK = kBV := hPt1.2.2.2.2.2.2.2.2.2.2.1
  have hSt1M : st1.poolM = poolMBV := hPt1.2.2.2.2.2.2.2.2.2.2.2
  refine solve_post_warm_wp hDfs hValP hL0P hM1 hMM hSt1M (by rw [hSt1K, hPpEq]; exact hKLe)
    hPlen1 hWf1 (by rw [hPpEq]; exact hlam0L) hlamVal htolF htolNN hFin1
    (by rw [hSt1K]; exact hValid1) hmW fun okD stF sbF mF hWfF hPtF hPlenF hFinF hmF hokD => ?_
  let RwarmTail : Mem 64 → Prop :=
    (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
      OpaqueFrame Rrest
  let Rfin : Mem 64 → Prop :=
    ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆ array64 (cfgPtr + 32#64) lam0Ws ⋆
      array64 stF.pPoolBeta sbF.poolBetaWs ⋆ array64 stF.pBetaCand sbF.betaCandWs ⋆
      array64 stF.pThetaCand sbF.thetaCandWs ⋆ array64 stF.pRCand sbF.rCandWs ⋆
      array64 stF.pWork2n sbF.w2nWs ⋆ array64 stF.pCjBuf sbF.cjWs ⋆
      array64 stF.pGBuf sbF.gWs ⋆ array (t := i8) stF.pCurAssign sbF.curAssignBs ⋆
      array (t := i8) stF.pStackBuf sbF.stackBs ⋆ OpaqueFrame RwarmTail
  have hmFEp : (array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
      BwenL0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stF ⋆
      array64 stF.pPoolPHi sbF.poolPHiWs ⋆ OpaqueFrame Rfin) mF := by
    unfold L0CardStateMem at hmF
    dsimp only [Rfin, RwarmTail, Rrest, RcfgTail] at hmF ⊢; unfold OpaqueFrame at hmF ⊢
    exact sep_cast hmF (by fperm)
  refine solve_epilogue_wp hWfF.1 hPlenF hMM hmFEp fun bestP worstP m' hBW hm' => ?_
  have hPtAll := l0CardPtEq_trans hPtF hPt1
  let hdrOut : List (BitVec 64) :=
    [if okD then 1#64 else 0#64, stF.minDLo, bestP, worstP,
     stF.cert.errCode, stF.nodesExplored, stF.poolLen, poolMBV]
  obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
    hSlabRejoin hdrOut sbF.poolPHiWs sbF.poolBetaWs ps2.toWords stF.toWords
      sbF.w2nWs sbF.betaCandWs sbF.thetaCandWs sbF.rCandWs sbF.cjWs sbF.gWs
      sbF.curAssignBs sbF.stackBs rfl hWfF.1 (by rw [← hPpEq]; exact hWfF.2.1) rfl rfl
      (by rw [← hPnEq]; exact hWfF.2.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.2.1)
      (by rw [← hPnEq]; exact hWfF.2.2.2.1) (by rw [← hPnEq]; exact hWfF.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.1) (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.1)
      (by rw [← hPpEq]; exact hWfF.2.2.2.2.2.2.2.2.2)
  have hmOut : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' := by
    dsimp only [Rfin, RwarmTail, Rrest, RcfgTail] at hm'; unfold OpaqueFrame at hm'
    rw [hPtAll.1, hPtAll.2.1, hPtAll.2.2.1, hPtAll.2.2.2.1, hPtAll.2.2.2.2.1,
      hPtAll.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.2.1,
      hPtAll.2.2.2.2.2.2.2.2.1, hPtAll.2.2.2.2.2.2.2.2.2.1] at hm'
    dsimp only [stInit] at hm'
    have h1 : (ProbMem (workPtr + BitVec.ofNat 64 oProb) ps2 pb2 ⋆ Rtail ⋆
        (array64 (cfgPtr + 32#64) lam0Ws ⋆ array64 workPtr hdrOut ⋆
          BwenL0CardStateMem (workPtr + BitVec.ofNat 64 oSt) stF ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) sbF.poolPHiWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) sbF.poolBetaWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) sbF.betaCandWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) sbF.thetaCandWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) sbF.rCandWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) sbF.w2nWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) sbF.cjWs ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) sbF.gWs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) sbF.curAssignBs ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) sbF.stackBs ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64 + 8#64) warmBetaWs else emp) ⋆
          array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + ps1.p * 8#64) [cws.getD (4 + p) 0#64]
           else emp) ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R)) m' := by
      dsimp only [hdrOut]; exact sep_cast hm' (by fperm)
    have h2 := hUnCarveAny h1
    unfold BwenProbMem BwenL0CardStateMem at h2
    dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
      oEnd, stride, n, p, M, lam0Ws, warmBetaWs, hasWarm] at h2 hEq' hCfgSplit ⊢
    rw [hEq', hCfgSplit]; exact sep_cast h2 (by fperm)
  cases okD
  · exact hQ 0#64 wBs' m' (hL'.trans hwCurL) (Or.inl rfl) hmOut (fun h => by cases h)
  · refine hQ 1#64 wBs' m' (hL'.trans hwCurL) (Or.inr rfl) hmOut fun _ => ?_
    have hDec : decodeProbWords pws2 = some P := by
      obtain ⟨P', hn', hp', hng', hdec, hX, hy, hc, hgp, hgk⟩ :=
        decodeProbWords_of_parsed_validated hLay2 hValP
      rw [unifiedProb_eq_of_fields hn' hp' hng' hX hy hc hgp hgk] at hdec; exact hdec
    obtain ⟨hLen1, hMinDF, hInv⟩ := hokD rfl
    rw [hSt1K] at hInv
    obtain ⟨hB, hW⟩ := hBW hLen1
    have hBestF : f64IsFinite bestP = true := hB ▸ (hFinF 0 hLen1).1
    have hWorstF : f64IsFinite worstP = true :=
      hW ▸ (hFinF (stF.poolLen.toNat - 1) (Nat.sub_lt hLen1 (by decide))).1
    have hHdr6 : hdrOut.getD 6 0#64 = BitVec.ofNat 64 stF.poolLen.toNat := by
      apply BitVec.eq_of_toNat_eq; dsimp only [hdrOut]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt stF.poolLen.isLt]; rfl
    have hHdr7 : hdrOut.getD 7 0#64 = BitVec.ofNat 64 M := by
      apply BitVec.eq_of_toNat_eq; dsimp only [hdrOut, M]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt poolMBV.isLt]; rfl
    refine ⟨pws2, cws, hdrOut, sbF.poolPHiWs, sbF.poolBetaWs, P, lam0, tol, cws.getD 1 0#64,
      flags, kBV, stF.poolLen.toNat, M, hPws2, hcwsB, hTakeH.symm, hTakePHi.symm,
      by rw [hPpEq]; exact hTakePBeta.symm, hDec, hL0P, rfl, rfl, rfl, rfl,
      htolF, htolNN, hFlagsPath0, rfl, hM1, hMM, hPpEq.symm ▸ hKLe, ?_, ?_, rfl, rfl,
      hMinDF, hBestF, hWorstF, hHdr6, hHdr7, hWfF.1, hWfF.2.1, hLen1, hPlenF, hFinF, hInv⟩
    · cases hw : (flags &&& 4#64) != 0#64
      · have hf0 : ((flags &&& 4#64) == 0#64) = true := by simpa [bne] using hw
        simp only [hf0, ↓reduceIte]
        have hcwsShape' := hcwsShape
        rw [hw] at hcwsShape'; simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape'
        exact hPpEq.symm ▸ hcwsShape'
      · have hf1 : ((flags &&& 4#64) == 0#64) = false := by simpa [bne] using hw
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        have hcwsShape' := hcwsShape
        rw [hw] at hcwsShape'; simp only [↓reduceIte] at hcwsShape'
        refine ⟨warmCntBV.toNat, ?_, hcwsShape'.2.1, ?_⟩
        · rw [hPpEq, hcwsShape'.1]; simp
        · rw [hPpEq]; exact hcwsShape'.2.2
    · intro j
      have hlamJ := hlamVal j
      have hj : j.val < p := by dsimp only [p]; rw [← hPpEq]; exact j.isLt
      have hget : cws.getD (4 + j.val) 0#64 = lam0Ws.getD j.val 0#64 := by
        simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_take,
          List.getElem?_drop, hj, ↓reduceIte]
      rw [hget]; exact hlamJ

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
            [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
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
              dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; framecalc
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

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
