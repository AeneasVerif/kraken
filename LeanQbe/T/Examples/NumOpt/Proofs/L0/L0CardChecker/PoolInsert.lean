/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.PoolInsert`: WP Proof for `l0c1_pool_insert` (`<= std3`)

Verifies `l0c1_pool_insert` (`bwen_l0_card_checker.h:437-483`), maintaining sorted pairwise-distinct
Top-`M` pool entries up to `p ≤ 16384`, `M ≤ 64`, with zero aliasing against `st->tmp_beta`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.PoolInsert

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bool_eq_of_bv32_toNat_eq
  bv_sub1_toNat fcmpLeaf_eq_zero_iff row_take_getD row_take_len)
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers (array64_adj_rows_split_eq
  array64_row_rejoin array64_row_split_eq pool_shift_step_post pool_write_post_decode)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit (bv_pos_of_ne0
  n_lt_succ_ne n_sub1_lt n_sub_lt)

/-! ## 1. Pure Arithmetic & `c0_subexpr!` Slice Helpers -/

private theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)
private theorem pool_adj_rearr {A B C1 C2 C3 C4 Cfull D E : Mem 64 → Prop}
    (h : Cfull = (C1 ⋆ C2 ⋆ (C3 ⋆ C4))) :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ (C3 ⋆ C4 ⋆ D ⋆ E)) = (A ⋆ B ⋆ Cfull ⋆ D ⋆ E) := by
  rw [h]; ac_rfl

private c0_subexpr! l0c1PoolShiftSub from l0c1_pool_insert_body at
  [to_jnz 2, jnzF, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private c0_subexpr! l0c1PoolWriteSub from l0c1PoolShiftSub at
  [to_group 1, body 0, to_group 1, body 0]

private abbrev poolStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆ l0c1StPoolShield stPtr st

private theorem pool_write_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV posBV : BitVec 64}
    {st0 : BwenL0C1StateStruct} {pHiWs pBetaWs pHiCur pBetaCur candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mCur : Mem 64}
    (_hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0c1MaxP)
    (_hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ l0c1MaxM)
    (_hlenLeM : st0.poolLen.toNat ≤ mBV.toNat)
    (hHiL : pHiCur.length = mBV.toNat) (hBetaL : pBetaCur.length = mBV.toNat * pBV.toNat)
    (hcandLen : candWs.length = pBV.toNat)
    (hPoolFin : PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs)
    (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hnlLe : newLenBV.toNat ≤ mBV.toNat)
    (hpiLt : posInitBV.toNat < newLenBV.toNat)
    (hpiLeOld : posInitBV.toNat ≤ st0.poolLen.toNat)
    (hTailOld : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < st0.poolLen.toNat)
    (hposLe : posBV.toNat ≤ posInitBV.toNat)
    (hLeft : ∀ k : Nat, k < posBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD (k * pBV.toNat + j.val) 0#64)
    (hMid : ∀ k : Nat, posBV.toNat < k → k ≤ posInitBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD ((k - 1) * pBV.toNat + j.val) 0#64)
    (hRight : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin pBV.toNat, pBetaCur.getD (k * pBV.toNat + j.val) 0#64 =
        pBetaWs.getD (k * pBV.toNat + j.val) 0#64)
    (hPrevLt : posBV.toNat > 0 → f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) < f64ValRat pHiBit)
    (hmCur :
      (poolStCells stPtr st0 ⋆
        array64 st0.pPoolPHi pHiCur ⋆ array64 st0.pPoolBeta pBetaCur ⋆
        array64 betaPtr candWs ⋆ R) mCur)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat
      let M := mBV.toNat
      let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenL0C1StateStruct := { st0 with poolLen := newLenBV }
      let pool' := decodePool p pHiWs' pBetaWs' newLenBV.toNat
      pHiWs'.length = M → pBetaWs'.length = M * p →
      pos ≤ posInitBV.toNat →
      PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
      (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
      (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
        f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
      (∀ i : Nat, i < newLenBV.toNat →
        pool'.entries.getD i (defaultTopMEntry p) =
          if i < pos then pool0.entries.getD i (defaultTopMEntry p)
          else if i = pos then cand
          else if i ≤ posInitBV.toNat then
            pool0.entries.getD (i - 1) (defaultTopMEntry p)
          else pool0.entries.getD i (defaultTopMEntry p)) →
      (BwenL0C1StateMem stPtr st' ⋆
        array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
        array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (l0c1PoolWriteSub stPtr betaPtr pHiBit pBV newLenBV posBV) mCur := by
  let p := pBV.toNat
  let M := mBV.toNat
  have hposM : posBV.toNat < M := Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
  let rowDst := (pBetaCur.drop (posBV.toNat * p)).take p
  have hRowLen : rowDst.length = p := row_take_len hBetaL hposM
  have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta) hBetaL hposM rfl hMM hpM
  have hmRow :
      (poolStCells stPtr st0 ⋆
        array64 st0.pPoolPHi pHiCur ⋆
        array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowDst ⋆
        array64 betaPtr candWs ⋆
        (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
         array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mCur := by
    dsimp only [rowDst]; rw [hRowSplit] at hmCur; fperm hmCur
  clear hmCur
  unfold l0c1PoolWriteSub
  sym =>
    fsteps_nogrp
    ftactic =>
      let pHiFinList := pHiCur.set posBV.toNat pHiBit
      have hHiFinLen : pHiFinList.length = M := by
        simp only [pHiFinList, List.length_set]; exact hHiL
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) mJ =>
          ∃ rowCur : List (BitVec 64),
            (poolStCells stPtr st0 ⋆
              array64 st0.pPoolPHi pHiFinList ⋆
              array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowCur ⋆
              array64 betaPtr candWs ⋆
              (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
               array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
                 (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mJ ∧
            rowCur.length = p ∧ jBV.toNat ≤ p ∧
            ∀ k : Nat, k < jBV.toNat → rowCur.getD k 0#64 = candWs.getD k 0#64)
        (fun (jBV, ()) _ => p - jBV.toNat)
        (fun Jc hJc => ?_) (fun Jc (jBV, ()) mJ hinvC ihC => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨rowDst, by dsimp only [pHiFinList]; framecalc, hRowLen, Nat.zero_le _,
              fun _ h => by simp at h⟩
      · rcases hinvC with ⟨rowCur, hmJ, hrcL, hjLe, hrcEq⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : jBV.toNat < p := by
                first | assumption | exact Nat.lt_of_not_ge (by assumption)
              rw [bv_inc jBV hjLt hpM rfl]; exact n_sub_lt hjLt
          · tactic =>
              have hjLt : jBV.toNat < p := by
                first | assumption | exact Nat.lt_of_not_ge (by assumption)
              have hj1 := bv_inc jBV hjLt hpM rfl
              have hjCand : jBV.toNat < candWs.length := hcandLen ▸ hjLt
              have hjRc : jBV.toNat < rowCur.length := hrcL ▸ hjLt
              refine ⟨rowCur.set jBV.toNat (candWs[jBV.toNat]'hjCand),
                by framecalc, by simp [hrcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
              rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjRc]
              by_cases hkj : k = jBV.toNat
              · subst hkj; simp only [↓reduceIte]; exact getElem_eq_getD candWs 0#64 hjCand rfl
              · simp only [hkj, ↓reduceIte]; exact hrcEq k (n_lt_succ_ne hk hkj)
          · tactic =>
              have hjEq : jBV.toNat = p := Nat.le_antisymm hjLe
                (by first | assumption | exact Nat.le_of_not_lt (by assumption))
              obtain ⟨hFinalBLen, hFinalBGet, hRejoin⟩ :=
                array64_row_rejoin (base := st0.pPoolBeta) hBetaL hrcL hposM rfl hMM hpM
              let pBetaFinal := pBetaCur.take (posBV.toNat * p) ++
                rowCur ++ pBetaCur.drop (posBV.toNat * p + p)
              obtain ⟨hFinNew, hEntries⟩ := pool_write_post_decode hHiL hPoolFin hpHiFin
                hcandFin hnlLe hpiLt hpiLeOld hposLe hTailOld hLeft hMid hRight
                (fun k hk => hrcEq k (hjEq.symm ▸ hk)) hFinalBGet
              refine hCont posBV.toNat pHiFinList pBetaFinal _
                hHiFinLen hFinalBLen hposLe hFinNew hPrevLt
                (fun k hk1 hk2 => (hMid (k + 1) (Nat.lt_succ_of_le hk1) hk2).2.1)
                hEntries ?_
              dsimp only [pBetaFinal]
              rw [← l0c1StMem_join_pool stPtr st0 newLenBV, ← hRejoin]
              framecalc

private theorem pool_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV : BitVec 64}
    {st0 : BwenL0C1StateStruct} {pHiWs pBetaWs candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ l0c1MaxM)
    (hlenLeM : st0.poolLen.toNat ≤ mBV.toNat)
    (hpHiLen : pHiWs.length = mBV.toNat) (hpBetaLen : pBetaWs.length = mBV.toNat * pBV.toNat)
    (hcandLen : candWs.length = pBV.toNat)
    (hPoolFin : PoolWordsFinite pBV.toNat st0.poolLen.toNat pHiWs pBetaWs)
    (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin pBV.toNat, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hnlLe : newLenBV.toNat ≤ mBV.toNat)
    (hpiLt : posInitBV.toNat < newLenBV.toNat)
    (hpiLeOld : posInitBV.toNat ≤ st0.poolLen.toNat)
    (hTailOld : ∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < st0.poolLen.toNat)
    (hmExp :
      (poolStCells stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat
      let M := mBV.toNat
      let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenL0C1StateStruct := { st0 with poolLen := newLenBV }
      let pool' := decodePool p pHiWs' pBetaWs' newLenBV.toNat
      pHiWs'.length = M → pBetaWs'.length = M * p →
      pos ≤ posInitBV.toNat →
      PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
      (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
      (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
        f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
      (∀ i : Nat, i < newLenBV.toNat →
        pool'.entries.getD i (defaultTopMEntry p) =
          if i < pos then pool0.entries.getD i (defaultTopMEntry p)
          else if i = pos then cand
          else if i ≤ posInitBV.toNat then
            pool0.entries.getD (i - 1) (defaultTopMEntry p)
          else pool0.entries.getD i (defaultTopMEntry p)) →
      (BwenL0C1StateMem stPtr st' ⋆
        array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
        array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (l0c1PoolShiftSub stPtr betaPtr pHiBit pBV newLenBV posInitBV) mem := by
  let p := pBV.toNat
  let M := mBV.toNat
  unfold l0c1PoolShiftSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (posBV, ()) mCur =>
          ∃ (pHiCur pBetaCur : List (BitVec 64)),
            (poolStCells stPtr st0 ⋆
              array64 st0.pPoolPHi pHiCur ⋆ array64 st0.pPoolBeta pBetaCur ⋆
              array64 betaPtr candWs ⋆ R) mCur ∧
            pHiCur.length = M ∧ pBetaCur.length = M * p ∧
            posBV.toNat ≤ posInitBV.toNat ∧
            (∀ k : Nat, k < posBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD (k * p + j.val) 0#64) ∧
            (∀ k : Nat, posBV.toNat < k → k ≤ posInitBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
              f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD ((k - 1) * p + j.val) 0#64) ∧
            (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat →
              pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
              ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 =
                pBetaWs.getD (k * p + j.val) 0#64))
        (fun (posBV, ()) _ => posBV.toNat)
        (fun Jw hJw => ?_) (fun Jw (posBV, ()) mCur hinvW ihW => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨pHiWs, pBetaWs, hmExp, hpHiLen, hpBetaLen, Nat.le_refl _,
              fun _ _ => ⟨rfl, fun _ => rfl⟩,
              fun _ h1 h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _),
              fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
      · rcases hinvW with ⟨pHiCur, pBetaCur, hmCur, hHiL, hBetaL, hposLe, hLeft, hMid, hRight⟩
        sym =>
          fstep
          ftactic =>
            have hExitShift :
                (posBV.toNat > 0 →
                  f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) < f64ValRat pHiBit) →
                J () mCur := fun hPrevLt =>
              hJ () mCur (pool_write_wp hp1 hpM hM1 hMM hlenLeM hHiL hBetaL hcandLen hPoolFin
                hpHiFin hcandFin hnlLe hpiLt hpiLeOld hTailOld hposLe hLeft hMid hRight
                hPrevLt hmCur hCont)
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hpos0 : 0 < posBV.toNat := by
                    first | assumption | exact bv_pos_of_ne0 (by assumption)
                  have hposM : posBV.toNat < M :=
                    Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
                  have hpm1 : (posBV - 1).toNat = posBV.toNat - 1 := bv_sub1_toNat hpos0
                  have hpm1Pos : posBV.toNat - 1 < posBV.toNat := n_sub1_lt hpos0
                  have hpm1M : posBV.toNat - 1 < M := Nat.lt_trans hpm1Pos hposM
                  have hpm1Hi : posBV.toNat - 1 < pHiCur.length := hHiL ▸ hpm1M
                  have hpm1Old : posBV.toNat - 1 < st0.poolLen.toNat :=
                    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpm1Pos hposLe) hpiLeOld
                  have hPrevEq : pHiCur[posBV.toNat - 1]'hpm1Hi =
                      pHiWs.getD (posBV.toNat - 1) 0#64 := by
                    rw [getElem_eq_getD pHiCur 0#64 hpm1Hi rfl]
                    exact (hLeft (posBV.toNat - 1) hpm1Pos).1
                  have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'hpm1Hi) = true := by
                    rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) hpm1Old).1
                  have hLeRat : f64ValRat pHiBit ≤
                      f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) := by
                    have hle : fcmpLeaf .le .d pHiBit
                        (pHiCur[posBV.toNat - 1]'hpm1Hi) = true := by assumption
                    rw [← hPrevEq]
                    exact (fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mp hle
                  let pHiNext := pHiCur.set posBV.toNat (pHiCur[posBV.toNat - 1]'hpm1Hi)
                  have hHiNextL : pHiNext.length = M := by
                    simp only [pHiNext, List.length_set]; exact hHiL
                  have hAdj := array64_adj_rows_split_eq (base := st0.pPoolBeta)
                    hBetaL hpos0 hposM rfl hMM hpM
                  let srcRow := (pBetaCur.drop ((posBV.toNat - 1) * p)).take p
                  let dstRow := (pBetaCur.drop (posBV.toNat * p)).take p
                  have hSrcLen : srcRow.length = p := row_take_len hBetaL hpm1M
                  have hDstLen : dstRow.length = p := row_take_len hBetaL hposM
                  clear hmCur
                  refine wp_loop_inv (ts := [i64])
                    (fun (jBV, ()) mS =>
                      ∃ dstCur : List (BitVec 64),
                        (poolStCells stPtr st0 ⋆
                          array64 st0.pPoolPHi pHiNext ⋆
                          array64 (st0.pPoolBeta + (posBV - 1#64) * pBV * 8#64) srcRow ⋆
                          array64 (st0.pPoolBeta + posBV * pBV * 8#64) dstCur ⋆
                          (array64 st0.pPoolBeta (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
                           array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
                             (pBetaCur.drop (posBV.toNat * p + p)) ⋆
                           array64 betaPtr candWs ⋆ R)) mS ∧
                        dstCur.length = p ∧ jBV.toNat ≤ p ∧
                        ∀ k : Nat, k < jBV.toNat → dstCur.getD k 0#64 = srcRow.getD k 0#64)
                    (fun (jBV, ()) _ => p - jBV.toNat)
                    (fun Js hJs => ?_) (fun Js (jBV, ()) mS hinvS ihS => ?_)
                  · sym =>
                      fsteps
                      tactic =>
                        refine ⟨dstRow, ?_, hDstLen, Nat.zero_le _, fun _ h => by simp at h⟩
                        dsimp only [pHiNext, srcRow, dstRow]
                        rw [pool_adj_rearr hAdj]; framecalc
                  · rcases hinvS with ⟨dstCur, hmS, hdcL, hjLe, hdcEq⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjLt : jBV.toNat < p := by
                            first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          rw [bv_inc jBV hjLt hpM rfl]; exact n_sub_lt hjLt
                      · tactic =>
                          have hjLt : jBV.toNat < p := by
                            first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          have hj1 := bv_inc jBV hjLt hpM rfl
                          have hjSrc : jBV.toNat < srcRow.length := hSrcLen ▸ hjLt
                          have hjDc : jBV.toNat < dstCur.length := hdcL ▸ hjLt
                          refine ⟨dstCur.set jBV.toNat (srcRow[jBV.toNat]'hjSrc),
                            by framecalc, by simp [hdcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
                          rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjDc]
                          by_cases hkj : k = jBV.toNat
                          · subst hkj; simp only [↓reduceIte]
                            exact getElem_eq_getD srcRow 0#64 hjSrc rfl
                          · simp only [hkj, ↓reduceIte]; exact hdcEq k (n_lt_succ_ne hk hkj)
                      · tactic => rw [hpm1]; exact n_sub1_lt hpos0
                      · tactic =>
                          have hjEq : jBV.toNat = p := Nat.le_antisymm hjLe
                            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                          obtain ⟨hNextBLen, hArrEq, hLeft', hMid', hRight'⟩ :=
                            pool_shift_step_post (base := st0.pPoolBeta) (pBV := pBV)
                              rfl hMM hpM hHiL hBetaL hdcL hnlLe hpiLt hpos0 hposM hposLe hpm1
                              hPrevEq hLeRat hLeft hMid hRight
                              (fun k hk => hdcEq k (hjEq.symm ▸ hk))
                          refine ⟨pHiNext, pBetaCur.take (posBV.toNat * p) ++ dstCur ++
                            pBetaCur.drop (posBV.toNat * p + p), ?_, hHiNextL, hNextBLen,
                            by rw [hpm1]; exact Nat.le_trans (Nat.sub_le _ 1) hposLe,
                            hLeft', hMid', hRight'⟩
                          dsimp only [p, srcRow] at hmS ⊢
                          rw [← hArrEq]; fperm hmS
              · tactic =>
                  intro hpos0
                  have hposM : posBV.toNat < M :=
                    Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
                  have hpm1Pos : posBV.toNat - 1 < posBV.toNat := n_sub1_lt hpos0
                  have hpm1Hi : posBV.toNat - 1 < pHiCur.length :=
                    hHiL ▸ Nat.lt_trans hpm1Pos hposM
                  have hpm1Old : posBV.toNat - 1 < st0.poolLen.toNat :=
                    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpm1Pos hposLe) hpiLeOld
                  have hPrevEq : pHiCur[posBV.toNat - 1]'hpm1Hi =
                      pHiWs.getD (posBV.toNat - 1) 0#64 := by
                    rw [getElem_eq_getD pHiCur 0#64 hpm1Hi rfl]
                    exact (hLeft (posBV.toNat - 1) hpm1Pos).1
                  have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'hpm1Hi) = true := by
                    rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) hpm1Old).1
                  have hNotLe : fcmpLeaf .le .d pHiBit
                      (pHiCur[posBV.toNat - 1]'hpm1Hi) = false := by assumption
                  rw [← hPrevEq]
                  exact Rat.not_le.mp fun hle => by
                    rw [(fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mpr hle] at hNotLe; cases hNotLe
              · tactic =>
                  intro hpos0
                  have hle0 : ¬((0 : BitVec 64).toNat < posBV.toNat) := by assumption
                  exact absurd hpos0 hle0

private theorem poolInsertDistinct_of_shift_post
    {p M len0 newLen pos posInit : Nat} {pHiWs pHi' pBetaWs pBeta' : List (BitVec 64)}
    {pHiBit : BitVec 64} {cand : TopMEntry p}
    (hM1 : 1 ≤ M) (hlenLeM : len0 ≤ M)
    (hsort : ∀ a b : Nat, a ≤ b → b < len0 →
      (decodePool p pHiWs pBetaWs len0).pHi a ≤ (decodePool p pHiWs pBetaWs len0).pHi b)
    (hIns : len0 < M ∨ (len0 = M ∧ cand.pHi ≤ (decodePool p pHiWs pBetaWs len0).pHi (M - 1)))
    (hNewLen : newLen = if len0 < M then len0 + 1 else M)
    (hPosInit : posInit = newLen - 1) (hposLe : pos ≤ posInit)
    (hPrevLt : pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit)
    (hRightLe : ∀ k : Nat, pos ≤ k → k < posInit →
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64))
    (hCandP : cand.pHi = f64ValRat pHiBit)
    (hEntries : ∀ i : Nat, i < newLen →
      (decodePool p pHi' pBeta' newLen).entries.getD i (defaultTopMEntry p) =
        if i < pos then (decodePool p pHiWs pBetaWs len0).entries.getD i (defaultTopMEntry p)
        else if i = pos then cand
        else if i ≤ posInit then
          (decodePool p pHiWs pBetaWs len0).entries.getD (i - 1) (defaultTopMEntry p)
        else (decodePool p pHiWs pBetaWs len0).entries.getD i (defaultTopMEntry p)) :
    decodePool p pHi' pBeta' newLen =
      poolInsertDistinct M (decodePool p pHiWs pBetaWs len0) cand := by
  let pool0 := decodePool p pHiWs pBetaWs len0
  have hNewPos : 1 ≤ newLen := by
    rw [hNewLen]; split; exact Nat.le_add_left 1 len0; exact hM1
  have hPiLeOld : posInit ≤ len0 := by
    rw [hPosInit, hNewLen]
    by_cases hlt : len0 < M
    · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]
      exact Nat.le_trans (Nat.sub_le M 1) (Nat.le_of_not_lt hlt)
  apply poolInsertDistinct_eq_of_shift pool0 cand
    (decodePool p pHi' pBeta' newLen) pos hM1
    (by rw [decodePool_len]; exact hlenLeM)
    (by rw [decodePool_len]; exact hsort)
    (by dsimp only [pool0]; rw [decodePool_len]; exact hIns)
    (by dsimp only [pool0]; rw [decodePool_len, decodePool_len]; exact hNewLen)
    (by rw [decodePool_len]; exact Nat.lt_of_le_of_lt hposLe (hPosInit ▸ n_sub1_lt hNewPos))
    (fun k hk => by
      have hp0 : 0 < pos := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
      have hpm1Lt : pos - 1 < len0 :=
        Nat.lt_of_lt_of_le (n_sub1_lt hp0) (Nat.le_trans hposLe hPiLeOld)
      have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
        dsimp only [pool0]; rw [decodePool_pHi hpm1Lt, hCandP]; exact hPrevLt hp0
      exact rat_lt_of_le_of_lt (hsort k (pos - 1) (Nat.le_sub_one_of_lt hk) hpm1Lt) hlt1)
    (fun k hk1 hk2 => by
      rw [decodePool_len] at hk2
      have hkPi : k < posInit := hPosInit ▸ hk2
      dsimp only [pool0]; rw [decodePool_pHi (Nat.lt_of_lt_of_le hkPi hPiLeOld), hCandP]
      exact hRightLe k hk1 hkPi)
    (fun i hi => by
      rw [decodePool_len] at hi
      dsimp only [pool0]
      rw [hEntries i hi]
      by_cases h1 : i < pos
      · simp [h1]
      · by_cases h2 : i = pos
        · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
        · have h3 : i ≤ posInit := hPosInit ▸ Nat.le_sub_one_of_lt hi
          simp only [h1, h2, h3, ↓reduceIte])

/-! ## 2. `l0c1_pool_insert_wp` -/

public section

theorem l0c1_pool_insert_wp (Γ : Env) :
    ∀ xs m Q X, l0c1PoolInsertSpec xs m Q X →
      Func.wp Γ l0c1_pool_insert_body xs m Q X := by
  rintro ⟨stPtr, betaPtr, pHiBit, pBV, mBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, candWs, R, hm, hp1, hpM, hM1, hMM, hstM, hlenLeM,
      hpHiLen, hpBetaLen, hcandLen, hpHiFin, hcandFin, hPoolFin, hDist0, hSort0, hQ⟩
  let p := pBV.toNat
  let M := mBV.toNat
  let len0 := st0.poolLen.toNat
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p :=
    ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hsort : ∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b := by
    intro a b hab hb; dsimp only [pool0]
    rw [decodePool_pHi (Nat.lt_of_le_of_lt hab hb), decodePool_pHi hb]; exact hSort0 a b hab hb
  have hRetSame :
      ((∃ idx < len0, suppEq cand.beta (pool0.beta idx) ∧ pool0.pHi idx ≤ cand.pHi) ∨
       ((∀ idx < len0, ¬ suppEq cand.beta (pool0.beta idx)) ∧
         len0 = M ∧ pool0.pHi (M - 1) ≤ cand.pHi)) →
      Q (st0.poolLen, ()) mem := by
    intro hwhy
    refine hQ st0.poolLen pHiWs pBetaWs mem hpHiLen hpBetaLen ?_ hlenLeM hPoolFin (Or.inl ⟨rfl, ?_⟩)
    · have hstEq : ({ st0 with poolLen := st0.poolLen } : BwenL0C1StateStruct) = st0 := rfl
      rw [hstEq]; exact hm
    · simpa only [pool0, cand, p, M, len0, decodePool_len] using hwhy
  have hmExp :
      (poolStCells stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem := by
    dsimp only [poolStCells]
    rw [l0c1StMem_split_pool stPtr st0] at hm; exact hm
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv_same (ts := [i64, i64])
          (fun (matchIdx, a, ()) => a.toNat ≤ len0 ∧ matchIdx.toNat ≤ len0 ∧
            (matchIdx.toNat < len0 →
              matchIdx.toNat < a.toNat ∧ suppEq cand.beta (pool0.beta matchIdx.toNat)) ∧
            (matchIdx.toNat = len0 →
              ∀ k : Nat, k < a.toNat → ¬ suppEq cand.beta (pool0.beta k)))
          (fun (_, a, ()) => len0 - a.toNat)
          (fun J1 hJ1 => ?_) (fun J1 (matchIdx, a, ()) hinv1 ih1 => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨Nat.zero_le _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _),
                fun _ _ h => by simp at h⟩
        · rcases hinv1 with ⟨haLe, hmLe, hmHit, hmMiss⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have haLt : a.toNat < len0 := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                have haM : a.toNat < M := Nat.lt_of_lt_of_le haLt hlenLeM
                have ha1 := bv_inc a haM hMM rfl
                let row := (pBetaWs.drop (a.toNat * p)).take p
                have hRowLen : row.length = p := row_take_len hpBetaLen haM
                have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta)
                  hpBetaLen haM rfl hMM hpM
                have hmRow :
                    (poolStCells stPtr st0 ⋆
                      array64 st0.pPoolPHi pHiWs ⋆
                      array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆
                      array64 betaPtr candWs ⋆
                      (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                       array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                         (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                  dsimp only [row, poolStCells]
                  rw [hRowSplit] at hmExp; fperm hmExp
                clear hmExp
                have haFin := hPoolFin a.toNat haLt
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv_same (ts := [.bool, i64])
                      (fun (same, j, ()) => j.toNat ≤ p ∧
                        (same = true ↔ ∀ k : Fin p, k.val < j.toNat →
                          (cand.beta k = 0 ↔ pool0.beta a.toNat k = 0)))
                      (fun (_, j, ()) => p - j.toNat)
                      (fun J2 hJ2 => ?_) (fun J2 (same, j, ()) hinv2 ih2 => ?_)
                    · sym => fsteps; tactic => exact ⟨Nat.zero_le _, by simp⟩
                    · rcases hinv2 with ⟨hjLe, hsame⟩
                      sym =>
                        fsteps_nogrp
                        · fstep
                          ftactic =>
                            have hjLt : j.toNat < p := by
                              first | assumption | exact Nat.lt_of_not_ge (by assumption)
                            have hj1 := bv_inc j hjLt hpM rfl
                            have hjRow : j.toNat < row.length := hRowLen ▸ hjLt
                            have hjCand : j.toNat < candWs.length := hcandLen ▸ hjLt
                            have hRowJ : row[j.toNat]'hjRow =
                                pBetaWs.getD (a.toNat * p + j.toNat) 0#64 := by
                              rw [getElem_eq_getD row 0#64 hjRow rfl]; exact row_take_getD hjLt
                            have hCandJ : candWs[j.toNat]'hjCand = candWs.getD j.toNat 0#64 :=
                              getElem_eq_getD candWs 0#64 hjCand rfl
                            have hBjFin : f64IsFinite (row[j.toNat]'hjRow) = true := by
                              rw [hRowJ]; exact haFin.2 ⟨j.toNat, hjLt⟩
                            have hCjFin : f64IsFinite (candWs[j.toNat]'hjCand) = true := by
                              rw [hCandJ]; exact hcandFin ⟨j.toNat, hjLt⟩
                            have hZ1 : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 = true ↔
                                cand.beta ⟨j.toNat, hjLt⟩ = 0 := by
                              dsimp only [cand]; rw [← hCandJ]; exact fcmpLeaf_eq_zero_iff hCjFin
                            have hZ2 : fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 = true ↔
                                pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := by
                              dsimp only [pool0]; rw [decodePool_beta haLt]; dsimp only
                              rw [← hRowJ]; exact fcmpLeaf_eq_zero_iff hBjFin
                            have hStepSame : ∀ same' : Bool,
                                (same' = true ↔
                                  same = true ∧ (cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                    pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0)) →
                                J (same', ()) mem := by
                              intro same' hS'
                              apply hJ (same', ()) mem
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hj1]; exact n_sub_lt hjLt
                                · tactic =>
                                    refine ⟨hj1.symm ▸ hjLt, ?_⟩
                                    rw [hj1, hS', hsame]
                                    constructor
                                    · intro ⟨hPrev, hCur⟩ k hk
                                      by_cases hkj : k.val = j.toNat
                                      · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                        subst hkf; exact hCur
                                      · exact hPrev k (n_lt_succ_ne hk hkj)
                                    · intro hAll
                                      refine ⟨fun k hk => hAll k (Nat.lt_succ_of_lt hk), ?_⟩
                                      exact hAll ⟨j.toNat, hjLt⟩ (Nat.lt_succ_self j.toNat)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hNe32 :
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'hjCand)
                                        0#64).toNat ≠
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (row[j.toNat]'hjRow)
                                        0#64).toNat := by
                                    assumption
                                  have hNe : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 ≠
                                      fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 := fun h =>
                                    hNe32 ((bool_eq_of_bv32_toNat_eq _ _).mpr h)
                                  constructor
                                  · intro h; cases h
                                  · intro ⟨_, hIff⟩
                                    exfalso; apply hNe
                                    have hIff' : cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                        pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := hIff
                                    cases h1 : fcmpLeaf .eq .d (candWs[j.toNat]'hjCand) 0#64 <;>
                                    cases h2 : fcmpLeaf .eq .d (row[j.toNat]'hjRow) 0#64 <;>
                                    simp_all
                              · tactic =>
                                  have hEq32 :
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'hjCand)
                                        0#64).toNat =
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (row[j.toNat]'hjRow)
                                        0#64).toNat := by
                                    assumption
                                  have hEq := (bool_eq_of_bv32_toNat_eq _ _).mp hEq32
                                  have hIff : cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                      pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := by
                                    rw [← hZ1, ← hZ2, hEq]
                                  change same = true ↔
                                    same = true ∧ (cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                      pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0)
                                  simp [hIff]
                        · fstep
                          ftactic =>
                            have hjEq : j.toNat = p := Nat.le_antisymm hjLe
                              (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                            have hSuppIff : same = true ↔ suppEq cand.beta (pool0.beta a.toNat) :=
                              by
                              rw [hsame]; constructor
                              · intro h k; exact h k (hjEq.symm ▸ k.isLt)
                              · intro h k _; exact h k
                            have hStepOuter : ∀ mNext : BitVec 64,
                                (mNext.toNat ≤ len0 ∧
                                 (mNext.toNat < len0 →
                                   mNext.toNat < a.toNat + 1 ∧
                                     suppEq cand.beta (pool0.beta mNext.toNat)) ∧
                                 (mNext.toNat = len0 →
                                   ∀ k : Nat, k < a.toNat + 1 →
                                     ¬ suppEq cand.beta (pool0.beta k))) →
                                J (mNext, ()) mem := by
                              intro mNext ⟨hmL, hmH, hmM⟩
                              apply hJ (mNext, ()) mem
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [ha1]; exact n_sub_lt haLt
                                · tactic => rw [ha1]; exact ⟨haLt, hmL, hmH, hmM⟩
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  exact ⟨Nat.le_of_lt haLt,
                                    fun _ => ⟨Nat.lt_succ_self _, hSuppIff.mp (by assumption)⟩,
                                    fun h => absurd (h ▸ haLt) (Nat.lt_irrefl _)⟩
                              · tactic =>
                                  refine ⟨hmLe,
                                    fun hlt => ⟨Nat.lt_succ_of_lt (hmHit hlt).1, (hmHit hlt).2⟩,
                                    fun heq => by
                                      have hne : matchIdx ≠ st0.poolLen := by assumption
                                      exact absurd (BitVec.eq_of_toNat_eq heq) hne⟩
                              · tactic =>
                                  refine ⟨hmLe,
                                    fun hlt => ⟨Nat.lt_succ_of_lt (hmHit hlt).1, (hmHit hlt).2⟩,
                                    fun heq k hk => ?_⟩
                                  by_cases hka : k = a.toNat
                                  · subst hka; intro hs
                                    have hF : same = false := by assumption
                                    have hT := hSuppIff.mpr hs
                                    rw [hF] at hT; cases hT
                                  · exact hmMiss heq k (n_lt_succ_ne hk hka)
            · ftactic =>
                have haEq : a.toNat = len0 := Nat.le_antisymm haLe
                  (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                sym =>
                  fstep
                  ftactic =>
                    let shiftGoal : BitVec 64 → BitVec 64 → Prop := fun newLenBV posInitBV =>
                      newLenBV.toNat ≤ M ∧ posInitBV.toNat < newLenBV.toNat ∧
                      posInitBV.toNat ≤ len0 ∧
                      (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < len0) ∧
                      (∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
                        pHiWs'.length = M → pBetaWs'.length = M * p → pos ≤ posInitBV.toNat →
                        PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
                        (pos > 0 → f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
                        (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
                          f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
                        (∀ i : Nat, i < newLenBV.toNat →
                          (decodePool p pHiWs' pBetaWs' newLenBV.toNat).entries.getD i
                            (defaultTopMEntry p) =
                            if i < pos then pool0.entries.getD i (defaultTopMEntry p)
                            else if i = pos then cand
                            else if i ≤ posInitBV.toNat then
                              pool0.entries.getD (i - 1) (defaultTopMEntry p)
                            else pool0.entries.getD i (defaultTopMEntry p)) →
                        (BwenL0C1StateMem stPtr { st0 with poolLen := newLenBV } ⋆
                          array64 st0.pPoolPHi pHiWs' ⋆
                          array64 st0.pPoolBeta pBetaWs' ⋆ array64 betaPtr candWs ⋆ R) m' →
                        Q (newLenBV, ()) m')
                    have hShift : ∀ (newLenBV posInitBV : BitVec 64),
                        shiftGoal newLenBV posInitBV → J (newLenBV, posInitBV, ()) mem :=
                      fun newLenBV posInitBV ⟨hnlLe, hpiLt, hpiLeOld, hTailOld, hCont⟩ =>
                        hJ (newLenBV, posInitBV, ()) mem
                          (pool_shift_wp hp1 hpM hM1 hMM hlenLeM hpHiLen hpBetaLen hcandLen hPoolFin
                            hpHiFin hcandFin hnlLe hpiLt hpiLeOld hTailOld hmExp hCont)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hmLt : matchIdx.toNat < len0 := by
                            first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          have hmHi : matchIdx.toNat < pHiWs.length :=
                            hpHiLen ▸ Nat.lt_of_lt_of_le hmLt hlenLeM
                          have hSame := (hmHit hmLt).2
                          have hmFin := (hPoolFin matchIdx.toNat hmLt).1
                          have hmElem : pHiWs[matchIdx.toNat]'hmHi =
                              pHiWs.getD matchIdx.toNat 0#64 :=
                            getElem_eq_getD pHiWs 0#64 hmHi rfl
                          have hltBV : fcmpLeaf .lt .d pHiBit
                              (pHiWs[matchIdx.toNat]'hmHi) = true := by assumption
                          have hltRat : cand.pHi < pool0.pHi matchIdx.toNat := by
                            dsimp only [cand, pool0]; rw [decodePool_pHi hmLt, ← hmElem]
                            exact (fcmpLeaf_eq_rat_lt hpHiFin (by rw [hmElem]; exact hmFin)).mp
                              hltBV
                          refine ⟨hlenLeM, hmLt, Nat.le_of_lt hmLt, fun _ _ h => h, ?_⟩
                          intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt hRightLe
                            hEntries hm'
                          refine hQ st0.poolLen pHi' pBeta' m' hHiL' hBetaL' hm' hlenLeM hFin' ?_
                          refine Or.inr (Or.inl ⟨matchIdx.toNat, by rw [decodePool_len]; exact hmLt,
                            hSame, hltRat, ?_⟩)
                          apply poolUpdateSameSupp_eq_of_shift pool0 matchIdx.toNat pos cand
                            (decodePool p pHi' pBeta' len0)
                            (by rw [decodePool_len]; exact hmLt)
                            (by rw [decodePool_len]; exact hsort)
                            (Rat.le_of_lt hltRat)
                            (by rw [decodePool_len, decodePool_len])
                            hposLe
                            (fun k hk => by
                              have hp0 : 0 < pos := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
                              have hpm1Lt : pos - 1 < len0 :=
                                Nat.lt_trans (Nat.lt_of_lt_of_le (n_sub1_lt hp0) hposLe) hmLt
                              have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
                                dsimp only [pool0, cand]; rw [decodePool_pHi hpm1Lt]
                                exact hPrevLt hp0
                              exact rat_lt_of_le_of_lt
                                (hsort k (pos - 1) (Nat.le_sub_one_of_lt hk) hpm1Lt) hlt1)
                            (fun k hk1 hk2 => by
                              dsimp only [pool0, cand]
                              rw [decodePool_pHi (Nat.lt_trans hk2 hmLt)]
                              exact hRightLe k hk1 hk2)
                            (fun i hi => by rw [decodePool_len] at hi; exact hEntries i hi)
                      · tactic =>
                          have hmLt : matchIdx.toNat < len0 := by
                            first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          have hmHi : matchIdx.toNat < pHiWs.length :=
                            hpHiLen ▸ Nat.lt_of_lt_of_le hmLt hlenLeM
                          have hSame := (hmHit hmLt).2
                          have hmFin := (hPoolFin matchIdx.toNat hmLt).1
                          have hmElem : pHiWs[matchIdx.toNat]'hmHi =
                              pHiWs.getD matchIdx.toNat 0#64 :=
                            getElem_eq_getD pHiWs 0#64 hmHi rfl
                          have hnotLt : fcmpLeaf .lt .d pHiBit
                              (pHiWs[matchIdx.toNat]'hmHi) = false := by assumption
                          have hgeRat : pool0.pHi matchIdx.toNat ≤ cand.pHi := by
                            refine Classical.byContradiction fun hgt => ?_
                            have hlt' : f64ValRat pHiBit <
                                f64ValRat (pHiWs[matchIdx.toNat]'hmHi) := by
                              dsimp only [cand, pool0] at hgt
                              rw [decodePool_pHi hmLt, ← hmElem] at hgt
                              exact Rat.not_le.mp hgt
                            rw [(fcmpLeaf_eq_rat_lt hpHiFin (hmElem ▸ hmFin)).mpr hlt'] at hnotLt
                            cases hnotLt
                          exact hRetSame (Or.inl ⟨matchIdx.toNat, hmLt, hSame, hgeRat⟩)
                      · ftactic =>
                          have hmEq : matchIdx.toNat = len0 := Nat.le_antisymm hmLe
                            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                          have hDist : ∀ k : Nat, k < len0 → ¬ suppEq cand.beta (pool0.beta k) :=
                            fun k hk => hmMiss hmEq k (haEq.symm ▸ hk)
                          sym =>
                            fstep
                            ftactic =>
                              have hShiftB : ∀ (newLenBV posInitBV : BitVec 64),
                                  shiftGoal newLenBV posInitBV →
                                  J (newLenBV, posInitBV, ()) mem :=
                                fun newLenBV posInitBV hP => hJ (newLenBV, posInitBV, ()) mem
                                  (by sym => fsteps_nogrp)
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hFull : len0 = M := by
                                      have he : st0.poolLen = mBV := by assumption
                                      dsimp only [len0, M]; rw [he]
                                    have hMm1 : (mBV - 1).toNat = M - 1 := bv_sub1_toNat hM1
                                    have hMm1Lt : M - 1 < M := n_sub1_lt hM1
                                    have hLastHi : M - 1 < pHiWs.length := hpHiLen ▸ hMm1Lt
                                    have hLastOld : M - 1 < len0 := hFull.symm ▸ hMm1Lt
                                    have hLastElem : pHiWs[M - 1]'hLastHi =
                                        pHiWs.getD (M - 1) 0#64 :=
                                      getElem_eq_getD pHiWs 0#64 hLastHi rfl
                                    have hLastFin : f64IsFinite (pHiWs.getD (M - 1) 0#64) = true :=
                                      (hPoolFin (M - 1) hLastOld).1
                                    have hltBV : fcmpLeaf .lt .d pHiBit
                                        (pHiWs[M - 1]'hLastHi) = true := by assumption
                                    have hltRat : cand.pHi < pool0.pHi (M - 1) := by
                                      dsimp only [cand, pool0]
                                      rw [decodePool_pHi hLastOld, ← hLastElem]
                                      exact (fcmpLeaf_eq_rat_lt hpHiFin
                                        (hLastElem ▸ hLastFin)).mp hltBV
                                    refine ⟨Nat.le_refl _, hMm1.symm ▸ hMm1Lt,
                                      hMm1.symm ▸ Nat.le_of_lt hLastOld,
                                      fun k h1 h2 => absurd h2 (Nat.not_lt_of_ge (Nat.le_trans
                                        (Nat.le_of_eq
                                          (show M = M - 1 + 1 from (Nat.sub_add_cancel hM1).symm))
                                        (Nat.succ_le_of_lt (hMm1 ▸ h1)))), ?_⟩
                                    intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                      hRightLe hEntries hm'
                                    refine hQ mBV pHi' pBeta' m' hHiL' hBetaL' hm' (Nat.le_refl _)
                                      hFin' ?_
                                    refine Or.inr (Or.inr ⟨fun k hk =>
                                      hDist k (by rw [decodePool_len] at hk; exact hk),
                                      Or.inr ⟨by rw [decodePool_len]; exact hFull, hltRat⟩, ?_⟩)
                                    exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                      (Or.inr ⟨hFull, Rat.le_of_lt hltRat⟩)
                                      (by dsimp only [len0, M] at hFull ⊢
                                          rw [hFull, ite_eq_right (Nat.lt_irrefl _)])
                                      hMm1 hposLe hPrevLt hRightLe rfl hEntries
                                · tactic =>
                                    have hFull : len0 = M := by
                                      have he : st0.poolLen = mBV := by assumption
                                      dsimp only [len0, M]; rw [he]
                                    have hMm1Lt : M - 1 < M := n_sub1_lt hM1
                                    have hLastHi : M - 1 < pHiWs.length := hpHiLen ▸ hMm1Lt
                                    have hLastOld : M - 1 < len0 := hFull.symm ▸ hMm1Lt
                                    have hLastElem : pHiWs[M - 1]'hLastHi =
                                        pHiWs.getD (M - 1) 0#64 :=
                                      getElem_eq_getD pHiWs 0#64 hLastHi rfl
                                    have hLastFin : f64IsFinite (pHiWs.getD (M - 1) 0#64) = true :=
                                      (hPoolFin (M - 1) hLastOld).1
                                    have hnotLt : fcmpLeaf .lt .d pHiBit
                                        (pHiWs[M - 1]'hLastHi) = false := by assumption
                                    have hgeRat : pool0.pHi (M - 1) ≤ cand.pHi := by
                                      refine Classical.byContradiction fun hgt => ?_
                                      have hlt' : f64ValRat pHiBit <
                                          f64ValRat (pHiWs[M - 1]'hLastHi) := by
                                        dsimp only [cand, pool0] at hgt
                                        rw [decodePool_pHi hLastOld, ← hLastElem] at hgt
                                        exact Rat.not_le.mp hgt
                                      rw [(fcmpLeaf_eq_rat_lt hpHiFin
                                        (hLastElem ▸ hLastFin)).mpr hlt'] at hnotLt
                                      cases hnotLt
                                    exact hRetSame (Or.inr ⟨hDist, hFull, hgeRat⟩)
                                · tactic =>
                                    have hLtM : len0 < M := Nat.lt_of_le_of_ne hlenLeM fun h =>
                                      (by assumption : st0.poolLen ≠ mBV) (BitVec.eq_of_toNat_eq h)
                                    have hl1 := bv_inc st0.poolLen hLtM hMM rfl
                                    refine ⟨hl1.symm ▸ hLtM, hl1.symm ▸ Nat.lt_succ_self len0,
                                      Nat.le_refl _,
                                      fun k h1 h2 => absurd (Nat.le_of_lt_succ (by rwa [hl1] at h2))
                                        (Nat.not_le_of_gt h1), ?_⟩
                                    intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                      hRightLe hEntries hm'
                                    refine hQ (st0.poolLen + 1) pHi' pBeta' m' hHiL' hBetaL' hm'
                                      (hl1.symm ▸ hLtM) hFin' ?_
                                    refine Or.inr (Or.inr ⟨fun k hk =>
                                      hDist k (by rw [decodePool_len] at hk; exact hk),
                                      Or.inl (by rw [decodePool_len]; exact hLtM), ?_⟩)
                                    exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                      (Or.inl hLtM)
                                      (by dsimp only [len0, M] at hLtM ⊢
                                          rw [hl1, ite_eq_left hLtM])
                                      (by rw [hl1, Nat.add_sub_cancel])
                                      hposLe hPrevLt hRightLe rfl hEntries
    · tactic =>
        exfalso
        have hfinMask := (f64IsFinite_iff_expMask pHiBit).mp hpHiFin
        first
        | exact hfinMask (by assumption)
        | (have hm0 : mBV = 0 := by assumption
           exact absurd (show 1 ≤ (0 : BitVec 64).toNat from hm0 ▸ hM1) (by decide))

end

#assert_std3 l0c1_pool_insert_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.PoolInsert
