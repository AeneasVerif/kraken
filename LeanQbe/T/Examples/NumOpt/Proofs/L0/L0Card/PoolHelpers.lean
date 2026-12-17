/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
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
# `NumOpt.Proofs.L0Card.PoolHelpers`: WP Proofs for `pool_insert` & `try_close_leaf`

Verifies the Top-`M` diverse solution pool operations (`<= std3`, zero `sorry`):
1. `bwen_l0_card_pool_insert_wp`: proves exact equivalence with `poolUpdateSameSupp` /
   `poolInsertDistinct` (from `Spec/L0TopMPool.lean`) plus `PoolWordsFinite` preservation!
2. `bwen_l0_card_try_close_leaf_wp`: proves Clause-1 complete-leaf closure witness extraction.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bool_eq_of_bv32_toNat_eq
  bv8_zext32_eq_iff bv_sub1_toNat fcmpLeaf_eq_zero_iff list_set_getD_eq row_take_getD
  row_take_len)

/-! ## 1. Pure Row-Slice & `f64` Comparison Helpers -/

private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem bv_inc (x : BitVec 64) {b B : Nat} (hlt : x.toNat < b) (hb : b ≤ B)
    (hB : decide (B < 2 ^ 64) = true) : (x + 1).toNat = x.toNat + 1 :=
  bv64_add1_toNat x (Nat.lt_of_le_of_lt hlt (Nat.lt_of_le_of_lt hb (of_decide_eq_true hB)))
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)
private theorem pool_adj_rearr {A B C1 C2 C3 C4 Cfull D E : Mem 64 → Prop}
    (h : Cfull = (C1 ⋆ C2 ⋆ (C3 ⋆ C4))) :
    (A ⋆ B ⋆ C1 ⋆ C2 ⋆ (C3 ⋆ C4 ⋆ D ⋆ E)) = (A ⋆ B ⋆ Cfull ⋆ D ⋆ E) := by
  rw [h]; ac_rfl
private theorem n_mul8_lt64 {x : Nat} (h : x < 2 ^ 58) : 8 * x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem row_prod_lt58 {M p : Nat} (hM : M ≤ 64) (hp : p ≤ 16384) : M * p < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hM hp) (by decide)

private theorem row_ptr_eq {base aBV pBV : BitVec 64} {a p : Nat}
    (ha : aBV.toNat = a) (hpEq : pBV.toNat = p) (hlt : a * p < 2 ^ 58) :
    base + BitVec.ofNat 64 (8 * (a * p)) = base + aBV * pBV * 8#64 := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hpEq]
  rw [Nat.mod_eq_of_lt (n_mul8_lt64 hlt), Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
    show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (Nat.mul_comm _ 8 ▸ n_mul8_lt64 hlt), Nat.mul_comm]

private theorem row_ptr_add_eq {base : BitVec 64} {x y : Nat} (hlt : x + y < 2 ^ 58) :
    base + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) =
      base + BitVec.ofNat 64 (8 * (x + y)) := by
  have hx : x < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hy : y < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (n_mul8_lt64 hx), Nat.mod_eq_of_lt (n_mul8_lt64 hy),
    ← Nat.mul_add, Nat.mod_eq_of_lt (n_mul8_lt64 hlt)]

public theorem array64_row_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ 64) (hp : p ≤ 16384) :
    array64 base ws =
      (array64 (base + aBV * pBV * 8#64) ((ws.drop (aBV.toNat * p)).take p) ⋆
        (array64 base (ws.take (aBV.toNat * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
           (ws.drop (aBV.toNat * p + p)))) := by
  have h1 : aBV.toNat * p ≤ ws.length := hlen ▸ Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul aBV.toNat p).symm ▸ Nat.mul_le_mul_right p ha
  have hprod := row_prod_lt58 hM hp
  have hlt1 : aBV.toNat * p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h1) hprod
  have hlt2 : aBV.toNat * p + p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h2) hprod
  rw [array64_split_at base ws (aBV.toNat * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (aBV.toNat * p)))
      (ws.drop (aBV.toNat * p)) p (List.length_drop ▸ Nat.le_sub_of_add_le' h2),
    List.drop_drop, row_ptr_add_eq hlt2, row_ptr_eq rfl hpEq hlt1]
  ac_rfl

public theorem array64_adj_rows_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {posBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hpos0 : 0 < posBV.toNat) (hposM : posBV.toNat < M)
    (hpEq : pBV.toNat = p) (hM : M ≤ 64) (hp : p ≤ 16384) :
    array64 base ws =
      (array64 (base + (posBV - 1#64) * pBV * 8#64)
          ((ws.drop ((posBV.toNat - 1) * p)).take p) ⋆
        array64 (base + posBV * pBV * 8#64)
          ((ws.drop (posBV.toNat * p)).take p) ⋆
        (array64 base (ws.take ((posBV.toNat - 1) * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (ws.drop (posBV.toNat * p + p)))) := by
  have hpm1 : (posBV - 1#64).toNat = posBV.toNat - 1 := bv_sub1_toNat hpos0
  have h1 : (posBV.toNat - 1) * p ≤ ws.length :=
    hlen ▸ Nat.mul_le_mul_right p (Nat.le_trans (Nat.sub_le _ 1) (Nat.le_of_lt hposM))
  have h2 : (posBV.toNat - 1) * p + p = posBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos0]
  have h3 : posBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul posBV.toNat p).symm ▸ Nat.mul_le_mul_right p hposM
  have hprod := row_prod_lt58 hM hp
  have hlt3 : posBV.toNat * p + p < 2 ^ 58 := Nat.lt_of_le_of_lt (hlen ▸ h3) hprod
  have hlt2 : posBV.toNat * p < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt3
  have hlt1 : (posBV.toNat - 1) * p < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ p) (h2.symm ▸ hlt2)
  have haddr_lo := row_ptr_eq (base := base) hpm1 hpEq hlt1
  have haddr_hi :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) + BitVec.ofNat 64 (8 * p) =
        base + posBV * pBV * 8#64 := by
    rw [row_ptr_add_eq (h2.symm ▸ hlt2), h2, row_ptr_eq (base := base) rfl hpEq hlt2]
  have haddr_tail :
      base + posBV * pBV * 8#64 + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)) := by
    rw [← row_ptr_eq (base := base) rfl hpEq hlt2, row_ptr_add_eq hlt3]
  have h2le : (posBV.toNat - 1) * p + p ≤ ws.length :=
    h2.symm ▸ Nat.le_trans (Nat.le_add_right _ _) h3
  rw [array64_split_at base ws ((posBV.toNat - 1) * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)))
      (ws.drop ((posBV.toNat - 1) * p)) p (List.length_drop ▸ Nat.le_sub_of_add_le' h2le),
    List.drop_drop, h2, haddr_hi,
    array64_split_at (base + posBV * pBV * 8#64) (ws.drop (posBV.toNat * p)) p
      (List.length_drop ▸ Nat.le_sub_of_add_le' h3),
    List.drop_drop, haddr_tail, haddr_lo]
  ac_rfl

public theorem array64_row_rejoin {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hrow : rowNew.length = p)
    (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ 64) (hp : p ≤ 16384) :
    let ws' := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)
    ws'.length = M * p ∧
    (∀ r : Nat, r < M → ∀ j : Nat, j < p →
      ws'.getD (r * p + j) 0#64 =
        if r = aBV.toNat then rowNew.getD j 0#64 else ws.getD (r * p + j) 0#64) ∧
    (array64 (base + aBV * pBV * 8#64) rowNew ⋆
      (array64 base (ws.take (aBV.toNat * p)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
         (ws.drop (aBV.toNat * p + p)))) = array64 base ws' := by
  have h1 : aBV.toNat * p ≤ ws.length := hlen ▸ Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length :=
    hlen ▸ (Nat.succ_mul aBV.toNat p).symm ▸ Nat.mul_le_mul_right p ha
  have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := List.length_take_of_le h1
  have hlen12 : (ws.take (aBV.toNat * p) ++ rowNew).length = aBV.toNat * p + p := by
    rw [List.length_append, hlt1, hrow]
  have hlen' :
      (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).length = M * p := by
    rw [List.length_append, hlen12, List.length_drop, Nat.add_sub_of_le h2, hlen]
  refine ⟨hlen', ?_, ?_⟩
  · intro r _ j hj
    by_cases hlt : r < aBV.toNat
    · have hidx : r * p + j < aBV.toNat * p :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (Nat.succ_mul r p ▸ Nat.mul_le_mul_right p hlt)
      have hne : r ≠ aBV.toNat := Nat.ne_of_lt hlt
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (hlen12 ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _)),
        List.getElem?_append_left (hlt1 ▸ hidx), List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : r = aBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen12 ▸ Nat.add_lt_add_left hj _),
          List.getElem?_append_right (Nat.le_trans (Nat.le_of_eq hlt1) (Nat.le_add_right _ _)),
          hlt1, Nat.add_sub_cancel_left]
      · have hgt : aBV.toNat < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hge : aBV.toNat * p + p ≤ r * p + j :=
          Nat.le_trans (Nat.succ_mul _ _ ▸ Nat.mul_le_mul_right p hgt) (Nat.le_add_right _ _)
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (hlen12 ▸ hge), hlen12, List.getElem?_drop,
          Nat.add_sub_of_le hge]
  · symm
    have hsp := array64_row_split_eq (base := base)
      (ws := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p))
      hlen' ha hpEq hM hp
    have htake : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).take
        (aBV.toNat * p) = ws.take (aBV.toNat * p) := by
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.take_of_length_le (Nat.le_of_eq hlt1)]
    have hmid : ((ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p)).take p = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_eq hlt1.symm),
        List.drop_of_length_le (Nat.le_of_eq hlt1), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hrow.symm),
        List.take_of_length_le (Nat.le_of_eq hrow)]
    have hdrop : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p + p) = ws.drop (aBV.toNat * p + p) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen12.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen12), List.nil_append]
    rw [htake, hmid, hdrop] at hsp; exact hsp

public theorem pool_write_post_decode
    {p M len0 newLen posInit pos : Nat} {pHiBit : BitVec 64}
    {pHiWs pBetaWs pHiCur pBetaCur candWs rowCur : List (BitVec 64)}
    (hHiL : pHiCur.length = M)
    (hPoolFin : PoolWordsFinite p len0 pHiWs pBetaWs)
    (hpHiFin : f64IsFinite pHiBit = true)
    (hcandFin : ∀ j : Fin p, f64IsFinite (candWs.getD j.val 0#64) = true)
    (hnlLe : newLen ≤ M) (hpiLt : posInit < newLen) (hpiLeOld : posInit ≤ len0)
    (hposLe : pos ≤ posInit)
    (hTailOld : ∀ k : Nat, posInit < k → k < newLen → k < len0)
    (hLeft : ∀ k : Nat, k < pos →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64)
    (hMid : ∀ k : Nat, pos < k → k ≤ posInit →
      pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD ((k - 1) * p + j.val) 0#64)
    (hRight : ∀ k : Nat, posInit < k → k < newLen →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64)
    (hrcEq : ∀ k : Nat, k < p → rowCur.getD k 0#64 = candWs.getD k 0#64)
    {pBetaFinal : List (BitVec 64)}
    (hFinalBGet : ∀ r : Nat, r < M → ∀ j : Nat, j < p →
      pBetaFinal.getD (r * p + j) 0#64 =
        if r = pos then rowCur.getD j 0#64 else pBetaCur.getD (r * p + j) 0#64) :
    let pHiFinList := pHiCur.set pos pHiBit
    let pool0 := decodePool p pHiWs pBetaWs len0
    let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
    PoolWordsFinite p newLen pHiFinList pBetaFinal ∧
    ∀ i : Nat, i < newLen →
      (decodePool p pHiFinList pBetaFinal newLen).entries.getD i (defaultTopMEntry p) =
        if i < pos then pool0.entries.getD i (defaultTopMEntry p)
        else if i = pos then cand
        else if i ≤ posInit then pool0.entries.getD (i - 1) (defaultTopMEntry p)
        else pool0.entries.getD i (defaultTopMEntry p) := by
  let pHiFinList := pHiCur.set pos pHiBit
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hposHi : pos < pHiCur.length :=
    hHiL ▸ Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
  have hHiGet : ∀ a : Nat, a < newLen →
      pHiFinList.getD a 0#64 =
        if a < pos then pHiWs.getD a 0#64
        else if a = pos then pHiBit
        else if a ≤ posInit then pHiWs.getD (a - 1) 0#64
        else pHiWs.getD a 0#64 := by
    intro a ha; dsimp only [pHiFinList]
    rw [list_set_getD_eq _ _ _ _ _ hposHi]
    by_cases h1 : a < pos
    · simp only [h1, Nat.ne_of_lt h1, ↓reduceIte]; exact (hLeft a h1).1
    · by_cases h2 : a = pos
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        have hgt : pos < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        by_cases h3 : a ≤ posInit
        · simp only [h3, ↓reduceIte]; exact (hMid a hgt h3).1
        · simp only [h3, ↓reduceIte]; exact (hRight a (Nat.lt_of_not_ge h3) ha).1
  have hBetaGet : ∀ a : Nat, a < newLen → ∀ j : Fin p,
      pBetaFinal.getD (a * p + j.val) 0#64 =
        if a < pos then pBetaWs.getD (a * p + j.val) 0#64
        else if a = pos then candWs.getD j.val 0#64
        else if a ≤ posInit then pBetaWs.getD ((a - 1) * p + j.val) 0#64
        else pBetaWs.getD (a * p + j.val) 0#64 := by
    intro a ha j
    rw [hFinalBGet a (Nat.lt_of_lt_of_le ha hnlLe) j.val j.isLt]
    by_cases h1 : a < pos
    · simp only [h1, Nat.ne_of_lt h1, ↓reduceIte]; exact (hLeft a h1).2 j
    · by_cases h2 : a = pos
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hrcEq j.val j.isLt
      · simp only [h1, h2, ↓reduceIte]
        have hgt : pos < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        by_cases h3 : a ≤ posInit
        · simp only [h3, ↓reduceIte]; exact (hMid a hgt h3).2.2 j
        · simp only [h3, ↓reduceIte]; exact (hRight a (Nat.lt_of_not_ge h3) ha).2 j
  refine ⟨?_, ?_⟩
  · intro a ha; rw [hHiGet a ha]
    by_cases h1 : a < pos
    · have haOld : a < len0 := Nat.lt_of_lt_of_le h1 (Nat.le_trans hposLe hpiLeOld)
      simp only [h1, ↓reduceIte]
      refine ⟨(hPoolFin a haOld).1, fun j => ?_⟩
      rw [hBetaGet a ha j]; simp only [h1, ↓reduceIte]; exact (hPoolFin a haOld).2 j
    · by_cases h2 : a = pos
      · rw [h2]; simp only [Nat.lt_irrefl, ↓reduceIte]
        refine ⟨hpHiFin, fun j => ?_⟩
        rw [hBetaGet pos (h2 ▸ ha) j]; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hcandFin j
      · simp only [h1, h2, ↓reduceIte]
        have hgt : pos < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        by_cases h3 : a ≤ posInit
        · have ha1Old : a - 1 < len0 :=
            Nat.lt_of_lt_of_le (n_sub1_lt (Nat.lt_of_le_of_lt (Nat.zero_le pos) hgt))
              (Nat.le_trans h3 hpiLeOld)
          simp only [h3, ↓reduceIte]
          refine ⟨(hPoolFin (a - 1) ha1Old).1, fun j => ?_⟩
          rw [hBetaGet a ha j]; simp [h1, h2, h3]; exact (hPoolFin (a - 1) ha1Old).2 j
        · simp only [h3, ↓reduceIte]
          have haOld := hTailOld a (Nat.lt_of_not_ge h3) ha
          refine ⟨(hPoolFin a haOld).1, fun j => ?_⟩
          rw [hBetaGet a ha j]; simp [h1, h2, h3]; exact (hPoolFin a haOld).2 j
  · intro i hi; rw [decodePool_getD hi]
    by_cases h1 : i < pos
    · simp only [h1, ↓reduceIte]
      rw [decodePool_getD (Nat.lt_of_lt_of_le h1 (Nat.le_trans hposLe hpiLeOld))]
      apply topMEntry_ext
      · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1]
      · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1]
    · by_cases h2 : i = pos
      · rw [h2]; simp only [Nat.lt_irrefl, ↓reduceIte]
        apply topMEntry_ext
        · intro j; dsimp only [decodePoolEntry, cand]
          rw [hBetaGet pos (h2 ▸ hi) j]; simp only [Nat.lt_irrefl, ↓reduceIte]
        · dsimp only [decodePoolEntry, cand]
          rw [hHiGet pos (h2 ▸ hi)]; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        have hgt : pos < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        by_cases h3 : i ≤ posInit
        · simp only [h3, ↓reduceIte]
          rw [decodePool_getD (Nat.lt_of_lt_of_le
            (n_sub1_lt (Nat.lt_of_le_of_lt (Nat.zero_le pos) hgt))
            (Nat.le_trans h3 hpiLeOld))]
          apply topMEntry_ext
          · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1, h2, h3]
          · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1, h2, h3]
        · simp only [h3, ↓reduceIte]; have hiOld := hTailOld i (Nat.lt_of_not_ge h3) hi
          rw [decodePool_getD hiOld]
          apply topMEntry_ext
          · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1, h2, h3]
          · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1, h2, h3]

public theorem pool_shift_step_post
    {base pBV posBV pHiBit : BitVec 64} {p M posInit newLen : Nat}
    {pHiWs pBetaWs pHiCur pBetaCur dstCur : List (BitVec 64)}
    (hpEq : pBV.toNat = p) (hM : M ≤ 64) (hp : p ≤ 16384)
    (hHiL : pHiCur.length = M) (hBetaL : pBetaCur.length = M * p) (hdcL : dstCur.length = p)
    (hnlLe : newLen ≤ M) (_hpiLt : posInit < newLen)
    (hpos0 : 0 < posBV.toNat) (hposM : posBV.toNat < M) (hposLe : posBV.toNat ≤ posInit)
    (hpm1 : (posBV - 1#64).toNat = posBV.toNat - 1)
    (hPrevEq : pHiCur[posBV.toNat - 1]'(by
        rw [hHiL]; exact Nat.lt_trans (Nat.sub_lt hpos0 Nat.zero_lt_one) hposM) =
      pHiWs.getD (posBV.toNat - 1) 0#64)
    (hLeRat : f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64))
    (hLeft : ∀ k : Nat, k < posBV.toNat →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64)
    (hMid : ∀ k : Nat, posBV.toNat < k → k ≤ posInit →
      pHiCur.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD ((k - 1) * p + j.val) 0#64)
    (hRight : ∀ k : Nat, posInit < k → k < newLen →
      pHiCur.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaCur.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64)
    (hdcEq : ∀ k : Nat, k < p →
      dstCur.getD k 0#64 = ((pBetaCur.drop ((posBV.toNat - 1) * p)).take p).getD k 0#64) :
    let srcRow := (pBetaCur.drop ((posBV.toNat - 1) * p)).take p
    let pHiNext := pHiCur.set posBV.toNat
      (pHiCur[posBV.toNat - 1]'(by
        rw [hHiL]; exact Nat.lt_trans (Nat.sub_lt hpos0 Nat.zero_lt_one) hposM))
    let pBetaNext := pBetaCur.take (posBV.toNat * p) ++ dstCur ++
      pBetaCur.drop (posBV.toNat * p + p)
    pBetaNext.length = M * p ∧
    (array64 (base + posBV * pBV * 8#64) dstCur ⋆
      (array64 base (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
        array64 (base + (posBV - 1#64) * pBV * 8#64) srcRow ⋆
        array64 (base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
          (pBetaCur.drop (posBV.toNat * p + p)))) = array64 base pBetaNext ∧
    (∀ k : Nat, k < (posBV - 1#64).toNat →
      pHiNext.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaNext.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64) ∧
    (∀ k : Nat, (posBV - 1#64).toNat < k → k ≤ posInit →
      pHiNext.getD k 0#64 = pHiWs.getD (k - 1) 0#64 ∧
      f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD (k - 1) 0#64) ∧
      ∀ j : Fin p, pBetaNext.getD (k * p + j.val) 0#64 =
        pBetaWs.getD ((k - 1) * p + j.val) 0#64) ∧
    (∀ k : Nat, posInit < k → k < newLen →
      pHiNext.getD k 0#64 = pHiWs.getD k 0#64 ∧
      ∀ j : Fin p, pBetaNext.getD (k * p + j.val) 0#64 = pBetaWs.getD (k * p + j.val) 0#64) := by
  have hpm1Pos : posBV.toNat - 1 < posBV.toNat := n_sub1_lt hpos0
  have hpm1M : posBV.toNat - 1 < M := Nat.lt_trans hpm1Pos hposM
  have hposHi : posBV.toNat < pHiCur.length := hHiL ▸ hposM
  let srcRow := (pBetaCur.drop ((posBV.toNat - 1) * p)).take p
  let pHiNext := pHiCur.set posBV.toNat (pHiCur[posBV.toNat - 1]'(hHiL ▸ hpm1M))
  have hSrcL : srcRow.length = p := row_take_len hBetaL hpm1M
  have hDstEqSrc : dstCur = srcRow := by
    apply List.ext_getElem (hdcL.trans hSrcL.symm)
    intro i hi1 hi2
    have h : dstCur.getD i 0#64 = srcRow.getD i 0#64 := hdcEq i (hdcL ▸ hi1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at h
    exact h
  obtain ⟨hNextBLen, hNextBGet, hRejoin⟩ :=
    array64_row_rejoin (base := base) hBetaL hdcL hposM hpEq hM hp
  have hTakeSplit : array64 base (pBetaCur.take (posBV.toNat * p)) =
      (array64 base (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
        array64 (base + (posBV - 1#64) * pBV * 8#64) srcRow) := by
    have hle1 : (posBV.toNat - 1) * p ≤ posBV.toNat * p :=
      Nat.mul_le_mul_right p (Nat.sub_le _ 1)
    have hle2 : posBV.toNat * p ≤ pBetaCur.length :=
      hBetaL ▸ Nat.mul_le_mul_right p (Nat.le_of_lt hposM)
    have h1 : (posBV.toNat - 1) * p ≤ (pBetaCur.take (posBV.toNat * p)).length := by
      rw [List.length_take_of_le hle2]; exact hle1
    rw [array64_split_at base _ ((posBV.toNat - 1) * p) h1]
    have ht1 : (pBetaCur.take (posBV.toNat * p)).take ((posBV.toNat - 1) * p) =
        pBetaCur.take ((posBV.toNat - 1) * p) := by
      rw [List.take_take, Nat.min_eq_left hle1]
    have ht2 : (pBetaCur.take (posBV.toNat * p)).drop ((posBV.toNat - 1) * p) = srcRow := by
      rw [List.drop_take, show posBV.toNat * p - (posBV.toNat - 1) * p = p by
        have hs : (posBV.toNat - 1) * p + p = posBV.toNat * p := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos0]
        rw [← hs, Nat.add_sub_cancel_left]]
    have hlt1 : (posBV.toNat - 1) * p < 2 ^ 58 :=
      Nat.lt_of_le_of_lt (hBetaL ▸ Nat.le_trans hle1 hle2) (row_prod_lt58 hM hp)
    rw [ht1, ht2, row_ptr_eq hpm1 hpEq hlt1]
  refine ⟨hNextBLen, ?_, ?_, ?_, ?_⟩
  · rw [← hRejoin, hTakeSplit]
  · intro k hk; rw [hpm1] at hk
    have hkLt : k < posBV.toNat := Nat.lt_trans hk hpm1Pos
    have hne : k ≠ posBV.toNat := Nat.ne_of_lt hkLt
    refine ⟨?_, fun j => ?_⟩
    · rw [list_set_getD_eq _ _ _ _ _ hposHi]; simp only [hne, ↓reduceIte]; exact (hLeft k hkLt).1
    · rw [hNextBGet k (Nat.lt_trans hkLt hposM) j.val j.isLt]
      simp only [hne, ↓reduceIte]; exact (hLeft k hkLt).2 j
  · intro k hk1 hk2; rw [hpm1] at hk1
    by_cases hkeq : k = posBV.toNat
    · subst hkeq
      refine ⟨?_, hLeRat, fun j => ?_⟩
      · rw [list_set_getD_eq _ _ _ _ _ hposHi]; simp only [↓reduceIte]; exact hPrevEq
      · rw [hNextBGet posBV.toNat hposM j.val j.isLt]
        simp only [↓reduceIte, hDstEqSrc]; dsimp only [srcRow]; rw [row_take_getD j.isLt]
        exact (hLeft (posBV.toNat - 1) hpm1Pos).2 j
    · have hkGt : posBV.toNat < k := Nat.lt_of_le_of_ne (Nat.le_trans
        (Nat.le_of_eq (show posBV.toNat = posBV.toNat - 1 + 1 from
          (Nat.sub_add_cancel hpos0).symm))
        (Nat.succ_le_of_lt hk1)) (Ne.symm hkeq)
      have hkM : k < M := Nat.lt_of_le_of_lt hk2 (Nat.lt_of_lt_of_le _hpiLt hnlLe)
      refine ⟨?_, (hMid k hkGt hk2).2.1, fun j => ?_⟩
      · rw [list_set_getD_eq _ _ _ _ _ hposHi]; simp [hkeq]; exact (hMid k hkGt hk2).1
      · rw [hNextBGet k hkM j.val j.isLt]; simp [hkeq]; exact (hMid k hkGt hk2).2.2 j
  · intro k hk1 hk2
    have hne : k ≠ posBV.toNat := Nat.ne_of_gt (Nat.lt_of_le_of_lt hposLe hk1)
    refine ⟨?_, fun j => ?_⟩
    · rw [list_set_getD_eq _ _ _ _ _ hposHi]; simp [hne]; exact (hRight k hk1 hk2).1
    · rw [hNextBGet k (Nat.lt_of_lt_of_le hk2 hnlLe) j.val j.isLt]
      simp only [hne, ↓reduceIte]; exact (hRight k hk1 hk2).2 j

private abbrev cardStArr (stPtr : BitVec 64) (st0 : BwenL0CardStateStruct) : Mem 64 → Prop :=
  array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
    st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
    st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
    st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
    st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored]

/-! ## 2. `bwen_l0_card_try_close_leaf_wp` -/

public theorem bwen_l0_card_try_close_leaf_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) :
    ∀ xs m Q X, bwenL0CardTryCloseLeafSpec xs m Q X →
      Func.wp Γ bwen_l0_card_try_close_leaf_body xs m Q X := by
  rintro ⟨stPtr, dLoBit, tolBit, pBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, curBs, M, R, hm, hp1, hpM, hM1, hMM, hlenLeM,
      hpHiLen, hpBetaLen, hcurLe, hcurMax, hPoolFin, hdLoFin, htolFin, hQ⟩
  let p := pBV.toNat
  let len := st0.poolLen.toNat
  let aNode := decodeAssign p curBs
  let pool := decodePool p pHiWs pBetaWs len
  have hmExp :
      (cardStArr stPtr st0 ⋆ array64 st0.pPoolPHi pHiWs ⋆
        array64 st0.pPoolBeta pBetaWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆ R) mem := by
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    exact hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (a, ()) => a.toNat ≤ len)
        (fun (a, ()) => len - a.toNat)
        (fun Jt hJt => ?_) (fun Jt (a, ()) hinvT ihT => ?_)
      · sym => fsteps; tactic => exact Nat.zero_le _
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have haLt : a.toNat < len := by
                first | assumption | exact Nat.lt_of_not_ge (by assumption)
              have haM : a.toNat < M := Nat.lt_of_lt_of_le haLt hlenLeM
              have ha1 := bv_inc a haM hMM rfl
              let row := (pBetaWs.drop (a.toNat * p)).take p
              have hRowLen : row.length = p := row_take_len hpBetaLen haM
              have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta)
                hpBetaLen haM rfl hMM hpM
              have hmRow :
                  (cardStArr stPtr st0 ⋆ array64 st0.pPoolPHi pHiWs ⋆
                    array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆
                    array (t := i8) st0.pCurAssign curBs ⋆
                    (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                     array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                       (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                dsimp only [row, cardStArr] at hmExp ⊢
                rw [hRowSplit] at hmExp; fperm hmExp
              clear hmExp
              have haFin := hPoolFin a.toNat haLt
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv_same (ts := [.bool, i64])
                    (fun (cons, j, ()) => j.toNat ≤ p ∧
                      (cons = true → ∀ k : Fin p, k.val < j.toNat →
                        (aNode k = .fixed0 → pool.beta a.toNat k = 0) ∧
                        (aNode k = .fixed1 → pool.beta a.toNat k ≠ 0)))
                    (fun (_, j, ()) => p - j.toNat)
                    (fun J2 hJ2 => ?_) (fun J2 (cons, j, ()) hinv2 ih2 => ?_)
                  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ _ h => by simp at h⟩
                  · rcases hinv2 with ⟨hjLe, hcons⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjLt : j.toNat < p := by
                            first | assumption | exact Nat.lt_of_not_ge (by assumption)
                          have hj1 := bv_inc j hjLt hpM rfl
                          have hjRow : j.toNat < row.length := hRowLen ▸ hjLt
                          have hjCur : j.toNat < curBs.length := Nat.lt_of_lt_of_le hjLt hcurLe
                          have hRowJ : row[j.toNat]'hjRow =
                              pBetaWs.getD (a.toNat * p + j.toNat) 0#64 := by
                            rw [getElem_eq_getD row 0#64 hjRow rfl]
                            exact row_take_getD hjLt
                          have hBjFin : f64IsFinite (row[j.toNat]'hjRow) = true := by
                            rw [hRowJ]; exact haFin.2 ⟨j.toNat, hjLt⟩
                          have hCurJ : curBs[j.toNat]'hjCur = curBs.getD j.toNat 0#8 :=
                            getElem_eq_getD curBs 0#8 hjCur rfl
                          have hbetaV : pool.beta a.toNat ⟨j.toNat, hjLt⟩ =
                              f64ValRat (row[j.toNat]'hjRow) := by
                            dsimp only [pool]; rw [decodePool_beta haLt, hRowJ]
                          have hnodeV : aNode ⟨j.toNat, hjLt⟩ =
                              decodeNodeState (curBs[j.toNat]'hjCur) := by
                            dsimp only [aNode, decodeAssign]; rw [hCurJ]
                          sym =>
                            fstep
                            ftactic =>
                              have hStep1 : ∀ cons1 : Bool,
                                  (cons1 = true →
                                    cons = true ∧ (aNode ⟨j.toNat, hjLt⟩ = .fixed0 →
                                      pool.beta a.toNat ⟨j.toNat, hjLt⟩ = 0)) →
                                  J (cons1, ()) mem := by
                                intro cons1 hC1
                                apply hJ (cons1, ()) mem
                                sym =>
                                  fstep
                                  ftactic =>
                                    have hStep2 : ∀ cons2 : Bool,
                                        (cons2 = true →
                                          cons1 = true ∧ (aNode ⟨j.toNat, hjLt⟩ = .fixed1 →
                                            pool.beta a.toNat ⟨j.toNat, hjLt⟩ ≠ 0)) →
                                        J (cons2, ()) mem := by
                                      intro cons2 hC2
                                      apply hJ (cons2, ()) mem
                                      sym =>
                                        fsteps_nogrp
                                        · tactic => rw [hj1]; exact n_sub_lt hjLt
                                        · tactic =>
                                            refine ⟨hj1.symm ▸ hjLt, fun hc2 k hk => ?_⟩
                                            rw [hj1] at hk
                                            obtain ⟨hc1, hfix1⟩ := hC2 hc2
                                            obtain ⟨hc0, hfix0⟩ := hC1 hc1
                                            by_cases hkj : k.val = j.toNat
                                            · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                              subst hkf; exact ⟨hfix0, hfix1⟩
                                            · exact hcons hc0 k (n_lt_succ_ne hk hkj)
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact fun h => nomatch h
                                      · tactic =>
                                          intro hc1; refine ⟨hc1, fun _ hz => ?_⟩
                                          rw [hbetaV] at hz
                                          have heq0 : fcmpLeaf .eq .d (row[j.toNat]'hjRow)
                                            0#64 = false := by assumption
                                          rw [(fcmpLeaf_eq_zero_iff hBjFin).mpr hz] at heq0
                                          cases heq0
                                      · tactic =>
                                          intro hc1; refine ⟨hc1, fun hf1 => ?_⟩
                                          rw [hnodeV] at hf1
                                          unfold decodeNodeState at hf1
                                          have hne2z : (curBs[j.toNat]'hjCur).zeroExtend 32 ≠
                                            2#32 := by assumption
                                          have hne2 : curBs[j.toNat]'hjCur ≠ 2#8 := fun h =>
                                            hne2z ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h)
                                          by_cases h1 : curBs[j.toNat]'hjCur = 1#8 <;>
                                            simp [h1, hne2] at hf1
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic => exact fun h => nomatch h
                                · tactic =>
                                    intro hc; refine ⟨hc, fun _ => ?_⟩
                                    rw [hbetaV]
                                    have hne0 : fcmpLeaf .ne .d (row[j.toNat]'hjRow) 0#64 =
                                      false := by assumption
                                    by_cases hz : f64ValRat (row[j.toNat]'hjRow) = 0
                                    · exact hz
                                    · exfalso
                                      rw [(fcmpLeaf_ne_zero_iff hBjFin).mpr hz] at hne0
                                      cases hne0
                                · tactic =>
                                    intro hc; refine ⟨hc, fun hf0 => ?_⟩
                                    rw [hnodeV] at hf0
                                    unfold decodeNodeState at hf0
                                    have hne1z : (curBs[j.toNat]'hjCur).zeroExtend 32 ≠ 1#32 :=
                                      by assumption
                                    have hne1 : curBs[j.toNat]'hjCur ≠ 1#8 := fun h =>
                                      hne1z ((bv8_zext32_eq_iff _ 1 (by decide)).mpr h)
                                    simp only [hne1, ↓reduceIte] at hf0
                                    split at hf0 <;> cases hf0
                      · fstep
                        ftactic =>
                          have hjEq : j.toNat = p := Nat.le_antisymm hjLe
                            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                          have hNext : J () mem := by
                            apply hJ () mem
                            sym =>
                              fsteps_nogrp
                              · tactic => rw [ha1]; exact n_sub_lt haLt
                              · tactic => rw [ha1]; exact haLt
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            fcall hSubHi; rename_i gapHi hSub
                            fsteps_nogrp
                            tactic =>
                              have hgapF : f64IsFinite gapHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hle : fcmpLeaf .le .d gapHi tolBit = true := by assumption
                              have hgapLe := (fcmpLeaf_eq_rat_le hgapF htolFin).mp hle
                              have ⟨_, _, hsubLe⟩ := hSub hgapF
                              have haHi : a.toNat < pHiWs.length := hpHiLen ▸ haM
                              have hpHiE : pHiWs[a.toNat]'haHi = pHiWs.getD a.toNat 0#64 :=
                                getElem_eq_getD pHiWs 0#64 haHi rfl
                              have hpHiEq : pool.pHi a.toNat =
                                  f64ValRat (pHiWs[a.toNat]'haHi) := by
                                dsimp only [pool]; rw [decodePool_pHi haLt, hpHiE]
                              have hconsAll : Consistent aNode (pool.beta a.toNat) := fun k =>
                                hcons (by assumption) k (hjEq.symm ▸ k.isLt)
                              exact fun _ => ⟨a.toNat, haLt, hconsAll,
                                hpHiEq ▸ Rat.le_trans hsubLe hgapLe⟩
          · tactic => exact fun h => nomatch h

/-! ## 3. `bwen_l0_card_pool_insert_wp` (`c0_subexpr!`-Sliced: `poolWriteSub`, `poolShiftSub`) -/

private c0_subexpr! poolShiftSub from bwen_l0_card_pool_insert_body at
  [to_jnz 2, jnzF, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private c0_subexpr! poolWriteSub from poolShiftSub at
  [to_group 1, body 0, to_group 1, body 0]

private theorem pool_write_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV posBV : BitVec 64}
    {st0 : BwenL0CardStateStruct} {pHiWs pBetaWs pHiCur pBetaCur candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mCur : Mem 64}
    (_hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (_hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ l0CardMaxM)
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
      (cardStArr stPtr st0 ⋆
        array64 st0.pPoolPHi pHiCur ⋆ array64 st0.pPoolBeta pBetaCur ⋆
        array64 betaPtr candWs ⋆ R) mCur)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat
      let M := mBV.toNat
      let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenL0CardStateStruct := { st0 with poolLen := newLenBV }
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
      (BwenL0CardStateMem stPtr st' ⋆
        array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
        array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (poolWriteSub stPtr betaPtr pHiBit pBV newLenBV posBV) mCur := by
  let p := pBV.toNat
  let M := mBV.toNat
  have hposM : posBV.toNat < M := Nat.lt_of_le_of_lt hposLe (Nat.lt_of_lt_of_le hpiLt hnlLe)
  let rowDst := (pBetaCur.drop (posBV.toNat * p)).take p
  have hRowLen : rowDst.length = p := row_take_len hBetaL hposM
  have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta) hBetaL hposM rfl hMM hpM
  have hmRow :
      (cardStArr stPtr st0 ⋆
        array64 st0.pPoolPHi pHiCur ⋆
        array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowDst ⋆
        array64 betaPtr candWs ⋆
        (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
         array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mCur := by
    dsimp only [rowDst, cardStArr] at hmCur ⊢
    rw [hRowSplit] at hmCur; fperm hmCur
  clear hmCur
  unfold poolWriteSub
  sym =>
    fsteps_nogrp
    ftactic =>
      let pHiFinList := pHiCur.set posBV.toNat pHiBit
      have hHiFinLen : pHiFinList.length = M := by
        simp only [pHiFinList, List.length_set]; exact hHiL
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) mJ =>
          ∃ rowCur : List (BitVec 64),
            (cardStArr stPtr st0 ⋆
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
            exact ⟨rowDst, by dsimp only [pHiFinList]; framecalc, hRowLen,
              Nat.zero_le _, fun _ h => by simp at h⟩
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
                by framecalc,
                by simp [hrcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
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
              unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
              simp only [List.cons_append, List.nil_append]
              dsimp only [pBetaFinal] at *
              rw [← hRejoin]; framecalc

private theorem pool_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV : BitVec 64}
    {st0 : BwenL0CardStateStruct} {pHiWs pBetaWs candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
    (hM1 : 1 ≤ mBV.toNat) (hMM : mBV.toNat ≤ l0CardMaxM)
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
      (cardStArr stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem)
    (hCont : ∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
      let p := pBV.toNat
      let M := mBV.toNat
      let len0 := st0.poolLen.toNat
      let pool0 := decodePool p pHiWs pBetaWs len0
      let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
      let st' : BwenL0CardStateStruct := { st0 with poolLen := newLenBV }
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
      (BwenL0CardStateMem stPtr st' ⋆
        array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
        array64 betaPtr candWs ⋆ R) m' →
      Q (newLenBV, ()) m') :
    wp Γ Q X (poolShiftSub stPtr betaPtr pHiBit pBV newLenBV posInitBV) mem := by
  let p := pBV.toNat
  let M := mBV.toNat
  unfold poolShiftSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (posBV, ()) mCur =>
          ∃ (pHiCur pBetaCur : List (BitVec 64)),
            (cardStArr stPtr st0 ⋆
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
                        (cardStArr stPtr st0 ⋆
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
                            by framecalc,
                            by simp [hdcL], hj1.symm ▸ hjLt, fun k hk => ?_⟩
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
                              rfl hMM hpM hHiL hBetaL hdcL hnlLe hpiLt
                              hpos0 hposM hposLe hpm1 hPrevEq hLeRat hLeft hMid hRight
                              (fun k hk => hdcEq k (hjEq.symm ▸ hk))
                          refine ⟨pHiNext, pBetaCur.take (posBV.toNat * p) ++ dstCur ++
                            pBetaCur.drop (posBV.toNat * p + p), ?_, hHiNextL, hNextBLen,
                            by rw [hpm1]; exact Nat.le_trans (Nat.sub_le _ 1) hposLe,
                            hLeft', hMid', hRight'⟩
                          dsimp only [p, srcRow, cardStArr] at hmS ⊢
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
      dsimp only [pool0]; rw [hEntries i hi]
      by_cases h1 : i < pos
      · simp [h1]
      · by_cases h2 : i = pos
        · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
        · have h3 : i ≤ posInit := hPosInit ▸ Nat.le_sub_one_of_lt hi
          simp only [h1, h2, h3, ↓reduceIte])

public theorem bwen_l0_card_pool_insert_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardPoolInsertSpec xs m Q X →
      Func.wp Γ bwen_l0_card_pool_insert_body xs m Q X := by
  rintro ⟨stPtr, betaPtr, pHiBit, pBV, mBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, candWs, R, hm, hp1, hpM, hM1, hMM, hlenLeM,
      hpHiLen, hpBetaLen, hcandLen, hPoolFin, hpHiFin, hcandFin, hQ⟩
  let p := pBV.toNat
  let M := mBV.toNat
  let len0 := st0.poolLen.toNat
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p :=
    ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hRetSame : Q (st0.poolLen, ()) mem := by
    refine hQ st0.poolLen pHiWs pBetaWs mem hpHiLen hpBetaLen (Nat.le_refl _) hlenLeM hPoolFin ?_
      (fun _ _ => Or.inl rfl)
    have hstEq : ({ st0 with poolLen := st0.poolLen } : BwenL0CardStateStruct) = st0 := rfl
    rw [hstEq]; exact hm
  have hmExp :
      (cardStArr stPtr st0 ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem := by
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    exact hm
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
                    (cardStArr stPtr st0 ⋆
                      array64 st0.pPoolPHi pHiWs ⋆
                      array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆
                      array64 betaPtr candWs ⋆
                      (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                       array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                         (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                  dsimp only [row, cardStArr] at hmExp ⊢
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
                    have hShift :
                        ∀ (newLenBV posInitBV : BitVec 64),
                          (newLenBV.toNat ≤ M ∧
                           posInitBV.toNat < newLenBV.toNat ∧
                           posInitBV.toNat ≤ len0 ∧
                           (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat → k < len0) ∧
                           (∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem 64),
                             let st' : BwenL0CardStateStruct := { st0 with poolLen := newLenBV }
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
                             (BwenL0CardStateMem stPtr st' ⋆
                               array64 st0.pPoolPHi pHiWs' ⋆ array64 st0.pPoolBeta pBetaWs' ⋆
                               array64 betaPtr candWs ⋆ R) m' →
                             Q (newLenBV, ()) m')) →
                          J (newLenBV, posInitBV, ()) mem := fun newLenBV posInitBV
                        ⟨hnlLe, hpiLt, hpiLeOld, hTailOld, hCont⟩ =>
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
                            exact (fcmpLeaf_eq_rat_lt hpHiFin (hmElem ▸ hmFin)).mp hltBV
                          refine ⟨hlenLeM, hmLt, Nat.le_of_lt hmLt, fun _ _ h => h, ?_⟩
                          intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt hRightLe
                            hEntries hm'
                          refine hQ st0.poolLen pHi' pBeta' m' hHiL' hBetaL' (Nat.le_refl _)
                            hlenLeM hFin' hm' ?_
                          intro hsort _
                          refine Or.inr (Or.inl ⟨matchIdx.toNat, hmLt, hSame, Rat.le_of_lt hltRat,
                            ?_⟩)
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
                      · tactic => exact hRetSame
                      · ftactic =>
                          have hmEq : matchIdx.toNat = len0 := Nat.le_antisymm hmLe
                            (by first | assumption | exact Nat.le_of_not_lt (by assumption))
                          have hDist : ∀ k : Nat, k < len0 → ¬ suppEq cand.beta (pool0.beta k) :=
                            fun k hk => hmMiss hmEq k (haEq.symm ▸ hk)
                          sym =>
                            fstep
                            ftactic =>
                              have hShiftB :
                                  ∀ (newLenBV posInitBV : BitVec 64),
                                    (newLenBV.toNat ≤ M ∧
                                     posInitBV.toNat < newLenBV.toNat ∧
                                     posInitBV.toNat ≤ len0 ∧
                                     (∀ k : Nat, posInitBV.toNat < k → k < newLenBV.toNat →
                                       k < len0) ∧
                                     (∀ (pos : Nat) (pHiWs' pBetaWs' : List (BitVec 64)) (m' : Mem
                                       64),
                                       let st' : BwenL0CardStateStruct := { st0 with poolLen :=
                                         newLenBV }
                                       let pool' := decodePool p pHiWs' pBetaWs' newLenBV.toNat
                                       pHiWs'.length = M → pBetaWs'.length = M * p →
                                       pos ≤ posInitBV.toNat →
                                       PoolWordsFinite p newLenBV.toNat pHiWs' pBetaWs' →
                                       (pos > 0 →
                                         f64ValRat (pHiWs.getD (pos - 1) 0#64) < f64ValRat pHiBit) →
                                       (∀ k : Nat, pos ≤ k → k < posInitBV.toNat →
                                         f64ValRat pHiBit ≤ f64ValRat (pHiWs.getD k 0#64)) →
                                       (∀ i : Nat, i < newLenBV.toNat →
                                         pool'.entries.getD i (defaultTopMEntry p) =
                                           if i < pos then pool0.entries.getD i (defaultTopMEntry p)
                                           else if i = pos then cand
                                           else if i ≤ posInitBV.toNat then
                                             pool0.entries.getD (i - 1) (defaultTopMEntry p)
                                           else pool0.entries.getD i (defaultTopMEntry p)) →
                                       (BwenL0CardStateMem stPtr st' ⋆
                                         array64 st0.pPoolPHi pHiWs' ⋆
                                           array64 st0.pPoolBeta pBetaWs' ⋆
                                         array64 betaPtr candWs ⋆ R) m' →
                                       Q (newLenBV, ()) m')) →
                                    J (newLenBV, posInitBV, ()) mem := fun newLenBV posInitBV hP =>
                                hJ (newLenBV, posInitBV, ()) mem (by
                                  sym => fsteps_nogrp; tactic => exact hP)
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
                                    refine hQ mBV pHi' pBeta' m' hHiL' hBetaL' hlenLeM
                                      (Nat.le_refl _) hFin' hm' ?_
                                    intro hsort _
                                    refine Or.inr (Or.inr ⟨hDist, Or.inr ⟨hFull,
                                      Rat.le_of_lt hltRat⟩, ?_⟩)
                                    exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                      (Or.inr ⟨hFull, Rat.le_of_lt hltRat⟩)
                                      (by dsimp only [len0, M] at hFull ⊢
                                          rw [hFull, ite_eq_right (Nat.lt_irrefl _)])
                                      hMm1 hposLe hPrevLt hRightLe rfl hEntries
                                · tactic => exact hRetSame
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
                                    refine hQ (st0.poolLen + 1) pHi' pBeta' m' hHiL' hBetaL'
                                      (hl1.symm ▸ Nat.le_succ len0) (hl1.symm ▸ hLtM) hFin' hm' ?_
                                    intro hsort _
                                    refine Or.inr (Or.inr ⟨hDist, Or.inl hLtM, ?_⟩)
                                    exact poolInsertDistinct_of_shift_post hM1 hlenLeM hsort
                                      (Or.inl hLtM)
                                      (by dsimp only [len0, M] at hLtM ⊢
                                          rw [hl1, ite_eq_left hLtM])
                                      (by rw [hl1, Nat.add_sub_cancel])
                                      hposLe hPrevLt hRightLe rfl hEntries
    · tactic => exact hRetSame

#assert_std3 bwen_l0_card_try_close_leaf_wp
#assert_std3 bwen_l0_card_pool_insert_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers
