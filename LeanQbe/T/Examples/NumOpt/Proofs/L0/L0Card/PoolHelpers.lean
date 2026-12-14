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

/-! ## 1. Pure Row-Slice & `f64` Comparison Helpers -/

private theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  constructor <;> intro h <;> bv_omega

private theorem bool_eq_of_bv32_toNat_eq (b1 b2 : Bool) :
    BitVec.ofNat 32 b1.toNat = BitVec.ofNat 32 b2.toNat ↔ b1 = b2 := by
  cases b1 <;> cases b2 <;> decide

private theorem fcmpLeaf_eq_zero_iff {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .eq .d a 0#64 = true ↔ f64ValRat a = 0 := by
  rw [fcmpLeaf_eq_rat_eq ha f64IsFinite_zero, f64ValRat_zero]

private theorem array64_row_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ l0CardMaxM) (hp : p ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + aBV * pBV * 8#64) ((ws.drop (aBV.toNat * p)).take p) ⋆
        (array64 base (ws.take (aBV.toNat * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
           (ws.drop (aBV.toNat * p + p)))) := by
  have h1 : aBV.toNat * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show aBV.toNat * p + p = (aBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p ha
  have haddr : base + BitVec.ofNat 64 (8 * (aBV.toNat * p)) = base + aBV * pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxM at hM; unfold l0CardMaxP at hp
    have hlt : aBV.toNat * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : aBV.toNat ≤ 64) hp; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (aBV.toNat * p)) + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxM at hM; unfold l0CardMaxP at hp
    have hlt : aBV.toNat * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : aBV.toNat ≤ 64) hp; omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at base ws (aBV.toNat * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (aBV.toNat * p)))
      (ws.drop (aBV.toNat * p)) p (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

private theorem array64_adj_rows_split_eq {base : BitVec 64} {ws : List (BitVec 64)}
    {M p : Nat} {posBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hpos0 : 0 < posBV.toNat) (hposM : posBV.toNat < M)
    (hpEq : pBV.toNat = p) (hM : M ≤ l0CardMaxM) (hp : p ≤ l0CardMaxP) :
    array64 base ws =
      (array64 (base + (posBV - 1#64) * pBV * 8#64)
          ((ws.drop ((posBV.toNat - 1) * p)).take p) ⋆
        array64 (base + posBV * pBV * 8#64)
          ((ws.drop (posBV.toNat * p)).take p) ⋆
        (array64 base (ws.take ((posBV.toNat - 1) * p)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (ws.drop (posBV.toNat * p + p)))) := by
  have hpm1 : (posBV - 1#64).toNat = posBV.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have h1 : (posBV.toNat - 1) * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (by omega)
  have h2 : (posBV.toNat - 1) * p + p = posBV.toNat * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show posBV.toNat - 1 + 1 = posBV.toNat by omega]
  have h3 : posBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show posBV.toNat * p + p = (posBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p hposM
  have haddr_lo :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) =
        base + (posBV - 1#64) * pBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxM at hM; unfold l0CardMaxP at hp
    have hlt : (posBV.toNat - 1) * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : posBV.toNat - 1 ≤ 64) hp; omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq, hpm1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr_hi :
      base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)) + BitVec.ofNat 64 (8 * p) =
        base + posBV * pBV * 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxM at hM; unfold l0CardMaxP at hp
    have hlt1 : (posBV.toNat - 1) * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : posBV.toNat - 1 ≤ 64) hp; omega
    have hlt2 : posBV.toNat * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : posBV.toNat ≤ 64) hp; omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have haddr_tail :
      base + posBV * pBV * 8#64 + BitVec.ofNat 64 (8 * p) =
        base + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0CardMaxM at hM; unfold l0CardMaxP at hp
    have hlt : posBV.toNat * p < 2 ^ 22 := by
      have := Nat.mul_le_mul (by omega : posBV.toNat ≤ 64) hp; omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [array64_split_at base ws ((posBV.toNat - 1) * p) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) * p)))
      (ws.drop ((posBV.toNat - 1) * p)) p (by simp; omega),
    List.drop_drop, h2, haddr_hi,
    array64_split_at (base + posBV * pBV * 8#64) (ws.drop (posBV.toNat * p)) p (by simp; omega),
    List.drop_drop, haddr_tail, haddr_lo]
  ac_rfl

private theorem row_take_len {ws : List (BitVec 64)} {M p a : Nat}
    (hlen : ws.length = M * p) (ha : a < M) :
    ((ws.drop (a * p)).take p).length = p := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : a * p + p = (a + 1) * p := (Nat.succ_mul a p).symm
  have h2 : (a + 1) * p ≤ M * p := Nat.mul_le_mul_right p ha
  omega

private theorem row_take_getD {ws : List (BitVec 64)} {a p j : Nat} (hj : j < p) :
    ((ws.drop (a * p)).take p).getD j 0#64 = ws.getD (a * p + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem array64_row_rejoin {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {M p : Nat} {aBV pBV : BitVec 64}
    (hlen : ws.length = M * p) (hrow : rowNew.length = p)
    (ha : aBV.toNat < M) (hpEq : pBV.toNat = p)
    (hM : M ≤ l0CardMaxM) (hp : p ≤ l0CardMaxP) :
    let ws' := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)
    ws'.length = M * p ∧
    (∀ r : Nat, r < M → ∀ j : Nat, j < p →
      ws'.getD (r * p + j) 0#64 =
        if r = aBV.toNat then rowNew.getD j 0#64 else ws.getD (r * p + j) 0#64) ∧
    (array64 (base + aBV * pBV * 8#64) rowNew ⋆
      (array64 base (ws.take (aBV.toNat * p)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (aBV.toNat * p + p)))
         (ws.drop (aBV.toNat * p + p)))) = array64 base ws' := by
  have h1 : aBV.toNat * p ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right p (Nat.le_of_lt ha)
  have h2 : aBV.toNat * p + p ≤ ws.length := by
    rw [hlen, show aBV.toNat * p + p = (aBV.toNat + 1) * p from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right p ha
  have hlen' : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).length = M * p :=
    by
    simp only [List.length_append, List.length_take, List.length_drop, hrow, hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro r hr j hj
    have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := by simp; omega
    by_cases hlt : r < aBV.toNat
    · have hidx : r * p + j < aBV.toNat * p := by
        have : (r + 1) * p ≤ aBV.toNat * p := Nat.mul_le_mul_right p hlt
        rw [Nat.succ_mul] at this; omega
      have hne : r ≠ aBV.toNat := by omega
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp; omega : r * p + j < (ws.take (aBV.toNat * p) ++ rowNew).length),
        List.getElem?_append_left (by omega : r * p + j < (ws.take (aBV.toNat * p)).length),
        List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : r = aBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega :
            aBV.toNat * p + j < (ws.take (aBV.toNat * p) ++ rowNew).length),
          List.getElem?_append_right (by omega :
            (ws.take (aBV.toNat * p)).length ≤ aBV.toNat * p + j),
          hlt1, show aBV.toNat * p + j - aBV.toNat * p = j by omega]
      · have hgt : aBV.toNat < r := by omega
        have hge : aBV.toNat * p + p ≤ r * p + j := by
          have : (aBV.toNat + 1) * p ≤ r * p := Nat.mul_le_mul_right p hgt
          rw [Nat.succ_mul] at this; omega
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega :
            (ws.take (aBV.toNat * p) ++ rowNew).length ≤ r * p + j),
          List.length_append, hlt1, hrow, List.getElem?_drop,
          show aBV.toNat * p + p + (r * p + j - (aBV.toNat * p + p)) = r * p + j by omega]
  · symm
    have hsp := array64_row_split_eq (base := base)
      (ws := ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p))
      hlen' ha hpEq hM hp
    have hlt1 : (ws.take (aBV.toNat * p)).length = aBV.toNat * p := by simp; omega
    have htake : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).take
        (aBV.toNat * p) = ws.take (aBV.toNat * p) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p)).take p = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (ws.take (aBV.toNat * p) ++ rowNew ++ ws.drop (aBV.toNat * p + p)).drop
        (aBV.toNat * p + p) = ws.drop (aBV.toNat * p + p) := by
      rw [List.drop_append_of_le_length (by simp; omega),
        List.drop_of_length_le (by simp; omega), List.nil_append]
    rw [htake, hmid, hdrop] at hsp
    exact hsp

private theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

/-! ## 2. `bwen_l0_card_try_close_leaf_wp` -/

public theorem bwen_l0_card_try_close_leaf_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec) :
    ∀ xs m Q X, bwenL0CardTryCloseLeafSpec xs m Q X →
      Func.wp Γ bwen_l0_card_try_close_leaf_body xs m Q X := by
  rintro ⟨stPtr, dLoBit, tolBit, pBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, curBs, M, R, hm, hp1, hpM, hM1, hMM, hlenLeM,
      hpHiLen, hpBetaLen, hcurLe, hcurMax, hPoolFin, hdLoFin, htolFin, hQ⟩
  unfold Func.wp bwen_l0_card_try_close_leaf_body
  let p := pBV.toNat
  let len := st0.poolLen.toNat
  let aNode := decodeAssign p curBs
  let pool := decodePool p pHiWs pBetaWs len
  have hmExp :
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
          array64 st0.pPoolPHi pHiWs ⋆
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
          · -- `a < len`: split row `a` of `pool_beta`
            ftactic =>
              have haLt : a.toNat < len := by omega
              have haM : a.toNat < M := by omega
              have ha1 := bv64_add1_toNat a (by unfold l0CardMaxM at hMM; omega)
              let row := (pBetaWs.drop (a.toNat * p)).take p
              have hRowLen : row.length = p := row_take_len hpBetaLen haM
              have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta)
                hpBetaLen haM rfl hMM hpM
              have hmRow :
                  (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
          array64 st0.pPoolPHi pHiWs ⋆
                    array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆
                    array (t := i8) st0.pCurAssign curBs ⋆
                    (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                     array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                       (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                dsimp only [row]
                rw [hRowSplit] at hmExp; exact sep_cast hmExp (by ac_rfl)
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
                      · -- `j < p`: step into first `if` join, then second `if` join
                        ftactic =>
                          have hjLt : j.toNat < p := by omega
                          have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpM; omega)
                          have hRowJ : row[j.toNat]'(by omega) =
                              pBetaWs.getD (a.toNat * p + j.toNat) 0#64 := by
                            rw [getElem_eq_getD row 0#64 (by omega) rfl]
                            exact row_take_getD hjLt
                          have hBjFin : f64IsFinite (row[j.toNat]'(by omega)) = true := by
                            rw [hRowJ]; exact haFin.2 ⟨j.toNat, hjLt⟩
                          have hCurJ : curBs[j.toNat]'(by omega) = curBs.getD j.toNat 0#8 :=
                            getElem_eq_getD curBs 0#8 (by omega) rfl
                          have hbetaV : pool.beta a.toNat ⟨j.toNat, hjLt⟩ =
                              f64ValRat (row[j.toNat]'(by omega)) := by
                            dsimp only [pool]; rw [decodePool_beta haLt, hRowJ]
                          have hnodeV : aNode ⟨j.toNat, hjLt⟩ =
                              decodeNodeState (curBs[j.toNat]'(by omega)) := by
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
                                        · tactic => rw [hj1]; omega
                                        · tactic =>
                                            refine ⟨by rw [hj1]; omega, fun hc2 k hk => ?_⟩
                                            rw [hj1] at hk
                                            obtain ⟨hc1, hfix1⟩ := hC2 hc2
                                            obtain ⟨hc0, hfix0⟩ := hC1 hc1
                                            by_cases hkj : k.val = j.toNat
                                            · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                              subst hkf; exact ⟨hfix0, hfix1⟩
                                            · exact hcons hc0 k (by omega)
                                    clear hJ
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => exact fun h => nomatch h
                                      · tactic =>
                                          intro hc1; refine ⟨hc1, fun _ hz => ?_⟩
                                          rw [hbetaV] at hz
                                          have heq0 : fcmpLeaf .eq .d (row[j.toNat]'(by omega))
                                            0#64 = false := by
                                            assumption
                                          have := (fcmpLeaf_eq_zero_iff hBjFin).mpr hz
                                          rw [this] at heq0; cases heq0
                                      · tactic =>
                                          intro hc1; refine ⟨hc1, fun hf1 => ?_⟩
                                          rw [hnodeV] at hf1
                                          unfold decodeNodeState at hf1
                                          have hne2z : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠
                                            2#32 := by
                                            assumption
                                          have hne2 : curBs[j.toNat]'(by omega) ≠ 2#8 := fun h =>
                                            hne2z ((bv8_zext32_eq_iff _ 2 (by decide)).mpr h)
                                          by_cases h1 : curBs[j.toNat]'(by omega) = 1#8 <;>
                                            simp [h1, hne2] at hf1
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                · tactic => exact fun h => nomatch h
                                · tactic =>
                                    intro hc; refine ⟨hc, fun _ => ?_⟩
                                    rw [hbetaV]
                                    have hne0 : fcmpLeaf .ne .d (row[j.toNat]'(by omega)) 0#64 =
                                      false := by
                                      assumption
                                    by_cases hz : f64ValRat (row[j.toNat]'(by omega)) = 0
                                    · exact hz
                                    · exfalso
                                      have := (fcmpLeaf_ne_zero_iff hBjFin).mpr hz
                                      rw [this] at hne0; cases hne0
                                · tactic =>
                                    intro hc; refine ⟨hc, fun hf0 => ?_⟩
                                    rw [hnodeV] at hf0
                                    unfold decodeNodeState at hf0
                                    have hne1z : (curBs[j.toNat]'(by omega)).zeroExtend 32 ≠ 1#32 :=
                                      by
                                      assumption
                                    have hne1 : curBs[j.toNat]'(by omega) ≠ 1#8 := fun h =>
                                      hne1z ((bv8_zext32_eq_iff _ 1 (by decide)).mpr h)
                                    simp only [hne1, ↓reduceIte] at hf0
                                    split at hf0 <;> cases hf0
                      · -- exit inner loop (`j = p`): step into `a = a + 1` join, then check `if (co
                        fstep
                        ftactic =>
                          have hNext : J () mem := by
                            apply hJ () mem
                            sym =>
                              fsteps_nogrp
                              · tactic => rw [ha1]; omega
                              · tactic => rw [ha1]; omega
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            -- `cons = true` -> call `f64_sub_hi`
                            fcall hSubHi; rename_i gapHi hSub
                            fsteps_nogrp
                            tactic =>
                              have hgapF : f64IsFinite gapHi = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              have hle : fcmpLeaf .le .d gapHi tolBit = true := by assumption
                              have hgapLe := (fcmpLeaf_eq_rat_le hgapF htolFin).mp hle
                              have ⟨_, _, hsubLe⟩ := hSub hgapF
                              have hpHiE : pHiWs[a.toNat]'(by omega) = pHiWs.getD a.toNat 0#64 :=
                                getElem_eq_getD pHiWs 0#64 (by omega) rfl
                              have hpHiEq : pool.pHi a.toNat =
                                  f64ValRat (pHiWs[a.toNat]'(by omega)) := by
                                dsimp only [pool]; rw [decodePool_pHi haLt, hpHiE]
                              have hconsAll : Consistent aNode (pool.beta a.toNat) := fun k =>
                                hcons (by assumption) k (by omega)
                              exact fun _ => ⟨a.toNat, haLt, hconsAll, by grind⟩
          · -- exit outer loop (`a = len`) -> return false
            tactic => exact fun h => nomatch h

/-! ## 3. `bwen_l0_card_pool_insert_wp` (`c0_subexpr!`-Sliced: `poolWriteSub`, `poolShiftSub`) -/

private c0_subexpr! poolShiftSub from bwen_l0_card_pool_insert_body at
  [to_jnz 2, jnzF, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private c0_subexpr! poolWriteSub from poolShiftSub at
  [to_group 1, body 0, to_group 1, body 0]

private theorem pool_write_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stPtr betaPtr pHiBit pBV mBV newLenBV posInitBV posBV : BitVec 64}
    {st0 : BwenL0CardStateStruct} {pHiWs pBetaWs pHiCur pBetaCur candWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mCur : Mem 64}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ l0CardMaxP)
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
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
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
  let len0 := st0.poolLen.toNat
  let pool0 := decodePool p pHiWs pBetaWs len0
  let cand : TopMEntry p := ⟨fun j => f64ValRat (candWs.getD j.val 0#64), f64ValRat pHiBit⟩
  have hposM : posBV.toNat < M := by omega
  let rowDst := (pBetaCur.drop (posBV.toNat * p)).take p
  have hRowLen : rowDst.length = p := row_take_len hBetaL hposM
  have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta) hBetaL hposM rfl hMM hpM
  have hmRow :
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 st0.pPoolPHi pHiCur ⋆
        array64 (st0.pPoolBeta + posBV * pBV * 8#64) rowDst ⋆
        array64 betaPtr candWs ⋆
        (array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) ⋆
         array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
           (pBetaCur.drop (posBV.toNat * p + p)) ⋆ R)) mCur := by
    dsimp only [rowDst]
    rw [hRowSplit] at hmCur; exact sep_cast hmCur (by ac_rfl)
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
            (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
              st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
              st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
              st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
              st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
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
              have hjLt : jBV.toNat < p := by omega
              have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
              rw [hj1]; omega
          · tactic =>
              have hjLt : jBV.toNat < p := by omega
              have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
              refine ⟨rowCur.set jBV.toNat (candWs[jBV.toNat]'(by omega)),
                by framecalc, by simp [hrcL], by rw [hj1]; omega, fun k hk => ?_⟩
              rw [hj1] at hk
              rw [list_set_getD_eq _ _ _ _ _ (by omega)]
              by_cases hkj : k = jBV.toNat
              · subst hkj; simp only [↓reduceIte]
                exact getElem_eq_getD candWs 0#64 (by omega) rfl
              · simp only [hkj, ↓reduceIte]; exact hrcEq k (by omega)
          · tactic =>
              have hjEq : jBV.toNat = p := by omega
              obtain ⟨hFinalBLen, hFinalBGet, hRejoin⟩ :=
                array64_row_rejoin (base := st0.pPoolBeta) hBetaL hrcL hposM rfl hMM hpM
              let pBetaFinal := pBetaCur.take (posBV.toNat * p) ++
                rowCur ++ pBetaCur.drop (posBV.toNat * p + p)
              have hHiGet : ∀ a : Nat, a < newLenBV.toNat →
                  pHiFinList.getD a 0#64 =
                    if a < posBV.toNat then pHiWs.getD a 0#64
                    else if a = posBV.toNat then pHiBit
                    else if a ≤ posInitBV.toNat then pHiWs.getD (a - 1) 0#64
                    else pHiWs.getD a 0#64 := by
                intro a ha; dsimp only [pHiFinList]
                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                by_cases h1 : a < posBV.toNat
                · have hne : a ≠ posBV.toNat := by omega
                  simp only [h1, hne, ↓reduceIte]; exact (hLeft a h1).1
                · by_cases h2 : a = posBV.toNat
                  · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
                  · simp only [h1, h2, ↓reduceIte]
                    by_cases h3 : a ≤ posInitBV.toNat
                    · simp only [h3, ↓reduceIte]; exact (hMid a (by omega) h3).1
                    · simp only [h3, ↓reduceIte]; exact (hRight a (by omega) ha).1
              have hBetaGet : ∀ a : Nat, a < newLenBV.toNat → ∀ j : Fin p,
                  pBetaFinal.getD (a * p + j.val) 0#64 =
                    if a < posBV.toNat then pBetaWs.getD (a * p + j.val) 0#64
                    else if a = posBV.toNat then candWs.getD j.val 0#64
                    else if a ≤ posInitBV.toNat then pBetaWs.getD ((a - 1) * p + j.val) 0#64
                    else pBetaWs.getD (a * p + j.val) 0#64 := by
                intro a ha j
                rw [hFinalBGet a (by omega) j.val j.isLt]
                by_cases h1 : a < posBV.toNat
                · have hne : a ≠ posBV.toNat := by omega
                  simp only [h1, hne, ↓reduceIte]; exact (hLeft a h1).2 j
                · by_cases h2 : a = posBV.toNat
                  · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hrcEq j.val (by omega)
                  · simp only [h1, h2, ↓reduceIte]
                    by_cases h3 : a ≤ posInitBV.toNat
                    · simp only [h3, ↓reduceIte]; exact (hMid a (by omega) h3).2.2 j
                    · simp only [h3, ↓reduceIte]; exact (hRight a (by omega) ha).2 j
              have hFinNew : PoolWordsFinite p newLenBV.toNat pHiFinList pBetaFinal := by
                intro a ha; rw [hHiGet a ha]
                by_cases h1 : a < posBV.toNat
                · simp only [h1, ↓reduceIte]
                  refine ⟨(hPoolFin a (by omega)).1, fun j => ?_⟩
                  rw [hBetaGet a ha j]; simp only [h1, ↓reduceIte]
                  exact (hPoolFin a (by omega)).2 j
                · by_cases h2 : a = posBV.toNat
                  · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
                    refine ⟨hpHiFin, fun j => ?_⟩
                    rw [hBetaGet posBV.toNat ha j]; simp only [Nat.lt_irrefl, ↓reduceIte]
                    exact hcandFin j
                  · simp only [h1, h2, ↓reduceIte]
                    by_cases h3 : a ≤ posInitBV.toNat
                    · simp only [h3, ↓reduceIte]
                      refine ⟨(hPoolFin (a - 1) (by omega)).1, fun j => ?_⟩
                      rw [hBetaGet a ha j]; simp [h1, h2, h3]
                      exact (hPoolFin (a - 1) (by omega)).2 j
                    · simp only [h3, ↓reduceIte]
                      have haOld := hTailOld a (by omega) ha
                      refine ⟨(hPoolFin a haOld).1, fun j => ?_⟩
                      rw [hBetaGet a ha j]; simp [h1, h2, h3]
                      exact (hPoolFin a haOld).2 j
              have hEntries : ∀ i : Nat, i < newLenBV.toNat →
                  (decodePool p pHiFinList pBetaFinal newLenBV.toNat).entries.getD i
                    (defaultTopMEntry p) =
                    if i < posBV.toNat then pool0.entries.getD i (defaultTopMEntry p)
                    else if i = posBV.toNat then cand
                    else if i ≤ posInitBV.toNat then
                      pool0.entries.getD (i - 1) (defaultTopMEntry p)
                    else pool0.entries.getD i (defaultTopMEntry p) := by
                intro i hi; rw [decodePool_getD hi]
                by_cases h1 : i < posBV.toNat
                · simp only [h1, ↓reduceIte]
                  rw [decodePool_getD (by omega : i < len0)]
                  apply topMEntry_ext
                  · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1]
                  · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1]
                · by_cases h2 : i = posBV.toNat
                  · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
                    apply topMEntry_ext
                    · intro j; dsimp only [decodePoolEntry, cand]
                      rw [hBetaGet posBV.toNat hi j]; simp only [Nat.lt_irrefl, ↓reduceIte]
                    · dsimp only [decodePoolEntry, cand]
                      rw [hHiGet posBV.toNat hi]; simp only [Nat.lt_irrefl, ↓reduceIte]
                  · simp only [h1, h2, ↓reduceIte]
                    by_cases h3 : i ≤ posInitBV.toNat
                    · simp only [h3, ↓reduceIte]
                      rw [decodePool_getD (by omega : i - 1 < len0)]
                      apply topMEntry_ext
                      · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1, h2,
                        h3]
                      · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1, h2, h3]
                    · simp only [h3, ↓reduceIte]
                      have hiOld := hTailOld i (by omega) hi
                      rw [decodePool_getD hiOld]
                      apply topMEntry_ext
                      · intro j; dsimp only [decodePoolEntry]; rw [hBetaGet i hi j]; simp [h1, h2,
                        h3]
                      · dsimp only [decodePoolEntry]; rw [hHiGet i hi]; simp [h1, h2, h3]
              refine hCont posBV.toNat pHiFinList pBetaFinal _
                hHiFinLen hFinalBLen hposLe hFinNew hPrevLt
                (fun k hk1 hk2 => (hMid (k + 1) (by omega) (by omega)).2.1)
                hEntries ?_
              unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
              simp only [List.cons_append, List.nil_append]
              dsimp only [pBetaFinal]
              rw [← hRejoin]
              framecalc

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
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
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
            (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
              st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
              st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
              st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
              st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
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
              fun _ h1 h2 => by omega,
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
              · -- `pos > 0 && p_hi <= pool_pHi[pos - 1]`: shift entry `pos - 1` -> `pos`
                ftactic =>
                  have hpos0 : 0 < posBV.toNat := by omega
                  have hposM : posBV.toNat < M := by omega
                  have hpm1 : (posBV - 1).toNat = posBV.toNat - 1 := by
                    rw [BitVec.toNat_sub]; have : (1 : BitVec 64).toNat = 1 := rfl; omega
                  have hPrevEq : pHiCur[posBV.toNat - 1]'(by omega) =
                      pHiWs.getD (posBV.toNat - 1) 0#64 := by
                    rw [getElem_eq_getD pHiCur 0#64 (by omega) rfl]
                    exact (hLeft (posBV.toNat - 1) (by omega)).1
                  have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'(by omega)) = true := by
                    rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) (by omega)).1
                  have hLeRat : f64ValRat pHiBit ≤
                      f64ValRat (pHiWs.getD (posBV.toNat - 1) 0#64) := by
                    have hle : fcmpLeaf .le .d pHiBit
                        (pHiCur[posBV.toNat - 1]'(by omega)) = true := by assumption
                    rw [← hPrevEq]
                    exact (fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mp hle
                  let pHiNext := pHiCur.set posBV.toNat (pHiCur[posBV.toNat - 1]'(by omega))
                  have hHiNextL : pHiNext.length = M := by
                    simp only [pHiNext, List.length_set]; exact hHiL
                  have hAdj := array64_adj_rows_split_eq (base := st0.pPoolBeta)
                    hBetaL hpos0 hposM rfl hMM hpM
                  let srcRow := (pBetaCur.drop ((posBV.toNat - 1) * p)).take p
                  let dstRow := (pBetaCur.drop (posBV.toNat * p)).take p
                  have hSrcLen : srcRow.length = p := row_take_len hBetaL (by omega)
                  have hDstLen : dstRow.length = p := row_take_len hBetaL hposM
                  clear hmCur
                  refine wp_loop_inv (ts := [i64])
                    (fun (jBV, ()) mS =>
                      ∃ dstCur : List (BitVec 64),
                        (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
                          st0.cert.rad_hi,
                          st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified,
                            st0.cert.screenedCount,
                          st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand,
                            st0.pThetaCand,
                          st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign,
                            st0.pStackBuf,
                          st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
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
                        have hrearr :
                            (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
                              st0.cert.rad_hi,
                              st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified,
                                st0.cert.screenedCount,
                              st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand,
                                st0.pThetaCand,
                              st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign,
                                st0.pStackBuf,
                              st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                              array64 st0.pPoolPHi (pHiCur.set posBV.toNat (pHiCur[posBV.toNat -
                                1]'(by omega))) ⋆
                              array64 (st0.pPoolBeta + (posBV - 1#64) * pBV * 8#64)
                                ((pBetaCur.drop ((posBV.toNat - 1) * p)).take p) ⋆
                              array64 (st0.pPoolBeta + posBV * pBV * 8#64)
                                ((pBetaCur.drop (posBV.toNat * p)).take p) ⋆
                              (array64 st0.pPoolBeta (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
                               array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (posBV.toNat * p + p)))
                                 (pBetaCur.drop (posBV.toNat * p + p)) ⋆
                               array64 betaPtr candWs ⋆ R)) =
                            (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi,
                              st0.cert.rad_hi,
                              st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified,
                                st0.cert.screenedCount,
                              st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand,
                                st0.pThetaCand,
                              st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign,
                                st0.pStackBuf,
                              st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                              array64 st0.pPoolPHi (pHiCur.set posBV.toNat (pHiCur[posBV.toNat -
                                1]'(by omega))) ⋆
                              array64 st0.pPoolBeta pBetaCur ⋆ array64 betaPtr candWs ⋆ R) := by
                          rw [hAdj]; ac_rfl
                        rw [hrearr]
                        framecalc
                  · rcases hinvS with ⟨dstCur, hmS, hdcL, hjLe, hdcEq⟩
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hjLt : jBV.toNat < p := by omega
                          have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
                          rw [hj1]; omega
                      · tactic =>
                          have hjLt : jBV.toNat < p := by omega
                          have hj1 := bv64_add1_toNat jBV (by unfold l0CardMaxP at hpM; omega)
                          refine ⟨dstCur.set jBV.toNat (srcRow[jBV.toNat]'(by omega)),
                            by framecalc, by simp [hdcL], by rw [hj1]; omega, fun k hk => ?_⟩
                          rw [hj1] at hk
                          rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                          by_cases hkj : k = jBV.toNat
                          · subst hkj; simp only [↓reduceIte]
                            exact getElem_eq_getD srcRow 0#64 (by omega) rfl
                          · simp only [hkj, ↓reduceIte]; exact hdcEq k (by omega)
                      · tactic => rw [hpm1]; omega
                      · tactic =>
                          have hjEq : jBV.toNat = p := by omega
                          have hDstEqSrc : dstCur = srcRow := by
                            apply List.ext_getElem (by omega)
                            intro i hi1 hi2
                            have h := hdcEq i (by omega)
                            simp only [List.getD_eq_getElem?_getD,
                              List.getElem?_eq_getElem hi1,
                              List.getElem?_eq_getElem hi2,
                              Option.getD_some] at h
                            exact h
                          obtain ⟨hNextBLen, hNextBGet, hRejoin⟩ :=
                            array64_row_rejoin (base := st0.pPoolBeta)
                              hBetaL hdcL hposM rfl hMM hpM
                          let pBetaNext := pBetaCur.take (posBV.toNat * p) ++
                            dstCur ++ pBetaCur.drop (posBV.toNat * p + p)
                          have hTakeSplit :
                              array64 st0.pPoolBeta (pBetaCur.take (posBV.toNat * p)) =
                                (array64 st0.pPoolBeta (pBetaCur.take ((posBV.toNat - 1) * p)) ⋆
                                  array64 (st0.pPoolBeta + (posBV - 1#64) * pBV * 8#64) srcRow) :=
                                    by
                            have h1 : (posBV.toNat - 1) * p ≤ (pBetaCur.take (posBV.toNat *
                              p)).length := by
                              rw [List.length_take, hBetaL]
                              have :=
                                Nat.mul_le_mul_right p (by omega : posBV.toNat - 1 ≤ posBV.toNat)
                              have := Nat.mul_le_mul_right p (Nat.le_of_lt hposM)
                              omega
                            rw [array64_split_at st0.pPoolBeta _ ((posBV.toNat - 1) * p) h1]
                            have ht1 : (pBetaCur.take (posBV.toNat * p)).take ((posBV.toNat - 1) *
                              p) =
                                pBetaCur.take ((posBV.toNat - 1) * p) := by
                              rw [List.take_take, Nat.min_eq_left
                                (Nat.mul_le_mul_right p (by omega))]
                            have ht2 : (pBetaCur.take (posBV.toNat * p)).drop ((posBV.toNat - 1) *
                              p) = srcRow := by
                              rw [List.drop_take,
                                show posBV.toNat * p - (posBV.toNat - 1) * p = p by
                                  rw [← Nat.sub_mul,
                                    show posBV.toNat - (posBV.toNat - 1) = 1 by omega, Nat.one_mul]]
                            have haddr : st0.pPoolBeta + BitVec.ofNat 64 (8 * ((posBV.toNat - 1) *
                              p)) =
                                st0.pPoolBeta + (posBV - 1#64) * pBV * 8#64 := by
                              congr 1; apply BitVec.eq_of_toNat_eq
                              unfold l0CardMaxM at hMM; unfold l0CardMaxP at hpM
                              have hlt : (posBV.toNat - 1) * p < 2 ^ 22 := by
                                have := Nat.mul_le_mul (by omega : posBV.toNat - 1 ≤ 64) hpM
                                dsimp only [p]; omega
                              have hpm1' : (posBV - 1#64).toNat = posBV.toNat - 1 := hpm1
                              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpm1']
                              change (8 * ((posBV.toNat - 1) * p)) % 2 ^ 64 =
                                (((posBV.toNat - 1) * p % 2 ^ 64) * 8) % 2 ^ 64
                              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                                Nat.mod_eq_of_lt (by omega)]
                              omega
                            rw [ht1, ht2, haddr]
                          refine ⟨pHiNext, pBetaNext, ?_, hHiNextL, hNextBLen, by rw [hpm1]; omega,
                            ?_, ?_, ?_⟩
                          · dsimp only [pBetaNext]; rw [← hRejoin, hTakeSplit]
                            exact sep_cast hmS (by ac_rfl)
                          · intro k hk; rw [hpm1] at hk
                            refine ⟨?_, fun j => ?_⟩
                            · dsimp only [pHiNext]
                              rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                              have hne : k ≠ posBV.toNat := by omega
                              simp only [hne, ↓reduceIte]; exact (hLeft k (by omega)).1
                            · rw [hNextBGet k (by omega) j.val j.isLt]
                              have hne : k ≠ posBV.toNat := by omega
                              simp only [hne, ↓reduceIte]; exact (hLeft k (by omega)).2 j
                          · intro k hk1 hk2; rw [hpm1] at hk1
                            by_cases hkeq : k = posBV.toNat
                            · subst hkeq
                              refine ⟨?_, hLeRat, fun j => ?_⟩
                              · dsimp only [pHiNext]
                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                simp only [↓reduceIte]; exact hPrevEq
                              · rw [hNextBGet posBV.toNat hposM j.val j.isLt]
                                simp only [↓reduceIte, hDstEqSrc]
                                dsimp only [srcRow]; rw [row_take_getD j.isLt]
                                exact (hLeft (posBV.toNat - 1) (by omega)).2 j
                            · refine ⟨?_, (hMid k (by omega) hk2).2.1, fun j => ?_⟩
                              · dsimp only [pHiNext]
                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                simp only [hkeq, ↓reduceIte]; exact (hMid k (by omega) hk2).1
                              · rw [hNextBGet k (by omega) j.val j.isLt]
                                simp only [hkeq, ↓reduceIte]; exact (hMid k (by omega) hk2).2.2 j
                          · intro k hk1 hk2
                            refine ⟨?_, fun j => ?_⟩
                            · dsimp only [pHiNext]
                              rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                              have hne : k ≠ posBV.toNat := by omega
                              simp only [hne, ↓reduceIte]; exact (hRight k hk1 hk2).1
                            · rw [hNextBGet k (by omega) j.val j.isLt]
                              have hne : k ≠ posBV.toNat := by omega
                              simp only [hne, ↓reduceIte]; exact (hRight k hk1 hk2).2 j
              · -- `pos > 0 && !(p_hi <= pool_pHi[pos - 1])`: `hExitShift` auto-applied!
                tactic =>
                  intro hpos0
                  have hposM : posBV.toNat < M := by omega
                  have hPrevEq : pHiCur[posBV.toNat - 1]'(by omega) =
                      pHiWs.getD (posBV.toNat - 1) 0#64 := by
                    rw [getElem_eq_getD pHiCur 0#64 (by omega) rfl]
                    exact (hLeft (posBV.toNat - 1) (by omega)).1
                  have hPrevFin : f64IsFinite (pHiCur[posBV.toNat - 1]'(by omega)) = true := by
                    rw [hPrevEq]; exact (hPoolFin (posBV.toNat - 1) (by omega)).1
                  have hNotLe : fcmpLeaf .le .d pHiBit
                      (pHiCur[posBV.toNat - 1]'(by omega)) = false := by assumption
                  rw [← hPrevEq]
                  have hNotRat : ¬(f64ValRat pHiBit ≤
                      f64ValRat (pHiCur[posBV.toNat - 1]'(by omega))) := by
                    intro hle
                    have := (fcmpLeaf_eq_rat_le hpHiFin hPrevFin).mpr hle
                    rw [this] at hNotLe; cases hNotLe
                  grind
              · -- `pos == 0`: `hExitShift` auto-applied!
                tactic =>
                  intro hpos0
                  have hle0 : ¬((0 : BitVec 64).toNat < posBV.toNat) := by assumption
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl
                  omega

public theorem bwen_l0_card_pool_insert_wp (Γ : Env) :
    ∀ xs m Q X, bwenL0CardPoolInsertSpec xs m Q X →
      Func.wp Γ bwen_l0_card_pool_insert_body xs m Q X := by
  rintro ⟨stPtr, betaPtr, pHiBit, pBV, mBV, ⟨⟩⟩ mem Q X
    ⟨st0, pHiWs, pBetaWs, candWs, R, hm, hp1, hpM, hM1, hMM, hlenLeM,
      hpHiLen, hpBetaLen, hcandLen, hPoolFin, hpHiFin, hcandFin, hQ⟩
  unfold Func.wp bwen_l0_card_pool_insert_body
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
      (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
        st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
        st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
        st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
        st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
        array64 st0.pPoolPHi pHiWs ⋆ array64 st0.pPoolBeta pBetaWs ⋆
        array64 betaPtr candWs ⋆ R) mem := by
    unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords at hm
    exact hm
  clear hm
  sym =>
    fsteps_nogrp
    · -- Main body: scan for exact support match
      ftactic =>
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
              exact ⟨Nat.zero_le _, Nat.le_refl _, fun h => by omega, fun _ _ h => by simp at h⟩
        · rcases hinv1 with ⟨haLe, hmLe, hmHit, hmMiss⟩
          sym =>
            fsteps_nogrp
            · -- `a < len0`: compare support of `cand` and row `a`
              ftactic =>
                have haLt : a.toNat < len0 := by omega
                have haM : a.toNat < M := by omega
                have ha1 := bv64_add1_toNat a (by unfold l0CardMaxM at hMM; omega)
                let row := (pBetaWs.drop (a.toNat * p)).take p
                have hRowLen : row.length = p := row_take_len hpBetaLen haM
                have hRowSplit := array64_row_split_eq (base := st0.pPoolBeta)
                  hpBetaLen haM rfl hMM hpM
                have hmRow :
                    (array64 stPtr [st0.cert.D_lo, st0.cert.P_hi, st0.cert.gap_hi, st0.cert.rad_hi,
                      st0.cert.tmp_lo, st0.cert.tmp_hi, st0.cert.certified, st0.cert.screenedCount,
                      st0.cert.errCode, st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand,
                      st0.pRCand, st0.pWork2n, st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf,
                      st0.cardK, st0.poolM, st0.poolLen, st0.minDLo, st0.nodesExplored] ⋆
                      array64 st0.pPoolPHi pHiWs ⋆
                      array64 (st0.pPoolBeta + a * pBV * 8#64) row ⋆
                      array64 betaPtr candWs ⋆
                      (array64 st0.pPoolBeta (pBetaWs.take (a.toNat * p)) ⋆
                       array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (a.toNat * p + p)))
                         (pBetaWs.drop (a.toNat * p + p)) ⋆ R)) mem := by
                  dsimp only [row]
                  rw [hRowSplit] at hmExp; exact sep_cast hmExp (by ac_rfl)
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
                        · -- `j < p`: step into `if (z1 != z2)` join
                          fstep
                          ftactic =>
                            have hjLt : j.toNat < p := by omega
                            have hj1 := bv64_add1_toNat j (by unfold l0CardMaxP at hpM; omega)
                            have hRowJ : row[j.toNat]'(by omega) =
                                pBetaWs.getD (a.toNat * p + j.toNat) 0#64 := by
                              rw [getElem_eq_getD row 0#64 (by omega) rfl]; exact row_take_getD hjLt
                            have hCandJ : candWs[j.toNat]'(by omega) = candWs.getD j.toNat 0#64 :=
                              getElem_eq_getD candWs 0#64 (by omega) rfl
                            have hBjFin : f64IsFinite (row[j.toNat]'(by omega)) = true := by
                              rw [hRowJ]; exact haFin.2 ⟨j.toNat, hjLt⟩
                            have hCjFin : f64IsFinite (candWs[j.toNat]'(by omega)) = true := by
                              rw [hCandJ]; exact hcandFin ⟨j.toNat, hjLt⟩
                            have hZ1 : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 = true ↔
                                cand.beta ⟨j.toNat, hjLt⟩ = 0 := by
                              dsimp only [cand]; rw [← hCandJ]; exact fcmpLeaf_eq_zero_iff hCjFin
                            have hZ2 : fcmpLeaf .eq .d (row[j.toNat]'(by omega)) 0#64 = true ↔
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
                                · tactic => rw [hj1]; omega
                                · tactic =>
                                    refine ⟨by rw [hj1]; omega, ?_⟩
                                    rw [hj1, hS', hsame]
                                    constructor
                                    · intro ⟨hPrev, hCur⟩ k hk
                                      by_cases hkj : k.val = j.toNat
                                      · have hkf : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj
                                        subst hkf; exact hCur
                                      · exact hPrev k (by omega)
                                    · intro hAll
                                      refine ⟨fun k hk => hAll k (by omega), ?_⟩
                                      exact hAll ⟨j.toNat, hjLt⟩ (Nat.lt_succ_self j.toNat)
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have hNe32 :
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'(by omega))
                                        0#64).toNat ≠
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (row[j.toNat]'(by omega))
                                        0#64).toNat := by
                                    assumption
                                  have hNe : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 ≠
                                      fcmpLeaf .eq .d (row[j.toNat]'(by omega)) 0#64 := fun h =>
                                    hNe32 ((bool_eq_of_bv32_toNat_eq _ _).mpr h)
                                  constructor
                                  · intro h; cases h
                                  · intro ⟨_, hIff⟩
                                    exfalso; apply hNe
                                    have hIff' : cand.beta ⟨j.toNat, hjLt⟩ = 0 ↔
                                        pool0.beta a.toNat ⟨j.toNat, hjLt⟩ = 0 := hIff
                                    cases h1 : fcmpLeaf .eq .d (candWs[j.toNat]'(by omega)) 0#64 <;>
                                    cases h2 : fcmpLeaf .eq .d (row[j.toNat]'(by omega)) 0#64 <;>
                                    simp_all
                              · tactic =>
                                  have hEq32 :
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (candWs[j.toNat]'(by omega))
                                        0#64).toNat =
                                      BitVec.ofNat 32 (fcmpLeaf .eq .d (row[j.toNat]'(by omega))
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
                        · -- exit inner loop (`j = p`)
                          fstep
                          ftactic =>
                            have hSuppIff : same = true ↔ suppEq cand.beta (pool0.beta a.toNat) :=
                              by
                              rw [hsame]; constructor
                              · intro h k; exact h k (by omega)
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
                                · tactic => rw [ha1]; omega
                                · tactic => rw [ha1]; exact ⟨by omega, hmL, hmH, hmM⟩
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  exact ⟨by omega,
                                    fun _ => ⟨by omega, hSuppIff.mp (by assumption)⟩,
                                    fun h => by omega⟩
                              · tactic =>
                                  refine ⟨hmLe,
                                    fun hlt => ⟨by have := (hmHit hlt).1; omega, (hmHit hlt).2⟩,
                                    fun heq => by
                                      have hne : matchIdx ≠ st0.poolLen := by assumption
                                      exact absurd (BitVec.eq_of_toNat_eq heq) hne⟩
                              · tactic =>
                                  refine ⟨hmLe,
                                    fun hlt => ⟨by have := (hmHit hlt).1; omega, (hmHit hlt).2⟩,
                                    fun heq k hk => ?_⟩
                                  by_cases hka : k = a.toNat
                                  · subst hka; intro hs
                                    have hF : same = false := by assumption
                                    have hT := hSuppIff.mpr hs
                                    rw [hF] at hT; cases hT
                                  · exact hmMiss heq k (by omega)
            · -- exit scan loop (`a = len0`): step into `if (match_idx < len)` join `J`!
              ftactic =>
                have haEq : a.toNat = len0 := by omega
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
                      · -- Branch A: `match_idx < len0`, `p_hi < pool_pHi[match_idx]`
                        tactic =>
                          have hmLt : matchIdx.toNat < len0 := by omega
                          have hmM : matchIdx.toNat < M := by omega
                          have hSame := (hmHit hmLt).2
                          have hmFin := (hPoolFin matchIdx.toNat hmLt).1
                          have hmElem : pHiWs[matchIdx.toNat]'(by omega) =
                              pHiWs.getD matchIdx.toNat 0#64 :=
                            getElem_eq_getD pHiWs 0#64 (by omega) rfl
                          have hltBV : fcmpLeaf .lt .d pHiBit
                              (pHiWs[matchIdx.toNat]'(by omega)) = true := by assumption
                          have hltRat : cand.pHi < pool0.pHi matchIdx.toNat := by
                            dsimp only [cand, pool0]; rw [decodePool_pHi hmLt, ← hmElem]
                            exact (fcmpLeaf_eq_rat_lt hpHiFin (by rw [hmElem]; exact hmFin)).mp
                              hltBV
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
                              have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
                                dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                                exact hPrevLt (by omega)
                              have hle1 := hsort k (pos - 1) (by omega) (by omega)
                              grind)
                            (fun k hk1 hk2 => by
                              dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                              exact hRightLe k hk1 hk2)
                            (fun i hi => by rw [decodePool_len] at hi; exact hEntries i hi)
                      · -- Branch A no-op: `match_idx < len0`, `!(p_hi < pool_pHi[match_idx])`
                        tactic => exact hRetSame
                      · -- Branch B: `match_idx == len0` -> inner `if (len == M)` group!
                        ftactic =>
                          have hmEq : matchIdx.toNat = len0 := by omega
                          have hDist : ∀ k : Nat, k < len0 → ¬ suppEq cand.beta (pool0.beta k) :=
                            fun k hk => hmMiss hmEq k (by omega)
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
                                · -- `len == M`, `p_hi < pool_pHi[M - 1]`
                                  tactic =>
                                    have hFull : len0 = M := by
                                      have he : st0.poolLen = mBV := by assumption
                                      dsimp only [len0, M]; rw [he]
                                    have hMm1 : (mBV - 1).toNat = M - 1 := by
                                      rw [BitVec.toNat_sub]; have : (1 : BitVec 64).toNat = 1 :=
                                        rfl; omega
                                    have hLastElem : pHiWs[M - 1]'(by omega) = pHiWs.getD (M - 1)
                                      0#64 :=
                                      getElem_eq_getD pHiWs 0#64 (by omega) rfl
                                    have hLastFin : f64IsFinite (pHiWs.getD (M - 1) 0#64) = true :=
                                      (hPoolFin (M - 1) (by omega)).1
                                    have hltBV : fcmpLeaf .lt .d pHiBit
                                        (pHiWs[M - 1]'(by omega)) = true := by assumption
                                    have hltRat : cand.pHi < pool0.pHi (M - 1) := by
                                      dsimp only [cand, pool0]; rw [decodePool_pHi (by omega),
                                        ← hLastElem]
                                      exact (fcmpLeaf_eq_rat_lt hpHiFin (by rw [hLastElem]; exact
                                        hLastFin)).mp hltBV
                                    refine ⟨Nat.le_refl _, by rw [hMm1]; omega,
                                      by rw [hMm1]; omega,
                                      fun k h1 h2 => by rw [hMm1] at h1; omega, ?_⟩
                                    intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                      hRightLe hEntries hm'
                                    refine hQ mBV pHi' pBeta' m' hHiL' hBetaL' (by omega)
                                      (Nat.le_refl _) hFin' hm' ?_
                                    intro hsort _
                                    refine Or.inr (Or.inr ⟨hDist, Or.inr ⟨hFull,
                                      Rat.le_of_lt hltRat⟩, ?_⟩)
                                    apply poolInsertDistinct_eq_of_shift pool0 cand
                                      (decodePool p pHi' pBeta' M) pos hM1
                                      (by rw [decodePool_len]; exact hlenLeM)
                                      (by rw [decodePool_len]; exact hsort)
                                      (Or.inr ⟨by rw [decodePool_len]; exact hFull,
                                        Rat.le_of_lt hltRat⟩)
                                      (by rw [decodePool_len, decodePool_len]; split <;> omega)
                                      (by rw [decodePool_len]; rw [hMm1] at hposLe; omega)
                                      (fun k hk => by
                                        have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
                                          dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                                          exact hPrevLt (by omega)
                                        have hle1 := hsort k (pos - 1) (by omega) (by omega)
                                        grind)
                                      (fun k hk1 hk2 => by
                                        rw [decodePool_len] at hk2
                                        dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                                        exact hRightLe k hk1 (by rw [hMm1]; omega))
                                      (fun i hi => by
                                        rw [decodePool_len] at hi
                                        have h := hEntries i hi
                                        rw [hMm1] at h; rw [h]
                                        by_cases h1 : i < pos
                                        · simp [h1]
                                        · by_cases h2 : i = pos
                                          · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
                                          · have h3 : i ≤ M - 1 := by omega
                                            simp [h1, h2, h3])
                                · -- `len == M`, `!(p_hi < pool_pHi[M - 1])`: unchanged!
                                  tactic => exact hRetSame
                                · -- `len < M`: insert at `new_len = len + 1, pos = len`
                                  tactic =>
                                    have hLtM : len0 < M := by
                                      have hne : st0.poolLen ≠ mBV := by assumption
                                      have : len0 ≠ M := fun h => hne (BitVec.eq_of_toNat_eq h)
                                      omega
                                    have hl1 := bv64_add1_toNat st0.poolLen (by
                                      unfold l0CardMaxM at hMM; omega)
                                    refine ⟨by rw [hl1]; omega, by rw [hl1]; omega, Nat.le_refl _,
                                      fun k h1 h2 => by rw [hl1] at h2; omega, ?_⟩
                                    intro pos pHi' pBeta' m' hHiL' hBetaL' hposLe hFin' hPrevLt
                                      hRightLe hEntries hm'
                                    refine hQ (st0.poolLen + 1) pHi' pBeta' m' hHiL' hBetaL'
                                      (by rw [hl1]; omega) (by rw [hl1]; omega) hFin' hm' ?_
                                    intro hsort _
                                    refine Or.inr (Or.inr ⟨hDist, Or.inl hLtM, ?_⟩)
                                    apply poolInsertDistinct_eq_of_shift pool0 cand
                                      (decodePool p pHi' pBeta' (st0.poolLen + 1).toNat) pos hM1
                                      (by rw [decodePool_len]; exact hlenLeM)
                                      (by rw [decodePool_len]; exact hsort)
                                      (Or.inl (by rw [decodePool_len]; exact hLtM))
                                      (by rw [decodePool_len, decodePool_len, hl1]; split <;> omega)
                                      (by rw [decodePool_len, hl1]; omega)
                                      (fun k hk => by
                                        have hlt1 : pool0.pHi (pos - 1) < cand.pHi := by
                                          dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                                          exact hPrevLt (by omega)
                                        have hle1 := hsort k (pos - 1) (by omega) (by omega)
                                        grind)
                                      (fun k hk1 hk2 => by
                                        rw [decodePool_len, hl1] at hk2
                                        dsimp only [pool0, cand]; rw [decodePool_pHi (by omega)]
                                        exact hRightLe k hk1 (by omega))
                                      (fun i hi => by
                                        rw [decodePool_len] at hi
                                        have h := hEntries i hi; rw [h]
                                        by_cases h1 : i < pos
                                        · simp [h1]
                                        · by_cases h2 : i = pos
                                          · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
                                          · have h3 : i ≤ st0.poolLen.toNat := by
                                              rw [hl1] at hi; omega
                                            simp only [h1, h2, h3, ↓reduceIte])
    · tactic => exact hRetSame

#assert_std3 bwen_l0_card_try_close_leaf_wp
#assert_std3 bwen_l0_card_pool_insert_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PoolHelpers
