/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.TilePrep`: WP Proof for `l0c1_tile_prep` (`<= std3`)

Verifies `l0c1_tile_prep` (`bwen_l0_card_checker.h:528-576`), establishing `TilePrepPost`
(`TileColScanInv ... 0` + per-leaf Cauchy-Schwarz `tau_hi` bound tied to `st.nCoeffHi`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TilePrep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Tile-Prep Helpers -/

private theorem rangeSum_zero_eq {p : Nat} (f : Fin p → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  have hz : (fun j : Fin p => if (0 ≤ j.val ∧ j.val < 0) then f j else 0) = fun _ => 0 :=
    funext fun _ => by simp
  rw [hz]; exact finSum_zero

private theorem finCount_lt_zero {p : Nat} (q : Fin p → Bool) :
    finCount (fun j : Fin p => decide (j.val < 0) && q j) = 0 := by
  have h : (finCount (fun j : Fin p => decide (j.val < 0) && q j) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun j : Fin p => if (decide (j.val < 0) && q j) = true then (1 : Rat) else 0) =
        fun _ => 0 := funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h

private theorem csConsts_nCoeff_nonneg {n : Nat} {nCoeffHi etaN : BitVec 64}
    (h : CsConstsOk n nCoeffHi etaN) : 0 ≤ f64ValRat nCoeffHi := by
  rcases h with ⟨_, _, nuHi, denLo, _, _, hnu, _, hdenPos, hcoeff, _⟩
  have hnuNN : 0 ≤ f64ValRat nuHi := by
    have h1 : (0 : Rat) ≤ (n : Rat) * u64 :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)
    grind
  exact Rat.le_trans (rat_div_nonneg hnuNN hdenPos) hcoeff

private theorem array64_row_split_gen {base : BitVec 64} {ws : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols)
    (hprod : rows * cols < 2 ^ 40) :
    array64 base ws =
      (array64 (base + rBV * cBV * 8#64) ((ws.drop (rBV.toNat * cols)).take cols) ⋆
        (array64 base (ws.take (rBV.toNat * cols)) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
           (ws.drop (rBV.toNat * cols + cols)))) := by
  have h1 : rBV.toNat * cols ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length := by
    rw [hlen, show rBV.toNat * cols + cols = (rBV.toNat + 1) * cols from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right cols hr
  have hlt : rBV.toNat * cols < 2 ^ 40 := by omega
  have haddr : base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) = base + rBV * cBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hcEq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)];
    omega
  have haddr2 :
      base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)) + BitVec.ofNat 64 (8 * cols) =
        base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base ws (rBV.toNat * cols) h1,
    array64_split_at (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols)))
      (ws.drop (rBV.toNat * cols)) cols (by simp; omega),
    List.drop_drop, haddr2, haddr]
  ac_rfl

private theorem array64_row_rejoin_gen {base : BitVec 64} {ws rowNew : List (BitVec 64)}
    {rows cols : Nat} {rBV cBV : BitVec 64}
    (hlen : ws.length = rows * cols) (hrow : rowNew.length = cols)
    (hr : rBV.toNat < rows) (hcEq : cBV.toNat = cols) (hprod : rows * cols < 2 ^ 40) :
    let ws' := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)
    ws'.length = rows * cols ∧
    (∀ k : Nat, k < rows → ∀ j : Nat, j < cols →
      ws'.getD (k * cols + j) 0#64 =
        if k = rBV.toNat then rowNew.getD j 0#64 else ws.getD (k * cols + j) 0#64) ∧
    (array64 (base + rBV * cBV * 8#64) rowNew ⋆
      (array64 base (ws.take (rBV.toNat * cols)) ⋆
       array64 (base + BitVec.ofNat 64 (8 * (rBV.toNat * cols + cols)))
         (ws.drop (rBV.toNat * cols + cols)))) = array64 base ws' := by
  have h1 : rBV.toNat * cols ≤ ws.length := by
    rw [hlen]; exact Nat.mul_le_mul_right cols (Nat.le_of_lt hr)
  have h2 : rBV.toNat * cols + cols ≤ ws.length := by
    rw [hlen, show rBV.toNat * cols + cols = (rBV.toNat + 1) * cols from (Nat.succ_mul _ _).symm]
    exact Nat.mul_le_mul_right cols hr
  have hlen' : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).length =
      rows * cols := by
    simp only [List.length_append, List.length_take, List.length_drop, hrow, hlen]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro k hk j hj
    have hlt1 : (ws.take (rBV.toNat * cols)).length = rBV.toNat * cols := by simp; omega
    by_cases hlt : k < rBV.toNat
    · have hidx : k * cols + j < rBV.toNat * cols := by
        have := Nat.mul_le_mul_right cols hlt; rw [Nat.succ_mul] at this; omega
      have hne : k ≠ rBV.toNat := by omega
      simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by simp; omega : k * cols + j < (ws.take (rBV.toNat * cols) ++ rowNew).length),
        List.getElem?_append_left (by omega : k * cols + j < (ws.take (rBV.toNat * cols)).length),
        List.getElem?_take, hidx, ↓reduceIte]
    · by_cases heq : k = rBV.toNat
      · subst heq
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega :
            rBV.toNat * cols + j < (ws.take (rBV.toNat * cols) ++ rowNew).length),
          List.getElem?_append_right (by omega :
            (ws.take (rBV.toNat * cols)).length ≤ rBV.toNat * cols + j),
          hlt1, show rBV.toNat * cols + j - rBV.toNat * cols = j by omega]
      · have hgt : rBV.toNat < k := by omega
        have hge : rBV.toNat * cols + cols ≤ k * cols + j := by
          have := Nat.mul_le_mul_right cols hgt; rw [Nat.succ_mul] at this; omega
        simp only [heq, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega :
            (ws.take (rBV.toNat * cols) ++ rowNew).length ≤ k * cols + j),
          List.length_append, hlt1, hrow, List.getElem?_drop,
          show rBV.toNat * cols + cols + (k * cols + j - (rBV.toNat * cols + cols)) = k * cols +
            j by omega]
  · symm
    have hsp := array64_row_split_gen (base := base)
      (ws := ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols))
      hlen' hr hcEq hprod
    have hlt1 : (ws.take (rBV.toNat * cols)).length = rBV.toNat * cols := by simp; omega
    have htake : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).take
        (rBV.toNat * cols) = ws.take (rBV.toNat * cols) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid : ((ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols)).take cols = rowNew := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_of_length_le (by omega),
        List.nil_append, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
    have hdrop : (ws.take (rBV.toNat * cols) ++ rowNew ++ ws.drop (rBV.toNat * cols + cols)).drop
        (rBV.toNat * cols + cols) = ws.drop (rBV.toNat * cols + cols) := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_of_length_le (by simp; omega),
        List.nil_append]
    rw [htake, hmid, hdrop] at hsp; exact hsp

/-- Compact per-leaf invariant up to `tLim ≤ b_cnt` for `l0c1_tile_prep`. -/
private def TilePrepLoopInv (P : UnifiedProb) (flags : BitVec 64) (nComps K tLim : Nat)
    (nCoeffHi : BitVec 64) (sb0 sb : L0C1Bufs) : Prop :=
  sb.tileF64Ws.length = 128 ∧ sb.tileClGWs.length = l0c1TileB * P.p ∧
  sb.tileMpMaxWs.length = l0c1TileB * 64 ∧ sb.tileMpCntWs.length = l0c1TileB * 64 ∧
  (∀ t < l0c1TileB,
    sb.tileF64Ws.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
    sb.tileF64Ws.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64) ∧
  ∀ t < tLim,
    let θ : RVec P.n := fun i => f64ValRat (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64)
    let mu := f64ValRat (sb.tileF64Ws.getD t 0#64)
    let k1 := (sb0.tileU64Ws.getD t 0#64).toNat
    (∀ i : Fin P.n, f64IsFinite (sb0.tileThetaWs.getD (t * P.n + i.val) 0#64) = true) ∧
    f64IsFinite (sb.tileF64Ws.getD t 0#64) = true ∧ 0 ≤ mu ∧ k1 ≤ K ∧
    f64IsFinite (sb.tileF64Ws.getD (32 + t) 0#64) = true ∧
    f64ValRat (sb.tileF64Ws.getD (32 + t) 0#64) ≤ dot P.y θ - (1 / 2) * normSq θ ∧
    f64IsFinite (sb.tileF64Ws.getD (48 + t) 0#64) = true ∧
    0 ≤ f64ValRat (sb.tileF64Ws.getD (48 + t) 0#64) ∧
    (∃ tau_hi : BitVec 64,
      f64IsFinite tau_hi = true ∧ 0 ≤ f64ValRat tau_hi ∧
      normSq θ ≤ ratSq (f64ValRat tau_hi) ∧
      f64ValRat nCoeffHi * f64ValRat tau_hi ≤ f64ValRat (sb.tileF64Ws.getD (48 + t) 0#64)) ∧
    f64IsFinite (sb.tileF64Ws.getD (64 + t) 0#64) = true ∧
    f64ValRat (sb.tileF64Ws.getD (64 + t) 0#64) = 0 ∧
    f64IsFinite (sb.tileF64Ws.getD (80 + t) 0#64) = true ∧
    ((K - k1 : Nat) : Rat) * mu ≤ f64ValRat (sb.tileF64Ws.getD (80 + t) 0#64) ∧
    f64ValRat (sb.tileF64Ws.getD (96 + t) 0#64) = 0 ∧
    (l0c1HasCompDist flags = true → ∀ c < nComps,
      f64IsFinite (sb.tileClGWs.getD (t * P.p + c) 0#64) = true ∧
      f64ValRat (sb.tileClGWs.getD (t * P.p + c) 0#64) = 0) ∧
    (sb0.tileU64Ws.getD (16 + t) 0#64 ≠ 0#64 → ∀ g : Fin 64,
      (sb.tileMpCntWs.getD (t * 64 + g.val) 0#64).toNat = 0)

private theorem tilePrepLoopInv_to_post {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K cnt : Nat} {compId : Fin P.p → Nat} {nCoeffHi : BitVec 64} {sb0 sb : L0C1Bufs}
    (hEqTh : sb.tileThetaWs = sb0.tileThetaWs) (hEqU : sb.tileU64Ws = sb0.tileU64Ws)
    (h : TilePrepLoopInv P flags nComps K cnt nCoeffHi sb0 sb) :
    TilePrepPost P lam0 flags nComps compId K cnt nCoeffHi sb := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := h.2.2.2.2.2 t ht
    rcases h1 with ⟨hthF, hmuF, hmu0, hk1, hdfF, hdfLe, hctF, hct0, _, hflF, hfl0,
      hchF, hchGe, hbn0, hcl, hmp⟩
    rw [← hEqTh] at hthF hdfLe
    rw [← hEqU] at hk1 hchGe hmp
    refine ⟨hthF, hmuF, hmu0, hk1, hdfF, hdfLe, hctF, hct0, hflF, hchF, hbn0,
      fun _ => 0, fun j hj => by omega,
      by rw [hfl0, rangeSum_zero_eq]; exact Rat.le_refl, ?_, ?_⟩
    · by_cases hcd : l0c1HasCompDist flags = true
      · rw [ite_eq_left hcd]
        refine ⟨by rw [rangeSum_zero_eq]; grind, fun c hc => ?_⟩
        obtain ⟨hcF, hc0⟩ := hcl hcd c hc
        exact ⟨hcF, by rw [hc0]; exact Rat.le_refl, fun j hj => by omega⟩
      · rw [ite_eq_right hcd, rangeSum_zero_eq]; grind
    · intro hmm g
      have hmm' : sb.tileU64Ws.getD (16 + t) 0#64 ≠ 0#64 := by
        simpa [decodeL0C1Node, list_getD_drop_eq] using hmm
      have hcnt0 := hmp hmm' g
      exact ⟨by rw [hcnt0, finCount_lt_zero], fun hpos => by omega⟩
  · have h1 := h.2.2.2.2.2 t ht
    rcases h1.2.2.2.2.2.2.2.2.1 with ⟨tau, htf, ht0, hns, hct⟩
    rw [← hEqTh] at hns
    exact ⟨tau, htf, ht0, hns, hct⟩

/-! ## 2. Compact State-Cell Split & `l0c1_tile_prep_wp` -/

private def tilePrepStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign] ⋆
    array64 (stPtr + 168#64) [st.pCjBuf, st.pTmpBeta] ⋆
    array64 (stPtr + 200#64) [st.poolM, st.maxDepth] ⋆
    array64 (stPtr + 224#64) [st.nEvents, st.stride, st.poolLen, st.sp] ⋆
    array64 (stPtr + 264#64) [st.curPos, st.leavesChecked, st.deltaMin] ⋆
    array64 (stPtr + 296#64) [st.etaN, st.minDLo])

private abbrev tilePrepStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) st.cert.err_code ⋆
  cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st.cert.tmp_hi ⋆
  cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 136#64) st.pTileU64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
  cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ tilePrepStShield stPtr st

private theorem l0c1StMem_split_tilePrep (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = tilePrepStCells stPtr st := by
  unfold BwenL0C1StateMem BwenL0C1StateStruct.toWords BwenL0C1OutStruct.toWords
    tilePrepStCells tilePrepStShield Shield
  simp only [List.cons_append, List.nil_append]
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code, st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk,
      st.pStackAssign, st.pStackMm, st.pTileAssign]
  let a3 := [st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt]
  let a4 := [st.pCjBuf, st.pTmpBeta]
  let a5 := [st.flags, st.cardK]
  let a6 := [st.poolM, st.maxDepth]
  let a7 := [st.nComps]
  let a8 := [st.nEvents, st.stride, st.poolLen, st.sp]
  let a9 := [st.tileCnt]
  let a10 := [st.curPos, st.leavesChecked, st.deltaMin]
  let a11 := [st.nCoeffHi]
  let a12 := [st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10 ++ a11 ++
    a12) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 3 ∧ a2.length = 8 ∧ a3.length = 6 ∧ a4.length = 2 ∧
      a5.length = 2 ∧ a6.length = 2 ∧ a7.length = 1 ∧ a8.length = 4 ∧ a9.length = 1 ∧
      a10.length = 3 ∧ a11.length = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 =
      (cell64 (stPtr + 32#64) st.cert.err_code ⋆ cell64 (stPtr + 40#64) st.cert.tmp_lo ⋆
        cell64 (stPtr + 48#64) st.cert.tmp_hi) := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆
      (cell64 (stPtr + 32#64 + 8#64) st.cert.tmp_lo ⋆
        (cell64 (stPtr + 32#64 + 8#64 + 8#64) st.cert.tmp_hi ⋆ emp))) = _
    rw [sep_emp, show stPtr + 32#64 + 8#64 = stPtr + 40#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 40#64 + 8#64 = stPtr + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 8))) a3 =
      (cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
        cell64 (stPtr + 136#64) st.pTileU64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
        cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt) := by
    change (cell64 (stPtr + 120#64) st.pTileTheta ⋆
      (cell64 (stPtr + 120#64 + 8#64) st.pTileF64 ⋆
        (cell64 (stPtr + 120#64 + 8#64 + 8#64) st.pTileU64 ⋆
          (cell64 (stPtr + 120#64 + 8#64 + 8#64 + 8#64) st.pTileClG ⋆
            (cell64 (stPtr + 120#64 + 8#64 + 8#64 + 8#64 + 8#64) st.pTileMpMax ⋆
              (cell64 (stPtr + 120#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) st.pTileMpCnt ⋆
                emp)))))) = _
    rw [sep_emp,
      show stPtr + 120#64 + 8#64 = stPtr + 128#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 128#64 + 8#64 = stPtr + 136#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 136#64 + 8#64 = stPtr + 144#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 144#64 + 8#64 = stPtr + 152#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 152#64 + 8#64 = stPtr + 160#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 8 + 6 + 2))) a5 =
      (cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK) := by
    change (cell64 (stPtr + 184#64) st.flags ⋆ (cell64 (stPtr + 184#64 + 8#64) st.cardK ⋆ emp)) = _
    rw [sep_emp, show stPtr + 184#64 + 8#64 = stPtr + 192#64 by rw [BitVec.add_assoc]; rfl]
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 8 + 6 + 2 + 2 + 2))) a7 =
      cell64 (stPtr + 216#64) st.nComps := by
    change (cell64 (stPtr + 216#64) st.nComps ⋆ emp) = _; rw [sep_emp]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 8 + 6 + 2 + 2 + 2 + 1 + 4))) a9 =
      cell64 (stPtr + 256#64) st.tileCnt := by
    change (cell64 (stPtr + 256#64) st.tileCnt ⋆ emp) = _; rw [sep_emp]
  have hc11 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 3 + 8 + 6 + 2 + 2 + 2 + 1 + 4 + 1 +
    3))) a11 =
      cell64 (stPtr + 288#64) st.nCoeffHi := by
    change (cell64 (stPtr + 288#64) st.nCoeffHi ⋆ emp) = _; rw [sep_emp]
  rw [hc1, hc3, hc5, hc7, hc9, hc11]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 56#64) a2 ⋆ _ ⋆ array64 (stPtr + 168#64) a4 ⋆ _ ⋆
    array64 (stPtr + 200#64) a6 ⋆ _ ⋆ array64 (stPtr + 224#64) a8 ⋆ _ ⋆
    array64 (stPtr + 264#64) a10 ⋆ _ ⋆ array64 (stPtr + 296#64) a12) = _
  ac_rfl

private theorem l0c1StMem_join_tilePrep (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
      cell64 (stPtr + 120#64) st.pTileTheta ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
      cell64 (stPtr + 136#64) st.pTileU64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
      cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt ⋆
      cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
      cell64 (stPtr + 216#64) st.nComps ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
      cell64 (stPtr + 288#64) st.nCoeffHi ⋆ tilePrepStShield stPtr st) =
    BwenL0C1StateMem stPtr { st with cert :=
      { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } } :=
  (l0c1StMem_split_tilePrep stPtr
    { st with cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }).symm

private c0_subexpr! tilePrepBodySub from l0c1_tile_prep_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, after_call "f64_mul_hi" 2]

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {e :
  Expr Val Cont rs}
    {m : Mem 64} (h : ∀ m', m' = m → wp Γ Q X e m') : wp Γ Q X e m :=
  h m rfl

private c0_subexpr! tilePrepPostTfSub from tilePrepBodySub at
  [to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT,
    to_group 1]

private theorem tile_prep_post_tf_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr tBV ttLo ttHi : BitVec 64} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tf1 clg mmax mcnt : List (BitVec 64)}
    {RprobSh RsbSh R : Mem 64 → Prop} {mPost : Mem 64}
    {J1 : Cont [i64]}
    (hValid : L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (ht1 : (tBV + 1).toNat = tBV.toNat + 1)
    (hclgL : clg.length = l0c1TileB * P.p)
    (hmmaxL : mmax.length = l0c1TileB * 64) (hmcntL : mcnt.length = l0c1TileB * 64)
    (hmPost : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
        cell64 (stPtr + 48#64) ttHi ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) mPost)
    (hAfterTf : ∀ (clg1 mmax1 mcnt1 : List (BitVec 64)) (m3 : Mem 64),
      clg1.length = l0c1TileB * P.p → mmax1.length = l0c1TileB * 64 →
        mcnt1.length = l0c1TileB * 64 →
      (∀ t' < tBV.toNat,
        (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
          clg1.getD (t' * P.p + c) 0#64 = clg.getD (t' * P.p + c) 0#64) ∧
        (sb0.tileU64Ws.getD (16 + t') 0#64 ≠ 0#64 → ∀ g : Fin 64,
          mcnt1.getD (t' * 64 + g.val) 0#64 = mcnt.getD (t' * 64 + g.val) 0#64)) →
      (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
        f64IsFinite (clg1.getD (tBV.toNat * P.p + c) 0#64) = true ∧
        f64ValRat (clg1.getD (tBV.toNat * P.p + c) 0#64) = 0) →
      (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 → ∀ g : Fin 64,
        (mcnt1.getD (tBV.toNat * 64 + g.val) 0#64).toNat = 0) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
        cell64 (stPtr + 48#64) ttHi ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg1 ⋆
        array64 st0.pTileMpMax mmax1 ⋆ array64 st0.pTileMpCnt mcnt1 ⋆ RsbSh ⋆ R) m3 →
      J1 (tBV + 1, ()) m3) :
    wp Γ Q X (tilePrepPostTfSub stPtr ps.p compDB st0.pTileU64 (J1, ()) tBV) mPost := by
  unfold tilePrepPostTfSub
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have htuL : sb0.tileU64Ws.length = 32 := hsbWf.2.2.2.2.2.2.2.2.2.2.1
  have hmmaxL' : mmax.length = 1024 := by rw [hmmaxL]; rfl
  have hmcntL' : mcnt.length = 1024 := by rw [hmcntL]; rfl
  sym =>
    fstep
    ftactic =>
      -- Join after `if (comp_d)` with `(clg1, mCl)`!
      have hJcl : ∀ (clg1 : List (BitVec 64)) (mCl : Mem 64),
          clg1.length = l0c1TileB * P.p →
          (∀ t' < tBV.toNat, l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
            clg1.getD (t' * P.p + c) 0#64 = clg.getD (t' * P.p + c) 0#64) →
          (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
            f64IsFinite (clg1.getD (tBV.toNat * P.p + c) 0#64) = true ∧
            f64ValRat (clg1.getD (tBV.toNat * P.p + c) 0#64) = 0) →
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
            cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
            cell64 (stPtr + 48#64) ttHi ⋆
            cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
            cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
            cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
            cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
            cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
            cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
            array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
            array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg1 ⋆
            array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) mCl →
          J () mCl := by
        intro clg1 mCl hclg1L hClgPrev hClgNow hmCl
        apply hJ () mCl
        sym =>
          fsteps_nogrp; fstep
          ftactic =>
            have hJmp : ∀ (mmax1 mcnt1 : List (BitVec 64)) (m3 : Mem 64),
                mmax1.length = l0c1TileB * 64 → mcnt1.length = l0c1TileB * 64 →
                (∀ t' < tBV.toNat,
                  sb0.tileU64Ws.getD (16 + t') 0#64 ≠ 0#64 → ∀ g : Fin 64,
                    mcnt1.getD (t' * 64 + g.val) 0#64 = mcnt.getD (t' * 64 + g.val) 0#64) →
                (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 → ∀ g : Fin 64,
                  (mcnt1.getD (tBV.toNat * 64 + g.val) 0#64).toNat = 0) →
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                  cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                  cell64 (stPtr + 48#64) ttHi ⋆
                  cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                  cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                  cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                  cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                  cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                  cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                  array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
                  array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg1 ⋆
                  array64 st0.pTileMpMax mmax1 ⋆ array64 st0.pTileMpCnt mcnt1 ⋆ RsbSh ⋆ R) m3 →
                J () m3 := by
              intro mmax1 mcnt1 m3 hmmax1L hmcnt1L hMpPrev hMpNow hm3
              apply hJ () m3; sym => fsteps_nogrp; tactic =>
                exact hAfterTf clg1 mmax1 mcnt1 m3 hclg1L hmmax1L hmcnt1L
                  (fun t' ht' => ⟨hClgPrev t' ht', hMpPrev t' ht'⟩) hClgNow hMpNow hm3
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `tu[16 + t] != 0`: zero `mmax[t*64..]` / `mcnt[t*64..]`!
                ftactic =>
                  have hSplitMax := array64_row_split_gen (base := st0.pTileMpMax)
                    hmmaxL ht16 (cBV := 64#64) rfl (by unfold l0c1TileB; omega)
                  have hSplitCnt := array64_row_split_gen (base := st0.pTileMpCnt)
                    hmcntL ht16 (cBV := 64#64) rfl (by unfold l0c1TileB; omega)
                  let maxRow0 := (mmax.drop (tBV.toNat * 64)).take 64
                  let cntRow0 := (mcnt.drop (tBV.toNat * 64)).take 64
                  have hmaxR0L : maxRow0.length = 64 := by
                    simp only [maxRow0, List.length_take, List.length_drop, hmmaxL]
                    unfold l0c1TileB at ht16; omega
                  have hcntR0L : cntRow0.length = 64 := by
                    simp only [cntRow0, List.length_take, List.length_drop, hmcntL]
                    unfold l0c1TileB at ht16; omega
                  obtain ⟨mmaxPtr, hmmaxPtr⟩ : ∃ x : BitVec 64,
                    x = st0.pTileMpMax + tBV * 64#64 * 8#64 := ⟨_, rfl⟩
                  obtain ⟨mcntPtr, hmcntPtr⟩ : ∃ x : BitVec 64,
                    x = st0.pTileMpCnt + tBV * 64#64 * 8#64 := ⟨_, rfl⟩
                  rw [← hmmaxPtr] at hSplitMax
                  rw [← hmcntPtr] at hSplitCnt
                  try rw [← (hmmaxPtr : mmaxPtr = st0.pTileMpMax + tBV * 64 * 8)]
                  try rw [← (hmcntPtr : mcntPtr = st0.pTileMpCnt + tBV * 64 * 8)]
                  refine wp_loop_inv (ts := [i64])
                    (fun (gBV, ()) mG =>
                      ∃ maxR cntR : List (BitVec 64),
                        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg,
                            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                          cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                          cell64 (stPtr + 48#64) ttHi ⋆
                          cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                            cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                          cell64 (stPtr + 136#64) st0.pTileU64 ⋆
                            cell64 (stPtr + 144#64) st0.pTileClG ⋆
                          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                            cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                          cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
                          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg1 ⋆
                          array64 mmaxPtr maxR ⋆
                          array64 mcntPtr cntR ⋆
                          Shield (array64 st0.pTileMpMax (mmax.take (tBV.toNat * 64)) ⋆
                            array64 (st0.pTileMpMax + BitVec.ofNat 64 (8 * (tBV.toNat * 64 + 64)))
                              (mmax.drop (tBV.toNat * 64 + 64)) ⋆
                            array64 st0.pTileMpCnt (mcnt.take (tBV.toNat * 64)) ⋆
                            array64 (st0.pTileMpCnt + BitVec.ofNat 64 (8 * (tBV.toNat * 64 + 64)))
                              (mcnt.drop (tBV.toNat * 64 + 64))) ⋆ RsbSh ⋆ R) mG ∧
                        maxR.length = 64 ∧ cntR.length = 64 ∧ gBV.toNat ≤ 64 ∧
                        ∀ g : Fin 64, g.val < gBV.toNat → (cntR.getD g.val 0#64).toNat = 0)
                    (fun (gBV, ()) _ => 64 - gBV.toNat)
                    (fun Jg hJg => by
                      sym => fsteps; tactic =>
                        refine ⟨maxRow0, cntRow0, ?_, hmaxR0L, hcntR0L, by omega, fun _ hg =>
                          by omega⟩
                        rw [hSplitMax, hSplitCnt] at hmCl; dsimp only [maxRow0, cntRow0]
                        unfold Shield; framecalc)
                    (fun Jg (gBV, ()) mG ⟨maxR, cntR, hmG, hmrL, hcrL, hgLe, hcntInv⟩ ihg => ?_)
                  have h64BV : ((64 : BitVec 64)).toNat = 64 := rfl
                  by_cases hgDone : 64 ≤ gBV.toNat
                  · sym => fsteps_nogrp; tactic =>
                      obtain ⟨hmL', _, hRejMax⟩ := array64_row_rejoin_gen (base := st0.pTileMpMax)
                        hmmaxL hmrL ht16 (cBV := 64#64) rfl (by unfold l0c1TileB; omega)
                      obtain ⟨hcL', hcGet', hRejCnt⟩ := array64_row_rejoin_gen (base :=
                        st0.pTileMpCnt)
                        hmcntL hcrL ht16 (cBV := 64#64) rfl (by unfold l0c1TileB; omega)
                      refine hJmp _ _ mG hmL' hcL'
                        (fun t' ht' _ g => by
                          rw [hcGet' t' (by unfold l0c1TileB at *; omega) g.val g.isLt]
                          simp [show t' ≠ tBV.toNat by omega])
                        (fun _ g => by
                          rw [hcGet' tBV.toNat ht16 g.val g.isLt]; simp only [↓reduceIte]
                          exact hcntInv g (by omega))
                        ?_
                      rw [hmmaxPtr, hmcntPtr] at hmG; rw [← hRejMax, ← hRejCnt];
                      unfold Shield at hmG; framecalc
                  · have hgLt : gBV.toNat < 64 := by omega
                    have hg1 := bv64_add1_toNat gBV (by omega)
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hg1]; omega
                      · tactic =>
                          refine ⟨maxR.set gBV.toNat ivNInfBits, cntR.set gBV.toNat 0#64,
                            by dsimp only [ivNInfBits]; framecalc, by simp [hmrL], by
                              simp [hcrL], by rw [hg1]; omega, fun g hg => ?_⟩
                          rw [hg1] at hg; rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                          by_cases hge : g.val = gBV.toNat
                          · simp [hge]
                          · simp only [hge, ↓reduceIte]; exact hcntInv g (by omega)
              · -- `tu[16 + t] == 0`: skip mp loop!
                tactic =>
                  have huEq : sb0.tileU64Ws[tBV.toNat + 16]'(by rw [htuL]; omega) =
                      sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 :=
                    getElem_eq_getD sb0.tileU64Ws 0#64 (by rw [htuL]; omega) (by omega)
                  have hmm0 : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 = 0#64 := by
                    rw [← huEq]; assumption
                  exact hJmp mmax mcnt mCl hmmaxL hmcntL
                    (fun _ _ _ _ => rfl) (fun hne => absurd hmm0 hne) hmCl
      clear hJ
      sym =>
        fsteps_nogrp
        · -- `comp_d = true`: zero `tile_cl_g[t*p..t*p+n_comps)`!
          ftactic =>
            have hcdT : l0c1HasCompDist st0.flags = true := by
              rw [← hCompD]; assumption
            have hncLeP : st0.nComps.toNat ≤ P.p := by
              have h := hValid.2.2.2.2; rw [ite_eq_left hcdT] at h; exact h.2.1
            have hSplitCl := array64_row_split_gen (base := st0.pTileClG)
              hclgL ht16 hPp (by unfold l0c1TileB l0c1MaxP at *; omega)
            let clRow0 := (clg.drop (tBV.toNat * P.p)).take P.p
            have hclR0L : clRow0.length = P.p := by
              simp only [clRow0, List.length_take, List.length_drop, hclgL]
              have h1 : tBV.toNat * P.p + P.p = (tBV.toNat + 1) * P.p := (Nat.succ_mul _ _).symm
              have h2 : (tBV.toNat + 1) * P.p ≤ l0c1TileB * P.p := Nat.mul_le_mul_right P.p ht16
              omega
            have h8eq_cl : (8#64 : BitVec 64) = 8 := rfl
            try rw [h8eq_cl]
            generalize hclPtr : st0.pTileClG + tBV * ps.p * 8 = clPtr
            have hclPtr' : st0.pTileClG + tBV * ps.p * 8#64 = clPtr := hclPtr
            rw [hclPtr'] at hSplitCl
            refine wp_loop_inv (ts := [i64])
              (fun (cBV, ()) mC =>
                ∃ clR : List (BitVec 64),
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                    cell64 (stPtr + 48#64) ttHi ⋆
                    cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
                    array64 st0.pTileU64 sb0.tileU64Ws ⋆
                    array64 clPtr clR ⋆
                    Shield (array64 st0.pTileClG (clg.take (tBV.toNat * P.p)) ⋆
                      array64 (st0.pTileClG + BitVec.ofNat 64 (8 * (tBV.toNat * P.p + P.p)))
                        (clg.drop (tBV.toNat * P.p + P.p))) ⋆
                    array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) mC ∧
                  clR.length = P.p ∧ cBV.toNat ≤ st0.nComps.toNat ∧
                  ∀ c < cBV.toNat, clR.getD c 0#64 = 0#64)
              (fun (cBV, ()) _ => st0.nComps.toNat - cBV.toNat)
              (fun Jc hJc => by
                sym => fsteps; tactic =>
                  refine ⟨clRow0, ?_, hclR0L, by rw [h0BV]; omega, fun _ hc =>
                    by rw [h0BV] at hc; omega⟩
                  rw [hSplitCl] at hmPost; dsimp only [clRow0]
                  unfold Shield; framecalc)
              (fun Jc (cBV, ()) mC ⟨clR, hmC, hclRL, hcLe, hclInv⟩ ihc => ?_)
            by_cases hcDone : st0.nComps.toNat ≤ cBV.toNat
            · sym => fsteps_nogrp; tactic =>
                obtain ⟨hclL', hclGet', hRejCl⟩ := array64_row_rejoin_gen (base := st0.pTileClG)
                  hclgL hclRL ht16 hPp (by unfold l0c1TileB l0c1MaxP at *; omega)
                refine hJcl _ mC hclL'
                  (fun t' ht' _ c hc => by
                    rw [hclGet' t' (by unfold l0c1TileB at *; omega) c (by omega)]
                    simp [show t' ≠ tBV.toNat by omega])
                  (fun _ c hc => by
                    rw [hclGet' tBV.toNat ht16 c (by omega)]; simp only [↓reduceIte]
                    rw [hclInv c (by omega)]; exact ⟨f64IsFinite_zero, f64ValRat_zero⟩)
                  ?_
                rw [← hRejCl, hclPtr']; unfold Shield at hmC; framecalc
            · have hcLt : cBV.toNat < st0.nComps.toNat := by omega
              have hc1 := bv64_add1_toNat cBV (by omega)
              sym =>
                fsteps_nogrp
                · tactic => rw [hc1]; omega
                · tactic =>
                    refine ⟨clR.set cBV.toNat 0#64, by framecalc, by simp [hclRL],
                      by rw [hc1]; omega, fun c hc => ?_⟩
                    rw [hc1] at hc; rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                    by_cases hce : c = cBV.toNat
                    · simp [hce]
                    · simp only [hce, ↓reduceIte]; exact hclInv c (by omega)
        · -- `comp_d = false`: skip cluster loop
          tactic =>
            have hcdF : l0c1HasCompDist st0.flags = false := by
              rw [← hCompD]; assumption
            refine hJcl clg _ hclgL (fun _ _ h => by rw [hcdF] at h; cases h)
              (fun h => by rw [hcdF] at h; cases h) hmPost


private theorem tile_prep_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    {probPtr stPtr tBV ttLo ttHi ytLo tauHi halfTt dualFit ctHi : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tf clg mmax mcnt : List (BitVec 64)}
    {R RprobSh RsbSh : Mem 64 → Prop} {m2 : Mem 64}
    {J1 : Cont [i64]}
    (hValid : L0C1ValidProb P lam0 st0.flags st0.nComps.toNat compId)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hKLe : st0.cardK.toNat ≤ P.p)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (htLt : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB)
    (ht1 : (tBV + 1).toNat = tBV.toNat + 1)
    (htfL : tf.length = 128) (hclgL : clg.length = l0c1TileB * P.p)
    (hmmaxL : mmax.length = l0c1TileB * 64) (hmcntL : mcnt.length = l0c1TileB * 64)
    (hmuF : f64IsFinite (tf.getD tBV.toNat 0#64) = true)
    (hmuNN : 0 ≤ f64ValRat (tf.getD tBV.toNat 0#64))
    (hk1LeK : (sb0.tileU64Ws.getD tBV.toNat 0#64).toNat ≤ st0.cardK.toNat)
    (hthFinAll : ∀ i : Fin P.n, f64IsFinite (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64) =
      true)
    (hytLe : f64ValRat ytLo ≤ dot P.y (fun i : Fin P.n =>
      f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)))
    (httGe : normSq (fun i : Fin P.n => f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n +
      i.val) 0#64)) ≤ f64ValRat ttHi)
    (hTauHi : f64IsFinite tauHi = true → f64IsFinite ttHi = true ∧ 0 ≤ f64ValRat ttHi ∧
      0 ≤ f64ValRat tauHi ∧ f64ValRat ttHi ≤ ratSq (f64ValRat tauHi))
    (hHalfTt : f64IsFinite halfTt = true → f64IsFinite 0x3FE0000000000000#64 = true ∧
      f64IsFinite ttHi = true ∧ f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤ f64ValRat halfTt)
    (hDualFit : f64IsFinite dualFit = true → f64IsFinite ytLo = true ∧ f64IsFinite halfTt = true ∧
      f64ValRat dualFit ≤ f64ValRat ytLo - f64ValRat halfTt)
    (hCtHi : f64IsFinite ctHi = true → f64IsFinite st0.nCoeffHi = true ∧ f64IsFinite tauHi = true ∧
      f64ValRat st0.nCoeffHi * f64ValRat tauHi ≤ f64ValRat ctHi)
    (hmuKeep : ∀ t < l0c1TileB,
      tf.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
      tf.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64)
    (hPrepInv : TilePrepLoopInv P st0.flags st0.nComps.toNat st0.cardK.toNat tBV.toNat st0.nCoeffHi
      sb0
      { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt })
    (hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
      cell64 (stPtr + 48#64) ttHi ⋆
      cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
      cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
      cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
      array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m2)
    (hErrFalse : ∀ (tlo' thi' : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) 5#64 ⋆ cell64 (stPtr + 40#64) tlo' ⋆ cell64 (stPtr + 48#64) thi' ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (ih1 : ∀ (ys : BitVec 64 × PUnit) (m' : Mem 64),
      st0.tileCnt.toNat - ys.1.toNat < st0.tileCnt.toNat - tBV.toNat →
      (∃ (tlo' thi' : BitVec 64) (tf' clg' mmax' mcnt' : List (BitVec 64)),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
          cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo' ⋆
          cell64 (stPtr + 48#64) thi' ⋆
          cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
          cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
          cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
          cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
          cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
          array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
          array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg' ⋆
          array64 st0.pTileMpMax mmax' ⋆ array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' ∧
        ys.1.toNat ≤ st0.tileCnt.toNat ∧
        TilePrepLoopInv P st0.flags st0.nComps.toNat st0.cardK.toNat ys.1.toNat st0.nCoeffHi sb0
          { sb0 with tileF64Ws := tf', tileClGWs := clg', tileMpMaxWs := mmax', tileMpCntWs :=
            mcnt' }) →
      J1 ys m') :
    wp Γ Q X (tilePrepBodySub stPtr ps.p st0.cardK compDB st0.pTileF64 st0.pTileU64
      (J1, ()) tBV (tf.getD tBV.toNat 0#64) (sb0.tileU64Ws.getD tBV.toNat 0#64) dualFit ctHi) m2 :=
        by
  unfold tilePrepBodySub
  have ht16' : tBV.toNat < 16 := ht16
  have htuL : sb0.tileU64Ws.length = 32 := hsbWf.2.2.2.2.2.2.2.2.2.2.1
  have hmmaxL' : mmax.length = 1024 := by rw [hmmaxL]; rfl
  have hmcntL' : mcnt.length = 1024 := by rw [hmcntL]; rfl
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      -- Join `r_mu_hi` from `(K > k1 && mu > 0.0) ? f64_mul_hi((f64)(K - k1), mu) : 0.0`!
      have hJrmu : ∀ rMuHi : BitVec 64,
          (f64IsFinite rMuHi = true →
            ((st0.cardK.toNat - (sb0.tileU64Ws.getD tBV.toNat 0#64).toNat : Nat) : Rat) *
              f64ValRat (tf.getD tBV.toNat 0#64) ≤ f64ValRat rMuHi) →
          J (rMuHi, ()) m2 := by
        intro rMuHi hRmuBd
        apply hJ (rMuHi, ()) m2
        sym => fsteps_nogrp; fstep; ftactic =>
          have hJerr2 : J () m2 := by
            apply hJ () m2; sym => fsteps_nogrp; tactic =>
              exact hErrFalse ttLo ttHi _ (by framecalc)
          clear hJ
          sym => fsteps_nogrp; ftactic =>
            have hdfF : f64IsFinite dualFit = true :=
              (f64IsFinite_iff_expMask dualFit).mpr (by assumption)
            have hctF : f64IsFinite ctHi = true :=
              (f64IsFinite_iff_expMask ctHi).mpr (by assumption)
            have hrmuF : f64IsFinite rMuHi = true :=
              (f64IsFinite_iff_expMask rMuHi).mpr (by assumption)
            obtain ⟨_, hHalfF, hDualLe⟩ := hDualFit hdfF
            obtain ⟨_, _, hHalfLe⟩ := hHalfTt hHalfF
            obtain ⟨_, htauF, hCtLe⟩ := hCtHi hctF
            obtain ⟨_, _, htauNN, htauSq⟩ := hTauHi htauF
            have h05 : f64ValRat 0x3FE0000000000000#64 = (1 / 2 : Rat) := f64ValRat_half
            change f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi ≤ f64ValRat halfTt at hHalfLe
            rw [h05] at hHalfLe
            have hctNN : 0 ≤ f64ValRat ctHi :=
              Rat.le_trans (Rat.mul_nonneg (csConsts_nCoeff_nonneg hCs) htauNN) hCtLe
            let tf1 := (((tf.set (32 + tBV.toNat) dualFit).set (48 + tBV.toNat) ctHi).set
              (64 + tBV.toNat) 0#64).set (80 + tBV.toNat) rMuHi |>.set (96 + tBV.toNat) 0#64
            have htf1L : tf1.length = 128 := by simp [tf1, htfL]
            -- Next: optional `if (comp_d)` zeroing `tile_cl_g[t*p..t*p+n_comps)` +
            -- optional `if (mm != 0)` zeroing `tile_mp_cnt[t*64..t*64+64)`!
            -- We handle both loops via two clean `wp_loop_inv` joins!
            have hAfterTf :
                ∀ (clg1 mmax1 mcnt1 : List (BitVec 64)) (m3 : Mem 64),
                  clg1.length = l0c1TileB * P.p →
                  mmax1.length = l0c1TileB * 64 → mcnt1.length = l0c1TileB * 64 →
                  (∀ t' < tBV.toNat,
                    (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
                      clg1.getD (t' * P.p + c) 0#64 = clg.getD (t' * P.p + c) 0#64) ∧
                    (sb0.tileU64Ws.getD (16 + t') 0#64 ≠ 0#64 → ∀ g : Fin 64,
                      mcnt1.getD (t' * 64 + g.val) 0#64 = mcnt.getD (t' * 64 + g.val) 0#64)) →
                  (l0c1HasCompDist st0.flags = true → ∀ c < st0.nComps.toNat,
                    f64IsFinite (clg1.getD (tBV.toNat * P.p + c) 0#64) = true ∧
                    f64ValRat (clg1.getD (tBV.toNat * P.p + c) 0#64) = 0) →
                  (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 → ∀ g : Fin 64,
                    (mcnt1.getD (tBV.toNat * 64 + g.val) 0#64).toNat = 0) →
                  (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                    cell64 (stPtr + 48#64) ttHi ⋆
                    cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
                    array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg1 ⋆
                    array64 st0.pTileMpMax mmax1 ⋆ array64 st0.pTileMpCnt mcnt1 ⋆ RsbSh ⋆ R) m3 →
                  J1 (tBV + 1, ()) m3 := by
              intro clg1 mmax1 mcnt1 m3 hclg1L hmmax1L hmcnt1L hPrevKeep hClgNow hMpNow hm3
              apply ih1 (tBV + 1, ()) m3 (by dsimp only; rw [ht1]; omega)
              refine ⟨ttLo, ttHi, tf1, clg1, mmax1, mcnt1, hm3, by dsimp only; rw [ht1]; omega,
                htf1L, hclg1L, hmmax1L, hmcnt1L, ?_, ?_⟩
              · intro t' ht'
                have hget : ∀ idx : Nat, idx < 32 → tf1.getD idx 0#64 = tf.getD idx 0#64 := by
                  intro idx hidx; dsimp only [tf1]
                  repeat rw [list_set_getD_eq _ _ _ _ _ (by
                    simp [htfL]; unfold l0c1TileB at *;
                    omega)]
                  have h1 : idx ≠ 96 + tBV.toNat := by omega
                  have h2 : idx ≠ 80 + tBV.toNat := by omega
                  have h3 : idx ≠ 64 + tBV.toNat := by omega
                  have h4 : idx ≠ 48 + tBV.toNat := by omega
                  have h5 : idx ≠ 32 + tBV.toNat := by omega
                  simp [h1, h2, h3, h4, h5]
                exact ⟨(hget t' (by unfold l0c1TileB at *; omega)).trans (hmuKeep t' ht').1,
                  (hget (16 + t') (by unfold l0c1TileB at *; omega)).trans (hmuKeep t' ht').2⟩
              · intro t' ht'; rw [ht1] at ht'
                have ht'16 : t' < 16 := by omega
                have hget : ∀ off : Nat, off ∈ [0, 32, 48, 64, 80, 96] →
                    tf1.getD (off + t') 0#64 =
                      if t' = tBV.toNat then
                        if off = 32 then dualFit else if off = 48 then ctHi
                        else if off = 64 then 0#64 else if off = 80 then rMuHi
                        else if off = 96 then 0#64 else tf.getD (off + t') 0#64
                      else tf.getD (off + t') 0#64 := by
                  intro off hoff; dsimp only [tf1]
                  repeat rw [list_set_getD_eq _ _ _ _ _ (by
                    simp [htfL]; unfold l0c1TileB at *;
                    omega)]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
                  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (by_cases hte : t' = tBV.toNat
                     · simp [hte]
                     · simp only [hte, ↓reduceIte]
                       repeat (split; · omega)
                       rfl)
                by_cases hte : t' = tBV.toNat
                · subst hte
                  have g0 := hget 0 (by simp); have g32 := hget 32 (by simp)
                  have g48 := hget 48 (by simp); have g64 := hget 64 (by simp)
                  have g80 := hget 80 (by simp); have g96 := hget 96 (by simp)
                  simp only [↓reduceIte, Nat.zero_add] at g0 g32 g48 g64 g80 g96
                  rw [g0, g32, g48, g64, g80, g96]
                  exact ⟨hthFinAll, hmuF, hmuNN, hk1LeK, hdfF, by grind,
                    hctF, hctNN, ⟨tauHi, htauF, htauNN, Rat.le_trans httGe htauSq, hCtLe⟩,
                    f64IsFinite_zero, f64ValRat_zero, hrmuF, hRmuBd hrmuF, f64ValRat_zero,
                    hClgNow, hMpNow⟩
                · have hOld := hPrepInv.2.2.2.2.2 t' (by omega)
                  have g0 := hget 0 (by simp); have g32 := hget 32 (by simp)
                  have g48 := hget 48 (by simp); have g64 := hget 64 (by simp)
                  have g80 := hget 80 (by simp); have g96 := hget 96 (by simp)
                  simp only [hte, ↓reduceIte, Nat.zero_add] at g0 g32 g48 g64 g80 g96
                  rw [g0, g32, g48, g64, g80, g96]
                  have hpk := hPrevKeep t' (by omega)
                  refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1,
                    hOld.2.2.2.2.2.1, hOld.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.1,
                    hOld.2.2.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.2.2.1,
                    hOld.2.2.2.2.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.2.2.2.2.1,
                    hOld.2.2.2.2.2.2.2.2.2.2.2.2.1, hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    fun hcd c hc => by
                      rw [hpk.1 hcd c hc]; exact hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcd c hc,
                    fun hmm g => by
                      rw [hpk.2 hmm g]; exact hOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hmm g⟩
            -- Step through the 5 stores to `tf` + `if (comp_d)` loop + `if (mm != 0)` loop!
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_with_mem fun mPost hmPost => ?_
                have hmPost' : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                  ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                    cell64 (stPtr + 48#64) ttHi ⋆
                    cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf1 ⋆
                    array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
                    array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆
                      R) mPost := by
                  rw [hmPost]; dsimp only [tf1]; framecalc
                fsplit_wp (tile_prep_post_tf_wp hValid hsbWf hPp hpM hp16k hCompD ht16 ht16' ht1
                  hclgL hmmaxL hmcntL hmPost' hAfterTf)
      clear hJ
      sym =>
        fsteps_nogrp
        · fcall hMulHi; rename_i rMu hRMu
          fsteps_nogrp
          tactic =>
            intro hrmuF
            have h1 := (hRMu hrmuF).2.2
            have hkExact := uitofp64_exact_lt_2_53
              (st0.cardK.toNat - (sb0.tileU64Ws.getD tBV.toNat 0#64).toNat) (by omega)
            unfold f64OfInt at hkExact
            rwa [hkExact.2] at h1
        · tactic =>
            intro _
            have hmu0 : f64ValRat (tf.getD tBV.toNat 0#64) = 0 := by
              have hnotGt : fcmpLeaf .gt .d (tf.getD tBV.toNat 0#64) 0#64 = false := by assumption
              by_cases hz : f64ValRat (tf.getD tBV.toNat 0#64) = 0
              · exact hz
              · exfalso; have hpos : 0 < f64ValRat (tf.getD tBV.toNat 0#64) := by grind
                have := (fcmpLeaf_gt_zero_iff hmuF).mpr hpos; rw [this] at hnotGt; cases hnotGt
            have h0R : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            rw [hmu0, h0R]; grind
        · tactic =>
            intro _
            have hkEq : st0.cardK.toNat - (sb0.tileU64Ws.getD tBV.toNat 0#64).toNat = 0 := by omega
            have h0R : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
            rw [hkEq, h0R]; grind


public section

theorem l0c1_tile_prep_wp (Γ : Env)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, l0c1TilePrepSpec xs m Q X →
      Func.wp Γ l0c1_tile_prep_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, compId, st0, sb0, R, hm, hVal, hValid, hsbWf, hTileLe, hKLe, hCs, hQ⟩
  unfold Func.wp l0c1_tile_prep_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hyL := hVal.hyL
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hb16 : st0.tileCnt.toNat ≤ 16 := by unfold l0c1TileB at hTileLe; exact hTileLe
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC tlo thi : BitVec 64) (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr ps.toWords ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
        cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
        cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
        cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
        array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } ⋆
            R) m' := by
    intro errC tlo thi tf clg mmax mcnt m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem L0C1StateMem
    rw [← l0c1StMem_join_tilePrep stPtr st0 errC tlo thi]
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (tf clg mmax mcnt : List (BitVec 64)),
      tf.length = 128 → clg.length = l0c1TileB * P.p →
      mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt } :=
          by
    intro tf clg mmax mcnt h1 h2 h3 h4
    exact ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
      hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1,
      h1, hsbWf.2.2.2.2.2.2.2.2.2.2.1, h2, h3, h4,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hmU : (array64 probPtr ps.toWords ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      tilePrepStCells stPtr st0 ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem L0C1StateMem at hm
    rw [l0c1StMem_split_tilePrep] at hm
    dsimp only [RprobSh, RsbSh]; unfold Shield; exact sep_cast hm (by ac_rfl)
  clear hm
  unfold BwenL0C1ProbStruct.toWords tilePrepStCells at hmU
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (tBV, ()) mT =>
          ∃ (tlo thi : BitVec 64) (tf clg mmax mcnt : List (BitVec 64)),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
              cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
              cell64 (stPtr + 48#64) thi ⋆
              cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
              cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
              cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
              array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
              array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) mT ∧
            tBV.toNat ≤ st0.tileCnt.toNat ∧
            TilePrepLoopInv P st0.flags st0.nComps.toNat st0.cardK.toNat tBV.toNat st0.nCoeffHi sb0
              { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs :=
                mcnt })
        (fun (tBV, ()) _ => st0.tileCnt.toNat - tBV.toNat)
        (fun J1 hJ1 => by
          sym => fsteps; tactic =>
            exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, sb0.tileF64Ws, sb0.tileClGWs,
              sb0.tileMpMaxWs, sb0.tileMpCntWs, sep_cast hmU (by ac_rfl), by omega,
              hsbWf.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
              hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              fun _ _ => ⟨rfl, rfl⟩, fun _ ht => by omega⟩)
        (fun J1 (tBV, ()) mT ⟨tlo, thi, tf, clg, mmax, mcnt, hmT, htLe, hPrepInv⟩ ih1 => ?_)
      have htfL : tf.length = 128 := hPrepInv.1
      have hclgL : clg.length = l0c1TileB * P.p := hPrepInv.2.1
      have hmmaxL : mmax.length = l0c1TileB * 64 := hPrepInv.2.2.1
      have hmcntL : mcnt.length = l0c1TileB * 64 := hPrepInv.2.2.2.1
      have htuL : sb0.tileU64Ws.length = 32 := by rw [hsbWf.2.2.2.2.2.2.2.2.2.2.1]
      have hmmaxL' : mmax.length = 1024 := by rw [hmmaxL]; rfl
      have hmcntL' : mcnt.length = 1024 := by rw [hmcntL]; rfl
      have hmuKeep : ∀ t < l0c1TileB,
          tf.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
          tf.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 := hPrepInv.2.2.2.2.1
      have hErrFalse : ∀ (tlo' thi' : BitVec 64) (m' : Mem 64),
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
            cell64 (stPtr + 32#64) 5#64 ⋆ cell64 (stPtr + 40#64) tlo' ⋆
              cell64 (stPtr + 48#64) thi' ⋆
            cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
            cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
            cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
            cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
            cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
            cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
            array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
            array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
            array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
          Q (false, ()) m' := by
        intro tlo' thi' m' hm'
        exact hQ false
          { st0 with cert := { st0.cert with err_code := 5#64, tmp_lo := tlo', tmp_hi := thi' } }
          { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt }
          m' hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun t ht => hmuKeep t (by unfold l0c1TileB at *; omega))
          (hMkWf tf clg mmax mcnt htfL hclgL hmmaxL hmcntL)
          (hPack 5#64 tlo' thi' tf clg mmax mcnt m' hm') (fun h => nomatch h)
      by_cases htDone : st0.tileCnt.toNat ≤ tBV.toNat
      · -- Exit loop (`t == b_cnt`): return `true`!
        have htEq : tBV.toNat = st0.tileCnt.toNat := by omega
        sym => fsteps_nogrp; tactic =>
          refine hQ true
            { st0 with cert := { st0.cert with tmp_lo := tlo, tmp_hi := thi } }
            { sb0 with tileF64Ws := tf, tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt }
            mT hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun t ht => hmuKeep t (by unfold l0c1TileB at *; omega))
            (hMkWf tf clg mmax mcnt htfL hclgL hmmaxL hmcntL)
            (hPack st0.cert.err_code tlo thi tf clg mmax mcnt mT hmT) fun _ => ?_
          rw [htEq] at hPrepInv
          exact tilePrepLoopInv_to_post (sb0 := sb0) rfl rfl hPrepInv
      · -- Body (`t < b_cnt`)
        have htLt : tBV.toNat < st0.tileCnt.toNat := by omega
        have ht16 : tBV.toNat < l0c1TileB := by omega
        have ht16' : tBV.toNat < 16 := ht16
        have ht1 := bv64_add1_toNat tBV (by unfold l0c1TileB at *; omega)
        have hthRowSplit := array64_row_split_gen (base := st0.pTileTheta)
          hsbWf.2.2.2.2.2.2.2.2.1 ht16 hPn (by unfold l0c1TileB bwenMaxDim at *; omega)
        let thRow := (sb0.tileThetaWs.drop (tBV.toNat * P.n)).take P.n
        have hthRowL : thRow.length = P.n := by
          simp only [thRow, List.length_take, List.length_drop, hsbWf.2.2.2.2.2.2.2.2.1]
          have h1 : tBV.toNat * P.n + P.n = (tBV.toNat + 1) * P.n := (Nat.succ_mul _ _).symm
          have h2 : (tBV.toNat + 1) * P.n ≤ l0c1TileB * P.n := Nat.mul_le_mul_right P.n ht16
          omega
        have htLt128 : tBV.toNat < tf.length := by omega
        have htLt32 : tBV.toNat < sb0.tileU64Ws.length := by omega
        sym => fsteps_nogrp; fstep; ftactic =>
          have hJerr : J () mT := by
            apply hJ () mT; sym => fsteps_nogrp; tactic => exact hErrFalse tlo thi _ (by framecalc)
          clear hJ
          sym => fsteps_nogrp; ftactic =>
            have hmuF : f64IsFinite (tf.getD tBV.toNat 0#64) = true := by
              rw [← getElem_eq_getD tf 0#64 htLt128 rfl]
              exact (f64IsFinite_iff_expMask _).mpr (by assumption)
            have hmuNN : 0 ≤ f64ValRat (tf.getD tBV.toNat 0#64) := by
              rw [← getElem_eq_getD tf 0#64 htLt128 rfl] at hmuF ⊢
              exact (fcmpLeaf_ge_zero_iff hmuF).mp (by assumption)
            have hk1LeK : (sb0.tileU64Ws.getD tBV.toNat 0#64).toNat ≤ st0.cardK.toNat := by
              rw [← getElem_eq_getD sb0.tileU64Ws 0#64 htLt32 rfl]
              omega
            let Rmid : Mem 64 → Prop :=
              Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
              cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
              cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
              cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
              cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
              cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
              array64 st0.pTileF64 tf ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
              array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
              array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R)
            let Rcall : Mem 64 → Prop :=
              array64 ps.pY pb.yWs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆ Rmid
            have hyL : pb.yWs.length = ps.n.toNat := by rw [hVal.hyL, hPn]
            have hmTCall : (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ Rcall) mT :=
              by
              dsimp only [Rcall, Rmid]; unfold Shield; exact sep_cast hmT (by ac_rfl)
            have hRcallY : ∀ mR, Rcall mR → ∃ Ry, (array64 ps.pY pb.yWs ⋆ Ry) mR := fun _ hmR => by
              dsimp only [Rcall] at hmR
              exact ⟨array64 st0.pTileTheta sb0.tileThetaWs ⋆ Rmid, sep_cast hmR (by ac_rfl)⟩
            have hRcallTh : ∀ mR, Rcall mR →
                ∃ Rt, (array64 (st0.pTileTheta + tBV * ps.n * 8#64) thRow ⋆ Rt) mR := by
              intro mR hmR; dsimp only [Rcall] at hmR; rw [hthRowSplit] at hmR; dsimp only [thRow]
              exact ⟨array64 ps.pY pb.yWs ⋆
                (array64 st0.pTileTheta (sb0.tileThetaWs.take (tBV.toNat * P.n)) ⋆
                 array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (tBV.toNat * P.n + P.n)))
                   (sb0.tileThetaWs.drop (tBV.toNat * P.n + P.n))) ⋆ Rmid,
                sep_cast hmR (by ac_rfl)⟩
            -- Call `iv_dot_f64(prob->y, th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)`
            refine head_wp_call
              (vs := (ps.pY, st0.pTileTheta + tBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64,
                ())) rfl
              (hDot (ps.pY, st0.pTileTheta + tBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64,
                ()) mT _ X
                ⟨pb.yWs, thRow, tlo, thi, Rcall, hmTCall,
                  fun mR hmR => ⟨hRcallY mR hmR, hRcallTh mR hmR⟩,
                  by omega, by omega, by unfold bwenMaxDim at hnM; omega,
                  fun ok1 ytLo ytHi m1 hm1 hok1 => ?_⟩)
            have hm1U : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
              ps.pLamNeg,
                  ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ytLo ⋆
                cell64 (stPtr + 48#64) ytHi ⋆
                cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
                array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
                array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m1 := by
              dsimp only [Rcall, Rmid] at hm1; unfold Shield at hm1; exact sep_cast hm1 (by ac_rfl)
            cases ok1
            · sym => fsteps; tactic => exact hErrFalse ytLo ytHi _ (by framecalc)
            obtain ⟨hytLoF, _, hfinBoth1, hytLe, _⟩ := hok1 rfl
            -- Call `iv_norm2_sq_f64(th, n, &st->cert.tmp_lo, &st->cert.tmp_hi)`
            let Rnorm : Mem 64 → Prop :=
              array64 ps.pY pb.yWs ⋆
              (array64 st0.pTileTheta (sb0.tileThetaWs.take (tBV.toNat * P.n)) ⋆
               array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (tBV.toNat * P.n + P.n)))
                 (sb0.tileThetaWs.drop (tBV.toNat * P.n + P.n))) ⋆ Rmid
            have hm1Norm : (cell64 (stPtr + 40#64) ytLo ⋆ cell64 (stPtr + 48#64) ytHi ⋆
                array64 (st0.pTileTheta + tBV * ps.n * 8#64) thRow ⋆ Rnorm) m1 := by
              dsimp only [Rcall] at hm1; rw [hthRowSplit] at hm1; dsimp only [thRow, Rnorm]
              exact sep_cast hm1 (by ac_rfl)
            clear hm1 hm1U
            sym =>
              fsteps
              ftactic =>
                refine head_wp_call (vs := (st0.pTileTheta + tBV * ps.n * 8#64, ps.n, stPtr + 40#64,
                  stPtr + 48#64, ())) rfl
                  (hNorm (st0.pTileTheta + tBV * ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64,
                    ()) m1 _ X
                    ⟨thRow, ytLo, ytHi, Rnorm, hm1Norm,
                      by omega, by unfold bwenMaxDim at hnM; omega,
                      fun ok2 ttLo ttHi m2 hm2Raw hok2 => ?_⟩)
                have hm2 : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                  ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
                    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) ttLo ⋆
                    cell64 (stPtr + 48#64) ttHi ⋆
                    cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 128#64) st0.pTileF64 ⋆
                    cell64 (stPtr + 136#64) st0.pTileU64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
                    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
                    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
                    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ tilePrepStShield stPtr st0 ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
                    array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG clg ⋆
                    array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m2 := by
                  have h1 : (cell64 (stPtr + 40#64) ttLo ⋆ cell64 (stPtr + 48#64) ttHi ⋆
                    Rcall) m2 := by
                    dsimp only [Rnorm, thRow] at hm2Raw; dsimp only [Rcall]; rw [hthRowSplit]
                    exact sep_cast hm2Raw (by ac_rfl)
                  dsimp only [Rcall, Rmid] at h1; unfold Shield at h1; exact sep_cast h1 (by ac_rfl)
                clear hm2Raw hm1Norm hmTCall
                cases ok2
                · sym => fsteps; tactic => exact hErrFalse ttLo ttHi _ (by framecalc)
                obtain ⟨_, httHiF, _, hthFin2, _, httGe⟩ := hok2 rfl
                have hthFinAll : ∀ i : Fin P.n,
                    f64IsFinite (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64) = true := by
                  intro i
                  have h := hthFin2 ⟨i.val, by omega⟩
                  dsimp only [thRow] at h; rw [col_take_getD i.isLt] at h; exact h
                have hDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (pb.yWs.getD i.val 0#64))
                    (fun i : Fin ps.n.toNat => f64ValRat (thRow.getD i.val 0#64)) =
                    dot P.y (fun i : Fin P.n =>
                      f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) := by
                  unfold dot
                  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                      finSum (fun i : Fin n' =>
                        f64ValRat (pb.yWs.getD i.val 0#64) * f64ValRat (thRow.getD i.val 0#64)) =
                      finSum (fun i : Fin P.n => P.y i *
                        f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) := by
                    intro n' hnE; subst hnE
                    refine finSum_congr fun i => ?_
                    rw [(hVal.hyFin i).2]; dsimp only [thRow]; rw [col_take_getD i.isLt]
                  exact hfn ps.n.toNat hPn
                have hNormEq : normSq (fun i : Fin ps.n.toNat =>
                  f64ValRat (thRow.getD i.val 0#64)) =
                    normSq (fun i : Fin P.n =>
                      f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) := by
                  unfold normSq
                  have hfn : ∀ (n' : Nat) (hnE : n' = P.n),
                      finSum (fun i : Fin n' => ratSq (f64ValRat (thRow.getD i.val 0#64))) =
                      finSum (fun i : Fin P.n => ratSq (f64ValRat (sb0.tileThetaWs.getD (tBV.toNat *
                        P.n + i.val) 0#64))) := by
                    intro n' hnE; subst hnE
                    refine finSum_congr fun i => ?_
                    dsimp only [thRow]; rw [col_take_getD i.isLt]
                  exact hfn ps.n.toNat hPn
                rw [hDotEq] at hytLe; rw [hNormEq] at httGe
                sym =>
                  fsteps_nogrp
                  fcall hSqrtHi; rename_i tauHi hTauHi
                  fcall hMulHi; rename_i halfTt hHalfTt
                  fcall hSubLo; rename_i dualFit hDualFit
                  fsteps_nogrp
                  fcall hMulHi; rename_i ctHi hCtHi
                  ftactic =>
                    have hCompDEq : decide ((st0.flags &&& 2#64) != 0#64) =
                      l0c1HasCompDist st0.flags := by
                      unfold l0c1HasCompDist l0c1FlagCompDist;
                      cases (st0.flags &&& 2#64 != 0#64) <;> rfl
                    rw [getElem_eq_getD tf 0#64 (by omega) rfl,
                      getElem_eq_getD sb0.tileU64Ws 0#64
                        (by rw [hsbWf.2.2.2.2.2.2.2.2.2.2.1]; omega) rfl]
                    fsplit_wp (tile_prep_tail_wp hMulHi hValid hsbWf hKLe hCs hPp hpM hp16k
                      hCompDEq htLt ht16 ht1 htfL hclgL hmmaxL hmcntL hmuF hmuNN hk1LeK
                      hthFinAll hytLe httGe hTauHi hHalfTt hDualFit hCtHi hmuKeep hPrepInv hm2
                        hErrFalse ih1)
end

#assert_std3 l0c1_tile_prep_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TilePrep
