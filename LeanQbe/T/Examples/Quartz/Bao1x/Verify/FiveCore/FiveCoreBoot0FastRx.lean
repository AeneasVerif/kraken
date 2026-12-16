/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0FastRxPartA
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Strict-CPS Pre-Decoded Fast Reflective `Boot0Steps` Executor — Soundness (`FiveCoreBoot0FastRx`)

Re-exports `FiveCoreBoot0FastRxPartA` and proves `fExecOp_sim`, `fStep_sound`, `fRun_sound`,
`fSnapCheck_sound`, and direct loop/CSR wrappers (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 4. Soundness of `fExecOp`, `fStep`, & `fRun` via `rxExecOp_sound` -/
private theorem f_bv32_add_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a + BitVec.ofNat 32 b) = BitVec.ofNat 32 ((a + b) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_mod _ _).symm
private theorem f_bv32_sub_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b) = BitVec.ofNat 32 ((a + (FUnk - b)) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have h1 : (FUnk - b + a) = a + (FUnk - b) := by omega
  have h2 : (a + (FUnk - b)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  change (2 ^ 32 - b + a) % 2 ^ 32 = ((a + (2 ^ 32 - b)) % 2 ^ 32) % 2 ^ 32
  rw [Nat.mod_eq_of_lt h2, h1]
private theorem f_bv32_mul_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a * BitVec.ofNat 32 b) = BitVec.ofNat 32 ((a * b) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_mod _ _).symm
private theorem f_bv32_and_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a &&& BitVec.ofNat 32 b) = BitVec.ofNat 32 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (a &&& b) < 2 ^ 32 := Nat.and_lt_two_pow a hb
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hlt]
private theorem f_bv32_or_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a ||| BitVec.ofNat 32 b) = BitVec.ofNat 32 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (a ||| b) < 2 ^ 32 := f_or_lt ha hb
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hlt]
private theorem f_bv32_xor_toNat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a ^^^ BitVec.ofNat 32 b) = BitVec.ofNat 32 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (a ^^^ b) < 2 ^ 32 := f_xor_lt ha hb
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hlt]
private theorem f_bv32_shl_toNat {a sh : Nat} (ha : a < FUnk) :
    (BitVec.ofNat 32 a <<< sh) = BitVec.ofNat 32 ((a <<< sh) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  exact (Nat.mod_mod _ _).symm
private theorem f_bv32_shr_toNat {a sh : Nat} (ha : a < FUnk) :
    (BitVec.ofNat 32 a >>> sh) = BitVec.ofNat 32 (a >>> sh) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a >>> sh < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlt]
private theorem f_bv32_ult_iff {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := by
  unfold BitVec.ult; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem f_bv32_extract_u8 {w bOff : Nat} (hw : w < FUnk) :
    ((BitVec.ofNat 32 w).extractLsb' (8 * bOff) 8).zeroExtend 32 =
      BitVec.ofNat 32 ((w >>> (8 * bOff)) % 256) := by
  apply BitVec.eq_of_toNat_eq
  have h256 : (w >>> (8 * bOff)) % 256 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt h256]
private theorem f_bv32_extract_u16 {w bOff : Nat} (hw : w < FUnk) :
    ((BitVec.ofNat 32 w).extractLsb' (8 * bOff) 16).zeroExtend 32 =
      BitVec.ofNat 32 ((w >>> (8 * bOff)) % 65536) := by
  apply BitVec.eq_of_toNat_eq
  have h65 : (w >>> (8 * bOff)) % 65536 < 2 ^ 32 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt h65]

private theorem fSextNat_lt (mw : MemWidth) (signed : Bool) {v : Nat} (hv : v < FUnk) :
    fSextNat mw signed v < FUnk := by
  unfold fSextNat; cases signed
  · simpa using hv
  · exact BitVec.isLt _

private theorem fSextNat_eq_rxSextVal (mw : MemWidth) (signed : Bool) {v : Nat} :
    BitVec.ofNat 32 (fSextNat mw signed v) = rxSextVal mw signed (BitVec.ofNat 32 v) := by
  unfold fSextNat; cases signed
  · simp [rxSextVal]
  · exact f_bv32_ofNat_toNat _

private theorem fValToOpt_lt {v : Nat} (hv : v < FUnk) :
    fValToOpt v = some (BitVec.ofNat 32 v) := by
  unfold fValToOpt; rw [ite_eq_left hv]

private theorem fValToOpt_unk : fValToOpt FUnk = none := rfl

private theorem fValToOpt_bool (b : Bool) :
    fValToOpt (if b then 1 else 0) = some (if b then 1#32 else 0#32) := by cases b <;> rfl

private theorem fReadSram_eq (mw : MemWidth) (signed : Bool) (addr d base : Nat) (t : FSram)
    (h1 : base ≤ addr) (h2 : addr + mw.bytes ≤ base + 4 * 4 ^ d) :
    fValToOpt (fReadSram mw signed addr d base t) =
      (match (fSramToRx d t).get d ((addr - base) / 4) with
       | none => none
       | some wbv => match mw with
         | .W8  => some ((wbv.extractLsb' (8 * ((addr - base) % 4)) 8).zeroExtend 32)
         | .W16 => some ((wbv.extractLsb' (8 * ((addr - base) % 4)) 16).zeroExtend 32)
         | .W32 => some wbv
         | .W64 => none).map (rxSextVal mw signed) ∧
    fReadSram mw signed addr d base t ≤ FUnk := by
  have hIdxLt : (addr - base) / 4 < 4 ^ d := by
    have : 1 ≤ mw.bytes := by cases mw <;> decide
    omega
  unfold fReadSram; dsimp only
  rw [fSramToRx_get d t _ hIdxLt]
  by_cases hw : t.get d ((addr - base) / 4) < FUnk
  · rw [ite_eq_left hw, fValToOpt_lt hw]
    cases mw
    · have hr : (t.get d ((addr - base) / 4) >>> (8 * ((addr - base) % 4))) % 256 < FUnk :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hs := fSextNat_lt .W8 signed hr
      rw [ite_eq_left hr, fValToOpt_lt hs, Option.map_some, f_bv32_extract_u8 hw]
      exact ⟨congrArg some (fSextNat_eq_rxSextVal .W8 signed), Nat.le_of_lt hs⟩
    · have hr : (t.get d ((addr - base) / 4) >>> (8 * ((addr - base) % 4))) % 65536 < FUnk :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hs := fSextNat_lt .W16 signed hr
      rw [ite_eq_left hr, fValToOpt_lt hs, Option.map_some, f_bv32_extract_u16 hw]
      exact ⟨congrArg some (fSextNat_eq_rxSextVal .W16 signed), Nat.le_of_lt hs⟩
    · have hs := fSextNat_lt .W32 signed hw
      rw [ite_eq_left hw, fValToOpt_lt hs, Option.map_some]
      exact ⟨congrArg some (fSextNat_eq_rxSextVal .W32 signed), Nat.le_of_lt hs⟩
    · exact ⟨rfl, Nat.le_refl _⟩
  · rw [ite_eq_right hw]; unfold fValToOpt; rw [ite_eq_right hw]; exact ⟨rfl, Nat.le_refl _⟩

private theorem fSpliceSram_eq (mw : MemWidth) (addr d base : Nat) (t : FSram) (r : FR32)
    (rs2 : Reg) (h1 : base ≤ addr) (h2 : addr + mw.bytes ≤ base + 4 * 4 ^ d) :
    fSpliceSram mw addr d base t (r.get rs2.toFin.val) ≤ FUnk ∧
    fValToOpt (fSpliceSram mw addr d base t (r.get rs2.toFin.val)) =
      (match (fSramToRx d t).get d ((addr - base) / 4), (fRegsToRx r).get rs2 with
       | some oldBv, some svBv => some (rxSpliceWord oldBv ((addr - base) % 4) mw svBv)
       | _, _ => none) := by
  have hIdxLt : (addr - base) / 4 < 4 ^ d := by
    have : 1 ≤ mw.bytes := by cases mw <;> decide
    omega
  unfold fSpliceSram; dsimp only
  rw [fSramToRx_get d t _ hIdxLt, fRegsToRx_get]
  by_cases hOS : (t.get d ((addr - base) / 4) < FUnk && r.get rs2.toFin.val < FUnk) = true
  · have ⟨ho, hs⟩ : t.get d ((addr - base) / 4) < FUnk ∧ r.get rs2.toFin.val < FUnk := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOS; exact hOS
    rw [hOS]; simp only [↓reduceIte, fValToOpt_lt ho, fValToOpt_lt hs]
    have hLt : fSpliceNat (t.get d ((addr - base) / 4)) ((addr - base) % 4) mw
        (r.get rs2.toFin.val) < FUnk := BitVec.isLt _
    refine ⟨Nat.le_of_lt hLt, ?_⟩
    rw [fValToOpt_lt hLt]; unfold fSpliceNat; rw [f_bv32_ofNat_toNat]
  · have hOSF : (t.get d ((addr - base) / 4) < FUnk && r.get rs2.toFin.val < FUnk) = false := by
      cases hc : (t.get d ((addr - base) / 4) < FUnk && r.get rs2.toFin.val < FUnk)
      · rfl
      · exact absurd hc hOS
    rw [hOSF]; simp only [Bool.false_eq_true, ↓reduceIte, fValToOpt_unk, Nat.le_refl, true_and]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hOSF
    rcases hOSF with ho | hs
    · unfold fValToOpt; rw [ite_eq_right ho]
    · unfold fValToOpt; rw [ite_eq_right hs]
      cases (if t.get d ((addr - base) / 4) < FUnk then
        some (BitVec.ofNat 32 (t.get d ((addr - base) / 4))) else none) <;> rfl

private theorem f_mask_bv32 (mw : MemWidth) {raw : Nat} (hr : raw < FUnk) :
    (if mw == .W8 then BitVec.ofNat 32 raw &&& 0xFF#32
     else if mw == .W16 then BitVec.ofNat 32 raw &&& 0xFFFF#32
     else BitVec.ofNat 32 raw) =
    BitVec.ofNat 32 (if mw == .W8 then raw % 256 else if mw == .W16 then raw % 65536 else raw) := by
  cases mw <;> apply BitVec.eq_of_toNat_eq
  · change (BitVec.ofNat 32 raw &&& 0xFF#32).toNat = (raw % 256) % 2 ^ 32
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    exact Nat.and_two_pow_sub_one_eq_mod raw 8
  · change (BitVec.ofNat 32 raw &&& 0xFFFF#32).toNat = (raw % 65536) % 2 ^ 32
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    exact Nat.and_two_pow_sub_one_eq_mod raw 16
  · rfl
  · rfl

private theorem f_loadSlow_mmio_val (fMmio : Nat → Nat → Nat → Nat) (mw : MemWidth)
    (signed : Bool) (dt addr : Nat) (hAddr : addr < FUnk) :
    let raw := fMmio dt addr mw.bits
    let v := if raw < FUnk then
        let mask := if mw == .W8 then raw % 256 else if mw == .W16 then raw % 65536 else raw
        fSextNat mw signed mask
      else FUnk
    v ≤ FUnk ∧
    (fMmioToRx fMmio dt (BitVec.ofNat 32 addr) mw.bits).map (fun x =>
      let mask := if mw == .W8 then x &&& 0xFF#32 else if mw == .W16 then x &&& 0xFFFF#32 else x
      rxSextVal mw signed mask) = fValToOpt v := by
  dsimp only; unfold fMmioToRx; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddr]
  by_cases hr : fMmio dt addr mw.bits < FUnk
  · have hMlt : (if mw == .W8 then fMmio dt addr mw.bits % 256
                 else if mw == .W16 then fMmio dt addr mw.bits % 65536
                 else fMmio dt addr mw.bits) < FUnk := by
      split
      · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      · split
        · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        · exact hr
    have hVlt : fSextNat mw signed _ < FUnk := fSextNat_lt mw signed hMlt
    simp only [hr, ↓reduceIte, Option.map_some]
    rw [fValToOpt_lt hVlt]
    refine ⟨Nat.le_of_lt hVlt, ?_⟩
    congr 1; rw [f_mask_bv32 mw hr]; exact (fSextNat_eq_rxSextVal mw signed).symm
  · simp only [hr, ↓reduceIte, Option.map_none]; exact ⟨Nat.le_refl _, rfl⟩

private theorem f_loadSlow_sram {mw : MemWidth} {signed : Bool} {rd : Reg}
    {addr nxt dt' : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hAddr : addr < FUnk)
    (hL : (if 0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000 then
             let v := fReadSram mw signed addr 6 0x611f_c000 hi
             if v == 0x2_0000_0000 then none else r.wset rd.toFin.val v fun r' =>
               some ⟨nxt, dt', r', lo, hi⟩
           else if 0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000 then
             let v := fReadSram mw signed addr 7 0x6100_0000 lo
             if v == 0x2_0000_0000 then none else r.wset rd.toFin.val v fun r' =>
               some ⟨nxt, dt', r', lo, hi⟩
           else none) = some fs') :
    ∃ v, (rxSramLoad (fSramToRx 7 lo) (fSramToRx 6 hi) (BitVec.ofNat 32 addr) mw).map
           (·.map (rxSextVal mw signed)) = some (fValToOpt v) ∧
      fs' = ⟨nxt, dt', r.set rd.toFin.val v, lo, hi⟩ := by
  have hAN : (BitVec.ofNat 32 addr).toNat = addr := Nat.mod_eq_of_lt hAddr
  by_cases hHi : (0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000) = true
  · rw [hHi] at hL; simp only [↓reduceIte] at hL
    have hHi' : 0x611f_c000 ≤ addr ∧ addr + mw.bytes ≤ 0x6120_0000 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi; exact hHi
    obtain ⟨hEqV, hLeV⟩ := fReadSram_eq mw signed addr 6 0x611f_c000 hi hHi'.1 (by omega)
    rw [f_ne_guard hLeV] at hL; simp only [Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hL
    injection hL with hEq; subst hEq
    have hNotLo : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    refine ⟨fReadSram mw signed addr 6 0x611f_c000 hi, ?_, rfl⟩
    unfold rxSramLoad; dsimp only; rw [hAN, hNotLo, hHi]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
    exact congrArg some hEqV.symm
  · have hHiF : (0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000) = false := by
      cases hc : (0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000); rfl; exact absurd hc hHi
    rw [hHiF] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
    by_cases hLo : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = true
    · rw [hLo] at hL; simp only [↓reduceIte] at hL
      have hLo' : 0x6100_0000 ≤ addr ∧ addr + mw.bytes ≤ 0x6101_0000 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo; exact hLo
      obtain ⟨hEqV, hLeV⟩ := fReadSram_eq mw signed addr 7 0x6100_0000 lo hLo'.1 (by omega)
      rw [f_ne_guard hLeV] at hL; simp only [Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hL
      injection hL with hEq; subst hEq
      refine ⟨fReadSram mw signed addr 7 0x6100_0000 lo, ?_, rfl⟩
      unfold rxSramLoad; dsimp only; rw [hAN, hLo]; simp only [↓reduceIte, Option.map_some]
      exact congrArg some hEqV.symm
    · have hLoF : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = false := by
        cases hc : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000); rfl; exact absurd hc hLo
      rw [hLoF] at hL; simp at hL

private theorem fStage1SetList_get :
    ∀ (ws : List (BitVec 32)) (acc : Tree4 (BitVec 32)) (idx i : Nat),
      idx + ws.length ≤ 1024 → i < 1024 →
      (fStage1SetList acc idx ws).get 5 i =
        if h : idx ≤ i ∧ i < idx + ws.length then ws[i - idx]'(by omega) else acc.get 5 i
  | [], acc, idx, i, _, _ => by
    unfold fStage1SetList; rw [dite_eq_right (by simp)]
  | w :: ws, acc, idx, i, hBound, hi => by
    unfold fStage1SetList; rw [fForceTree_eq]
    rw [fStage1SetList_get ws (acc.set 5 idx w) (idx + 1) i (by simp at hBound ⊢; omega) hi]
    by_cases hEq : idx = i
    · subst hEq
      have h1 : ¬(idx + 1 ≤ idx ∧ idx < idx + 1 + ws.length) := by omega
      have h2 : idx ≤ idx ∧ idx < idx + (w :: ws).length := by simp
      rw [dite_eq_right h1, dite_eq_left h2, Tree4.get_set_same]; simp
    · by_cases hIn : idx + 1 ≤ i ∧ i < idx + 1 + ws.length
      · have h2 : idx ≤ i ∧ i < idx + (w :: ws).length := by simp; omega
        rw [dite_eq_left hIn, dite_eq_left h2]
        have hSub : i - idx = (i - (idx + 1)) + 1 := by omega
        simp [hSub]
      · have h2 : ¬(idx ≤ i ∧ i < idx + (w :: ws).length) := by simp; omega
        rw [dite_eq_right hIn, dite_eq_right h2,
          Tree4.get_set_ne 5 acc idx i w (by simp at hBound; omega) hi hEq]

private theorem fStage1Tree_get (i : Nat) (hi : i < 264) :
    fStage1Tree.get 5 i =
      vexStage1Words[i]'(by rw [vexStage1_partition_and_rodata_exact.2.2.1]; exact hi) := by
  have hLen : vexStage1Words.length = 264 := vexStage1_partition_and_rodata_exact.2.2.1
  unfold fStage1Tree; dsimp only
  rw [fStage1SetList_get _ _ 256 i (by simp [hLen]) (by omega)]
  by_cases h4 : 256 ≤ i
  · rw [dite_eq_left (by simp [hLen]; omega)]; simp [show 256 + (i - 256) = i by omega]
  · rw [dite_eq_right (by omega), fStage1SetList_get _ _ 192 i (by simp [hLen]) (by omega)]
    by_cases h3 : 192 ≤ i
    · rw [dite_eq_left (by simp [hLen]; omega)]; simp [show 192 + (i - 192) = i by omega]
    · rw [dite_eq_right (by omega), fStage1SetList_get _ _ 128 i (by simp [hLen]) (by omega)]
      by_cases h2 : 128 ≤ i
      · rw [dite_eq_left (by simp [hLen]; omega)]; simp [show 128 + (i - 128) = i by omega]
      · rw [dite_eq_right (by omega), fStage1SetList_get _ _ 64 i (by simp [hLen]) (by omega)]
        by_cases h1 : 64 ≤ i
        · rw [dite_eq_left (by simp [hLen]; omega)]; simp [show 64 + (i - 64) = i by omega]
        · rw [dite_eq_right (by omega), fStage1SetList_get _ _ 0 i (by simp [hLen]) (by omega)]
          rw [dite_eq_left (by simp [hLen]; omega)]; simp

private theorem fReadRoByte_eq_rxReadRoByte (seed addr : BitVec 32) :
    fReadRoByte seed addr = rxReadRoByte seed addr := by
  unfold fReadRoByte rxReadRoByte rxReadRoByteGen; dsimp only
  split
  · rfl
  · split
    · rename_i hS1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hS1
      have hWIdx : (addr.toNat - 0x6002_0000) / 4 < 264 := by omega
      have hLen : vexStage1Words.length = 264 := vexStage1_partition_and_rodata_exact.2.2.1
      rw [fStage1Tree_get _ hWIdx,
          ← vexStage1_partition_and_rodata_exact.2.2.2.2.1 _ (by omega)]
    · rfl

private theorem fReadRo_eq_rxReadRo (seed addr : BitVec 32) (mw : MemWidth) :
    fReadRo seed addr mw = rxReadRo seed addr mw := by
  cases mw <;> simp only [fReadRo, rxReadRo, fReadRoByte_eq_rxReadRoByte] <;> rfl

private theorem f_loadSlow_sim {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {mw : MemWidth} {signed : Bool} {rd : Reg} {addr nxt pc sz dt : Nat}
    {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk) (hAddr : addr < FUnk) (hNxt : nxt = (pc + sz) % FUnk)
    (hL : fLoadSlow seed fMmio mw signed rd.toFin.val addr nxt dt (dt + 1) r lo hi = some fs') :
    let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
    let nextPc := s.pc + BitVec.ofNat 32 sz
    let addrBv := BitVec.ofNat 32 addr
    isAligned mw addrBv = true ∧
    ∃ ov, (if realUnmappedAddrB addrBv then
             if !isBioM0AddrB addrBv then
               some ((fMmioToRx fMmio dt addrBv mw.bits).map (fun v =>
                 let mask := if mw == .W8 then v &&& 0xFF#32
                             else if mw == .W16 then v &&& 0xFFFF#32 else v
                 rxSextVal mw signed mask))
             else none
           else match rxReadRo seed addrBv mw with
             | some v => some (some (rxSextVal mw signed v))
             | none => (rxSramLoad s.sramLo s.sramHi addrBv mw).map (·.map (rxSextVal mw signed)))
      = some ov ∧
    fs'.pc < FUnk ∧ BitVec.ofNat 32 fs'.pc = nextPc ∧ fs'.dt = dt + 1 ∧
    (∀ reg : Reg, fValToOpt (fs'.regs.get reg.toFin.val) = (s.regs.set rd ov).get reg) ∧
    fs'.sramLo = lo ∧ fs'.sramHi = hi := by
  have hNxtLt : nxt < FUnk := by rw [hNxt]; exact Nat.mod_lt _ (by decide)
  have hNxtBv : BitVec.ofNat 32 nxt = BitVec.ofNat 32 pc + BitVec.ofNat 32 sz := by
    apply BitVec.eq_of_toNat_eq; rw [hNxt, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hPc]; rw [Nat.add_mod_mod]
  unfold fLoadSlow at hL; dsimp only at hL
  cases hAl : isAligned mw (BitVec.ofNat 32 addr) with
  | false => rw [hAl] at hL; simp at hL
  | true =>
    rw [hAl] at hL; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hL
    cases hUnm : realUnmappedAddrB (BitVec.ofNat 32 addr) with
    | true =>
      rw [hUnm] at hL; simp only [↓reduceIte] at hL
      cases hBio : isBioM0AddrB (BitVec.ofNat 32 addr) with
      | true => rw [hBio] at hL; simp at hL
      | false =>
        rw [hBio] at hL; simp only [Bool.not_false, ↓reduceIte] at hL
        obtain ⟨hVle, hVeq⟩ := f_loadSlow_mmio_val fMmio mw signed dt addr hAddr
        rw [f_ne_guard hVle] at hL; simp only [Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hL
        injection hL with hEq; subst hEq
        refine ⟨hAl, fValToOpt _, ?_, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd _, rfl, rfl⟩
        simp only [hUnm, ↓reduceIte, hBio, Bool.not_false, Option.some.injEq]; exact hVeq
    | false =>
      rw [hUnm] at hL; simp only [Bool.false_eq_true, ↓reduceIte, fReadRo_eq_rxReadRo] at hL
      cases hRo : rxReadRo seed (BitVec.ofNat 32 addr) mw with
      | some bv =>
        rw [hRo] at hL; dsimp only at hL
        have hVlt : (rxSextVal mw signed bv).toNat < FUnk := BitVec.isLt _
        have hVne : ((rxSextVal mw signed bv).toNat == 0x2_0000_0000) = false :=
          f_ne_guard (Nat.le_of_lt hVlt)
        rw [hVne] at hL; simp only [Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hL
        injection hL with hEq; subst hEq
        refine ⟨hAl, some (rxSextVal mw signed bv), ?_, hNxtLt, hNxtBv, rfl, ?_, rfl, rfl⟩
        · simp [hUnm, hRo]
        · intro reg
          have h1 := fRegs_set_eq_rx r rd (rxSextVal mw signed bv).toNat reg
          have h2 : fValToOpt (rxSextVal mw signed bv).toNat = some (rxSextVal mw signed bv) := by
            rw [fValToOpt_lt hVlt, f_bv32_ofNat_toNat]
          rwa [h2] at h1
      | none =>
        rw [hRo] at hL; dsimp only at hL
        obtain ⟨v, hSr, hFsEq⟩ := f_loadSlow_sram (rd := rd) hAddr hL
        subst hFsEq
        refine ⟨hAl, fValToOpt v, ?_, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd v, rfl, rfl⟩
        simp only [hUnm, Bool.false_eq_true, ↓reduceIte, hRo]; exact hSr

private theorem f_sram_not_unm {addr : Nat} (h1 : 0x6100_0000 ≤ addr) (h2 : addr < 0x6120_0000) :
    realUnmappedAddrB (BitVec.ofNat 32 addr) = false := by
  have hN : (BitVec.ofNat 32 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
  unfold realUnmappedAddrB; rw [hN]; simp [h1, h2]

private theorem f_sram_not_ro (seed : BitVec 32) {addr : Nat}
    (h1 : 0x6100_0000 ≤ addr) (h2 : addr < 0x6120_0000) :
    rxReadRo seed (BitVec.ofNat 32 addr) .W32 = none := by
  have hN : (BitVec.ofNat 32 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
  have hB : rxReadRoByte seed (BitVec.ofNat 32 addr) = none := by
    unfold rxReadRoByte rxReadRoByteGen; dsimp only; rw [hN]
    have c1 : (0x6000_0000 ≤ addr && addr < 0x6000_0000 + 93296) = false := by
      rw [decide_eq_false (show ¬(addr < 0x6000_0000 + 93296) by omega), Bool.and_false]
    have c2 : (0x6002_0000 ≤ addr && addr < 0x6002_0000 + 1056) = false := by
      rw [decide_eq_false (show ¬(addr < 0x6002_0000 + 1056) by omega), Bool.and_false]
    have c3 : (0x6002_0500 ≤ addr && addr < 0x6002_0504) = false := by
      rw [decide_eq_false (show ¬(addr < 0x6002_0504) by omega), Bool.and_false]
    have c4 : (0x603d_a000 ≤ addr && addr < 0x603d_b000) = false := by
      rw [decide_eq_false (show ¬(addr < 0x603d_b000) by omega), Bool.and_false]
    rw [c1, c2, c3, c4]; rfl
  unfold rxReadRo; dsimp only; rw [hB]

private theorem f_isAligned_w32 {addr : Nat} (hLt : addr < FUnk) (hAl : addr % 4 = 0) :
    isAligned .W32 (BitVec.ofNat 32 addr) = true := by
  unfold isAligned; simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hLt, hAl]

/-- Core simulation theorem: every successful `fExecOp` simulates `rxExecOp` on `fStateToRx`! -/
private def FSimPost (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (pc sz : Nat) (op : Operation) (dt : Nat) (r : FR32) (lo hi : FSram) (fs' : FState) : Prop :=
  ∃ s', rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) = some s' ∧
    fs'.pc < FUnk ∧ s'.pc = BitVec.ofNat 32 fs'.pc ∧ s'.dt = fs'.dt ∧
    (∀ reg : Reg, fValToOpt (fs'.regs.get reg.toFin.val) = s'.regs.get reg) ∧
    (∀ i < 4 ^ 7, fValToOpt (fs'.sramLo.get 7 i) = s'.sramLo.get 7 i) ∧
    (∀ i < 4 ^ 6, fValToOpt (fs'.sramHi.get 6 i) = s'.sramHi.get 6 i)

private theorem fSim_regStep {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk) (rd : Reg) (v : Nat) (ov : Option (BitVec 32))
    (hV : fValToOpt v = ov)
    (hRx : rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) =
      some { fStateToRx ⟨pc, dt, r, lo, hi⟩ with
        pc := (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz,
        dt := dt + 1,
        regs := (fStateToRx ⟨pc, dt, r, lo, hi⟩).regs.set rd ov })
    (hF : (if v == 0x2_0000_0000 then none
      else r.wset rd.toFin.val v fun r' => some ⟨(pc + sz) % FUnk, dt + 1, r', lo, hi⟩) = some fs')
    (hVle : v ≤ FUnk) :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz =
      BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  rw [f_ne_guard hVle] at hF; simp only [Bool.false_eq_true, ↓reduceIte, fr32_wset_eq] at hF
  injection hF with hEq; subst hEq
  refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, ?_, fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
    fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
  intro reg; rw [← hV]; exact fRegs_set_eq_rx r rd v reg

private theorem fSim_brStep {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk) (imm : Int64) (cond : Prop) [Decidable cond]
    (hRx : rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) =
      some { fStateToRx ⟨pc, dt, r, lo, hi⟩ with
        pc := if cond then BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32
              else (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz,
        dt := dt + 1 })
    (hFs : fs' = ⟨if cond then (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat
                  else (pc + sz) % FUnk, dt + 1, r, lo, hi⟩) :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz =
      BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  subst hFs
  refine ⟨_, hRx, ?_, ?_, rfl, fun reg => (fRegsToRx_get r reg).symm,
    fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
  · by_cases hc : cond
    · rw [ite_eq_left hc]; exact BitVec.isLt _
    · rw [ite_eq_right hc]; exact hNxtLt
  · by_cases hc : cond
    · rw [ite_eq_left hc, ite_eq_left hc]; exact (f_bv32_ofNat_toNat _).symm
    · rw [ite_eq_right hc, ite_eq_right hc]; exact hNxtBv

private theorem fExecOp_sim_alu     {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk)
    (hTag : match op with
      | .ADDI .. | .LUI .. | .AUIPC .. | .SLTI .. | .SLTIU .. | .XORI .. | .ORI .. | .ANDI ..
      | .SLLI .. | .SRLI .. | .SRAI .. | .ADD .. | .SUB .. | .MUL .. | .MULHU .. | .SLL ..
      | .SLT .. | .SLTU .. | .XOR .. | .SRL .. | .SRA .. | .OR .. | .AND .. => True
      | _ => False)
    (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : s.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [s, fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  cases op with
  | ADDI rd rs1 off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; dsimp only at hComp
      by_cases h0 : rs1.toFin.val = 0
      · have h0b : (rs1.toFin.val == 0) = true := beq_iff_eq.mpr h0
        rw [h0b] at hComp; simp only [↓reduceIte, Option.some.injEq] at hComp; subst hComp
        unfold fExecOp at hEx; dsimp only at hEx; rw [fr32_wset_eq] at hEx; injection hEx with hEq
        subst hEq
        have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.ADDI rd rs1 (.int64 imm)) s =
            some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                          regs := s.regs.set rd (some (imm.toBitVec.setWidth 32)) } := by
          unfold rxExecOp rxExecAluI; dsimp only [s, fStateToRx]
          have hrs : rs1 = .x0 := (reg_toFin_eq_zero_iff rs1).mp h0
          subst hrs; have hG : (fRegsToRx r).get .x0 = some 0#32 := rfl
          rw [hG]; simp only [Option.map_some, BitVec.zero_add]
        refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, ?_, fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
          fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
        intro reg; have h1 := fRegs_set_eq_rx r rd (imm.toBitVec.setWidth 32).toNat reg
        have h2 : fValToOpt (imm.toBitVec.setWidth 32).toNat = some (imm.toBitVec.setWidth 32) := by
          rw [fValToOpt_lt (BitVec.isLt _), f_bv32_ofNat_toNat]
        rwa [h2] at h1
      · have h0b : (rs1.toFin.val == 0) = false := beq_false_of_ne h0
        rw [h0b] at hComp; simp only [Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hComp; subst hComp
        unfold fExecOp at hEx; dsimp only at hEx
        let a := r.get rs1.toFin.val; let iv := (imm.toBitVec.setWidth 32).toNat
        let v := if a < FUnk then (a + iv) % FUnk else FUnk
        apply fSim_regStep hPc rd v ((s.regs.get rs1).map (· + imm.toBitVec.setWidth 32)) _ rfl hEx
        · by_cases ha : a < FUnk
          · dsimp only [v]; rw [ite_eq_left ha]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
          · dsimp only [v]; rw [ite_eq_right ha]; exact Nat.le_refl _
        · dsimp only [s, fStateToRx]; rw [fRegsToRx_get]; by_cases ha : a < FUnk
          · dsimp only [v]; rw [ite_eq_left ha, fValToOpt_lt ha,
              fValToOpt_lt (Nat.mod_lt _ (by decide))]
            rw [Option.map_some, ← f_bv32_ofNat_toNat (imm.toBitVec.setWidth 32)]
            exact congrArg some (f_bv32_add_toNat ha (BitVec.isLt _)).symm
          · dsimp only [v]; rw [ite_eq_right ha]; unfold fValToOpt; rw [ite_eq_right ha]; rfl
    | _ => cases hComp
  | LUI rd off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx; rw [fr32_wset_eq] at hEx; injection hEx with hEq
      subst hEq
      refine ⟨_, rfl, hNxtLt, hNxtBv, rfl, ?_, fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
        fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
      intro reg; have h1 := fRegs_set_eq_rx r rd (imm.toBitVec.setWidth 32 <<< 12).toNat reg
      have h2 : fValToOpt (imm.toBitVec.setWidth 32 <<< 12).toNat =
        some (imm.toBitVec.setWidth 32 <<< 12) := by
        rw [fValToOpt_lt (BitVec.isLt _), f_bv32_ofNat_toNat]
      rwa [h2] at h1
    | _ => cases hComp
  | AUIPC rd off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx; rw [fr32_wset_eq] at hEx; injection hEx with hEq
      subst hEq
      refine ⟨_, rfl, hNxtLt, hNxtBv, rfl, ?_, fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
        fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
      intro reg; have h1 :=
        fRegs_set_eq_rx r rd (BitVec.ofNat 32 pc + (imm.toBitVec.setWidth 32 <<< 12)).toNat reg
      have h2 : fValToOpt (BitVec.ofNat 32 pc + (imm.toBitVec.setWidth 32 <<< 12)).toNat =
        some (BitVec.ofNat 32 pc + (imm.toBitVec.setWidth 32 <<< 12)) := by
        rw [fValToOpt_lt (BitVec.isLt _), f_bv32_ofNat_toNat]
      rwa [h2] at h1
    | _ => cases hComp
  | SLTI rd rs1 off | SLTIU rd rs1 off | XORI rd rs1 off | ORI rd rs1 off | ANDI rd rs1 off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      let a := r.get rs1.toFin.val; let iv := (imm.toBitVec.setWidth 32).toNat
      have hIvLt : iv < FUnk := BitVec.isLt _
      have hIvEq : BitVec.ofNat 32 iv = imm.toBitVec.setWidth 32 := f_bv32_ofNat_toNat _
      apply fSim_regStep hPc rd _ _ _ rfl hEx
      · by_cases ha : a < FUnk
        · rw [ite_eq_left ha]
          first
          | (split <;> decide)
          | exact Nat.le_of_lt (f_and_lt hIvLt)
          | exact Nat.le_of_lt (f_or_lt ha hIvLt)
          | exact Nat.le_of_lt (f_xor_lt ha hIvLt)
        · rw [ite_eq_right ha]; exact Nat.le_refl _
      · dsimp only [s, fStateToRx]; rw [fRegsToRx_get]
        by_cases ha : a < FUnk
        · rw [ite_eq_left ha, fValToOpt_lt ha, Option.map_some, ← hIvEq]
          dsimp only [a, iv] at ha hIvLt ⊢; try rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIvLt]
          first
          | exact fValToOpt_bool _
          | (rw [f_bv32_ult_iff ha hIvLt]; by_cases hlt : r.get rs1.toFin.val <
              (imm.toBitVec.setWidth 32).toNat <;> simp only [hlt, decide_true, decide_false,
              ↓reduceIte, Bool.false_eq_true] <;> rfl)
          | (rw [fValToOpt_lt (f_and_lt hIvLt), f_bv32_and_toNat ha hIvLt])
          | (rw [fValToOpt_lt (f_or_lt ha hIvLt), f_bv32_or_toNat ha hIvLt])
          | (rw [fValToOpt_lt (f_xor_lt ha hIvLt), f_bv32_xor_toNat ha hIvLt])
        · rw [ite_eq_right ha]; unfold fValToOpt; rw [ite_eq_right ha]; rfl
    | _ => cases hComp
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    unfold fCompileOp at hComp; dsimp only at hComp
    by_cases hSh : sh < 32
    · rw [ite_eq_left hSh] at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      let a := r.get rs1.toFin.val
      refine fSim_regStep hPc rd _ _ ?_
        (by unfold rxExecOp rxExecAluI; dsimp only; rw [ite_eq_left hSh]; rfl) hEx ?_
      · dsimp only [fStateToRx]; rw [fRegsToRx_get]; by_cases ha : a < FUnk
        · rw [ite_eq_left ha, fValToOpt_lt ha, Option.map_some]
          first
          | (rw [fValToOpt_lt (Nat.mod_lt _ (by decide)), f_bv32_shl_toNat ha]; done)
          | (have hlt : a >>> sh < FUnk := by
               rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
             rw [fValToOpt_lt hlt, f_bv32_shr_toNat ha]; done)
          | (rw [fValToOpt_lt (BitVec.isLt _), f_bv32_ofNat_toNat]; done)
        · rw [ite_eq_right ha]; unfold fValToOpt; rw [ite_eq_right ha]; rfl
      · by_cases ha : a < FUnk
        · rw [ite_eq_left ha]
          first
          | exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
          | exact Nat.le_of_lt
              (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha)
          | exact Nat.le_of_lt (BitVec.isLt _)
        · rw [ite_eq_right ha]; exact Nat.le_refl _
    · rw [ite_eq_right hSh] at hComp; cases hComp
  | ADD rd r1 r2 | SUB rd r1 r2 | MUL rd r1 r2 | MULHU rd r1 r2 | SLL rd r1 r2 | SLT rd r1 r2
  | SLTU rd r1 r2 | XOR rd r1 r2 | SRL rd r1 r2 | SRA rd r1 r2 | OR rd r1 r2 | AND rd r1 r2 =>
    unfold fCompileOp at hComp; injection hComp with hC; subst hC
    unfold fExecOp at hEx; dsimp only at hEx
    let a := r.get r1.toFin.val; let b := r.get r2.toFin.val
    apply fSim_regStep hPc rd _ _ _ rfl hEx
    · by_cases hab : (a < FUnk && b < FUnk) = true
      · rw [hab]; simp only [↓reduceIte]
        have ⟨ha, hb⟩ : a < FUnk ∧ b < FUnk := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hab; exact hab
        first
        | exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
        | exact Nat.le_of_lt (BitVec.isLt _)
        | exact Nat.le_of_lt
            (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha)
        | exact Nat.le_of_lt (f_and_lt hb)
        | exact Nat.le_of_lt (f_or_lt ha hb)
        | exact Nat.le_of_lt (f_xor_lt ha hb)
        | (split <;> decide)
      · have habF : (a < FUnk && b < FUnk) = false := by
          cases hc : (a < FUnk && b < FUnk); rfl; exact absurd hc hab
        rw [habF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
    · dsimp only [s, fStateToRx]; rw [fRegsToRx_get, fRegsToRx_get]
      by_cases hab : (a < FUnk && b < FUnk) = true
      · have ⟨ha, hb⟩ : a < FUnk ∧ b < FUnk := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hab; exact hab
        rw [hab]; simp only [↓reduceIte]; rw [fValToOpt_lt ha,
          fValToOpt_lt hb]; dsimp only [rxOptBin]
        have hbMod : (BitVec.ofNat 32 b).toNat % 32 = b % 32 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        dsimp only [a, b] at ha hb hbMod ⊢; first
        | (rw [fValToOpt_lt (Nat.mod_lt _ (by decide)), f_bv32_add_toNat ha hb]; done)
        | (rw [fValToOpt_lt (Nat.mod_lt _ (by decide)), f_bv32_sub_toNat ha hb]; done)
        | (rw [fValToOpt_lt (Nat.mod_lt _ (by decide)), f_bv32_mul_toNat ha hb]; done)
        | (rw [fValToOpt_lt (BitVec.isLt _), f_bv32_ofNat_toNat]; done)
        | (rw [fValToOpt_lt (Nat.mod_lt _ (by decide)), hbMod, f_bv32_shl_toNat ha]; done)
        | (have hlt : r.get r1.toFin.val >>> (r.get r2.toFin.val % 32) < FUnk := by
             rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
           rw [fValToOpt_lt hlt, hbMod, f_bv32_shr_toNat ha]; done)
        | (rw [fValToOpt_lt (BitVec.isLt _), hbMod, f_bv32_ofNat_toNat]; done)
        | (rw [fValToOpt_lt (f_and_lt hb), f_bv32_and_toNat ha hb]; done)
        | (rw [fValToOpt_lt (f_or_lt ha hb), f_bv32_or_toNat ha hb]; done)
        | (rw [fValToOpt_lt (f_xor_lt ha hb), f_bv32_xor_toNat ha hb]; done)
        | exact fValToOpt_bool _
        | (rw [f_bv32_ult_iff ha hb]; by_cases hlt : r.get r1.toFin.val < r.get r2.toFin.val <;>
            simp only [hlt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl)
      · have habF : (a < FUnk && b < FUnk) = false := by
          cases hc : (a < FUnk && b < FUnk); rfl; exact absurd hc hab
        rw [habF]; simp only [Bool.false_eq_true, ↓reduceIte, fValToOpt_unk]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at habF
        rcases habF with ha | hb
        · unfold fValToOpt; rw [ite_eq_right ha]; rfl
        · unfold fValToOpt; rw [ite_eq_right hb]
          cases (if a < FUnk then some (BitVec.ofNat 32 a) else none) <;> rfl
  | _ => exact False.elim hTag

private theorem fExecOp_sim_ctrl     {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk)
    (hTag : match op with
      | .JAL .. | .JALR .. | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
      | .FENCE .. | .FENCE_I | .CFLUSH_D_L1 => True
      | _ => False)
    (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : s.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [s, fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  cases op with
  | JAL rd off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; injection hComp with hC; subst hC
        have hEv' : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 :=
          beq_iff_eq.mp hEv
        unfold fExecOp at hEx; dsimp only at hEx; rw [fr32_wset_eq] at hEx; injection hEx with hEq
        subst hEq
        have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.JAL rd (.int64 imm)) s =
            some { s with pc := s.pc + imm.toBitVec.setWidth 32, dt := dt + 1,
                          regs := s.regs.set rd (some (s.pc + BitVec.ofNat 32 sz)) } := by
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only [s, fStateToRx]
          rw [ite_eq_left hEv']
        refine ⟨_, hRx, BitVec.isLt _, (f_bv32_ofNat_toNat _).symm, rfl, ?_,
          fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt =>
            (fSramToRx_get 6 hi i hlt).symm⟩
        intro reg; have h1 := fRegs_set_eq_rx r rd ((pc + sz) % FUnk) reg
        rwa [fValToOpt_lt hNxtLt, ← hNxtBv] at h1
      · rw [ite_eq_right hEv] at hComp; cases hComp
    | _ => cases hComp
  | JALR rd rs1 off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      by_cases hb : r.get rs1.toFin.val < FUnk
      · rw [ite_eq_left hb] at hEx
        let b := r.get rs1.toFin.val
        let iv := (imm.toBitVec.setWidth 32).toNat
        let dst := ((b + iv) % FUnk) &&& 0xFFFF_FFFE
        have hDstBv : (BitVec.ofNat 32 b + imm.toBitVec.setWidth 32) &&& ~~~1#32 =
            BitVec.ofNat 32 dst := by
          rw [← f_bv32_ofNat_toNat (imm.toBitVec.setWidth 32), f_bv32_add_toNat hb (BitVec.isLt _)]
          have hM : ~~~(1#32) = BitVec.ofNat 32 0xFFFF_FFFE := rfl
          rw [hM]; exact f_bv32_and_toNat (Nat.mod_lt _ (by decide)) (by decide)
        have hDstLt : dst < FUnk := f_and_lt (by decide)
        split at hEx
        · rename_i hEv; rw [fr32_wset_eq] at hEx; injection hEx with hEq; subst hEq
          have hEv' : ((BitVec.ofNat 32 b + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 :=
            by
            rw [hDstBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDstLt]; exact beq_iff_eq.mp hEv
          have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.JALR rd rs1 (.int64 imm)) s =
              some { s with pc := (BitVec.ofNat 32 b + imm.toBitVec.setWidth 32) &&& ~~~1#32,
                            dt := dt + 1,
                            regs := s.regs.set rd (some (s.pc + BitVec.ofNat 32 sz)) } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only [s, fStateToRx]
            rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only; rw [ite_eq_left hEv']
          refine ⟨_, hRx, hDstLt, hDstBv, rfl, ?_,
            fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt =>
              (fSramToRx_get 6 hi i hlt).symm⟩
          intro reg; have h1 := fRegs_set_eq_rx r rd ((pc + sz) % FUnk) reg
          rwa [fValToOpt_lt hNxtLt, ← hNxtBv] at h1
        · cases hEx
      · rw [ite_eq_right hb] at hEx; cases hEx
    | _ => cases hComp
  | BEQ r1 r2 off|BNE r1 r2 off|BLT r1 r2 off|BGE r1 r2 off|BLTU r1 r2 off|BGEU r1 r2 off =>
    cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; dsimp only at hComp
      by_cases hEv : ((BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 == 0 &&
          (pc + sz) % 0x1_0000_0000 % 2 == 0) = true
      · rw [ite_eq_left hEv] at hComp; injection hComp with hC; subst hC
        simp only [Bool.and_eq_true, beq_iff_eq] at hEv
        have hEv' : (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := hEv.1
        have hNxtEv : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz).toNat % 2 = 0 := by
          change (s.pc + BitVec.ofNat 32 sz).toNat % 2 = 0
          rw [hNxtBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNxtLt]; exact hEv.2
        unfold fExecOp at hEx; dsimp only at hEx
        by_cases hab : (r.get r1.toFin.val < FUnk && r.get r2.toFin.val < FUnk) = true
        · rw [ite_eq_left hab] at hEx
          have ⟨ha, hb⟩ : r.get r1.toFin.val < FUnk ∧ r.get r2.toFin.val < FUnk := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hab; exact hab
          injection hEx with hEq; subst hEq
          have hBeq : (BitVec.ofNat 32 (r.get r1.toFin.val) == BitVec.ofNat 32 (r.get r2.toFin.val))
            =
              (r.get r1.toFin.val == r.get r2.toFin.val) := by
            by_cases he : r.get r1.toFin.val = r.get r2.toFin.val
            · simp [he]
            · have hne : BitVec.ofNat 32 (r.get r1.toFin.val) ≠ BitVec.ofNat 32
                (r.get r2.toFin.val) := by
                intro h; have := congrArg BitVec.toNat h
                simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact he this
              rw [beq_false_of_ne hne, beq_false_of_ne he]
          have hBne : (BitVec.ofNat 32 (r.get r1.toFin.val) != BitVec.ofNat 32 (r.get r2.toFin.val))
            =
              (r.get r1.toFin.val != r.get r2.toFin.val) := by
            simp [bne, hBeq]
          apply fSim_brStep hPc imm _ _ rfl
          unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl; dsimp only [s, fStateToRx]
          rw [fRegsToRx_get, fRegsToRx_get, fValToOpt_lt ha, fValToOpt_lt hb]; dsimp only
          first
          | (rw [hBeq]; cases (r.get r1.toFin.val == r.get r2.toFin.val) <;>
             simp only [↓reduceIte, Bool.false_eq_true, hEv', hNxtEv] <;> rfl)
          | (rw [hBne]; cases (r.get r1.toFin.val != r.get r2.toFin.val) <;>
             simp only [↓reduceIte, Bool.false_eq_true, hEv', hNxtEv] <;> rfl)
          | (cases (BitVec.ofNat 32 (r.get r1.toFin.val)).slt (BitVec.ofNat 32 (r.get r2.toFin.val))
              <;>
             simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, hEv',
               hNxtEv] <;> rfl)
          | (rw [f_bv32_ult_iff ha hb]; by_cases hlt : r.get r1.toFin.val < r.get r2.toFin.val <;>
             simp only [hlt, decide_true, decide_false, Bool.not_true, Bool.not_false, ↓reduceIte,
               Bool.false_eq_true, hEv', hNxtEv] <;> rfl)
        · rw [ite_eq_right hab] at hEx; cases hEx
      · rw [ite_eq_right hEv] at hComp; cases hComp
    | _ => cases hComp
  | FENCE _ _ | FENCE_I | CFLUSH_D_L1 =>
    unfold fCompileOp at hComp; injection hComp with hC; subst hC
    unfold fExecOp at hEx; injection hEx with hEq; subst hEq
    refine ⟨_, rfl, hNxtLt, hNxtBv, rfl, fun reg => (fRegsToRx_get r reg).symm,
      fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
  | _ => exact False.elim hTag

private theorem fExecOp_sim_lwsw     {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk)
    (hTag : match op with
      | .LW .. | .SW .. => True
      | _ => False)
    (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : s.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [s, fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  cases op with
  | LW rd me =>
    rcases me with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      by_cases hb : r.get breg.toFin.val < FUnk
      · rw [ite_eq_left hb] at hEx
        let b := r.get breg.toFin.val; let iv := (imm.toBitVec.setWidth 32).toNat
        let addr := (b + iv) % FUnk
        have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
        have hAddrEq : BitVec.ofNat 32 b + imm.toBitVec.setWidth 32 = BitVec.ofNat 32 addr := by
          rw [← f_bv32_ofNat_toNat (imm.toBitVec.setWidth 32)]
          exact f_bv32_add_toNat hb (BitVec.isLt (imm.toBitVec.setWidth 32))
        split at hEx
        · rename_i hAlB
          have hAl : addr % 4 = 0 := beq_iff_eq.mp hAlB
          have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := f_isAligned_w32 hAddrLt hAl
          by_cases hHi : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = true
          · rw [hHi] at hEx; simp only [↓reduceIte, fr32_wset_eq] at hEx
            injection hEx with hEq; subst hEq
            have hHi' : 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi; exact hHi
            have hB4 : addr + 4 ≤ 0x6120_0000 := by omega
            have hNotLo : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
            have hHi4 : (0x611f_c000 ≤ addr && addr + 4 ≤ 0x6120_0000) = true := by
              simp [hHi'.1, hB4]
            have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.LW rd ⟨breg, .int64 imm⟩) s =
                some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                              regs :=
                                s.regs.set rd (fValToOpt (hi.get 6 ((addr - 0x611f_c000) / 4))) } :=
                                by
              unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s, fStateToRx]
              rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
              rw [hAddrEq, hAlBv, f_sram_not_unm (by omega) hHi'.2,
                f_sram_not_ro seed (by omega) hHi'.2]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              unfold rxSramLoad; dsimp only [MemWidth.bytes]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt, hNotLo, hHi4]
              simp only [Bool.false_eq_true, ↓reduceIte,
                fSramToRx_get 6 hi ((addr - 0x611f_c000) / 4) (by omega)]
              cases hV : fValToOpt (hi.get 6 ((addr - 0x611f_c000) / 4)) <;> rfl
            refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd _,
              fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt =>
                (fSramToRx_get 6 hi i hlt).symm⟩
          · have hHiF : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = false := by
              cases hc : (0x611f_c000 ≤ addr && addr < 0x6120_0000); rfl; exact absurd hc hHi
            rw [hHiF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
            by_cases hLo : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = true
            · rw [hLo] at hEx; simp only [↓reduceIte, fr32_wset_eq] at hEx
              injection hEx with hEq; subst hEq
              have hLo' : 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo; exact hLo
              have hB4 : addr + 4 ≤ 0x6101_0000 := by omega
              have hLo4 : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = true := by
                simp [hLo'.1, hB4]
              have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.LW rd ⟨breg, .int64 imm⟩) s =
                  some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                                regs :=
                                  s.regs.set rd
                                  (fValToOpt (lo.get 7 ((addr - 0x6100_0000) / 4))) } := by
                unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s,
                  fStateToRx]
                rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
                rw [hAddrEq, hAlBv, f_sram_not_unm hLo'.1 (by omega),
                  f_sram_not_ro seed hLo'.1 (by omega)]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                unfold rxSramLoad; dsimp only [MemWidth.bytes]
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt, hLo4]
                simp only [↓reduceIte, fSramToRx_get 7 lo ((addr - 0x6100_0000) / 4) (by omega)]
                cases hV : fValToOpt (lo.get 7 ((addr - 0x6100_0000) / 4)) <;> rfl
              refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd _,
                fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt =>
                  (fSramToRx_get 6 hi i hlt).symm⟩
            · have hLoF : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = false := by
                cases hc : (0x6100_0000 ≤ addr && addr < 0x6101_0000); rfl; exact absurd hc hLo
              rw [hLoF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
              obtain ⟨hAl', ov, hOv, hPc', hPcBv', hDt', hR', hLo', hHi'⟩ :=
                f_loadSlow_sim (sz := sz) (rd := rd) hPc hAddrLt rfl hEx
              have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.LW rd ⟨breg, .int64 imm⟩) s =
                  some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                                regs := s.regs.set rd ov } := by
                unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s,
                  fStateToRx]
                rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
                rw [hAddrEq, hAl']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hU : realUnmappedAddrB (BitVec.ofNat 32 addr) with
                | true =>
                  rw [hU] at hOv; simp only [↓reduceIte] at hOv ⊢
                  cases hBi : isBioM0AddrB (BitVec.ofNat 32 addr) with
                  | true => rw [hBi] at hOv; simp at hOv
                  | false =>
                    rw [hBi] at hOv; simp only [Bool.not_false, ↓reduceIte,
                      Option.some.injEq] at hOv ⊢
                    rw [← hOv]
                | false =>
                  rw [hU] at hOv; simp only [Bool.false_eq_true, ↓reduceIte] at hOv ⊢
                  cases hRo : rxReadRo seed (BitVec.ofNat 32 addr) .W32 with
                  | some bv => rw [hRo] at hOv; injection hOv with he; subst he; rfl
                  | none =>
                    rw [hRo] at hOv; dsimp only at hOv ⊢
                    cases hSl : rxSramLoad s.sramLo s.sramHi (BitVec.ofNat 32 addr) .W32 with
                    | none => rw [hSl] at hOv; cases hOv
                    | some w =>
                        rw [hSl] at hOv; dsimp only [s,
                        fStateToRx] at hSl ⊢; rw [hSl]; injection hOv with he; subst he; rfl
              exact ⟨_, hRx, hPc', hPcBv'.symm, hDt'.symm, hR',
                fun i hlt => by rw [hLo']; exact (fSramToRx_get 7 lo i hlt).symm,
                fun i hlt => by rw [hHi']; exact (fSramToRx_get 6 hi i hlt).symm⟩
        · cases hEx
      · rw [ite_eq_right hb] at hEx; cases hEx
    | _ => cases hComp
  | SW rs2 me =>
    rcases me with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      by_cases hb : r.get breg.toFin.val < FUnk
      · rw [ite_eq_left hb] at hEx
        let b := r.get breg.toFin.val; let iv := (imm.toBitVec.setWidth 32).toNat
        let addr := (b + iv) % FUnk
        have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
        have hAddrEq : BitVec.ofNat 32 b + imm.toBitVec.setWidth 32 = BitVec.ofNat 32 addr := by
          rw [← f_bv32_ofNat_toNat (imm.toBitVec.setWidth 32)]
          exact f_bv32_add_toNat hb (BitVec.isLt (imm.toBitVec.setWidth 32))
        split at hEx
        · rename_i hAlB
          have hAl : addr % 4 = 0 := beq_iff_eq.mp hAlB
          have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := f_isAligned_w32 hAddrLt hAl
          by_cases hHi : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = true
          · rw [hHi] at hEx; simp only [↓reduceIte, Tree4.withSet_eq] at hEx
            injection hEx with hEq; subst hEq
            have hHi' : 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi; exact hHi
            have hB4 : addr + 4 ≤ 0x6120_0000 := by omega
            have hNotLo : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
            have hHi4 : (0x611f_c000 ≤ addr && addr + 4 ≤ 0x6120_0000) = true := by
              simp [hHi'.1, hB4]
            have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.SW rs2 ⟨breg, .int64 imm⟩) s =
                some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                              sramHi := s.sramHi.set 6 ((addr - 0x611f_c000) / 4)
                                (fValToOpt (r.get rs2.toFin.val)) } := by
              unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s, fStateToRx]
              rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
              rw [hAddrEq, hAlBv, f_sram_not_unm (by omega) hHi'.2]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              unfold rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt, hNotLo, hHi4, fRegsToRx_get]
              simp
            refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, fun reg => (fRegsToRx_get r reg).symm,
              fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
              fSram_set_eq_rx 6 hi ((addr - 0x611f_c000) / 4) (r.get rs2.toFin.val) (by omega)⟩
          · have hHiF : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = false := by
              cases hc : (0x611f_c000 ≤ addr && addr < 0x6120_0000); rfl; exact absurd hc hHi
            rw [hHiF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
            by_cases hLo : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = true
            · rw [hLo] at hEx; simp only [↓reduceIte, Tree4.withSet_eq] at hEx
              injection hEx with hEq; subst hEq
              have hLo' : 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo; exact hLo
              have hB4 : addr + 4 ≤ 0x6101_0000 := by omega
              have hLo4 : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = true := by
                simp [hLo'.1, hB4]
              have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.SW rs2 ⟨breg, .int64 imm⟩) s =
                  some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                                sramLo := s.sramLo.set 7 ((addr - 0x6100_0000) / 4)
                                  (fValToOpt (r.get rs2.toFin.val)) } := by
                unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s,
                  fStateToRx]
                rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
                rw [hAddrEq, hAlBv, f_sram_not_unm hLo'.1 (by omega)]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                unfold rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt, hLo4, fRegsToRx_get]
                simp
              refine ⟨_, hRx, hNxtLt, hNxtBv, rfl, fun reg => (fRegsToRx_get r reg).symm,
                fSram_set_eq_rx 7 lo ((addr - 0x6100_0000) / 4) (r.get rs2.toFin.val) (by omega),
                fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
            · have hLoF : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = false := by
                cases hc : (0x6100_0000 ≤ addr && addr < 0x6101_0000); rfl; exact absurd hc hLo
              rw [hLoF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
              split at hEx
              · rename_i hMm; injection hEx with hEq; subst hEq
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hMm
                have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.SW rs2 ⟨breg, .int64 imm⟩) s =
                    some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1 } := by
                  unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s,
                    fStateToRx]
                  rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
                  rw [hAddrEq, hAlBv, hMm.1, hMm.2]; simp
                exact ⟨_, hRx, hNxtLt, hNxtBv, rfl, fun reg => (fRegsToRx_get r reg).symm,
                  fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fun i hlt =>
                    (fSramToRx_get 6 hi i hlt).symm⟩
              · cases hEx
        · cases hEx
      · rw [ite_eq_right hb] at hEx; cases hEx
    | _ => cases hComp
  | _ => exact False.elim hTag

private theorem fExecOp_sim_lsub_aux {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    {mw : MemWidth} {signed : Bool} {rd breg : Reg} {imm : Int64} {op : Operation}
    (hPc : pc < FUnk)
    (hEx : fExecOp seed fMmio
      (.loadSub mw signed rd.toFin.val breg.toFin.val (imm.toBitVec.setWidth 32).toNat ((pc +
        sz) % FUnk))
      dt (dt + 1) r lo hi = some fs')
    (hRxEq : ∀ ov,
      isAligned mw
        (BitVec.ofNat 32 ((r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk)) =
        true →
      (if realUnmappedAddrB (BitVec.ofNat 32 ((r.get breg.toFin.val +
        (imm.toBitVec.setWidth 32).toNat) % FUnk)) then
         if !isBioM0AddrB
           (BitVec.ofNat 32 ((r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk)) then
           some
             ((fMmioToRx fMmio dt (BitVec.ofNat 32 ((r.get breg.toFin.val +
             (imm.toBitVec.setWidth 32).toNat) % FUnk)) mw.bits).map (fun v =>
             let mask := if mw == .W8 then v &&& 0xFF#32
                         else if mw == .W16 then v &&& 0xFFFF#32 else v
             rxSextVal mw signed mask))
         else none
       else
         match rxReadRo seed
         (BitVec.ofNat 32 ((r.get breg.toFin.val +
         (imm.toBitVec.setWidth 32).toNat) % FUnk)) mw with
         | some v => some (some (rxSextVal mw signed v))
         | none => (rxSramLoad (fSramToRx 7 lo) (fSramToRx 6 hi)
                     (BitVec.ofNat 32 ((r.get breg.toFin.val +
                       (imm.toBitVec.setWidth 32).toNat) % FUnk)) mw).map
                     (·.map (rxSextVal mw signed))) = some ov →
      r.get breg.toFin.val < FUnk →
      rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) =
        some { fStateToRx ⟨pc, dt, r, lo, hi⟩ with
          pc := (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz, dt := dt + 1,
          regs := (fStateToRx ⟨pc, dt, r, lo, hi⟩).regs.set rd ov }) :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  unfold fExecOp at hEx; dsimp only at hEx
  by_cases hb : r.get breg.toFin.val < FUnk
  · rw [ite_eq_left hb] at hEx
    let addr := (r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    obtain ⟨hAl', ov, hOv, hPc', hPcBv', hDt', hR', hLo', hHi'⟩ :=
      f_loadSlow_sim (sz := sz) (rd := rd) hPc hAddrLt rfl hEx
    exact ⟨_, hRxEq ov hAl' hOv hb, hPc', hPcBv'.symm, hDt'.symm, hR',
      fun i hlt => by rw [hLo']; exact (fSramToRx_get 7 lo i hlt).symm,
      fun i hlt => by rw [hHi']; exact (fSramToRx_get 6 hi i hlt).symm⟩
  · rw [ite_eq_right hb] at hEx; cases hEx

private theorem fExecOp_sim_lsub {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk)
    (hTag : match op with | .LB .. | .LH .. | .LBU .. | .LHU .. => True | _ => False)
    (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  cases op with
  | LB rd me | LH rd me | LBU rd me | LHU rd me =>
    rcases me with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      apply fExecOp_sim_lsub_aux hPc hEx
      intro ov hAl' hOv hb
      have hAddrEq : BitVec.ofNat 32 (r.get breg.toFin.val) + imm.toBitVec.setWidth 32 =
          BitVec.ofNat 32 ((r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk) :=
        (congrArg (BitVec.ofNat 32 (r.get breg.toFin.val) + ·) (f_bv32_ofNat_toNat _)).symm.trans
          (f_bv32_add_toNat hb (BitVec.isLt (imm.toBitVec.setWidth 32)))
      unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [fStateToRx]
      rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only
      rw [hAddrEq, hAl']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hU : realUnmappedAddrB _ with
      | true =>
        rw [hU] at hOv; simp only [↓reduceIte] at hOv ⊢
        cases hBi : isBioM0AddrB _ with
        | true => rw [hBi] at hOv; simp at hOv
        | false =>
          rw [hBi] at hOv; simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hOv ⊢
          rw [← hOv]
      | false =>
        rw [hU] at hOv; simp only [Bool.false_eq_true, ↓reduceIte] at hOv ⊢
        cases hRo : rxReadRo seed _ _ with
        | some bv => rw [hRo] at hOv; injection hOv with he; subst he; rfl
        | none =>
          rw [hRo] at hOv; dsimp only at hOv ⊢
          cases hSl : rxSramLoad (fSramToRx 7 lo) (fSramToRx 6 hi) _ _ with
          | none => rw [hSl] at hOv; cases hOv
          | some w => rw [hSl] at hOv; injection hOv with he; subst he; rfl
    | _ => cases hComp
  | _ => exact False.elim hTag

private theorem fExecOp_sim_ssub_aux {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    {mw : MemWidth} {rs2 breg : Reg} {imm : Int64} {op : Operation}
    (hPc : pc < FUnk) (hMw : mw = .W8 ∨ mw = .W16)
    (hEx : fExecOp seed fMmio
      (.storeSub mw rs2.toFin.val breg.toFin.val (imm.toBitVec.setWidth 32).toNat ((pc +
        sz) % FUnk))
      dt (dt + 1) r lo hi = some fs')
    (hRxMmio : ∀ addr, addr = (r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk →
      r.get breg.toFin.val < FUnk → isAligned mw (BitVec.ofNat 32 addr) = true →
      realUnmappedAddrB (BitVec.ofNat 32 addr) = true →
        isBioM0AddrB (BitVec.ofNat 32 addr) = false →
      rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) =
        some { fStateToRx ⟨pc, dt, r, lo, hi⟩ with
          pc := (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz, dt := dt + 1 })
    (hRxSram : ∀ addr sLo' sHi',
      addr = (r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk →
      r.get breg.toFin.val < FUnk → isAligned mw (BitVec.ofNat 32 addr) = true →
      realUnmappedAddrB (BitVec.ofNat 32 addr) = false →
      rxSramStore (fSramToRx 7 lo) (fSramToRx 6 hi) (BitVec.ofNat 32 addr) mw
        ((fRegsToRx r).get rs2) =
        some (sLo', sHi') →
      rxExecOp seed (fMmioToRx fMmio) sz op (fStateToRx ⟨pc, dt, r, lo, hi⟩) =
        some { fStateToRx ⟨pc, dt, r, lo, hi⟩ with
          pc := (fStateToRx ⟨pc, dt, r, lo, hi⟩).pc + BitVec.ofNat 32 sz, dt := dt + 1,
          sramLo := sLo', sramHi := sHi' }) :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : s.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [s, fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  unfold fExecOp at hEx; dsimp only at hEx
  by_cases hb : r.get breg.toFin.val < FUnk
  · rw [ite_eq_left hb] at hEx
    let addr := (r.get breg.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
    have hAN : (BitVec.ofNat 32 addr).toNat = addr := Nat.mod_eq_of_lt hAddrLt
    unfold fStoreSubSlow at hEx; dsimp only at hEx
    cases hAl : isAligned mw (BitVec.ofNat 32 addr) with
    | false => rw [hAl] at hEx; simp at hEx
    | true =>
      rw [hAl] at hEx; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEx
      cases hUnm : realUnmappedAddrB (BitVec.ofNat 32 addr) with
      | true =>
        rw [hUnm] at hEx; simp only [↓reduceIte] at hEx
        cases hBio : isBioM0AddrB (BitVec.ofNat 32 addr) with
        | true => rw [hBio] at hEx; simp at hEx
        | false =>
          rw [hBio] at hEx; simp only [Bool.not_false, ↓reduceIte,
            Option.some.injEq] at hEx; subst hEx
          exact ⟨_, hRxMmio addr rfl hb hAl hUnm hBio, hNxtLt, hNxtBv, rfl,
            fun reg => (fRegsToRx_get r reg).symm,
            fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
            fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
      | false =>
        rw [hUnm] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
        by_cases hHi : (0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000) = true
        · rw [hHi] at hEx; simp only [↓reduceIte] at hEx
          have hHi' : 0x611f_c000 ≤ addr ∧ addr + mw.bytes ≤ 0x6120_0000 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi; exact hHi
          obtain ⟨hLe, hEqNw⟩ := fSpliceSram_eq mw addr 6 0x611f_c000 hi r rs2 hHi'.1 (by omega)
          rw [f_ne_guard hLe] at hEx; simp only [Bool.false_eq_true, ↓reduceIte,
            Tree4.withSet_eq] at hEx
          injection hEx with hEq; subst hEq
          have hNotLo : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          have hMb : 1 ≤ mw.bytes := by rcases hMw with rfl | rfl <;> decide
          have hSt : rxSramStore (fSramToRx 7 lo) (fSramToRx 6 hi) (BitVec.ofNat 32 addr) mw
              ((fRegsToRx r).get rs2) =
              some (fSramToRx 7 lo, (fSramToRx 6 hi).set 6 ((addr - 0x611f_c000) / 4)
                (fValToOpt (fSpliceSram mw addr 6 0x611f_c000 hi (r.get rs2.toFin.val)))) := by
            unfold rxSramStore rxSramUpdateOne; dsimp only; rw [hAN, hNotLo, hHi]
            simp only [Bool.false_eq_true,
              ↓reduceIte]; rcases hMw with rfl | rfl <;> (dsimp only; rw [hEqNw]; rfl)
          exact ⟨_, hRxSram addr _ _ rfl hb hAl hUnm hSt, hNxtLt, hNxtBv, rfl,
            fun reg => (fRegsToRx_get r reg).symm,
            fun i hlt => (fSramToRx_get 7 lo i hlt).symm,
            fSram_set_eq_rx 6 hi ((addr - 0x611f_c000) / 4) _ (by omega)⟩
        · have hHiF : (0x611f_c000 ≤ addr && addr + mw.bytes ≤ 0x6120_0000) = false := by
            cases hc : (0x611f_c000 ≤ addr &&
              addr + mw.bytes ≤ 0x6120_0000); rfl; exact absurd hc hHi
          rw [hHiF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
          by_cases hLo : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = true
          · rw [hLo] at hEx; simp only [↓reduceIte] at hEx
            have hLo' : 0x6100_0000 ≤ addr ∧ addr + mw.bytes ≤ 0x6101_0000 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo; exact hLo
            obtain ⟨hLe, hEqNw⟩ := fSpliceSram_eq mw addr 7 0x6100_0000 lo r rs2 hLo'.1 (by omega)
            rw [f_ne_guard hLe] at hEx; simp only [Bool.false_eq_true, ↓reduceIte,
              Tree4.withSet_eq] at hEx
            injection hEx with hEq; subst hEq
            have hMb : 1 ≤ mw.bytes := by rcases hMw with rfl | rfl <;> decide
            have hSt : rxSramStore (fSramToRx 7 lo) (fSramToRx 6 hi) (BitVec.ofNat 32 addr) mw
                ((fRegsToRx r).get rs2) =
                some ((fSramToRx 7 lo).set 7 ((addr - 0x6100_0000) / 4)
                  (fValToOpt (fSpliceSram mw addr 7 0x6100_0000 lo (r.get rs2.toFin.val))),
                  fSramToRx 6 hi) := by
              unfold rxSramStore rxSramUpdateOne; dsimp only; rw [hAN, hLo]; simp only [↓reduceIte]
              rcases hMw with rfl | rfl <;> (dsimp only; rw [hEqNw]; rfl)
            exact ⟨_, hRxSram addr _ _ rfl hb hAl hUnm hSt, hNxtLt, hNxtBv, rfl,
              fun reg => (fRegsToRx_get r reg).symm,
              fSram_set_eq_rx 7 lo ((addr - 0x6100_0000) / 4) _ (by omega),
              fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
          · have hLoF : (0x6100_0000 ≤ addr && addr + mw.bytes ≤ 0x6101_0000) = false := by
              cases hc : (0x6100_0000 ≤ addr &&
                addr + mw.bytes ≤ 0x6101_0000); rfl; exact absurd hc hLo
            rw [hLoF] at hEx; simp at hEx
  · rw [ite_eq_right hb] at hEx; cases hEx

private theorem fExecOp_sim_mem2 {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk)
    (hTag : match op with | .SB .. | .SH .. | .AMO_W .. => True | _ => False)
    (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  let s := fStateToRx ⟨pc, dt, r, lo, hi⟩
  have hNxtLt : (pc + sz) % FUnk < FUnk := Nat.mod_lt _ (by decide)
  have hNxtBv : s.pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 ((pc + sz) % FUnk) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [s, fStateToRx]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPc, Nat.mod_mod]
    rw [Nat.add_mod_mod]
  cases op with
  | SB rs2 me | SH rs2 me =>
    rcases me with ⟨breg, off⟩; cases off with
    | int64 imm =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      apply fExecOp_sim_ssub_aux hPc (by first | exact Or.inl rfl | exact Or.inr rfl) hEx
      · intro addr hA hb hAl hUnm hBio
        have hAddrEq : BitVec.ofNat 32 (r.get breg.toFin.val) + imm.toBitVec.setWidth 32 =
            BitVec.ofNat 32 addr := by
          rw [hA]
          exact (congrArg (BitVec.ofNat 32 (r.get breg.toFin.val) +
            ·) (f_bv32_ofNat_toNat _)).symm.trans
            (f_bv32_add_toNat hb (BitVec.isLt (imm.toBitVec.setWidth 32)))
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [fStateToRx]
        rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only; rw [hAddrEq, hAl, hUnm, hBio]; simp
      · intro addr sLo' sHi' hA hb hAl hUnm hSt
        have hAddrEq : BitVec.ofNat 32 (r.get breg.toFin.val) + imm.toBitVec.setWidth 32 =
            BitVec.ofNat 32 addr := by
          rw [hA]
          exact (congrArg (BitVec.ofNat 32 (r.get breg.toFin.val) +
            ·) (f_bv32_ofNat_toNat _)).symm.trans
            (f_bv32_add_toNat hb (BitVec.isLt (imm.toBitVec.setWidth 32)))
        unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [fStateToRx]
        rw [fRegsToRx_get, fValToOpt_lt hb]; dsimp only; rw [hAddrEq, hAl, hUnm]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hSt]
    | _ => cases hComp
  | AMO_W aop rd r1 r2 =>
    cases aop with
    | or =>
      unfold fCompileOp at hComp; injection hComp with hC; subst hC
      unfold fExecOp at hEx; dsimp only at hEx
      by_cases hCond : (r.get r1.toFin.val < FUnk && r.get r1.toFin.val % 4 == 0) = true
      · rw [ite_eq_left hCond] at hEx
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
        rcases hCond with ⟨hAddrLt, hAl⟩
        let addr := r.get r1.toFin.val; let sv := r.get r2.toFin.val
        have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true := f_isAligned_w32 hAddrLt hAl
        have hAN : (BitVec.ofNat 32 addr).toNat = addr := Nat.mod_eq_of_lt hAddrLt
        have hOrEq : ∀ (old : Nat),
            (if old < FUnk && sv < FUnk then old ||| sv else FUnk) ≤ FUnk ∧
            fValToOpt (if old < FUnk && sv < FUnk then old ||| sv else FUnk) =
              rxOptBin (· ||| ·) (fValToOpt old) (fValToOpt sv) := by
          intro old
          by_cases hOS : (old < FUnk && sv < FUnk) = true
          · have ⟨ho, hs⟩ : old < FUnk ∧ sv < FUnk := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOS; exact hOS
            have hLt : (old ||| sv) < FUnk := f_or_lt ho hs
            rw [hOS]; simp only [↓reduceIte, fValToOpt_lt ho, fValToOpt_lt hs, fValToOpt_lt hLt,
              rxOptBin]
            exact ⟨Nat.le_of_lt hLt, congrArg some (f_bv32_or_toNat ho hs).symm⟩
          · have hOSF : (old < FUnk && sv < FUnk) = false := by
              cases hc : (old < FUnk && sv < FUnk); rfl; exact absurd hc hOS
            rw [hOSF]; simp only [Bool.false_eq_true, ↓reduceIte, fValToOpt_unk, Nat.le_refl,
              true_and]
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hOSF
            rcases hOSF with ho | hs
            · unfold fValToOpt; rw [ite_eq_right ho]; rfl
            · unfold fValToOpt; rw [ite_eq_right hs]
              cases (if old < FUnk then some (BitVec.ofNat 32 old) else none) <;> rfl
        by_cases hHi : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = true
        · rw [hHi] at hEx; simp only [↓reduceIte] at hEx
          have hHi' : 0x611f_c000 ≤ addr ∧ addr < 0x6120_0000 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hHi; exact hHi
          let wIdx := (addr - 0x611f_c000) / 4; let old := hi.get 6 wIdx
          obtain ⟨hLe, hEqNw⟩ := hOrEq old
          rw [f_ne_guard hLe] at hEx; simp only [Bool.false_eq_true, ↓reduceIte, Tree4.withSet_eq,
            fr32_wset_eq] at hEx
          injection hEx with hEq; subst hEq
          have hNotLo : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
          have hHi4 : (0x611f_c000 ≤ addr && addr + 4 ≤ 0x6120_0000) = true := by
            simp [hHi'.1, show addr + 4 ≤ 0x6120_0000 by omega]
          have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.AMO_W .or rd r1 r2) s =
              some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                            regs := s.regs.set rd (fValToOpt old),
                            sramHi :=
                              s.sramHi.set 6 wIdx (fValToOpt (if old < FUnk &&
                              sv < FUnk then old ||| sv else FUnk)) } := by
            unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s, fStateToRx]
            rw [fRegsToRx_get, fValToOpt_lt hAddrLt]; dsimp only; rw [hAlBv]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            unfold rxSramLoad rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
            rw [hAN, hNotLo, hHi4, fSramToRx_get 6 hi wIdx (by omega), fRegsToRx_get]
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [old]
            cases hV : fValToOpt (hi.get 6 wIdx) <;> (dsimp only; rw [← hV, ← hEqNw])
          exact ⟨_, hRx, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd old,
            fun i hlt => (fSramToRx_get 7 lo i hlt).symm, fSram_set_eq_rx 6 hi wIdx _ (by omega)⟩
        · have hHiF : (0x611f_c000 ≤ addr && addr < 0x6120_0000) = false := by
            cases hc : (0x611f_c000 ≤ addr && addr < 0x6120_0000); rfl; exact absurd hc hHi
          rw [hHiF] at hEx; simp only [Bool.false_eq_true, ↓reduceIte] at hEx
          by_cases hLo : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = true
          · rw [hLo] at hEx; simp only [↓reduceIte] at hEx
            have hLo' : 0x6100_0000 ≤ addr ∧ addr < 0x6101_0000 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLo; exact hLo
            let wIdx := (addr - 0x6100_0000) / 4; let old := lo.get 7 wIdx
            obtain ⟨hLe, hEqNw⟩ := hOrEq old
            rw [f_ne_guard hLe] at hEx; simp only [Bool.false_eq_true, ↓reduceIte, Tree4.withSet_eq,
              fr32_wset_eq] at hEx
            injection hEx with hEq; subst hEq
            have hLo4 : (0x6100_0000 ≤ addr && addr + 4 ≤ 0x6101_0000) = true := by
              simp [hLo'.1, show addr + 4 ≤ 0x6101_0000 by omega]
            have hRx : rxExecOp seed (fMmioToRx fMmio) sz (.AMO_W .or rd r1 r2) s =
                some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := dt + 1,
                              regs := s.regs.set rd (fValToOpt old),
                              sramLo :=
                                s.sramLo.set 7 wIdx (fValToOpt (if old < FUnk &&
                                sv < FUnk then old ||| sv else FUnk)) } := by
              unfold rxExecOp rxExecAluI rxExecAluR rxExecCtrl rxExecMem; dsimp only [s, fStateToRx]
              rw [fRegsToRx_get, fValToOpt_lt hAddrLt]; dsimp only; rw [hAlBv]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              unfold rxSramLoad rxSramStore rxSramUpdateOne; dsimp only [MemWidth.bytes]
              rw [hAN, hLo4, fSramToRx_get 7 lo wIdx (by omega), fRegsToRx_get]
              simp only [↓reduceIte]; dsimp only [old]
              cases hV : fValToOpt (lo.get 7 wIdx) <;> (dsimp only; rw [← hV, ← hEqNw])
            exact ⟨_, hRx, hNxtLt, hNxtBv, rfl, fRegs_set_eq_rx r rd old,
              fSram_set_eq_rx 7 lo wIdx _ (by omega), fun i hlt => (fSramToRx_get 6 hi i hlt).symm⟩
          · have hLoF : (0x6100_0000 ≤ addr && addr < 0x6101_0000) = false := by
              cases hc : (0x6100_0000 ≤ addr && addr < 0x6101_0000); rfl; exact absurd hc hLo
            rw [hLoF] at hEx; simp at hEx
      · rw [ite_eq_right hCond] at hEx; cases hEx
    | _ => cases hComp
  | _ => exact False.elim hTag

private theorem fExecOp_sim {seed : BitVec 32} {fMmio : Nat → Nat → Nat → Nat}
    {pc sz : Nat} {op : Operation} {fop : FOp} {dt : Nat} {r : FR32} {lo hi : FSram} {fs' : FState}
    (hPc : pc < FUnk) (hComp : fCompileOp pc sz op = some fop)
    (hEx : fExecOp seed fMmio fop dt (dt + 1) r lo hi = some fs') :
    FSimPost seed fMmio pc sz op dt r lo hi fs' := by
  by_cases h1 : match op with
      | .ADDI .. | .LUI .. | .AUIPC .. | .SLTI .. | .SLTIU .. | .XORI .. | .ORI .. | .ANDI ..
      | .SLLI .. | .SRLI .. | .SRAI .. | .ADD .. | .SUB .. | .MUL .. | .MULHU .. | .SLL ..
      | .SLT .. | .SLTU .. | .XOR .. | .SRL .. | .SRA .. | .OR .. | .AND .. => True
      | _ => False
  · exact fExecOp_sim_alu hPc h1 hComp hEx
  · by_cases h2 : match op with
        | .JAL .. | .JALR .. | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
        | .FENCE .. | .FENCE_I | .CFLUSH_D_L1 => True
        | _ => False
    · exact fExecOp_sim_ctrl hPc h2 hComp hEx
    · by_cases h3 : match op with | .LW .. | .SW .. => True | _ => False
      · exact fExecOp_sim_lwsw hPc h3 hComp hEx
      · by_cases h4 : match op with | .LB .. | .LH .. | .LBU .. | .LHU .. => True | _ => False
        · exact fExecOp_sim_lsub hPc h4 hComp hEx
        · by_cases h5 : match op with | .SB .. | .SH .. | .AMO_W .. => True | _ => False
          · exact fExecOp_sim_mem2 hPc h5 hComp hEx
          · cases op <;> (
              dsimp only at h1 h2 h3 h4 h5
              try exact absurd trivial h1
              try exact absurd trivial h2
              try exact absurd trivial h3
              try exact absurd trivial h4
              try exact absurd trivial h5
              try cases hComp)

/-! ## 5. Soundness of `fStep`, `fRun`, `fSnapCheck`, & `RxState` / Loop Bridges (`<= std3`) -/

private theorem fStep_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool}
    {s s' : FState} {st : MmioState 32}
    (hCache : FCacheValid avoidB cache)
    (hEnv : RxEnvAgrees t0 env (fMmioToRx fMmio))
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 s st)
    (hStep : fStep cache x fMmio s = some s') :
    avoidB (BitVec.ofNat 32 s.pc) = true ∧
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0 s' st' := by
  rcases s with ⟨pc, dt, r, lo, hi⟩
  unfold fStep at hStep; dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i hCond
    have hC : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0) = true := by
      cases hc : (0x6000_0000 ≤ pc && pc < 0x6000_0000 + 0x14004 && pc % 2 == 0)
      · rw [hc] at hCond; simp at hCond
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    rcases hC with ⟨⟨hLo, hHi⟩, hEv⟩
    cases hGet : cache.get 8 ((pc - 0x6000_0000) / 2) with
    | none => rw [hGet] at hStep; cases hStep
    | some fop =>
      rw [hGet] at hStep; dsimp only at hStep
      split at hStep
      · cases hStep
      · obtain ⟨hAv, sz, op, hd, hComp⟩ := hCache pc fop hLo hHi hEv hGet
        obtain ⟨rx', hRx, hPc', hRxPc, hRxDt, hRxR, hRxLo, hRxHi⟩ :=
          fExecOp_sim hM.1 hComp hStep
        obtain ⟨st', hSt', hInv', hNs', hNb', hIrq', hMRx'⟩ :=
          rxExecOp_sound env hEnv hInv (fStateMatches_to_rx hM) hd hRx
        refine ⟨hAv, st', hSt', hInv', hNs', hNb', hIrq', hPc', ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hRxPc]; exact hMRx'.1
        · rw [← hRxDt]; exact hMRx'.2.1
        · exact fRegsAgrees_of_rx hMRx'.2.2.1 hRxR
        · exact fSramAgrees_of_rx hMRx'.2.2.2.1 hRxLo
        · exact fSramAgrees_of_rx hMRx'.2.2.2.2 hRxHi

public section

theorem fRunSmall_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool} :
    ∀ (n : Nat) {s s' : FState} {st : MmioState 32},
      FCacheValid avoidB cache →
      RxEnvAgrees t0 env (fMmioToRx fMmio) →
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      fRunSmall cache x fMmio n s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st'
  | 0, s, s', st, _, _, hInv, hM, hRun => by
    unfold fRunSmall at hRun; have hEq := Option.some.inj hRun; subst hEq
    exact ⟨st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
      boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
  | n + 1, s, s', st, hCache, hEnv, hInv, hM, hRun => by
    unfold fRunSmall at hRun
    cases h1 : fStep cache x fMmio s with
    | none => rw [h1] at hRun; cases hRun
    | some s1 =>
      rw [h1] at hRun
      obtain ⟨hAv, st1, hSt1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        fStep_sound env hCache hEnv hInv hM h1
      obtain ⟨st2, hRest, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        fRunSmall_sound env n hCache hEnv hInv1 hM1 hRun
      have hOne : Boot0StepsAvoids env (fun p => avoidB p = true) 1 st st1 := by
        refine ⟨.step hSt1 (.refl (cfg := bao1xCfg) st1), fun j hj sj hsj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) st)
        subst hEq; unfold pc32; rw [hM.2.1, pc32_pc64]; exact hAv
      have hAll := boot0StepsAvoids_trans hOne hRest
      rw [Nat.add_comm 1 n] at hAll
      exact ⟨st2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
        boot0NoBioMmio_trans_steps hOne.1 hRest.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩

/-- **Master Soundness Theorem for Balanced Strict-CPS `fRun` (`<= std3`):** -/
theorem fRun_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool} :
    ∀ (fuel n : Nat) {s s' : FState} {st : MmioState 32},
      FCacheValid avoidB cache →
      RxEnvAgrees t0 env (fMmioToRx fMmio) →
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      fRun cache x fMmio fuel n s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st'
  | 0, n, s, s', st, _, _, hInv, hM, hRun => by
    unfold fRun at hRun
    by_cases h0 : n = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hRun; subst hRun
      exact ⟨st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
        boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hRun; cases hRun
  | f + 1, n, s, s', st, hCache, hEnv, hInv, hM, hRun => by
    unfold fRun at hRun
    by_cases hLe : n ≤ 16
    · rw [ite_eq_left hLe] at hRun
      exact fRunSmall_sound env n hCache hEnv hInv hM hRun
    · rw [ite_eq_right hLe] at hRun; dsimp only at hRun
      cases h1 : fRun cache x fMmio f (n / 2) s with
      | none => rw [h1] at hRun; cases hRun
      | some s1 =>
        rw [h1] at hRun
        obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
          fRun_sound env f (n / 2) hCache hEnv hInv hM h1
        obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
          fRun_sound env f (n - n / 2) hCache hEnv hInv1 hM1 hRun
        have hSum : n / 2 + (n - n / 2) = n := by omega
        have hAll := boot0StepsAvoids_trans hB1 hB2
        rw [hSum] at hAll
        exact ⟨st2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
          boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩

theorem fiveCoreFMmio_agrees_base {env : MmioEnv 32} (t0 : Nat)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    RxEnvAgrees t0 env (fMmioToRx (fiveCoreFMmio t0 none)) := by
  intro dt addr w v h
  unfold fMmioToRx fiveCoreFMmio at h; dsimp only at h
  rw [f_bv32_ofNat_toNat] at h
  by_cases hD : isCombohashDigestAddrB addr = true
  · by_cases h32 : w = 32
    · subst h32; simp [hD] at h
    · have h32f : (w == 32) = false := beq_false_of_ne h32
      simp [hD, h32f] at h
  · have hDf : isCombohashDigestAddrB addr = false := by
      cases hc : isCombohashDigestAddrB addr; rfl; exact absurd hc hD
    by_cases hW : w ≤ 32
    · simp only [hDf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hW, decide_true,
        Bool.not_true, Bool.or_self] at h
      have hLt : (fiveCoreBaseMmioRead (t0 + dt) addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hW)
      rw [ite_eq_left hLt] at h; injection h with hEq; subst hEq
      rw [hNd.2 (t0 + dt) addr w hDf]
      apply BitVec.eq_of_toNat_eq; unfold fiveCoreBaseEnv; dsimp only
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
          Nat.mod_eq_of_lt (BitVec.isLt _)]
    · simp [hDf, hW] at h

theorem fiveCoreFMmio_agrees_words {env0 : MmioEnv 32} (t0 : Nat) (ws : List (BitVec 32))
    (hNd : EnvNonDigestEq env0 fiveCoreBaseEnv) :
    RxEnvAgrees t0 (withWordsFrom t0 env0 ws)
      (fMmioToRx (fiveCoreFMmio t0 (some (ws.map BitVec.toNat)))) := by
  intro dt addr w v h
  unfold fMmioToRx fiveCoreFMmio at h; dsimp only at h
  rw [f_bv32_ofNat_toNat] at h
  by_cases hD : isCombohashDigestAddrB addr = true
  · by_cases h32 : w = 32
    · subst h32
      simp only [beq_self_eq_true, hD, Bool.and_self, ↓reduceIte] at h
      have hLt : (ws.map BitVec.toNat).getD ((addr.toNat - 0x4002_0600) / 4) 0 % FUnk < FUnk :=
        Nat.mod_lt _ (by decide)
      rw [ite_eq_left hLt] at h; injection h with hEq; subst hEq
      unfold withWordsFrom patchEnvFrom; dsimp only
      rw [ite_eq_right (by omega)]
      simp only [beq_self_eq_true, hD, Bool.and_self, ↓reduceIte, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      let idx := (addr.toNat - 0x4002_0600) / 4
      rw [BitVec.toNat_ofNat, Nat.mod_mod]
      by_cases hi : idx < ws.length
      · have h1 : ws.getD idx 0#32 = ws[idx] := by simp [List.getD, hi]
        have h2 : (ws.map BitVec.toNat).getD idx 0 = (ws[idx]).toNat := by simp [List.getD, hi]
        rw [h1, h2, Nat.mod_eq_of_lt (BitVec.isLt _)]
      · have h1 : ws.getD idx 0#32 = 0#32 := by simp [List.getD, hi]
        have h2 : (ws.map BitVec.toNat).getD idx 0 = 0 := by simp [List.getD, hi]
        rw [h1, h2]; rfl
    · have h32f : (w == 32) = false := beq_false_of_ne h32
      simp [hD, h32f] at h
  · have hDf : isCombohashDigestAddrB addr = false := by
      cases hc : isCombohashDigestAddrB addr; rfl; exact absurd hc hD
    by_cases hW : w ≤ 32
    · simp only [hDf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hW, decide_true,
        Bool.not_true, Bool.or_self] at h
      have hLt : (fiveCoreBaseMmioRead (t0 + dt) addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hW)
      rw [ite_eq_left hLt] at h; injection h with hEq; subst hEq
      have hNd' := envNonDigestEq_trans (withWordsFrom_nonDigestEq t0 env0 ws) hNd
      rw [hNd'.2 (t0 + dt) addr w hDf]
      apply BitVec.eq_of_toNat_eq; unfold fiveCoreBaseEnv; dsimp only
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
          Nat.mod_eq_of_lt (BitVec.isLt _)]
    · simp [hDf, hW] at h

theorem fSnapCheck_sound {t0 pc dt : Nat} {regs lo hi : List (Nat × Nat)}
    {s : FState} {st : MmioState 32}
    (hRegBnd : ∀ p ∈ regs, p.1 < 32)
    (hLoBnd : ∀ p ∈ lo, p.1 < 4 ^ 7) (hHiBnd : ∀ p ∈ hi, p.1 < 4 ^ 6)
    (hM : FStateMatches t0 s st)
    (hChk : fSnapCheck pc dt regs lo hi s = true) :
    FStateMatches t0 (mkFSnap pc dt regs lo hi) st := by
  unfold fSnapCheck at hChk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨hPc, hDt⟩, hRegs⟩, hLo⟩, hHi⟩
  have hFoldR : ∀ (l : List (Nat × Nat)) (acc : FR32),
      FRegsAgrees acc st.mach.data.regs →
      (∀ p ∈ l, p.1 < 32 ∧ s.regs.get p.1 = p.2) →
      FRegsAgrees (l.foldl (fun (r : FR32) p => r.set p.1 p.2) acc) st.mach.data.regs := by
    intro l; induction l with
    | nil => intro acc hA _; exact hA
    | cons hd tl ih =>
      intro acc hA hSub
      obtain ⟨hLt, hGet⟩ := hSub hd (by simp)
      refine ih _ (fun r hlt => ?_) (fun p hp => hSub p (by simp [hp]))
      rw [fr32_get_set acc hd.1 r.toFin.val hd.2 hLt r.toFin.isLt] at hlt ⊢
      by_cases hr0 : r.toFin.val = 0
      · have hrx : r = .x0 := (reg_toFin_eq_zero_iff r).mp hr0
        subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
      · simp only [hr0, ↓reduceIte] at hlt ⊢
        by_cases he : r.toFin.val = hd.1
        · simp only [he, ↓reduceIte] at hlt ⊢
          have h1 := hM.2.2.2.1 r (by rw [he, hGet]; exact hlt)
          rwa [he, hGet] at h1
        · simp only [he, ↓reduceIte] at hlt ⊢; exact hA r hlt
  have hFoldS : ∀ (d : Nat) (base : BitVec 32) (tSrc : FSram) (l : List (Nat × Nat))
      (acc : FSram),
      FSramAgrees d base tSrc st.mach.data.dmem →
      FSramAgrees d base acc st.mach.data.dmem →
      (∀ p ∈ l, p.1 < 4 ^ d ∧ tSrc.get d p.1 = p.2) →
      FSramAgrees d base
        (l.foldl (fun (t : FSram) p => fForceTree (t.set d p.1 p.2) id) acc)
        st.mach.data.dmem := by
    intro d base tSrc l; induction l with
    | nil => intro acc _ hA _; exact hA
    | cons hd tl ih =>
      intro acc hSrc hA hSub
      obtain ⟨hLt, hGet⟩ := hSub hd (by simp)
      refine ih _ hSrc (fun wIdx hw hlt => ?_) (fun p hp => hSub p (by simp [hp]))
      dsimp only at hlt ⊢; rw [fForceTree_eq] at hlt ⊢; dsimp only [id] at hlt ⊢
      by_cases he : wIdx = hd.1
      · subst he; rw [Tree4.get_set_same] at hlt ⊢
        have h1 := hSrc hd.1 hLt (by rw [hGet]; exact hlt)
        rwa [hGet] at h1
      · rw [Tree4.get_set_ne d acc hd.1 wIdx hd.2 hLt hw (Ne.symm he)] at hlt ⊢
        exact hA wIdx hw hlt
  have hEmptyR : FRegsAgrees FR32.empty st.mach.data.regs := by
    intro r hlt; rw [fr32_empty_get r.toFin.val r.toFin.isLt] at hlt ⊢
    by_cases hr0 : r.toFin.val = 0
    · have hrx : r = .x0 := (reg_toFin_eq_zero_iff r).mp hr0
      subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
    · simp only [hr0, ↓reduceIte] at hlt; omega
  have hEmptyS : ∀ d base, FSramAgrees d base (.leaf FUnk) st.mach.data.dmem := by
    intro d base i _ hlt; rw [vc_tree4_get_leaf] at hlt; omega
  refine ⟨by rw [← hPc]; exact hM.1, by dsimp only [mkFSnap]; rw [← hPc]; exact hM.2.1,
    by dsimp only [mkFSnap]; rw [← hDt]; exact hM.2.2.1,
    hFoldR regs FR32.empty hEmptyR (fun p hp => ⟨hRegBnd p hp, hRegs p hp⟩),
    hFoldS 7 RX_SRAM_LO_BASE s.sramLo lo (.leaf FUnk) hM.2.2.2.2.1 (hEmptyS 7 _)
      (fun p hp => ⟨hLoBnd p hp, hLo p hp⟩),
    hFoldS 6 RX_SRAM_HI_BASE s.sramHi hi (.leaf FUnk) hM.2.2.2.2.2 (hEmptyS 6 _)
      (fun p hp => ⟨hHiBnd p hp, hHi p hp⟩)⟩

/-- Direct `FStateMatches` update helpers for O(1) verified loop & CSR transitions. -/
theorem fStateMatches_of_reg_pc_dt {t0 : Nat} {fs : FState} {st st' : MmioState 32}
    {pc' dt' : Nat} {rd : Reg} {v' : Nat}
    (hM : FStateMatches t0 fs st) (hPcLt : pc' < FUnk)
    (hPc' : st'.mach.pc = pc64 (BitVec.ofNat 32 pc')) (hDt' : st'.tick = t0 + dt')
    (hDmem : st'.mach.data.dmem = st.mach.data.dmem)
    (hRegs : st'.mach.data.regs = st.mach.data.regs.set rd (BitVec.ofNat 32 v')) :
    FStateMatches t0 { fs with pc := pc', dt := dt', regs := fs.regs.set rd.toFin.val v' } st' := by
  refine ⟨hPcLt, hPc', hDt', ?_, hDmem.symm ▸ hM.2.2.2.2.1, hDmem.symm ▸ hM.2.2.2.2.2⟩
  intro r hlt
  rw [fr32_get_set fs.regs rd.toFin.val r.toFin.val v' rd.toFin.isLt r.toFin.isLt] at hlt ⊢
  rw [hRegs]
  by_cases hr0 : r.toFin.val = 0
  · have hrx : r = .x0 := (reg_toFin_eq_zero_iff r).mp hr0
    subst hrx; simp only [hr0, ↓reduceIte]; exact regFile_get_x0 _
  · simp only [hr0, ↓reduceIte] at hlt ⊢
    by_cases he : r.toFin.val = rd.toFin.val
    · have hEq : r = rd := Reg.toFin_inj.mp (Fin.ext he)
      subst hEq; simp only [↓reduceIte]
      have hne : r ≠ .x0 := fun h => hr0 (by subst h; rfl)
      exact regFile_get_set_same st.mach.data.regs hne _
    · simp only [he, ↓reduceIte] at hlt ⊢
      have hne : r ≠ rd := fun h => he (by subst h; rfl)
      rw [regFile_get_set_of_ne st.mach.data.regs (Ne.symm hne)]
      exact hM.2.2.2.1 r hlt

theorem fStateMatches_of_pc_dt {t0 : Nat} {fs : FState} {st st' : MmioState 32} {pc' dt' : Nat}
    (hM : FStateMatches t0 fs st) (hPcLt : pc' < FUnk)
    (hPc' : st'.mach.pc = pc64 (BitVec.ofNat 32 pc')) (hDt' : st'.tick = t0 + dt')
    (hDmem : st'.mach.data.dmem = st.mach.data.dmem)
    (hRegs : st'.mach.data.regs = st.mach.data.regs) :
    FStateMatches t0 { fs with pc := pc', dt := dt' } st' :=
  ⟨hPcLt, hPc', hDt', hRegs.symm ▸ hM.2.2.2.1, hDmem.symm ▸ hM.2.2.2.2.1, hDmem.symm ▸ hM.2.2.2.2.2⟩

/-- Read a known register from `FStateMatches`. -/
theorem fStateMatches_reg {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st) (r : Reg) {v : Nat} (hv : v < FUnk)
    (hGet : fs.regs.get r.toFin.val = v) :
    st.mach.data.regs.get r = BitVec.ofNat 32 v := by
  have h1 := hM.2.2.2.1 r (by rw [hGet]; exact hv); rwa [hGet] at h1

/-- Read a known `sramHi` word from `FStateMatches` as `memLoadU32`. -/
theorem fStateMatches_sramHi_u32 {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st) {wIdx v : Nat} (hw : wIdx < 4 ^ 6) (hv : v < FUnk)
    (hGet : fs.sramHi.get 6 wIdx = v) :
    memLoadU32 st.mach.data.dmem (RX_SRAM_HI_BASE +
      BitVec.ofNat 32 (4 * wIdx)) (BitVec.ofNat 32 v) := by
  have h1 := hM.2.2.2.2.2 wIdx hw (by rw [hGet]; exact hv); rw [hGet] at h1
  unfold memLoadU32; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- Read a known `sramLo` word from `FStateMatches` as `memLoadU32`. -/
theorem fStateMatches_sramLo_u32 {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st) {wIdx v : Nat} (hw : wIdx < 4 ^ 7) (hv : v < FUnk)
    (hGet : fs.sramLo.get 7 wIdx = v) :
    memLoadU32 st.mach.data.dmem (RX_SRAM_LO_BASE +
      BitVec.ofNat 32 (4 * wIdx)) (BitVec.ofNat 32 v) := by
  have h1 := hM.2.2.2.2.1 wIdx hw (by rw [hGet]; exact hv); rw [hGet] at h1
  unfold memLoadU32; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

end -- public section

/-! ## 6. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fRun_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fRun_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fSnapCheck_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fSnapCheck_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
