/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Mem
import LeanQbe.T.OpsLemmas
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeBridge

/-!
# Milestone 3: Baochip-1x LSU & Datapath Equivalence Against `Kraken.RISCV`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.DecodeDatapath`)

Zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning (`<= std3`) bridge proving that
the CEC-verified Baochip-1x `VexRiscvAxi4` Quartz LSU and end-to-end datapath agree bit-for-bit
with `Kraken.RISCV` (building on and publicly re-exporting `DecodeBridge`):

1. **LSU Memory-to-Kraken Agreement (`lsu_misaligned_eq_kraken`, `lsu_load_eq_kraken`,
   `lsu_store_eq_kraken`):**
   - Exact alignment, load formatting, and masked word-store agreement between Bao1x's live
     `Lsu` modules and `Kraken.Mem`.
2. **Datapath-to-Kraken Step Agreement (`bao1xDatapathStep`, `bao1x_datapath_eq_kraken_rv32im`):**
   - Direct agreement between Bao1x's live Quartz datapath (`DecodeSpecs.rv32DecodeEval`,
     `srcPluginFn`, `intAluFn`, `branchUnitFn`, `shiftStage1Fn`/`shiftStage2Fn` via
     `memResultMuxFn`, `mul3StageEval`, `divRun`, `lsuIsMisalignedMod`, `lsuLoadFormatMod`,
     `lsuStoreAlignMod`, `lsuByteMaskMod`) and `Kraken.RISCV.Operation.interp .rv32im` for every
     RV32IM instruction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AluBranchShift
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.RegFile
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DecodeSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DatapathIsaSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CoreStageSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

private theorem setReg_if_rfWe (regs : Kraken.RISCV.RegFile 32) (rd5 : BitVec 5) (v : BitVec 32) :
    (if BitVec.ofBool (rd5 != 0#5) == 1#1 then regs.set (Reg.ofBitVec5 rd5) v else regs) =
      regs.set (Reg.ofBitVec5 rd5) v := by
  by_cases h : rd5 = 0#5
  · subst h
    have h0 : Reg.ofBitVec5 0#5 = .x0 := rfl
    simp [h0]
  · have hne : (rd5 != 0#5) = true := bne_iff_ne.mpr h
    simp [hne]

/-! ## 3. LSU Memory-to-Kraken Agreement
(`lsu_misaligned_eq_kraken`, `lsu_load_eq_kraken`, `lsu_store_eq_kraken`) -/

/-- Little-endian 32-bit word lookup at aligned `wordAddr` in a `Mem 32`. -/
@[expose] public def readWord32? (dmem : Mem 32) (wordAddr : BitVec 32) : Option (BitVec 32) :=
  match dmem.get? wordAddr, dmem.get? (wordAddr + 1#32),
        dmem.get? (wordAddr + 2#32), dmem.get? (wordAddr + 3#32) with
  | some b0, some b1, some b2, some b3 =>
    some (b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)))
  | _, _, _, _ => none

/-- Byte-lane-masked 32-bit little-endian store at `wordAddr` in a `Mem 32`,
mirroring Bao1x's `(lsuStoreAlignMod, lsuByteMaskMod)` DataCache write interface. -/
@[expose] public def applyMaskedWord32 (dmem : Mem 32) (wordAddr data : BitVec 32)
    (mask : BitVec 4) :
    Mem 32 :=
  let m0 := if mask.getLsbD 0 then
    dmem.insert wordAddr (UInt8.ofBitVec (data.extractLsb' 0 8)) else dmem
  let m1 := if mask.getLsbD 1 then
    m0.insert (wordAddr + 1#32) (UInt8.ofBitVec (data.extractLsb' 8 8)) else m0
  let m2 := if mask.getLsbD 2 then
    m1.insert (wordAddr + 2#32) (UInt8.ofBitVec (data.extractLsb' 16 8)) else m1
  if mask.getLsbD 3 then
    m2.insert (wordAddr + 3#32) (UInt8.ofBitVec (data.extractLsb' 24 8)) else m2

/-- **LSU Misalignment Agreement (`lsu_misaligned_eq_kraken`):**
Bao1x's live `Lsu.lsuIsMisalignedMod` agrees identically with `!Kraken.RISCV.isAligned`
across byte (`.W8`), halfword (`.W16`), and word (`.W32`) accesses. -/
public theorem lsu_misaligned_eq_kraken (addr : BitVec 32) :
    (lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 0#2, ()) != 0#1) = !isAligned .W8 addr ∧
    (lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 1#2, ()) != 0#1) = !isAligned .W16 addr ∧
    (lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 2#2, ()) != 0#1) = !isAligned .W32 addr := by
  rw [lsuIsMisaligned_spec, lsuIsMisaligned_spec, lsuIsMisaligned_spec]
  simp only [rv32IsMisalignedSpec, isAligned]
  refine ⟨by rfl, ?_, ?_⟩
  · simp
  · simp [bne]

private theorem wordAddr_add_vaLo2 (addr : BitVec 32) :
    (addr &&& ~~~3#32) + (addr.extractLsb' 0 2).setWidth 32 = addr := by
  have h1 : (addr &&& ~~~3#32).toNat = (addr.toNat / 4) * 4 := by
    have hbits : ∀ i : Nat, i < 32 → (addr &&& ~~~3#32).getLsbD i =
        (BitVec.ofNat 32 ((addr.toNat / 4) * 4)).getLsbD i := by
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      have hdiv : ((addr.toNat / 4) * 4).testBit i =
          (if i < 2 then false else addr.toNat.testBit i) := by
        have hmul4 : (addr.toNat / 4) * 4 = (addr.toNat >>> 2) <<< 2 := by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        rw [hmul4, Nat.testBit_shiftLeft]
        by_cases h2 : i < 2
        · simp [h2, show ¬(2 ≤ i) by omega]
        · simp [h2, show 2 ≤ i by omega, Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega]
      rw [hdiv]
      by_cases h2 : i < 2
      · have hc : i = 0 ∨ i = 1 := by omega
        rcases hc with rfl | rfl <;> simp
      · have htrue : (~~~3#32 : BitVec 32).getLsbD i = true := by
          simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
          change !(3 : Nat).testBit i = true
          have hlt4 : (3 : Nat) < 2 ^ i :=
            Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt4]; rfl
        rw [htrue]
        simp only [h2, ↓reduceIte, Bool.and_true]
        rfl
    have heq : (addr &&& ~~~3#32) = BitVec.ofNat 32 ((addr.toNat / 4) * 4) :=
      BitVec.eq_of_getLsbD_eq hbits
    rw [heq, BitVec.toNat_ofNat]
    have := addr.isLt
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  have := addr.isLt
  rw [BitVec.toNat_add, h1, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hmod4 : addr.toNat % 4 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hmod4]
  omega

private theorem bv32_add_ne_of_lt4 (a : BitVec 32) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    a + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j := by
  intro h
  have hsub := congrArg (fun x => (x - a).toNat) h
  simp only [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)] at hsub
  exact hne hsub

private theorem ofInt8_ofBytes1 (b0 : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b0]) = b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
    UInt8.toNat]
  have h := b0.toBitVec.isLt
  omega

private theorem ofInt16_ofBytes2 (b0 b1 : UInt8) :
    BitVec.ofInt 16 (Int.ofBytes [b0, b1]) = b1.toBitVec ++ b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
    BitVec.toNat_append, UInt8.toNat, Nat.shiftLeft_eq]
  have h0 := b0.toBitVec.isLt
  have h1 := b1.toBitVec.isLt
  have hOr := Nat.two_pow_add_eq_or_of_lt (a := b1.toBitVec.toNat) (i := 8)
    (b := b0.toBitVec.toNat) h0
  rw [show (2 ^ 8 : Nat) = 256 by decide] at hOr ⊢
  rw [Nat.mul_comm b1.toBitVec.toNat 256, ← hOr]
  omega

private theorem ofInt32_ofBytes4 (b0 b1 b2 b3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
    BitVec.toNat_append, UInt8.toNat, Nat.shiftLeft_eq]
  have h0 := b0.toBitVec.isLt
  have h1 := b1.toBitVec.isLt
  have h2 := b2.toBitVec.isLt
  have h3 := b3.toBitVec.isLt
  have h01 := Nat.two_pow_add_eq_or_of_lt (a := b1.toBitVec.toNat) (i := 8)
    (b := b0.toBitVec.toNat) h0
  have h12 := Nat.two_pow_add_eq_or_of_lt (a := b2.toBitVec.toNat) (i := 16)
    (b := b1.toBitVec.toNat * 2 ^ 8 ||| b0.toBitVec.toNat) (by rw [Nat.mul_comm, ← h01]; omega)
  have h23 := Nat.two_pow_add_eq_or_of_lt (a := b3.toBitVec.toNat) (i := 24)
    (b := b2.toBitVec.toNat * 2 ^ 16 ||| (b1.toBitVec.toNat * 2 ^ 8 ||| b0.toBitVec.toNat))
    (by rw [Nat.mul_comm b2.toBitVec.toNat, ← h12, Nat.mul_comm b1.toBitVec.toNat, ← h01]; omega)
  rw [Nat.mul_comm b3.toBitVec.toNat, ← h23,
      Nat.mul_comm b2.toBitVec.toNat, ← h12,
      Nat.mul_comm b1.toBitVec.toNat, ← h01]
  omega

private theorem memWord_extracts (b0 b1 b2 b3 : UInt8) :
    let w : BitVec 32 := b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))
    w.extractLsb' 0 8 = b0.toBitVec ∧
    w.extractLsb' 8 8 = b1.toBitVec ∧
    w.extractLsb' 16 8 = b2.toBitVec ∧
    w.extractLsb' 24 8 = b3.toBitVec ∧
    w.extractLsb' 0 16 = b1.toBitVec ++ b0.toBitVec ∧
    w.extractLsb' 16 16 = b3.toBitVec ++ b2.toBitVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add, show i < 24 by omega, show i < 16 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show 8 + i < 24 by omega, show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega,
      show 8 + i - 8 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show 16 + i < 24 by omega, show ¬(16 + i < 16) by omega,
      show 16 + i - 16 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      Nat.zero_add, show i < 24 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp only [h8, show 16 + i < 24 by omega, show ¬(16 + i < 16) by omega,
        show 16 + i - 16 = i by omega, ↓reduceIte]
    · simp only [h8, show ¬(16 + i < 24) by omega, show 16 + i - 24 = i - 8 by omega, ↓reduceIte]

/-- **LSU Load Formatting Agreement (`lsu_load_eq_kraken`):**
Whenever the containing 32-bit word at `addr &&& ~~~3#32` is mapped in `dmem` with little-endian
value `memWord`, Bao1x's live `Lsu.lsuLoadFormatMod` agrees identically with `Kraken`'s
`Mem.loadInt` + sign/zero extension for every aligned RV32I load (`LB`, `LH`, `LW`, `LBU`,
`LHU`). -/
public theorem lsu_load_eq_kraken (dmem : Mem 32) (addr memWord : BitVec 32)
    (hMap : readWord32? dmem (addr &&& ~~~3#32) = some memWord) :
    (∃ i, Mem.loadInt dmem addr 1 = some i ∧
      lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 0#3, ()) =
        (BitVec.ofInt 8 i).signExtend 32) ∧
    (∃ i, Mem.loadInt dmem addr 1 = some i ∧
      lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 4#3, ()) =
        (BitVec.ofInt 8 i).zeroExtend 32) ∧
    (isAligned .W16 addr = true →
      ∃ i, Mem.loadInt dmem addr 2 = some i ∧
        lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 1#3, ()) =
          (BitVec.ofInt 16 i).signExtend 32) ∧
    (isAligned .W16 addr = true →
      ∃ i, Mem.loadInt dmem addr 2 = some i ∧
        lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 5#3, ()) =
          (BitVec.ofInt 16 i).zeroExtend 32) ∧
    (isAligned .W32 addr = true →
      ∃ i, Mem.loadInt dmem addr 4 = some i ∧
        lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 2#3, ()) =
          (BitVec.ofInt 32 i).signExtend 32) := by
  have hSum := wordAddr_add_vaLo2 addr
  generalize addr &&& ~~~3#32 = wa at hMap hSum
  unfold readWord32? at hMap
  cases h0 : dmem.get? wa with
  | none => rw [h0] at hMap; cases hMap
  | some b0 =>
  cases h1 : dmem.get? (wa + 1#32) with
  | none => rw [h0, h1] at hMap; cases hMap
  | some b1 =>
  cases h2 : dmem.get? (wa + 2#32) with
  | none => rw [h0, h1, h2] at hMap; cases hMap
  | some b2 =>
  cases h3 : dmem.get? (wa + 3#32) with
  | none => rw [h0, h1, h2, h3] at hMap; cases hMap
  | some b3 =>
  rw [h0, h1, h2, h3] at hMap
  injection hMap with hMap
  subst hMap
  have hEx := memWord_extracts b0 b1 b2 b3
  have hLd1 : ∀ (b : UInt8), dmem.get? addr = some b →
      Mem.loadInt dmem addr 1 = some (Int.ofBytes [b]) := by
    intro b hb
    rw [Std.ExtHashMap.get?_eq_getElem?] at hb
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    dsimp only [List.range, List.range.loop, List.map]
    simp [Std.ExtHashMap.get?_eq_getElem?, hb]
  have hLd2 : ∀ (ba bb : UInt8), dmem.get? addr = some ba → dmem.get? (addr + 1#32) = some bb →
      Mem.loadInt dmem addr 2 = some (Int.ofBytes [ba, bb]) := by
    intro ba bb ha hb
    rw [Std.ExtHashMap.get?_eq_getElem?] at ha hb
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    dsimp only [List.range, List.range.loop, List.map]
    simp [Std.ExtHashMap.get?_eq_getElem?, ha, hb]
  have hLd4 : dmem.get? addr = some b0 → dmem.get? (addr + 1#32) = some b1 →
      dmem.get? (addr + 2#32) = some b2 → dmem.get? (addr + 3#32) = some b3 →
      Mem.loadInt dmem addr 4 = some (Int.ofBytes [b0, b1, b2, b3]) := by
    intro ha hb hc hd
    rw [Std.ExtHashMap.get?_eq_getElem?] at ha hb hc hd
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    dsimp only [List.range, List.range.loop, List.map]
    simp [Std.ExtHashMap.get?_eq_getElem?, ha, hb, hc, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- LB
    rw [lsuLoadFormat_spec _ _ 0#3 (Or.inl rfl) (by simp [rv32IsMisalignedSpec])]
    dsimp only [rv32LoadFormatSpec, selectByte32Fn]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b0], hLd1 b0 (hSum ▸ h0), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b1], hLd1 b1 (hSum ▸ h1), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b2], hLd1 b2 (hSum ▸ h2), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.2.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b3], hLd1 b3 (hSum ▸ h3), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.2.2.1]
  · -- LBU
    rw [lsuLoadFormat_spec _ _ 4#3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by simp [rv32IsMisalignedSpec])]
    dsimp only [rv32LoadFormatSpec, selectByte32Fn]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b0], hLd1 b0 (hSum ▸ h0), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b1], hLd1 b1 (hSum ▸ h1), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b2], hLd1 b2 (hSum ▸ h2), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.2.1]
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b3], hLd1 b3 (hSum ▸ h3), ?_⟩
      rw [hva, ofInt8_ofBytes1]; simp [hEx.2.2.2.1]
  · -- LH
    intro hAl
    have hAl0' : addr.getLsbD 0 = false := by simpa [isAligned] using hAl
    have hAl0 : (addr.extractLsb' 0 2).getLsbD 0 = false := by
      rw [BitVec.getLsbD_extractLsb']; simpa using hAl0'
    rw [lsuLoadFormat_spec _ _ 1#3 (Or.inr (Or.inl rfl))
      (by unfold rv32IsMisalignedSpec
          simp only [show (1#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide,
            show (1#2 == 2#2) = false by decide, beq_self_eq_true,
            Bool.false_and, Bool.false_or, Bool.true_and, hAl0])]
    dsimp only [rv32LoadFormatSpec]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b0, b1], hLd2 b0 b1 (hSum ▸ h0) (hSum ▸ h1), ?_⟩
      rw [hva, ofInt16_ofBytes2]; simp [hEx.2.2.2.2.1]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
    · rw [hva] at hSum; simp at hSum
      have h3' : wa + 3#32 = addr + 1#32 := by
        rw [← hSum, BitVec.add_assoc]; rfl
      refine ⟨Int.ofBytes [b2, b3], hLd2 b2 b3 (hSum ▸ h2) (h3' ▸ h3), ?_⟩
      rw [hva, ofInt16_ofBytes2]; simp [hEx.2.2.2.2.2]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
  · -- LHU
    intro hAl
    have hAl0' : addr.getLsbD 0 = false := by simpa [isAligned] using hAl
    have hAl0 : (addr.extractLsb' 0 2).getLsbD 0 = false := by
      rw [BitVec.getLsbD_extractLsb']; simpa using hAl0'
    rw [lsuLoadFormat_spec _ _ 5#3 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (by unfold rv32IsMisalignedSpec
          simp only [show (5#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide,
            show (1#2 == 2#2) = false by decide, beq_self_eq_true,
            Bool.false_and, Bool.false_or, Bool.true_and, hAl0])]
    dsimp only [rv32LoadFormatSpec]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum; simp at hSum
      refine ⟨Int.ofBytes [b0, b1], hLd2 b0 b1 (hSum ▸ h0) (hSum ▸ h1), ?_⟩
      rw [hva, ofInt16_ofBytes2]; simp [hEx.2.2.2.2.1]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
    · rw [hva] at hSum; simp at hSum
      have h3' : wa + 3#32 = addr + 1#32 := by
        rw [← hSum, BitVec.add_assoc]; rfl
      refine ⟨Int.ofBytes [b2, b3], hLd2 b2 b3 (hSum ▸ h2) (h3' ▸ h3), ?_⟩
      rw [hva, ofInt16_ofBytes2]; simp [hEx.2.2.2.2.2]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
  · -- LW
    intro hAl
    have hva : addr.extractLsb' 0 2 = 0#2 := by simp [isAligned] at hAl; exact hAl
    rw [lsuLoadFormat_spec _ _ 2#3 (Or.inr (Or.inr (Or.inl rfl)))
      (by simp [rv32IsMisalignedSpec, hva])]
    dsimp only [rv32LoadFormatSpec]
    rw [hva] at hSum; simp at hSum
    refine ⟨Int.ofBytes [b0, b1, b2, b3],
      hLd4 (hSum ▸ h0) (hSum ▸ h1) (hSum ▸ h2) (hSum ▸ h3), ?_⟩
    rw [ofInt32_ofBytes4]
    exact (BitVec.signExtend_eq _).symm

private theorem toBytes1_bv8 (x : BitVec 32) :
    Int.toBytes 1 (x.setWidth 8).toInt = [UInt8.ofBitVec (x.extractLsb' 0 8)] := by
  have hEq : (x.setWidth 8).toInt =
      (Int.ofBytes [UInt8.ofBitVec (x.extractLsb' 0 8)]).bmod (256 ^ 1) := by
    have h1 := congrArg BitVec.toInt (ofInt8_ofBytes1 (UInt8.ofBitVec (x.extractLsb' 0 8)))
    rw [BitVec.toInt_ofInt] at h1
    have h2 : (UInt8.ofBitVec (x.extractLsb' 0 8)).toBitVec = x.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
    rw [h2] at h1
    simpa using h1.symm
  rw [hEq]
  exact Int.toBytes_bmod_ofBytes 1 _ rfl

private theorem toBytes2_bv16 (x : BitVec 32) :
    Int.toBytes 2 (x.setWidth 16).toInt =
      [UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8)] := by
  have hEq : (x.setWidth 16).toInt =
      (Int.ofBytes [UInt8.ofBitVec (x.extractLsb' 0 8),
                    UInt8.ofBitVec (x.extractLsb' 8 8)]).bmod (256 ^ 2) := by
    have h1 := congrArg BitVec.toInt
      (ofInt16_ofBytes2 (UInt8.ofBitVec (x.extractLsb' 0 8)) (UInt8.ofBitVec (x.extractLsb' 8 8)))
    rw [BitVec.toInt_ofInt] at h1
    have h2 : (UInt8.ofBitVec (x.extractLsb' 8 8)).toBitVec ++
        (UInt8.ofBitVec (x.extractLsb' 0 8)).toBitVec = x.setWidth 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · simp [h8]
      · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    rw [h2] at h1
    simpa using h1.symm
  rw [hEq]
  exact Int.toBytes_bmod_ofBytes 2 _ rfl

private theorem toBytes4_bv32 (x : BitVec 32) :
    Int.toBytes 4 (x.setWidth 32).toInt =
      [UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8),
       UInt8.ofBitVec (x.extractLsb' 16 8), UInt8.ofBitVec (x.extractLsb' 24 8)] := by
  have hEq : (x.setWidth 32).toInt =
      (Int.ofBytes [UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8),
                    UInt8.ofBitVec (x.extractLsb' 16 8), UInt8.ofBitVec (x.extractLsb' 24 8)]).bmod
        (256 ^ 4) := by
    have h1 := congrArg BitVec.toInt
      (ofInt32_ofBytes4 (UInt8.ofBitVec (x.extractLsb' 0 8)) (UInt8.ofBitVec (x.extractLsb' 8 8))
        (UInt8.ofBitVec (x.extractLsb' 16 8)) (UInt8.ofBitVec (x.extractLsb' 24 8)))
    rw [BitVec.toInt_ofInt] at h1
    have h2 : (UInt8.ofBitVec (x.extractLsb' 24 8)).toBitVec ++
        ((UInt8.ofBitVec (x.extractLsb' 16 8)).toBitVec ++
          ((UInt8.ofBitVec (x.extractLsb' 8 8)).toBitVec ++
            (UInt8.ofBitVec (x.extractLsb' 0 8)).toBitVec)) = x.setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h, show i < 16 by omega, show i < 24 by omega]
      · simp [show ¬(i < 8) by omega, h2, show i < 24 by omega,
          show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · simp [show ¬(i < 16) by omega, h2,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [show ¬(i < 24) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    rw [h2] at h1
    simpa using h1.symm
  rw [hEq]
  exact Int.toBytes_bmod_ofBytes 4 _ rfl

private theorem storeBytes_singleton (m : Mem 32) (a : BitVec 32) (b : UInt8) :
    Mem.storeBytes m a [b] = m.insert a b := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp only [LeanQbe.T.mem_storeBytes_def, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union,
    get?_At _ _ _ (by simp : ([b] : List UInt8).length ≤ 2 ^ 32), Std.ExtHashMap.getElem?_insert]
  by_cases hk : a = k
  · subst hk; simp
  · have hne : (k - a).toNat ≠ 0 := by
      intro h0
      have hka : k - a = 0#32 := BitVec.eq_of_toNat_eq h0
      have : k = a := by
        have := congrArg (· + a) hka
        simpa [BitVec.sub_add_cancel] using this
      exact hk this.symm
    have hge : ([b] : List UInt8).length ≤ (k - a).toNat := by
      change 1 ≤ (k - a).toNat; omega
    rw [List.getElem?_eq_none hge]
    simp [beq_false_of_ne hk]

private theorem storeBytes_pair (m : Mem 32) (a : BitVec 32) (b0 b1 : UInt8) :
    Mem.storeBytes m a [b0, b1] = (m.insert a b0).insert (a + 1#32) b1 := by
  have h1 : Mem.storeBytes m a ([b0] ++ [b1]) =
      Mem.storeBytes (Mem.storeBytes m a [b0]) (a + 1#32) [b1] := by
    simp only [LeanQbe.T.mem_storeBytes_def]
    rw [List.At_append [b0] [b1] a (by simp)]
    apply Std.ExtHashMap.ext_getElem?; intro k
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    cases ([b1].At (a + 1#32))[k]? <;> cases ([b0].At a)[k]? <;> rfl
  change Mem.storeBytes m a ([b0] ++ [b1]) = _
  rw [h1, storeBytes_singleton, storeBytes_singleton]

private theorem storeBytes_quad (m : Mem 32) (a : BitVec 32) (b0 b1 b2 b3 : UInt8) :
    Mem.storeBytes m a [b0, b1, b2, b3] =
      (((m.insert a b0).insert (a + 1#32) b1).insert (a + 2#32) b2).insert (a + 3#32) b3 := by
  have h1 : Mem.storeBytes m a ([b0, b1] ++ [b2, b3]) =
      Mem.storeBytes (Mem.storeBytes m a [b0, b1]) (a + 2#32) [b2, b3] := by
    simp only [LeanQbe.T.mem_storeBytes_def]
    rw [List.At_append [b0, b1] [b2, b3] a (by simp)]
    apply Std.ExtHashMap.ext_getElem?; intro k
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    cases ([b2, b3].At (a + 2#32))[k]? <;> cases ([b0, b1].At a)[k]? <;> rfl
  change Mem.storeBytes m a ([b0, b1] ++ [b2, b3]) = _
  rw [h1, storeBytes_pair, storeBytes_pair]
  have h3 : a + 2#32 + 1#32 = a + 3#32 := by rw [BitVec.add_assoc]; rfl
  rw [h3]

private theorem storeAlign_sb_extracts (rs2 : BitVec 32) :
    let d := rv32StoreAlignSpec 0#2 rs2
    d.extractLsb' 0 8 = rs2.extractLsb' 0 8 ∧
    d.extractLsb' 8 8 = rs2.extractLsb' 0 8 ∧
    d.extractLsb' 16 8 = rs2.extractLsb' 0 8 ∧
    d.extractLsb' 24 8 = rs2.extractLsb' 0 8 := by
  dsimp only [rv32StoreAlignSpec]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, show i < 16 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add,
      show 8 + i < 16 by omega, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add,
      show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add,
      show ¬(24 + i < 16) by omega, show ¬(24 + i - 16 < 8) by omega,
      show 24 + i - 16 - 8 = i by omega, ↓reduceIte]

private theorem storeAlign_sh_extracts (rs2 : BitVec 32) :
    let d := rv32StoreAlignSpec 1#2 rs2
    d.extractLsb' 0 8 = rs2.extractLsb' 0 8 ∧
    d.extractLsb' 8 8 = rs2.extractLsb' 8 8 ∧
    d.extractLsb' 16 8 = rs2.extractLsb' 0 8 ∧
    d.extractLsb' 24 8 = rs2.extractLsb' 8 8 := by
  dsimp only [rv32StoreAlignSpec]
  simp only [show (1#2 == 0#2) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, show i < 16 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add, show 8 + i < 16 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add,
      show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega,
      show i < 16 by omega, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, Nat.zero_add,
      show ¬(24 + i < 16) by omega, show 24 + i - 16 = 8 + i by omega,
      show 8 + i < 16 by omega, ↓reduceIte]

/-- **LSU Store Alignment & Masking Agreement (`lsu_store_eq_kraken`):**
Whenever the containing 32-bit word at `addr &&& ~~~3#32` is mapped in `dmem`, applying
Bao1x's live `(lsuStoreAlignMod, lsuByteMaskMod)` masked word store equals `Kraken`'s
`Mem.storeInt` (and guarantees `Mem.loadInt` is `some`) for every aligned RV32I store
(`SB`, `SH`, `SW`). -/
public theorem lsu_store_eq_kraken (dmem : Mem 32) (addr rs2 : BitVec 32)
    (hMap : (readWord32? dmem (addr &&& ~~~3#32)).isSome = true) :
    let wordAddr := addr &&& ~~~3#32
    let vaLo2 := addr.extractLsb' 0 2
    ((Mem.loadInt dmem addr 1).isSome = true ∧
      applyMaskedWord32 dmem wordAddr (lsuStoreAlignMod.eval (0#2, rs2, ()))
        (lsuByteMaskMod.eval (vaLo2, 0#2, ())) =
        Mem.storeInt dmem addr 1 (rs2.setWidth 8).toInt) ∧
    (isAligned .W16 addr = true →
      (Mem.loadInt dmem addr 2).isSome = true ∧
      applyMaskedWord32 dmem wordAddr (lsuStoreAlignMod.eval (1#2, rs2, ()))
        (lsuByteMaskMod.eval (vaLo2, 1#2, ())) =
        Mem.storeInt dmem addr 2 (rs2.setWidth 16).toInt) ∧
    (isAligned .W32 addr = true →
      (Mem.loadInt dmem addr 4).isSome = true ∧
      applyMaskedWord32 dmem wordAddr (lsuStoreAlignMod.eval (2#2, rs2, ()))
        (lsuByteMaskMod.eval (vaLo2, 2#2, ())) =
        Mem.storeInt dmem addr 4 (rs2.setWidth 32).toInt) := by
  cases hW : readWord32? dmem (addr &&& ~~~3#32) with
  | none => rw [hW] at hMap; cases hMap
  | some memWord =>
  have hLd := lsu_load_eq_kraken dmem addr memWord hW
  have hSum := wordAddr_add_vaLo2 addr
  dsimp only
  generalize addr &&& ~~~3#32 = wa at hSum ⊢
  have hSbEx := storeAlign_sb_extracts rs2
  have hShEx := storeAlign_sh_extracts rs2
  refine ⟨?_, ?_, ?_⟩
  · -- SB
    obtain ⟨i, hi, _⟩ := hLd.1
    refine ⟨by simp [hi], ?_⟩
    rw [lsuStoreAlign_spec, lsuByteMask_spec]
    rw [LeanQbe.T.mem_storeInt_def, toBytes1_bv8, storeBytes_singleton]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum ⊢; simp at hSum
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, hSbEx.1]
    · rw [hva] at hSum ⊢; simp at hSum
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, hSbEx.2.1]
    · rw [hva] at hSum ⊢; simp at hSum
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, hSbEx.2.2.1]
    · rw [hva] at hSum ⊢; simp at hSum
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, hSbEx.2.2.2]
  · -- SH
    intro hAl
    obtain ⟨i, hi, _⟩ := hLd.2.2.1 hAl
    refine ⟨by simp [hi], ?_⟩
    have hAl0' : addr.getLsbD 0 = false := by simpa [isAligned] using hAl
    have hAl0 : (addr.extractLsb' 0 2).getLsbD 0 = false := by
      rw [BitVec.getLsbD_extractLsb']; simpa using hAl0'
    rw [lsuStoreAlign_spec, lsuByteMask_spec]
    rw [LeanQbe.T.mem_storeInt_def, toBytes2_bv16, storeBytes_pair]
    rcases bv2_cases (addr.extractLsb' 0 2) with hva | hva | hva | hva
    · rw [hva] at hSum ⊢; simp at hSum
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, hShEx.1, hShEx.2.1]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
    · rw [hva] at hSum ⊢; simp at hSum
      have h3' : wa + 3#32 = addr + 1#32 := by
        rw [← hSum, BitVec.add_assoc]; rfl
      simp [applyMaskedWord32, rv32ByteMaskSpec, hSum, h3', hShEx.2.2.1, hShEx.2.2.2]
    · rw [hva] at hAl0; exact absurd hAl0 (by decide)
  · -- SW
    intro hAl
    obtain ⟨i, hi, _⟩ := hLd.2.2.2.2 hAl
    refine ⟨by simp [hi], ?_⟩
    have hva : addr.extractLsb' 0 2 = 0#2 := by simp [isAligned] at hAl; exact hAl
    rw [lsuStoreAlign_spec, lsuByteMask_spec]
    rw [LeanQbe.T.mem_storeInt_def, toBytes4_bv32, storeBytes_quad]
    rw [hva] at hSum ⊢; simp at hSum
    simp [applyMaskedWord32, rv32ByteMaskSpec, rv32StoreAlignSpec, hSum]

/-! ## 4. Datapath-to-Kraken Step Agreement
(`bao1xDatapathStep`, `bao1x_datapath_eq_kraken_rv32im`) -/

private theorem bv32_hi_append_zero_eq_and_not1 (x : BitVec 32) :
    ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0; simp
  · have hge : ¬(i < 1) := by omega
    have hlt31 : i - 1 < 31 := by omega
    have h1 : 1 + (i - 1) = i := by omega
    have hnot1 : (1#32 : BitVec 32).getLsbD i = false := by
      change (1 : Nat).testBit i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hge, ↓reduceIte, BitVec.getLsbD_extractLsb', hlt31, decide_true, Bool.true_and,
      h1, hnot1, Bool.not_false, Bool.and_true]

private theorem bv32_even_hi_append_zero (x : BitVec 32) (hx : x.getLsbD 0 = false) :
    ((x.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h0 : i = 0
  · subst h0; simp only [show (0 : Nat) < 1 by decide, ↓reduceIte, BitVec.getLsbD_zero, hx]
  · have hge : ¬(i < 1) := by omega
    have hlt31 : i - 1 < 31 := by omega
    have h1 : 1 + (i - 1) = i := by omega
    simp only [hge, ↓reduceIte, BitVec.getLsbD_extractLsb', hlt31, decide_true, Bool.true_and, h1]

private theorem bv32_add_even (a b : BitVec 32)
    (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  have ha0 : a.toNat % 2 = 0 := by
    have : a.toNat.testBit 0 = false := ha
    rw [Nat.testBit_zero] at this; simp at this; omega
  have hb0 : b.toNat % 2 = 0 := by
    have : b.toNat.testBit 0 = false := hb
    rw [Nat.testBit_zero] at this; simp at this; omega
  change (a + b).toNat.testBit 0 = false
  rw [Nat.testBit_zero, BitVec.toNat_add]
  have : ((a.toNat + b.toNat) % 2 ^ 32) % 2 = 0 := by omega
  simp [this]

private theorem immB_even (w : BitVec 32) :
    ((Kraken.RISCV.rvImmB w).toBitVec.setWidth 32).getLsbD 0 = false := by
  rw [← (imm_extract_eq_kraken w).2.2.1]
  dsimp only [AluBranchShift.immB, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [BitVec.getLsbD_signExtend, show (0 : Nat) < 32 by decide,
    show (0 : Nat) < 13 by decide,
    show (0 : Nat) < 1 by decide, show (0 : Nat) < 1 + 4 by decide,
    show (0 : Nat) < Nat.add 1 4 + 6 by decide, show (0 : Nat) < (Nat.add 1 4).add 6 + 1 by decide,
    decide_true, Bool.true_and, ↓reduceIte,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_zero]

private theorem immJ_even (w : BitVec 32) :
    ((Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32).getLsbD 0 = false := by
  rw [← (imm_extract_eq_kraken w).2.2.2.2]
  dsimp only [AluBranchShift.immJ, QExpr.interp, QUnop.interp, QBinop.interp]
  simp only [BitVec.getLsbD_signExtend, show (0 : Nat) < 32 by decide,
    show (0 : Nat) < 21 by decide,
    show (0 : Nat) < 1 by decide, show (0 : Nat) < 1 + 10 by decide,
    show (0 : Nat) < Nat.add 1 10 + 1 by decide,
    show (0 : Nat) < (Nat.add 1 10).add 1 + 8 by decide,
    decide_true, Bool.true_and, ↓reduceIte,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_zero]

private theorem immI_lo5 (w : BitVec 32) :
    ((AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var (w.extractLsb' 7 25))).interp).extractLsb' 0 5 = w.extractLsb' 20 5 := by
  dsimp only [AluBranchShift.immI, QExpr.interp, QUnop.interp]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h12 : i < 12 := by omega
  have h32 : i < 32 := by omega
  have h25 : 13 + i < 25 := by omega
  have h20 : 7 + (13 + i) = 20 + i := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, h12, h32, h25, h20,
    decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem bv32_extract05_toNat (x : BitVec 32) :
    (x.extractLsb' 0 5).toNat = x.toNat % 32 := by
  simp [BitVec.extractLsb'_toNat]

private theorem int64_add_setWidth32 (a b : Int64) :
    (a + b).toBitVec.setWidth 32 = a.toBitVec.setWidth 32 + b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdiv, ← Nat.add_mod]

private theorem branchUnit_b_eval (rs1 : BitVec 32) (pcHi : BitVec 31) (instHi : BitVec 25)
    (src : SrcOut.qtype.interp) :
    let f3 := instHi.extractLsb' 5 3
    (BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pcHi, instHi, src, ()))).branchDo =
      (if (BitVec.ofBool (f3.extractLsb' 1 2 == 0#2) != 0#1) = true then
        BitVec.ofBool (src.1 == src.2.1) ^^^ f3.extractLsb' 0 1
       else if (f3.extractLsb' 2 1 != 0#1) = true then
        src.2.2.2.1 ^^^ f3.extractLsb' 0 1
       else src.2.2.2.1) ^^^ 0#1 ∧
    (BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pcHi, instHi, src, ()))).targetPcHi =
      (((pcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) +
        (AluBranchShift.immB (var := QType.interp) (fn := QType.interpFn)
          (.var instHi)).interp).extractLsb' 1 31 :=
  ⟨rfl, rfl⟩

private theorem setMachineData_if_rfWe (s : MachineData 32) (rd5 : BitVec 5) (v : BitVec 32) :
    (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
      { s with regs := s.regs.set (Reg.ofBitVec5 rd5) v }
     else s) = { s with regs := s.regs.set (Reg.ofBitVec5 rd5) v } := by
  by_cases h : rd5 = 0#5
  · subst h
    have h0 : Reg.ofBitVec5 0#5 = .x0 := rfl
    simp [h0]
  · simp [bne_iff_ne.mpr h]

private theorem bv32_setWidth_zeroExtend64 (x : BitVec 32) :
    (x.zeroExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem branch_cond_of_ctrl (rs1 rs2 pc : BitVec 32) (w : BitVec 32)
    (hPcEven : pc.getLsbD 0 = false) :
    let instHi := w.extractLsb' 7 25
    let mkSrc (lUns : BitVec 1) : SrcOut.qtype.interp :=
      evalQFns srcPluginFn (0#1, rs1, rs2, pc, instHi,
        Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns, 1#1, ())
    let evalBr (lUns : BitVec 1) := BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.b.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, mkSrc lUns, ()))
    (w.extractLsb' 12 3 = 0#3 → (evalBr 0#1).branchDo = BitVec.ofBool (rs1 == rs2)) ∧
    (w.extractLsb' 12 3 = 1#3 → (evalBr 1#1).branchDo = BitVec.ofBool (rs1 != rs2)) ∧
    (w.extractLsb' 12 3 = 4#3 → (evalBr 0#1).branchDo = BitVec.ofBool (rs1.slt rs2)) ∧
    (w.extractLsb' 12 3 = 5#3 → (evalBr 0#1).branchDo = BitVec.ofBool (!rs1.slt rs2)) ∧
    (w.extractLsb' 12 3 = 6#3 → (evalBr 1#1).branchDo = BitVec.ofBool (rs1.ult rs2)) ∧
    (w.extractLsb' 12 3 = 7#3 → (evalBr 1#1).branchDo = BitVec.ofBool (!rs1.ult rs2)) ∧
    ∀ lUns, (((evalBr lUns).targetPcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) =
      pc + (Kraken.RISCV.rvImmB w).toBitVec.setWidth 32 := by
  have hf3 : (w.extractLsb' 7 25).extractLsb' 5 3 = w.extractLsb' 12 3 :=
    bv_extract_extract w (by decide)
  have hS1 : ∀ lUns, (evalQFns srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns, 1#1, ())).1 = rs1 := fun _ => rfl
  have hS2 : ∀ lUns, (evalQFns srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns, 1#1, ())).2.1 = rs2 := fun _ => rfl
  have hSlt : (evalQFns srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1, 1#1, ())).2.2.2.1 =
      BitVec.ofBool (rs1.slt rs2) :=
    (srcPlugin_less_spec (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1, 1#1, ()) rfl rfl).2
  have hUlt : (evalQFns srcPluginFn (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 1#1, 1#1, ())).2.2.2.1 =
      BitVec.ofBool (rs1.ult rs2) :=
    (srcPlugin_less_spec (0#1, rs1, rs2, pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 1#1, 1#1, ()) rfl rfl).2
  have hImmB := (imm_extract_eq_kraken w).2.2.1
  have hPcRec : ((pc.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = pc :=
    bv32_even_hi_append_zero pc hPcEven
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hS1, hS2]
    simp only [show (0#3 : BitVec 3).extractLsb' 1 2 = 0#2 by decide,
      show (0#3 : BitVec 3).extractLsb' 0 1 = 0#1 by decide,
      beq_self_eq_true, bv1_ofBool_true, bv1_one_ne_zero, ↓reduceIte, bv1_xor_zero]
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hS1, hS2]
    simp only [show (1#3 : BitVec 3).extractLsb' 1 2 = 0#2 by decide,
      show (1#3 : BitVec 3).extractLsb' 0 1 = 1#1 by decide,
      beq_self_eq_true, bv1_ofBool_true, bv1_one_ne_zero, ↓reduceIte, bv1_xor_zero]
    simp only [bne]
    cases (rs1 == rs2) <;> decide
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hSlt]
    simp only [show (4#3 : BitVec 3).extractLsb' 1 2 = 2#2 by decide,
      show (2#2 == 0#2) = false by decide,
      show (4#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
      show (4#3 : BitVec 3).extractLsb' 0 1 = 0#1 by decide,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv1_xor_zero]
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hSlt]
    simp only [show (5#3 : BitVec 3).extractLsb' 1 2 = 2#2 by decide,
      show (2#2 == 0#2) = false by decide,
      show (5#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
      show (5#3 : BitVec 3).extractLsb' 0 1 = 1#1 by decide,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv1_xor_zero]
    cases rs1.slt rs2 <;> decide
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hUlt]
    simp only [show (6#3 : BitVec 3).extractLsb' 1 2 = 3#2 by decide,
      show (3#2 == 0#2) = false by decide,
      show (6#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
      show (6#3 : BitVec 3).extractLsb' 0 1 = 0#1 by decide,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv1_xor_zero]
  · intro hf; dsimp only; rw [(branchUnit_b_eval _ _ _ _).1, hf3, hf, hUlt]
    simp only [show (7#3 : BitVec 3).extractLsb' 1 2 = 3#2 by decide,
      show (3#2 == 0#2) = false by decide,
      show (7#3 : BitVec 3).extractLsb' 2 1 = 1#1 by decide,
      show (7#3 : BitVec 3).extractLsb' 0 1 = 1#1 by decide,
      bv1_ofBool_false, bv1_zero_ne_zero, bv1_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      bv1_xor_zero]
    cases rs1.ult rs2 <;> decide
  · intro lUns; dsimp only; rw [(branchUnit_b_eval _ _ _ _).2, hImmB, hPcRec]
    exact bv32_even_hi_append_zero _ (bv32_add_even pc _ hPcEven (immB_even w))

/-- Control-parameterized Bao1x live Quartz datapath step (separated from decode for modular
per-class proof composition). -/
@[expose] public def bao1xDatapathStepOfCtrl (c : DecodedCtrlRec) (w : BitVec 32) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    Kraken.RISCV.Effects 32 :=
  if c.isCsr == 1#1 then .unimplemented "Zicsr extension disabled"
  else if c.memMgmt == 1#1 then .unimplemented "cflush.d.l1 disabled"
  else if c.memEn == 1#1 && (c.memLrsc == 1#1 || c.memAmo == 1#1) then
    .unimplemented "A extension disabled"
  else match c.envCtrl with
  | .ecall  => .unimplemented "ecall"
  | .ebreak => .unimplemented "ebreak"
  | .xret   => .unimplemented "MRET requires M-mode"
  | .wfi    => .unimplemented "WFI requires M-mode"
  | _ =>
    let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
    let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    let instHi := w.extractLsb' 7 25
    let f3 := w.extractLsb' 12 3
    let srcOut := evalQFns srcPluginFn
      (0#1, rs1, rs2, pc, instHi, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let aluOut := evalQFns intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
    let brOut := BranchOut.ofQ (evalQFns branchUnitFn
      (c.branchCtrl.toQ, 0#1, 0#1, rs1, pc.extractLsb' 1 31, instHi, srcOut, ()))
    let shamt := srcOut.2.1.extractLsb' 0 5
    let sh1 := evalQFns shiftStage1Fn
      (({ shCtrl := c.shiftCtrl, src1 := srcOut.1, shamt := shamt } : ShiftStage1In)).toQ
    let divRes := DatapathIsaSpecs.divRun (w.extractLsb' 13 1) c.isRs1Signed rs1 rs2
    let memOut := evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := c.shiftCtrl, isDiv := c.isDiv, isCsr := c.isCsr
        , shiftRight := sh1, exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
          MemResultMuxIn)).toQ
    let mulRes := Rv32DatapathRef.mul3StageEval (MulOp.ofQ (w.extractLsb' 12 2)) rs1 rs2
    if c.memEn == 1#1 then
      let effAddr := srcOut.2.2.1
      let wordAddr := effAddr &&& ~~~3#32
      let vaLo2 := effAddr.extractLsb' 0 2
      let lsuSize := f3.extractLsb' 0 2
      let nBytes : Nat := 1 <<< lsuSize.toNat
      if lsuIsMisalignedMod.eval (vaLo2, lsuSize, ()) != 0#1 then
        .gp_unaligned effAddr nBytes
      else if c.memWr == 1#1 then
        Kraken.require_access .require_write_access effAddr (BitVec.ofNat 32 nBytes) fun _ =>
          let storeWord := lsuStoreAlignMod.eval (lsuSize, rs2, ())
          let storeMask := lsuByteMaskMod.eval (vaLo2, lsuSize, ())
          next { s with dmem := applyMaskedWord32 s.dmem wordAddr storeWord storeMask }
      else
        Kraken.require_access .require_read_access effAddr (BitVec.ofNat 32 nBytes) fun _ =>
          match readWord32? s.dmem wordAddr with
          | some memWord =>
            let loadVal := lsuLoadFormatMod.eval (memWord, vaLo2, f3, ())
            let regs' := if c.rfWe == 1#1 then s.regs.set rd loadVal else s.regs
            next { s with regs := regs' }
          | none => .unimplemented "bao1xDatapathStep: unmapped word"
    else
      let wbVal := if c.isMul == 1#1 then mulRes else memOut
      let s' := if c.rfWe == 1#1 then { s with regs := s.regs.set rd wbVal } else s
      if brOut.branchDo == 1#1 then
        let tgt32 : BitVec 32 := (brOut.targetPcHi ++ 0#1).cast (by decide)
        match c.branchCtrl with
        | .jalr =>
          if tgt32.getLsbD 1 then .gp_unaligned tgt32 4
          else jmp32 tgt32 s'
        | _ => jmp32 tgt32 s'
      else
        next s'

/-- Live Bao1x Quartz datapath single-instruction evaluation for a 32-bit RV32IM word `w` at
32-bit PC `pc`, directly composing the CEC-verified Bao1x Quartz modules:
- Decode: `DecodeSpecs.rv32DecodeEval`
- Execute: `srcPluginFn`, `intAluFn`, `branchUnitFn`, `shiftStage1Fn`
- Memory: `memResultMuxFn` (composing `shiftStage2Fn`), `DatapathIsaSpecs.divRun`,
  `lsuIsMisalignedMod`, `lsuLoadFormatMod`, `lsuStoreAlignMod`, `lsuByteMaskMod`
- WriteBack: `Rv32DatapathRef.mul3StageEval`, `rfWe` x0-protected register update. -/
@[expose] public def bao1xDatapathStep (w : BitVec 32) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32) :
    Kraken.RISCV.Effects 32 :=
  bao1xDatapathStepOfCtrl (Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl w pc s next jmp32

/-- Word-granularity RAM mapping precondition for aligned memory instructions:
whenever `w` decodes to a memory access whose effective address is naturally aligned,
the containing 32-bit word `[effAddr &&& ~~~3#32, +4)` is mapped in `s.dmem`. -/
@[expose] public def bao1xMemWordMappedOfCtrl (c : DecodedCtrlRec) (w : BitVec 32) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32) : Prop :=
  let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
  let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
  let instHi := w.extractLsb' 7 25
  let f3 := w.extractLsb' 12 3
  let srcOut := evalQFns srcPluginFn
    (0#1, rs1, rs2, pc, instHi, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
     c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
  let effAddr := srcOut.2.2.1
  c.memEn = 1#1 →
  lsuIsMisalignedMod.eval (effAddr.extractLsb' 0 2, f3.extractLsb' 0 2, ()) = 0#1 →
  (readWord32? s.dmem (effAddr &&& ~~~3#32)).isSome = true

/-- Word-granularity RAM mapping precondition specialized to live `DecodeSpecs.rv32DecodeEval`. -/
@[expose] public def bao1xMemWordMapped (w : BitVec 32) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32) : Prop :=
  bao1xMemWordMappedOfCtrl (Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w)).ctrl w pc s

private theorem memMux_eq_alu_of_disable (aluOut divRes : BitVec 32) (src1 : BitVec 32)
    (shamt : BitVec 5) :
    evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := .disable, isDiv := 0#1, isCsr := 0#1
        , shiftRight := evalQFns shiftStage1Fn
            (({ shCtrl := .disable, src1 := src1, shamt := shamt } : ShiftStage1In)).toQ
        , exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
          MemResultMuxIn)).toQ = aluOut := by
  have hm := (memResultMux_priority_spec
    { memValid := 1#1, shCtrl := .disable, isDiv := 0#1, isCsr := 0#1
    , shiftRight := evalQFns shiftStage1Fn
        (({ shCtrl := .disable, src1 := src1, shamt := shamt } : ShiftStage1In)).toQ
    , exRfData := aluOut, divResult := divRes, csrRead := 0#32 }).2.2.2 rfl rfl rfl
  rw [hm]
  exact shift_involution_spec .disable src1 shamt aluOut

private theorem memMux_eq_shift (shCtrl : ShiftCtrl) (aluOut divRes src1 : BitVec 32)
    (shamt : BitVec 5) :
    evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := shCtrl, isDiv := 0#1, isCsr := 0#1
        , shiftRight := evalQFns shiftStage1Fn
            (({ shCtrl := shCtrl, src1 := src1, shamt := shamt } : ShiftStage1In)).toQ
        , exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
          MemResultMuxIn)).toQ =
      match shCtrl with
      | .sll     => src1 <<< shamt.toNat
      | .srl     => src1 >>> shamt.toNat
      | .sra     => BitVec.sshiftRight src1 shamt.toNat
      | .disable => aluOut := by
  have hm := (memResultMux_priority_spec
    { memValid := 1#1, shCtrl := shCtrl, isDiv := 0#1, isCsr := 0#1
    , shiftRight := evalQFns shiftStage1Fn
        (({ shCtrl := shCtrl, src1 := src1, shamt := shamt } : ShiftStage1In)).toQ
    , exRfData := aluOut, divResult := divRes, csrRead := 0#32 }).2.2.2 rfl rfl rfl
  rw [hm]
  exact shift_involution_spec shCtrl src1 shamt aluOut

private theorem memMux_eq_div (shCtrl : ShiftCtrl) (sh1 aluOut divRes : BitVec 32) :
    evalQFns memResultMuxFn
      (({ memValid := 1#1, shCtrl := shCtrl, isDiv := 1#1, isCsr := 0#1
        , shiftRight := sh1, exRfData := aluOut, divResult := divRes, csrRead := 0#32 } :
          MemResultMuxIn)).toQ = divRes :=
  (memResultMux_priority_spec
    { memValid := 1#1, shCtrl := shCtrl, isDiv := 1#1, isCsr := 0#1
    , shiftRight := sh1, exRfData := aluOut, divResult := divRes, csrRead := 0#32 }).2.2.1
    rfl rfl rfl

private theorem brOut_inc_branchDo (rs1 : BitVec 32) (pcHi : BitVec 31) (instHi : BitVec 25)
    (srcOut : SrcOut.qtype.interp) :
    (BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.inc.toQ, 0#1, 0#1, rs1, pcHi, instHi, srcOut, ()))).branchDo = 0#1 := by
  change (0#1 ^^^ 0#1) = 0#1; decide

private theorem brOut_jal_spec (rs1 : BitVec 32) (pcHi : BitVec 31) (w : BitVec 32)
    (srcOut : SrcOut.qtype.interp) :
    let br := BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.jal.toQ, 0#1, 0#1, rs1, pcHi, w.extractLsb' 7 25, srcOut, ()))
    br.branchDo = 1#1 ∧
    br.targetPcHi = (((pcHi ++ 0#1).cast (by decide : 31 + 1 = 32)) +
      (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32).extractLsb' 1 31 := by
  refine ⟨by change (1#1 ^^^ 0#1) = 1#1; decide, ?_⟩
  have hImmJ := (imm_extract_eq_kraken w).2.2.2.2
  dsimp only [BranchOut.ofQ, evalQFns, branchUnitFn, branchUnitCore,
    BranchUnitIn.qtype, BranchOut.qtype, BranchCtrl.toQ,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rw [← hImmJ]; rfl

private theorem brOut_jalr_spec (rs1 : BitVec 32) (pcHi : BitVec 31) (w : BitVec 32)
    (srcOut : SrcOut.qtype.interp) :
    let br := BranchOut.ofQ (evalQFns branchUnitFn
      (BranchCtrl.jalr.toQ, 0#1, 0#1, rs1, pcHi, w.extractLsb' 7 25, srcOut, ()))
    br.branchDo = 1#1 ∧
    br.targetPcHi = (rs1 + (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32).extractLsb' 1 31 := by
  refine ⟨by change (1#1 ^^^ 0#1) = 1#1; decide, ?_⟩
  have hImmI := (imm_extract_eq_kraken w).1
  dsimp only [BranchOut.ofQ, evalQFns, branchUnitFn, branchUnitCore,
    BranchUnitIn.qtype, BranchOut.qtype, BranchCtrl.toQ,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rw [← hImmI]; rfl

private theorem datapath_eq_branch [Kraken.Labels]
    (d : Rv32DecodedRec) (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decodeBranch w = some ins)
    (hctrl : Bao1xCtrlExpect w ins.op d)
    (hPcLo : p.lower.toBitVec.setWidth 32 = pc)
    (hPcEven : pc.getLsbD 0 = false) :
    bao1xDatapathStepOfCtrl d.ctrl w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  rcases d with ⟨dL, dR1, dR2, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hOpCtrl⟩
  unfold Kraken.RISCV.decodeBranch at hdec
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2] at hdec
  have hBrSpec := branch_cond_of_ctrl
    (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
    (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc w hPcEven
  rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
      show (2#3 == 1#3) = false by decide, show (2#3 == 4#3) = false by decide,
      show (2#3 == 5#3) = false by decide, show (2#3 == 6#3) = false by decide,
      show (2#3 == 7#3) = false by decide, show (3#3 == 0#3) = false by decide,
      show (3#3 == 1#3) = false by decide, show (3#3 == 4#3) = false by decide,
      show (3#3 == 5#3) = false by decide, show (3#3 == 6#3) = false by decide,
      show (3#3 == 7#3) = false by decide, show (4#3 == 0#3) = false by decide,
      show (4#3 == 1#3) = false by decide, show (5#3 == 0#3) = false by decide,
      show (5#3 == 1#3) = false by decide, show (5#3 == 4#3) = false by decide,
      show (6#3 == 0#3) = false by decide, show (6#3 == 1#3) = false by decide,
      show (6#3 == 4#3) = false by decide, show (6#3 == 5#3) = false by decide,
      show (7#3 == 0#3) = false by decide, show (7#3 == 1#3) = false by decide,
      show (7#3 == 4#3) = false by decide, show (7#3 == 5#3) = false by decide,
      show (7#3 == 6#3) = false by decide] at hdec
  all_goals cases hdec
  all_goals
    rcases hOpCtrl with
      ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hLUns, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    unfold bao1xDatapathStepOfCtrl
    dsimp only at *
    rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
    rw [hS1, hS2, hFz, hSub, hLUns, hBr, hSh, hMul, hDiv, hRfWe]
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    simp only [show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      int64_add_setWidth32, hPcLo]
  · rw [hBrSpec.1 hf, hBrSpec.2.2.2.2.2.2 0#1, bv1_ofBool_eq_one]
  · rw [hBrSpec.2.1 hf, hBrSpec.2.2.2.2.2.2 1#1, bv1_ofBool_eq_one]
  · rw [hBrSpec.2.2.1 hf, hBrSpec.2.2.2.2.2.2 0#1, bv1_ofBool_eq_one]
  · rw [hBrSpec.2.2.2.1 hf, hBrSpec.2.2.2.2.2.2 0#1, bv1_ofBool_eq_one]
  · rw [hBrSpec.2.2.2.2.1 hf, hBrSpec.2.2.2.2.2.2 1#1, bv1_ofBool_eq_one]
  · rw [hBrSpec.2.2.2.2.2.1 hf, hBrSpec.2.2.2.2.2.2 1#1, bv1_ofBool_eq_one]

private theorem zext32_ofBool_eq_ite (b : Bool) :
    BitVec.zeroExtend 32 (BitVec.ofBool b) = if b then 1#32 else 0#32 := by
  cases b <;> rfl

private theorem qIntAlu_sltSltu (bw : AluBitwiseCtrl) (src : SrcOut.qtype.interp) :
    evalQFns intAluFn (AluCtrl.sltSltu.toQ, bw.toQ, src, ()) =
      BitVec.zeroExtend 32 src.2.2.2.1 := rfl

private theorem qSrcPlugin_rs1_rs2 (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (lUns uSub : BitVec 1) :
    let out := evalQFns srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, lUns, uSub, ())
    out.1 = rs1 ∧ out.2.1 = rs2 := ⟨rfl, rfl⟩

private theorem qSrcPlugin_rs1_imi (rs1 rs2 pc : BitVec 32) (instHi : BitVec 25)
    (lUns uSub : BitVec 1) :
    let out := evalQFns srcPluginFn
      (0#1, rs1, rs2, pc, instHi, Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, lUns, uSub, ())
    out.1 = rs1 ∧
    out.2.1 = (AluBranchShift.immI (var := QType.interp) (fn := QType.interpFn)
      (.var instHi)).interp := ⟨rfl, rfl⟩

private theorem bao1xDatapathStepOfCtrl_alu (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 0#1) (hBr : c.branchCtrl = .inc)
    (hSh : c.shiftCtrl = .disable) (hMul : c.isMul = 0#1) (hDiv : c.isDiv = 0#1)
    (hCsr : c.isCsr = 0#1) (hMemMgmt : c.memMgmt = 0#1) :
    let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    let srcOut := evalQFns srcPluginFn
      (0#1, rs1, rs2, pc, w.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let aluOut := evalQFns intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      next (if c.rfWe == 1#1 then
        { s with regs := s.regs.set (Reg.ofBitVec5 (w.extractLsb' 7 5)) aluOut } else s) := by
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
  rw [hBr, hSh, hMul, hDiv]
  rw [brOut_inc_branchDo]
  simp only [memMux_eq_alu_of_disable, show (0#1 == 1#1) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xDatapathStepOfCtrl_shift (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 0#1) (hBr : c.branchCtrl = .inc)
    (hMul : c.isMul = 0#1) (hDiv : c.isDiv = 0#1) (hCsr : c.isCsr = 0#1)
    (hMemMgmt : c.memMgmt = 0#1) :
    let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    let srcOut := evalQFns srcPluginFn
      (0#1, rs1, rs2, pc, w.extractLsb' 7 25, c.src1Ctrl.toQ, c.src2Ctrl.toQ,
       c.src2ForceZero, c.srcLessUns, c.srcUseSubLess, ())
    let shOut := match c.shiftCtrl with
      | .sll     => srcOut.1 <<< (srcOut.2.1.extractLsb' 0 5).toNat
      | .srl     => srcOut.1 >>> (srcOut.2.1.extractLsb' 0 5).toNat
      | .sra     => BitVec.sshiftRight srcOut.1 (srcOut.2.1.extractLsb' 0 5).toNat
      | .disable => evalQFns intAluFn (c.aluCtrl.toQ, c.aluBwCtrl.toQ, srcOut, ())
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      next (if c.rfWe == 1#1 then
        { s with regs := s.regs.set (Reg.ofBitVec5 (w.extractLsb' 7 5)) shOut } else s) := by
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
  rw [hBr, hMul, hDiv]
  rw [brOut_inc_branchDo]
  simp only [memMux_eq_shift, show (0#1 == 1#1) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xDatapathStepOfCtrl_mul (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 0#1) (hBr : c.branchCtrl = .inc)
    (hMul : c.isMul = 1#1) (hCsr : c.isCsr = 0#1) (hMemMgmt : c.memMgmt = 0#1) :
    let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    let mulRes := Rv32DatapathRef.mul3StageEval (MulOp.ofQ (w.extractLsb' 12 2)) rs1 rs2
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      next (if c.rfWe == 1#1 then
        { s with regs := s.regs.set (Reg.ofBitVec5 (w.extractLsb' 7 5)) mulRes } else s) := by
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
  rw [hBr, hMul]
  rw [brOut_inc_branchDo]
  simp only [beq_self_eq_true, show (0#1 == 1#1) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xDatapathStepOfCtrl_div (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 0#1) (hBr : c.branchCtrl = .inc)
    (hMul : c.isMul = 0#1) (hDiv : c.isDiv = 1#1) (hCsr : c.isCsr = 0#1)
    (hMemMgmt : c.memMgmt = 0#1) :
    let rs1 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    let divRes := DatapathIsaSpecs.divRun (w.extractLsb' 13 1) c.isRs1Signed rs1 rs2
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      next (if c.rfWe == 1#1 then
        { s with regs := s.regs.set (Reg.ofBitVec5 (w.extractLsb' 7 5)) divRes } else s) := by
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
  rw [hBr, hMul, hDiv]
  rw [brOut_inc_branchDo]
  simp only [memMux_eq_div, show (0#1 == 1#1) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xDatapathStepOfCtrl_load (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 1#1) (hMemWr : c.memWr = 0#1)
    (hS1 : c.src1Ctrl = .rs1) (hS2 : c.src2Ctrl = .imi) (hFz : c.src2ForceZero = 0#1)
    (hSub : c.srcUseSubLess = 0#1) (hCsr : c.isCsr = 0#1) (hMemMgmt : c.memMgmt = 0#1)
    (hLrsc : c.memLrsc = 0#1) (hAmo : c.memAmo = 0#1) :
    let effAddr := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
      (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32
    let wordAddr := effAddr &&& ~~~3#32
    let vaLo2 := effAddr.extractLsb' 0 2
    let f3 := w.extractLsb' 12 3
    let lsuSize := f3.extractLsb' 0 2
    let nBytes : Nat := 1 <<< lsuSize.toNat
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      if lsuIsMisalignedMod.eval (vaLo2, lsuSize, ()) != 0#1 then
        .gp_unaligned effAddr nBytes
      else
        Kraken.require_access .require_read_access effAddr (BitVec.ofNat 32 nBytes) fun _ =>
          match readWord32? s.dmem wordAddr with
          | some memWord =>
            let loadVal := lsuLoadFormatMod.eval (memWord, vaLo2, f3, ())
            let regs' :=
              if c.rfWe == 1#1 then s.regs.set (Reg.ofBitVec5 (w.extractLsb' 7 5)) loadVal
              else s.regs
            next { s with regs := regs' }
          | none => .unimplemented "bao1xDatapathStep: unmapped word" := by
  have hImm := (imm_extract_eq_kraken w).1
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hLrsc, hAmo, hEnv]; dsimp only
  rw [hMemWr, hS1, hS2, hFz, hSub]
  have hAddr : (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, c.srcLessUns, 0#1, ())).2.2.1 =
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
        (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32 := by
    rw [← hImm]; rfl
  rw [hAddr]
  simp only [beq_self_eq_true, show (0#1 == 1#1) = false by decide,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xDatapathStepOfCtrl_store (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hEnv : c.envCtrl = .none) (hMemEn : c.memEn = 1#1) (hMemWr : c.memWr = 1#1)
    (hS1 : c.src1Ctrl = .rs1) (hS2 : c.src2Ctrl = .ims) (hFz : c.src2ForceZero = 0#1)
    (hSub : c.srcUseSubLess = 0#1) (hCsr : c.isCsr = 0#1) (hMemMgmt : c.memMgmt = 0#1)
    (hLrsc : c.memLrsc = 0#1) (hAmo : c.memAmo = 0#1) :
    let effAddr := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
      (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32
    let wordAddr := effAddr &&& ~~~3#32
    let vaLo2 := effAddr.extractLsb' 0 2
    let lsuSize := (w.extractLsb' 12 3).extractLsb' 0 2
    let nBytes : Nat := 1 <<< lsuSize.toNat
    let rs2 := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))
    bao1xDatapathStepOfCtrl c w pc s next jmp32 =
      if lsuIsMisalignedMod.eval (vaLo2, lsuSize, ()) != 0#1 then
        .gp_unaligned effAddr nBytes
      else
        Kraken.require_access .require_write_access effAddr (BitVec.ofNat 32 nBytes) fun _ =>
          let storeWord := lsuStoreAlignMod.eval (lsuSize, rs2, ())
          let storeMask := lsuByteMaskMod.eval (vaLo2, lsuSize, ())
          next { s with dmem := applyMaskedWord32 s.dmem wordAddr storeWord storeMask } := by
  have hImm := (imm_extract_eq_kraken w).2.1
  unfold bao1xDatapathStepOfCtrl
  rw [hCsr, hMemMgmt, hMemEn, hLrsc, hAmo, hEnv]; dsimp only
  rw [hMemWr, hS1, hS2, hFz, hSub]
  have hAddr : (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.ims.toQ, 0#1, c.srcLessUns, 0#1, ())).2.2.1 =
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
        (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32 := by
    rw [← hImm]; rfl
  rw [hAddr]
  simp only [beq_self_eq_true, show (0#1 == 1#1) = false by decide,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem bao1xMemWordMappedOfCtrl_load (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (hMem : bao1xMemWordMappedOfCtrl c w pc s)
    (hMemEn : c.memEn = 1#1) (hS1 : c.src1Ctrl = .rs1) (hS2 : c.src2Ctrl = .imi)
    (hFz : c.src2ForceZero = 0#1) (hSub : c.srcUseSubLess = 0#1) :
    let effAddr := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
      (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32
    lsuIsMisalignedMod.eval
      (effAddr.extractLsb' 0 2, (w.extractLsb' 12 3).extractLsb' 0 2, ()) = 0#1 →
    (readWord32? s.dmem (effAddr &&& ~~~3#32)).isSome = true := by
  have hImm := (imm_extract_eq_kraken w).1
  unfold bao1xMemWordMappedOfCtrl at hMem
  dsimp only at hMem
  rw [hMemEn, hS1, hS2, hFz, hSub] at hMem
  have hAddr : (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, c.srcLessUns, 0#1, ())).2.2.1 =
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
        (Kraken.RISCV.rvImmI w).toBitVec.setWidth 32 := by
    rw [← hImm]; rfl
  rw [hAddr] at hMem
  exact hMem rfl

private theorem bao1xMemWordMappedOfCtrl_store (c : DecodedCtrlRec) (w pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (hMem : bao1xMemWordMappedOfCtrl c w pc s)
    (hMemEn : c.memEn = 1#1) (hS1 : c.src1Ctrl = .rs1) (hS2 : c.src2Ctrl = .ims)
    (hFz : c.src2ForceZero = 0#1) (hSub : c.srcUseSubLess = 0#1) :
    let effAddr := s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
      (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32
    lsuIsMisalignedMod.eval
      (effAddr.extractLsb' 0 2, (w.extractLsb' 12 3).extractLsb' 0 2, ()) = 0#1 →
    (readWord32? s.dmem (effAddr &&& ~~~3#32)).isSome = true := by
  have hImm := (imm_extract_eq_kraken w).2.1
  unfold bao1xMemWordMappedOfCtrl at hMem
  dsimp only at hMem
  rw [hMemEn, hS1, hS2, hFz, hSub] at hMem
  have hAddr : (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.ims.toQ, 0#1, c.srcLessUns, 0#1, ())).2.2.1 =
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)) +
        (Kraken.RISCV.rvImmS w).toBitVec.setWidth 32 := by
    rw [← hImm]; rfl
  rw [hAddr] at hMem
  exact hMem rfl

private theorem load_lb_step_eq (s : Kraken.RISCV.MachineData 32) (rd5 : BitVec 5)
    (addr : BitVec 32) (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (0#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (0#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((0#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 (1 <<< ((0#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        match readWord32? s.dmem (addr &&& ~~~3#32) with
        | some memWord =>
          let loadVal := lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 0#3, ())
          next { s with regs := (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
              s.regs.set (Reg.ofBitVec5 rd5) loadVal else s.regs) }
        | none => .unimplemented "bao1xDatapathStep: unmapped word") =
    s.load addr .W8 fun val s' => s'.setReg (Reg.ofBitVec5 rd5) (val.signExtend 32) next := by
  have hMis := (lsu_misaligned_eq_kraken addr).1
  have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 0#2, ()) = 0#1 := by
    simp [isAligned] at hMis; exact hMis
  rw [show (0#3 : BitVec 3).extractLsb' 0 2 = 0#2 by decide] at hMapFn ⊢
  obtain ⟨memWord, hW⟩ := Option.isSome_iff_exists.mp (hMapFn hM0)
  obtain ⟨i, hi, hFmt⟩ := (lsu_load_eq_kraken s.dmem addr memWord hW).1
  dsimp only [MachineData.load, MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  rw [hM0, hW, hi]; dsimp only at hFmt ⊢; rw [hFmt, setReg_if_rfWe]; rfl

private theorem load_lbu_step_eq (s : Kraken.RISCV.MachineData 32) (rd5 : BitVec 5)
    (addr : BitVec 32) (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (4#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (4#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((4#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 (1 <<< ((4#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        match readWord32? s.dmem (addr &&& ~~~3#32) with
        | some memWord =>
          let loadVal := lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 4#3, ())
          next { s with regs := (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
              s.regs.set (Reg.ofBitVec5 rd5) loadVal else s.regs) }
        | none => .unimplemented "bao1xDatapathStep: unmapped word") =
    s.load addr .W8 fun val s' => s'.setReg (Reg.ofBitVec5 rd5) (val.zeroExtend 32) next := by
  have hMis := (lsu_misaligned_eq_kraken addr).1
  have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 0#2, ()) = 0#1 := by
    simp [isAligned] at hMis; exact hMis
  rw [show (4#3 : BitVec 3).extractLsb' 0 2 = 0#2 by decide] at hMapFn ⊢
  obtain ⟨memWord, hW⟩ := Option.isSome_iff_exists.mp (hMapFn hM0)
  obtain ⟨i, hi, hFmt⟩ := (lsu_load_eq_kraken s.dmem addr memWord hW).2.1
  dsimp only [MachineData.load, MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  rw [hM0, hW, hi]; dsimp only at hFmt ⊢; rw [hFmt, setReg_if_rfWe]; rfl

private theorem load_lh_step_eq (s : Kraken.RISCV.MachineData 32) (rd5 : BitVec 5)
    (addr : BitVec 32) (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (1#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (1#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((1#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 (1 <<< ((1#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        match readWord32? s.dmem (addr &&& ~~~3#32) with
        | some memWord =>
          let loadVal := lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 1#3, ())
          next { s with regs := (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
              s.regs.set (Reg.ofBitVec5 rd5) loadVal else s.regs) }
        | none => .unimplemented "bao1xDatapathStep: unmapped word") =
    s.load addr .W16 fun val s' => s'.setReg (Reg.ofBitVec5 rd5) (val.signExtend 32) next := by
  have hMis1 := (lsu_misaligned_eq_kraken addr).2.1
  rw [show (1#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide] at hMapFn ⊢
  dsimp only [MachineData.load, MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  rw [hMis1]
  cases hAl : isAligned .W16 addr
  · rfl
  · have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 1#2, ()) = 0#1 := by
      rw [hAl] at hMis1; simpa using hMis1
    obtain ⟨memWord, hW⟩ := Option.isSome_iff_exists.mp (hMapFn hM0)
    obtain ⟨i, hi, hFmt⟩ := (lsu_load_eq_kraken s.dmem addr memWord hW).2.2.1 hAl
    rw [hW, hi]; dsimp only at hFmt ⊢; rw [hFmt, setReg_if_rfWe]; rfl

private theorem load_lhu_step_eq (s : Kraken.RISCV.MachineData 32) (rd5 : BitVec 5)
    (addr : BitVec 32) (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (5#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (5#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((5#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 (1 <<< ((5#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        match readWord32? s.dmem (addr &&& ~~~3#32) with
        | some memWord =>
          let loadVal := lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 5#3, ())
          next { s with regs := (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
              s.regs.set (Reg.ofBitVec5 rd5) loadVal else s.regs) }
        | none => .unimplemented "bao1xDatapathStep: unmapped word") =
    s.load addr .W16 fun val s' => s'.setReg (Reg.ofBitVec5 rd5) (val.zeroExtend 32) next := by
  have hMis1 := (lsu_misaligned_eq_kraken addr).2.1
  rw [show (5#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide] at hMapFn ⊢
  dsimp only [MachineData.load, MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  rw [hMis1]
  cases hAl : isAligned .W16 addr
  · rfl
  · have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 1#2, ()) = 0#1 := by
      rw [hAl] at hMis1; simpa using hMis1
    obtain ⟨memWord, hW⟩ := Option.isSome_iff_exists.mp (hMapFn hM0)
    obtain ⟨i, hi, hFmt⟩ := (lsu_load_eq_kraken s.dmem addr memWord hW).2.2.2.1 hAl
    rw [hW, hi]; dsimp only at hFmt ⊢; rw [hFmt, setReg_if_rfWe]; rfl

private theorem load_lw_step_eq (s : Kraken.RISCV.MachineData 32) (rd5 : BitVec 5)
    (addr : BitVec 32) (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (2#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (2#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((2#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_read_access addr
        (BitVec.ofNat 32 (1 <<< ((2#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        match readWord32? s.dmem (addr &&& ~~~3#32) with
        | some memWord =>
          let loadVal := lsuLoadFormatMod.eval (memWord, addr.extractLsb' 0 2, 2#3, ())
          next { s with regs := (if BitVec.ofBool (rd5 != 0#5) == 1#1 then
              s.regs.set (Reg.ofBitVec5 rd5) loadVal else s.regs) }
        | none => .unimplemented "bao1xDatapathStep: unmapped word") =
    s.load addr .W32 fun val s' => s'.setReg (Reg.ofBitVec5 rd5) (val.signExtend 32) next := by
  have hMis2 := (lsu_misaligned_eq_kraken addr).2.2
  rw [show (2#3 : BitVec 3).extractLsb' 0 2 = 2#2 by decide] at hMapFn ⊢
  dsimp only [MachineData.load, MachineData.setReg, MemWidth.bytes, MemWidth.bits]
  rw [hMis2]
  cases hAl : isAligned .W32 addr
  · rfl
  · have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 2#2, ()) = 0#1 := by
      rw [hAl] at hMis2; simpa using hMis2
    obtain ⟨memWord, hW⟩ := Option.isSome_iff_exists.mp (hMapFn hM0)
    obtain ⟨i, hi, hFmt⟩ := (lsu_load_eq_kraken s.dmem addr memWord hW).2.2.2.2 hAl
    rw [hW, hi]; dsimp only at hFmt ⊢; rw [hFmt, setReg_if_rfWe]; rfl

private theorem datapath_eq_load [Kraken.Labels]
    (d : Rv32DecodedRec) (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decodeLoad .RV32 w = some ins)
    (hctrl : Bao1xCtrlExpect w ins.op d)
    (hMem : bao1xMemWordMappedOfCtrl d.ctrl w pc s) :
    bao1xDatapathStepOfCtrl d.ctrl w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  rcases d with ⟨dL, dR1, dR2, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hOpCtrl⟩
  unfold Kraken.RISCV.decodeLoad at hdec
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs1, Kraken.RISCV.rvRd] at hdec
  rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
      show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
      show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
      show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
      show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
      show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
      show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
      show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
      show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
      show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
      show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
      show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
      show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
      show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at hdec
  all_goals cases hdec
  all_goals
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, _, _, _, _, _,
      hMemEn, hMemWr, hLrsc, hAmo, hEnv⟩
    dsimp only at hRfWe hS1 hS2 hFz hSub hMemEn hMemWr hLrsc hAmo hEnv
    have hMapFn := bao1xMemWordMappedOfCtrl_load c w pc s hMem hMemEn hS1 hS2 hFz hSub
    rw [bao1xDatapathStepOfCtrl_load c w pc s next jmp32 hEnv hMemEn hMemWr hS1 hS2 hFz hSub
      hIsCsr hMemMgmt hLrsc hAmo]
    dsimp only at hMapFn ⊢
    rw [hRfWe, reg_ofBitVec5_bne_x0]
    rw [hf] at hMapFn ⊢
  · exact load_lb_step_eq s (w.extractLsb' 7 5) _ next hMapFn
  · exact load_lh_step_eq s (w.extractLsb' 7 5) _ next hMapFn
  · exact load_lw_step_eq s (w.extractLsb' 7 5) _ next hMapFn
  · exact load_lbu_step_eq s (w.extractLsb' 7 5) _ next hMapFn
  · exact load_lhu_step_eq s (w.extractLsb' 7 5) _ next hMapFn

private theorem store_sb_step_eq (s : Kraken.RISCV.MachineData 32) (rs2 addr : BitVec 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (0#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (0#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((0#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_write_access addr
        (BitVec.ofNat 32 (1 <<< ((0#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        next { s with dmem := (applyMaskedWord32 s.dmem (addr &&& ~~~3#32)
          (lsuStoreAlignMod.eval ((0#3 : BitVec 3).extractLsb' 0 2, rs2, ()))
          (lsuByteMaskMod.eval (addr.extractLsb' 0 2, (0#3 : BitVec 3).extractLsb' 0 2, ()))) }) =
    s.store addr (mw := .W8) (rs2.setWidth 8) next := by
  have hMis := (lsu_misaligned_eq_kraken addr).1
  have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 0#2, ()) = 0#1 := by
    simp [isAligned] at hMis; exact hMis
  rw [show (0#3 : BitVec 3).extractLsb' 0 2 = 0#2 by decide] at hMapFn ⊢
  have hSt := (lsu_store_eq_kraken s.dmem addr rs2 (hMapFn hM0)).1
  obtain ⟨_, hLd⟩ := Option.isSome_iff_exists.mp hSt.1
  dsimp only [MachineData.store, MemWidth.bytes]
  rw [hM0, hLd, hSt.2]; rfl

private theorem store_sh_step_eq (s : Kraken.RISCV.MachineData 32) (rs2 addr : BitVec 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (1#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (1#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((1#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_write_access addr
        (BitVec.ofNat 32 (1 <<< ((1#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        next { s with dmem := (applyMaskedWord32 s.dmem (addr &&& ~~~3#32)
          (lsuStoreAlignMod.eval ((1#3 : BitVec 3).extractLsb' 0 2, rs2, ()))
          (lsuByteMaskMod.eval (addr.extractLsb' 0 2, (1#3 : BitVec 3).extractLsb' 0 2, ()))) }) =
    s.store addr (mw := .W16) (rs2.setWidth 16) next := by
  have hMis1 := (lsu_misaligned_eq_kraken addr).2.1
  rw [show (1#3 : BitVec 3).extractLsb' 0 2 = 1#2 by decide] at hMapFn ⊢
  dsimp only [MachineData.store, MemWidth.bytes]
  rw [hMis1]
  cases hAl : isAligned .W16 addr
  · rfl
  · have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 1#2, ()) = 0#1 := by
      rw [hAl] at hMis1; simpa using hMis1
    have hSt := (lsu_store_eq_kraken s.dmem addr rs2 (hMapFn hM0)).2.1 hAl
    obtain ⟨_, hLd⟩ := Option.isSome_iff_exists.mp hSt.1
    rw [hLd, hSt.2]; rfl

private theorem store_sw_step_eq (s : Kraken.RISCV.MachineData 32) (rs2 addr : BitVec 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hMapFn : lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (2#3 : BitVec 3).extractLsb' 0 2, ()) = 0#1 →
      (readWord32? s.dmem (addr &&& ~~~3#32)).isSome = true) :
    (if lsuIsMisalignedMod.eval
        (addr.extractLsb' 0 2, (2#3 : BitVec 3).extractLsb' 0 2, ()) != 0#1 then
        .gp_unaligned addr (1 <<< ((2#3 : BitVec 3).extractLsb' 0 2).toNat)
     else Kraken.require_access .require_write_access addr
        (BitVec.ofNat 32 (1 <<< ((2#3 : BitVec 3).extractLsb' 0 2).toNat)) fun _ =>
        next { s with dmem := (applyMaskedWord32 s.dmem (addr &&& ~~~3#32)
          (lsuStoreAlignMod.eval ((2#3 : BitVec 3).extractLsb' 0 2, rs2, ()))
          (lsuByteMaskMod.eval (addr.extractLsb' 0 2, (2#3 : BitVec 3).extractLsb' 0 2, ()))) }) =
    s.store addr (mw := .W32) (rs2.setWidth 32) next := by
  have hMis2 := (lsu_misaligned_eq_kraken addr).2.2
  rw [show (2#3 : BitVec 3).extractLsb' 0 2 = 2#2 by decide] at hMapFn ⊢
  dsimp only [MachineData.store, MemWidth.bytes]
  rw [hMis2]
  cases hAl : isAligned .W32 addr
  · rfl
  · have hM0 : lsuIsMisalignedMod.eval (addr.extractLsb' 0 2, 2#2, ()) = 0#1 := by
      rw [hAl] at hMis2; simpa using hMis2
    have hSt := (lsu_store_eq_kraken s.dmem addr rs2 (hMapFn hM0)).2.2 hAl
    obtain ⟨_, hLd⟩ := Option.isSome_iff_exists.mp hSt.1
    rw [hLd, hSt.2]; rfl

private theorem datapath_eq_store [Kraken.Labels]
    (d : Rv32DecodedRec) (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decodeStore .RV32 w = some ins)
    (hctrl : Bao1xCtrlExpect w ins.op d)
    (hMem : bao1xMemWordMappedOfCtrl d.ctrl w pc s) :
    bao1xDatapathStepOfCtrl d.ctrl w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  rcases d with ⟨dL, dR1, dR2, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hOpCtrl⟩
  unfold Kraken.RISCV.decodeStore at hdec
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2] at hdec
  rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
      show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
      show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
      show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
      show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
      show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
      show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
      show (6#3 == 0#3) = false by decide, show (6#3 == 1#3) = false by decide,
      show (6#3 == 2#3) = false by decide, show (6#3 == 3#3) = false by decide,
      show (7#3 == 0#3) = false by decide, show (7#3 == 1#3) = false by decide,
      show (7#3 == 2#3) = false by decide, show (7#3 == 3#3) = false by decide] at hdec
  all_goals cases hdec
  all_goals
    rcases hOpCtrl with ⟨_, _, _, hS1, hS2, hFz, hSub, _, _, _, _, _,
      hMemEn, hMemWr, hLrsc, hAmo, hEnv⟩
    dsimp only at hS1 hS2 hFz hSub hMemEn hMemWr hLrsc hAmo hEnv
    have hMapFn := bao1xMemWordMappedOfCtrl_store c w pc s hMem hMemEn hS1 hS2 hFz hSub
    rw [bao1xDatapathStepOfCtrl_store c w pc s next jmp32 hEnv hMemEn hMemWr hS1 hS2 hFz hSub
      hIsCsr hMemMgmt hLrsc hAmo]
    dsimp only at hMapFn ⊢
    rw [hf] at hMapFn ⊢
  · exact store_sb_step_eq s (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) _ next hMapFn
  · exact store_sh_step_eq s (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) _ next hMapFn
  · exact store_sw_step_eq s (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) _ next hMapFn

private theorem datapath_eq_opImm [Kraken.Labels]
    (d : Rv32DecodedRec) (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decodeOpImm .RV32 w = some ins)
    (hctrl : Bao1xCtrlExpect w ins.op d) :
    bao1xDatapathStepOfCtrl d.ctrl w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  rcases d with ⟨dL, dR1, dR2, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hOpCtrl⟩
  have hImms := imm_extract_eq_kraken w
  unfold Kraken.RISCV.decodeOpImm at hdec
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7, Kraken.RISCV.rvRs1,
    Kraken.RISCV.rvRd] at hdec
  rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#3 == 0#3) = false by decide, show (1#3 == 2#3) = false by decide,
      show (1#3 == 3#3) = false by decide, show (1#3 == 4#3) = false by decide,
      show (1#3 == 6#3) = false by decide, show (1#3 == 7#3) = false by decide,
      show (2#3 == 0#3) = false by decide, show (3#3 == 0#3) = false by decide,
      show (3#3 == 2#3) = false by decide, show (4#3 == 0#3) = false by decide,
      show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
      show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
      show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
      show (5#3 == 4#3) = false by decide, show (5#3 == 6#3) = false by decide,
      show (5#3 == 7#3) = false by decide, show (6#3 == 0#3) = false by decide,
      show (6#3 == 2#3) = false by decide, show (6#3 == 3#3) = false by decide,
      show (6#3 == 4#3) = false by decide, show (7#3 == 0#3) = false by decide,
      show (7#3 == 2#3) = false by decide, show (7#3 == 3#3) = false by decide,
      show (7#3 == 4#3) = false by decide, show (7#3 == 6#3) = false by decide] at hdec
  · -- ADDI
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hSub, hAlu, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    rw [← hImms.1]; rfl
  · -- SLLI
    rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hnone⟩
    · cases hins
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
      have hLt : decide ((w.extractLsb' 20 5).toNat < 32) = true :=
        decide_eq_true (w.extractLsb' 20 5).isLt
      have hSrc := qSrcPlugin_rs1_imi (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
        c.srcLessUns c.srcUseSubLess
      dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits, MachineData.setReg]
      simp only [hLt, hSrc.1, hSrc.2, immI_lo5]
    · cases hnone
  · -- SLTI
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hLUns, hAlu, hBr, hSh, hMul, hDiv,
      hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hSub, hLUns, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
      setMachineData_if_rfWe]
    rw [qIntAlu_sltSltu c.aluBwCtrl]
    have hL := (srcPlugin_less_spec (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, 0#1, 1#1, ()) rfl rfl).2
    have hSrc := qSrcPlugin_rs1_imi (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
      (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25) 0#1 1#1
    rw [hL, hSrc.1, hSrc.2, hImms.1]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      zext32_ofBool_eq_ite]; rfl
  · -- SLTIU
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hLUns, hAlu, hBr, hSh, hMul, hDiv,
      hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hSub, hLUns, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
      setMachineData_if_rfWe]
    rw [qIntAlu_sltSltu c.aluBwCtrl]
    have hL := (srcPlugin_less_spec (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
      s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
      Src1Ctrl.rs1.toQ, Src2Ctrl.imi.toQ, 0#1, 1#1, 1#1, ()) rfl rfl).2
    have hSrc := qSrcPlugin_rs1_imi (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
      (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25) 1#1 1#1
    rw [hL, hSrc.1, hSrc.2, hImms.1]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    simp only [beq_self_eq_true, ↓reduceIte, zext32_ofBool_eq_ite]; rfl
  · -- XORI
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    rw [← hImms.1]; rfl
  · -- SRLI / SRAI
    rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hdec⟩
    · cases hins
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
      have hLt : decide ((w.extractLsb' 20 5).toNat < 32) = true :=
        decide_eq_true (w.extractLsb' 20 5).isLt
      have hSrc := qSrcPlugin_rs1_imi (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
        c.srcLessUns c.srcUseSubLess
      dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits, MachineData.setReg]
      simp only [hLt, hSrc.1, hSrc.2, immI_lo5]
      rfl
    · rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hnone⟩
      · cases hins
        rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
        rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
        dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
        have hLt : decide ((w.extractLsb' 20 5).toNat < 32) = true :=
          decide_eq_true (w.extractLsb' 20 5).isLt
        have hSrc := qSrcPlugin_rs1_imi (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
          (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
          c.srcLessUns c.srcUseSubLess
        dsimp only [Operation.interp, Config.rv32im, Config.bits, Xlen.bits, MachineData.setReg]
        simp only [hLt, hSrc.1, hSrc.2, immI_lo5]
      · cases hnone
  · -- ORI
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    rw [← hImms.1]; rfl
  · -- ANDI
    cases hdec
    rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
    dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
    dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    rw [← hImms.1]; rfl

private theorem datapath_eq_opReg_m [Kraken.Labels]
    (d : Rv32DecodedRec) (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32) (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decodeOpReg w = some ins)
    (hctrl : Bao1xCtrlExpect w ins.op d) :
    bao1xDatapathStepOfCtrl d.ctrl w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  rcases d with ⟨dL, dR1, dR2, c⟩
  rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hOpCtrl⟩
  unfold Kraken.RISCV.decodeOpReg at hdec
  dsimp only [Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7, Kraken.RISCV.rvRs1,
    Kraken.RISCV.rvRs2, Kraken.RISCV.rvRd] at hdec
  rcases ite_eq_some_iff hdec with ⟨_, h3⟩ | ⟨_, hdec⟩
  · -- f7 = 0#7: ADD, SLL, SLT, SLTU, XOR, SRL, OR, AND
    rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      (simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
        show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
        show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
        show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
        show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
        show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
        show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
        show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
        show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
        show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
        show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
        show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
        show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
        show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at h3;
       cases h3)
    · -- ADD
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSub, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]; rfl
    · -- SLL
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
      have hSrc := qSrcPlugin_rs1_rs2 (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
        c.srcLessUns c.srcUseSubLess
      dsimp only [Operation.interp, MachineData.setReg]
      simp only [hSrc.1, hSrc.2, bv32_extract05_toNat]
    · -- SLT
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hLUns, hAlu, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSub, hLUns, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]
      rw [qIntAlu_sltSltu c.aluBwCtrl]
      have hL := (srcPlugin_less_spec (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
        s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
        Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 0#1, 1#1, ()) rfl rfl).2
      have hSrc := qSrcPlugin_rs1_rs2 (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25) 0#1 1#1
      rw [hL, hSrc.1, hSrc.2]
      dsimp only [Operation.interp, MachineData.setReg]
      simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      cases (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))).slt
          (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) <;> rfl
    · -- SLTU
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hLUns, hAlu, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSub, hLUns, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]
      rw [qIntAlu_sltSltu c.aluBwCtrl]
      have hL := (srcPlugin_less_spec (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
        s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
        Src1Ctrl.rs1.toQ, Src2Ctrl.rs2.toQ, 0#1, 1#1, 1#1, ()) rfl rfl).2
      have hSrc := qSrcPlugin_rs1_rs2 (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25) 1#1 1#1
      rw [hL, hSrc.1, hSrc.2]
      dsimp only [Operation.interp, MachineData.setReg]
      simp only [beq_self_eq_true, ↓reduceIte]
      cases (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5))).ult
          (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) <;> rfl
    · -- XOR
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]; rfl
    · -- SRL
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
      have hSrc := qSrcPlugin_rs1_rs2 (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
        c.srcLessUns c.srcUseSubLess
      dsimp only [Operation.interp, MachineData.setReg]
      simp only [hSrc.1, hSrc.2, bv32_extract05_toNat]; rfl
    · -- OR
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]; rfl
    · -- AND
      rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hAlu, hBw, hBr, hSh, hMul, hDiv,
        hMemEn, hEnv⟩
      rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
      dsimp only; rw [hS1, hS2, hFz, hAlu, hBw, hRfWe, reg_ofBitVec5_bne_x0,
        setMachineData_if_rfWe]; rfl
  · rcases ite_eq_some_iff hdec with ⟨_, h3⟩ | ⟨_, hdec⟩
    · -- f7 = 0b0100000#7: SUB, SRA
      rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
        simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (1#3 == 0#3) = false by decide, show (1#3 == 5#3) = false by decide,
          show (2#3 == 0#3) = false by decide, show (2#3 == 5#3) = false by decide,
          show (3#3 == 0#3) = false by decide, show (3#3 == 5#3) = false by decide,
          show (4#3 == 0#3) = false by decide, show (4#3 == 5#3) = false by decide,
          show (5#3 == 0#3) = false by decide, show (6#3 == 0#3) = false by decide,
          show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
          show (7#3 == 5#3) = false by decide] at h3
      all_goals cases h3
      · -- SUB
        rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv,
          hMemEn, hEnv⟩
        rw [bao1xDatapathStepOfCtrl_alu c w pc s next jmp32 hEnv hMemEn hBr hSh hMul hDiv
      hIsCsr hMemMgmt]
        dsimp only; rw [hS1, hS2, hFz, hSub, hAlu, hRfWe, reg_ofBitVec5_bne_x0,
          setMachineData_if_rfWe]; rfl
      · -- SRA
        rcases hOpCtrl with ⟨_, _, hRfWe, hS1, hS2, hFz, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
        rw [bao1xDatapathStepOfCtrl_shift c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
        dsimp only; rw [hS1, hS2, hFz, hSh, hRfWe, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe]
        have hSrc := qSrcPlugin_rs1_rs2 (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
          (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5))) pc (w.extractLsb' 7 25)
          c.srcLessUns c.srcUseSubLess
        dsimp only [Operation.interp, MachineData.setReg]
        simp only [hSrc.1, hSrc.2, bv32_extract05_toNat]
    · rcases ite_eq_some_iff hdec with ⟨_, h3⟩ | ⟨_, hnone⟩
      · -- f7 = 1#7: MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU
        rcases bv3_cases (w.extractLsb' 12 3) with hf | hf | hf | hf | hf | hf | hf | hf <;>
          (simp only [hf, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            show (1#3 == 0#3) = false by decide, show (2#3 == 0#3) = false by decide,
            show (2#3 == 1#3) = false by decide, show (3#3 == 0#3) = false by decide,
            show (3#3 == 1#3) = false by decide, show (3#3 == 2#3) = false by decide,
            show (4#3 == 0#3) = false by decide, show (4#3 == 1#3) = false by decide,
            show (4#3 == 2#3) = false by decide, show (4#3 == 3#3) = false by decide,
            show (5#3 == 0#3) = false by decide, show (5#3 == 1#3) = false by decide,
            show (5#3 == 2#3) = false by decide, show (5#3 == 3#3) = false by decide,
            show (5#3 == 4#3) = false by decide, show (6#3 == 0#3) = false by decide,
            show (6#3 == 1#3) = false by decide, show (6#3 == 2#3) = false by decide,
            show (6#3 == 3#3) = false by decide, show (6#3 == 4#3) = false by decide,
            show (6#3 == 5#3) = false by decide, show (7#3 == 0#3) = false by decide,
            show (7#3 == 1#3) = false by decide, show (7#3 == 2#3) = false by decide,
            show (7#3 == 3#3) = false by decide, show (7#3 == 4#3) = false by decide,
            show (7#3 == 5#3) = false by decide, show (7#3 == 6#3) = false by decide] at h3;
           cases h3)
        · -- MUL
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, _, hMOp, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_mul c w pc s next jmp32 hEnv hMemEn hBr hMul hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hMOp, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (mul_3stage_eq_kraken_rv32m _ _).1]; rfl
        · -- MULH
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, _, hMOp, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_mul c w pc s next jmp32 hEnv hMemEn hBr hMul hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hMOp, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (mul_3stage_eq_kraken_rv32m _ _).2.1]; rfl
        · -- MULHSU
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, _, hMOp, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_mul c w pc s next jmp32 hEnv hMemEn hBr hMul hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hMOp, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (mul_3stage_eq_kraken_rv32m _ _).2.2.1]; rfl
        · -- MULHU
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, _, hMOp, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_mul c w pc s next jmp32 hEnv hMemEn hBr hMul hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hMOp, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (mul_3stage_eq_kraken_rv32m _ _).2.2.2]; rfl
        · -- DIV
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, hDiv, hSgn1, _,
            hb13, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_div c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hSgn1, hb13, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (div_rv32m_signed_complete _ _).1]; rfl
        · -- DIVU
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, hDiv, hSgn1, _,
            hb13, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_div c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hSgn1, hb13, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (div_rv32m_signed_complete _ _).2.2.1]; rfl
        · -- REM
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, hDiv, hSgn1, _,
            hb13, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_div c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hSgn1, hb13, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (div_rv32m_signed_complete _ _).2.1]; rfl
        · -- REMU
          rcases hOpCtrl with ⟨_, _, hRfWe, _, _, _, hBr, _, hMul, hDiv, hSgn1, _,
            hb13, hMemEn, hEnv⟩
          rw [bao1xDatapathStepOfCtrl_div c w pc s next jmp32 hEnv hMemEn hBr hMul hDiv
      hIsCsr hMemMgmt]
          dsimp only; rw [hRfWe, hSgn1, hb13, reg_ofBitVec5_bne_x0, setMachineData_if_rfWe,
            (div_rv32m_signed_complete _ _).2.2.2]; rfl
      · cases hnone

/-- **End-to-End Datapath-to-Kraken Step Agreement (`bao1x_datapath_eq_kraken_rv32im`):**
For EVERY 32-bit instruction word `w` accepted by `Kraken.RISCV.decode32 .RV32 w = some ins`
(all 49 RV32IM + `FENCE`/`FENCE.I` + `ECALL`/`EBREAK` instructions), Bao1x's live Quartz
datapath (`bao1xDatapathStep`, invoking `rv32DecodeEval`, `srcPluginFn`, `intAluFn`,
`branchUnitFn`, `shiftStage1Fn`/`shiftStage2Fn` via `memResultMuxFn`, `mul3StageEval`, `divRun`,
`lsuIsMisalignedMod`, `lsuLoadFormatMod`, `lsuStoreAlignMod`, `lsuByteMaskMod`) produces the
EXACT same `Kraken.RISCV.Effects 32` tree as `Kraken.RISCV.Operation.interp .rv32im ins.op`. -/
public theorem bao1x_datapath_eq_kraken_rv32im [Kraken.Labels]
    (w : BitVec 32) (ins : Kraken.RISCV.Instr)
    (p : Std.Rco Int64) (pc : BitVec 32)
    (s : Kraken.RISCV.MachineData 32)
    (next : Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (jmp32 : BitVec 32 → Kraken.RISCV.MachineData 32 → Kraken.RISCV.Effects 32)
    (hdec : Kraken.RISCV.decode32 .RV32 w = some ins)
    (hPcLo : p.lower.toBitVec.setWidth 32 = pc)
    (hPcHi : p.upper.toBitVec.setWidth 32 = pc + 4#32)
    (hPcEven : pc.getLsbD 0 = false)
    (hMem : bao1xMemWordMapped w pc s) :
    bao1xDatapathStep w pc s next jmp32 =
      Kraken.RISCV.Operation.interp .rv32im ins.op p s next
        (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
  have hctrl := bao1x_decode_ctrl_of_kraken w ins hdec
  have hImms := imm_extract_eq_kraken w
  have hPcRec : ((pc.extractLsb' 1 31 ++ 0#1).cast (by decide : 31 + 1 = 32)) = pc :=
    bv32_even_hi_append_zero pc hPcEven
  unfold bao1xDatapathStep
  unfold bao1xMemWordMapped at hMem
  generalize Rv32DecodedRec.ofQ (DecodeSpecs.rv32DecodeEval w) = dec at hctrl hMem ⊢
  unfold Kraken.RISCV.decode32 at hdec
  dsimp only [Kraken.RISCV.rvOpcode, Kraken.RISCV.rvFunct3, Kraken.RISCV.rvFunct7,
    Kraken.RISCV.rvRs1, Kraken.RISCV.rvRs2, Kraken.RISCV.rvRd] at hdec
  -- 1. LUI
  rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hdec⟩
  · cases hins
    rcases dec with ⟨dL, dR1, dR2, c⟩
    rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
      _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    unfold bao1xDatapathStepOfCtrl; dsimp only at *
    rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
    rw [hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hRfWe,
      reg_ofBitVec5_bne_x0]
    rw [brOut_inc_branchDo]; dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    simp only [memMux_eq_alu_of_disable, show (0#1 == 1#1) = false by decide,
      Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, BitVec.signExtend_eq, setMachineData_if_rfWe]
    have hVal : evalQFns intAluFn (AluCtrl.addSub.toQ, c.aluBwCtrl.toQ,
        evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
          s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
          Src1Ctrl.imu.toQ, Src2Ctrl.pc.toQ, 1#1, c.srcLessUns, 0#1, ()), ()) =
        ((Kraken.RISCV.rvImmU w).toBitVec.setWidth 32) <<< 12 := by
      rw [← hImms.2.2.2.1]; exact BitVec.add_zero _
    rw [hVal]
  -- 2. AUIPC
  rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hdec⟩
  · cases hins
    rcases dec with ⟨dL, dR1, dR2, c⟩
    rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
      _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    unfold bao1xDatapathStepOfCtrl; dsimp only at *
    rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
    rw [hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hRfWe,
      reg_ofBitVec5_bne_x0]
    rw [brOut_inc_branchDo]; dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
    simp only [memMux_eq_alu_of_disable, show (0#1 == 1#1) = false by decide,
      Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, BitVec.signExtend_eq, hPcLo, setMachineData_if_rfWe]
    have hVal : evalQFns intAluFn (AluCtrl.addSub.toQ, c.aluBwCtrl.toQ,
        evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
          s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
          Src1Ctrl.imu.toQ, Src2Ctrl.pc.toQ, 0#1, c.srcLessUns, 0#1, ()), ()) =
        pc + ((Kraken.RISCV.rvImmU w).toBitVec.setWidth 32) <<< 12 := by
      rw [← hImms.2.2.2.1]; exact BitVec.add_comm _ pc
    rw [hVal]
  -- 3. JAL
  rcases ite_eq_some_iff hdec with ⟨_, hins⟩ | ⟨_, hdec⟩
  · cases hins
    rcases dec with ⟨dL, dR1, dR2, c⟩
    rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
      _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
    unfold bao1xDatapathStepOfCtrl; dsimp only at *
    rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
    rw [hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hRfWe,
      reg_ofBitVec5_bne_x0]
    have hJ := brOut_jal_spec (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
      (pc.extractLsb' 1 31) w
      (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
        s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
        Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, c.srcLessUns, 0#1, ()))
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget, MachineData.setReg]
    simp only [hJ.1, hJ.2, hPcRec, memMux_eq_alu_of_disable, beq_self_eq_true,
      show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hPcHi, int64_add_setWidth32, hPcLo, setMachineData_if_rfWe]
    have hLink : evalQFns intAluFn (AluCtrl.addSub.toQ, c.aluBwCtrl.toQ,
        evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
          s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
          Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, c.srcLessUns, 0#1, ()), ()) = pc + 4#32 :=
      BitVec.add_comm 4#32 pc
    have hTgt : (((pc + (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32).extractLsb' 1 31 ++ 0#1).cast
        (by decide : 31 + 1 = 32)) = pc + (Kraken.RISCV.rvImmJ w).toBitVec.setWidth 32 :=
      bv32_even_hi_append_zero _ (bv32_add_even pc _ hPcEven (immJ_even w))
    rw [hLink, hTgt]
  -- 4. JALR
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, hnone⟩
    · cases hins
      rcases dec with ⟨dL, dR1, dR2, c⟩
      rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
        _, _, hRfWe, hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hMemEn, hEnv⟩
      unfold bao1xDatapathStepOfCtrl; dsimp only at *
      rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
      rw [hS1, hS2, hFz, hSub, hAlu, hBr, hSh, hMul, hDiv, hRfWe,
        reg_ofBitVec5_bne_x0]
      have hJr := brOut_jalr_spec (s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)))
        (pc.extractLsb' 1 31) w
        (evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
          s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
          Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, c.srcLessUns, 0#1, ()))
      dsimp only [Operation.interp, ConstExpr.interp!, MachineData.setReg]
      simp only [hJr.1, hJr.2, memMux_eq_alu_of_disable, beq_self_eq_true,
        show (0#1 == 1#1) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hPcHi, Int64.toBitVec_ofBitVec, bv32_setWidth_zeroExtend64, setMachineData_if_rfWe]
      have hLink : evalQFns intAluFn (AluCtrl.addSub.toQ, c.aluBwCtrl.toQ,
          evalQFns srcPluginFn (0#1, s.regs.get (Reg.ofBitVec5 (w.extractLsb' 15 5)),
            s.regs.get (Reg.ofBitVec5 (w.extractLsb' 20 5)), pc, w.extractLsb' 7 25,
            Src1Ctrl.pcInc.toQ, Src2Ctrl.pc.toQ, 0#1, c.srcLessUns, 0#1, ()), ()) = pc + 4#32 :=
        BitVec.add_comm 4#32 pc
      rw [hLink, bv32_hi_append_zero_eq_and_not1]
    · cases hnone
  -- 5. BRANCH
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · exact datapath_eq_branch dec w ins p pc s next jmp32 h hctrl hPcLo hPcEven
  -- 6. LOAD
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · exact datapath_eq_load dec w ins p pc s next jmp32 h hctrl hMem
  -- 7. STORE
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · exact datapath_eq_store dec w ins p pc s next jmp32 h hctrl hMem
  -- 8. OP-IMM
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · exact datapath_eq_opImm dec w ins p pc s next jmp32 h hctrl
  -- 9. OP-IMM-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- 10. OP-REG & RV32M
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · exact datapath_eq_opReg_m dec w ins p pc s next jmp32 h hctrl
  -- 11. OP-REG-32 (none on RV32)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · cases h
  -- 12. MISC-MEM (FENCE / FENCE.I / CFLUSH.D.L1)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · unfold Kraken.RISCV.decodeMiscMem at h
    rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
    · cases hins
      rcases dec with ⟨dL, dR1, dR2, c⟩
      rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
        _, _, hRfWe, hBr, hSh, hMul, hDiv, hMemEn, hEnv, _⟩
      unfold bao1xDatapathStepOfCtrl; dsimp only at *
      rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
      rw [hBr, hSh, hMul, hDiv, hRfWe]
      rw [brOut_inc_branchDo]; dsimp only [Operation.interp]; simp
    · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
      · cases hins
        rcases dec with ⟨dL, dR1, dR2, c⟩
        rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩,
          _, _, hRfWe, hBr, hSh, hMul, hDiv, hMemEn, hEnv, _⟩
        unfold bao1xDatapathStepOfCtrl; dsimp only at *
        rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; dsimp only
        rw [hBr, hSh, hMul, hDiv, hRfWe]
        rw [brOut_inc_branchDo]; dsimp only [Operation.interp]; simp
      · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, hnone⟩
        · cases hins
          rcases dec with ⟨dL, dR1, dR2, c⟩
          rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, _, _⟩
          unfold bao1xDatapathStepOfCtrl; dsimp only at *; rw [hIsCsr, hMemMgmt]; rfl
        · cases hnone
  -- 13. AMO (LR.W / SC.W / AMO*.W — disabled under `.rv32im`)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hdec⟩
  · unfold Kraken.RISCV.decodeAmo at h; dsimp only at h
    rcases ite_eq_some_iff h with ⟨_, h⟩ | ⟨_, hnone⟩
    · have hDisAmo : ∀ {op},
          (op = .LR_W (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) ∨
           op = .SC_W (Reg.ofBitVec5 (w.extractLsb' 7 5))
             (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5)) ∨
           ∃ a, op = .AMO_W a (Reg.ofBitVec5 (w.extractLsb' 7 5))
             (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))) →
          Bao1xCtrlExpect w op dec →
          bao1xDatapathStepOfCtrl dec.ctrl w pc s next jmp32 =
            Kraken.RISCV.Operation.interp .rv32im op p s next
              (fun t s' => jmp32 (t.toBitVec.setWidth 32) s') := by
        intro op hop hc
        rcases dec with ⟨dL, dR1, dR2, c⟩
        rcases hop with rfl | rfl | ⟨a, rfl⟩ <;>
        · rcases hc with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hMemEn, hLrsc, hAmo, _⟩
          unfold bao1xDatapathStepOfCtrl; dsimp only at *
          rw [hIsCsr, hMemMgmt, hMemEn, hLrsc, hAmo]; rfl
      rcases ite_eq_some_iff h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, hnone⟩
        · cases hins; exact hDisAmo (Or.inl rfl) hctrl
        · cases hnone
      · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
        · cases hins; exact hDisAmo (Or.inr (Or.inl rfl)) hctrl
        · repeat
            (rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
             · cases hins; exact hDisAmo (Or.inr (Or.inr ⟨_, rfl⟩)) hctrl)
          cases h
    · cases hnone
  -- 14. SYSTEM (ECALL / EBREAK / MRET / WFI / Zicsr — disabled under `.rv32im`)
  rcases ite_eq_some_iff hdec with ⟨_, h⟩ | ⟨_, hnone⟩
  · unfold Kraken.RISCV.decodeSystem at h; dsimp only at h
    rcases ite_eq_some_iff h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
      · cases hins; rcases dec with ⟨dL, dR1, dR2, c⟩
        rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, _, _, _, _, _, _, _, hMemEn, hEnv⟩
        unfold bao1xDatapathStepOfCtrl; dsimp only at *
        rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; rfl
      · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
        · cases hins; rcases dec with ⟨dL, dR1, dR2, c⟩
          rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, _, _, _, _, _, _, _, hMemEn, hEnv⟩
          unfold bao1xDatapathStepOfCtrl; dsimp only at *
          rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; rfl
        · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
          · cases hins; rcases dec with ⟨dL, dR1, dR2, c⟩
            rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hMemEn, hEnv⟩
            unfold bao1xDatapathStepOfCtrl; dsimp only at *
            rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; rfl
          · rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, hnone⟩
            · cases hins; rcases dec with ⟨dL, dR1, dR2, c⟩
              rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, hMemMgmt, _⟩, hMemEn, hEnv⟩
              unfold bao1xDatapathStepOfCtrl; dsimp only at *
              rw [hIsCsr, hMemMgmt, hMemEn, hEnv]; rfl
            · cases hnone
    · repeat
        (rcases ite_eq_some_iff h with ⟨_, hins⟩ | ⟨_, h⟩
         · cases hins; rcases dec with ⟨dL, dR1, dR2, c⟩
           rcases hctrl with ⟨⟨_, hIsCsr, _, _, _, _, _⟩, _, _⟩
           unfold bao1xDatapathStepOfCtrl; dsimp only at *; rw [hIsCsr]; rfl)
      cases h
  · cases hnone

/-! ## 5. Axiom Hygiene Audit (`<= std3`, Zero `sorry`, Zero `native_decide`, Zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.lsu_misaligned_eq_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lsu_misaligned_eq_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.lsu_load_eq_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lsu_load_eq_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.lsu_store_eq_kraken'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lsu_store_eq_kraken

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1x_datapath_eq_kraken_rv32im'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1x_datapath_eq_kraken_rv32im

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
