/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem
public import Kraken.RISCV.Regs
public import LeanQbe.T.Examples.Quartz.Rv32im.Refinement
import LeanQbe.T.OpsLemmas

/-!
# RV32IM Oracle Coupling Relation, `NoFenceI`, & Step-Reduction Helpers (`OracleRv32imBase`)

Foundational definitions and reusable helper lemmas for `LeanQbe.T.Rv32.OracleRv32im` (`<= std3`):
- `Rv32imRel`: state coupling relation linking Quartz `Rv32FullState` and Kraken
  `MachineState 32`.
- `NoFenceI` / `noFenceIBoolAux` / `noFenceIBool`: Zifencei `FENCE.I` exclusion predicate
  and kernel-friendly Boolean checker.
- `rv32imFullCoreStepWithMem` / `rv32imFullCoreRunN`: closed-loop hardware circuit runner.
- `Int64`/bitvector, immediate, M-extension arithmetic, register/memory load-store, and
  modular `rv32imFullStep` reduction helpers.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32.OracleRv32im

open Std.ExtHashMap
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 1. Coupling Relation (`Rv32imRel`), `NoFenceI`, & Closed-Loop Hardware Runner -/

/-- State abstraction / coupling relation linking a Quartz RV32IM architectural state
`q : Rv32FullState` (unified von Neumann `Mem32`) and a `Kraken.RISCV.MachineState 32` `k`
(Harvard code image `img` mapped at `baseAddr` + partial data memory `k.data.dmem`). -/
structure Rv32imRel (img : ByteArray) (baseAddr : BitVec 32)
    (q : Rv32FullState) (k : Kraken.RISCV.MachineState 32) : Prop where
  /-- Quartz core has not taken a trap. -/
  notTrapped : q.trapped = false
  /-- 32-bit architectural PC agrees with the low 32 bits of Kraken's `Int64` PC. -/
  pcEq : q.pc = k.pc.toBitVec.setWidth 32
  /-- Kraken's `Int64` PC fits in the unsigned 32-bit address space (`< 2^32`). -/
  pcBound : k.pc.toUInt64.toNat < 2 ^ 32
  /-- All 32 general-purpose registers agree (`x0 = 0` automatically on both sides). -/
  regsEq : ∀ r : Kraken.RISCV.Reg, readReg q.regs r.toBitVec5 = k.data.regs.get r
  /-- Every byte present in partial Kraken data memory agrees with `q.mem`. -/
  dmemEq : ∀ (a : BitVec 32) (b : UInt8), k.data.dmem[a]? = some b → q.mem a = b.toBitVec
  /-- Code image `img` is mapped intact at `[baseAddr, baseAddr + img.size)` in `q.mem`. -/
  codeEq : ∀ (off : Nat) (h : off < img.size),
    q.mem (baseAddr + BitVec.ofNat 32 off) = (img[off]'h).toBitVec
  /-- Partial Kraken data memory is disjoint from the code image
  `[baseAddr, baseAddr + img.size)`. -/
  dmemDisjointCode : ∀ (off : Nat), off < img.size →
    k.data.dmem[baseAddr + BitVec.ofNat 32 off]? = none

/-- Predicate asserting that no 4-byte-aligned instruction fetch from `img` mapped at `baseAddr`
decodes to Zifencei `FENCE.I` (`opcode = opMiscMem`, `funct3 = 1`), which `Kraken.RISCV.decode32`
accepts as a NOP while strict base-RV32IM `Quartz.Rv32im` traps as illegal. -/
def NoFenceI (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ off : Nat, (baseAddr.toNat + off) % 4 = 0 → off + 4 ≤ img.size →
    ¬ (rvOpcode (readU32LE img off) = opMiscMem ∧ rvFunct3 (readU32LE img off) = 1#3)

/-- Kernel-friendly Boolean checker for `NoFenceI` using pure structural recursion on `Nat`. -/
def noFenceIBoolAux (img : ByteArray) (baseAddr : BitVec 32) : Nat → Bool
  | 0 => true
  | n + 1 =>
    (if (baseAddr.toNat + n) % 4 == 0 then
      !(rvOpcode (readU32LE img n) == opMiscMem && rvFunct3 (readU32LE img n) == 1#3)
    else true) &&
      noFenceIBoolAux img baseAddr n

/-- Decidable Boolean witness for `NoFenceI img baseAddr`. -/
def noFenceIBool (img : ByteArray) (baseAddr : BitVec 32) : Bool :=
  if img.size < 4 then true else noFenceIBoolAux img baseAddr (img.size - 3)

/-- Single-cycle closed-loop execution of live `rv32imFullCore` coupled to external byte memory
`mem` (with `rst = false`): fetches instruction at `pc`, supplies combinational memory read data,
steps `rv32imFullCore.stepFn`, and commits any memory bus write to `mem`. -/
def rv32imFullCoreStepWithMem (st : rv32imFullStateTy.interp) (mem : Mem32) :
    rv32imFullStateTy.interp × Mem32 × Rv32FullOut :=
  let s := fullStateToSpec st mem
  let instr := fetchInstr mem s.pc
  let d := decodeRv32imStrict instr
  let memRData := readWord mem (readReg s.regs d.base.rs1 + d.base.imm)
  let r := rv32imFullCore.stepFn st (mkFullIn instr memRData false)
  let outSpec := fullOutToSpec r.2
  let mem' := applyMemBusWrite mem outSpec
  (r.1, mem', outSpec)

/-- Run live `rv32imFullCore` coupled to external byte memory `mem0` for `n` cycles (`rst = false`)
using pure structural recursion on `n`. -/
def rv32imFullCoreRunN (st0 : rv32imFullStateTy.interp) (mem0 : Mem32) :
    Nat → rv32imFullStateTy.interp × Mem32
  | 0 => (st0, mem0)
  | n + 1 =>
    let (st1, mem1, _) := rv32imFullCoreStepWithMem st0 mem0
    rv32imFullCoreRunN st1 mem1 n

end LeanQbe.T.Rv32.OracleRv32im

public section

namespace LeanQbe.T.Rv32.OracleRv32im

open Std.ExtHashMap
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 2. `NoFenceI` Boolean Soundness & `Int64` / `BitVec` Helpers -/

private theorem noFenceIBoolAux_iff (img : ByteArray) (baseAddr : BitVec 32) :
    ∀ k : Nat, noFenceIBoolAux img baseAddr k = true ↔
      ∀ off < k, (baseAddr.toNat + off) % 4 = 0 →
        ¬ (rvOpcode (readU32LE img off) = opMiscMem ∧ rvFunct3 (readU32LE img off) = 1#3)
  | 0 => ⟨(fun _ _ hoff => nomatch hoff), fun _ => rfl⟩
  | k + 1 => by
    dsimp only [noFenceIBoolAux]
    rw [Bool.and_eq_true, noFenceIBoolAux_iff img baseAddr k]
    constructor
    · rintro ⟨hk, hrest⟩ off hoff hmod
      by_cases heq : off = k
      · subst heq
        simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hk
        rintro ⟨h1, h2⟩
        rcases hk with h1' | h2'
        · exact h1' h1
        · exact h2' h2
      · exact hrest off (by omega) hmod
    · intro hall
      refine ⟨?_, fun off hoff hmod => hall off (by omega) hmod⟩
      by_cases hmod : (baseAddr.toNat + k) % 4 = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true',
          Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        have hnot := hall k (by omega) hmod
        by_cases h1 : rvOpcode (readU32LE img k) = opMiscMem
        · exact Or.inr fun h2 => hnot ⟨h1, h2⟩
        · exact Or.inl h1
      · have hbf : ((baseAddr.toNat + k) % 4 == 0) = false := beq_false_of_ne hmod
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]

theorem noFenceIBool_iff (img : ByteArray) (baseAddr : BitVec 32) :
    noFenceIBool img baseAddr = true ↔ NoFenceI img baseAddr := by
  unfold noFenceIBool NoFenceI
  by_cases h4 : img.size < 4
  · simp only [h4, ↓reduceIte, true_iff]
    intro off _ hoff
    omega
  · simp only [h4, ↓reduceIte, noFenceIBoolAux_iff]
    constructor
    · intro h off hmod hoff
      exact h off (by omega) hmod
    · intro h off hoff hmod
      exact h off hmod (by omega)

theorem int64_toUInt64_toNat (x : Int64) : x.toUInt64.toNat = x.toBitVec.toNat := rfl

theorem int64_ofBitVec_zeroExtend_setWidth (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

theorem int64_ofBitVec_zeroExtend_toNat (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  rw [int64_toUInt64_toNat, Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem int64_ofBitVec_zeroExtend_lt (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat < 2 ^ 32 := by
  rw [int64_ofBitVec_zeroExtend_toNat]
  exact x.isLt

theorem Rv32imRel.kpc_toNat {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k) :
    k.pc.toUInt64.toNat = q.pc.toNat := by
  rw [hrel.pcEq, BitVec.toNat_setWidth, ← int64_toUInt64_toNat]
  exact (Nat.mod_eq_of_lt hrel.pcBound).symm

theorem Rv32imRel.kpc_eq {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k) :
    k.pc = Int64.ofBitVec (q.pc.zeroExtend 64) := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, ← int64_toUInt64_toNat, hrel.kpc_toNat]
  have hq : q.pc.toNat < 2 ^ 32 := q.pc.isLt
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem Rv32imRel.readReg_eq {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k) (idx : BitVec 5) :
    readReg q.regs idx = k.data.regs.get (Reg.ofBitVec5 idx) := by
  have h := hrel.regsEq (Reg.ofBitVec5 idx)
  rwa [Reg.toBitVec5_ofBitVec5] at h

theorem Rv32imRel.codeEq_bang {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k) (off : Nat) (h : off < img.size) :
    q.mem (baseAddr + BitVec.ofNat 32 off) = (img[off]!).toBitVec := by
  have hbang : img[off]! = img[off]'h := getElem!_pos img off h
  rw [hbang]
  exact hrel.codeEq off h

theorem int64_add_setWidth32 (a b : Int64) :
    (a + b).toBitVec.setWidth 32 = a.toBitVec.setWidth 32 + b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

private theorem extractLsb'_0_2_eq_zero_iff_mod4 (x : BitVec 32) :
    x.extractLsb' 0 2 = 0#2 ↔ x.toNat % 4 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    exact h

private theorem bne_extractLsb'_0_2_eq_false (x : BitVec 32) (h : x.toNat % 4 = 0) :
    (x.extractLsb' 0 2 != 0#2) = false := by
  rw [(extractLsb'_0_2_eq_zero_iff_mod4 x).mpr h]
  rfl

theorem extractLsb'_0_1_bne_iff_getLsbD (x : BitVec 32) :
    (x.extractLsb' 0 1 != 0#1) = x.getLsbD 0 := by
  cases h : x.getLsbD 0
  · have hz : x.extractLsb' 0 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and, h]
      rfl
    rw [hz]; rfl
  · have h1 : x.extractLsb' 0 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and, h]
      rfl
    rw [h1]; rfl

theorem and_31_toNat (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := by
  have heq : x &&& 31#32 = (x.extractLsb' 0 5).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      Nat.zero_add, hi, decide_true, Bool.true_and]
    by_cases h5 : i < 5
    · have hb : (31#32 : BitVec 32).getLsbD i = true := by
        match i, h5 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      simp [h5, hb]
    · have hb : (31#32 : BitVec 32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 31 < 2 ^ i := by
          have h32 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hpow]
        simp
      simp [h5, hb]
  rw [heq, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hlt : x.toNat % 2 ^ 5 < 2 ^ 32 := by omega
  exact Nat.mod_eq_of_lt hlt

theorem shamt_immI (word : BitVec 32) :
    (immI word &&& 31#32).toNat = (word.extractLsb' 20 5).toNat := by
  rw [and_31_toNat]
  have hlo : (immI word).extractLsb' 0 5 = word.extractLsb' 20 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [immI, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, Nat.zero_add, hi,
      decide_true, Bool.true_and, show i < 32 by omega, show i < 12 by omega, ↓reduceIte]
  have hn := congrArg BitVec.toNat hlo
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hn
  exact hn

theorem readWord_eq_readU32LE {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k)
    (hin : pcInImage baseAddr img.size k.pc)
    (h4 : k.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size) :
    fetchInstr q.mem q.pc = readU32LE img (k.pc.toUInt64.toNat - baseAddr.toNat) := by
  rcases hin with ⟨hsz, hge, hlt⟩
  let off := k.pc.toUInt64.toNat - baseAddr.toNat
  have hqpc : q.pc.toNat = baseAddr.toNat + off := by
    rw [← hrel.kpc_toNat]
    omega
  have haddr (j : Nat) (hj : j < 4) :
      q.pc + BitVec.ofNat 32 j = baseAddr + BitVec.ofNat 32 (off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hj32 : j < 2 ^ 32 := by omega
    have hoff32 : off + j < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hj32, Nat.mod_eq_of_lt hoff32, hqpc, Nat.add_assoc]
  have hb (j : Nat) (hj : j < 4) :
      q.mem (q.pc + BitVec.ofNat 32 j) = (byteAt img (off + j)).toBitVec := by
    rw [haddr j hj]
    have hofflt : off + j < img.size := by omega
    rw [hrel.codeEq (off + j) hofflt]
    simp [byteAt, hofflt]
  have hb0 : q.mem q.pc = (byteAt img off).toBitVec := by
    have h0 := hb 0 (by omega)
    simpa [BitVec.add_zero] using h0
  have hb1 : q.mem (q.pc + 1#32) = (byteAt img (off + 1)).toBitVec := hb 1 (by omega)
  have hb2 : q.mem (q.pc + 2#32) = (byteAt img (off + 2)).toBitVec := hb 2 (by omega)
  have hb3 : q.mem (q.pc + 3#32) = (byteAt img (off + 3)).toBitVec := hb 3 (by omega)
  simp only [fetchInstr, readWord, readU32LE, hb0, hb1, hb2, hb3]
  change (((byteAt img (off + 3)).toBitVec ++ (byteAt img (off + 2)).toBitVec) ++
      (byteAt img (off + 1)).toBitVec) ++ (byteAt img off).toBitVec =
    (byteAt img (off + 3)).toBitVec ++
      ((byteAt img (off + 2)).toBitVec ++
        ((byteAt img (off + 1)).toBitVec ++ (byteAt img off).toBitVec))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show i - 16 = i - 8 - 8 by omega]
      · simp [h8, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show i - 24 = i - 8 - 8 - 8 by omega]

/-! ## 3. Immediate & M-Extension Arithmetic Agreement Lemmas -/

private theorem signExtend64_setWidth32 {n : Nat} (x : BitVec n) :
    (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega]

theorem rvImmI_setWidth32 (word : BitVec 32) :
    (rvImmI word).toBitVec.setWidth 32 = immI word := by
  simp only [rvImmI, immI, Int64.toBitVec_ofBitVec]
  exact signExtend64_setWidth32 _

theorem rvImmS_setWidth32 (word : BitVec 32) :
    (rvImmS word).toBitVec.setWidth 32 = immS word := by
  simp only [rvImmS, immS, Int64.toBitVec_ofBitVec]
  exact signExtend64_setWidth32 _

theorem rvImmB_setWidth32 (word : BitVec 32) :
    (rvImmB word).toBitVec.setWidth 32 = immB word := by
  simp only [rvImmB, immB, Int64.toBitVec_ofBitVec]
  rw [signExtend64_setWidth32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 1
  · simp [h1, show i < 5 by omega, show i < 11 by omega, show i < 12 by omega]
  · by_cases h5 : i < 5
    · simp [h1, h5, show i < 11 by omega, show i < 12 by omega, show i - 1 < 4 by omega]
    · by_cases h11 : i < 11
      · simp [h1, h5, h11, show i < 12 by omega, show ¬(i - 1 < 4) by omega,
          show i - 1 - 4 < 6 by omega, show i - 5 = i - 1 - 4 by omega]
      · by_cases h12 : i < 12
        · simp [h1, h11, h12, show ¬(i - 1 < 4) by omega, show ¬(i - 1 - 4 < 6) by omega,
            show i - 1 - 4 - 6 < 1 by omega, show i - 11 = i - 1 - 4 - 6 by omega]
        · simp [h1, h12, show ¬(i - 1 < 4) by omega, show ¬(i - 1 - 4 < 6) by omega,
            show ¬(i - 1 - 4 - 6 < 1) by omega, show i - 12 = i - 1 - 4 - 6 - 1 by omega]

theorem rvImmU_shl12 (word : BitVec 32) :
    ((rvImmU word).toBitVec.setWidth 32) <<< 12 = immU word := by
  have hofNat (n : Nat) : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [rvImmU, immU, hofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_append, Nat.shiftLeft_eq]
  have hlt : (word.extractLsb' 12 20).toNat < 2 ^ 20 := (word.extractLsb' 12 20).isLt
  rw [Nat.mod_eq_of_lt (by omega : (word.extractLsb' 12 20).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (word.extractLsb' 12 20).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (word.extractLsb' 12 20).toNat * 2 ^ 12 < 2 ^ 32)]
  simp

theorem rvImmJ_setWidth32 (word : BitVec 32) :
    (rvImmJ word).toBitVec.setWidth 32 = immJ word := by
  simp only [rvImmJ, immJ, Int64.toBitVec_ofBitVec]
  rw [signExtend64_setWidth32]
  have hpack :
      (word.extractLsb' 31 1 ++ (word.extractLsb' 12 8 ++ (word.extractLsb' 20 1 ++
        (word.extractLsb' 21 10 ++ 0#1))) : BitVec 21) =
      (((word.extractLsb' 31 1 ++ word.extractLsb' 12 8) ++ word.extractLsb' 20 1) ++
        word.extractLsb' 21 10) ++ 0#1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append]
    by_cases h1 : i < 1
    · simp [h1, show i < 11 by omega, show i < 12 by omega, show i < 20 by omega]
    · by_cases h11 : i < 11
      · simp [h1, h11, show i < 12 by omega, show i < 20 by omega, show i - 1 < 10 by omega]
      · by_cases h12 : i < 12
        · simp [h1, h11, h12, show i < 20 by omega, show ¬(i - 1 < 10) by omega,
            show i - 1 - 10 < 1 by omega, show i - 11 = i - 1 - 10 by omega]
        · by_cases h20 : i < 20
          · simp [h1, h12, h20, show ¬(i - 1 < 10) by omega, show ¬(i - 1 - 10 < 1) by omega,
              show i - 1 - 10 - 1 < 8 by omega, show i - 12 = i - 1 - 10 - 1 by omega]
          · simp [h1, h20, show ¬(i - 1 < 10) by omega, show ¬(i - 1 - 10 < 1) by omega,
              show ¬(i - 1 - 10 - 1 < 8) by omega, show i - 20 = i - 1 - 10 - 1 - 8 by omega]
  rw [hpack]

private theorem signExtend64_eq_ofInt (a : BitVec 32) :
    a.signExtend 64 = BitVec.ofInt 64 a.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_ofInt, show min 64 32 = 32 from rfl]
  have h1 : -(2 ^ 31 : Int) ≤ a.toInt := a.le_toInt
  have h2 : a.toInt < (2 ^ 31 : Int) := a.toInt_lt
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

private theorem setWidth64_eq_ofInt (b : BitVec 32) :
    b.setWidth 64 = BitVec.ofInt 64 (b.toNat : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have h1 : (b.toNat : Int) % ((2 ^ 64 : Nat) : Int) = (b.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

theorem rvMulh_eq (a b : BitVec 32) :
    rvMulh a b = MulDivOp.eval .mulh a b := by
  simp only [rvMulh, MulDivOp.eval, Nat.reduceAdd, signExtend64_eq_ofInt]

theorem rvMulhsu_eq (a b : BitVec 32) :
    rvMulhsu a b = MulDivOp.eval .mulhsu a b := by
  simp only [rvMulhsu, MulDivOp.eval, Nat.reduceAdd, BitVec.zeroExtend,
    signExtend64_eq_ofInt, setWidth64_eq_ofInt]

theorem rvMulhu_eq (a b : BitVec 32) :
    rvMulhu a b = MulDivOp.eval .mulhu a b := by
  simp only [rvMulhu, MulDivOp.eval, Nat.reduceAdd, BitVec.zeroExtend]

theorem rvDiv_eq (a b : BitVec 32) :
    rvDiv a b = MulDivOp.eval .div a b := by
  simp only [rvDiv, MulDivOp.eval]
  have hall : BitVec.allOnes 32 = 0xFFFFFFFF#32 := rfl
  have hmin : BitVec.intMin 32 = 0x80000000#32 := rfl
  rw [hall, hmin]
  by_cases hb : (b == 0#32) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hov : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = true
    · simp [hov]
    · simp only [hov, Bool.false_eq_true, ↓reduceIte]
      have hne : a ≠ BitVec.intMin 32 ∨ b ≠ BitVec.allOnes 32 := by
        by_cases ha : a = BitVec.intMin 32
        · by_cases hb1 : b = BitVec.allOnes 32
          · exfalso
            apply hov
            rw [ha, hb1, hmin, hall]
            rfl
          · exact Or.inr hb1
        · exact Or.inl ha
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sdiv_of_ne_or_ne a b hne, BitVec.toInt_ofInt]
      have ha1 : -(2 ^ 31 : Int) ≤ a.toInt := a.le_toInt
      have ha2 : a.toInt < (2 ^ 31 : Int) := a.toInt_lt
      have hbne : b.toInt ≠ 0 := by
        intro hz
        apply hb
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toInt_eq
        simpa using hz
      have hlo : -(2 ^ 31 : Int) ≤ a.toInt.tdiv b.toInt := by
        have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
          rw [Int.natAbs_tdiv]
          exact Nat.div_le_self _ _
        have ha_abs : a.toInt.natAbs ≤ 2 ^ 31 := by omega
        omega
      have hhi : a.toInt.tdiv b.toInt < (2 ^ 31 : Int) := by
        by_cases haMin : a.toInt = -(2 ^ 31 : Int)
        · have hbNotNeg1 : b.toInt ≠ -1 := by
            intro hb1
            rcases hne with haNe | hbNe
            · apply haNe
              apply BitVec.eq_of_toInt_eq
              simpa [BitVec.toInt_intMin] using haMin
            · apply hbNe
              apply BitVec.eq_of_toInt_eq
              simpa [BitVec.toInt_allOnes] using hb1
          by_cases hb1 : b.toInt = 1
          · rw [haMin, hb1]; decide
          · have hbge2 : 2 ≤ b.toInt.natAbs := by omega
            have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ 2 ^ 30 := by
              rw [Int.natAbs_tdiv, haMin]
              have hdiv : (2 ^ 31 : Nat) / b.toInt.natAbs ≤ 2 ^ 31 / 2 :=
                Nat.div_le_div_left hbge2 (by omega)
              exact hdiv
            omega
        · have ha_abs : a.toInt.natAbs < 2 ^ 31 := by omega
          have hnat : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
            rw [Int.natAbs_tdiv]
            exact Nat.div_le_self _ _
          omega
      rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem rvDivu_eq (a b : BitVec 32) :
    rvDivu a b = MulDivOp.eval .divu a b := by
  simp only [rvDivu, MulDivOp.eval]
  have hall : BitVec.allOnes 32 = 0xFFFFFFFF#32 := rfl
  rw [hall]
  by_cases hb : (b == 0#32) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    have hq : a.toNat / b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    exact (Nat.mod_eq_of_lt hq).symm

theorem rvRem_eq (a b : BitVec 32) :
    rvRem a b = MulDivOp.eval .rem a b := by
  simp only [rvRem, MulDivOp.eval]
  have hall : BitVec.allOnes 32 = 0xFFFFFFFF#32 := rfl
  have hmin : BitVec.intMin 32 = 0x80000000#32 := rfl
  rw [hall, hmin]
  by_cases hb : (b == 0#32) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hov : (a == 0x80000000#32 && b == 0xFFFFFFFF#32) = true
    · simp [hov]
    · simp only [hov, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_srem, BitVec.toInt_ofInt]
      have ha1 : -(2 ^ 31 : Int) ≤ a.toInt := a.le_toInt
      have ha2 : a.toInt < (2 ^ 31 : Int) := a.toInt_lt
      have hb1 : -(2 ^ 31 : Int) ≤ b.toInt := b.le_toInt
      have hb2 : b.toInt < (2 ^ 31 : Int) := b.toInt_lt
      have hbne : b.toInt ≠ 0 := by
        intro hz; apply hb; apply beq_iff_eq.mpr; apply BitVec.eq_of_toInt_eq; simpa using hz
      have hrem_bounds : -(2 ^ 31 : Int) ≤ a.toInt.tmod b.toInt ∧
          a.toInt.tmod b.toInt < (2 ^ 31 : Int) := by
        by_cases haMin : a.toInt = -(2 ^ 31 : Int)
        · by_cases hbMin : b.toInt = -(2 ^ 31 : Int)
          · rw [haMin, hbMin]; decide
          · have hb_abs : b.toInt.natAbs < 2 ^ 31 := by omega
            have hnat : (a.toInt.tmod b.toInt).natAbs < b.toInt.natAbs := by
              rw [Int.natAbs_tmod]
              exact Nat.mod_lt _ (by omega)
            omega
        · have ha_abs : a.toInt.natAbs < 2 ^ 31 := by omega
          have hnat : (a.toInt.tmod b.toInt).natAbs ≤ a.toInt.natAbs := by
            rw [Int.natAbs_tmod]
            exact Nat.mod_le _ _
          omega
      rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem rvRemu_eq (a b : BitVec 32) :
    rvRemu a b = MulDivOp.eval .remu a b := by
  simp only [rvRemu, MulDivOp.eval]
  by_cases hb : (b == 0#32) = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
    have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun hz =>
      hb (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using hz)))
    have hr : a.toNat % b.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ hbPos) b.isLt
    exact (Nat.mod_eq_of_lt hr).symm

/-! ## 4. Register File & Memory Load/Store Agreement Helpers -/

theorem regsEq_writeReg {regs : Fin 32 → BitVec 32} {kregs : RegFile 32}
    (hregs : ∀ r : Reg, readReg regs r.toBitVec5 = kregs.get r)
    (rd : BitVec 5) (v : BitVec 32) :
    ∀ r : Reg,
      readReg (if rd != 0#5 then writeReg regs rd v else regs) r.toBitVec5 =
        (kregs.set (Reg.ofBitVec5 rd) v).get r := by
  intro r
  by_cases hrd : rd = 0#5
  · subst hrd
    have h0 : Reg.ofBitVec5 0#5 = .x0 := rfl
    rw [h0, RegFile.set_x0]
    exact hregs r
  · have hbne : (rd != 0#5) = true := bne_iff_ne.mpr hrd
    simp only [hbne, ↓reduceIte]
    have hrdRegNe : Reg.ofBitVec5 rd ≠ .x0 := by
      intro h0
      apply hrd
      have h := congrArg Reg.toBitVec5 h0
      rw [Reg.toBitVec5_ofBitVec5] at h
      exact h
    by_cases hr : r = Reg.ofBitVec5 rd
    · subst hr
      rw [Reg.toBitVec5_ofBitVec5, writeReg_read_self regs rd v hrd,
        RegFile.get_set_same kregs hrdRegNe v]
    · have hrne : r.toBitVec5 ≠ rd := by
        intro heq
        apply hr
        have := congrArg Reg.ofBitVec5 heq
        rwa [Reg.ofBitVec5_toBitVec5] at this
      rw [writeReg_read_other regs rd r.toBitVec5 v hrne,
        RegFile.get_set_of_ne kregs (Ne.symm hr) v]
      exact hregs r

private theorem mul256_add_eq_or (hi lo : Nat) (hlo : lo < 256) :
    (hi <<< 8) ||| lo = hi * 256 + lo := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 8
  · have hlt : ¬(8 ≤ k) := by omega
    simp only [hlt, decide_false, Bool.false_and, Bool.false_or]
    have htb (n : Nat) : n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      cases hmod : n / 2 ^ k % 2 with
      | zero => rfl
      | succ m =>
        have hlt2 : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm0 : m = 0 := by omega
        subst hm0
        rfl
    rw [htb, htb]
    have heq : lo / 2 ^ k % 2 = (hi * 256 + lo) / 2 ^ k % 2 := by
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega
    rw [heq]
  · have hge : 8 ≤ k := by omega
    have hlo0 : lo.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
      omega
    simp only [hge, decide_true, Bool.true_and, hlo0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 256 * 2 ^ (k - 8) := by
      have : k = 8 + (k - 8) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (hi * 256 + lo) / 256 = hi := by omega
    rw [hdiv]

private theorem loadBytes_mem_eq {dmem : Mem 32} {mem : Mem32}
    (hdmem : ∀ a b, dmem[a]? = some b → mem a = b.toBitVec)
    {addr : BitVec 32} {n : Nat} {bs : List UInt8}
    (hl : Mem.loadBytes dmem addr n = some bs) :
    bs.length = n ∧ ∀ (j : Nat), j < n →
      ∃ (b : UInt8), dmem[addr + BitVec.ofNat 32 j]? = some b ∧
        bs[j]? = some b ∧ mem (addr + BitVec.ofNat 32 j) = b.toBitVec := by
  have haux : ∀ (xs : List Nat) (ys : List UInt8),
      (xs.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id = some ys →
      ys.length = xs.length ∧
      ∀ (k : Nat) (hk : k < xs.length),
        ∃ b, dmem[addr + BitVec.ofNat 32 (xs[k]'hk)]? = some b ∧ ys[k]? = some b := by
    intro xs
    induction xs with
    | nil =>
      intro ys h
      simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun k hk => nomatch hk⟩
    | cons x xs ih =>
      intro ys h
      simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at h
      cases hx : dmem.get? (addr + BitVec.ofNat 32 x) with
      | none => rw [hx] at h; cases h
      | some b =>
        rw [hx] at h
        simp only [Option.bind_some] at h
        cases hrest : (xs.map (fun i => dmem.get? (addr + BitVec.ofNat 32 i))).mapM id with
        | none => rw [hrest] at h; cases h
        | some rest =>
          rw [hrest] at h
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hget⟩ := ih rest hrest
          refine ⟨by simp [hlen], fun k hk => ?_⟩
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero]
            exact ⟨b, by rwa [get?_eq_getElem?] at hx, rfl⟩
          | succ k' =>
            simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
            exact hget k' (by simpa using hk)
  rw [mem_loadBytes_def] at hl
  obtain ⟨hlen, hget⟩ := haux (List.range n) bs hl
  rw [List.length_range] at hlen
  refine ⟨hlen, fun j hj => ?_⟩
  obtain ⟨b, hd, hbs⟩ := hget j (by simpa using hj)
  simp only [List.getElem_range] at hd
  exact ⟨b, hd, hbs, hdmem _ _ hd⟩

theorem loadInt_W8_eq {dmem : Mem 32} {mem : Mem32}
    (hdmem : ∀ a b, dmem[a]? = some b → mem a = b.toBitVec)
    {addr : BitVec 32} {i : Int} (hl : Mem.loadInt dmem addr 1 = some i) :
    BitVec.ofInt 8 i = (readWord mem addr).extractLsb' 0 8 := by
  rw [mem_loadInt_def] at hl
  cases hbs : Mem.loadBytes dmem addr 1 with
  | none => rw [hbs] at hl; cases hl
  | some bs =>
    rw [hbs] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    obtain ⟨hlen, hget⟩ := loadBytes_mem_eq hdmem hbs
    match bs, hlen with
    | [b0], _ =>
      obtain ⟨b0', _, hb0eq, hmem0⟩ := hget 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb0eq
      subst hb0eq
      simp only [BitVec.add_zero] at hmem0
      have hlo : (readWord mem addr).extractLsb' 0 8 = mem addr := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [readWord, BitVec.getLsbD_extractLsb', Nat.zero_add, hk, decide_true,
          Bool.true_and, BitVec.getLsbD_append, ↓reduceIte]
      rw [hlo, hmem0]
      apply BitVec.eq_of_toNat_eq
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
        UInt8.toNat]
      have hlt : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
      have hmod : (b0.toBitVec.toNat : Int) % ((2 ^ 8 : Nat) : Int) = (b0.toBitVec.toNat : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod, Int.toNat_natCast]

theorem loadInt_W16_eq {dmem : Mem 32} {mem : Mem32}
    (hdmem : ∀ a b, dmem[a]? = some b → mem a = b.toBitVec)
    {addr : BitVec 32} {i : Int} (hl : Mem.loadInt dmem addr 2 = some i) :
    BitVec.ofInt 16 i = (readWord mem addr).extractLsb' 0 16 := by
  rw [mem_loadInt_def] at hl
  cases hbs : Mem.loadBytes dmem addr 2 with
  | none => rw [hbs] at hl; cases hl
  | some bs =>
    rw [hbs] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    obtain ⟨hlen, hget⟩ := loadBytes_mem_eq hdmem hbs
    match bs, hlen with
    | [b0, b1], _ =>
      obtain ⟨_, _, hb0eq, hmem0⟩ := hget 0 (by omega)
      obtain ⟨_, _, hb1eq, hmem1⟩ := hget 1 (by omega)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hb0eq hb1eq
      subst hb0eq; subst hb1eq
      simp only [BitVec.add_zero] at hmem0
      have hlo : (readWord mem addr).extractLsb' 0 16 = mem (addr + 1#32) ++ mem addr := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [readWord, BitVec.getLsbD_extractLsb', Nat.zero_add, hk, decide_true,
          Bool.true_and, BitVec.getLsbD_append]
        by_cases h8 : k < 8
        · simp [h8]
        · simp [h8, show k - 8 < 8 by omega]
      rw [hlo, hmem0, hmem1]
      apply BitVec.eq_of_toNat_eq
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
        BitVec.toNat_append, UInt8.toNat]
      have h0lt : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
      have h1lt : b1.toBitVec.toNat < 256 := b1.toBitVec.isLt
      have hmod : ((b1.toBitVec.toNat : Int) * 256 + b0.toBitVec.toNat) % ((2 ^ 16 : Nat) : Int) =
          (b1.toBitVec.toNat : Int) * 256 + b0.toBitVec.toNat :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod, mul256_add_eq_or _ _ h0lt]
      omega

theorem loadInt_W32_eq {dmem : Mem 32} {mem : Mem32}
    (hdmem : ∀ a b, dmem[a]? = some b → mem a = b.toBitVec)
    {addr : BitVec 32} {i : Int} (hl : Mem.loadInt dmem addr 4 = some i) :
    BitVec.ofInt 32 i = readWord mem addr := by
  rw [mem_loadInt_def] at hl
  cases hbs : Mem.loadBytes dmem addr 4 with
  | none => rw [hbs] at hl; cases hl
  | some bs =>
    rw [hbs] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    subst hl
    obtain ⟨hlen, hget⟩ := loadBytes_mem_eq hdmem hbs
    match bs, hlen with
    | [b0, b1, b2, b3], _ =>
      obtain ⟨_, _, hb0eq, hmem0⟩ := hget 0 (by omega)
      obtain ⟨_, _, hb1eq, hmem1⟩ := hget 1 (by omega)
      obtain ⟨_, _, hb2eq, hmem2⟩ := hget 2 (by omega)
      obtain ⟨_, _, hb3eq, hmem3⟩ := hget 3 (by omega)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hb0eq hb1eq hb2eq hb3eq
      subst hb0eq; subst hb1eq; subst hb2eq; subst hb3eq
      simp only [BitVec.add_zero] at hmem0
      simp only [readWord, hmem0, hmem1, hmem2, hmem3]
      have hcat {w : Nat} (hi : BitVec w) (lo : BitVec 8) :
          (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
        rw [BitVec.toNat_append, mul256_add_eq_or _ _ lo.isLt]
      apply BitVec.eq_of_toNat_eq
      rw [hcat, hcat, hcat]
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt,
        UInt8.toNat]
      have h0lt : b0.toBitVec.toNat < 256 := b0.toBitVec.isLt
      have h1lt : b1.toBitVec.toNat < 256 := b1.toBitVec.isLt
      have h2lt : b2.toBitVec.toNat < 256 := b2.toBitVec.isLt
      have h3lt : b3.toBitVec.toNat < 256 := b3.toBitVec.isLt
      have hmod :
          ((((b3.toBitVec.toNat : Int) * 256 + b2.toBitVec.toNat) * 256 + b1.toBitVec.toNat) *
              256 + b0.toBitVec.toNat) % ((2 ^ 32 : Nat) : Int) =
          (((b3.toBitVec.toNat : Int) * 256 + b2.toBitVec.toNat) * 256 + b1.toBitVec.toNat) *
              256 + b0.toBitVec.toNat :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      omega

private theorem toInt_take_eq_toNat {w : Nat} (v : BitVec w) :
    v.toInt.take w = (v.toNat : Int) := by
  simp only [Int.take, BitVec.toInt]
  have hlt : v.toNat < 2 ^ w := v.isLt
  have hcast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := Int.natCast_pow 2 w
  rw [hcast]
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have hsub : (v.toNat : Int) - (2 : Int) ^ w = (v.toNat : Int) + (2 : Int) ^ w * (-1) := by
      omega
    rw [hsub, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem toBytes_1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  rw [← Int.toBytes_emod 1 v.toInt, show 8 * 1 = 8 from rfl, toInt_take_eq_toNat]
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 256 := v.isLt
  have hmod : (v.toNat : Int) % (2 ^ 8 : Int) = (v.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, Int.toNat_natCast]
  simp only [Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hv

private theorem toBytes_2_bv16 (v : BitVec 16) :
    Int.toBytes 2 v.toInt =
      [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)] := by
  rw [← Int.toBytes_emod 2 v.toInt, show 8 * 2 = 16 from rfl, toInt_take_eq_toNat]
  simp only [Int.toBytes, Int.take]
  have hv : v.toNat < 65536 := v.isLt
  have h0 : ((v.toNat : Int) % 2 ^ 8).toNat.toUInt8 = UInt8.ofBitVec (v.extractLsb' 0 8) := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have h1 : (((v.toNat : Int) / 256) % 2 ^ 8).toNat.toUInt8 =
      UInt8.ofBitVec (v.extractLsb' 8 8) := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [h0, h1]

private theorem toBytes_4_bv32 (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [ UInt8.ofBitVec (v.extractLsb' 0 8)
      , UInt8.ofBitVec (v.extractLsb' 8 8)
      , UInt8.ofBitVec (v.extractLsb' 16 8)
      , UInt8.ofBitVec (v.extractLsb' 24 8) ] := by
  rw [← Int.toBytes_emod 4 v.toInt, show 8 * 4 = 32 from rfl, toInt_take_eq_toNat]
  simp only [Int.toBytes, Int.take]
  have hbyte (m : Nat) (k : Nat) (hm : m = v.toNat / 2 ^ (8 * k)) :
      ((m : Int) % 2 ^ 8).toNat.toUInt8 = UInt8.ofBitVec (v.extractLsb' (8 * k) 8) := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.toUInt8, UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.toNat_ofNat,
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hm]
    have hmod : ((v.toNat / 2 ^ (8 * k) : Nat) : Int) % (2 ^ 8 : Int) =
        (((v.toNat / 2 ^ (8 * k)) % 2 ^ 8 : Nat) : Int) := by omega
    rw [hmod, Int.toNat_natCast, Nat.mod_mod]
  have h0 := hbyte v.toNat 0 (by simp)
  have h1 := hbyte (v.toNat / 256) 1 (by rfl)
  have h2 := hbyte (v.toNat / 256 / 256) 2 (by rw [Nat.div_div_eq_div_mul])
  have h3 := hbyte (v.toNat / 256 / 256 / 256) 3
    (by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul])
  have hc1 : (v.toNat : Int) / 256 = ((v.toNat / 256 : Nat) : Int) := by omega
  have hc2 : ((v.toNat / 256 : Nat) : Int) / 256 = ((v.toNat / 256 / 256 : Nat) : Int) := by omega
  have hc3 : ((v.toNat / 256 / 256 : Nat) : Int) / 256 =
      ((v.toNat / 256 / 256 / 256 : Nat) : Int) := by omega
  rw [h0, hc1, h1, hc2, h2, hc3, h3]

private theorem add_ne_small {addr : BitVec 32} {k1 k2 : BitVec 32} (h : k1 ≠ k2) :
    addr + k1 ≠ addr + k2 := by
  intro heq
  apply h
  have := congrArg (fun x => x - addr) heq
  simpa using this

private theorem eq_add_of_sub_toNat {a addr : BitVec 32} {j : Nat} (hj : j < 2 ^ 32)
    (h : (a - addr).toNat = j) : a = addr + BitVec.ofNat 32 j := by
  have hsub : a - addr = BitVec.ofNat 32 j := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]
  have hadd := congrArg (fun x => addr + x) hsub
  rw [BitVec.add_comm addr (a - addr), BitVec.sub_add_cancel] at hadd
  exact hadd

theorem store_preserves_mem_rel {img : ByteArray} {baseAddr : BitVec 32}
    {dmem : Mem 32} {mem : Mem32}
    (hdmem : ∀ a b, dmem[a]? = some b → mem a = b.toBitVec)
    (hcode : ∀ (off : Nat) (h : off < img.size),
      mem (baseAddr + BitVec.ofNat 32 off) = (img[off]'h).toBitVec)
    (hdisj : ∀ (off : Nat), off < img.size →
      dmem[baseAddr + BitVec.ofNat 32 off]? = none)
    {addr : BitVec 32} {mw : MemWidth} {i : Int} (rs2Val : BitVec 32)
    (hmw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hload : Mem.loadInt dmem addr mw.bytes = some i) :
    let width : BitVec 2 :=
      match mw with | .W8 => 0#2 | .W16 => 1#2 | .W32 => 2#2 | .W64 => 3#2
    let v : BitVec mw.bits := rs2Val.setWidth mw.bits
    let dmem' := Mem.storeInt dmem addr mw.bytes v.toInt
    let mem' := memStoreWrite mem width addr rs2Val
    (∀ a b, dmem'[a]? = some b → mem' a = b.toBitVec) ∧
    (∀ (off : Nat) (h : off < img.size),
      mem' (baseAddr + BitVec.ofNat 32 off) = (img[off]'h).toBitVec) ∧
    (∀ (off : Nat), off < img.size →
      dmem'[baseAddr + BitVec.ofNat 32 off]? = none) := by
  have hloadBytes : ∃ bs, Mem.loadBytes dmem addr mw.bytes = some bs := by
    rw [mem_loadInt_def] at hload
    cases hbs : Mem.loadBytes dmem addr mw.bytes with
    | none => rw [hbs] at hload; cases hload
    | some bs => exact ⟨bs, rfl⟩
  rcases hloadBytes with ⟨bs0, hbs0⟩
  have hinDmem : ∀ j < mw.bytes, ∃ b, dmem[addr + BitVec.ofNat 32 j]? = some b := by
    intro j hj
    obtain ⟨b, hb, _, _⟩ := (loadBytes_mem_eq hdmem hbs0).2 j hj
    exact ⟨b, hb⟩
  have hneCode : ∀ (off : Nat), off < img.size → ∀ j < mw.bytes,
      baseAddr + BitVec.ofNat 32 off ≠ addr + BitVec.ofNat 32 j := by
    intro off hoff j hj heq
    obtain ⟨b, hb⟩ := hinDmem j hj
    rw [← heq, hdisj off hoff] at hb
    cases hb
  have hdmemDisj' (bs : List UInt8) (hlen : bs.length = mw.bytes) :
      ∀ (off : Nat), off < img.size →
        (dmem.union (bs.At addr))[baseAddr + BitVec.ofNat 32 off]? = none := by
    intro off hoff
    simp only [union_eq, getElem?_union]
    have hnot : (bs.At addr)[baseAddr + BitVec.ofNat 32 off]? = none := by
      rw [Std.ExtHashMap.getElem?_eq_none]
      intro hmem
      rw [mem_At_iff, hlen] at hmem
      rcases hmem with ⟨j, hj, heq⟩
      exact hneCode off hoff j hj heq
    rw [hnot, hdisj off hoff]
    rfl
  rcases hmw with rfl | rfl | rfl
  · -- W8 (`SB`)
    dsimp only [MemWidth.bytes, MemWidth.bits]
    simp only [mem_storeInt_def, mem_storeBytes_def]
    have hmw0 : memStoreWrite mem 0#2 addr rs2Val =
        writeByte mem addr (rs2Val.extractLsb' 0 8) := rfl
    rw [hmw0, toBytes_1_bv8]
    have hset : rs2Val.setWidth 8 = rs2Val.extractLsb' 0 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    rw [hset]
    let bs : List UInt8 := [UInt8.ofBitVec (rs2Val.extractLsb' 0 8)]
    refine ⟨?_, ?_, hdmemDisj' bs rfl⟩
    · intro a b hab
      simp only [union_eq, getElem?_union] at hab
      rw [get?_At bs addr a (by simp [bs])] at hab
      by_cases ha : a = addr
      · subst ha
        simp only [bs, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, List.getElem?_cons_zero,
          Option.some_or, Option.some.injEq] at hab
        subst hab
        simp [writeByte]
      · have hpos : (a - addr).toNat ≠ 0 := fun hz => by
          apply ha
          simpa [BitVec.add_zero] using
            eq_add_of_sub_toNat (a := a) (addr := addr) (j := 0) (by decide) hz
        have hnone : bs[(a - addr).toNat]? = none :=
          List.getElem?_eq_none (by simp only [bs, List.length_cons, List.length_nil]; omega)
        rw [hnone, Option.none_or] at hab
        simp only [writeByte, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
        exact hdmem a b hab
    · intro off hoff
      have hne0 : baseAddr + BitVec.ofNat 32 off ≠ addr := by
        simpa [BitVec.add_zero] using hneCode off hoff 0 (by decide)
      simp only [writeByte, beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
      exact hcode off hoff
  · -- W16 (`SH`)
    dsimp only [MemWidth.bytes, MemWidth.bits]
    simp only [mem_storeInt_def, mem_storeBytes_def]
    have hmw1 : memStoreWrite mem 1#2 addr rs2Val =
        writeHalf mem addr (rs2Val.extractLsb' 0 16) := rfl
    rw [hmw1, toBytes_2_bv16]
    have hset : rs2Val.setWidth 16 = rs2Val.extractLsb' 0 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    rw [hset]
    let bs : List UInt8 :=
      [UInt8.ofBitVec ((rs2Val.extractLsb' 0 16).extractLsb' 0 8),
       UInt8.ofBitVec ((rs2Val.extractLsb' 0 16).extractLsb' 8 8)]
    refine ⟨?_, ?_, hdmemDisj' bs rfl⟩
    · intro a b hab
      simp only [union_eq, getElem?_union] at hab
      rw [get?_At bs addr a (by simp [bs])] at hab
      by_cases ha1 : a = addr + 1#32
      · subst ha1
        have hsub : (addr + 1#32 - addr).toNat = 1 := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
        rw [hsub] at hab
        simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some_or,
          Option.some.injEq] at hab
        subst hab
        simp [writeHalf, writeByte]
      · by_cases ha0 : a = addr
        · subst ha0
          have hsub : (a - a).toNat = 0 := by simp
          rw [hsub] at hab
          simp only [bs, List.getElem?_cons_zero, Option.some_or, Option.some.injEq] at hab
          subst hab
          have h01 : a ≠ a + 1#32 := by
            have h := add_ne_small (addr := a) (k1 := 0#32) (k2 := 1#32) (by decide)
            rwa [BitVec.add_zero] at h
          simp [writeHalf, writeByte, beq_false_of_ne h01]
        · have hge2 : 2 ≤ (a - addr).toNat := by
            by_cases hlt : 2 ≤ (a - addr).toNat
            · exact hlt
            · exfalso
              have h01 : (a - addr).toNat = 0 ∨ (a - addr).toNat = 1 := by omega
              rcases h01 with hz | h1
              · exact ha0 (by simpa [BitVec.add_zero] using eq_add_of_sub_toNat (by decide) hz)
              · exact ha1 (eq_add_of_sub_toNat (by decide) h1)
          have hnone : bs[(a - addr).toNat]? = none :=
            List.getElem?_eq_none (by simp only [bs, List.length_cons, List.length_nil]; omega)
          rw [hnone, Option.none_or] at hab
          simp only [writeHalf, writeByte, beq_false_of_ne ha1, beq_false_of_ne ha0,
            Bool.false_eq_true, ↓reduceIte]
          exact hdmem a b hab
    · intro off hoff
      have hne0 : baseAddr + BitVec.ofNat 32 off ≠ addr := by
        simpa [BitVec.add_zero] using hneCode off hoff 0 (by decide)
      have hne1 : baseAddr + BitVec.ofNat 32 off ≠ addr + 1#32 := hneCode off hoff 1 (by decide)
      simp only [writeHalf, writeByte, beq_false_of_ne hne1, beq_false_of_ne hne0,
        Bool.false_eq_true, ↓reduceIte]
      exact hcode off hoff
  · -- W32 (`SW`)
    dsimp only [MemWidth.bytes, MemWidth.bits]
    simp only [mem_storeInt_def, mem_storeBytes_def]
    have hmw2 : memStoreWrite mem 2#2 addr rs2Val = writeWord mem addr rs2Val := rfl
    have hset : rs2Val.setWidth 32 = rs2Val := BitVec.setWidth_eq rs2Val
    rw [hmw2, hset, toBytes_4_bv32]
    let bs : List UInt8 :=
      [ UInt8.ofBitVec (rs2Val.extractLsb' 0 8)
      , UInt8.ofBitVec (rs2Val.extractLsb' 8 8)
      , UInt8.ofBitVec (rs2Val.extractLsb' 16 8)
      , UInt8.ofBitVec (rs2Val.extractLsb' 24 8) ]
    refine ⟨?_, ?_, hdmemDisj' bs rfl⟩
    · intro a b hab
      simp only [union_eq, getElem?_union] at hab
      rw [get?_At bs addr a (by simp [bs])] at hab
      by_cases ha3 : a = addr + 3#32
      · subst ha3
        have hsub : (addr + 3#32 - addr).toNat = 3 := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
        rw [hsub] at hab
        simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some_or,
          Option.some.injEq] at hab
        subst hab
        simp [writeWord, writeByte]
      · by_cases ha2 : a = addr + 2#32
        · subst ha2
          have hsub : (addr + 2#32 - addr).toNat = 2 := by
            rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
          rw [hsub] at hab
          simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some_or,
            Option.some.injEq] at hab
          subst hab
          have h23 : addr + 2#32 ≠ addr + 3#32 := add_ne_small (by decide)
          simp [writeWord, writeByte, beq_false_of_ne h23]
        · by_cases ha1 : a = addr + 1#32
          · subst ha1
            have hsub : (addr + 1#32 - addr).toNat = 1 := by
              rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
            rw [hsub] at hab
            simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some_or,
              Option.some.injEq] at hab
            subst hab
            have h13 : addr + 1#32 ≠ addr + 3#32 := add_ne_small (by decide)
            have h12 : addr + 1#32 ≠ addr + 2#32 := add_ne_small (by decide)
            simp [writeWord, writeByte, beq_false_of_ne h13, beq_false_of_ne h12]
          · by_cases ha0 : a = addr
            · subst ha0
              have hsub : (a - a).toNat = 0 := by simp
              rw [hsub] at hab
              simp only [bs, List.getElem?_cons_zero, Option.some_or, Option.some.injEq] at hab
              subst hab
              have h03 : a ≠ a + 3#32 := by
                have h := add_ne_small (addr := a) (k1 := 0#32) (k2 := 3#32) (by decide)
                rwa [BitVec.add_zero] at h
              have h02 : a ≠ a + 2#32 := by
                have h := add_ne_small (addr := a) (k1 := 0#32) (k2 := 2#32) (by decide)
                rwa [BitVec.add_zero] at h
              have h01 : a ≠ a + 1#32 := by
                have h := add_ne_small (addr := a) (k1 := 0#32) (k2 := 1#32) (by decide)
                rwa [BitVec.add_zero] at h
              simp [writeWord, writeByte, beq_false_of_ne h03, beq_false_of_ne h02,
                beq_false_of_ne h01]
            · have hge4 : 4 ≤ (a - addr).toNat := by
                by_cases hlt : 4 ≤ (a - addr).toNat
                · exact hlt
                · exfalso
                  have hcases : (a - addr).toNat = 0 ∨ (a - addr).toNat = 1 ∨
                      (a - addr).toNat = 2 ∨ (a - addr).toNat = 3 := by omega
                  rcases hcases with h0 | h1 | h2 | h3
                  · exact ha0 (by simpa [BitVec.add_zero] using eq_add_of_sub_toNat (by decide) h0)
                  · exact ha1 (eq_add_of_sub_toNat (by decide) h1)
                  · exact ha2 (eq_add_of_sub_toNat (by decide) h2)
                  · exact ha3 (eq_add_of_sub_toNat (by decide) h3)
              have hnone : bs[(a - addr).toNat]? = none :=
                List.getElem?_eq_none (by simp only [bs, List.length_cons, List.length_nil]; omega)
              rw [hnone, Option.none_or] at hab
              simp only [writeWord, writeByte, beq_false_of_ne ha3, beq_false_of_ne ha2,
                beq_false_of_ne ha1, beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
              exact hdmem a b hab
    · intro off hoff
      have hne0 : baseAddr + BitVec.ofNat 32 off ≠ addr := by
        simpa [BitVec.add_zero] using hneCode off hoff 0 (by decide)
      have hne1 : baseAddr + BitVec.ofNat 32 off ≠ addr + 1#32 := hneCode off hoff 1 (by decide)
      have hne2 : baseAddr + BitVec.ofNat 32 off ≠ addr + 2#32 := hneCode off hoff 2 (by decide)
      have hne3 : baseAddr + BitVec.ofNat 32 off ≠ addr + 3#32 := hneCode off hoff 3 (by decide)
      simp only [writeWord, writeByte, beq_false_of_ne hne3, beq_false_of_ne hne2,
        beq_false_of_ne hne1, beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
      exact hcode off hoff

/-! ## 5. Fast Modular `rv32imFullStep` Evaluation Helpers -/

theorem ne_ecall_of_opcode {word : BitVec 32} (h : instrOpcode word ≠ opcSystem) :
    (word == instrEcall) = false := by
  apply beq_false_of_ne
  intro heq; subst heq; exact h rfl

theorem ne_ebreak_of_opcode {word : BitVec 32} (h : instrOpcode word ≠ opcSystem) :
    (word == instrEbreak) = false := by
  apply beq_false_of_ne
  intro heq; subst heq; exact h rfl

theorem rel_nextPc_setReg {img : ByteArray} {baseAddr : BitVec 32}
    {q : Rv32FullState} {k : Kraken.RISCV.MachineState 32}
    (hrel : Rv32imRel img baseAddr q k)
    (rd : BitVec 5) (v : BitVec 32) (mepc' : BitVec 32) (mcause' : BitVec 4) (mtval' : BitVec 32) :
    Rv32imRel img baseAddr
      { pc := q.pc + 4#32
        regs := if rd != 0#5 then writeReg q.regs rd v else q.regs
        mem := q.mem, mtvec := q.mtvec, mepc := mepc', mcause := mcause', mtval := mtval',
        trapped := false }
      ⟨{ k.data with regs := k.data.regs.set (Reg.ofBitVec5 rd) v },
        Int64.ofBitVec ((q.pc + 4#32).zeroExtend 64)⟩ :=
  { notTrapped := rfl
    pcEq := (int64_ofBitVec_zeroExtend_setWidth (q.pc + 4#32)).symm
    pcBound := int64_ofBitVec_zeroExtend_lt (q.pc + 4#32)
    regsEq := regsEq_writeReg hrel.regsEq rd v
    dmemEq := hrel.dmemEq
    codeEq := hrel.codeEq
    dmemDisjointCode := hrel.dmemDisjointCode }

private theorem decodeRv32imStrict_fields_eq_raw (word : BitVec 32) :
    (decodeRv32imStrict word).base.rd = rvRd word ∧
    (decodeRv32imStrict word).base.rs1 = rvRs1 word ∧
    (decodeRv32imStrict word).base.rs2 = rvRs2 word ∧
    (decodeRv32imStrict word).base.memFunct3 = rvFunct3 word := by
  dsimp only [decodeRv32imStrict]
  cases isMulDivInstr word <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Fast step reduction when `d := decodeRv32imStrict word` is a non-trapping register-writing
sequential instruction (`LUI`, `AUIPC`, `OP-IMM`, `OP`, RV32M). Keeps `decodeRv32imStrict` opaque
during reduction so elaboration stays instantaneous. -/
theorem rv32imFullStep_simple_reg (q : Rv32FullState) (word : BitVec 32) (val : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = false)
    (hBr : (decodeRv32imStrict word).base.isBranch = false)
    (hWe : (decodeRv32imStrict word).base.regWe = (rvRd word != 0#5))
    (hWb :
      let d := decodeRv32imStrict word
      let rs1Val := readReg q.regs (rvRs1 word)
      let rs2Val := readReg q.regs (rvRs2 word)
      let aluB := if d.base.useImm then d.base.imm else rs2Val
      let execRes := if d.isMulDiv then MulDivOp.eval d.mulDivOp rs1Val rs2Val
                     else AluOp.eval d.base.aluOp rs1Val aluB
      (if d.base.isLui then d.base.imm
       else if d.base.isAuipc then q.pc + d.base.imm
       else execRes) = val) :
    (rv32imFullStep q word).1 =
      { pc := q.pc + 4#32
        regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word) val else q.regs
        mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause, mtval := q.mtval,
        trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.1, hf.2.1, hf.2.2.1, hIll, hEc, hEb, hLd, hSt, hJal, hJalr, hBr, hWe, hpcMis]
  simp only [Bool.false_and, Bool.or_false, Bool.not_false, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte]
  rw [hWb]

theorem rv32imFullStep_jal_red (q : Rv32FullState) (word : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (htgtAlign : (q.pc + immJ word).toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hLui : (decodeRv32imStrict word).base.isLui = false)
    (hAuipc : (decodeRv32imStrict word).base.isAuipc = false)
    (hJal : (decodeRv32imStrict word).base.isJal = true)
    (hWe : (decodeRv32imStrict word).base.regWe = (rvRd word != 0#5))
    (hImm : (decodeRv32imStrict word).base.imm = immJ word) :
    (rv32imFullStep q word).1 =
      { pc := q.pc + immJ word
        regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word) (q.pc + 4#32) else q.regs
        mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause, mtval := q.mtval,
        trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have htgtMis : ((q.pc + immJ word).extractLsb' 0 2 != 0#2) = false :=
    bne_extractLsb'_0_2_eq_false _ htgtAlign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.1, hIll, hEc, hEb, hLd, hSt, hLui, hAuipc, hJal, hWe, hImm, hpcMis]
  simp only [Bool.false_and, Bool.or_false, Bool.true_or, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, htgtMis, Bool.not_false]

theorem rv32imFullStep_jalr_red (q : Rv32FullState) (word : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (htgtAlign : (((readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32)).toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hLui : (decodeRv32imStrict word).base.isLui = false)
    (hAuipc : (decodeRv32imStrict word).base.isAuipc = false)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = true)
    (hWe : (decodeRv32imStrict word).base.regWe = (rvRd word != 0#5))
    (hImm : (decodeRv32imStrict word).base.imm = immI word) :
    (rv32imFullStep q word).1 =
      { pc := (readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32
        regs := if rvRd word != 0#5 then writeReg q.regs (rvRd word) (q.pc + 4#32) else q.regs
        mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause, mtval := q.mtval,
        trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have htgtMis :
      (((readReg q.regs (rvRs1 word) + immI word) &&& ~~~1#32).extractLsb' 0 2 != 0#2) = false :=
    bne_extractLsb'_0_2_eq_false _ htgtAlign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.1, hf.2.1, hIll, hEc, hEb, hLd, hSt, hLui, hAuipc, hJal, hJalr, hWe, hImm, hpcMis]
  simp only [Bool.false_and, Bool.or_false, Bool.true_or, Bool.or_true,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, htgtMis, Bool.not_false]

theorem rv32imFullStep_branch_red (q : Rv32FullState) (word : BitVec 32)
    (cond : Bool)
    (halign : q.pc.toNat % 4 = 0)
    (htgtAlign : cond = true → (q.pc + immB word).toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = false)
    (hBr : (decodeRv32imStrict word).base.isBranch = true)
    (hWe : (decodeRv32imStrict word).base.regWe = false)
    (hImm : (decodeRv32imStrict word).base.imm = immB word)
    (hCond : BranchOp.eval (decodeRv32imStrict word).base.branchOp
      (readReg q.regs (rvRs1 word)) (readReg q.regs (rvRs2 word)) = cond) :
    (rv32imFullStep q word).1 =
      { pc := if cond then q.pc + immB word else q.pc + 4#32
        regs := q.regs, mem := q.mem, mtvec := q.mtvec, mepc := q.mepc,
        mcause := q.mcause, mtval := q.mtval, trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.2.1, hf.2.2.1, hIll, hEc, hEb, hLd, hSt, hJal, hJalr, hBr, hWe, hImm, hCond, hpcMis]
  cases cond
  · simp only [Bool.false_and, Bool.or_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  · have htgtMis : ((q.pc + immB word).extractLsb' 0 2 != 0#2) = false :=
      bne_extractLsb'_0_2_eq_false _ (htgtAlign rfl)
    simp only [Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, htgtMis, Bool.not_false]

theorem rv32imFullStep_load_red (q : Rv32FullState) (word : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = true)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hLui : (decodeRv32imStrict word).base.isLui = false)
    (hAuipc : (decodeRv32imStrict word).base.isAuipc = false)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = false)
    (hBr : (decodeRv32imStrict word).base.isBranch = false)
    (hWe : (decodeRv32imStrict word).base.regWe = (rvRd word != 0#5))
    (hImm : (decodeRv32imStrict word).base.imm = immI word)
    (hMis : memAddrMisaligned ((rvFunct3 word).extractLsb' 0 2)
      (readReg q.regs (rvRs1 word) + immI word) = false) :
    (rv32imFullStep q word).1 =
      { pc := q.pc + 4#32
        regs := if rvRd word != 0#5 then
          writeReg q.regs (rvRd word)
            (memLoadExtract (rvFunct3 word)
              (readWord q.mem (readReg q.regs (rvRs1 word) + immI word)))
          else q.regs
        mem := q.mem, mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause, mtval := q.mtval,
        trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.1, hf.2.1, hf.2.2.2, hIll, hEc, hEb, hLd, hSt, hLui, hAuipc, hJal, hJalr, hBr, hWe,
    hImm, hMis, hpcMis]
  simp only [Bool.false_and, Bool.true_and, Bool.or_false, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]

theorem rv32imFullStep_store_red (q : Rv32FullState) (word : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = true)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = false)
    (hBr : (decodeRv32imStrict word).base.isBranch = false)
    (hWe : (decodeRv32imStrict word).base.regWe = false)
    (hImm : (decodeRv32imStrict word).base.imm = immS word)
    (hMis : memAddrMisaligned ((rvFunct3 word).extractLsb' 0 2)
      (readReg q.regs (rvRs1 word) + immS word) = false) :
    (rv32imFullStep q word).1 =
      { pc := q.pc + 4#32
        regs := q.regs
        mem := memStoreWrite q.mem ((rvFunct3 word).extractLsb' 0 2)
          (readReg q.regs (rvRs1 word) + immS word) (readReg q.regs (rvRs2 word))
        mtvec := q.mtvec, mepc := q.mepc, mcause := q.mcause, mtval := q.mtval,
        trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  have hf := decodeRv32imStrict_fields_eq_raw word
  dsimp only [rv32imFullStep]
  rw [hf.2.1, hf.2.2.1, hf.2.2.2, hIll, hEc, hEb, hLd, hSt, hJal, hJalr, hBr, hWe,
    hImm, hMis, hpcMis]
  simp only [Bool.false_and, Bool.true_and, Bool.or_false, Bool.and_false,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem rv32imFullStep_nop_red (q : Rv32FullState) (word : BitVec 32)
    (halign : q.pc.toNat % 4 = 0)
    (hIll : (decodeRv32imStrict word).base.isIllegal = false)
    (hEc : (decodeRv32imStrict word).base.isEcall = false)
    (hEb : (decodeRv32imStrict word).base.isEbreak = false)
    (hLd : (decodeRv32imStrict word).base.isLoad = false)
    (hSt : (decodeRv32imStrict word).base.isStore = false)
    (hJal : (decodeRv32imStrict word).base.isJal = false)
    (hJalr : (decodeRv32imStrict word).base.isJalr = false)
    (hBr : (decodeRv32imStrict word).base.isBranch = false)
    (hWe : (decodeRv32imStrict word).base.regWe = false) :
    (rv32imFullStep q word).1 =
      { pc := q.pc + 4#32
        regs := q.regs, mem := q.mem, mtvec := q.mtvec, mepc := q.mepc,
        mcause := q.mcause, mtval := q.mtval, trapped := false } := by
  have hpcMis : (q.pc.extractLsb' 0 2 != 0#2) = false := bne_extractLsb'_0_2_eq_false q.pc halign
  dsimp only [rv32imFullStep]
  rw [hIll, hEc, hEb, hLd, hSt, hJal, hJalr, hBr, hWe, hpcMis]
  simp only [Bool.false_and, Bool.or_false, Bool.and_false,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]

end LeanQbe.T.Rv32.OracleRv32im
