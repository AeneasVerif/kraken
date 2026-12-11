/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Rv32im.Isa
public import LeanQbe.T.Examples.Quartz.Rv32im.Cpu
public import LeanQbe.T.Examples.Quartz.Rv32im.Refinement

import LeanQbe.T.Rv32.Examples.SumArray32Spec
import LeanQbe.T.Rv32.Examples.CompiledBytes
import LeanQbe.T.Rv32.ByteSemBridge
import LeanQbe.T.Rv32.OracleRv32im
meta import Lean

/-!
# M4-Lite TCB-Free End-to-End RV32IM Hardware Theorems & Concrete Witnesses

Establishes compiler-free, Kraken-free end-to-end functional correctness (both safety and
termination) of the compiled `addMul32` and `sumArray32` RV32IM machine-code byte images running
directly on the live single-cycle Quartz RV32IM sequential hardware core (`rv32imFullCore`).

## Module-System TCB Firewall
- **Public imports** are strictly limited to the zero-import machine-code literals
  (`CompiledBytesLiteral`) and the standalone Quartz RV32IM hardware/ISA specification
  (`Quartz.Examples.Rv32iSpec`, `Quartz.Rv32im.{Isa,Cpu,Refinement}`).
- **Private imports** (`SumArray32Spec`, `CompiledBytes`, `ByteSemBridge`, `OracleRv32im`) are
  strictly proof-only: neither `Kraken.RISCV` nor the LeanQBE IR/compiler can appear in any public
  definition or theorem signature, enforced statically by Lean 4's module system and double-checked
  by a compile-time transitive-constant audit (`run_meta`) below.

## Main Public Exports (`<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`)
1. `rv32imFullCore_runs_addMul32_correct`: safety + termination for `addMul32(a, b, c) = a * b + c`.
2. `rv32imFullCore_runs_sumArray32_correct`: safety + termination for `sumArray32(arrPtr, len)`
   computing `xs.foldl (· + ·) 0#32` and preserving the input array in unified RAM.
3. `addMul32_nonvacuous` & `sumArray32_nonvacuous`: concrete live-core witness executions
   returning `42#32` (`6 * 7 + 0` and `[10, 20, 12]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples.Rv32imEndToEnd

open LeanQbe.T.Rv32.Examples
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Rv32im.Isa
open LeanQbe.T.Examples.Quartz.Rv32im.Cpu
open LeanQbe.T.Examples.Quartz.Rv32im.Refinement

/-! ## 1. Public Hardware-Only Definitions (ZERO `Kraken`, ZERO Compiler) -/

@[expose] public section

/-- Predicate asserting that the raw byte image `bs : ByteArray` resides intact at
`[base, base + bs.size)` in total 32-bit byte-addressed memory `mem : Mem32`. -/
def mem32HasBytes (mem : Mem32) (base : BitVec 32) (bs : ByteArray) : Prop :=
  ∀ (off : Nat) (h : off < bs.size),
    mem (base + BitVec.ofNat 32 off) = (bs[off]'h).toBitVec

/-- Predicate asserting that the list of 32-bit little-endian words `xs` resides contiguously at
`[base, base + 4 * xs.length)` in total 32-bit byte-addressed memory `mem : Mem32`. -/
def mem32HasWords32 (mem : Mem32) (base : BitVec 32) (xs : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < xs.length),
    readWord mem (base + BitVec.ofNat 32 (4 * i)) = xs[i]'hi

/-- RISC-V ILP32 callee-saved register indices `s0..s11` (`x8`, `x9`, `x18`–`x27`). -/
def calleeSavedRegs : List (BitVec 5) :=
  [8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

/-- Single-cycle closed-loop hardware step of the live Quartz RV32IM core `rv32imFullCore` coupled
to external byte-addressed memory `mem` (with `rst = false`), defined directly over
`rv32imFullCore.stepFn` matching `rv32imFullCore_step_equiv_spec`. -/
def fullCoreStep (st : rv32imFullStateTy.interp) (mem : Mem32) :
    rv32imFullStateTy.interp × Mem32 :=
  let s := fullStateToSpec st mem
  let instr := fetchInstr mem s.pc
  let d := decodeRv32imStrict instr
  let memRData := readWord mem (readReg s.regs d.base.rs1 + d.base.imm)
  let r := rv32imFullCore.stepFn st (mkFullIn instr memRData false)
  let outSpec := fullOutToSpec r.2
  let mem' := applyMemBusWrite mem outSpec
  (r.1, mem')

/-- Execute live `rv32imFullCore` coupled to external byte-addressed memory `mem` for `n` clock
cycles (`rst = false`), using pure structural recursion on `n`. -/
def fullCoreRunN : Nat → rv32imFullStateTy.interp → Mem32 → rv32imFullStateTy.interp × Mem32
  | 0, st, mem => (st, mem)
  | n + 1, st, mem =>
    let (st1, mem1) := fullCoreStep st mem
    fullCoreRunN n st1 mem1

/-- Load a `ByteArray` into total 32-bit byte memory `mem` starting at `base`. -/
def loadBytesMem32 (mem : Mem32) (base : BitVec 32) (bs : ByteArray) : Mem32 :=
  fun a =>
    let off := (a - base).toNat
    if h : off < bs.size then (bs[off]'h).toBitVec else mem a

/-- Load a list of 32-bit little-endian words into total 32-bit byte memory `mem` at `base`. -/
def loadWords32Mem32 (mem : Mem32) (base : BitVec 32) : List (BitVec 32) → Mem32
  | [] => mem
  | w :: ws => loadWords32Mem32 (writeWord mem base w) (base + 4#32) ws

end

/-! ## 2. Private Proof Infrastructure (Kraken / Compiler Bridge — Hidden from Public Interface) -/

section PrivateProofHelpers

open Std
open Std.ExtHashMap
open Kraken.RISCV
open Kraken.RISCV.Stack
open LeanQbe.T
open LeanQbe.T.Rv32
open LeanQbe.T.Rv32.OracleRv32im

/-- `fullCoreRunN` agrees identically with `OracleRv32im.rv32imFullCoreRunN`. -/
private theorem fullCoreRunN_eq_oracle :
    ∀ (n : Nat) (st : rv32imFullStateTy.interp) (mem : Mem32),
      fullCoreRunN n st mem = rv32imFullCoreRunN st mem n
  | 0, _, _ => rfl
  | n + 1, st, mem => by
    dsimp only [fullCoreRunN, rv32imFullCoreRunN, fullCoreStep, rv32imFullCoreStepWithMem]
    exact fullCoreRunN_eq_oracle n _ _

private theorem fullCoreStep_preserves_x0 {st : rv32imFullStateTy.interp} {mem : Mem32}
    (hx0 : (fullStateToSpec st mem).regs 0 = 0#32) :
    (fullStateToSpec (fullCoreStep st mem).1 (fullCoreStep st mem).2).regs 0 = 0#32 := by
  have h := (rv32imFullCore_step_equiv_spec st mem false).1
  change fullStateToSpec (fullCoreStep st mem).1 (fullCoreStep st mem).2 =
    (rv32imFullStepFetch (fullStateToSpec st mem)).1 at h
  rw [h]
  exact rv32imFullStep_preserves_wf hx0 _

private theorem fullCoreRunN_preserves_x0 :
    ∀ (n : Nat) {st : rv32imFullStateTy.interp} {mem : Mem32},
      (fullStateToSpec st mem).regs 0 = 0#32 →
      (fullStateToSpec (fullCoreRunN n st mem).1 (fullCoreRunN n st mem).2).regs 0 = 0#32
  | 0, _, _, hx0 => hx0
  | n + 1, _, _, hx0 => fullCoreRunN_preserves_x0 n (fullCoreStep_preserves_x0 hx0)

/-- Construct a `Kraken.RISCV.RegFile 32` matching a Quartz register array `Fin 32 → BitVec 32`. -/
private def regFileOfQuartz (regs : Fin 32 → BitVec 32) : RegFile 32 where
  X1  := regs 1;  X2  := regs 2;  X3  := regs 3;  X4  := regs 4
  X5  := regs 5;  X6  := regs 6;  X7  := regs 7;  X8  := regs 8
  X9  := regs 9;  X10 := regs 10; X11 := regs 11; X12 := regs 12
  X13 := regs 13; X14 := regs 14; X15 := regs 15; X16 := regs 16
  X17 := regs 17; X18 := regs 18; X19 := regs 19; X20 := regs 20
  X21 := regs 21; X22 := regs 22; X23 := regs 23; X24 := regs 24
  X25 := regs 25; X26 := regs 26; X27 := regs 27; X28 := regs 28
  X29 := regs 29; X30 := regs 30; X31 := regs 31

private theorem readReg_eq_regFileOfQuartz (regs : Fin 32 → BitVec 32) (r : Reg) :
    readReg regs r.toBitVec5 = (regFileOfQuartz regs).get r := by
  cases r <;> rfl

private theorem int64_zeroExtend_setWidth32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem int64_zeroExtend_lt32 (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat < 2 ^ 32 := by
  change (Int64.ofBitVec (x.zeroExtend 64)).toBitVec.toNat < 2 ^ 32
  simp only [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  exact hx

private theorem memEmb_empty : MemEmb (∅ : Mem 32) (∅ : Mem 64) := by
  intro a
  simp

private theorem memEmb_inj_left {m32 m32' : Mem 32} {m64 : Mem 64}
    (h1 : MemEmb m32 m64) (h2 : MemEmb m32' m64) : m32 = m32' := by
  apply ExtHashMap.ext_getElem?
  intro a
  have hlt : (a.zeroExtend 64).toNat < 2 ^ 32 := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    have ha : a.toNat < 2 ^ 32 := a.isLt
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64)]
    exact ha
  have hsw : (a.zeroExtend 64).setWidth 32 = a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    have ha : a.toNat < 2 ^ 32 := a.isLt
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt ha]
  have e1 := memEmb_get?_lt h1 hlt
  have e2 := memEmb_get?_lt h2 hlt
  rw [hsw] at e1 e2
  exact e1.symm.trans e2

private theorem memEmb_At (a : BitVec 32) (bs : List UInt8)
    (hbound : a.toNat + bs.length ≤ 2 ^ 32) :
    MemEmb (bs.At a) (bs.At (a.zeroExtend 64)) := by
  have ha64 : (a.zeroExtend 64).toNat = a.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    have ha : a.toNat < 2 ^ 32 := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hlen32 : bs.length ≤ 2 ^ 32 := by omega
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  intro k
  by_cases hk : k.toNat < 2 ^ 32
  · simp only [hk, ↓reduceIte]
    rw [get?_At bs (a.zeroExtend 64) k hlen64, get?_At bs a (k.setWidth 32) hlen32]
    have hk32 : (k.setWidth 32).toNat = k.toNat := by
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
    by_cases hak : a.toNat ≤ k.toNat
    · have h64 : (k - a.zeroExtend 64).toNat = k.toNat - a.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ha64]; exact hak)), ha64]
      have h32 : (k.setWidth 32 - a).toNat = k.toNat - a.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hk32]; exact hak)), hk32]
      rw [h64, h32]
    · have h64 : bs.length ≤ (k - a.zeroExtend 64).toNat := by
        rw [BitVec.toNat_sub, ha64]; omega
      have h32 : bs.length ≤ (k.setWidth 32 - a).toNat := by
        rw [BitVec.toNat_sub, hk32]; omega
      rw [List.getElem?_eq_none h64, List.getElem?_eq_none h32]
  · simp only [hk, ↓reduceIte]
    apply ExtHashMap.getElem?_eq_none
    intro hm
    rw [mem_At_iff] at hm
    rcases hm with ⟨i, hi, rfl⟩
    have hlt64 : (a.zeroExtend 64).toNat + i < 2 ^ 64 := by rw [ha64]; omega
    have hadd : (a.zeroExtend 64 + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha64,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64)]
    omega

/-- Read `n` contiguous bytes from total `Mem32` starting at `base`. -/
private def mem32ReadBytes (mem : Mem32) (base : BitVec 32) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (mem (base + BitVec.ofNat 32 i))

private theorem mem32ReadBytes_length (mem : Mem32) (base : BitVec 32) (n : Nat) :
    (mem32ReadBytes mem base n).length = n := by
  simp [mem32ReadBytes]

private theorem mem32ReadBytes_At_eq (mem : Mem32) (base : BitVec 32) (n : Nat)
    (hn : n ≤ 2 ^ 32) (a : BitVec 32) (b : UInt8)
    (h : ((mem32ReadBytes mem base n).At base)[a]? = some b) :
    mem a = b.toBitVec := by
  have hlen : (mem32ReadBytes mem base n).length ≤ 2 ^ 32 := by
    rw [mem32ReadBytes_length]; exact hn
  rw [get?_At _ base a hlen] at h
  by_cases hlt : (a - base).toNat < n
  · have hlt' : (a - base).toNat < (mem32ReadBytes mem base n).length := by
      rw [mem32ReadBytes_length]; exact hlt
    rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h
    subst h
    simp only [mem32ReadBytes, List.getElem_map, List.getElem_range, UInt8.toBitVec_ofBitVec]
    have hself : BitVec.ofNat 32 (a - base).toNat = a - base :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - base).isLt])
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
  · have hge : (mem32ReadBytes mem base n).length ≤ (a - base).toNat := by
      rw [mem32ReadBytes_length]; omega
    rw [List.getElem?_eq_none hge] at h
    cases h

private theorem add_ofNat32_toNat_of_lt {a : BitVec 32} {i : Nat}
    (h : a.toNat + i < 2 ^ 32) :
    (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
    Nat.mod_eq_of_lt h]

private theorem sub_ofNat32_toNat_of_le {sp : BitVec 32} {bound : Nat}
    (h : bound ≤ sp.toNat) :
    (sp - BitVec.ofNat 32 bound).toNat = sp.toNat - bound := by
  have hlt : bound < 2 ^ 32 := Nat.lt_of_le_of_lt h sp.isLt
  have hle : BitVec.ofNat 32 bound ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact h
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem disjoint_At_of_ranges {a b : BitVec 32} {bs1 bs2 : List UInt8}
    (ha : a.toNat + bs1.length ≤ 2 ^ 32)
    (hb : b.toNat + bs2.length ≤ 2 ^ 32)
    (hdisj : a.toNat + bs1.length ≤ b.toNat ∨ b.toNat + bs2.length ≤ a.toNat) :
    (bs1.At a).inter (bs2.At b) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hn := congrArg BitVec.toNat heq
  rw [add_ofNat32_toNat_of_lt (by omega), add_ofNat32_toNat_of_lt (by omega)] at hn
  omega

private theorem not_mem_At_of_ranges {a b : BitVec 32} {bs : List UInt8} {lenB off : Nat}
    (ha : a.toNat + bs.length ≤ 2 ^ 32)
    (hb : b.toNat + lenB ≤ 2 ^ 32)
    (hoff : off < lenB)
    (hdisj : a.toNat + bs.length ≤ b.toNat ∨ b.toNat + lenB ≤ a.toNat) :
    b + BitVec.ofNat 32 off ∉ bs.At a := by
  intro hm
  rw [mem_At_iff] at hm
  rcases hm with ⟨i, hi, heq⟩
  have hn := congrArg BitVec.toNat heq
  rw [add_ofNat32_toNat_of_lt (by omega), add_ofNat32_toNat_of_lt (by omega)] at hn
  omega

private theorem calleeSaved_eq_of_restored {img : ByteArray} {baseAddr : BitVec 32}
    {s0 sN : Rv32FullState} {k0 kN : Kraken.RISCV.MachineState 32}
    (hrel0 : Rv32imRel img baseAddr s0 k0)
    (hrelN : Rv32imRel img baseAddr sN kN)
    (hrest : Rv32Restored k0.data.regs kN.data.regs) :
    readReg sN.regs 2#5 = readReg s0.regs 2#5 ∧
    ∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg s0.regs r := by
  refine ⟨?_, ?_⟩
  · have hsp0 := hrel0.regsEq .sp
    have hspN := hrelN.regsEq .sp
    change readReg s0.regs 2#5 = k0.data.regs.get .sp at hsp0
    change readReg sN.regs 2#5 = kN.data.regs.get .sp at hspN
    rw [hspN, hsp0, hrest.1]
  · intro r hr
    have hmap : calleeSavedRegs = calleeSaved.map Reg.toBitVec5 := rfl
    rw [hmap, List.mem_map] at hr
    rcases hr with ⟨kr, hkr, rfl⟩
    rw [hrelN.regsEq kr, hrel0.regsEq kr, hrest.2 kr hkr]

/-! ### Little-Endian Word-Array Bridge (`mem32HasWords32 ↔ bytesOf (t := i32)`) -/

private theorem toBytes4_eq_extract (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [ UInt8.ofBitVec (v.extractLsb' 0 8),
        UInt8.ofBitVec (v.extractLsb' 8 8),
        UInt8.ofBitVec (v.extractLsb' 16 8),
        UInt8.ofBitVec (v.extractLsb' 24 8) ] := by
  let b0 : UInt8 := UInt8.ofBitVec (v.extractLsb' 0 8)
  let b1 : UInt8 := UInt8.ofBitVec (v.extractLsb' 8 8)
  let b2 : UInt8 := UInt8.ofBitVec (v.extractLsb' 16 8)
  let b3 : UInt8 := UInt8.ofBitVec (v.extractLsb' 24 8)
  have hof : UInt32.ofBytes [b0, b1, b2, b3] = UInt32.ofBitVec v := by
    apply congrArg UInt32.ofBitVec
    apply BitVec.eq_of_toNat_eq
    have hb0 : b0.toNat = v.toNat % 256 := by
      simp [b0, UInt8.toNat, BitVec.extractLsb'_toNat]
    have hb1 : b1.toNat = (v.toNat / 256) % 256 := by
      simp [b1, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb2 : b2.toNat = (v.toNat / 65536) % 256 := by
      simp [b2, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hb3 : b3.toNat = (v.toNat / 16777216) % 256 := by
      simp [b3, UInt8.toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hvlt : v.toNat < 2 ^ 32 := v.isLt
    have hsum : Int.ofBytes [b0, b1, b2, b3] = (v.toNat : Int) := by
      simp only [Int.ofBytes, List.foldr, Int.zero_mul, Int.zero_add, hb0, hb1, hb2, hb3]
      omega
    rw [hsum, BitVec.toNat_ofInt]
    have hmod : (v.toNat : Int) % ((2 ^ 32 : Nat) : Int) = (v.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
  have htb := UInt32.toBytes_ofBytes [b0, b1, b2, b3] (by simp)
  rw [hof] at htb
  simpa [UInt32.toBytes, List.take] using htb

private theorem readWord_eq_iff_bytes (mem : Mem32) (addr v : BitVec 32) :
    readWord mem addr = v ↔
      mem addr = v.extractLsb' 0 8 ∧
      mem (addr + 1#32) = v.extractLsb' 8 8 ∧
      mem (addr + 2#32) = v.extractLsb' 16 8 ∧
      mem (addr + 3#32) = v.extractLsb' 24 8 := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [readWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
        hi, decide_true, Bool.true_and, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [readWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
        Bool.true_and, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [readWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
        Bool.true_and, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
        show 16 + i - 8 - 8 = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [readWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
        Bool.true_and, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
        show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega, ↓reduceIte]
  · rintro ⟨h0, h1, h2, h3⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [readWord, h0, h1, h2, h3, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp [h8, hi]
    · by_cases h16 : i < 16
      · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, hi]
      · by_cases h24 : i < 24
        · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
            show 16 + (i - 8 - 8) = i by omega, hi]
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega, hi]

private theorem readWord_iff_At_toBytes4 (mem : Mem32) (addr v : BitVec 32) :
    readWord mem addr = v ↔
      ∀ (a : BitVec 32) (b : UInt8), ((Int.toBytes 4 v.toInt).At addr)[a]? = some b →
        mem a = b.toBitVec := by
  rw [readWord_eq_iff_bytes, toBytes4_eq_extract]
  let bs : List UInt8 :=
    [ UInt8.ofBitVec (v.extractLsb' 0 8),
      UInt8.ofBitVec (v.extractLsb' 8 8),
      UInt8.ofBitVec (v.extractLsb' 16 8),
      UInt8.ofBitVec (v.extractLsb' 24 8) ]
  have hlen : bs.length ≤ 2 ^ 32 := by simp [bs]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ a b hab
    rw [get?_At bs addr a hlen] at hab
    have hself : BitVec.ofNat 32 (a - addr).toNat = a - addr :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a - addr).isLt])
    have ha : a = addr + BitVec.ofNat 32 (a - addr).toNat := by
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    match hidx : (a - addr).toNat with
    | 0 =>
      rw [hidx] at hab ha
      simp only [bs, List.getElem?_cons_zero, Option.some.injEq] at hab
      subst hab; simp only [BitVec.add_zero] at ha; rw [ha]; exact h0
    | 1 =>
      rw [hidx] at hab ha
      simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hab
      subst hab; rw [ha]; exact h1
    | 2 =>
      rw [hidx] at hab ha
      simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hab
      subst hab; rw [ha]; exact h2
    | 3 =>
      rw [hidx] at hab ha
      simp only [bs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hab
      subst hab; rw [ha]; exact h3
    | n + 4 =>
      rw [hidx] at hab
      simp [bs] at hab
  · intro hall
    have hget (j : Nat) (hj : j < 4) :
        mem (addr + BitVec.ofNat 32 j) = (bs[j]'(by simpa [bs] using hj)).toBitVec := by
      apply hall
      have hg := get?_At_idx bs addr j (by omega) hlen
      rw [ExtHashMap.get?_eq_getElem?] at hg
      rw [hg, List.getElem?_eq_getElem (by simpa [bs] using hj)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [bs, BitVec.add_zero] using hget 0 (by omega)
    · simpa [bs] using hget 1 (by omega)
    · simpa [bs] using hget 2 (by omega)
    · simpa [bs] using hget 3 (by omega)

private theorem mem32HasWords32_iff_bytesOf (mem : Mem32) :
    ∀ (xs : List (BitVec 32)) (arrPtr : BitVec 32),
      4 * xs.length ≤ 2 ^ 32 →
      (mem32HasWords32 mem arrPtr xs ↔
        ∀ (a : BitVec 32) (b : UInt8),
          ((bytesOf (t := i32) xs).At arrPtr)[a]? = some b → mem a = b.toBitVec)
  | [], arrPtr, _ => by
    constructor
    · intro _ a b hab
      have hnot : a ∉ ([] : List UInt8).At arrPtr := by
        rw [mem_At_iff]; rintro ⟨_, hi, _⟩; cases hi
      change (([] : List UInt8).At arrPtr)[a]? = some b at hab
      rw [ExtHashMap.getElem?_eq_none hnot] at hab
      cases hab
    · intro _ i hi; cases hi
  | x :: xs, arrPtr, hlen => by
    have hxsLen : 4 * xs.length ≤ 2 ^ 32 := by simp at hlen; omega
    have hcellBytes : Int.toBytes i32.bytes ((toBits i32 x).setWidth (8 * i32.bytes)).toInt =
        Int.toBytes 4 x.toInt := by
      rfl
    have hbo : bytesOf (t := i32) (x :: xs) = Int.toBytes 4 x.toInt ++ bytesOf (t := i32) xs := by
      simp only [bytesOf, List.flatMap_cons, hcellBytes]
    have hlenApp : (Int.toBytes 4 x.toInt).length + (bytesOf (t := i32) xs).length ≤ 2 ^ 32 := by
      rw [Int.toBytes_length, bytesOf_length]
      have hb : i32.bytes = 4 := rfl
      rw [hb]
      simp only [List.length_cons] at hlen
      omega
    have hatApp := List.At_append (Int.toBytes 4 x.toInt) (bytesOf (t := i32) xs) arrPtr hlenApp
    have hdisj :=
      List.disjoint_At_append (Int.toBytes 4 x.toInt) (bytesOf (t := i32) xs) arrPtr hlenApp
    rw [Int.toBytes_length] at hatApp hdisj
    have hconsWords :
        mem32HasWords32 mem arrPtr (x :: xs) ↔
          readWord mem arrPtr = x ∧ mem32HasWords32 mem (arrPtr + 4#32) xs := by
      constructor
      · intro h
        refine ⟨by simpa [BitVec.add_zero] using h 0 (Nat.zero_lt_succ _), fun i hi => ?_⟩
        have h' := h (i + 1) (Nat.succ_lt_succ hi)
        have haddr : arrPtr + BitVec.ofNat 32 (4 * (i + 1)) =
            (arrPtr + 4#32) + BitVec.ofNat 32 (4 * i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2; omega
        simpa [haddr] using h'
      · rintro ⟨hx, hxs⟩ i hi
        cases i with
        | zero => simpa [BitVec.add_zero] using hx
        | succ i' =>
          have haddr : arrPtr + BitVec.ofNat 32 (4 * (i' + 1)) =
              (arrPtr + 4#32) + BitVec.ofNat 32 (4 * i') := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 2; omega
          simpa [haddr] using hxs i' (Nat.lt_of_succ_lt_succ hi)
    rw [hconsWords, readWord_iff_At_toBytes4,
      mem32HasWords32_iff_bytesOf mem xs (arrPtr + 4#32) hxsLen, hbo, hatApp]
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hab
      cases hm2 : ((bytesOf (t := i32) xs).At (arrPtr + 4#32))[a]? with
      | some b2 =>
        rw [hm2, Option.some_or, Option.some.injEq] at hab
        subst hab
        exact h2 a b2 hm2
      | none =>
        rw [hm2, Option.none_or] at hab
        exact h1 a b hab
    · intro hall
      refine ⟨fun a b hm1 => ?_, fun a b hm2 => ?_⟩
      · apply hall a b
        have hnot2 : a ∉ (bytesOf (t := i32) xs).At (arrPtr + 4#32) := by
          intro hmem2
          have hmem1 : a ∈ (Int.toBytes 4 x.toInt).At arrPtr :=
            ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm1])
          have hmt := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj a
          exact hmt (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem1, hmem2⟩)
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
          ExtHashMap.getElem?_eq_none hnot2, Option.none_or]
        exact hm1
      · apply hall a b
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hm2, Option.some_or]

private theorem loadBytesMem32_hasBytes (mem : Mem32) (base : BitVec 32) (bs : ByteArray)
    (hsz : bs.size ≤ 2 ^ 32) :
    mem32HasBytes (loadBytesMem32 mem base bs) base bs := by
  intro off hoff
  unfold loadBytesMem32
  have hsub : ((base + BitVec.ofNat 32 off) - base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hoff hsz)]
  simp only [hsub, hoff, ↓reduceDIte]

private theorem loadBytesMem32_eq_of_ge (mem : Mem32) (base : BitVec 32) (bs : ByteArray)
    (a : BitVec 32) (h : bs.size ≤ (a - base).toNat) :
    loadBytesMem32 mem base bs a = mem a := by
  unfold loadBytesMem32
  have hnot : ¬ (a - base).toNat < bs.size := by omega
  simp only [hnot, ↓reduceDIte]

end PrivateProofHelpers

/-! ## 3. Main TCB-Free End-to-End Theorems (`addMul32` & `sumArray32`) -/

public section

/-- **M4-Lite TCB-Free End-to-End Correctness Theorem — `addMul32` (`<= std3`):**
For ANY 4-byte-aligned code placement `baseAddr`, return address `ra` outside the image,
16-byte-aligned stack pointer `sp0` with `addMul32StackBound` bytes disjoint from the image,
arbitrary 32-bit inputs `a b c`, and ANY initial live Quartz `rv32imFullCore` hardware state
`(st₀, mem₀)` with `addMul32Bytes` mapped at `baseAddr` and standard ILP32 entry registers:
- **(Safety)** For ANY `n : Nat` whose first hit of `pc = ra` occurs at cycle `n`,
  `(stN, memN) := fullCoreRunN n st₀ mem₀` has `trapped = false`, `x0 = 0`,
  **`a0 = a * b + c`**, `sp = sp0`, callee-saved `s0..s11` preserved, and code image intact.
- **(Termination)** There EXISTS `n : Nat` reaching `pc = ra` for the first time at cycle `n`,
  with `trapped = false`, `x0 = 0`, **`a0 = a * b + c`**, `sp = sp0`, callee-saved `s0..s11`
  preserved, and code image intact. -/
theorem rv32imFullCore_runs_addMul32_correct
    (baseAddr ra sp0 a b c : BitVec 32)
    (st₀ : rv32imFullStateTy.interp) (mem₀ : Mem32)
    (hbaseAlign : baseAddr.toNat % 4 = 0)
    (hbaseFit : baseAddr.toNat + addMul32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < baseAddr.toNat ∨ baseAddr.toNat + addMul32Bytes.size ≤ ra.toNat)
    (hsp16 : sp0.toNat % 16 = 0)
    (hspBound : addMul32StackBound ≤ sp0.toNat)
    (hStackDisjCode : sp0.toNat ≤ baseAddr.toNat ∨
      baseAddr.toNat + addMul32Bytes.size ≤ sp0.toNat - addMul32StackBound)
    (hCode : mem32HasBytes mem₀ baseAddr addMul32Bytes)
    (hNotTrapped : (fullStateToSpec st₀ mem₀).trapped = false)
    (hPc : (fullStateToSpec st₀ mem₀).pc = baseAddr + BitVec.ofNat 32 addMul32EntryOff)
    (hX0 : (fullStateToSpec st₀ mem₀).regs 0 = 0#32)
    (hRa : readReg (fullStateToSpec st₀ mem₀).regs 1#5 = ra)
    (hSp : readReg (fullStateToSpec st₀ mem₀).regs 2#5 = sp0)
    (hA0 : readReg (fullStateToSpec st₀ mem₀).regs 10#5 = a)
    (hA1 : readReg (fullStateToSpec st₀ mem₀).regs 11#5 = b)
    (hA2 : readReg (fullStateToSpec st₀ mem₀).regs 12#5 = c) :
    (∀ n : Nat,
      (∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1 (fullCoreRunN t st₀ mem₀).2).pc ≠ ra) →
      (fullStateToSpec (fullCoreRunN n st₀ mem₀).1 (fullCoreRunN n st₀ mem₀).2).pc = ra →
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = a * b + c ∧
      readReg sN.regs 2#5 = sp0 ∧
      (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg (fullStateToSpec st₀ mem₀).regs r) ∧
      mem32HasBytes memN baseAddr addMul32Bytes) ∧
    (∃ n : Nat,
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.pc = ra ∧
      (∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1 (fullCoreRunN t st₀ mem₀).2).pc ≠ ra) ∧
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = a * b + c ∧
      readReg sN.regs 2#5 = sp0 ∧
      (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg (fullStateToSpec st₀ mem₀).regs r) ∧
      mem32HasBytes memN baseAddr addMul32Bytes) := by
  let s₀ := fullStateToSpec st₀ mem₀
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 addMul32StackBound
  let stackBs : List UInt8 := mem32ReadBytes mem₀ stackBase addMul32StackBound
  let kdmem : _root_.Mem 32 := stackBs.At stackBase
  let kregs : Kraken.RISCV.RegFile 32 := regFileOfQuartz s₀.regs
  let kdata : Kraken.RISCV.MachineData 32 := { regs := kregs, dmem := kdmem }
  let kpc0 : Int64 := Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 addMul32EntryOff).zeroExtend 64)
  let k0 : Kraken.RISCV.MachineState 32 := ⟨kdata, kpc0⟩
  have hStackBaseNat : stackBase.toNat = sp0.toNat - addMul32StackBound :=
    sub_ofNat32_toNat_of_le hspBound
  have hStackLen : stackBs.length = addMul32StackBound :=
    mem32ReadBytes_length mem₀ stackBase addMul32StackBound
  have hStackFit : stackBase.toNat + stackBs.length ≤ 2 ^ 32 := by
    have hspLt : sp0.toNat < 2 ^ 32 := sp0.isLt
    omega
  have hrel0 : OracleRv32im.Rv32imRel addMul32Bytes baseAddr s₀ k0 :=
    { notTrapped := hNotTrapped
      pcEq := by rw [hPc, int64_zeroExtend_setWidth32]
      pcBound := int64_zeroExtend_lt32 _
      regsEq := readReg_eq_regFileOfQuartz s₀.regs
      dmemEq := fun addr b hb =>
        mem32ReadBytes_At_eq mem₀ stackBase addMul32StackBound
          (by have := sp0.isLt; omega) addr b hb
      codeEq := hCode
      dmemDisjointCode := fun off hoff => by
        apply Std.ExtHashMap.getElem?_eq_none
        exact not_mem_At_of_ranges hStackFit (Nat.le_of_lt hbaseFit) hoff
          (by rw [hStackBaseNat, hStackLen]; omega) }
  have hkmem : kdata.dmem =⋆ Eq (∅ : _root_.Mem 32) ⋆
      Kraken.RISCV.Stack.Reserve addMul32StackBound (kdata.regs.get .sp) ⋆ Std.ExtHashMap.emp := by
    have hspK : kdata.regs.get .sp = sp0 := (readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp
    have heqEmp : (Eq (∅ : _root_.Mem 32)) = Std.ExtHashMap.emp :=
      funext fun m => propext ⟨fun h => LeanQbe.T.emp_iff.mpr h.symm,
        fun h => (LeanQbe.T.emp_iff.mp h).symm⟩
    rw [hspK, Std.ExtHashMap.sep_emp, heqEmp, Std.ExtHashMap.emp_sep]
    exact ⟨stackBs, hStackLen, rfl⟩
  have hkargs : LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i32, LeanQbe.T.i32, LeanQbe.T.i32])
      kdata.regs (a, b, c, ()) := by
    refine ⟨?_, ?_, ?_, trivial⟩
    · exact (readReg_eq_regFileOfQuartz s₀.regs .a0).symm.trans hA0
    · exact (readReg_eq_regFileOfQuartz s₀.regs .a1).symm.trans hA1
    · exact (readReg_eq_regFileOfQuartz s₀.regs .a2).symm.trans hA2
  have hkra : kdata.regs.get .ra = ra :=
    (readReg_eq_regFileOfQuartz s₀.regs .ra).symm.trans hRa
  have hksp16 : (kdata.regs.get .sp).toNat % 16 = 0 := by
    rw [(readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp]; exact hsp16
  have hkspBound : addMul32StackBound ≤ (kdata.regs.get .sp).toNat := by
    rw [(readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp]; exact hspBound
  have hboundEq :
      addMul32StackBound =
        LeanQbe.T.Rv32.fnStackBound addMul32Mod
          ⟨addMul32Fn.name, addMul32Fn.as, addMul32Fn.rs, addMul32Flat⟩ :=
    LeanQbe.T.Rv32.fnStackBound_eq_of_lookup addMul32_checkMod List.mem_cons_self
      (by rw [addMul32_stackBound]; rfl)
  let Q : LeanQbe.T.Post [LeanQbe.T.i32] := fun (res, ()) m' => res = a * b + c ∧ m' = ∅
  have hev :=
    LeanQbe.T.Rv32.compileRv32_byteSem_sound_single_phoas_of_check
      (Γ := emptyEnv) (fn := addMul32Fn) (tf := addMul32Flat)
      (prog := addMul32Prog) (img := addMul32Bytes) (entries := addMul32Entries)
      (entryOff := addMul32EntryOff) (bound := addMul32StackBound)
      (baseAddr := baseAddr) (ra := ra)
      (args := (a, b, c, ())) (m32 := ∅) (m64 := ∅) (Q := Q)
      (s := kdata) (R := Std.ExtHashMap.emp)
      addMul32Fn_wf addMul32_toTFlat addMul32_checkMod rfl
      addMul32_compile_ok addMul32_checkImage addMul32_entryOff hboundEq
      hbaseAlign hbaseFit hraAlign hraOut memEmb_empty
      (addMul32_wp a b c ∅ Q _ ⟨rfl, rfl⟩)
      hkargs hkra hksp16 hkspBound hkmem
  have hout :
      ¬ Kraken.RISCV.pcInImage baseAddr addMul32Bytes.size (Int64.ofBitVec (ra.zeroExtend 64)) :=
    LeanQbe.T.Rv32.RaOutside32.not_pcInImage hraOut
  have hnf : OracleRv32im.NoFenceI addMul32Bytes baseAddr := addMul32_NoFenceI baseAddr hbaseAlign
  have extractPost :
      ∀ (n : Nat) (kN : Kraken.RISCV.MachineState 32),
        (∃ rets m32' m64',
          LeanQbe.T.Rv32.MemEmb m32' m64' ∧ Q rets m64' ∧
          LeanQbe.T.Rv32.Rv32RetsIn kN.data.regs rets ∧
          LeanQbe.T.Rv32.Rv32Restored kdata.regs kN.data.regs ∧
          (kN.data.dmem =⋆ Eq m32' ⋆
            Kraken.RISCV.Stack.Reserve addMul32StackBound (kdata.regs.get .sp) ⋆
            Std.ExtHashMap.emp)) →
        OracleRv32im.Rv32imRel addMul32Bytes baseAddr
          (fullStateToSpec (fullCoreRunN n st₀ mem₀).1 (fullCoreRunN n st₀ mem₀).2) kN →
        let (stN, memN) := fullCoreRunN n st₀ mem₀
        let sN := fullStateToSpec stN memN
        sN.trapped = false ∧
        sN.regs 0 = 0#32 ∧
        readReg sN.regs 10#5 = a * b + c ∧
        readReg sN.regs 2#5 = sp0 ∧
        (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg s₀.regs r) ∧
        mem32HasBytes memN baseAddr addMul32Bytes := by
    intro n kN hPN hrelN
    rcases hPN with ⟨⟨res, ⟨⟩⟩, _, _, _, ⟨hres, _⟩, ⟨ha0K, _⟩, hrest, _⟩
    have ⟨hspEq, hcsEq⟩ := calleeSaved_eq_of_restored hrel0 hrelN hrest
    have ha0Eq : readReg (fullStateToSpec (fullCoreRunN n st₀ mem₀).1
        (fullCoreRunN n st₀ mem₀).2).regs 10#5 = a * b + c := by
      have hr := hrelN.regsEq .a0
      change readReg _ 10#5 = kN.data.regs.get .a0 at hr
      rw [hr, ha0K, hres]
    exact ⟨hrelN.notTrapped, fullCoreRunN_preserves_x0 n hX0, ha0Eq, hspEq.trans hSp, hcsEq,
      hrelN.codeEq⟩
  constructor
  · intro n hbef hat
    have hbefO : ∀ t < n, (fullStateToSpec (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ t).1
        (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ t).2).pc ≠ ra := by
      intro t ht; rw [← fullCoreRunN_eq_oracle]; exact hbef t ht
    have hatO : (fullStateToSpec (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ n).1
        (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ n).2).pc = ra := by
      rw [← fullCoreRunN_eq_oracle]; exact hat
    obtain ⟨kN, hPN, hrelN⟩ :=
      OracleRv32im.rv32imFullCore_sound_of_kraken_eventually
        addMul32Bytes baseAddr ra _ hout hnf st₀ mem₀ k0 hrel0 hev n hbefO hatO
    rw [← fullCoreRunN_eq_oracle] at hrelN
    exact extractPost n kN hPN hrelN
  · obtain ⟨n, hatO, hbefO, kN, hPN, hrelN⟩ :=
      OracleRv32im.rv32imFullCore_terminates_of_kraken_eventually
        addMul32Bytes baseAddr ra _ hout hnf st₀ mem₀ k0 hrel0 hev
    rw [← fullCoreRunN_eq_oracle] at hatO hrelN
    have hbef : ∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1
        (fullCoreRunN t st₀ mem₀).2).pc ≠ ra := by
      intro t ht; rw [fullCoreRunN_eq_oracle]; exact hbefO t ht
    obtain ⟨htr, hx0N, ha0N, hspN, hcsN, hcodeN⟩ := extractPost n kN hPN hrelN
    exact ⟨n, hatO, hbef, htr, hx0N, ha0N, hspN, hcsN, hcodeN⟩

/-- **M4-Lite TCB-Free End-to-End Correctness Theorem — `sumArray32` (`<= std3`):**
For ANY 4-byte-aligned code placement `baseAddr`, return address `ra` outside the image,
16-byte-aligned stack pointer `sp0` with `sumArray32StackBound` bytes disjoint from the image,
ANY list `xs : List (BitVec 32)` mapped at `arrPtr` disjoint from code and stack, and ANY initial
live Quartz `rv32imFullCore` hardware state `(st₀, mem₀)` with `sumArray32Bytes` at `baseAddr`,
`xs` at `arrPtr`, and standard ILP32 entry registers (`a0 = arrPtr`, `a1 = xs.length`):
- **(Safety)** For ANY `n : Nat` whose first hit of `pc = ra` occurs at cycle `n`,
  `(stN, memN) := fullCoreRunN n st₀ mem₀` has `trapped = false`, `x0 = 0`,
  **`a0 = xs.foldl (· + ·) 0#32`**, **`mem32HasWords32 memN arrPtr xs`**, `sp = sp0`,
  callee-saved `s0..s11` preserved, and code image intact.
- **(Termination)** There EXISTS `n : Nat` reaching `pc = ra` for the first time at cycle `n`,
  with `trapped = false`, `x0 = 0`, **`a0 = xs.foldl (· + ·) 0#32`**,
  **`mem32HasWords32 memN arrPtr xs`**, `sp = sp0`, callee-saved `s0..s11` preserved, and code
  image intact. -/
theorem rv32imFullCore_runs_sumArray32_correct
    (baseAddr ra sp0 arrPtr : BitVec 32) (xs : List (BitVec 32))
    (st₀ : rv32imFullStateTy.interp) (mem₀ : Mem32)
    (hbaseAlign : baseAddr.toNat % 4 = 0)
    (hbaseFit : baseAddr.toNat + sumArray32Bytes.size < 2 ^ 32)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < baseAddr.toNat ∨ baseAddr.toNat + sumArray32Bytes.size ≤ ra.toNat)
    (hsp16 : sp0.toNat % 16 = 0)
    (hspBound : sumArray32StackBound ≤ sp0.toNat)
    (hStackDisjCode : sp0.toNat ≤ baseAddr.toNat ∨
      baseAddr.toNat + sumArray32Bytes.size ≤ sp0.toNat - sumArray32StackBound)
    (hArrBound : arrPtr.toNat + 4 * xs.length < 2 ^ 32)
    (hArrDisjCode : arrPtr.toNat + 4 * xs.length ≤ baseAddr.toNat ∨
      baseAddr.toNat + sumArray32Bytes.size ≤ arrPtr.toNat)
    (hArrDisjStack : arrPtr.toNat + 4 * xs.length ≤ sp0.toNat - sumArray32StackBound ∨
      sp0.toNat ≤ arrPtr.toNat)
    (hCode : mem32HasBytes mem₀ baseAddr sumArray32Bytes)
    (hArr : mem32HasWords32 mem₀ arrPtr xs)
    (hNotTrapped : (fullStateToSpec st₀ mem₀).trapped = false)
    (hPc : (fullStateToSpec st₀ mem₀).pc = baseAddr + BitVec.ofNat 32 sumArray32EntryOff)
    (hX0 : (fullStateToSpec st₀ mem₀).regs 0 = 0#32)
    (hRa : readReg (fullStateToSpec st₀ mem₀).regs 1#5 = ra)
    (hSp : readReg (fullStateToSpec st₀ mem₀).regs 2#5 = sp0)
    (hA0 : readReg (fullStateToSpec st₀ mem₀).regs 10#5 = arrPtr)
    (hA1 : readReg (fullStateToSpec st₀ mem₀).regs 11#5 = BitVec.ofNat 32 xs.length) :
    (∀ n : Nat,
      (∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1 (fullCoreRunN t st₀ mem₀).2).pc ≠ ra) →
      (fullStateToSpec (fullCoreRunN n st₀ mem₀).1 (fullCoreRunN n st₀ mem₀).2).pc = ra →
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = xs.foldl (· + ·) 0#32 ∧
      mem32HasWords32 memN arrPtr xs ∧
      readReg sN.regs 2#5 = sp0 ∧
      (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg (fullStateToSpec st₀ mem₀).regs r) ∧
      mem32HasBytes memN baseAddr sumArray32Bytes) ∧
    (∃ n : Nat,
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.pc = ra ∧
      (∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1 (fullCoreRunN t st₀ mem₀).2).pc ≠ ra) ∧
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = xs.foldl (· + ·) 0#32 ∧
      mem32HasWords32 memN arrPtr xs ∧
      readReg sN.regs 2#5 = sp0 ∧
      (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg (fullStateToSpec st₀ mem₀).regs r) ∧
      mem32HasBytes memN baseAddr sumArray32Bytes) := by
  let s₀ := fullStateToSpec st₀ mem₀
  let arrBs : List UInt8 := LeanQbe.T.bytesOf (t := LeanQbe.T.i32) xs
  let m32 : _root_.Mem 32 := arrBs.At arrPtr
  let m64 : _root_.Mem 64 := arrBs.At (arrPtr.zeroExtend 64)
  let stackBase : BitVec 32 := sp0 - BitVec.ofNat 32 sumArray32StackBound
  let stackBs : List UInt8 := mem32ReadBytes mem₀ stackBase sumArray32StackBound
  let stackMem : _root_.Mem 32 := stackBs.At stackBase
  let kdmem : _root_.Mem 32 := m32.union stackMem
  let kregs : Kraken.RISCV.RegFile 32 := regFileOfQuartz s₀.regs
  let kdata : Kraken.RISCV.MachineData 32 := { regs := kregs, dmem := kdmem }
  let kpc0 : Int64 := Int64.ofBitVec ((baseAddr + BitVec.ofNat 32 sumArray32EntryOff).zeroExtend 64)
  let k0 : Kraken.RISCV.MachineState 32 := ⟨kdata, kpc0⟩
  have hArrBsLen : arrBs.length = 4 * xs.length := by
    have hb : LeanQbe.T.i32.bytes = 4 := rfl
    simpa [arrBs, hb] using LeanQbe.T.bytesOf_length (t := LeanQbe.T.i32) xs
  have hStackBaseNat : stackBase.toNat = sp0.toNat - sumArray32StackBound :=
    sub_ofNat32_toNat_of_le hspBound
  have hStackLen : stackBs.length = sumArray32StackBound :=
    mem32ReadBytes_length mem₀ stackBase sumArray32StackBound
  have hArrFit : arrPtr.toNat + arrBs.length ≤ 2 ^ 32 := by omega
  have hStackFit : stackBase.toNat + stackBs.length ≤ 2 ^ 32 := by
    have hspLt : sp0.toNat < 2 ^ 32 := sp0.isLt
    omega
  have hm32DisjStack : m32.inter stackMem = ∅ :=
    disjoint_At_of_ranges hArrFit hStackFit (by rw [hArrBsLen, hStackBaseNat, hStackLen]; omega)
  have hm32Mem0 : ∀ (a : BitVec 32) (b : UInt8), m32[a]? = some b → mem₀ a = b.toBitVec :=
    (mem32HasWords32_iff_bytesOf mem₀ xs arrPtr (by omega)).mp hArr
  have hrel0 : OracleRv32im.Rv32imRel sumArray32Bytes baseAddr s₀ k0 :=
    { notTrapped := hNotTrapped
      pcEq := by rw [hPc, int64_zeroExtend_setWidth32]
      pcBound := int64_zeroExtend_lt32 _
      regsEq := readReg_eq_regFileOfQuartz s₀.regs
      dmemEq := fun addr b hb => by
        change (m32.union stackMem)[addr]? = some b at hb
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union] at hb
        cases h2 : stackMem[addr]? with
        | some b2 =>
          rw [h2, Option.some_or, Option.some.injEq] at hb
          subst hb
          exact mem32ReadBytes_At_eq mem₀ stackBase sumArray32StackBound
            (by have := sp0.isLt; omega) addr b2 h2
        | none =>
          rw [h2, Option.none_or] at hb
          exact hm32Mem0 addr b hb
      codeEq := hCode
      dmemDisjointCode := fun off hoff => by
        change (m32.union stackMem)[baseAddr + BitVec.ofNat 32 off]? = none
        have hnot1 : baseAddr + BitVec.ofNat 32 off ∉ m32 :=
          not_mem_At_of_ranges hArrFit (Nat.le_of_lt hbaseFit) hoff (by rw [hArrBsLen]; omega)
        have hnot2 : baseAddr + BitVec.ofNat 32 off ∉ stackMem :=
          not_mem_At_of_ranges hStackFit (Nat.le_of_lt hbaseFit) hoff
            (by rw [hStackBaseNat, hStackLen]; omega)
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnot1, Std.ExtHashMap.getElem?_eq_none hnot2]
        rfl }
  have hemb0 : LeanQbe.T.Rv32.MemEmb m32 m64 := memEmb_At arrPtr arrBs hArrFit
  have hm64Arr : m64 =⋆ LeanQbe.T.array (t := LeanQbe.T.i32) (arrPtr.zeroExtend 64) xs ⋆
      Std.ExtHashMap.emp := by
    rw [Std.ExtHashMap.sep_emp]
    exact LeanQbe.T.array_bytes (t := LeanQbe.T.i32) (arrPtr.zeroExtend 64) xs (by
      show 4 * xs.length ≤ 2 ^ 64; omega)
  have hkmem : kdata.dmem =⋆ Eq m32 ⋆
      Kraken.RISCV.Stack.Reserve sumArray32StackBound (kdata.regs.get .sp) ⋆
      Std.ExtHashMap.emp := by
    have hspK : kdata.regs.get .sp = sp0 := (readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp
    rw [hspK, Std.ExtHashMap.sep_emp]
    exact LeanQbe.T.sep_iff.mpr ⟨m32, stackMem, rfl, hm32DisjStack, rfl, ⟨stackBs, hStackLen, rfl⟩⟩
  have hkargs : LeanQbe.T.Rv32.Rv32ArgsIn (as := [LeanQbe.T.i32, LeanQbe.T.i32])
      kdata.regs (arrPtr, BitVec.ofNat 32 xs.length, ()) := by
    refine ⟨?_, ?_, trivial⟩
    · exact (readReg_eq_regFileOfQuartz s₀.regs .a0).symm.trans hA0
    · exact (readReg_eq_regFileOfQuartz s₀.regs .a1).symm.trans hA1
  have hkra : kdata.regs.get .ra = ra :=
    (readReg_eq_regFileOfQuartz s₀.regs .ra).symm.trans hRa
  have hksp16 : (kdata.regs.get .sp).toNat % 16 = 0 := by
    rw [(readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp]; exact hsp16
  have hkspBound : sumArray32StackBound ≤ (kdata.regs.get .sp).toNat := by
    rw [(readReg_eq_regFileOfQuartz s₀.regs .sp).symm.trans hSp]; exact hspBound
  have hboundEq :
      sumArray32StackBound =
        LeanQbe.T.Rv32.fnStackBound sumArray32Mod
          ⟨sumArray32Fn.name, sumArray32Fn.as, sumArray32Fn.rs, sumArray32Flat⟩ :=
    LeanQbe.T.Rv32.fnStackBound_eq_of_lookup sumArray32_checkMod List.mem_cons_self
      (by rw [sumArray32_stackBound]; rfl)
  let Q : LeanQbe.T.Post [LeanQbe.T.i32] :=
    fun (res, ()) m' => res = xs.foldl (· + ·) 0#32 ∧ m' = m64
  have hev :=
    LeanQbe.T.Rv32.compileRv32_byteSem_sound_single_phoas_of_check
      (Γ := emptyEnv) (fn := sumArray32Fn) (tf := sumArray32Flat)
      (prog := sumArray32Prog) (img := sumArray32Bytes) (entries := sumArray32Entries)
      (entryOff := sumArray32EntryOff) (bound := sumArray32StackBound)
      (baseAddr := baseAddr) (ra := ra)
      (args := (arrPtr, BitVec.ofNat 32 xs.length, ()))
      (m32 := m32) (m64 := m64) (Q := Q)
      (s := kdata) (R := Std.ExtHashMap.emp)
      sumArray32Fn_wf sumArray32_toTFlat sumArray32_checkMod rfl
      sumArray32_compile_ok sumArray32_checkImage sumArray32_entryOff hboundEq
      hbaseAlign hbaseFit hraAlign hraOut hemb0
      (sumArray32_wp arrPtr xs hArrBound m64 Std.ExtHashMap.emp _ hm64Arr)
      hkargs hkra hksp16 hkspBound hkmem
  have hout :
      ¬ Kraken.RISCV.pcInImage baseAddr sumArray32Bytes.size (Int64.ofBitVec (ra.zeroExtend 64)) :=
    LeanQbe.T.Rv32.RaOutside32.not_pcInImage hraOut
  have hnf : OracleRv32im.NoFenceI sumArray32Bytes baseAddr :=
    sumArray32_NoFenceI baseAddr hbaseAlign
  have extractPost :
      ∀ (n : Nat) (kN : Kraken.RISCV.MachineState 32),
        (∃ rets m32' m64',
          LeanQbe.T.Rv32.MemEmb m32' m64' ∧ Q rets m64' ∧
          LeanQbe.T.Rv32.Rv32RetsIn kN.data.regs rets ∧
          LeanQbe.T.Rv32.Rv32Restored kdata.regs kN.data.regs ∧
          (kN.data.dmem =⋆ Eq m32' ⋆
            Kraken.RISCV.Stack.Reserve sumArray32StackBound (kdata.regs.get .sp) ⋆
            Std.ExtHashMap.emp)) →
        OracleRv32im.Rv32imRel sumArray32Bytes baseAddr
          (fullStateToSpec (fullCoreRunN n st₀ mem₀).1 (fullCoreRunN n st₀ mem₀).2) kN →
        let (stN, memN) := fullCoreRunN n st₀ mem₀
        let sN := fullStateToSpec stN memN
        sN.trapped = false ∧
        sN.regs 0 = 0#32 ∧
        readReg sN.regs 10#5 = xs.foldl (· + ·) 0#32 ∧
        mem32HasWords32 memN arrPtr xs ∧
        readReg sN.regs 2#5 = sp0 ∧
        (∀ r ∈ calleeSavedRegs, readReg sN.regs r = readReg s₀.regs r) ∧
        mem32HasBytes memN baseAddr sumArray32Bytes := by
    intro n kN hPN hrelN
    rcases hPN with ⟨⟨res, ⟨⟩⟩, m32', m64', hemb', ⟨hres, hm64Eq⟩, ⟨ha0K, _⟩, hrest, hdmemN⟩
    subst hm64Eq
    have hm32Eq : m32' = m32 := memEmb_inj_left hemb' hemb0
    subst hm32Eq
    have ⟨hspEq, hcsEq⟩ := calleeSaved_eq_of_restored hrel0 hrelN hrest
    have ha0Eq : readReg (fullStateToSpec (fullCoreRunN n st₀ mem₀).1
        (fullCoreRunN n st₀ mem₀).2).regs 10#5 = xs.foldl (· + ·) 0#32 := by
      have hr := hrelN.regsEq .a0
      change readReg _ 10#5 = kN.data.regs.get .a0 at hr
      rw [hr, ha0K, hres]
    have hArrN : mem32HasWords32 (fullCoreRunN n st₀ mem₀).2 arrPtr xs := by
      rw [mem32HasWords32_iff_bytesOf _ xs arrPtr (by omega)]
      intro addr b hb
      rw [Std.ExtHashMap.sep_emp] at hdmemN
      have hkd : kN.data.dmem[addr]? = some b :=
        LeanQbe.T.Rv32.mem32_get?_of_union hb hdmemN
      exact hrelN.dmemEq addr b hkd
    exact ⟨hrelN.notTrapped, fullCoreRunN_preserves_x0 n hX0, ha0Eq, hArrN,
      hspEq.trans hSp, hcsEq, hrelN.codeEq⟩
  constructor
  · intro n hbef hat
    have hbefO : ∀ t < n, (fullStateToSpec (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ t).1
        (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ t).2).pc ≠ ra := by
      intro t ht; rw [← fullCoreRunN_eq_oracle]; exact hbef t ht
    have hatO : (fullStateToSpec (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ n).1
        (OracleRv32im.rv32imFullCoreRunN st₀ mem₀ n).2).pc = ra := by
      rw [← fullCoreRunN_eq_oracle]; exact hat
    obtain ⟨kN, hPN, hrelN⟩ :=
      OracleRv32im.rv32imFullCore_sound_of_kraken_eventually
        sumArray32Bytes baseAddr ra _ hout hnf st₀ mem₀ k0 hrel0 hev n hbefO hatO
    rw [← fullCoreRunN_eq_oracle] at hrelN
    exact extractPost n kN hPN hrelN
  · obtain ⟨n, hatO, hbefO, kN, hPN, hrelN⟩ :=
      OracleRv32im.rv32imFullCore_terminates_of_kraken_eventually
        sumArray32Bytes baseAddr ra _ hout hnf st₀ mem₀ k0 hrel0 hev
    rw [← fullCoreRunN_eq_oracle] at hatO hrelN
    have hbef : ∀ t < n, (fullStateToSpec (fullCoreRunN t st₀ mem₀).1
        (fullCoreRunN t st₀ mem₀).2).pc ≠ ra := by
      intro t ht; rw [fullCoreRunN_eq_oracle]; exact hbefO t ht
    obtain ⟨htr, hx0N, ha0N, hArrN, hspN, hcsN, hcodeN⟩ := extractPost n kN hPN hrelN
    exact ⟨n, hatO, hbef, htr, hx0N, ha0N, hArrN, hspN, hcsN, hcodeN⟩

/-! ## 4. Concrete Non-Vacuity Witnesses (`6 * 7 + 0 = 42` & `[10, 20, 12] → 42`) -/

/-- Concrete non-vacuity witness for `addMul32`: there exist a concrete live Quartz
`rv32imFullCore` initial state `st₀`, unified memory `mem₀` holding `addMul32Bytes` at `0x1000`,
and finite cycle count `n` executing `addMul32(6, 7, 0)` cleanly to `pc = 0x2000` with
`a0 = 42#32` (`6 * 7 + 0 = 42`). -/
theorem addMul32_nonvacuous :
    ∃ (st₀ : rv32imFullStateTy.interp) (mem₀ : Mem32) (n : Nat),
      mem32HasBytes mem₀ 0x00001000#32 addMul32Bytes ∧
      (fullStateToSpec st₀ mem₀).trapped = false ∧
      (fullStateToSpec st₀ mem₀).pc = 0x00001000#32 + BitVec.ofNat 32 addMul32EntryOff ∧
      (fullStateToSpec st₀ mem₀).regs 0 = 0#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 1#5 = 0x00002000#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 2#5 = 0x00004000#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 10#5 = 6#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 11#5 = 7#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 12#5 = 0#32 ∧
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.pc = 0x00002000#32 ∧
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = 42#32 ∧
      readReg sN.regs 2#5 = 0x00004000#32 := by
  let mem₀ : Mem32 := loadBytesMem32 Mem32.empty 0x00001000#32 addMul32Bytes
  let regs₀ : Fin 32 → BitVec 32 := fun i =>
    match i.val with
    | 1  => 0x00002000#32
    | 2  => 0x00004000#32
    | 10 => 6#32
    | 11 => 7#32
    | 12 => 0#32
    | _  => 0#32
  let s₀ : Rv32FullState :=
    { pc := 0x00001000#32 + BitVec.ofNat 32 addMul32EntryOff
      regs := regs₀
      mem := mem₀
      mtvec := 0#32
      mepc := 0#32
      mcause := 0#4
      mtval := 0#32
      trapped := false }
  let st₀ : rv32imFullStateTy.interp := specToFullState s₀
  have hCode : mem32HasBytes mem₀ 0x00001000#32 addMul32Bytes :=
    loadBytesMem32_hasBytes Mem32.empty 0x00001000#32 addMul32Bytes
      (by rw [addMul32Bytes_size]; decide)
  have hRun :=
    (rv32imFullCore_runs_addMul32_correct
      0x00001000#32 0x00002000#32 0x00004000#32 6#32 7#32 0#32 st₀ mem₀
      (by decide) (by rw [addMul32Bytes_size]; decide)
      (by decide) (Or.inr (by rw [addMul32Bytes_size]; decide))
      (by decide) (by decide) (Or.inr (by rw [addMul32Bytes_size]; decide))
      hCode rfl rfl rfl rfl rfl rfl rfl rfl).2
  obtain ⟨n, hpcN, _, htrN, hx0N, ha0N, hspN, _, _⟩ := hRun
  have h42 : (6#32 : BitVec 32) * 7#32 + 0#32 = 42#32 := by decide
  rw [h42] at ha0N
  exact ⟨st₀, mem₀, n, hCode, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hpcN, htrN, hx0N, ha0N, hspN⟩

/-- Concrete non-vacuity witness for `sumArray32`: there exist a concrete live Quartz
`rv32imFullCore` initial state `st₀`, unified memory `mem₀` holding `sumArray32Bytes` at `0x1000`
and `[10#32, 20#32, 12#32]` at `0x5000`, and finite cycle count `n` executing
`sumArray32(0x5000, 3)` cleanly to `pc = 0x2000` with `a0 = 42#32` and the array preserved. -/
theorem sumArray32_nonvacuous :
    ∃ (st₀ : rv32imFullStateTy.interp) (mem₀ : Mem32) (n : Nat),
      mem32HasBytes mem₀ 0x00001000#32 sumArray32Bytes ∧
      mem32HasWords32 mem₀ 0x00005000#32 [10#32, 20#32, 12#32] ∧
      (fullStateToSpec st₀ mem₀).trapped = false ∧
      (fullStateToSpec st₀ mem₀).pc = 0x00001000#32 + BitVec.ofNat 32 sumArray32EntryOff ∧
      (fullStateToSpec st₀ mem₀).regs 0 = 0#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 1#5 = 0x00002000#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 2#5 = 0x00004000#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 10#5 = 0x00005000#32 ∧
      readReg (fullStateToSpec st₀ mem₀).regs 11#5 = 3#32 ∧
      let (stN, memN) := fullCoreRunN n st₀ mem₀
      let sN := fullStateToSpec stN memN
      sN.pc = 0x00002000#32 ∧
      sN.trapped = false ∧
      sN.regs 0 = 0#32 ∧
      readReg sN.regs 10#5 = 42#32 ∧
      mem32HasWords32 memN 0x00005000#32 [10#32, 20#32, 12#32] ∧
      readReg sN.regs 2#5 = 0x00004000#32 := by
  let xs : List (BitVec 32) := [10#32, 20#32, 12#32]
  let memArr : Mem32 := loadWords32Mem32 Mem32.empty 0x00005000#32 xs
  let mem₀ : Mem32 := loadBytesMem32 memArr 0x00001000#32 sumArray32Bytes
  let regs₀ : Fin 32 → BitVec 32 := fun i =>
    match i.val with
    | 1  => 0x00002000#32
    | 2  => 0x00004000#32
    | 10 => 0x00005000#32
    | 11 => 3#32
    | _  => 0#32
  let s₀ : Rv32FullState :=
    { pc := 0x00001000#32 + BitVec.ofNat 32 sumArray32EntryOff
      regs := regs₀
      mem := mem₀
      mtvec := 0#32
      mepc := 0#32
      mcause := 0#4
      mtval := 0#32
      trapped := false }
  let st₀ : rv32imFullStateTy.interp := specToFullState s₀
  have hCode : mem32HasBytes mem₀ 0x00001000#32 sumArray32Bytes :=
    loadBytesMem32_hasBytes memArr 0x00001000#32 sumArray32Bytes
      (by rw [sumArray32Bytes_size]; decide)
  have hMemEq (a : BitVec 32) (ha : 248 ≤ (a - 0x00001000#32).toNat) : mem₀ a = memArr a :=
    loadBytesMem32_eq_of_ge memArr 0x00001000#32 sumArray32Bytes a
      (by rw [sumArray32Bytes_size]; exact ha)
  have hArr : mem32HasWords32 mem₀ 0x00005000#32 xs := by
    intro i hi
    match i, hi with
    | 0, _ =>
      dsimp only [readWord]
      rw [hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide)]
      simp only [memArr, xs, List.getElem_cons_zero]
      decide
    | 1, _ =>
      dsimp only [readWord]
      rw [hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide)]
      simp only [memArr, xs, List.getElem_cons_succ, List.getElem_cons_zero]
      decide
    | 2, _ =>
      dsimp only [readWord]
      rw [hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide), hMemEq _ (by decide)]
      simp only [memArr, xs, List.getElem_cons_succ, List.getElem_cons_zero]
      decide
  have hRun :=
    (rv32imFullCore_runs_sumArray32_correct
      0x00001000#32 0x00002000#32 0x00004000#32 0x00005000#32 xs st₀ mem₀
      (by decide) (by rw [sumArray32Bytes_size]; decide)
      (by decide) (Or.inr (by rw [sumArray32Bytes_size]; decide))
      (by decide) (by decide) (Or.inr (by rw [sumArray32Bytes_size]; decide))
      (by decide) (Or.inr (by rw [sumArray32Bytes_size]; decide)) (Or.inr (by decide))
      hCode hArr rfl rfl rfl rfl rfl rfl rfl).2
  obtain ⟨n, hpcN, _, htrN, hx0N, ha0N, hArrN, hspN, _, _⟩ := hRun
  have h42 : xs.foldl (· + ·) 0#32 = 42#32 := by decide
  rw [h42] at ha0N
  exact ⟨st₀, mem₀, n, hCode, hArr, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hpcN, htrN, hx0N, ha0N, hArrN, hspN⟩

end

/-! ## 5. Strict Axiom Hygiene (`<= std3`) & TCB Firewall Constant-Dependency Audit -/

/-- info:
'LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.rv32imFullCore_runs_addMul32_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.rv32imFullCore_runs_addMul32_correct

/-- info:
'LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.rv32imFullCore_runs_sumArray32_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.rv32imFullCore_runs_sumArray32_correct

/-- info:
'LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.addMul32_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.addMul32_nonvacuous

/--
info: 'LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.sumArray32_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanQbe.T.Rv32.Examples.Rv32imEndToEnd.sumArray32_nonvacuous

-- Compile-time TCB Firewall Audit: verify that the full transitive constant closure of the
-- *statements* (types + definitions referenced in those types) of all 4 exported theorems
-- contains ZERO constants from `Kraken.*`, `LeanQbe.T.IL`, `LeanQbe.T.WP`, `LeanQbe.T.Flat`,
-- `LeanQbe.T.Logic`, or any compiler/bridge module (checking both constant names and defining
-- module names), and strictly `<= std3` axioms.
run_meta do
  let env ← Lean.getEnv
  let forbiddenPrefixes : List Lean.Name :=
    [ `Kraken
    , `LeanQbe.T.IL
    , `LeanQbe.T.WP
    , `LeanQbe.T.Flat
    , `LeanQbe.T.Logic
    , `LeanQbe.T.Rv32.Base
    , `LeanQbe.T.Rv32.Isel
    , `LeanQbe.T.Rv32.Compile
    , `LeanQbe.T.Rv32.Assemble
    , `LeanQbe.T.Rv32.ByteSemBridge
    , `LeanQbe.T.Rv32.OracleRv32imBase
    , `LeanQbe.T.Rv32.OracleRv32im
    , `LeanQbe.T.Rv32.Examples.SumArray32Spec
    , `LeanQbe.T.Rv32.Examples.CompiledBytes ]
  let theorems : List Lean.Name :=
    [ ``rv32imFullCore_runs_addMul32_correct
    , ``rv32imFullCore_runs_sumArray32_correct
    , ``addMul32_nonvacuous
    , ``sumArray32_nonvacuous ]
  for thm in theorems do
    let some info := env.find? thm
      | throwError "TCB audit: missing theorem {thm}"
    let mut seen : Lean.NameSet := {}
    let mut queue : List Lean.Name := info.type.getUsedConstants.toList
    while !queue.isEmpty do
      let c := queue.head!
      queue := queue.tail!
      if !seen.contains c then
        seen := seen.insert c
        for pfx in forbiddenPrefixes do
          if pfx.isPrefixOf c then
            throwError
              "TCB firewall violation: statement of {thm} transitively depends on \
               forbidden constant {c} (prefix {pfx})"
        if let some idx := env.getModuleIdxFor? c then
          let modNm := env.header.moduleNames[idx.toNat]!
          for pfx in forbiddenPrefixes do
            if pfx.isPrefixOf modNm then
              throwError
                "TCB firewall violation: statement of {thm} transitively depends on \
                 constant {c} from forbidden module {modNm}"
        if let some ci := env.find? c then
          for d in ci.type.getUsedConstants do
            if !seen.contains d then
              queue := d :: queue
          if let some val := ci.value? then
            for d in val.getUsedConstants do
              if !seen.contains d then
                queue := d :: queue
    if seen.isEmpty then
      throwError "TCB audit: empty transitive constant closure for {thm}"
    for ax in ← Lean.collectAxioms thm do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "TCB audit: unexpected axiom {ax} in {thm}"

end LeanQbe.T.Rv32.Examples.Rv32imEndToEnd
