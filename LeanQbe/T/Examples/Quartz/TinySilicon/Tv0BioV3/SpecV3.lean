/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio v3` Pure Architectural ISA Specification (`RV32EMC + Zbb + BIO-Light`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
architectural specification extending `Tv0Bio.Spec` (`RV32EC + BIO-Light`) with:
1. **Official RISC-V `Zbb` 1.0 Bitmanip Subset (11 instructions):**
   - `OP (0x33)`: `ANDN` (`f7=0x20, f3=7`), `ORN` (`f7=0x20, f3=6`), `XNOR` (`f7=0x20, f3=4`),
     `ROL` (`f7=0x30, f3=1`), `ROR` (`f7=0x30, f3=5`).
   - `OP-IMM (0x13)`: `RORI` (`f7=0x30, f3=5`), `CLZ` (`f7=0x30, f3=1, rs2=0`),
     `CTZ` (`f7=0x30, f3=1, rs2=1`), `SEXT.B` (`f7=0x30, f3=1, rs2=4`),
     `SEXT.H` (`f7=0x30, f3=1, rs2=5`), `REV8` (`f7=0x34, f3=5, rs2=24`).
2. **Official RISC-V `RV32M` Multiply Instructions (4 instructions):**
   - `OP (0x33)`, `f7=0x01`: `MUL` (`f3=0`), `MULH` (`f3=1`), `MULHSU` (`f3=2`), `MULHU` (`f3=3`).
3. **Backward Compatibility & T6 Constant-Time Noninterference:**
   - `tv0V3Step_eq_v2_of_base`: exact identity with `Tv0Bio.Spec.tv0Step` on all base RV32EC
     instructions (and BIO-Light ops).
   - `tv0V3Step_ct_noninterference`: T6 digital constant-time noninterference covering ALL ALU,
     `Zbb`, `MUL`/`MULH`/`MULHSU`/`MULHU`, `LUI`, `AUIPC`, and `FENCE` instructions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3

open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit

@[expose] public section

-- Re-export `Tv0Bio.Spec` core types and helpers for Track V3-B (`SocV3.lean`) convenience.
export LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
  (opcLoad opcStore opcMiscM opcSystem
   regBioQWait regBioGpVal regBioGpSet regBioGpClr regBioGpDir regBioGpMsk
   isGprIdx isBioIdx isLegalReg
   encR encI encS encB encU encJ rvcRegPrime rvcExpand
   Tv0ArchState Tv0MemOp readRegBio writeRegBio extractLoadData alignStoreData
   memAligned isValidLoadF3 isValidStoreF3 isValidBranchF3)

/-! ## 1. Pure Official RISC-V `Zbb` 1.0 Bitmanip Operations -/

/-- Helper building the bottom `n` bits of `bitrev32 x` (bit `i` = `x.getLsbD (31 - i)`). -/
def bitrev32Aux (x : BitVec 32) : (n : Nat) → BitVec n
  | 0 => 0#0
  | k + 1 =>
    let b : BitVec 1 := BitVec.ofBool (x.getLsbD (31 - k))
    (b ++ bitrev32Aux x k).cast (Nat.add_comm 1 k)

/-- Reverse all 32 bits of `x : BitVec 32`
(wire permutation in hardware; `CTZ(x) = CLZ(bitrev32 x)`). -/
def bitrev32 (x : BitVec 32) : BitVec 32 :=
  bitrev32Aux x 32

/-- Count leading zeros of `x : BitVec 32` as a `Nat` (`32` when `x = 0#32`). -/
def clz32Nat (x : BitVec 32) : Nat :=
  let rec go : Nat → Nat
    | 0 => 32
    | k + 1 => if x.getLsbD k then 31 - k else go k
  go 32

/-- `Zbb` `CLZ`: count leading zeros of `x : BitVec 32` (`0..32`). -/
def clz32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (clz32Nat x)

/-- Count trailing zeros of `x : BitVec 32` as a `Nat` (`32` when `x = 0#32`). -/
def ctz32Nat (x : BitVec 32) : Nat :=
  let rec go : Nat → Nat
    | 0 => 32
    | k + 1 => if x.getLsbD (31 - k) then 31 - k else go k
  go 32

/-- `Zbb` `CTZ`: count trailing zeros of `x : BitVec 32` (`0..32`). -/
def ctz32 (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (ctz32Nat x)

/-- `Zbb` `ROL`: 32-bit rotate left by `sh[4:0]` (`0..31`). -/
def rol32 (a sh : BitVec 32) : BitVec 32 :=
  a.rotateLeft (sh &&& 31#32).toNat

/-- `Zbb` `ROR` / `RORI`: 32-bit rotate right by `sh[4:0]` (`0..31`). -/
def ror32 (a sh : BitVec 32) : BitVec 32 :=
  a.rotateRight (sh &&& 31#32).toNat

/-- `Zbb` `REV8` (RV32): byte-reverse 32-bit word (`{b0, b1, b2, b3}`). -/
def rev8_32 (x : BitVec 32) : BitVec 32 :=
  x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8

/-- `Zbb` `SEXT.B`: sign-extend low byte `x[7:0]` to 32 bits. -/
def sextB32 (x : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 8).signExtend 32

/-- `Zbb` `SEXT.H`: sign-extend low halfword `x[15:0]` to 32 bits. -/
def sextH32 (x : BitVec 32) : BitVec 32 :=
  (x.extractLsb' 0 16).signExtend 32

/-- `Zbb` `ANDN`: bitwise AND with negated second operand (`a & ~b`). -/
def andn32 (a b : BitVec 32) : BitVec 32 := a &&& ~~~b

/-- `Zbb` `ORN`: bitwise OR with negated second operand (`a | ~b`). -/
def orn32 (a b : BitVec 32) : BitVec 32 := a ||| ~~~b

/-- `Zbb` `XNOR`: bitwise inverted XOR (`~(a ^ b)`). -/
def xnor32 (a b : BitVec 32) : BitVec 32 := ~~~(a ^^^ b)

/-! ## 2. `Zbb` & `RV32M` Instruction Decoding Predicates -/

/-- True iff `OP-IMM (0x13)` fields `(f3, f7, rs2)` encode one of the 6 `Zbb` unary/RORI ops. -/
def isZbbImmOp (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5) : Bool :=
  (f3 == 5#3 && f7 == 0x30#7) ||                                     -- RORI
  (f3 == 1#3 && f7 == 0x30#7 &&
    (rs2 == 0#5 || rs2 == 1#5 || rs2 == 4#5 || rs2 == 5#5)) ||       -- CLZ, CTZ, SEXT.B, SEXT.H
  (f3 == 5#3 && f7 == 0x34#7 && rs2 == 24#5)                         -- REV8

/-- True iff `OP (0x33)` fields `(f3, f7)` encode one of the 5 `Zbb` R-type ops. -/
def isZbbRegOp (f3 : BitVec 3) (f7 : BitVec 7) : Bool :=
  (f7 == 0x20#7 && (f3 == 4#3 || f3 == 6#3 || f3 == 7#3)) ||         -- XNOR, ORN, ANDN
  (f7 == 0x30#7 && (f3 == 1#3 || f3 == 5#3))                         -- ROL, ROR

/-- True iff `OP (0x33)` fields `(f3, f7)` encode one of the 4 `RV32M` multiply ops
(`MUL`, `MULH`, `MULHSU`, `MULHU`). -/
def isRv32mMulOp (f3 : BitVec 3) (f7 : BitVec 7) : Bool :=
  f7 == 0x01#7 && (f3 == 0#3 || f3 == 1#3 || f3 == 2#3 || f3 == 3#3)

/-- Evaluate any `OP-IMM` `Zbb` instruction (`RORI`, `CLZ`, `CTZ`, `SEXT.B`, `SEXT.H`, `REV8`). -/
def evalZbbImm (f3 : BitVec 3) (f7 : BitVec 7) (rs2 : BitVec 5)
    (v1 imm : BitVec 32) : BitVec 32 :=
  if f3 == 5#3 && f7 == 0x30#7 then ror32 v1 imm
  else if f3 == 5#3 && f7 == 0x34#7 then rev8_32 v1
  else if rs2 == 0#5 then clz32 v1
  else if rs2 == 1#5 then ctz32 v1
  else if rs2 == 4#5 then sextB32 v1
  else sextH32 v1

/-- Evaluate any `OP` `Zbb` instruction (`ANDN`, `ORN`, `XNOR`, `ROL`, `ROR`). -/
def evalZbbReg (f3 : BitVec 3) (f7 : BitVec 7) (v1 v2 : BitVec 32) : BitVec 32 :=
  if f7 == 0x20#7 then
    if f3 == 7#3 then andn32 v1 v2
    else if f3 == 6#3 then orn32 v1 v2
    else xnor32 v1 v2
  else
    if f3 == 1#3 then rol32 v1 v2
    else ror32 v1 v2

/-! ## 3. Multiplier Request Descriptor & `TV0Bio v3` Architectural Step Semantics -/

/-- Multiplier interface request emitted by `CoreV3` on `MUL`/`MULH`/`MULHSU`/`MULHU`. -/
structure Tv0MulReq where
  req : Bool := false
  f3  : BitVec 2 := 0#2
  opA : BitVec 32 := 0#32
  opB : BitVec 32 := 0#32
  deriving DecidableEq, Repr, Inhabited

/-- Single-instruction architectural step of `TV0Bio v3` (`RV32EMC + Zbb + BIO-Light`)
parameterized by an external multiplier result `mulRes` (matching `CoreV3`'s hardware port).
Returns `(nextState, memOp, mulReq)`. -/
noncomputable def tv0V3StepWithMul (s : Tv0ArchState) (instr : BitVec 32)
    (instrValid isCompressed : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cycleCnt : BitVec 32) (mulRes : BitVec 32) :
    Tv0ArchState × Tv0MemOp × Tv0MulReq :=
  if s.halted then (s, {}, {})
  else if !instrValid then ({ s with halted := true, qwaitReq := false }, {}, {})
  else
    let s0 := { s with qwaitReq := false }
    let opc := instrOpcode instr
    let rd  := instrRd instr
    let f3  := instrFunct3 instr
    let rs1 := instrRs1 instr
    let rs2 := instrRs2 instr
    let f7  := instrFunct7 instr
    let pcInc : BitVec 32 := if isCompressed then 2#32 else 4#32
    let pcNextSeq := s.pc + pcInc
    let v1 := readRegBio s bioIn cycleCnt rs1
    let v2 := readRegBio s bioIn cycleCnt rs2
    let haltSt : Tv0ArchState × Tv0MemOp × Tv0MulReq := ({ s0 with halted := true }, {}, {})
    if opc == opcLui then
      if !isLegalReg rd then haltSt
      else ({ writeRegBio s0 rd (immU instr) with pc := pcNextSeq }, {}, {})
    else if opc == opcAuipc then
      if !isLegalReg rd then haltSt
      else ({ writeRegBio s0 rd (s.pc + immU instr) with pc := pcNextSeq }, {}, {})
    else if opc == opcJal then
      let tgt := s.pc + immJ instr
      if !isLegalReg rd || tgt.getLsbD 0 then haltSt
      else ({ writeRegBio s0 rd pcNextSeq with pc := tgt }, {}, {})
    else if opc == opcJalr then
      let tgt := (v1 + immI instr) &&& 0xFFFFFFFE#32
      if f3 != 0#3 || !isLegalReg rs1 || !isLegalReg rd || tgt.getLsbD 0 then haltSt
      else ({ writeRegBio s0 rd pcNextSeq with pc := tgt }, {}, {})
    else if opc == opcBranch then
      if !isValidBranchF3 f3 || !isLegalReg rs1 || !isLegalReg rs2 then haltSt
      else
        let taken := (BranchOp.ofBv f3).eval v1 v2
        let tgt := s.pc + immB instr
        if taken && tgt.getLsbD 0 then haltSt
        else ({ s0 with pc := if taken then tgt else pcNextSeq }, {}, {})
    else if opc == opcLoad then
      let addr := v1 + immI instr
      if !isValidLoadF3 f3 || !isLegalReg rs1 || !isLegalReg rd || !memAligned addr f3 then
        haltSt
      else
        let ldVal := extractLoadData rdata (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp := { isLoad := true, addr := addr, funct3 := f3 }
        ({ writeRegBio s0 rd ldVal with pc := pcNextSeq }, mop, {})
    else if opc == opcStore then
      let addr := v1 + immS instr
      if !isValidStoreF3 f3 || !isLegalReg rs1 || !isLegalReg rs2 || !memAligned addr f3 then
        haltSt
      else
        let (wd, ws) := alignStoreData v2 (addr.extractLsb' 0 2) f3
        let mop : Tv0MemOp :=
          { isStore := true, addr := addr, wdata := wd, wstrb := ws, funct3 := f3 }
        ({ s0 with pc := pcNextSeq }, mop, {})
    else if opc == opcOpImm then
      let isShift := f3 == 1#3 || f3 == 5#3
      let baseShiftOk := (f3 == 1#3 && f7 == 0x00#7) ||
        (f3 == 5#3 && (f7 == 0x00#7 || f7 == 0x20#7))
      let zbbImm := isZbbImmOp f3 f7 rs2
      if !isLegalReg rs1 || !isLegalReg rd || (isShift && !baseShiftOk && !zbbImm) then haltSt
      else
        let res :=
          if zbbImm then evalZbbImm f3 f7 rs2 v1 (immI instr)
          else
            let aluCode : BitVec 4 :=
              (if f3 == 5#3 && f7.getLsbD 5 then 1#1 else 0#1) ++ f3
            (AluOp.ofBv aluCode).eval v1 (immI instr)
        ({ writeRegBio s0 rd res with pc := pcNextSeq }, {}, {})
    else if opc == opcOp then
      let baseF7Ok := f7 == 0x00#7 || (f7 == 0x20#7 && (f3 == 0#3 || f3 == 5#3))
      let zbbReg := isZbbRegOp f3 f7
      let mulOp  := isRv32mMulOp f3 f7
      if !isLegalReg rs1 || !isLegalReg rs2 || !isLegalReg rd ||
         (!baseF7Ok && !zbbReg && !mulOp) then haltSt
      else if mulOp then
        let mreq : Tv0MulReq :=
          { req := true, f3 := f3.extractLsb' 0 2, opA := v1, opB := v2 }
        ({ writeRegBio s0 rd mulRes with pc := pcNextSeq }, {}, mreq)
      else
        let res :=
          if zbbReg then evalZbbReg f3 f7 v1 v2
          else
            let aluCode : BitVec 4 := (if f7.getLsbD 5 then 1#1 else 0#1) ++ f3
            (AluOp.ofBv aluCode).eval v1 v2
        ({ writeRegBio s0 rd res with pc := pcNextSeq }, {}, {})
    else if opc == opcMiscM then
      if f3 == 0#3 then ({ s0 with pc := pcNextSeq }, {}, {}) else haltSt
    else
      haltSt

/-- Closed architectural ISA step of `TV0Bio v3` (`RV32EMC + Zbb + BIO-Light`), substituting the
exact `RV32M` `rvMulEval` product for `MUL`/`MULH`/`MULHSU`/`MULHU`. -/
noncomputable def tv0V3Step (s : Tv0ArchState) (instr : BitVec 32) (instrValid isCompressed : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cycleCnt : BitVec 32) :
    Tv0ArchState × Tv0MemOp × Bool :=
  let v1 := readRegBio s bioIn cycleCnt (instrRs1 instr)
  let v2 := readRegBio s bioIn cycleCnt (instrRs2 instr)
  let mulRes := rvMulEval ((instrFunct3 instr).extractLsb' 0 2) v1 v2
  let (s', mop, mreq) :=
    tv0V3StepWithMul s instr instrValid isCompressed rdata bioIn cycleCnt mulRes
  (s', mop, mreq.req)

/-! ## 4. Key `Zbb`, Compatibility, & T6 Constant-Time Theorems (`<= std3`) -/

theorem bitrev32_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (bitrev32 x).getLsbD i = x.getLsbD (31 - i) := by
  suffices ∀ n, i < n → (bitrev32Aux x n).getLsbD i = x.getLsbD (31 - i) from this 32 hi
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hik
    unfold bitrev32Aux
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte]
      exact ih hlt
    · have heq : i = k := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_ofBool,
        decide_true, Bool.true_and]

theorem ctz32_eq_clz32_bitrev (x : BitVec 32) :
    ctz32 x = clz32 (bitrev32 x) := by
  unfold ctz32 clz32 ctz32Nat clz32Nat
  congr 1
  suffices ∀ n, n ≤ 32 → ctz32Nat.go x n = clz32Nat.go (bitrev32 x) n from this 32 (Nat.le_refl 32)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold ctz32Nat.go clz32Nat.go
    rw [bitrev32_getLsbD x k (by omega)]
    cases x.getLsbD (31 - k)
    · exact ih (by omega)
    · rfl

theorem rol32_eq_or_shifts (a sh : BitVec 32) :
    let s5 := sh.extractLsb' 0 5
    let neg5 := 0#5 - s5
    rol32 a sh = (a <<< s5.toNat) ||| (a >>> neg5.toNat) := by
  dsimp only [rol32]
  have hsh : (sh &&& 31#32).toNat = (sh.extractLsb' 0 5).toNat := by
    have h1 : (sh &&& 31#32) = (sh.extractLsb' 0 5).setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases hi5 : i < 5
      · have h31 : (31#32 : BitVec 32).getLsbD i = true := by
          match i, hi5 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
          | _ + 5, hi5 => omega
        simp [hi5, hi, h31]
      · have h31 : (31#32 : BitVec 32).getLsbD i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi5, h31]
    rw [h1, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (sh.extractLsb' 0 5).isLt (by decide))
  rw [hsh]
  generalize sh.extractLsb' 0 5 = s5
  by_cases hs0 : s5 = 0#5
  · subst hs0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  · have hpos : 0 < s5.toNat := by
      cases h : s5.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h) hs0
      | succ _ => exact Nat.succ_pos _
    have hlt : s5.toNat < 32 := s5.isLt
    have hneg : (0#5 - s5).toNat = 32 - s5.toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    rw [hneg]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt hlt, hi, decide_true, Bool.true_and]
    by_cases his : i < s5.toNat
    · simp [his]
    · have hge : 32 ≤ 32 - s5.toNat + i := by omega
      have hZ : a.getLsbD (32 - s5.toNat + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hge))
      simp [his, hZ]

theorem ror32_eq_or_shifts (a sh : BitVec 32) :
    let s5 := sh.extractLsb' 0 5
    let neg5 := 0#5 - s5
    ror32 a sh = (a >>> s5.toNat) ||| (a <<< neg5.toNat) := by
  dsimp only [ror32]
  have hsh : (sh &&& 31#32).toNat = (sh.extractLsb' 0 5).toNat := by
    have h1 : (sh &&& 31#32) = (sh.extractLsb' 0 5).setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases hi5 : i < 5
      · have h31 : (31#32 : BitVec 32).getLsbD i = true := by
          match i, hi5 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
          | _ + 5, hi5 => omega
        simp [hi5, hi, h31]
      · have h31 : (31#32 : BitVec 32).getLsbD i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi5, h31]
    rw [h1, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (sh.extractLsb' 0 5).isLt (by decide))
  rw [hsh]
  generalize sh.extractLsb' 0 5 = s5
  by_cases hs0 : s5 = 0#5
  · subst hs0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  · have hpos : 0 < s5.toNat := by
      cases h : s5.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h) hs0
      | succ _ => exact Nat.succ_pos _
    have hlt : s5.toNat < 32 := s5.isLt
    have hneg : (0#5 - s5).toNat = 32 - s5.toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod]
      omega
    rw [hneg]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt hlt, hi, decide_true, Bool.true_and]
    by_cases his : i < 32 - s5.toNat
    · simp [his]
    · have hge : 32 ≤ s5.toNat + i := by omega
      have hZ : a.getLsbD (s5.toNat + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hge))
      simp [his, hZ]

theorem tv0V3StepWithMul_halt_absorbing (s : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc mulRes : BitVec 32) (hHalt : s.halted = true) :
    tv0V3StepWithMul s instr iv ic rdata bioIn cyc mulRes = (s, {}, {}) := by
  simp [tv0V3StepWithMul, hHalt]

theorem tv0V3Step_halt_absorbing (s : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32) (hHalt : s.halted = true) :
    tv0V3Step s instr iv ic rdata bioIn cyc = (s, {}, false) := by
  simp [tv0V3Step, tv0V3StepWithMul, hHalt]

/-- Backward compatibility: for every instruction that is neither a `Zbb` op nor an `RV32M`
multiply op, `tv0V3StepWithMul` matches `Tv0Bio.Spec.tv0Step` identically (and `mulReq = {}`). -/
theorem tv0V3StepWithMul_eq_v2_of_base (s : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc mulRes : BitVec 32)
    (hNoZbbImm : instrOpcode instr = opcOpImm →
      isZbbImmOp (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = false)
    (hNoZbbReg : instrOpcode instr = opcOp →
      isZbbRegOp (instrFunct3 instr) (instrFunct7 instr) = false)
    (hNoMul : instrOpcode instr = opcOp →
      isRv32mMulOp (instrFunct3 instr) (instrFunct7 instr) = false) :
    let r3 := tv0V3StepWithMul s instr iv ic rdata bioIn cyc mulRes
    let r2 := Tv0Bio.Spec.tv0Step s instr iv ic rdata bioIn cyc
    r3.1 = r2.1 ∧ r3.2.1 = r2.2 ∧ r3.2.2 = {} := by
  dsimp only [tv0V3StepWithMul, Tv0Bio.Spec.tv0Step]
  cases hh : s.halted
  · cases hiv : iv
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      by_cases hLui : (instrOpcode instr == opcLui) = true
      · simp only [hLui, ↓reduceIte]; cases isLegalReg (instrRd instr) <;> exact ⟨rfl, rfl, rfl⟩
      by_cases hAuipc : (instrOpcode instr == opcAuipc) = true
      · simp only [hLui, hAuipc, Bool.false_eq_true, ↓reduceIte]
        cases isLegalReg (instrRd instr) <;> exact ⟨rfl, rfl, rfl⟩
      by_cases hJal : (instrOpcode instr == opcJal) = true
      · simp only [hLui, hAuipc, hJal, Bool.false_eq_true, ↓reduceIte]
        cases (!isLegalReg (instrRd instr) || (s.pc + immJ instr).getLsbD 0) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hJalr : (instrOpcode instr == opcJalr) = true
      · simp only [hLui, hAuipc, hJal, hJalr, Bool.false_eq_true, ↓reduceIte]
        cases (instrFunct3 instr != 0#3 || !isLegalReg (instrRs1 instr) ||
          !isLegalReg (instrRd instr) ||
          ((readRegBio s bioIn cyc (instrRs1 instr) + immI instr) &&& 0xFFFFFFFE#32).getLsbD 0) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hBr : (instrOpcode instr == opcBranch) = true
      · simp only [hLui, hAuipc, hJal, hJalr, hBr, Bool.false_eq_true, ↓reduceIte]
        cases (!isValidBranchF3 (instrFunct3 instr) || !isLegalReg (instrRs1 instr) ||
          !isLegalReg (instrRs2 instr))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ((BranchOp.ofBv (instrFunct3 instr)).eval
            (readRegBio s bioIn cyc (instrRs1 instr)) (readRegBio s bioIn cyc (instrRs2 instr)) &&
            (s.pc + immB instr).getLsbD 0) <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      by_cases hLd : (instrOpcode instr == opcLoad) = true
      · simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, Bool.false_eq_true, ↓reduceIte]
        cases (!isValidLoadF3 (instrFunct3 instr) || !isLegalReg (instrRs1 instr) ||
          !isLegalReg (instrRd instr) ||
          !memAligned (readRegBio s bioIn cyc (instrRs1 instr) + immI instr)
            (instrFunct3 instr)) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hSt : (instrOpcode instr == opcStore) = true
      · simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, hSt, Bool.false_eq_true, ↓reduceIte]
        cases (!isValidStoreF3 (instrFunct3 instr) || !isLegalReg (instrRs1 instr) ||
          !isLegalReg (instrRs2 instr) ||
          !memAligned (readRegBio s bioIn cyc (instrRs1 instr) + immS instr)
            (instrFunct3 instr)) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hImm : (instrOpcode instr == opcOpImm) = true
      · have hz := hNoZbbImm (beq_iff_eq.mp hImm)
        simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, hSt, hImm, hz, Bool.not_false,
          Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        cases (!isLegalReg (instrRs1 instr) || !isLegalReg (instrRd instr) ||
          ((instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3) &&
            !((instrFunct3 instr == 1#3 && instrFunct7 instr == 0#7) ||
              (instrFunct3 instr == 5#3 &&
                (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7))))) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hOp : (instrOpcode instr == opcOp) = true
      · have hz := hNoZbbReg (beq_iff_eq.mp hOp)
        have hm := hNoMul (beq_iff_eq.mp hOp)
        simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, hSt, hImm, hOp, hz, hm, Bool.not_false,
          Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        cases (!isLegalReg (instrRs1 instr) || !isLegalReg (instrRs2 instr) ||
          !isLegalReg (instrRd instr) ||
          !(instrFunct7 instr == 0#7 ||
            (instrFunct7 instr == 32#7 &&
              (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3)))) <;>
          exact ⟨rfl, rfl, rfl⟩
      by_cases hFence : (instrOpcode instr == opcMiscM) = true
      · simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, hSt, hImm, hOp, hFence,
          Bool.false_eq_true, ↓reduceIte]
        cases (instrFunct3 instr == 0#3) <;> exact ⟨rfl, rfl, rfl⟩
      · simp only [hLui, hAuipc, hJal, hJalr, hBr, hLd, hSt, hImm, hOp, hFence,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem writeRegBio_gpr_meta (s1 s2 : Tv0ArchState) (rd : BitVec 5)
    (v1 v2 : BitVec 32) (hGpr : isGprIdx rd = true)
    (hPc : s1.pc = s2.pc) (hHalt : s1.halted = s2.halted)
    (hBioOut : s1.bioOut = s2.bioOut) (hBioDir : s1.bioDir = s2.bioDir)
    (hBioMask : s1.bioMask = s2.bioMask) (hQwReq : s1.qwaitReq = s2.qwaitReq)
    (hQwMsk : s1.qwaitMsk = s2.qwaitMsk) :
    let w1 := writeRegBio s1 rd v1
    let w2 := writeRegBio s2 rd v2
    w1.pc = w2.pc ∧ w1.halted = w2.halted ∧ w1.bioOut = w2.bioOut ∧
    w1.bioDir = w2.bioDir ∧ w1.bioMask = w2.bioMask ∧
    w1.qwaitReq = w2.qwaitReq ∧ w1.qwaitMsk = w2.qwaitMsk := by
  have hlt : rd.toNat < 16 := of_decide_eq_true hGpr
  unfold writeRegBio
  by_cases h0 : (rd == 0#5) = true
  · simp [h0, hPc, hHalt, hBioOut, hBioDir, hBioMask, hQwReq, hQwMsk]
  · simp [h0, hlt, hPc, hHalt, hBioOut, hBioDir, hBioMask, hQwReq, hQwMsk]

/-- **T6 Constant-Time Noninterference (`tv0V3StepWithMul_ct_noninterference`, `<= std3`):**
For ALL register-data-only instructions (`LUI`, `AUIPC`, `OP-IMM` including `Zbb`, `OP` including
`Zbb` & `MUL`/`MULH`/`MULHSU`/`MULHU`, `FENCE`) writing to GPRs (`x0..x15`), two states differing
arbitrarily in secret registers `x1..x15` (and secret `mulRes`) produce **bit-identical**
`pc`, `halted`, `bioOut`, `bioDir`, `bioMask`, `qwaitReq`, `qwaitMsk`, `memOp`, `mulReq.req`, and
`mulReq.f3`. -/
theorem tv0V3StepWithMul_ct_noninterference
    (s1 s2 : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc mulRes1 mulRes2 : BitVec 32)
    (hPc : s1.pc = s2.pc) (hHalt : s1.halted = s2.halted)
    (hBioOut : s1.bioOut = s2.bioOut) (hBioDir : s1.bioDir = s2.bioDir)
    (hBioMask : s1.bioMask = s2.bioMask) (hQwReq : s1.qwaitReq = s2.qwaitReq)
    (hQwMsk : s1.qwaitMsk = s2.qwaitMsk)
    (hOpc : instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
            instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
            instrOpcode instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd instr) = true) :
    let r1 := tv0V3StepWithMul s1 instr iv ic rdata bioIn cyc mulRes1
    let r2 := tv0V3StepWithMul s2 instr iv ic rdata bioIn cyc mulRes2
    r1.1.pc = r2.1.pc ∧ r1.1.halted = r2.1.halted ∧
    r1.1.bioOut = r2.1.bioOut ∧ r1.1.bioDir = r2.1.bioDir ∧
    r1.1.bioMask = r2.1.bioMask ∧ r1.1.qwaitReq = r2.1.qwaitReq ∧
    r1.1.qwaitMsk = r2.1.qwaitMsk ∧ r1.2.1 = r2.2.1 ∧
    r1.2.2.req = r2.2.2.req ∧ r1.2.2.f3 = r2.2.2.f3 := by
  have hWr (v1 v2 : BitVec 32) :
      let w1 := writeRegBio { s1 with pc := s2.pc, halted := false, qwaitReq := false }
        (instrRd instr) v1
      let w2 := writeRegBio { s2 with halted := false, qwaitReq := false }
        (instrRd instr) v2
      w1.halted = w2.halted ∧ w1.bioOut = w2.bioOut ∧ w1.bioDir = w2.bioDir ∧
      w1.bioMask = w2.bioMask ∧ w1.qwaitReq = w2.qwaitReq ∧ w1.qwaitMsk = w2.qwaitMsk := by
    have ⟨_, h2, h3, h4, h5, h6, h7⟩ :=
      writeRegBio_gpr_meta { s1 with pc := s2.pc, halted := false, qwaitReq := false }
        { s2 with halted := false, qwaitReq := false }
        (instrRd instr) v1 v2 hRdGpr rfl rfl hBioOut hBioDir hBioMask rfl hQwMsk
    exact ⟨h2, h3, h4, h5, h6, h7⟩
  cases hh1 : s1.halted
  · have hh2 : s2.halted = false := hHalt ▸ hh1
    cases hiv : iv
    · simp [tv0V3StepWithMul, hh1, hh2, hPc, hBioOut, hBioDir, hBioMask, hQwMsk]
    · rcases hOpc with ho | ho | ho | ho | ho
      · -- LUI
        dsimp only [tv0V3StepWithMul]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcLui == opcLui) = true from rfl]
        cases isLegalReg (instrRd instr)
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h := hWr (immU instr) (immU instr)
          exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
            trivial, trivial, trivial⟩
      · -- AUIPC
        dsimp only [tv0V3StepWithMul]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcAuipc == opcLui) = false from rfl, show (opcAuipc == opcAuipc) = true from rfl]
        cases isLegalReg (instrRd instr)
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h := hWr (s2.pc + immU instr) (s2.pc + immU instr)
          exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
            trivial, trivial, trivial⟩
      · -- OP-IMM (RV32I + Zbb)
        dsimp only [tv0V3StepWithMul]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcOpImm == opcLui) = false from rfl, show (opcOpImm == opcAuipc) = false from rfl,
          show (opcOpImm == opcJal) = false from rfl, show (opcOpImm == opcJalr) = false from rfl,
          show (opcOpImm == opcBranch) = false from rfl,
          show (opcOpImm == opcLoad) = false from rfl,
          show (opcOpImm == opcStore) = false from rfl,
          show (opcOpImm == opcOpImm) = true from rfl]
        cases (!isLegalReg (instrRs1 instr) || !isLegalReg (instrRd instr) ||
          ((instrFunct3 instr == 1#3 || instrFunct3 instr == 5#3) &&
            !((instrFunct3 instr == 1#3 && instrFunct7 instr == 0#7) ||
              (instrFunct3 instr == 5#3 &&
                (instrFunct7 instr == 0#7 || instrFunct7 instr == 32#7))) &&
            !isZbbImmOp (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h := hWr
            (if isZbbImmOp (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = true then
               evalZbbImm (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)
                 (readRegBio s1 bioIn cyc (instrRs1 instr)) (immI instr)
             else (AluOp.ofBv ((if instrFunct3 instr == 5#3 && (instrFunct7 instr).getLsbD 5
               then 1#1 else 0#1) ++ instrFunct3 instr)).eval
               (readRegBio s1 bioIn cyc (instrRs1 instr)) (immI instr))
            (if isZbbImmOp (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr) = true then
               evalZbbImm (instrFunct3 instr) (instrFunct7 instr) (instrRs2 instr)
                 (readRegBio s2 bioIn cyc (instrRs1 instr)) (immI instr)
             else (AluOp.ofBv ((if instrFunct3 instr == 5#3 && (instrFunct7 instr).getLsbD 5
               then 1#1 else 0#1) ++ instrFunct3 instr)).eval
               (readRegBio s2 bioIn cyc (instrRs1 instr)) (immI instr))
          exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
            trivial, trivial, trivial⟩
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
      · -- OP (RV32I + Zbb + RV32M MUL/MULH/MULHSU/MULHU)
        dsimp only [tv0V3StepWithMul]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcOp == opcLui) = false from rfl, show (opcOp == opcAuipc) = false from rfl,
          show (opcOp == opcJal) = false from rfl, show (opcOp == opcJalr) = false from rfl,
          show (opcOp == opcBranch) = false from rfl, show (opcOp == opcLoad) = false from rfl,
          show (opcOp == opcStore) = false from rfl, show (opcOp == opcOpImm) = false from rfl,
          show (opcOp == opcOp) = true from rfl]
        cases (!isLegalReg (instrRs1 instr) || !isLegalReg (instrRs2 instr) ||
          !isLegalReg (instrRd instr) ||
          (!(instrFunct7 instr == 0#7 ||
            (instrFunct7 instr == 32#7 &&
              (instrFunct3 instr == 0#3 || instrFunct3 instr == 5#3))) &&
           !isZbbRegOp (instrFunct3 instr) (instrFunct7 instr) &&
           !isRv32mMulOp (instrFunct3 instr) (instrFunct7 instr)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases isRv32mMulOp (instrFunct3 instr) (instrFunct7 instr)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h := hWr
              (if isZbbRegOp (instrFunct3 instr) (instrFunct7 instr) = true then
                 evalZbbReg (instrFunct3 instr) (instrFunct7 instr)
                   (readRegBio s1 bioIn cyc (instrRs1 instr))
                   (readRegBio s1 bioIn cyc (instrRs2 instr))
               else (AluOp.ofBv ((if (instrFunct7 instr).getLsbD 5 then 1#1 else 0#1) ++
                 instrFunct3 instr)).eval
                 (readRegBio s1 bioIn cyc (instrRs1 instr))
                 (readRegBio s1 bioIn cyc (instrRs2 instr)))
              (if isZbbRegOp (instrFunct3 instr) (instrFunct7 instr) = true then
                 evalZbbReg (instrFunct3 instr) (instrFunct7 instr)
                   (readRegBio s2 bioIn cyc (instrRs1 instr))
                   (readRegBio s2 bioIn cyc (instrRs2 instr))
               else (AluOp.ofBv ((if (instrFunct7 instr).getLsbD 5 then 1#1 else 0#1) ++
                 instrFunct3 instr)).eval
                 (readRegBio s2 bioIn cyc (instrRs1 instr))
                 (readRegBio s2 bioIn cyc (instrRs2 instr)))
            exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
            trivial, trivial, trivial⟩
          · simp only [↓reduceIte]
            have h := hWr mulRes1 mulRes2
            exact ⟨trivial, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
            trivial, trivial, trivial⟩
        · simp [hBioOut, hBioDir, hBioMask, hQwMsk]
      · -- FENCE
        dsimp only [tv0V3StepWithMul]; rw [ho]
        simp only [hh1, hh2, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hPc,
          show (opcMiscM == opcLui) = false from rfl, show (opcMiscM == opcAuipc) = false from rfl,
          show (opcMiscM == opcJal) = false from rfl, show (opcMiscM == opcJalr) = false from rfl,
          show (opcMiscM == opcBranch) = false from rfl,
          show (opcMiscM == opcLoad) = false from rfl,
          show (opcMiscM == opcStore) = false from rfl,
          show (opcMiscM == opcOpImm) = false from rfl,
          show (opcMiscM == opcOp) = false from rfl, show (opcMiscM == opcMiscM) = true from rfl]
        cases (instrFunct3 instr == 0#3) <;> simp [hBioOut, hBioDir, hBioMask, hQwMsk]
  · have hh2 : s2.halted = true := hHalt ▸ hh1
    simp [tv0V3StepWithMul, hh1, hh2, hPc, hBioOut, hBioDir, hBioMask, hQwReq, hQwMsk]

/-- **T6 Constant-Time Noninterference for closed `tv0V3Step` (`<= std3`):**
Covers ALL RV32E ALU + `Zbb` + `MUL`/`MULH`/`MULHSU`/`MULHU` + `LUI`/`AUIPC`/`FENCE` ops. -/
theorem tv0V3Step_ct_noninterference
    (s1 s2 : Tv0ArchState) (instr : BitVec 32) (iv ic : Bool)
    (rdata : BitVec 32) (bioIn : BitVec 8) (cyc : BitVec 32)
    (hPc : s1.pc = s2.pc) (hHalt : s1.halted = s2.halted)
    (hBioOut : s1.bioOut = s2.bioOut) (hBioDir : s1.bioDir = s2.bioDir)
    (hBioMask : s1.bioMask = s2.bioMask) (hQwReq : s1.qwaitReq = s2.qwaitReq)
    (hQwMsk : s1.qwaitMsk = s2.qwaitMsk)
    (hOpc : instrOpcode instr = opcLui ∨ instrOpcode instr = opcAuipc ∨
            instrOpcode instr = opcOpImm ∨ instrOpcode instr = opcOp ∨
            instrOpcode instr = opcMiscM)
    (hRdGpr : isGprIdx (instrRd instr) = true) :
    let r1 := tv0V3Step s1 instr iv ic rdata bioIn cyc
    let r2 := tv0V3Step s2 instr iv ic rdata bioIn cyc
    r1.1.pc = r2.1.pc ∧ r1.1.halted = r2.1.halted ∧
    r1.1.bioOut = r2.1.bioOut ∧ r1.1.bioDir = r2.1.bioDir ∧
    r1.1.bioMask = r2.1.bioMask ∧ r1.1.qwaitReq = r2.1.qwaitReq ∧
    r1.1.qwaitMsk = r2.1.qwaitMsk ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 = r2.2.2 := by
  have h := tv0V3StepWithMul_ct_noninterference s1 s2 instr iv ic rdata bioIn cyc
    (rvMulEval ((instrFunct3 instr).extractLsb' 0 2)
      (readRegBio s1 bioIn cyc (instrRs1 instr)) (readRegBio s1 bioIn cyc (instrRs2 instr)))
    (rvMulEval ((instrFunct3 instr).extractLsb' 0 2)
      (readRegBio s2 bioIn cyc (instrRs1 instr)) (readRegBio s2 bioIn cyc (instrRs2 instr)))
    hPc hHalt hBioOut hBioDir hBioMask hQwReq hQwMsk hOpc hRdGpr
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

#assert_std3 bitrev32_getLsbD
#assert_std3 ctz32_eq_clz32_bitrev
#assert_std3 rol32_eq_or_shifts
#assert_std3 ror32_eq_or_shifts
#assert_std3 tv0V3StepWithMul_halt_absorbing
#assert_std3 tv0V3Step_halt_absorbing
#assert_std3 tv0V3StepWithMul_eq_v2_of_base
#assert_std3 tv0V3StepWithMul_ct_noninterference
#assert_std3 tv0V3Step_ct_noninterference

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.SpecV3
