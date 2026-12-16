/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-!
# RV32IM Pure Architectural ISA Specification (`Rv32im.Isa`)

Pure Lean 4 specification of the RISC-V RV32M Standard Extension for Integer Multiplication and
Division (`MUL`, `MULH`, `MULHSU`, `MULHU`, `DIV`, `DIVU`, `REM`, `REMU`, RISC-V Unprivileged
ISA Specification §7.1–§7.2) composing directly with merged `Rv32iSpec` (`e37debe24`).

Key properties proven (`<= std3`):
- Exact bijection `MulDivOp.{ofBv, toBv}` over all 8 `funct3` encodings (`0#3..7#3`).
- Explicit RISC-V §7.2 Table 7.1 semantics for division-by-zero (`DIV`/`DIVU` → `-1`/`2^32-1`,
  `REM`/`REMU` → dividend) and signed overflow (`INT_MIN / -1 = INT_MIN`, `INT_MIN % -1 = 0`).
- Fundamental Euclidean division identities (`b * divu + remu = a` and `b * div + rem = a` for all
  `b ≠ 0`, including `INT_MIN / -1` in 32-bit two's complement).
- Exact backward compatibility: on any non-RV32M instruction (`isMulDivInstr instr = false`),
  `rv32imStep` and `rv32imStepWithRst` equal `Rv32iSpec.Rv32iState.{step, stepWithRst}`.
- Preservation of the `x0 == 0` architectural invariant (`Rv32iState.wf`) across single steps and
  arbitrary traces.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.Isa

open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

/-- RV32M `funct7` field encoding (`0x01`, `7'b0000001`) under major opcode `OP = 0x33`. -/
def funct7MulDiv : BitVec 7 := 0x01#7

/-- RV32M multiply/divide operation selector covering all 8 standard M-extension instructions. -/
inductive MulDivOp where
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu

/-- Canonical 3-bit `funct3` hardware encoding of a `MulDivOp` (RISC-V Unprivileged Spec §7). -/
def MulDivOp.toBv (op : MulDivOp) : BitVec 3 :=
  MulDivOp.casesOn op 0#3 1#3 2#3 3#3 4#3 5#3 6#3 7#3

/-- Decode a 3-bit `funct3` encoding to a `MulDivOp`. -/
def MulDivOp.ofBv (f3 : BitVec 3) : MulDivOp :=
  if f3 == 1#3 then .mulh
  else if f3 == 2#3 then .mulhsu
  else if f3 == 3#3 then .mulhu
  else if f3 == 4#3 then .div
  else if f3 == 5#3 then .divu
  else if f3 == 6#3 then .rem
  else if f3 == 7#3 then .remu
  else .mul

/-- True iff `op` is one of the four multiply instructions (`MUL/MULH/MULHSU/MULHU`). -/
def MulDivOp.isMul (op : MulDivOp) : Bool :=
  MulDivOp.casesOn op true true true true false false false false

/-- True iff `op` is one of the four divide/remainder instructions (`DIV/DIVU/REM/REMU`). -/
def MulDivOp.isDivRem (op : MulDivOp) : Bool := !op.isMul

/-- RV32M pure 32-bit multiply/divide evaluation semantics per RISC-V Unprivileged Spec §7.1–§7.2:
- `MUL`: lower 32 bits of 64-bit product (`a * b`).
- `MULH`: upper 32 bits of signed × signed 64-bit product.
- `MULHSU`: upper 32 bits of signed `a` × unsigned `b` 64-bit product.
- `MULHU`: upper 32 bits of unsigned × unsigned 64-bit product.
- `DIV`: signed quotient rounded toward zero (`Int.tdiv`), with `x / 0 = -1` and
  `INT_MIN / -1 = INT_MIN`.
- `DIVU`: unsigned quotient (`Nat.div`), with `x /u 0 = 2^32 - 1`.
- `REM`: signed remainder (`Int.tmod`, sign of dividend), with `x % 0 = x` and
  `INT_MIN % -1 = 0`.
- `REMU`: unsigned remainder (`Nat.mod`), with `x %u 0 = x`. -/
def MulDivOp.eval (op : MulDivOp) (a b : BitVec 32) : BitVec 32 :=
  MulDivOp.casesOn op
    (a * b)
    (((a.signExtend 64) * (b.signExtend 64)).extractLsb' 32 32)
    (((a.signExtend 64) * (b.setWidth 64)).extractLsb' 32 32)
    (((a.setWidth 64) * (b.setWidth 64)).extractLsb' 32 32)
    (if b == 0#32 then 0xFFFFFFFF#32
     else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then 0x80000000#32
     else BitVec.ofInt 32 (Int.tdiv a.toInt b.toInt))
    (if b == 0#32 then 0xFFFFFFFF#32 else BitVec.ofNat 32 (a.toNat / b.toNat))
    (if b == 0#32 then a
     else if a == 0x80000000#32 && b == 0xFFFFFFFF#32 then 0#32
     else BitVec.ofInt 32 (Int.tmod a.toInt b.toInt))
    (if b == 0#32 then a else BitVec.ofNat 32 (a.toNat % b.toNat))

/-- Predicate recognizing an RV32M instruction (`opcode == OP (0x33)` and `funct7 == 0x01`). -/
@[inline] def isMulDivInstr (instr : BitVec 32) : Bool :=
  (instrOpcode instr == opcOp) && (instrFunct7 instr == funct7MulDiv)

/-- Decoded RV32IM instruction bundle extending `Rv32iSpec.DecodedInstr` with RV32M control. -/
structure DecodedRv32im where
  base     : DecodedInstr
  isMulDiv : Bool
  mulDivOp : MulDivOp

/-- Pure combinational RV32IM instruction decoder composing with `Rv32iSpec.decodeInstr`. -/
def decodeRv32im (instr : BitVec 32) : DecodedRv32im :=
  { base := decodeInstr instr
    isMulDiv := isMulDivInstr instr
    mulDivOp := MulDivOp.ofBv (instrFunct3 instr) }

/-- Encode an RV32M instruction `{0x01, rs2, rs1, op.toBv, rd, 0x33}`. -/
def encodeMulDiv (op : MulDivOp) (rs2 rs1 rd : BitVec 5) : BitVec 32 :=
  encodeR funct7MulDiv rs2 rs1 op.toBv rd opcOp

/-- Single-cycle RV32IM architectural execution step reusing `Rv32iState` and `Rv32iOut`. -/
def rv32imStep (s : Rv32iState) (instr : BitVec 32) : Rv32iState × Rv32iOut :=
  let d := decodeRv32im instr
  let rs1Val := readReg s.regs d.base.rs1
  let rs2Val := readReg s.regs d.base.rs2
  let aluB := if d.base.useImm then d.base.imm else rs2Val
  let aluRes := AluOp.eval d.base.aluOp rs1Val aluB
  let mulDivRes := MulDivOp.eval d.mulDivOp rs1Val rs2Val
  let execRes := if d.isMulDiv then mulDivRes else aluRes
  let brTaken := d.base.isBranch && BranchOp.eval d.base.branchOp rs1Val rs2Val
  let pcPlus4 := s.pc + 4#32
  let wbData :=
    if d.base.isLui then d.base.imm
    else if d.base.isAuipc then s.pc + d.base.imm
    else if d.base.isJal || d.base.isJalr then pcPlus4
    else execRes
  let nextPc :=
    if d.base.isJal then s.pc + d.base.imm
    else if d.base.isJalr then (rs1Val + d.base.imm) &&& ~~~1#32
    else if brTaken then s.pc + d.base.imm
    else pcPlus4
  let nextRegs := if d.base.regWe then writeReg s.regs d.base.rd wbData else s.regs
  let out : Rv32iOut :=
    { pc := s.pc, nextPc, aluOut := execRes, wbData, wbWe := d.base.regWe,
      wbRd := d.base.rd, branchTaken := brTaken }
  ({ pc := nextPc, regs := nextRegs }, out)

/-- Synchronous-reset RV32IM architectural step matching the sequential `QSeqModule` ports. -/
def rv32imStepWithRst (s : Rv32iState) (rst : Bool) (instr : BitVec 32) :
    Rv32iState × Rv32iOut :=
  if rst then
    (Rv32iState.init,
      { pc := s.pc, nextPc := 0#32, aluOut := 0#32, wbData := 0#32,
        wbWe := false, wbRd := 0#5, branchTaken := false })
  else rv32imStep s instr

/-- Execute a list of `(rst, instr)` cycles under RV32IM semantics from initial state `s0`. -/
def rv32imRunTrace (s0 : Rv32iState) : List (Bool × BitVec 32) → Rv32iState × List Rv32iOut
  | [] => (s0, [])
  | hd :: rest =>
      let p1 := rv32imStepWithRst s0 hd.1 hd.2
      let pf := rv32imRunTrace p1.1 rest
      (pf.1, p1.2 :: pf.2)

/-! ## Strict Full RV32IM ISA: Memory Model, Exact Decoder, & Precise Traps -/

/-- Strict decoded RV32IM instruction bundle composing `StrictDecodedRv32i` with RV32M control. -/
structure StrictDecodedRv32im where
  base     : StrictDecodedRv32i
  isMulDiv : Bool
  mulDivOp : MulDivOp

/-- Strict RV32IM decoder: accepts all legal RV32I instructions plus all 8 RV32M `MUL/DIV/REM`
instructions (`opcode = 0x33, funct7 = 0x01`), rejecting all illegal `funct7`/`funct3`/opcodes
with `isIllegal = true` and `regWe = false`. -/
def decodeRv32imStrict (instr : BitVec 32) : StrictDecodedRv32im :=
  let b := decodeRv32iStrict instr
  let isM := isMulDivInstr instr
  let base' : StrictDecodedRv32i :=
    if isM then { b with isIllegal := false, regWe := instrRd instr != 0#5 } else b
  { base := base', isMulDiv := isM, mulDivOp := MulDivOp.ofBv (instrFunct3 instr) }

/-- Full strict single-cycle RV32IM execution step with byte-addressed memory and precise traps
(instruction/load/store misalignment, illegal instruction, `ECALL`, `EBREAK`). -/
def rv32imFullStep (s : Rv32FullState) (instr : BitVec 32) : Rv32FullState × Rv32FullOut :=
  let d := decodeRv32imStrict instr
  let rs1Val := readReg s.regs d.base.rs1
  let rs2Val := readReg s.regs d.base.rs2
  let aluB := if d.base.useImm then d.base.imm else rs2Val
  let aluRes := AluOp.eval d.base.aluOp rs1Val aluB
  let mulDivRes := MulDivOp.eval d.mulDivOp rs1Val rs2Val
  let execRes := if d.isMulDiv then mulDivRes else aluRes
  let brTaken := d.base.isBranch && BranchOp.eval d.base.branchOp rs1Val rs2Val
  let pcPlus4 := s.pc + 4#32
  let memAddr := rs1Val + d.base.imm
  let memWidth : BitVec 2 := d.base.memFunct3.extractLsb' 0 2
  let jalTgt := s.pc + d.base.imm
  let jalrTgt := (rs1Val + d.base.imm) &&& ~~~1#32
  let rawNextPc :=
    if d.base.isJal then jalTgt
    else if d.base.isJalr then jalrTgt
    else if brTaken then jalTgt
    else pcPlus4
  let pcMisaligned := s.pc.extractLsb' 0 2 != 0#2
  let loadMisaligned := d.base.isLoad && memAddrMisaligned memWidth memAddr
  let storeMisaligned := d.base.isStore && memAddrMisaligned memWidth memAddr
  let tgtMisaligned :=
    (d.base.isJal || d.base.isJalr || brTaken) && (rawNextPc.extractLsb' 0 2 != 0#2)
  let trap :=
    pcMisaligned || d.base.isIllegal || d.base.isEcall || d.base.isEbreak ||
    loadMisaligned || storeMisaligned || tgtMisaligned
  let trapCause : BitVec 4 :=
    if pcMisaligned then mcauseInstrAddrMisaligned
    else if d.base.isIllegal then mcauseIllegalInstr
    else if d.base.isEcall then mcauseEcallM
    else if d.base.isEbreak then mcauseBreakpoint
    else if loadMisaligned then mcauseLoadAddrMisaligned
    else if storeMisaligned then mcauseStoreAddrMisaligned
    else if tgtMisaligned then mcauseInstrAddrMisaligned
    else 0#4
  let trapVal : BitVec 32 :=
    if pcMisaligned then s.pc
    else if d.base.isIllegal then instr
    else if d.base.isEcall then 0#32
    else if d.base.isEbreak then s.pc
    else if loadMisaligned || storeMisaligned then memAddr
    else if tgtMisaligned then rawNextPc
    else 0#32
  let loadData := memLoadExtract d.base.memFunct3 (readWord s.mem memAddr)
  let wbData :=
    if d.base.isLui then d.base.imm
    else if d.base.isAuipc then s.pc + d.base.imm
    else if d.base.isJal || d.base.isJalr then pcPlus4
    else if d.base.isLoad then loadData
    else execRes
  let effRegWe := !trap && d.base.regWe
  let effMemReq := !trap && (d.base.isLoad || d.base.isStore)
  let effMemWe := !trap && d.base.isStore
  let nextPc := if trap then s.mtvec else rawNextPc
  let nextRegs := if effRegWe then writeReg s.regs d.base.rd wbData else s.regs
  let nextMem := if effMemWe then memStoreWrite s.mem memWidth memAddr rs2Val else s.mem
  let nextMepc := if trap then s.pc else s.mepc
  let nextMcause := if trap then trapCause else s.mcause
  let nextMtval := if trap then trapVal else s.mtval
  let out : Rv32FullOut :=
    { pc := s.pc, nextPc, aluOut := execRes, wbData, wbWe := effRegWe, wbRd := d.base.rd,
      branchTaken := !trap && brTaken, memReq := effMemReq, memWe := effMemWe, memAddr,
      memWData := rs2Val, memWidth, trap, trapCause, trapVal }
  ({ pc := nextPc, regs := nextRegs, mem := nextMem, mtvec := s.mtvec,
     mepc := nextMepc, mcause := nextMcause, mtval := nextMtval, trapped := trap }, out)

/-- Full single-cycle RV32IM fetch-execute step reading the instruction word from `s.mem`. -/
def rv32imFullStepFetch (s : Rv32FullState) : Rv32FullState × Rv32FullOut :=
  rv32imFullStep s (fetchInstr s.mem s.pc)

/-- Synchronous-reset full RV32IM fetch-execute step (preserving `mem` and `mtvec` on reset). -/
def rv32imFullStepFetchWithRst (s : Rv32FullState) (rst : Bool) : Rv32FullState × Rv32FullOut :=
  if rst then (Rv32FullState.init s.mem s.mtvec, Rv32FullOut.resetOut s.pc)
  else rv32imFullStepFetch s

/-- Execute a list of `rst` cycles under full memory-backed RV32IM fetch-execute semantics. -/
def rv32imFullRunFetchTrace (s0 : Rv32FullState) : List Bool → Rv32FullState × List Rv32FullOut
  | [] => (s0, [])
  | rst :: rest =>
      let p1 := rv32imFullStepFetchWithRst s0 rst
      let pf := rv32imFullRunFetchTrace p1.1 rest
      (pf.1, p1.2 :: pf.2)

end LeanQbe.T.Examples.Quartz.Rv32im.Isa
end

public section

namespace LeanQbe.T.Examples.Quartz.Rv32im.Isa

open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec

theorem mulDivOp_ofBv_toBv (op : MulDivOp) : MulDivOp.ofBv op.toBv = op := by cases op <;> rfl

deriving instance DecidableEq for MulDivOp
def MulDivOp.reprPrec (op : MulDivOp) (_ : Nat) : Std.Format :=
  MulDivOp.casesOn op "MulDivOp.mul" "MulDivOp.mulh" "MulDivOp.mulhsu" "MulDivOp.mulhu"
    "MulDivOp.div" "MulDivOp.divu" "MulDivOp.rem" "MulDivOp.remu"
def MulDivOp.default : MulDivOp := .mul
instance instReprMulDivOp : Repr MulDivOp := ⟨MulDivOp.reprPrec⟩
instance instInhabitedMulDivOp : Inhabited MulDivOp := ⟨MulDivOp.default⟩

private theorem decRv32im_iff (a b : DecodedRv32im) :
    (a.base = b.base ∧ a.isMulDiv = b.isMulDiv ∧ a.mulDivOp = b.mulDivOp) ↔ a = b := by
  cases a; cases b; dsimp only
  exact ⟨fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

def DecodedRv32im.decEq (a b : DecodedRv32im) : Decidable (a = b) :=
  decidable_of_iff _ (decRv32im_iff a b)
def DecodedRv32im.reprPrec (d : DecodedRv32im) (p : Nat) : Std.Format :=
  Repr.addAppParen s!"DecodedRv32im({reprStr d.base},{d.isMulDiv},{reprStr d.mulDivOp})" p
def DecodedRv32im.default : DecodedRv32im :=
  { base := DecodedInstr.default, isMulDiv := false, mulDivOp := .mul }
instance instDecidableEqDecodedRv32im : DecidableEq DecodedRv32im := DecodedRv32im.decEq
instance instReprDecodedRv32im : Repr DecodedRv32im := ⟨DecodedRv32im.reprPrec⟩
instance instInhabitedDecodedRv32im : Inhabited DecodedRv32im := ⟨DecodedRv32im.default⟩

private theorem strictDecRv32im_iff (a b : StrictDecodedRv32im) :
    (a.base = b.base ∧ a.isMulDiv = b.isMulDiv ∧ a.mulDivOp = b.mulDivOp) ↔ a = b := by
  cases a; cases b; dsimp only
  exact ⟨fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

def StrictDecodedRv32im.decEq (a b : StrictDecodedRv32im) : Decidable (a = b) :=
  decidable_of_iff _ (strictDecRv32im_iff a b)
def StrictDecodedRv32im.reprPrec (d : StrictDecodedRv32im) (p : Nat) : Std.Format :=
  Repr.addAppParen s!"StrictDecodedRv32im({reprStr d.base},{d.isMulDiv},{reprStr d.mulDivOp})" p
def StrictDecodedRv32im.default : StrictDecodedRv32im :=
  { base := StrictDecodedRv32i.default, isMulDiv := false, mulDivOp := .mul }
instance instDecidableEqStrictDecodedRv32im : DecidableEq StrictDecodedRv32im :=
  StrictDecodedRv32im.decEq
instance instReprStrictDecodedRv32im : Repr StrictDecodedRv32im := ⟨StrictDecodedRv32im.reprPrec⟩
instance instInhabitedStrictDecodedRv32im : Inhabited StrictDecodedRv32im :=
  ⟨StrictDecodedRv32im.default⟩

private theorem forall_bv3 (P : BitVec 3 → Bool)
    (h : (List.finRange 8).all (fun f => P (BitVec.ofFin f)) = true) :
    ∀ x : BitVec 3, P x = true := by
  intro x; cases x with | ofFin f => exact List.all_eq_true.mp h f (List.mem_finRange f)

theorem mulDivOp_toBv_ofBv (f3 : BitVec 3) : (MulDivOp.ofBv f3).toBv = f3 :=
  beq_iff_eq.mp (forall_bv3 (fun v => (MulDivOp.ofBv v).toBv == v) (by decide) f3)

theorem mulDivOp_isDivRem_eq_bit2 (f3 : BitVec 3) :
    (MulDivOp.ofBv f3).isDivRem = (f3.extractLsb' 2 1 != 0#1) :=
  beq_iff_eq.mp (forall_bv3
    (fun v => (MulDivOp.ofBv v).isDivRem == (v.extractLsb' 2 1 != 0#1)) (by decide) f3)

private theorem bv32_lt_pow64 (x : BitVec 32) : x.toNat < 2 ^ 64 :=
  Nat.lt_trans x.isLt (by decide)

theorem mul_eq_low32_mul64_unsigned (a b : BitVec 32) :
    MulDivOp.eval .mul a b = ((a.setWidth 64) * (b.setWidth 64)).extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [MulDivOp.eval, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.shiftRight_zero, Nat.mod_eq_of_lt (bv32_lt_pow64 a), Nat.mod_eq_of_lt (bv32_lt_pow64 b)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem mul_eq_low32_mul64_signed (a b : BitVec 32) :
    MulDivOp.eval .mul a b = ((a.signExtend 64) * (b.signExtend 64)).extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [MulDivOp.eval, BitVec.extractLsb'_toNat, BitVec.toNat_mul, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  have hmod (x : BitVec 32) : (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
    have h1 : (x.signExtend 64).setWidth 32 = x :=
      BitVec.eq_of_getLsbD_eq fun i hi => by
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
          Nat.lt_trans hi (by decide : 32 < 64), decide_true, Bool.true_and, ↓reduceIte]
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat h1
  rw [Nat.mul_mod (a.signExtend 64).toNat (b.signExtend 64).toNat, hmod a, hmod b]

theorem mulhu_eq_nat_div (a b : BitVec 32) :
    MulDivOp.eval .mulhu a b = BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [MulDivOp.eval, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (bv32_lt_pow64 a), Nat.mod_eq_of_lt (bv32_lt_pow64 b)]
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have hle := Nat.mul_le_mul (Nat.le_sub_one_of_lt a.isLt) (Nat.le_sub_one_of_lt b.isLt)
    exact Nat.lt_of_le_of_lt hle (by decide)
  rw [Nat.mod_eq_of_lt hprod]

theorem div_by_zero (a : BitVec 32) : MulDivOp.eval .div a 0#32 = 0xFFFFFFFF#32 := rfl
theorem divu_by_zero (a : BitVec 32) : MulDivOp.eval .divu a 0#32 = 0xFFFFFFFF#32 := rfl
theorem rem_by_zero (a : BitVec 32) : MulDivOp.eval .rem a 0#32 = a := rfl
theorem remu_by_zero (a : BitVec 32) : MulDivOp.eval .remu a 0#32 = a := rfl
theorem div_overflow_int_min :
    MulDivOp.eval .div 0x80000000#32 0xFFFFFFFF#32 = 0x80000000#32 := rfl
theorem rem_overflow_int_min :
    MulDivOp.eval .rem 0x80000000#32 0xFFFFFFFF#32 = 0#32 := rfl

theorem divu_remu_identity (a b : BitVec 32) (hb : b ≠ 0#32) :
    b * MulDivOp.eval .divu a b + MulDivOp.eval .remu a b = a ∧
    (MulDivOp.eval .remu a b).ult b = true := by
  have hb0 : (b == 0#32) = false := beq_false_of_ne hb
  have hbPos : 0 < b.toNat :=
    Nat.pos_of_ne_zero fun h => hb (BitVec.eq_of_toNat_eq (by simpa using h))
  simp only [MulDivOp.eval, hb0, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hq : a.toNat / b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    have hr : a.toNat % b.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ hbPos) b.isLt
    have hmul : b.toNat * (a.toNat / b.toNat) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.mul_div_le a.toNat b.toNat) a.isLt
    rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hmul,
      Nat.div_add_mod a.toNat b.toNat, Nat.mod_eq_of_lt a.isLt]
  · simp only [BitVec.ult, BitVec.toNat_ofNat]
    have hr : a.toNat % b.toNat < b.toNat := Nat.mod_lt _ hbPos
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hr b.isLt)]
    exact decide_eq_true hr

theorem div_rem_identity (a b : BitVec 32) (hb : b ≠ 0#32) :
    b * MulDivOp.eval .div a b + MulDivOp.eval .rem a b = a := by
  have hb0 : (b == 0#32) = false := beq_false_of_ne hb
  simp only [MulDivOp.eval, hb0, Bool.false_eq_true, ↓reduceIte]
  by_cases hov : a == 0x80000000#32 && b == 0xFFFFFFFF#32
  · simp only [hov, ↓reduceIte]
    have ⟨ha, hb1⟩ := (Bool.and_eq_true _ _).mp hov
    rw [beq_iff_eq.mp ha, beq_iff_eq.mp hb1]; decide
  · simp only [hov, Bool.false_eq_true, ↓reduceIte]
    have h1 : b = BitVec.ofInt 32 b.toInt := (BitVec.ofInt_toInt (x := b)).symm
    calc
      b * BitVec.ofInt 32 (a.toInt.tdiv b.toInt) + BitVec.ofInt 32 (a.toInt.tmod b.toInt)
          = BitVec.ofInt 32 b.toInt * BitVec.ofInt 32 (a.toInt.tdiv b.toInt) +
              BitVec.ofInt 32 (a.toInt.tmod b.toInt) := by rw [← h1]
      _ = BitVec.ofInt 32 (b.toInt * a.toInt.tdiv b.toInt + a.toInt.tmod b.toInt) := by
          rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
      _ = BitVec.ofInt 32 a.toInt := by rw [Int.mul_tdiv_add_tmod]
      _ = a := BitVec.ofInt_toInt

theorem decodeRv32im_encodeMulDiv (op : MulDivOp) (rs2 rs1 rd : BitVec 5) :
    let d := decodeRv32im (encodeMulDiv op rs2 rs1 rd)
    d.isMulDiv = true ∧ d.mulDivOp = op ∧ d.base.rs1 = rs1 ∧ d.base.rs2 = rs2 ∧
    d.base.rd = rd ∧ d.base.regWe = (rd != 0#5) ∧ d.base.useImm = false ∧
    d.base.isBranch = false ∧ d.base.isLui = false ∧ d.base.isAuipc = false ∧
    d.base.isJal = false ∧ d.base.isJalr = false := by
  have ⟨hopc, hrd, hf3, hrs1, hrs2, hf7⟩ := decode_encodeR_fields funct7MulDiv rs2 rs1 op.toBv rd
  dsimp only [decodeRv32im, encodeMulDiv, isMulDivInstr, decodeInstr]
  rw [hopc, hrd, hf3, hrs1, hrs2, hf7, mulDivOp_ofBv_toBv]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeRv32im_of_false (instr : BitVec 32) (h : isMulDivInstr instr = false) :
    decodeRv32im instr =
      { base := decodeInstr instr, isMulDiv := false,
        mulDivOp := MulDivOp.ofBv (instrFunct3 instr) } := by
  dsimp only [decodeRv32im]; rw [h]

theorem rv32imStep_nonMulDiv_eq_rv32i (s : Rv32iState) (instr : BitVec 32)
    (h : isMulDivInstr instr = false) : rv32imStep s instr = s.step instr := by
  unfold rv32imStep; rw [decodeRv32im_of_false instr h]; rfl

theorem rv32imStepWithRst_nonMulDiv_eq_rv32i (s : Rv32iState) (rst : Bool) (instr : BitVec 32)
    (h : isMulDivInstr instr = false) :
    rv32imStepWithRst s rst instr = s.stepWithRst rst instr := by
  cases rst
  · exact rv32imStep_nonMulDiv_eq_rv32i s instr h
  · rfl

theorem rv32imRunTrace_rv32i_compat (s0 : Rv32iState) (tr : List (Bool × BitVec 32))
    (h : ∀ p ∈ tr, isMulDivInstr p.2 = false) :
    rv32imRunTrace s0 tr = Rv32iState.runTrace s0 tr := by
  induction tr generalizing s0 with
  | nil => rfl
  | cons hd tl ih =>
      have hhd : isMulDivInstr hd.2 = false := h hd (List.Mem.head tl)
      have htl : ∀ p ∈ tl, isMulDivInstr p.2 = false := fun p hp => h p (List.Mem.tail _ hp)
      dsimp only [rv32imRunTrace, Rv32iState.runTrace]
      rw [rv32imStepWithRst_nonMulDiv_eq_rv32i s0 hd.1 hd.2 hhd, ih _ htl]

private theorem ite_writeReg_zero (c : Bool) (regs : Fin 32 → BitVec 32) (rd : BitVec 5)
    (v : BitVec 32) (h : regs 0 = 0#32) : (if c then writeReg regs rd v else regs) 0 = 0#32 := by
  cases c
  · exact h
  · exact (writeReg_zero regs rd v).trans h

theorem rv32imStep_preserves_wf {s : Rv32iState} (hwf : s.wf) (instr : BitVec 32) :
    (rv32imStep s instr).1.wf :=
  ite_writeReg_zero _ s.regs _ _ hwf

theorem rv32imStepWithRst_preserves_wf {s : Rv32iState} (hwf : s.wf) (rst : Bool)
    (instr : BitVec 32) : (rv32imStepWithRst s rst instr).1.wf := by
  cases rst
  · exact rv32imStep_preserves_wf hwf instr
  · exact Rv32iState.init_wf

theorem rv32imRunTrace_preserves_wf {s0 : Rv32iState} (hwf : s0.wf)
    (trace : List (Bool × BitVec 32)) : (rv32imRunTrace s0 trace).1.wf := by
  induction trace generalizing s0 with
  | nil => exact hwf
  | cons hd _ ih => exact ih (rv32imStepWithRst_preserves_wf hwf hd.1 hd.2)

theorem decodeRv32imStrict_encodeMulDiv (op : MulDivOp) (rs2 rs1 rd : BitVec 5) :
    let d := decodeRv32imStrict (encodeMulDiv op rs2 rs1 rd)
    d.isMulDiv = true ∧ d.mulDivOp = op ∧ d.base.isIllegal = false ∧
    d.base.regWe = (rd != 0#5) ∧ d.base.rd = rd ∧ d.base.rs1 = rs1 ∧ d.base.rs2 = rs2 := by
  have ⟨hopc, hrd, hf3, hrs1, hrs2, hf7⟩ := decode_encodeR_fields funct7MulDiv rs2 rs1 op.toBv rd
  have hm : isMulDivInstr (encodeMulDiv op rs2 rs1 rd) = true := by
    dsimp only [encodeMulDiv, isMulDivInstr]; rw [hopc, hf7]; rfl
  dsimp only [decodeRv32imStrict]
  rw [hm]
  dsimp only [encodeMulDiv, decodeRv32iStrict]
  rw [hrd, hf3, hrs1, hrs2, mulDivOp_ofBv_toBv]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem decodeRv32imStrict_illegal_op_f7 (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) :
    let d := decodeRv32imStrict (encodeR 0x02#7 rs2 rs1 f3 rd opcOp)
    d.base.isIllegal = true ∧ d.isMulDiv = false ∧ d.base.regWe = false := by
  have ⟨hopc, _, _, _, _, hf7⟩ := decode_encodeR_fields 0x02#7 rs2 rs1 f3 rd
  have hm : isMulDivInstr (encodeR 0x02#7 rs2 rs1 f3 rd opcOp) = false := by
    dsimp only [isMulDivInstr]; rw [hopc, hf7]; rfl
  have hb := decodeRv32iStrict_illegal_op_f7 rs2 rs1 f3 rd
  dsimp only [decodeRv32imStrict]; rw [hm]
  exact ⟨hb.1, rfl, hb.2⟩

private theorem extract_append_lo {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (x ++ y).extractLsb' 0 m = y := by
  ext i hi; simp [BitVec.getLsbD_append, hi]

theorem decodeRv32imStrict_illegal_branch_f3 (imm13 : BitVec 13) (rs2 rs1 : BitVec 5)
    (f3 : BitVec 3) (hf3Bad : f3 = 2#3 ∨ f3 = 3#3) :
    let d := decodeRv32imStrict (encodeB imm13 rs2 rs1 f3 opcBranch)
    d.base.isIllegal = true ∧ d.isMulDiv = false ∧ d.base.isBranch = false := by
  have hopc : instrOpcode (encodeB imm13 rs2 rs1 f3 opcBranch) = opcBranch :=
    extract_append_lo _ _
  have hm : isMulDivInstr (encodeB imm13 rs2 rs1 f3 opcBranch) = false := by
    dsimp only [isMulDivInstr]; rw [hopc]; rfl
  have hb := decodeRv32iStrict_illegal_branch_f3 imm13 rs2 rs1 f3 hf3Bad
  dsimp only [decodeRv32imStrict]; rw [hm]
  exact ⟨hb.1, rfl, hb.2⟩

theorem decodeRv32imStrict_illegal_jalr_f3 (imm12 : BitVec 12) (rs1 rd : BitVec 5)
    (f3 : BitVec 3) (hf3Nz : f3 ≠ 0#3) :
    let d := decodeRv32imStrict (encodeI imm12 rs1 f3 rd opcJalr)
    d.base.isIllegal = true ∧ d.isMulDiv = false ∧ d.base.isJalr = false ∧
      d.base.regWe = false := by
  have hopc : instrOpcode (encodeI imm12 rs1 f3 rd opcJalr) = opcJalr :=
    extract_append_lo _ _
  have hm : isMulDivInstr (encodeI imm12 rs1 f3 rd opcJalr) = false := by
    dsimp only [isMulDivInstr]; rw [hopc]; rfl
  have hb := decodeRv32iStrict_illegal_jalr_f3 imm12 rs1 rd f3 hf3Nz
  dsimp only [decodeRv32imStrict]; rw [hm]
  exact ⟨hb.1, rfl, hb.2.1, hb.2.2⟩

private theorem decodeRv32imStrict_of_false (instr : BitVec 32) (h : isMulDivInstr instr = false) :
    decodeRv32imStrict instr =
      { base := decodeRv32iStrict instr, isMulDiv := false,
        mulDivOp := MulDivOp.ofBv (instrFunct3 instr) } := by
  dsimp only [decodeRv32imStrict]; simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem rv32imFullStep_nonMulDiv_eq_rv32iFull (s : Rv32FullState) (instr : BitVec 32)
    (h : isMulDivInstr instr = false) : rv32imFullStep s instr = s.step instr := by
  unfold rv32imFullStep; rw [decodeRv32imStrict_of_false instr h]; rfl

theorem rv32imFullStep_preserves_wf {s : Rv32FullState} (hwf : s.wf) (instr : BitVec 32) :
    (rv32imFullStep s instr).1.wf :=
  ite_writeReg_zero _ s.regs _ _ hwf

theorem rv32imFullStepFetchWithRst_preserves_wf {s : Rv32FullState} (hwf : s.wf) (rst : Bool) :
    (rv32imFullStepFetchWithRst s rst).1.wf := by
  cases rst
  · exact rv32imFullStep_preserves_wf hwf (fetchInstr s.mem s.pc)
  · exact Rv32FullState.init_wf s.mem s.mtvec

theorem rv32imFullRunFetchTrace_preserves_wf {s0 : Rv32FullState} (hwf : s0.wf)
    (trace : List Bool) : (rv32imFullRunFetchTrace s0 trace).1.wf := by
  induction trace generalizing s0 with
  | nil => exact hwf
  | cons rst _ ih => exact ih (rv32imFullStepFetchWithRst_preserves_wf hwf rst)

theorem rv32imFullStep_trap_no_side_effects (s : Rv32FullState) (instr : BitVec 32)
    (htrap : (rv32imFullStep s instr).2.trap = true) :
    (rv32imFullStep s instr).1.regs = s.regs ∧
    (rv32imFullStep s instr).1.mem = s.mem ∧
    (rv32imFullStep s instr).1.pc = s.mtvec ∧
    (rv32imFullStep s instr).1.mepc = s.pc ∧
    (rv32imFullStep s instr).1.mcause = (rv32imFullStep s instr).2.trapCause ∧
    (rv32imFullStep s instr).2.wbWe = false ∧
    (rv32imFullStep s instr).2.memWe = false := by
  dsimp only [rv32imFullStep] at htrap ⊢
  rw [htrap]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Quartz.Rv32im.Isa
end
