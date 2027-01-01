/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Layout
public import LeanQbe.T.Arm64.AsmV2.Encode
public import LeanQbe.T.Native.Spec

/-!
# Direct Verified AArch64 `LQB0 -> sfiWrap -> MachineBytes` Lowering (`JitA64.Lower`)

Option J-A direct compiler from `LQB0` (`FlatMod0`) straight into `Arm64/AsmV2` instructions and
machine bytes (zero QBE IR, zero translation-validation checker, zero literal pools, zero label
fixup tables):

- **Fixed AAPCS64 Pinned State Registers** (saved once in 48-byte entry frame, restored on both
  `L_ok` and `L_trap` epilogues; `X18` and `X24..X29` are never touched):
  - `X19`: `arenaBase` (host pointer to contiguous `[in | out | scr]` linear arena `scrBufs[0]`)
  - `X20`: `arenaLen` (`inLen + m.outLen + scrLen`)
  - `X21`: `frameBase` (host pointer to `[status(8) | reserved(8) | frames...]` in `scrBufs[1]`)
  - `X22`: `fp` (current call frame pointer `frameBase + 16 + depth * 2048`)
  - `X23`: `remDepth` (remaining `LQB0` call depth, initialized to `m.maxDepth`)
- **Frame Layout (`2048` bytes = `256` 64-bit slots per call depth)**:
  - `[fp + 8 * r]` (`0 ≤ r < 255`): virtual `LQB0` register `r`
  - `[fp + 2040]`: saved return link register `X30`
- **All 30 `LQB0` Opcodes (`0..29`)** lowered deterministically with constant per-opcode Arm64
  instruction lengths and 26-bit PC-relative branch deltas (`±33M` instructions).
- References `Lqb0.lqb0Magic` symbolically via `decodeMod0` (never hardcodes magic constants).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Native
open Kraken.AArch64

@[expose] public section

/-! ## 1. Fixed Layout, ABI, & Status Constants -/

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (jitStatusOk jitStatusTrap jitStatusOutOfFuel jitFrameWords jitFrameBytes jitFrameLrSlot
   jitFrameLrOff jitFrameHdrWords jitFrameHdrBytes jitEntrySym jitFrameBufWords jitFrameBufBytes)

abbrev jitStackBound : Nat := 64
abbrev jitFuelPrefixLen : Nat := 3
abbrev jitEntryStubLen : Nat := 64
abbrev jitOkIdx : Nat := 39
abbrev jitTrapIdx : Nat := 46
abbrev jitOofIdx : Nat := 55
abbrev jitFnPrologueLen : Nat := 8
abbrev jitMaxInstrs : Nat := 2 ^ 25

/-! ## 2. Exact AArch64 Instruction Builders (Zero Literal Pools, Zero `X18`) -/

/-- Shifted-register operand with zero shift (`Xm, LSL #0`). -/
def sh0 (r : XRegOrXzr) : ShiftRegExpr .W64 :=
  { reg := .low r .W64, amount := 0, shift := .LSL }

/-- Base-plus-unsigned-offset address expression `[base, #off]` (no writeback). -/
def addrOff (base : XRegOrSp) (off : Nat) : AddrExpr :=
  { base := base, off := .imm { imm := .int64 (Int64.ofNat off), index := none } }

/-- Unsigned 12-bit immediate operand `#imm` (`LSL #0`). -/
def imm12 (n : Nat) : ExtOrImmReg :=
  .imm { imm := .int64 (Int64.ofNat n), shift := .S0 }

/-- Signed PC-relative byte delta from instruction index `fromIdx` to `toIdx`. -/
def relDelta (fromIdx toIdx : Nat) : ConstExpr :=
  .int64 (Int64.ofInt (4 * ((toIdx : Int) - (fromIdx : Int))))

/-- Signed constant byte offset `delta` for local relative branches. -/
def relBytes (delta : Int) : ConstExpr :=
  .int64 (Int64.ofInt delta)

def iMovz (rd : XReg) (imm16 : Nat) (sh : MovShift .W64 := .LSL0) : Instr :=
  ⟨.W64, .MOVZ (.low (.reg rd) .W64) (.int64 (Int64.ofNat imm16)) sh⟩

def iMovk (rd : XReg) (imm16 : Nat) (sh : MovShift .W64) : Instr :=
  ⟨.W64, .MOVK (.low (.reg rd) .W64) (.int64 (Int64.ofNat imm16)) sh⟩

def iAddImm (rd rn : XRegOrSp) (n : Nat) : Instr :=
  ⟨.W64, .ADD_e (.low rd .W64) (.low rn .W64) (imm12 n)⟩

def iSubImm (rd rn : XRegOrSp) (n : Nat) : Instr :=
  ⟨.W64, .SUB_e (.low rd .W64) (.low rn .W64) (imm12 n)⟩

def iMovReg (rd rm : XReg) : Instr :=
  ⟨.W64, .ORR_s (.low (.reg rd) .W64) (.low .XZR .W64) (sh0 (.reg rm))⟩

def iAddReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .ADD_s (.low (.reg rd) .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iSubReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .SUB_s (.low (.reg rd) .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iSubsReg (rd : XRegOrXzr) (rn rm : XReg) : Instr :=
  ⟨.W64, .SUBS_s (.low rd .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iMulReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .MADD (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)
    (.low .XZR .W64)⟩

def iUdivReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .UDIV (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)⟩

def iMsubReg (rd rn rm ra : XReg) : Instr :=
  ⟨.W64, .MSUB (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)
    (.low (.reg ra) .W64)⟩

def iAndReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .AND_s (.low (.reg rd) .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iOrrReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .ORR_s (.low (.reg rd) .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iEorReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .EOR_s (.low (.reg rd) .W64) (.low (.reg rn) .W64) (sh0 (.reg rm))⟩

def iLslvReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .LSLV (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)⟩

def iLsrvReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .LSRV (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)⟩

def iAsrvReg (rd rn rm : XReg) : Instr :=
  ⟨.W64, .ASRV (.low (.reg rd) .W64) (.low (.reg rn) .W64) (.low (.reg rm) .W64)⟩

def iCset (rd : XReg) (invCond : CondCode) : Instr :=
  ⟨.W64, .CSINC (.low (.reg rd) .W64) (.low .XZR .W64) (.low .XZR .W64) invCond⟩

def iLdr64 (rt : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W64, .LDR (.low (.reg rt) .W64) (.addr (addrOff base off))⟩

def iStr64 (rt : XRegOrXzr) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W64, .STR (.low rt .W64) (addrOff base off)⟩

def iLdr32 (rt : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W32, .LDR (.low (.reg rt) .W32) (.addr (addrOff base off))⟩

def iStr32 (rt : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W32, .STR (.low (.reg rt) .W32) (addrOff base off)⟩

def iLdrb (rt : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W32, .LDRB (.low (.reg rt) .W32) (addrOff base off)⟩

def iStrb (rt : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W32, .STRB (.low (.reg rt) .W32) (addrOff base off)⟩

def iStp64 (rt1 rt2 : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W64, .STP (.low (.reg rt1) .W64) (.low (.reg rt2) .W64) (addrOff base off)⟩

def iLdp64 (rt1 rt2 : XReg) (base : XRegOrSp) (off : Nat) : Instr :=
  ⟨.W64, .LDP (.low (.reg rt1) .W64) (.low (.reg rt2) .W64) (addrOff base off)⟩

def iB (tgt : ConstExpr) : Instr :=
  ⟨.W64, .B tgt⟩

def iBl (tgt : ConstExpr) : Instr :=
  ⟨.W64, .BL tgt⟩

def iBcond (cc : CondCode) (tgt : ConstExpr) : Instr :=
  ⟨.W64, .B_cond cc tgt⟩

def iCbz (rt : XReg) (tgt : ConstExpr) : Instr :=
  ⟨.W64, .CBZ (.low (.reg rt) .W64) tgt⟩

def iCbnz (rt : XReg) (tgt : ConstExpr) : Instr :=
  ⟨.W64, .CBNZ (.low (.reg rt) .W64) tgt⟩

def iRet : Instr :=
  ⟨.W64, .RET (.low (.reg .X30) .W64)⟩

/-! ## 3. Exact Deterministic Instruction-Count & Offset Layout -/

/-- Exact number of AArch64 instructions in the lowered body of `ins` (excluding the 3-instruction
per-step fuel prefix). -/
def instrBodyArmLen (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .constLo => 3
  | .constHi => 4
  | .mov => 2
  | .binOp =>
    if ins.op == opUmod || ins.op == opCeq || ins.op == opCult || ins.op == opCslt then 5
    else 4
  | .load => 4
  | .store => 4
  | .jmp => 1
  | .jnz => 3
  | .call => 16
  | .ret => 3
  | .checkMem => 9
  | .checkDepth => 2
  | .trap | .bad => 1

/-- Exact number of AArch64 instructions emitted for a single `LQB0` instruction `ins`
(3-instruction runtime fuel check/decrement prefix + opcode body). -/
def instrArmLen (ins : Instr0) : Nat :=
  jitFuelPrefixLen + instrBodyArmLen ins

/-- Total AArch64 instruction count for a list of `LQB0` instructions. -/
def codeArmLen : List Instr0 → Nat
  | [] => 0
  | ins :: rest => instrArmLen ins + codeArmLen rest

/-- Total AArch64 instruction count for one lowered `FlatFn0` (prologue + body). -/
def fnArmLen (fn : FlatFn0) : Nat :=
  jitFnPrologueLen + codeArmLen fn.code

/-- Total AArch64 instruction count for a list of `FlatFn0`s. -/
def fnsArmLen : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => fnArmLen fn + fnsArmLen rest

/-- Starting AArch64 instruction index of function `fnIdx` inside `lowerMod m`. -/
def fnStartIdxAux (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => fnStartIdxAux (acc + fnArmLen fn) rest k

def fnStartIdx (m : FlatMod0) (fnIdx : Nat) : Nat :=
  fnStartIdxAux jitEntryStubLen m.fns fnIdx

/-- AArch64 instruction offset of `LQB0` instruction `pc` within `code`. -/
def pcOffsetAux (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => pcOffsetAux (acc + instrArmLen ins) rest k

/-- Starting AArch64 instruction index of `LQB0` `(fnIdx, pc)` inside `lowerMod m`. -/
def instrStartIdx (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  let base := fnStartIdx m fnIdx + jitFnPrologueLen
  match getFn? m.fns fnIdx with
  | none => base
  | some fn => pcOffsetAux base fn.code pc

/-- Total AArch64 instruction count of `lowerMod m`. -/
def totalArmInstrs (m : FlatMod0) : Nat :=
  jitEntryStubLen + fnsArmLen m.fns

/-! ## 4. Direct Lowering of Entry Stub, Function Prologue, & All 30 Opcodes (`0..29`) -/

/-- Fixed 64-instruction AAPCS64 entry stub (`0..63`):
- `0..10`: save `X19..X25, X30` (`64` B native stack), pin `(X19, X20, X21, X22, X23, X24 := fuel)`
- `11..20`: copy `inLen` bytes from `X0` (`inHostPtr`) into `X19` (`arenaBase`)
- `21..27`: zero dirty-arena tail `[inLen .. arenaLen)` (Wave 1 P0-6)
- `28..37`: populate `fn0`'s 6-register ABI `(r0..r5)` in frame `0` (static `m.outLen`)
- `38`: `BL fn0` (sets `X30 := addr(jitOkIdx)`)
- `39..45` (`jitOkIdx`): write `status = 0`, restore `X19..X25, X30` & `SP`, `RET`
- `46..54` (`jitTrapIdx`): write `status = 1`, `X0 := 0`, restore `X19..X25, X30` & `SP`, `RET`
- `55..63` (`jitOofIdx`): write `status = 2`, `X0 := 0`, restore `X19..X25, X30` & `SP`, `RET` -/
def lowerEntryStub (m : FlatMod0) : List Instr :=
  [ -- 0..4: prologue (64 B frame, 16 B SP-aligned)
    iSubImm .SP .SP jitStackBound
  , iStp64 .X19 .X20 .SP 0
  , iStp64 .X21 .X22 .SP 16
  , iStp64 .X23 .X24 .SP 32
  , iStp64 .X25 .X30 .SP 48
    -- 5..10: pin JIT machine registers (X24 := runtime fuel in X5)
  , iMovReg .X19 .X2
  , iMovReg .X20 .X3
  , iMovReg .X21 .X4
  , iAddImm (.reg .X22) (.reg .X4) jitFrameHdrBytes
  , iMovz .X23 (m.maxDepth % 65536) .LSL0
  , iMovReg .X24 .X5
    -- 11..20: copy inLen bytes from X0 into X19 (leaving X10 = X19 + inLen)
  , iMovReg .X9 .X0
  , iMovReg .X10 .X19
  , iMovReg .X11 .X1
  , iCbz .X11 (relBytes 28)
  , iLdrb .X12 (.reg .X9) 0
  , iStrb .X12 (.reg .X10) 0
  , iAddImm (.reg .X9) (.reg .X9) 1
  , iAddImm (.reg .X10) (.reg .X10) 1
  , iSubImm (.reg .X11) (.reg .X11) 1
  , iB (relBytes (-24))
    -- 21..27: zero tail bytes [inLen .. arenaLen) in X19 (Wave 1 P0-6)
  , iSubReg .X11 .X20 .X1
  , iMovz .X12 0 .LSL0
  , iCbz .X11 (relBytes 20)
  , iStrb .X12 (.reg .X10) 0
  , iAddImm (.reg .X10) (.reg .X10) 1
  , iSubImm (.reg .X11) (.reg .X11) 1
  , iB (relBytes (-16))
    -- 28..37: initialize r0..r5 in frame 0 (static m.outLen)
  , iStr64 .XZR (.reg .X22) 0
  , iStr64 (.reg .X1) (.reg .X22) 8
  , iStr64 (.reg .X1) (.reg .X22) 16
  , iMovz .X9 (m.outLen % 65536) .LSL0
  , iMovk .X9 ((m.outLen / 65536) % 65536) .LSL16
  , iStr64 (.reg .X9) (.reg .X22) 24
  , iAddReg .X9 .X1 .X9
  , iStr64 (.reg .X9) (.reg .X22) 32
  , iSubReg .X10 .X20 .X9
  , iStr64 (.reg .X10) (.reg .X22) 40
    -- 38: invoke fn0 (index 64 = jitEntryStubLen; 4 * (64 - 38) = 104)
  , iBl (relBytes 104)
    -- 39..45: L_ok epilogue (X0 holds fn0 return code, status = 0)
  , iStr64 .XZR (.reg .X21) 0
  , iLdp64 .X19 .X20 .SP 0
  , iLdp64 .X21 .X22 .SP 16
  , iLdp64 .X23 .X24 .SP 32
  , iLdp64 .X25 .X30 .SP 48
  , iAddImm .SP .SP jitStackBound
  , iRet
    -- 46..54: L_trap epilogue (status = 1, rc = 0)
  , iMovz .X9 1 .LSL0
  , iStr64 (.reg .X9) (.reg .X21) 0
  , iMovz .X0 0 .LSL0
  , iLdp64 .X19 .X20 .SP 0
  , iLdp64 .X21 .X22 .SP 16
  , iLdp64 .X23 .X24 .SP 32
  , iLdp64 .X25 .X30 .SP 48
  , iAddImm .SP .SP jitStackBound
  , iRet
    -- 55..63: L_oof epilogue (status = 2, rc = 0)
  , iMovz .X9 2 .LSL0
  , iStr64 (.reg .X9) (.reg .X21) 0
  , iMovz .X0 0 .LSL0
  , iLdp64 .X19 .X20 .SP 0
  , iLdp64 .X21 .X22 .SP 16
  , iLdp64 .X23 .X24 .SP 32
  , iLdp64 .X25 .X30 .SP 48
  , iAddImm .SP .SP jitStackBound
  , iRet ]

/-- Fixed 8-instruction function prologue: saves `X30` in `[fp + 2040]` and zeros local virtual
registers `fn.numArgs .. fn.numRegs - 1`. -/
def lowerFnPrologue (fn : FlatFn0) : List Instr :=
  [ iStr64 (.reg .X30) (.reg .X22) jitFrameLrOff
  , iAddImm (.reg .X10) (.reg .X22) (8 * fn.numArgs)
  , iMovz .X11 ((fn.numRegs - fn.numArgs) % 65536) .LSL0
  , iCbz .X11 (relBytes 20)
  , iStr64 .XZR (.reg .X10) 0
  , iAddImm (.reg .X10) (.reg .X10) 8
  , iSubImm (.reg .X11) (.reg .X11) 1
  , iB (relBytes (-16)) ]

/-- Lower one binary ALU/bitop/shift/cmp `LQB0` opcode (`3..16`). -/
def lowerBinOp (ins : Instr0) : List Instr :=
  let ld1 := iLdr64 .X9 (.reg .X22) (8 * ins.src1)
  let ld2 := iLdr64 .X10 (.reg .X22) (8 * ins.src2)
  let st := iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst)
  match ins.op with
  | 3 => [ld1, ld2, iAddReg .X9 .X9 .X10, st]
  | 4 => [ld1, ld2, iSubReg .X9 .X9 .X10, st]
  | 5 => [ld1, ld2, iMulReg .X9 .X9 .X10, st]
  | 6 => [ld1, ld2, iUdivReg .X9 .X9 .X10, st]
  | 7 => [ld1, ld2, iUdivReg .X11 .X9 .X10, iMsubReg .X9 .X11 .X10 .X9, st]
  | 8 => [ld1, ld2, iAndReg .X9 .X9 .X10, st]
  | 9 => [ld1, ld2, iOrrReg .X9 .X9 .X10, st]
  | 10 => [ld1, ld2, iEorReg .X9 .X9 .X10, st]
  | 11 => [ld1, ld2, iLslvReg .X9 .X9 .X10, st]
  | 12 => [ld1, ld2, iLsrvReg .X9 .X9 .X10, st]
  | 13 => [ld1, ld2, iAsrvReg .X9 .X9 .X10, st]
  | 14 => [ld1, ld2, iSubsReg .XZR .X9 .X10, iCset .X9 .NE, st]
  | 15 => [ld1, ld2, iSubsReg .XZR .X9 .X10, iCset .X9 .CS, st]
  | 16 => [ld1, ld2, iSubsReg .XZR .X9 .X10, iCset .X9 .GE, st]
  | _ => [ld1, ld2, iMovz .X9 0 .LSL0, st]

/-- 3-instruction per-`LQB0`-step runtime fuel check & decrement prefix at `cur`:
if `X24 == 0`, jumps to `jitOofIdx` (`status = 2`); otherwise decrements `X24` and enters body. -/
def lowerFuelPrefix (cur : Nat) : List Instr :=
  [ iCbnz .X24 (relBytes 8)
  , iB (relDelta (cur + 1) jitOofIdx)
  , iSubImm (.reg .X24) (.reg .X24) 1 ]

/-- Lower the body of one `LQB0` instruction `ins` at `(fnIdx, pc)` starting at body index `cur`
(after `lowerFuelPrefix`). -/
def lowerInstrBodyAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List Instr :=
  match opKind ins.op with
  | .constLo =>
    let lo16 := ins.imm % 65536
    let hi16 := (ins.imm / 65536) % 65536
    [ iMovz .X9 lo16 .LSL0
    , iMovk .X9 hi16 .LSL16
    , iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst) ]
  | .constHi =>
    let lo16 := ins.imm % 65536
    let hi16 := (ins.imm / 65536) % 65536
    [ iLdr64 .X9 (.reg .X22) (8 * ins.dst)
    , iMovk .X9 lo16 .LSL32
    , iMovk .X9 hi16 .LSL48
    , iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst) ]
  | .mov =>
    [ iLdr64 .X9 (.reg .X22) (8 * ins.src1)
    , iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst) ]
  | .binOp => lowerBinOp ins
  | .load =>
    let ldOp :=
      if ins.op == opLoad8 then iLdrb .X10 (.reg .X9) 0
      else if ins.op == opLoad32 then iLdr32 .X10 (.reg .X9) 0
      else iLdr64 .X10 (.reg .X9) 0
    [ iLdr64 .X9 (.reg .X22) (8 * ins.src1)
    , iAddReg .X9 .X19 .X9
    , ldOp
    , iStr64 (.reg .X10) (.reg .X22) (8 * ins.dst) ]
  | .store =>
    let stOp :=
      if ins.op == opStore8 then iStrb .X10 (.reg .X9) 0
      else if ins.op == opStore32 then iStr32 .X10 (.reg .X9) 0
      else iStr64 (.reg .X10) (.reg .X9) 0
    [ iLdr64 .X9 (.reg .X22) (8 * ins.src1)
    , iLdr64 .X10 (.reg .X22) (8 * ins.src2)
    , iAddReg .X9 .X19 .X9
    , stOp ]
  | .jmp =>
    [ iB (relDelta cur (instrStartIdx m fnIdx ins.imm)) ]
  | .jnz =>
    [ iLdr64 .X9 (.reg .X22) (8 * ins.src1)
    , iCbz .X9 (relBytes 8)
    , iB (relDelta (cur + 2) (instrStartIdx m fnIdx ins.imm)) ]
  | .call =>
    [ iAddImm (.reg .X9) (.reg .X22) (8 * ins.src1)
    , iAddImm (.reg .X10) (.reg .X22) jitFrameBytes
    , iMovz .X11 (ins.src2 % 65536) .LSL0
    , iCbz .X11 (relBytes 28)
    , iLdr64 .X12 (.reg .X9) 0
    , iStr64 (.reg .X12) (.reg .X10) 0
    , iAddImm (.reg .X9) (.reg .X9) 8
    , iAddImm (.reg .X10) (.reg .X10) 8
    , iSubImm (.reg .X11) (.reg .X11) 1
    , iB (relBytes (-24))
    , iAddImm (.reg .X22) (.reg .X22) jitFrameBytes
    , iSubImm (.reg .X23) (.reg .X23) 1
    , iBl (relDelta (cur + 12) (fnStartIdx m ins.imm))
    , iSubImm (.reg .X22) (.reg .X22) jitFrameBytes
    , iAddImm (.reg .X23) (.reg .X23) 1
    , iStr64 (.reg .X0) (.reg .X22) (8 * ins.dst) ]
  | .ret =>
    [ iLdr64 .X0 (.reg .X22) (8 * ins.src1)
    , iLdr64 .X30 (.reg .X22) jitFrameLrOff
    , iRet ]
  | .checkMem =>
    let wEff := if ins.imm < u32Mod then ins.imm else maxArenaLen + 1
    let lo16 := wEff % 65536
    let hi16 := (wEff / 65536) % 65536
    [ iLdr64 .X9 (.reg .X22) (8 * ins.src1)
    , iMovz .X10 lo16 .LSL0
    , iMovk .X10 hi16 .LSL16
    , iSubsReg (.reg .X11) .X20 .X10
    , iBcond .CS (relBytes 8)
    , iB (relDelta (cur + 5) jitTrapIdx)
    , iSubsReg .XZR .X11 .X9
    , iBcond .CS (relBytes 8)
    , iB (relDelta (cur + 8) jitTrapIdx) ]
  | .checkDepth =>
    [ iCbnz .X23 (relBytes 8)
    , iB (relDelta (cur + 1) jitTrapIdx) ]
  | .trap | .bad =>
    [ iB (relDelta cur jitTrapIdx) ]

/-- Lower one `LQB0` instruction `ins` at `(fnIdx, pc)` starting at Arm64 index `cur`
(3-instruction fuel check/decrement prefix + opcode body). -/
def lowerInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List Instr :=
  lowerFuelPrefix cur ++ lowerInstrBodyAt m fnIdx (cur + jitFuelPrefixLen) ins

def lowerCodeAux (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List Instr
  | _, [] => []
  | cur, ins :: rest =>
    lowerInstrAt m fnIdx cur ins ++ lowerCodeAux m fnIdx (cur + instrArmLen ins) rest

def lowerFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List Instr :=
  lowerFnPrologue fn ++ lowerCodeAux m fnIdx (cur + jitFnPrologueLen) fn.code

def lowerFnsAux (m : FlatMod0) : Nat → Nat → List FlatFn0 → List Instr
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    lowerFnAt m fnIdx cur fn ++ lowerFnsAux m (fnIdx + 1) (cur + fnArmLen fn) rest

/-- Lower an entire `FlatMod0` directly into a flat sequence of `Kraken.AArch64.Instr`s. -/
def lowerMod (m : FlatMod0) : List Instr :=
  lowerEntryStub m ++ lowerFnsAux m 0 jitEntryStubLen m.fns

/-! ## 5. Direct `Arm64/AsmV2` Machine-Byte Emission (`jitCompileMod`, `jitCompileLqb0`) -/

def noLabelResolver (_ : String) : Except String Int :=
  .error "JitA64: unexpected label reference"

def noPoolResolver (_ : ConstExpr) : Except String Int :=
  .error "JitA64: unexpected literal pool reference"

/-- Encode one self-contained AArch64 instruction directly via `Arm64.AsmV2.encodeInstr`. -/
def encodeJitInstr (ins : Instr) : Except String (BitVec 32) :=
  encodeInstr noLabelResolver noPoolResolver ins

def encodeJitInstrsAux : List Instr → ByteArray → Except String ByteArray
  | [], buf => .ok buf
  | ins :: rest, buf => do
    let w ← encodeJitInstr ins
    encodeJitInstrsAux rest (pushU32LE buf w)

/-- Encode a list of AArch64 instructions directly to little-endian machine bytes. -/
def encodeJitInstrs (ins : List Instr) : Except String ByteArray :=
  encodeJitInstrsAux ins ByteArray.empty

/-- Compile any `FlatMod0` through unconditional `sfiWrap` directly into a verified AArch64
`CodeImage` (entry `"lqb0_jit_entry"` at offset `0`, zero relocations). -/
def jitCompileMod (p : FlatMod0) : Except String CodeImage :=
  let m := sfiWrap p
  if totalArmInstrs m < jitMaxInstrs then do
    let bytes ← encodeJitInstrs (lowerMod m)
    .ok { arch := .aarch64, text := bytes, entries := [(jitEntrySym, 0)] }
  else
    .error "JitA64: lowered code exceeds 26-bit AArch64 branch range"

/-- Compile a `SizedBytes` `Nat` `LQB0` program literal directly into a verified AArch64
`CodeImage` (decoding symbolically against `Lqb0.lqb0Magic`, mapping malformed inputs to
`trapMod0`). -/
def jitCompileLqb0 (prog : Nat) : Except String CodeImage :=
  match decodeMod0 prog with
  | none => jitCompileMod trapMod0
  | some p => jitCompileMod p

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
