/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Lower

/-!
# Mode-V Zero-SFI, Zero-Fuel AArch64 `Wp`-Driven JIT Lowering (`JitWpA64.Lower`)

Direct zero-overhead AArch64 compiler for proven-safe (`CallSafe` / `Lqb0.Wp`) `LQB0` modules
(zero `sfiWrap`, zero per-op fuel prefix, zero `sfiCheckMem`, zero `sfiCheckDepth`, zero status
word):
- **Minimal Pinned Registers** (32-byte stack frame saving only `X19, X22, X29, X30`):
  - `X19`: `arenaBase` (`scrBufs[0]`)
  - `X22`: current call frame pointer (`frameBase + depth * 2048`, zero header!)
- **37-instruction entry stub (`148 B`, vs 64 instrs / `256 B` in SFI Mode S)**:
  copies `inLen`, zeroes dirty tail `[inLen..arenaLen)`, writes 6 ABI slots into frame 0, calls
  `fn0`, restores `X19, X22, X29, X30` & `SP`, and returns `rc` in `X0`.
- **Zero-byte SFI/trap erasure**: `op 27` (`checkMem`), `op 28` (`checkDepth`), `op 29` (`trap`),
  and `.bad` lower to `[]` (`0` instructions) because `Lqb0.Wp` guarantees checks pass and traps
  are unreachable!
- **Dead-code target clamping (zero runtime cost)**: unreachable out-of-range `jmp`/`jnz`/`call`
  targets clamp to `cur` during lowering so every `headerOk` module fitting `< 2^25` instructions
  encodes cleanly.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Native
open Kraken.AArch64

@[expose] public section

/-! ## 1. Mode-V AArch64 Layout Constants -/

abbrev wpStackBound : Nat := 32
abbrev wpEntryStubLen : Nat := 37
abbrev wpOkIdx : Nat := 33
abbrev wpFnPrologueLen : Nat := jitFnPrologueLen
abbrev wpMaxInstrs : Nat := jitMaxInstrs

/-! ## 2. Exact Zero-SFI, Zero-Fuel Instruction Counts & Offsets -/

/-- Exact number of AArch64 instructions emitted for one `LQB0` instruction in Mode V
(`0` fuel prefix, `0` SFI checks, `0` for `checkMem`/`checkDepth`/`trap`/`.bad`). -/
def wpInstrArmLen (ins : Instr0) : Nat :=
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
  | .call => 14
  | .ret => 3
  | .checkMem | .checkDepth | .trap | .bad => 0

def wpCodeArmLen : List Instr0 → Nat
  | [] => 0
  | ins :: rest => wpInstrArmLen ins + wpCodeArmLen rest

def wpFnArmLen (fn : FlatFn0) : Nat :=
  wpFnPrologueLen + wpCodeArmLen fn.code

def wpFnsArmLen : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => wpFnArmLen fn + wpFnsArmLen rest

def wpFnStartIdxAux (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => wpFnStartIdxAux (acc + wpFnArmLen fn) rest k

def wpFnStartIdx (m : FlatMod0) (fnIdx : Nat) : Nat :=
  wpFnStartIdxAux wpEntryStubLen m.fns fnIdx

def wpPcOffsetAux (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => wpPcOffsetAux (acc + wpInstrArmLen ins) rest k

def wpInstrStartIdx (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  let base := wpFnStartIdx m fnIdx + wpFnPrologueLen
  match getFn? m.fns fnIdx with
  | none => base
  | some fn => wpPcOffsetAux base fn.code pc

def wpTotalArmInstrs (m : FlatMod0) : Nat :=
  wpEntryStubLen + wpFnsArmLen m.fns

/-! ## 3. Direct Mode-V AArch64 Lowering (Zero SFI, Zero Fuel) -/

/-- Compact 37-instruction AAPCS64 Mode-V entry stub (`0..36`, 32 B stack frame):
- `0..4`: save `X19, X22, X29, X30`, pin `X19 := arenaBase`, `X22 := frameBase`
- `5..14`: copy `inLen` bytes from `X0` into `X19`
- `15..21`: zero dirty-arena tail `[inLen .. arenaLen)` using `X3`
- `22..31`: populate 6 ABI slots `(r0..r5)` in frame `0` (static `m.outLen`)
- `32`: `BL fn0` (`-> 37`)
- `33..36` (`wpOkIdx`): restore `X19, X22, X29, X30` & `SP`, `RET` (returning `rc` in `X0`). -/
def lowerWpEntryStub (m : FlatMod0) : List Instr :=
  [ -- 0..2: prologue (32 B stack frame)
    iSubImm .SP .SP wpStackBound
  , iStp64 .X19 .X22 .SP 0
  , iStp64 .X29 .X30 .SP 16
    -- 3..4: pin arenaBase (X19) and frameBase (X22)
  , iMovReg .X19 .X2
  , iMovReg .X22 .X4
    -- 5..14: copy inLen bytes from X0 into X19 (leaving X10 = X19 + inLen)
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
    -- 15..21: zero tail bytes [inLen .. arenaLen) using X3
  , iSubReg .X11 .X3 .X1
  , iMovz .X12 0 .LSL0
  , iCbz .X11 (relBytes 20)
  , iStrb .X12 (.reg .X10) 0
  , iAddImm (.reg .X10) (.reg .X10) 1
  , iSubImm (.reg .X11) (.reg .X11) 1
  , iB (relBytes (-16))
    -- 22..31: initialize r0..r5 in frame 0 (static m.outLen)
  , iStr64 .XZR (.reg .X22) 0
  , iStr64 (.reg .X1) (.reg .X22) 8
  , iStr64 (.reg .X1) (.reg .X22) 16
  , iMovz .X9 (m.outLen % 65536) .LSL0
  , iMovk .X9 ((m.outLen / 65536) % 65536) .LSL16
  , iStr64 (.reg .X9) (.reg .X22) 24
  , iAddReg .X9 .X1 .X9
  , iStr64 (.reg .X9) (.reg .X22) 32
  , iSubReg .X10 .X3 .X9
  , iStr64 (.reg .X10) (.reg .X22) 40
    -- 32: invoke fn0 (index 37 = wpEntryStubLen; 4 * (37 - 32) = 20)
  , iBl (relBytes 20)
    -- 33..36: epilogue (X0 holds fn0 return code)
  , iLdp64 .X19 .X22 .SP 0
  , iLdp64 .X29 .X30 .SP 16
  , iAddImm .SP .SP wpStackBound
  , iRet ]

/-- Mode-V function prologue (identical 8-instruction local zeroing with masked `slotOff`). -/
def lowerWpFnPrologue (fn : FlatFn0) : List Instr :=
  [ iStr64 (.reg .X30) (.reg .X22) jitWpFrameLrOff
  , iAddImm (.reg .X10) (.reg .X22) (slotOff fn.numArgs)
  , iMovz .X11 ((fn.numRegs - fn.numArgs) % 65536) .LSL0
  , iCbz .X11 (relBytes 20)
  , iStr64 .XZR (.reg .X10) 0
  , iAddImm (.reg .X10) (.reg .X10) 8
  , iSubImm (.reg .X11) (.reg .X11) 1
  , iB (relBytes (-16)) ]

/-- Lower one binary ALU/bitop/shift/cmp `LQB0` opcode (`3..16`) with masked `slotOff`. -/
def lowerWpBinOp (ins : Instr0) : List Instr :=
  let ld1 := iLdr64 .X9 (.reg .X22) (slotOff ins.src1)
  let ld2 := iLdr64 .X10 (.reg .X22) (slotOff ins.src2)
  let st := iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst)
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

/-- Clamped jump target for dead-code hygiene (exact `wpInstrStartIdx` on every valid target). -/
def wpJmpTarget (m : FlatMod0) (fnIdx cur tgtPc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | some fn => if tgtPc < fn.code.length then wpInstrStartIdx m fnIdx tgtPc else cur
  | none => cur

/-- Clamped call target for dead-code hygiene (exact `wpFnStartIdx` on every valid callee). -/
def wpCallTarget (m : FlatMod0) (cur tgtFn : Nat) : Nat :=
  if tgtFn < m.fns.length then wpFnStartIdx m tgtFn else cur

/-- Lower one `LQB0` instruction directly with ZERO fuel prefix and ZERO SFI checks! -/
def lowerWpInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List Instr :=
  match opKind ins.op with
  | .constLo =>
    let lo16 := ins.imm % 65536
    let hi16 := (ins.imm / 65536) % 65536
    [ iMovz .X9 lo16 .LSL0
    , iMovk .X9 hi16 .LSL16
    , iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst) ]
  | .constHi =>
    let lo16 := ins.imm % 65536
    let hi16 := (ins.imm / 65536) % 65536
    [ iLdr64 .X9 (.reg .X22) (slotOff ins.dst)
    , iMovk .X9 lo16 .LSL32
    , iMovk .X9 hi16 .LSL48
    , iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst) ]
  | .mov =>
    [ iLdr64 .X9 (.reg .X22) (slotOff ins.src1)
    , iStr64 (.reg .X9) (.reg .X22) (slotOff ins.dst) ]
  | .binOp => lowerWpBinOp ins
  | .load =>
    let ldOp :=
      if ins.op == opLoad8 then iLdrb .X10 (.reg .X9) 0
      else if ins.op == opLoad32 then iLdr32 .X10 (.reg .X9) 0
      else iLdr64 .X10 (.reg .X9) 0
    [ iLdr64 .X9 (.reg .X22) (slotOff ins.src1)
    , iAddReg .X9 .X19 .X9
    , ldOp
    , iStr64 (.reg .X10) (.reg .X22) (slotOff ins.dst) ]
  | .store =>
    let stOp :=
      if ins.op == opStore8 then iStrb .X10 (.reg .X9) 0
      else if ins.op == opStore32 then iStr32 .X10 (.reg .X9) 0
      else iStr64 (.reg .X10) (.reg .X9) 0
    [ iLdr64 .X9 (.reg .X22) (slotOff ins.src1)
    , iLdr64 .X10 (.reg .X22) (slotOff ins.src2)
    , iAddReg .X9 .X19 .X9
    , stOp ]
  | .jmp =>
    [ iB (relDelta cur (wpJmpTarget m fnIdx cur ins.imm)) ]
  | .jnz =>
    [ iLdr64 .X9 (.reg .X22) (slotOff ins.src1)
    , iCbz .X9 (relBytes 8)
    , iB (relDelta (cur + 2) (wpJmpTarget m fnIdx cur ins.imm)) ]
  | .call =>
    [ iAddImm (.reg .X9) (.reg .X22) (slotOff ins.src1)
    , iAddImm (.reg .X10) (.reg .X22) jitWpFrameBytes
    , iMovz .X11 (ins.src2 % 256) .LSL0
    , iCbz .X11 (relBytes 28)
    , iLdr64 .X12 (.reg .X9) 0
    , iStr64 (.reg .X12) (.reg .X10) 0
    , iAddImm (.reg .X9) (.reg .X9) 8
    , iAddImm (.reg .X10) (.reg .X10) 8
    , iSubImm (.reg .X11) (.reg .X11) 1
    , iB (relBytes (-24))
    , iAddImm (.reg .X22) (.reg .X22) jitWpFrameBytes
    , iBl (relDelta (cur + 11) (wpCallTarget m cur ins.imm))
    , iSubImm (.reg .X22) (.reg .X22) jitWpFrameBytes
    , iStr64 (.reg .X0) (.reg .X22) (slotOff ins.dst) ]
  | .ret =>
    [ iLdr64 .X0 (.reg .X22) (slotOff ins.src1)
    , iLdr64 .X30 (.reg .X22) jitWpFrameLrOff
    , iRet ]
  | .checkMem | .checkDepth | .trap | .bad => []

def lowerWpCodeAux (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List Instr
  | _, [] => []
  | cur, ins :: rest =>
    lowerWpInstrAt m fnIdx cur ins ++ lowerWpCodeAux m fnIdx (cur + wpInstrArmLen ins) rest

def lowerWpFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List Instr :=
  lowerWpFnPrologue fn ++ lowerWpCodeAux m fnIdx (cur + wpFnPrologueLen) fn.code

def lowerWpFnsAux (m : FlatMod0) : Nat → Nat → List FlatFn0 → List Instr
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    lowerWpFnAt m fnIdx cur fn ++ lowerWpFnsAux m (fnIdx + 1) (cur + wpFnArmLen fn) rest

/-- Lower a validated `FlatMod0` directly into zero-SFI, zero-fuel AArch64 instructions. -/
def lowerWpMod (m : FlatMod0) : List Instr :=
  lowerWpEntryStub m ++ lowerWpFnsAux m 0 wpEntryStubLen m.fns

/-- Direct Mode-V AArch64 compilation (NO `sfiWrap`, NO fuel metering, NO SFI checks). -/
def jitWpCompileMod (m : FlatMod0) : Except String CodeImage :=
  if headerOk m && decide (wpTotalArmInstrs m < wpMaxInstrs) then do
    let bytes ← encodeJitInstrs (lowerWpMod m)
    .ok { arch := .aarch64, text := bytes, entries := [(jitWpEntrySym, 0)] }
  else
    .error "JitWpA64: invalid header or lowered code exceeds 26-bit branch range"

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
