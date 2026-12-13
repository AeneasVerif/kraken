/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Lower

/-!
# Mode-V Zero-SFI, Zero-Fuel x86-64 `Wp`-Driven JIT Lowering (`JitWpX64.Lower`)

Direct zero-overhead System V AMD64 compiler for proven-safe (`CallSafe` / `Lqb0.Wp`) `LQB0`
modules (zero `sfiWrap`, zero per-op 22-byte fuel prefix, zero `sfiCheckMem`, zero
`sfiCheckDepth`, zero status word):
- **Minimal Pinned Registers** (only `16` bytes saved: `RBX` + `R15`!):
  - `RBX`: `arenaBase` (`scrBufs[0]`)
  - `R15`: current call frame pointer (`frameBase + depth * 2048`, zero header!)
- **137-byte entry stub (vs 227 B in SFI Mode S)**:
  pushes `RBX, R15`, copies `inLen`, zeroes dirty tail `[inLen..arenaLen)`, writes 6 ABI slots
  into `[R15+0..40]`, calls `fn0`, pops `R15, RBX`, `RET` (returning `rc` in `RAX`).
- **Zero-byte SFI/trap erasure**: `op 27` (`checkMem`), `op 28` (`checkDepth`), `op 29` (`trap`),
  and `.bad` lower to `[]` (`0` bytes) because `Lqb0.Wp` guarantees checks pass and traps are
  unreachable!
- **Dead-code target clamping (zero runtime cost)**: unreachable out-of-range `jmp`/`jnz`/`call`
  targets clamp to `cur` during lowering so every `headerOk` module fitting `< 2^30` bytes encodes
  cleanly.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Native

@[expose] public section

/-! ## 1. Mode-V x86-64 Layout Constants -/

abbrev wpSavedRegsBytes : Nat := 16
abbrev wpCopyLoopOff : Nat := 18
abbrev wpZeroSetupOff : Nat := 51
abbrev wpZeroLoopOff : Nat := 62
abbrev wpAbiInitOff : Nat := 87
abbrev wpOkOff : Nat := 133
abbrev wpEntryStubBytes : Nat := 137
abbrev wpMaxBytes : Nat := jitMaxBytes

/-- Native stack bytes reserved below entry `RSP` (`16` B saved `RBX, R15` plus
`8 * (maxDepth + 1)` hardware `CALL` return addresses). Always `≤ 2072 ≤ maxNativeStack`. -/
def wpStackBound (maxDepth : Nat) : Nat :=
  wpSavedRegsBytes + 8 * (maxDepth + 1)

/-! ## 2. Exact Zero-SFI, Zero-Fuel Byte-Length & Offset Layout -/

/-- Exact x86-64 byte length emitted for one `LQB0` instruction in Mode V (`0` fuel prefix,
`0` SFI checks, `0` for `checkMem`/`checkDepth`/`trap`/`.bad`). -/
def wpInstrX64Bytes (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .constLo => 8 + JitCommon.slotDispBytes ins.dst
  | .constHi => 20 + 2 * JitCommon.slotDispBytes ins.dst
  | .mov => 6 + JitCommon.slotDispBytes ins.src1 + JitCommon.slotDispBytes ins.dst
  | .binOp => binOpX64Bytes ins
  | .load =>
    let ldB := if ins.op == opLoad8 then 4 else if ins.op == opLoad32 then 2 else 3
    9 + ldB + JitCommon.slotDispBytes ins.src1 + JitCommon.slotDispBytes ins.dst
  | .store =>
    let stB := if ins.op == opStore8 then 2 else if ins.op == opStore32 then 2 else 3
    9 + stB + JitCommon.slotDispBytes ins.src1 + JitCommon.slotDispBytes ins.src2
  | .jmp => 5
  | .jnz => 13 + JitCommon.slotDispBytes ins.src1
  | .call => 70 + JitCommon.slotDispBytes ins.src1 + JitCommon.slotDispBytes ins.dst
  | .ret => 4 + JitCommon.slotDispBytes ins.src1
  | .checkMem | .checkDepth | .trap | .bad => 0

def wpCodeX64Bytes : List Instr0 → Nat
  | [] => 0
  | ins :: rest => wpInstrX64Bytes ins + wpCodeX64Bytes rest

def wpFnPrologueBytes (fn : FlatFn0) : Nat :=
  fnPrologueBytes fn

def wpFnX64Bytes (fn : FlatFn0) : Nat :=
  wpFnPrologueBytes fn + wpCodeX64Bytes fn.code

def wpFnsX64Bytes : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => wpFnX64Bytes fn + wpFnsX64Bytes rest

def wpFnStartOffAux (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => wpFnStartOffAux (acc + wpFnX64Bytes fn) rest k

def wpFnStartOff (m : FlatMod0) (fnIdx : Nat) : Nat :=
  wpFnStartOffAux wpEntryStubBytes m.fns fnIdx

def wpPcOffsetAux (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => wpPcOffsetAux (acc + wpInstrX64Bytes ins) rest k

def wpInstrStartOff (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | none => wpFnStartOff m fnIdx
  | some fn => wpPcOffsetAux (wpFnStartOff m fnIdx + wpFnPrologueBytes fn) fn.code pc

def wpTotalX64Bytes (m : FlatMod0) : Nat :=
  wpEntryStubBytes + wpFnsX64Bytes m.fns

/-! ## 3. Direct Mode-V x86-64 Lowering (Zero SFI, Zero Fuel) -/

/-- Compact 137-byte SysV AMD64 Mode-V entry stub (`0..136`, only `RBX, R15` saved!):
- `0..17`: push `RBX, R15`, pin `RBX := RDX` (`arenaBase`), `R9 := RCX` (`arenaLen`),
  `R15 := R8` (`frameBase`), setup copy regs
- `18..50` (`wpCopyLoopOff`): copy `inLen` bytes from `RDI` into `RBX`
- `51..86` (`wpZeroSetupOff`/`wpZeroLoopOff`): zero dirty tail `[inLen..arenaLen)`
- `87..132` (`wpAbiInitOff`): initialize `r0..r5` in frame `0` (static `m.outLen`), `CALL fn0`
- `133..136` (`wpOkOff`): pop `R15, RBX`, `RET` (returning `rc` in `RAX`). -/
def lowerWpEntryStub (m : FlatMod0) : List JitInstr :=
  [ -- 0..2: save only RBX and R15 (16 B)
    iPush .rbx, iPush .r15
    -- 3..17: pin RBX := arenaBase, R9 := arenaLen, R15 := frameBase; setup copy loop
  , iMovReg64 .rbx .rdx, iMovReg64 .r9 .rcx, iMovReg64 .r15 .r8
  , iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi
    -- 18..50: copy inLen bytes from RDI into RBX (leaving RDX = arenaBase + inLen)
  , iCmpImm0 .rcx
  , iJccRel .z wpZeroSetupOff
  , iLoad8Z .rax .rdi 0
  , iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1
  , iAddImm64 .rdx 1
  , iSubImm64 .rcx 1
  , iJmpRel 46 wpCopyLoopOff
    -- 51..86: zero dirty tail [inLen .. arenaLen)
  , iMovReg64 .rcx .r9
  , iSubReg64 .rcx .rsi
  , iMovImm32 .rax 0
  , iCmpImm0 .rcx
  , iJccRel .z wpAbiInitOff
  , iStore8 .rdx .rax 0
  , iAddImm64 .rdx 1
  , iSubImm64 .rcx 1
  , iJmpRel 82 wpZeroLoopOff
    -- 87..132: initialize r0..r5 in frame 0 (static m.outLen) and CALL fn0
  , iStoreImm64 .r15 0 0
  , iStore64 .r15 .rsi 8
  , iStore64 .r15 .rsi 16
  , iMovImm32 .rax (m.outLen % u32Mod)
  , iStore64 .r15 .rax 24
  , iAddReg64 .rax .rsi
  , iStore64 .r15 .rax 32
  , iMovReg64 .rdx .r9
  , iSubReg64 .rdx .rax
  , iStore64 .r15 .rdx 40
  , iCallRel 128 wpEntryStubBytes
    -- 133..136: epilogue (RAX holds fn0 return code)
  , iPop .r15, iPop .rbx, iRet ]

/-- Clamped jump target for dead-code hygiene (exact `wpInstrStartOff` on every valid target). -/
def wpJmpTarget (m : FlatMod0) (fnIdx cur tgtPc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | some fn => if tgtPc < fn.code.length then wpInstrStartOff m fnIdx tgtPc else cur
  | none => cur

/-- Clamped call target for dead-code hygiene (exact `wpFnStartOff` on every valid callee). -/
def wpCallTarget (m : FlatMod0) (cur tgtFn : Nat) : Nat :=
  if tgtFn < m.fns.length then wpFnStartOff m tgtFn else cur

/-- Lower one `LQB0` instruction directly with ZERO fuel prefix and ZERO SFI checks! -/
def lowerWpInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List JitInstr :=
  match opKind ins.op with
  | .constLo =>
    [ iMovImm32 .rax (ins.imm % u32Mod)
    , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ]
  | .constHi =>
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.dst)
    , iMovReg32 .rax .rax
    , iMovImm32 .rdx (ins.imm % u32Mod)
    , iShlImm64 .rdx 32
    , iOrReg64 .rax .rdx
    , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ]
  | .mov =>
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
    , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ]
  | .binOp => lowerBinOp cur ins
  | .load =>
    let ldOp :=
      if ins.op == opLoad8 then iLoad8Z .rax .rax 0
      else if ins.op == opLoad32 then iLoad32 .rax .rax 0
      else iLoad64 .rax .rax 0
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
    , iAddReg64 .rax .rbx
    , ldOp
    , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ]
  | .store =>
    let stOp :=
      if ins.op == opStore8 then iStore8 .rax .rcx 0
      else if ins.op == opStore32 then iStore32 .rax .rcx 0
      else iStore64 .rax .rcx 0
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
    , iLoad64 .rcx .r15 (JitCommon.slotOff ins.src2)
    , iAddReg64 .rax .rbx
    , stOp ]
  | .jmp =>
    [ iJmpRel cur (wpJmpTarget m fnIdx cur ins.imm) ]
  | .jnz =>
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
    , iCmpImm0 .rax
    , iJccRel .nz (wpJmpTarget m fnIdx cur ins.imm) ]
  | .call =>
    let d1 := JitCommon.slotDispBytes ins.src1
    let loopStart := cur + 15 + d1
    let afterCopy := cur + 48 + d1
    [ iLeaOff64 .rdi .r15 (JitCommon.slotOff ins.src1)
    , iLeaOff64 .rsi .r15 jitWpFrameBytes
    , iMovImm32 .rcx (ins.src2 % 256)
    , iCmpImm0 .rcx
    , iJccRel .z afterCopy
    , iLoad64 .rax .rdi 0
    , iStore64 .rsi .rax 0
    , iAddImm64 .rdi 8
    , iAddImm64 .rsi 8
    , iSubImm64 .rcx 1
    , iJmpRel (cur + 43 + d1) loopStart
    , iAddImm64 .r15 jitWpFrameBytes
    , iCallRel (cur + 55 + d1) (wpCallTarget m cur ins.imm)
    , iSubImm64 .r15 jitWpFrameBytes
    , iStore64 .r15 .rax (JitCommon.slotOff ins.dst) ]
  | .ret =>
    [ iLoad64 .rax .r15 (JitCommon.slotOff ins.src1)
    , iRet ]
  | .checkMem | .checkDepth | .trap | .bad => []

def lowerWpCodeAux (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List JitInstr
  | _, [] => []
  | cur, ins :: rest =>
    lowerWpInstrAt m fnIdx cur ins ++ lowerWpCodeAux m fnIdx (cur + wpInstrX64Bytes ins) rest

def lowerWpFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List JitInstr :=
  lowerFnPrologue cur fn ++ lowerWpCodeAux m fnIdx (cur + wpFnPrologueBytes fn) fn.code

def lowerWpFnsAux (m : FlatMod0) : Nat → Nat → List FlatFn0 → List JitInstr
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    lowerWpFnAt m fnIdx cur fn ++ lowerWpFnsAux m (fnIdx + 1) (cur + wpFnX64Bytes fn) rest

/-- Lower a validated `FlatMod0` directly into zero-SFI, zero-fuel x86-64 instructions. -/
def lowerWpMod (m : FlatMod0) : List JitInstr :=
  lowerWpEntryStub m ++ lowerWpFnsAux m 0 wpEntryStubBytes m.fns

/-- Direct Mode-V x86-64 compilation (NO `sfiWrap`, NO fuel metering, NO SFI checks). -/
def jitWpCompileMod (m : FlatMod0) : Except String CodeImage :=
  if headerOk m && decide (wpTotalX64Bytes m < wpMaxBytes) then do
    let bytes ← encodeJitInstrs (lowerWpMod m)
    .ok { arch := .x86_64, text := bytes, entries := [(jitWpEntrySym, 0)] }
  else
    .error "JitWpX64: invalid header or lowered code exceeds 32-bit branch range"

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
