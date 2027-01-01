/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Layout
public import LeanQbe.T.Amd64.AsmV2.Codec
public import LeanQbe.T.Native.Spec

/-!
# Direct Verified x86-64 `LQB0 -> sfiWrap -> MachineBytes` Lowering (`JitX64.Lower`)

Option J-A direct compiler from `LQB0` (`FlatMod0`) straight into `Amd64/AsmV2` instructions and
machine bytes (zero QBE IR, zero translation-validation checker, zero literal pools, zero label
fixup tables):

- **Fixed System V AMD64 Pinned State Registers** (all 6 callee-saved GPRs pushed once in the
  48-byte entry prologue and restored on both `L_ok` and `L_trap` epilogues):
  - `RBX`: `arenaBase` (host pointer to contiguous `[in | out | scr]` linear arena `scrBufs[0]`)
  - `RBP`: `arenaLen` (`inLen + m.outLen + scrLen`)
  - `R12`: `remDepth` (remaining `LQB0` call depth, initialized to `m.maxDepth`)
  - `R13`: `entryRsp` (saved post-prologue `RSP = sp0 - 48`, restored in `L_trap` from any depth)
  - `R14`: `frameBase` (host pointer to `[status(8) | reserved(8) | frames...]` in `scrBufs[1]`)
  - `R15`: `fp` (current call frame pointer `frameBase + 16 + depth * 2048`)
- **Frame Layout (`2048` bytes = `256` 64-bit slots per call depth)**:
  - `[r15 + 8 * r]` (`0 ≤ r < 255`): virtual `LQB0` register `r`
  - Hardware `CALL rel32` / `RET` pair on native stack
    (`jitStackBound maxDepth = 48 + 8 * (maxDepth + 1)`)
- **All 30 `LQB0` Opcodes (`0..29`)** lowered deterministically in a single pass with exact
  byte-length formulas and fixed 32-bit PC-relative branches (`±1 GiB` code range).
- References `Lqb0.lqb0Magic` symbolically via `decodeMod0` (never hardcodes magic constants).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64

open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Native
open Kraken.X64

@[expose] public section

/-! ## 1. Fixed Layout, ABI, & Status Constants -/

export LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
  (jitStatusOk jitStatusTrap jitStatusOutOfFuel jitFrameWords jitFrameBytes jitFrameHdrWords
   jitFrameHdrBytes jitFrameBufWords jitFrameBufBytes jitEntrySym)

abbrev jitSavedRegsBytes : Nat := 48
abbrev jitFuelPrefixBytes : Nat := 22
abbrev jitCopyLoopOff : Nat := 42
abbrev jitZeroSetupOff : Nat := 75
abbrev jitZeroLoopOff : Nat := 86
abbrev jitAbiInitOff : Nat := 111
abbrev jitOkOff : Nat := 157
abbrev jitTrapOff : Nat := 175
abbrev jitOofOff : Nat := 201
abbrev jitEntryStubBytes : Nat := 227
abbrev jitMaxBytes : Nat := 2 ^ 30

/-- Native stack bytes reserved below entry `RSP` (`48` B saved callee-saved regs plus
`8 * (maxDepth + 1)` hardware `CALL` return-address frames). Always `≤ 2104 ≤ maxNativeStack` for
`ModuleOk`. -/
def jitStackBound (maxDepth : Nat) : Nat :=
  jitSavedRegsBytes + 8 * (maxDepth + 1)

/-- Frame byte offset of virtual register `r` (masked to `0..255` so offset is unconditionally in
`[0, 2040]`, coinciding identically with `8 * r` for every `ModuleOk` register `r < 255`). -/
def slotOff (r : Nat) : Nat :=
  8 * (r % 256)

/-- Exact x86-64 ModRM displacement byte length (`0`, `1`, or `4`) for `[r15 + slotOff r]`. -/
def slotDispBytes (r : Nat) : Nat :=
  let idx := r % 256
  if idx == 0 then 0 else if idx ≤ 15 then 1 else 4

/-! ## 2. Direct x86-64 Instruction Wrapper & Builders (Zero Label Tables) -/

/-- Self-contained x86-64 instruction emitted by `JitX64`: either a label-free `Kraken.X64.Instr`
or a fixed 6-byte `Jcc rel32` targeting absolute image byte offset `tgtOff`. -/
inductive JitInstr where
  | raw (ins : Instr)
  | jcc (cc : CondCode) (tgtOff : Nat)
  deriving Repr, DecidableEq

/-- Project a `JitInstr` to its `Kraken.X64.Instr` representation (`"L"` for `jcc`). -/
def jitInstrToKraken : JitInstr → Instr
  | .raw ins => ins
  | .jcc cc _ => .regular .W64 .W64 (.jcc cc "L")

/-- Single-instruction symbol lookup passed to `Amd64.AsmV2.encodeDirectiveAt`. -/
def jitInstrLookup : JitInstr → String → Option Nat
  | .raw _ => fun _ => none
  | .jcc _ tgtOff => fun _ => some tgtOff

/-- Single-instruction Kraken label environment matching `jitInstrLookup` at `baseAddr`. -/
@[instance_reducible] def jitInstrLabels (baseAddr : Int64) : JitInstr → Kraken.Labels
  | .raw _ => ⟨fun _ => none⟩
  | .jcc _ tgtOff => ⟨fun _ => some (baseAddr + Int64.ofNat tgtOff)⟩

/-- Exact encoded byte length of a single `JitInstr` under `.allRel32`. -/
def jitInstrBytes (ji : JitInstr) : Nat :=
  match dirByteLen .allRel32 0 (.instr (jitInstrToKraken ji)) with
  | .ok (sz, _) => sz
  | .error _ => 0

/-- Total encoded byte length of a list of `JitInstr`s. -/
def listBytes : List JitInstr → Nat
  | [] => 0
  | ji :: rest => jitInstrBytes ji + listBytes rest

def r64 (r : Reg64) : Reg .W64 := .low r .W64
def r32 (r : Reg64) : Reg .W32 := .low r .W32
def r8 (r : Reg64) : Reg .W8 := .low r .W8

def addrBase (base : Reg64) (off : Nat := 0) : AddrExpr :=
  { base := some (.reg base), idx := none, disp := .int64 (Int64.ofNat off) }

def rawInstr {w : Width} (op : Operation w) : JitInstr :=
  .raw (.regular .W64 w op)

def iPush (r : Reg64) : JitInstr :=
  rawInstr (.push (.regOrMem (.reg (r64 r))))

def iPop (r : Reg64) : JitInstr :=
  rawInstr (.pop (.reg (r64 r)))

def iRet : JitInstr :=
  rawInstr (w := .W64) .ret

def iMovReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.mov (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iMovReg32 (dst src : Reg64) : JitInstr :=
  rawInstr (.mov (.reg (r32 dst)) (.regOrMem (.reg (r32 src))))

def iMovImm32 (dst : Reg64) (imm : Nat) : JitInstr :=
  rawInstr (.mov (.reg (r32 dst)) (.imm (.int64 (Int64.ofNat (imm % u32Mod)))))

def iLoad64 (dst base : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.mov (.reg (r64 dst)) (.regOrMem (.mem (addrBase base off))))

def iStore64 (base src : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.mov (.mem (addrBase base off)) (.regOrMem (.reg (r64 src))))

def iStoreImm64 (base : Reg64) (off imm : Nat) : JitInstr :=
  rawInstr (w := .W64) (.mov (.mem (addrBase base off)) (.imm (.int64 (Int64.ofNat imm))))

def iLoad32 (dst base : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.mov (.reg (r32 dst)) (.regOrMem (.mem (addrBase base off))))

def iStore32 (base src : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.mov (.mem (addrBase base off)) (.regOrMem (.reg (r32 src))))

def iLoad8Z (dst base : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.movzx (w := .W64) (w' := .W8) (.reg (r64 dst)) (.mem (addrBase base off)))

def iStore8 (base src : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.mov (.mem (addrBase base off)) (.regOrMem (.reg (r8 src))))

def iMovzx8To64 (dst src : Reg64) : JitInstr :=
  rawInstr (.movzx (w := .W64) (w' := .W8) (.reg (r64 dst)) (.reg (r8 src)))

def iLeaOff64 (dst base : Reg64) (off : Nat) : JitInstr :=
  rawInstr (.lea (r64 dst) (addrBase base off))

def iAddReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.add (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iSubReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.sub (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iImulReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.imul none (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iDivReg64 (src : Reg64) : JitInstr :=
  rawInstr (.div (.reg (r64 src)))

def iAndReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.and (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iOrReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.or (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iXorReg64 (dst src : Reg64) : JitInstr :=
  rawInstr (.xor (.reg (r64 dst)) (.regOrMem (.reg (r64 src))))

def iShlCl64 (dst : Reg64) : JitInstr :=
  rawInstr (.shl (.reg (r64 dst)) .cl)

def iShrCl64 (dst : Reg64) : JitInstr :=
  rawInstr (.shr (.reg (r64 dst)) .cl)

def iSarCl64 (dst : Reg64) : JitInstr :=
  rawInstr (.sar (.reg (r64 dst)) .cl)

def iShlImm64 (dst : Reg64) (sh : Nat) : JitInstr :=
  rawInstr (.shl (.reg (r64 dst)) (.imm8 (.int64 (Int64.ofNat sh))))

def iAddImm64 (dst : Reg64) (n : Nat) : JitInstr :=
  rawInstr (.add (.reg (r64 dst)) (.imm (.int64 (Int64.ofNat n))))

def iSubImm64 (dst : Reg64) (n : Nat) : JitInstr :=
  rawInstr (.sub (.reg (r64 dst)) (.imm (.int64 (Int64.ofNat n))))

def iCmpReg64 (a b : Reg64) : JitInstr :=
  rawInstr (.cmp (.reg (r64 a)) (.regOrMem (.reg (r64 b))))

def iCmpImm0 (a : Reg64) : JitInstr :=
  rawInstr (.cmp (.reg (r64 a)) (.imm (.int64 0)))

def iSetcc8 (cc : CondCode) (dst : Reg64) : JitInstr :=
  rawInstr (.setcc cc (.reg (r8 dst)))

def iJmpRel (fromOff toOff : Nat) : JitInstr :=
  rawInstr (w := .W64)
    (.jmp (.rel (.int64 (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))))))

def iCallRel (fromOff toOff : Nat) : JitInstr :=
  rawInstr (w := .W64)
    (.call (.rel (.int64 (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))))))

def iJccRel (cc : CondCode) (toOff : Nat) : JitInstr :=
  .jcc cc toOff

/-! ## 3. Exact Deterministic Byte-Length & Offset Layout -/

/-- Exact x86-64 machine-byte length of one lowered binary ALU/bitop/shift/cmp instruction. -/
def binOpX64Bytes (ins : Instr0) : Nat :=
  let d1 := slotDispBytes ins.src1
  let d2 := slotDispBytes ins.src2
  let dd := slotDispBytes ins.dst
  match ins.op with
  | 3 | 4 | 8 | 9 | 10 | 11 | 12 | 13 => 12 + d1 + d2 + dd
  | 5 => 13 + d1 + d2 + dd
  | 6 => 32 + d1 + d2 + dd
  | 7 => 30 + d1 + d2 + dd
  | 14 | 15 | 16 => 19 + d1 + d2 + dd
  | _ => 14 + d1 + d2 + dd

/-- Exact x86-64 machine-byte length of the body of one `LQB0` instruction (after the 22-byte
runtime fuel check/decrement prefix). -/
def instrBodyX64Bytes (ins : Instr0) : Nat :=
  match opKind ins.op with
  | .constLo => 8 + slotDispBytes ins.dst
  | .constHi => 20 + 2 * slotDispBytes ins.dst
  | .mov => 6 + slotDispBytes ins.src1 + slotDispBytes ins.dst
  | .binOp => binOpX64Bytes ins
  | .load =>
    let ldB := if ins.op == opLoad8 then 4 else if ins.op == opLoad32 then 2 else 3
    9 + ldB + slotDispBytes ins.src1 + slotDispBytes ins.dst
  | .store =>
    let stB := if ins.op == opStore8 then 2 else if ins.op == opStore32 then 2 else 3
    9 + stB + slotDispBytes ins.src1 + slotDispBytes ins.src2
  | .jmp => 5
  | .jnz => 13 + slotDispBytes ins.src1
  | .call => 78 + slotDispBytes ins.src1 + slotDispBytes ins.dst
  | .ret => 4 + slotDispBytes ins.src1
  | .checkMem => 29 + slotDispBytes ins.src1
  | .checkDepth => 10
  | .trap | .bad => 5

/-- Exact x86-64 machine-byte length emitted for a single `LQB0` instruction `ins`
(22-byte fuel check/decrement prefix + opcode body). -/
def instrX64Bytes (ins : Instr0) : Nat :=
  jitFuelPrefixBytes + instrBodyX64Bytes ins

/-- Total x86-64 machine-byte length for a list of `LQB0` instructions. -/
def codeX64Bytes : List Instr0 → Nat
  | [] => 0
  | ins :: rest => instrX64Bytes ins + codeX64Bytes rest

/-- Exact x86-64 machine-byte length for one function prologue. -/
def fnPrologueBytes (fn : FlatFn0) : Nat :=
  38 + slotDispBytes fn.numArgs

/-- Total x86-64 machine-byte length for one lowered `FlatFn0` (prologue + body). -/
def fnX64Bytes (fn : FlatFn0) : Nat :=
  fnPrologueBytes fn + codeX64Bytes fn.code

/-- Total x86-64 machine-byte length for a list of `FlatFn0`s. -/
def fnsX64Bytes : List FlatFn0 → Nat
  | [] => 0
  | fn :: rest => fnX64Bytes fn + fnsX64Bytes rest

/-- Starting x86-64 byte offset of function `fnIdx` inside `lowerMod m`. -/
def fnStartOffAux (acc : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | fn :: rest, k + 1 => fnStartOffAux (acc + fnX64Bytes fn) rest k

def fnStartOff (m : FlatMod0) (fnIdx : Nat) : Nat :=
  fnStartOffAux jitEntryStubBytes m.fns fnIdx

/-- x86-64 byte offset of `LQB0` instruction `pc` within `code`. -/
def pcOffsetAux (acc : Nat) : List Instr0 → Nat → Nat
  | [], _ => acc
  | _, 0 => acc
  | ins :: rest, k + 1 => pcOffsetAux (acc + instrX64Bytes ins) rest k

/-- Starting x86-64 byte offset of `LQB0` `(fnIdx, pc)` inside `lowerMod m`. -/
def instrStartOff (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | none => fnStartOff m fnIdx
  | some fn => pcOffsetAux (fnStartOff m fnIdx + fnPrologueBytes fn) fn.code pc

/-- Total x86-64 machine-byte size of `lowerMod m`. -/
def totalX64Bytes (m : FlatMod0) : Nat :=
  jitEntryStubBytes + fnsX64Bytes m.fns

/-! ## 4. Direct Lowering of Entry Stub, Function Prologue, & All 30 Opcodes (`0..29`) -/

/-- Fixed 227-byte System V AMD64 entry stub (`0..226`):
- `0..35`: push `RBX..R15` (48 B), pin `(RBX, RBP, R14, [R14+8]:=fuel(R9), R15, R12, R13)`
- `36..74`: copy `inLen` bytes from `RDI` into `RBX` (leaving `RDX = RBX + inLen`)
- `75..110`: zero dirty-arena tail `[inLen .. arenaLen)` (Wave 1 P0-6)
- `111..151`: populate `fn0`'s 6-register ABI `(r0..r5)` in frame `0` (static `m.outLen`)
- `152..156`: `CALL fn0` (pushes `jitOkOff = 157`, jumps to `jitEntryStubBytes = 227`)
- `157..174` (`jitOkOff`): write `status = 0`, pop `R15..RBX`, `RET`
- `175..200` (`jitTrapOff`): write `status = 1`, `RAX := 0`, `RSP := R13`, pop `R15..RBX`, `RET`
- `201..226` (`jitOofOff`): write `status = 2`, `RAX := 0`, `RSP := R13`, pop `R15..RBX`, `RET` -/
def lowerEntryStub (m : FlatMod0) : List JitInstr :=
  [ -- 0..9: push all 6 SysV callee-saved GPRs (48 bytes)
    iPush .rbx
  , iPush .rbp
  , iPush .r12
  , iPush .r13
  , iPush .r14
  , iPush .r15
    -- 10..35: pin JIT machine registers & store initial runtime fuel (`R9`) at `[R14 + 8]`
  , iMovReg64 .rbx .rdx
  , iMovReg64 .rbp .rcx
  , iMovReg64 .r14 .r8
  , iStore64 .r14 .r9 8
  , iLeaOff64 .r15 .r14 jitFrameHdrBytes
  , iMovImm32 .r12 (m.maxDepth % u32Mod)
  , iMovReg64 .r13 .rsp
    -- 36..74: copy inLen bytes from RDI into RBX (leaving RDX = RBX + inLen)
  , iMovReg64 .rdx .rbx
  , iMovReg64 .rcx .rsi
  , iCmpImm0 .rcx
  , iJccRel .z jitZeroSetupOff
  , iLoad8Z .rax .rdi 0
  , iStore8 .rdx .rax 0
  , iAddImm64 .rdi 1
  , iAddImm64 .rdx 1
  , iSubImm64 .rcx 1
  , iJmpRel 70 jitCopyLoopOff
    -- 75..110: zero dirty-arena tail bytes [inLen .. arenaLen) (Wave 1 P0-6)
  , iMovReg64 .rcx .rbp
  , iSubReg64 .rcx .rsi
  , iMovImm32 .rax 0
  , iCmpImm0 .rcx
  , iJccRel .z jitAbiInitOff
  , iStore8 .rdx .rax 0
  , iAddImm64 .rdx 1
  , iSubImm64 .rcx 1
  , iJmpRel 106 jitZeroLoopOff
    -- 111..151: initialize r0..r5 in frame 0 (static m.outLen)
  , iStoreImm64 .r15 0 0
  , iStore64 .r15 .rsi 8
  , iStore64 .r15 .rsi 16
  , iMovImm32 .rax (m.outLen % u32Mod)
  , iStore64 .r15 .rax 24
  , iAddReg64 .rax .rsi
  , iStore64 .r15 .rax 32
  , iMovReg64 .rdx .rbp
  , iSubReg64 .rdx .rax
  , iStore64 .r15 .rdx 40
    -- 152..156: invoke fn0 (at byte offset 227 = jitEntryStubBytes)
  , iCallRel 152 jitEntryStubBytes
    -- 157..174: L_ok epilogue (RAX holds fn0 return code, status = 0)
  , iStoreImm64 .r14 0 0
  , iPop .r15
  , iPop .r14
  , iPop .r13
  , iPop .r12
  , iPop .rbp
  , iPop .rbx
  , iRet
    -- 175..200: L_trap epilogue (status = 1, rc = 0, restore RSP from R13)
  , iStoreImm64 .r14 0 1
  , iMovImm32 .rax 0
  , iMovReg64 .rsp .r13
  , iPop .r15
  , iPop .r14
  , iPop .r13
  , iPop .r12
  , iPop .rbp
  , iPop .rbx
  , iRet
    -- 201..226: L_oof epilogue (status = 2, rc = 0, restore RSP from R13)
  , iStoreImm64 .r14 0 2
  , iMovImm32 .rax 0
  , iMovReg64 .rsp .r13
  , iPop .r15
  , iPop .r14
  , iPop .r13
  , iPop .r12
  , iPop .rbp
  , iPop .rbx
  , iRet ]

/-- Fixed 22-byte per-instruction runtime fuel check/decrement prefix:
loads `[R14 + 8]`, branches to `L_oof` (`status = 2`) when zero, else decrements and stores back. -/
def lowerFuelPrefix : List JitInstr :=
  [ iLoad64 .rax .r14 8
  , iCmpImm0 .rax
  , iJccRel .z jitOofOff
  , iSubImm64 .rax 1
  , iStore64 .r14 .rax 8 ]

/-- Deterministic 8-instruction function prologue starting at byte offset `cur`: zeros local
virtual registers `fn.numArgs .. fn.numRegs - 1` (hardware `CALL` already pushed the return
address onto the native stack). -/
def lowerFnPrologue (cur : Nat) (fn : FlatFn0) : List JitInstr :=
  let checkOff := cur + 8 + slotDispBytes fn.numArgs
  let doneOff := checkOff + 30
  [ iLeaOff64 .rdi .r15 (slotOff fn.numArgs)
  , iMovImm32 .rcx ((fn.numRegs - fn.numArgs) % u32Mod)
  , iCmpImm0 .rcx
  , iJccRel .z doneOff
  , iStoreImm64 .rdi 0 0
  , iAddImm64 .rdi 8
  , iSubImm64 .rcx 1
  , iJmpRel (checkOff + 25) checkOff ]

/-- Lower one binary ALU/bitop/shift/cmp `LQB0` opcode (`3..16`) starting at byte offset `cur`. -/
def lowerBinOp (cur : Nat) (ins : Instr0) : List JitInstr :=
  let ld1 := iLoad64 .rax .r15 (slotOff ins.src1)
  let ld2 := iLoad64 .rcx .r15 (slotOff ins.src2)
  let st := iStore64 .r15 .rax (slotOff ins.dst)
  let d1 := slotDispBytes ins.src1
  let d2 := slotDispBytes ins.src2
  match ins.op with
  | 3 => [ld1, ld2, iAddReg64 .rax .rcx, st]
  | 4 => [ld1, ld2, iSubReg64 .rax .rcx, st]
  | 5 => [ld1, ld2, iImulReg64 .rax .rcx, st]
  | 6 =>
    let doneOff := cur + 29 + d1 + d2
    [ ld2
    , iMovImm32 .rax 0
    , iCmpImm0 .rcx
    , iJccRel .z doneOff
    , ld1
    , iMovImm32 .rdx 0
    , iDivReg64 .rcx
    , st ]
  | 7 =>
    let doneOff := cur + 27 + d1 + d2
    [ ld1
    , ld2
    , iMovReg64 .rdx .rax
    , iCmpImm0 .rcx
    , iJccRel .z doneOff
    , iMovImm32 .rdx 0
    , iDivReg64 .rcx
    , iStore64 .r15 .rdx (slotOff ins.dst) ]
  | 8 => [ld1, ld2, iAndReg64 .rax .rcx, st]
  | 9 => [ld1, ld2, iOrReg64 .rax .rcx, st]
  | 10 => [ld1, ld2, iXorReg64 .rax .rcx, st]
  | 11 => [ld1, ld2, iShlCl64 .rax, st]
  | 12 => [ld1, ld2, iShrCl64 .rax, st]
  | 13 => [ld1, ld2, iSarCl64 .rax, st]
  | 14 => [ld1, ld2, iCmpReg64 .rax .rcx, iSetcc8 .z .rax, iMovzx8To64 .rax .rax, st]
  | 15 => [ld1, ld2, iCmpReg64 .rax .rcx, iSetcc8 .c .rax, iMovzx8To64 .rax .rax, st]
  | 16 => [ld1, ld2, iCmpReg64 .rax .rcx, iSetcc8 .l .rax, iMovzx8To64 .rax .rax, st]
  | _ => [ld1, ld2, iMovImm32 .rax 0, st]

/-- Lower the body of one `LQB0` instruction `ins` at `(fnIdx, pc)` starting at body byte offset
`cur` (after the 22-byte runtime fuel check/decrement prefix). -/
def lowerInstrBodyAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List JitInstr :=
  match opKind ins.op with
  | .constLo =>
    [ iMovImm32 .rax (ins.imm % u32Mod)
    , iStore64 .r15 .rax (slotOff ins.dst) ]
  | .constHi =>
    [ iLoad64 .rax .r15 (slotOff ins.dst)
    , iMovReg32 .rax .rax
    , iMovImm32 .rdx (ins.imm % u32Mod)
    , iShlImm64 .rdx 32
    , iOrReg64 .rax .rdx
    , iStore64 .r15 .rax (slotOff ins.dst) ]
  | .mov =>
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iStore64 .r15 .rax (slotOff ins.dst) ]
  | .binOp => lowerBinOp cur ins
  | .load =>
    let ldOp :=
      if ins.op == opLoad8 then iLoad8Z .rax .rax 0
      else if ins.op == opLoad32 then iLoad32 .rax .rax 0
      else iLoad64 .rax .rax 0
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iAddReg64 .rax .rbx
    , ldOp
    , iStore64 .r15 .rax (slotOff ins.dst) ]
  | .store =>
    let stOp :=
      if ins.op == opStore8 then iStore8 .rax .rcx 0
      else if ins.op == opStore32 then iStore32 .rax .rcx 0
      else iStore64 .rax .rcx 0
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iLoad64 .rcx .r15 (slotOff ins.src2)
    , iAddReg64 .rax .rbx
    , stOp ]
  | .jmp =>
    [ iJmpRel cur (instrStartOff m fnIdx ins.imm) ]
  | .jnz =>
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iCmpImm0 .rax
    , iJccRel .nz (instrStartOff m fnIdx ins.imm) ]
  | .call =>
    let checkOff := cur + 15 + slotDispBytes ins.src1
    let afterCopyOff := checkOff + 33
    let callOff := afterCopyOff + 11
    [ iLeaOff64 .rdi .r15 (slotOff ins.src1)
    , iLeaOff64 .rsi .r15 jitFrameBytes
    , iMovImm32 .rcx (ins.src2 % u32Mod)
    , iCmpImm0 .rcx
    , iJccRel .z afterCopyOff
    , iLoad64 .rax .rdi 0
    , iStore64 .rsi .rax 0
    , iAddImm64 .rdi 8
    , iAddImm64 .rsi 8
    , iSubImm64 .rcx 1
    , iJmpRel (checkOff + 28) checkOff
    , iAddImm64 .r15 jitFrameBytes
    , iSubImm64 .r12 1
    , iCallRel callOff (fnStartOff m ins.imm)
    , iSubImm64 .r15 jitFrameBytes
    , iAddImm64 .r12 1
    , iStore64 .r15 .rax (slotOff ins.dst) ]
  | .ret =>
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iRet ]
  | .checkMem =>
    let wEff := if ins.imm < u32Mod then ins.imm else maxArenaLen + 1
    [ iLoad64 .rax .r15 (slotOff ins.src1)
    , iMovImm32 .rdx wEff
    , iMovReg64 .rcx .rbp
    , iSubReg64 .rcx .rdx
    , iJccRel .c jitTrapOff
    , iCmpReg64 .rcx .rax
    , iJccRel .c jitTrapOff ]
  | .checkDepth =>
    [ iCmpImm0 .r12
    , iJccRel .z jitTrapOff ]
  | .trap | .bad =>
    [ iJmpRel cur jitTrapOff ]

/-- Lower one `LQB0` instruction `ins` at `(fnIdx, pc)` starting at byte offset `cur`
(22-byte fuel check/decrement prefix + opcode body). -/
def lowerInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) : List JitInstr :=
  lowerFuelPrefix ++ lowerInstrBodyAt m fnIdx (cur + jitFuelPrefixBytes) ins

def lowerCodeAux (m : FlatMod0) (fnIdx : Nat) : Nat → List Instr0 → List JitInstr
  | _, [] => []
  | cur, ins :: rest =>
    lowerInstrAt m fnIdx cur ins ++ lowerCodeAux m fnIdx (cur + instrX64Bytes ins) rest

def lowerFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) : List JitInstr :=
  lowerFnPrologue cur fn ++ lowerCodeAux m fnIdx (cur + fnPrologueBytes fn) fn.code

def lowerFnsAux (m : FlatMod0) : Nat → Nat → List FlatFn0 → List JitInstr
  | _, _, [] => []
  | fnIdx, cur, fn :: rest =>
    lowerFnAt m fnIdx cur fn ++ lowerFnsAux m (fnIdx + 1) (cur + fnX64Bytes fn) rest

/-- Lower an entire `FlatMod0` directly into a flat sequence of x86-64 `JitInstr`s. -/
def lowerMod (m : FlatMod0) : List JitInstr :=
  lowerEntryStub m ++ lowerFnsAux m 0 jitEntryStubBytes m.fns

/-! ## 5. Direct `Amd64/AsmV2` Machine-Byte Emission (`jitCompileMod`, `jitCompileLqb0`) -/

/-- Encode one self-contained x86-64 `JitInstr` at byte offset `curOff` directly via
`Amd64.AsmV2.encodeDirectiveAt`. -/
def encodeJitInstr (curOff : Nat) (ji : JitInstr) : Except String (List UInt8) := do
  let (bs, _) ← encodeDirectiveAt .allRel32 (jitInstrLookup ji) curOff 0
    (.instr (jitInstrToKraken ji))
  .ok bs

def encodeJitInstrsAux : Nat → List JitInstr → ByteArray → Except String ByteArray
  | _, [], buf => .ok buf
  | curOff, ji :: rest, buf => do
    let bs ← encodeJitInstr curOff ji
    encodeJitInstrsAux (curOff + bs.length) rest (pushBytes buf bs)

/-- Encode a list of x86-64 `JitInstr`s directly to machine bytes. -/
def encodeJitInstrs (ins : List JitInstr) : Except String ByteArray :=
  encodeJitInstrsAux 0 ins ByteArray.empty

/-- Compile any `FlatMod0` through unconditional `sfiWrap` directly into a verified x86-64
`CodeImage` (entry `"lqb0_jit_entry"` at offset `0`, zero relocations). -/
def jitCompileMod (p : FlatMod0) : Except String CodeImage :=
  let m := sfiWrap p
  if totalX64Bytes m < jitMaxBytes then do
    let bytes ← encodeJitInstrs (lowerMod m)
    .ok { arch := .x86_64, text := bytes, entries := [(jitEntrySym, 0)] }
  else
    .error "JitX64: lowered code exceeds 32-bit x86-64 branch range"

/-- Compile a `SizedBytes` `Nat` `LQB0` program literal directly into a verified x86-64
`CodeImage` (decoding symbolically against `Lqb0.lqb0Magic`, mapping malformed inputs to
`trapMod0`). -/
def jitCompileLqb0 (prog : Nat) : Except String CodeImage :=
  match decodeMod0 prog with
  | none => jitCompileMod trapMod0
  | some p => jitCompileMod p

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64
