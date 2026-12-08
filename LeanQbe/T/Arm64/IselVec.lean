module

public import LeanQbe.T.Arm64.Frame
public import LeanQbe.T.Arm64.IselCore

/-!
# AAPCS64 AArch64 NEON `v128` Vector Instruction Selection (`armVec`)

Target-level `VecIsa Reg VReg ArmCond Directive` instantiation for Phase-1 AArch64 NEON SIMD:
* AAPCS64 register bank: `v0..v7` args/rets, `v0..v7, v16..v29` allocatable (`22` regs),
  `v30, v31` scratch (`2` regs), **`v8..v15` completely untouched** (zero prologue/epilogue
  spill overhead; static + dynamic `d8..d15` / `q8..q15` preservation).
* 128-bit vector types: `v4i32` (`.v4s`), `v2i64` (`.v2d`), plus 64-bit `v2i32` pack/unpack
  bridge (`vecSlotWidth := some .w64`).
* Zero-vector-scratch 64/128-bit immediate materialization (`armMovImmI .X16` + `fmov d` / `ins`).
* Odd-8-byte stack slot support (`ldr`/`str q` for 16B-aligned offsets, `ldur`/`stur q` for
  odd offsets `≤ 255`, `[sp, x16]` fallback for large offsets).
* Non-destructive 3-operand NEON ALU (`add`/`sub` `.4s`/`.2d`, `and`/`orr`/`eor`/`mvn` `.16b`,
  `shl`/`ushr` uniform-imm shifts, alias-safe 3-insn `rotr`, 1-insn `ext.16b` dword rotations
  `0x39`/`0x4E`/`0x93`/`0xE4`, full 256-imm `blendw` via `bsl.16b`, and zero-scalar-spill
  `mkpair`/`unpair` bridges across `i32×i32 ↔ v2i32 ↔ v4i32` and `i64×i64 ↔ v2i64`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. AAPCS64 NEON Register Bank & Type Predicates -/

/-- AAPCS64 callee-saved SIMD registers `v8..v15` (`d8..d15`) — strictly untouched by `armVec`. -/
@[reducible] def armVecCalleeSaved : List VReg :=
  [.V8, .V9, .V10, .V11, .V12, .V13, .V14, .V15]

/-- Scratch NEON registers reserved for vector lowering (`v30`, `v31`). -/
@[reducible] def armVecScratch : List VReg := [.V30, .V31]

/-- Allocatable caller-saved NEON registers (`v0..v7`, `v16..v29` — `22` registers). -/
@[reducible] def armVecAllocatable : List VReg :=
  [.V0, .V1, .V2, .V3, .V4, .V5, .V6, .V7,
   .V16, .V17, .V18, .V19, .V20, .V21, .V22, .V23,
   .V24, .V25, .V26, .V27, .V28, .V29]

/-- AAPCS64 vector argument registers (`v0..v7`). -/
@[reducible] def armVecArgRegs : List VReg :=
  [.V0, .V1, .V2, .V3, .V4, .V5, .V6, .V7]

/-- AAPCS64 vector return registers (`v0..v7`). -/
@[reducible] def armVecRetRegs : List VReg :=
  [.V0, .V1, .V2, .V3, .V4, .V5, .V6, .V7]

/-- True iff `t` is a balanced tree of `i32` lanes. -/
def armIsI32Vec : Ty → Bool
  | .bits 32 => true
  | .pair a b => a == b && armIsI32Vec a
  | _ => false

/-- True iff `t` is a balanced tree of `i64` lanes. -/
def armIsI64Vec : Ty → Bool
  | .bits 64 => true
  | .pair a b => a == b && armIsI64Vec a
  | _ => false

/-- True iff `t` is a balanced `i32` or `i64` vector/leaf type. -/
@[reducible] def armIsVecBits (t : Ty) : Bool :=
  armIsI32Vec t || armIsI64Vec t

/-- True iff `t` is a 128-bit packed `.pair` NEON vector (`v4i32` or `v2i64`). -/
def armIs128Vec : Ty → Bool
  | .pair a b => armIsVecBits (.pair a b) && (Ty.pair a b).size == 128
  | _ => false

/-- True iff `t` is a 64-bit sub-vector bridge (`v2i32`). -/
def armIsBridgeSubVec : Ty → Bool
  | .pair a b => armIsI32Vec (.pair a b) && (Ty.pair a b).size == 64
  | _ => false

/-- AAPCS64 128-bit SIMD ABI vector types (`v4i32`, `v2i64`). -/
def armIsAbiVec (t : Ty) : Bool :=
  armIs128Vec t

/-- Stack-slot width for NEON packed vectors (`v4i32`, `v2i64`) and 64-bit `v2i32` bridge. -/
def armVecSlotWidth : Ty → Option SlotWidth
  | .pair a b =>
    let t := .pair a b
    if armIsVecBits t then
      match t.size with
      | 64 => some .w64
      | 128 => some .w128
      | _ => none
    else none
  | _ => none

/-- Byte access scale (`8` or `16`) for NEON vector memory accesses. -/
def armVecMemScale (t : Ty) : Option Nat :=
  match armVecSlotWidth t with
  | some .w64 => some 8
  | some .w128 => some 16
  | _ => none

/-- NEON `Instr` constructor wrapping `Operation.NEON`. -/
abbrev armNeonI (op : NeonOp) : Instr :=
  { operation_size := .W64, operation := .NEON op }

/-- NEON `Directive` constructor wrapping `Operation.NEON`. -/
abbrev armNeonD (op : NeonOp) : Directive :=
  .instr (armNeonI op)

/-- Map `VReg` to its architectural register index `0..31`. -/
def armVRegIdx : VReg → Nat
  | .V0 => 0 | .V1 => 1 | .V2 => 2 | .V3 => 3 | .V4 => 4 | .V5 => 5 | .V6 => 6 | .V7 => 7
  | .V8 => 8 | .V9 => 9 | .V10 => 10 | .V11 => 11 | .V12 => 12 | .V13 => 13 | .V14 => 14
  | .V15 => 15 | .V16 => 16 | .V17 => 17 | .V18 => 18 | .V19 => 19 | .V20 => 20 | .V21 => 21
  | .V22 => 22 | .V23 => 23 | .V24 => 24 | .V25 => 25 | .V26 => 26 | .V27 => 27 | .V28 => 28
  | .V29 => 29 | .V30 => 30 | .V31 => 31

/-- Inverse of `armVRegIdx` for `0..31`. -/
def armVRegOfIdx? : Nat → Option VReg
  | 0 => some .V0 | 1 => some .V1 | 2 => some .V2 | 3 => some .V3
  | 4 => some .V4 | 5 => some .V5 | 6 => some .V6 | 7 => some .V7
  | 8 => some .V8 | 9 => some .V9 | 10 => some .V10 | 11 => some .V11
  | 12 => some .V12 | 13 => some .V13 | 14 => some .V14 | 15 => some .V15
  | 16 => some .V16 | 17 => some .V17 | 18 => some .V18 | 19 => some .V19
  | 20 => some .V20 | 21 => some .V21 | 22 => some .V22 | 23 => some .V23
  | 24 => some .V24 | 25 => some .V25 | 26 => some .V26 | 27 => some .V27
  | 28 => some .V28 | 29 => some .V29 | 30 => some .V30 | 31 => some .V31
  | _ => none

/-! ## 2. Unreachable `> 128`-Bit Slot-Width Sentinel Encoding (Rejected by `abiClean`)

`LeanQbe.T.VecTarget` quantifies `vmov`/`vslotSt`/`vslotLd` over all `SlotWidth` constructors
(`.w64`, `.w128`, `.w256`, `.w512`). Real AArch64 NEON programs compiled with `armNeonLegalTarget`
(`PackOracle.g13 [128] [i32, i64]`) ONLY ever emit `.w64` and `.w128`, which lower to genuine
hardware NEON instructions. The unreachable `.w256`/`.w512` cases emit a tagged `.byteArray`
sentinel that `Native.abiClean` rejects, keeping `Target.lean` and `Rega*.lean` 100% untouched. -/

/-- Decoded unreachable `> 128`-bit vector move/spill sentinel. -/
inductive ArmWideSentinel where
  | vmov (vd vs : VReg)
  | vslotSt (is512 : Bool) (off : BitVec 64) (vr : VReg)
  | vslotLd (is512 : Bool) (vd : VReg) (off : BitVec 64)
  deriving DecidableEq, Repr

/-- Encode a 64-bit unsigned integer into 8 little-endian bytes. -/
def u64ToBytes8 (x : BitVec 64) : List UInt8 :=
  [ UInt8.ofNat (x.toNat % 256)
  , UInt8.ofNat ((x.toNat / 256) % 256)
  , UInt8.ofNat ((x.toNat / 65536) % 256)
  , UInt8.ofNat ((x.toNat / 16777216) % 256)
  , UInt8.ofNat ((x.toNat / 4294967296) % 256)
  , UInt8.ofNat ((x.toNat / 1099511627776) % 256)
  , UInt8.ofNat ((x.toNat / 281474976710656) % 256)
  , UInt8.ofNat ((x.toNat / 72057594037927936) % 256) ]

/-- Decode 8 little-endian bytes into a 64-bit `BitVec`. -/
def bytes8ToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))))

/-- Encode an unreachable `> 128`-bit sentinel into a non-empty `ByteArray`. -/
def encodeArmWideSentinel : ArmWideSentinel → ByteArray
  | .vmov vd vs =>
    ByteArray.mk #[0xAE, 0x51, 0x4E, 0x01, 0x00,
      UInt8.ofNat (armVRegIdx vd), UInt8.ofNat (armVRegIdx vs), 0x00]
  | .vslotSt is512 off vr =>
    let b := u64ToBytes8 off
    ByteArray.mk (#[0xAE, 0x51, 0x4E, 0x02, if is512 then 1 else 0,
      UInt8.ofNat (armVRegIdx vr), 0x00, 0x00] ++ b.toArray)
  | .vslotLd is512 vd off =>
    let b := u64ToBytes8 off
    ByteArray.mk (#[0xAE, 0x51, 0x4E, 0x03, if is512 then 1 else 0,
      UInt8.ofNat (armVRegIdx vd), 0x00, 0x00] ++ b.toArray)

/-- Decode a tagged `> 128`-bit sentinel `ByteArray`, returning `none` for all other byte arrays. -/
def decodeArmWideSentinel (arr : ByteArray) : Option ArmWideSentinel :=
  match arr.data.toList with
  | [0xAE, 0x51, 0x4E, 0x01, 0x00, vd, vs, 0x00] => do
    let d ← armVRegOfIdx? vd.toNat
    let s ← armVRegOfIdx? vs.toNat
    some (.vmov d s)
  | [0xAE, 0x51, 0x4E, 0x02, w, vr, 0x00, 0x00, b0, b1, b2, b3, b4, b5, b6, b7] => do
    let r ← armVRegOfIdx? vr.toNat
    if w == 0 || w == 1 then
      some (.vslotSt (w == 1) (bytes8ToU64 b0 b1 b2 b3 b4 b5 b6 b7) r)
    else none
  | [0xAE, 0x51, 0x4E, 0x03, w, vd, 0x00, 0x00, b0, b1, b2, b3, b4, b5, b6, b7] => do
    let d ← armVRegOfIdx? vd.toNat
    if w == 0 || w == 1 then
      some (.vslotLd (w == 1) d (bytes8ToU64 b0 b1 b2 b3 b4 b5 b6 b7))
    else none
  | _ => none

/-! ## 3. Vector Moves, Immediates, Stack Slots, and Memory Access -/

/-- Internal instruction stream for `armVmov` at `.w64`/`.w128` (`orr vd.16b, vs.16b, vs.16b`). -/
def armVmov128Ins (vd vs : VReg) : List Instr :=
  [armNeonI (.VBIT2 .orr vd vs vs)]

/-- Vector register move (`orr vd.16b, vs.16b, vs.16b` at `.w64`/`.w128`; sentinel above 128b). -/
def armVmov (w : SlotWidth) (vd vs : VReg) : List Directive :=
  match w with
  | .w64 | .w128 => emitClean (armVmov128Ins vd vs)
  | .w256 | .w512 => [.byteArray (encodeArmWideSentinel (.vmov vd vs))]

/-- Zero-vector-scratch 64-bit NEON immediate materialization (`armMovImmI .X16` + `fmov d`). -/
def armVmovi64Ins (vd : VReg) (lo : BitVec 64) : List Instr :=
  armMovImmI .X16 lo ++ [armNeonI (.FMOV_D_X vd (zr .X16 .W64))]

/-- Zero-vector-scratch 128-bit NEON immediate materialization (fast-paths `hi == 0` and
`hi == lo`, using only GPR scratch `.X16` and destination `vd`). -/
def armVmovi128Ins (vd : VReg) (c : BitVec 128) : List Instr :=
  let lo := c.extractLsb' 0 64
  let hi := c.extractLsb' 64 64
  if hi == 0#64 then
    armMovImmI .X16 lo ++ [armNeonI (.FMOV_D_X vd (zr .X16 .W64))]
  else if hi == lo then
    armMovImmI .X16 lo ++
      [armNeonI (.FMOV_D_X vd (zr .X16 .W64)), armNeonI (.INS_D1_X vd (zr .X16 .W64))]
  else
    armMovImmI .X16 lo ++ [armNeonI (.FMOV_D_X vd (zr .X16 .W64))] ++
      armMovImmI .X16 hi ++ [armNeonI (.INS_D1_X vd (zr .X16 .W64))]

/-- Internal instruction stream for `armVmovi` (`.w64` / `.w128`; `none` above 128 bits). -/
def armVmoviIns (w : SlotWidth) (vd : VReg) (c : BitVec 512) : Option (List Instr) :=
  match w with
  | .w64 => some (armVmovi64Ins vd (c.extractLsb' 0 64))
  | .w128 => some (armVmovi128Ins vd (c.extractLsb' 0 128))
  | .w256 | .w512 => none

/-- Vector immediate materialization (zero vector scratch; preserves flags). -/
def armVmovi (w : SlotWidth) (vd : VReg) (c : BitVec 512) : Option (List Directive) :=
  emitCleanOpt (armVmoviIns w vd c)

/-- Internal instruction stream for 64/128-bit vector stack slot store (`[sp + 8*i]`).
Handles odd 8-byte slots cleanly via `stur q` (`8*i ≤ 255`) or `[sp, x16]` fallback. -/
def armVslotSt128Ins (w : VecMemW) (i : Nat) (vs : VReg) : List Instr :=
  let o := 8 * i
  match w with
  | .w64 =>
    if Nat.blt o 32768 then [armNeonI (.VSTR .w64 vs (atOff .SP o))]
    else armMovImmI .X16 (BitVec.ofNat 64 o) ++ [armNeonI (.VSTR .w64 vs (armAtSpIdx .X16))]
  | .w128 =>
    if i % 2 == 0 && Nat.blt o 65536 then
      [armNeonI (.VSTR .w128 vs (atOff .SP o))]
    else if Nat.ble o 255 then
      [armNeonI (.VSTUR .w128 vs { base := .low .SP .W64, imm := .int64 (Int64.ofNat o) })]
    else
      armMovImmI .X16 (BitVec.ofNat 64 o) ++ [armNeonI (.VSTR .w128 vs (armAtSpIdx .X16))]

/-- Internal instruction stream for 64/128-bit vector stack slot load (`[sp + 8*i]`). -/
def armVslotLd128Ins (w : VecMemW) (vd : VReg) (i : Nat) : List Instr :=
  let o := 8 * i
  match w with
  | .w64 =>
    if Nat.blt o 32768 then [armNeonI (.VLDR .w64 vd (atOff .SP o))]
    else armMovImmI .X16 (BitVec.ofNat 64 o) ++ [armNeonI (.VLDR .w64 vd (armAtSpIdx .X16))]
  | .w128 =>
    if i % 2 == 0 && Nat.blt o 65536 then
      [armNeonI (.VLDR .w128 vd (atOff .SP o))]
    else if Nat.ble o 255 then
      [armNeonI (.VLDUR .w128 vd { base := .low .SP .W64, imm := .int64 (Int64.ofNat o) })]
    else
      armMovImmI .X16 (BitVec.ofNat 64 o) ++ [armNeonI (.VLDR .w128 vd (armAtSpIdx .X16))]

/-- Store `w`-bit vector `vs` into stack slot `i` (`str d`/`str q`/`stur q` at `≤ 128` bits). -/
def armVslotSt (w : SlotWidth) (i : Nat) (vs : VReg) : List Directive :=
  match w with
  | .w64 => emitClean (armVslotSt128Ins .w64 i vs)
  | .w128 => emitClean (armVslotSt128Ins .w128 i vs)
  | .w256 => [.byteArray (encodeArmWideSentinel (.vslotSt false (BitVec.ofNat 64 (8 * i)) vs))]
  | .w512 => [.byteArray (encodeArmWideSentinel (.vslotSt true (BitVec.ofNat 64 (8 * i)) vs))]

/-- Load stack slot `i` into `w`-bit vector `vd` (`ldr d`/`ldr q`/`ldur q` at `≤ 128` bits). -/
def armVslotLd (w : SlotWidth) (vd : VReg) (i : Nat) : List Directive :=
  match w with
  | .w64 => emitClean (armVslotLd128Ins .w64 vd i)
  | .w128 => emitClean (armVslotLd128Ins .w128 vd i)
  | .w256 => [.byteArray (encodeArmWideSentinel (.vslotLd false vd (BitVec.ofNat 64 (8 * i))))]
  | .w512 => [.byteArray (encodeArmWideSentinel (.vslotLd true vd (BitVec.ofNat 64 (8 * i))))]

/-- Emit single NEON load (`ldr`/`ldur` for `d`/`q`) from prepared `AddrExpr`. -/
def armVloadDirI (w : VecMemW) (vd : VReg) (addr : AddrExpr) : Instr :=
  let scale := match w with | .w64 => 8 | .w128 => 16
  match armUnscaledAddr? scale addr with
  | some u => armNeonI (.VLDUR w vd u)
  | none => armNeonI (.VLDR w vd addr)

/-- Emit single NEON store (`str`/`stur` for `d`/`q`) to prepared `AddrExpr`. -/
def armVstoreDirI (w : VecMemW) (vs : VReg) (addr : AddrExpr) : Instr :=
  let scale := match w with | .w64 => 8 | .w128 => 16
  match armUnscaledAddr? scale addr with
  | some u => armNeonI (.VSTUR w vs u)
  | none => armNeonI (.VSTR w vs addr)

/-- Internal instruction stream for `armVload` (unaligned-safe `ldr`/`ldur` `q`/`d`). -/
def armVloadIns (t : Ty) (vd : VReg) (a : AddrArg Reg) : Option (List Instr × FlagMask) :=
  match armVecSlotWidth t with
  | some .w64 =>
    if !armAddrValid 8 a then none
    else
      let (pre, addr) := armSetupAddrIns 8 a
      some (pre ++ [armVloadDirI .w64 vd addr], maskNone)
  | some .w128 =>
    if !armAddrValid 16 a then none
    else
      let (pre, addr) := armSetupAddrIns 16 a
      some (pre ++ [armVloadDirI .w128 vd addr], maskNone)
  | _ => none

/-- Unaligned-safe NEON vector memory load (`ldr`/`ldur` `q` or `d`, preserving flags). -/
def armVload (t : Ty) (vd : VReg) (a : AddrArg Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armVloadIns t vd a)

/-- Internal instruction stream for `armVstore` (unaligned-safe `str`/`stur` `q`/`d`). -/
def armVstoreIns (t : Ty) (vs : VReg) (a : AddrArg Reg) : Option (List Instr × FlagMask) :=
  match armVecSlotWidth t with
  | some .w64 =>
    if !armAddrValid 8 a then none
    else
      let (pre, addr) := armSetupAddrIns 8 a
      some (pre ++ [armVstoreDirI .w64 vs addr], maskNone)
  | some .w128 =>
    if !armAddrValid 16 a then none
    else
      let (pre, addr) := armSetupAddrIns 16 a
      some (pre ++ [armVstoreDirI .w128 vs addr], maskNone)
  | _ => none

/-- Unaligned-safe NEON vector memory store (`str`/`stur` `q` or `d`, preserving flags). -/
def armVstore (t : Ty) (vs : VReg) (a : AddrArg Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armVstoreIns t vs a)

/-! ## 4. NEON Opcode Selection (`armVop` and `armSupportsVecOp`) -/

/-- If `t` is a balanced `i32` vector whose leaves share one `val.toNat % 32`, return it. -/
def armUniformI32Splat? : (t : Ty) → Val t → Option Nat
  | .bits 32, x => some (x.toNat % 32)
  | .pair a b, (x, y) => do
    let cx ← armUniformI32Splat? a x
    let cy ← armUniformI32Splat? b y
    if cx == cy then some cx else none
  | _, _ => none

/-- If `t` is a balanced `i64` vector whose leaves share one `val.toNat % 64`, return it. -/
def armUniformI64Splat? : (t : Ty) → Val t → Option Nat
  | .bits 64, x => some (x.toNat % 64)
  | .pair a b, (x, y) => do
    let cx ← armUniformI64Splat? a x
    let cy ← armUniformI64Splat? b y
    if cx == cy then some cx else none
  | _, _ => none

/-- Extract `(NeonArr, shiftCount)` for uniform immediate shift/rotate on `v4i32` or `v2i64`. -/
def armUniformShiftSplat? (t : Ty) (v : Val t) : Option (NeonArr × Nat) :=
  if armIsI32Vec t && t.size == 128 then
    (armUniformI32Splat? t v).map (.v4s, ·)
  else if armIsI64Vec t && t.size == 128 then
    (armUniformI64Splat? t v).map (.v2d, ·)
  else none

/-- Phase-1 `shufd` rotation immediates lowered in 1 instruction via `ext.16b` / `orr.16b`. -/
def armIsRotShufd (imm : BitVec 8) : Bool :=
  imm == 0x39#8 || imm == 0x4E#8 || imm == 0x93#8 || imm == 0xE4#8

/-- Compute the static 128-bit `BSL` lane mask for `blendw imm` (16-bit lane `j` is `0xFFFF`
iff `imm.getLsbD j = true`, else `0x0000`). -/
def armBlendwMask128 (imm : BitVec 8) : BitVec 128 :=
  BitVec.ofLanes 128 16 fun j => if imm.getLsbD (j % 8) then 0xFFFF#16 else 0x0000#16

/-- Lane arrangement `.v4s` (`v4i32`) or `.v2d` (`v2i64`) for a 128-bit integer vector type. -/
def armArrOf128? (t : Ty) : Option NeonArr :=
  if armIsI32Vec t && t.size == 128 then some .v4s
  else if armIsI64Vec t && t.size == 128 then some .v2d
  else none

/-- Kernel-`rfl`-safe predicate deciding Phase-1 AArch64 NEON supported vector operations. -/
def armSupportsVecOp {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  match code, args with
  | .copy t, _ => armIs128Vec t
  | .add t, _ | .sub t, _ => armIs128Vec t
  | .and t, _ | .or t, _ | .xor t, _ | .not t, _ => armIs128Vec t
  | .shl t, (_, .imm c, ()) | .lshr t, (_, .imm c, ()) | .rotr t, (_, .imm c, ()) =>
    (armUniformShiftSplat? t c).isSome
  | .shufd t imm, _ => armIs128Vec t && armIsRotShufd imm
  | .blendw t _, _ => armIs128Vec t
  | .mkpair (.bits 32) (.bits 32), _ | .unpair (.bits 32) (.bits 32), _ => true
  | .mkpair (.bits 64) (.bits 64), _ | .unpair (.bits 64) (.bits 64), _ => true
  | .mkpair a b, _ | .unpair a b, _ => a == b && armIsBridgeSubVec a
  | _, _ => false

/-- Generic 3-operand non-destructive 128-bit binary NEON emitter (zero aliasing branches!). -/
def armEmitVBin3Ins (t : Ty) (vd : VReg)
    (pa pb : PArg Reg VReg ArmCond t) (emit : VReg → VReg → VReg → Instr) : Option (List Instr) :=
  match pa, pb with
  | .vec va, .vec vb => some [emit vd va vb]
  | .vec va, .imm cb =>
    some (armVmovi128Ins .V30 ((toBits t cb).setWidth 128) ++ [emit vd va .V30])
  | .imm ca, .vec vb =>
    some (armVmovi128Ins .V30 ((toBits t ca).setWidth 128) ++ [emit vd .V30 vb])
  | .imm ca, .imm cb =>
    some (armVmovi128Ins .V30 ((toBits t ca).setWidth 128) ++
      armVmovi128Ins .V31 ((toBits t cb).setWidth 128) ++ [emit vd .V30 .V31])
  | _, _ => none

/-- Generic 128-bit unary NEON emitter (supports multi-instruction sequences like 3-insn `rotr`). -/
def armEmitVUnarySeqIns (t : Ty) (vd : VReg)
    (pa : PArg Reg VReg ArmCond t) (emit : VReg → VReg → List Instr) : Option (List Instr) :=
  match pa with
  | .vec va => some (emit vd va)
  | .imm ca => some (armVmovi128Ins .V31 ((toBits t ca).setWidth 128) ++ emit vd .V31)
  | _ => none

/-- Emit 128-bit `blendw imm` via `BSL_16B` for all 256 `imm : BitVec 8`, zero-move fast path
when `vd ≠ va ∧ vd ≠ vb`, and alias-safe scratch `.V30`/`.V31` staging otherwise. -/
def armEmitBlendwIns (t : Ty) (vd : VReg) (imm : BitVec 8)
    (pa pb : PArg Reg VReg ArmCond t) : Option (List Instr) :=
  let m := armBlendwMask128 imm
  match pa, pb with
  | .vec va, .vec vb =>
    if vd != va && vd != vb then
      some (armVmovi128Ins vd m ++ [armNeonI (.BSL_16B vd vb va)])
    else
      some (armVmovi128Ins .V30 m ++
        [armNeonI (.BSL_16B .V30 vb va), armNeonI (.VBIT2 .orr vd .V30 .V30)])
  | .vec va, .imm cb =>
    some (armVmovi128Ins .V31 ((toBits t cb).setWidth 128) ++ armVmovi128Ins .V30 m ++
      [armNeonI (.BSL_16B .V30 .V31 va), armNeonI (.VBIT2 .orr vd .V30 .V30)])
  | .imm ca, .vec vb =>
    some (armVmovi128Ins .V31 ((toBits t ca).setWidth 128) ++ armVmovi128Ins .V30 m ++
      [armNeonI (.BSL_16B .V30 vb .V31), armNeonI (.VBIT2 .orr vd .V30 .V30)])
  | .imm ca, .imm cb =>
    let res := blendWords ((toBits t ca).setWidth 128) ((toBits t cb).setWidth 128) imm
    some (armVmovi128Ins vd res)
  | _, _ => none

/-- Lower `i32` operand zero-extended into 64-bit GPR `rd` (`orr w_rd, wzr, w_r` / `armMovImmI`). -/
def armLoadI32ToGprIns (rd : XReg) : PArg Reg VReg ArmCond i32 → Option (List Instr)
  | .gpr (.reg r) => some [armIselInsI (w := .W32) (.ORR_s (zr rd .W32) (xzr .W32) (sh r))]
  | .imm c => some (armMovImmI rd (c.setWidth 64))
  | _ => none

/-- Load 64-bit GPR operand into `tmp` if immediate, or return its `XReg`. -/
def armLoadI64ToGprIns (tmp : XReg) : PArg Reg VReg ArmCond i64 → Option (List Instr × XReg)
  | .gpr (.reg r) => some ([], r)
  | .imm c => some (armMovImmI tmp c, tmp)
  | _ => none

/-- Emit `mkpair` bridge (`i32×i32 → v2i32`, `i64×i64 → v2i64`, `v2i32×v2i32 → v4i32`). -/
def armEmitMkpairIns {a b : Ty} (pas : Tup (PArg Reg VReg ArmCond) [a, b])
    (dsts : Tup (PDst Reg VReg ArmCond) [.pair a b]) : Option (List Instr × FlagMask) :=
  match a, b, pas, dsts with
  | .bits 32, .bits 32, (pa, pb, ()), (.vec vd, ()) => do
    let la ← armLoadI32ToGprIns .X16 pa
    let lb ← armLoadI32ToGprIns .X17 pb
    some (la ++ lb ++
      [ armIselInsI (w := .W64) (.ORR_s (zr .X16 .W64) (zr .X16 .W64)
          { reg := zr .X17 .W64, amount := 32, shift := .LSL })
      , armNeonI (.FMOV_D_X vd (zr .X16 .W64))
      ], maskNone)
  | .bits 64, .bits 64, (pa, pb, ()), (.vec vd, ()) => do
    let (la, ra) ← armLoadI64ToGprIns .X16 pa
    let (lb, rb) ← armLoadI64ToGprIns .X17 pb
    some (la ++ lb ++
      [ armNeonI (.FMOV_D_X vd (zr ra .W64))
      , armNeonI (.INS_D1_X vd (zr rb .W64))
      ], maskNone)
  | a, b, (pa, pb, ()), (.vec vd, ()) =>
    if _ : a = b ∧ armIsBridgeSubVec a ∧ a.size = 64 then
      match pa, pb with
      | .vec va, .vec vb => some ([armNeonI (.ZIP1_2D vd va vb)], maskNone)
      | .vec va, .imm cb =>
        some (armVmovi64Ins .V30 ((toBits b cb).setWidth 64) ++
          [armNeonI (.ZIP1_2D vd va .V30)], maskNone)
      | .imm ca, .vec vb =>
        some (armVmovi64Ins .V30 ((toBits a ca).setWidth 64) ++
          [armNeonI (.ZIP1_2D vd .V30 vb)], maskNone)
      | .imm ca, .imm cb =>
        let lo := (toBits a ca).setWidth 64
        let hi := (toBits b cb).setWidth 64
        some (armVmovi128Ins vd (hi ++ lo), maskNone)
      | _, _ => none
    else none
  | _, _, _, _ => none

/-- Emit `unpair` bridge (`v2i32 → i32×i32`, `v2i64 → i64×i64`, `v4i32 → v2i32×v2i32`),
requiring distinct outputs. -/
def armEmitUnpairIns {a b : Ty} (pas : Tup (PArg Reg VReg ArmCond) [.pair a b])
    (dsts : Tup (PDst Reg VReg ArmCond) [a, b]) : Option (List Instr × FlagMask) :=
  match a, b, pas, dsts with
  | .bits 32, .bits 32, (pa, ()), (.gpr (.reg d0), .gpr (.reg d1), ()) =>
    if d0 == d1 then none
    else match pa with
      | .vec vs =>
        some ([armNeonI (.UMOV_W_S (zr d0 .W32) vs 0),
               armNeonI (.UMOV_W_S (zr d1 .W32) vs 1)], maskNone)
      | .imm c =>
        some (armMovImmI d0 (c.1.setWidth 64) ++ armMovImmI d1 (c.2.setWidth 64), maskNone)
      | _ => none
  | .bits 64, .bits 64, (pa, ()), (.gpr (.reg d0), .gpr (.reg d1), ()) =>
    if d0 == d1 then none
    else match pa with
      | .vec vs =>
        some ([armNeonI (.FMOV_X_D (zr d0 .W64) vs),
               armNeonI (.UMOV_X_D1 (zr d1 .W64) vs)], maskNone)
      | .imm c =>
        some (armMovImmI d0 c.1 ++ armMovImmI d1 c.2, maskNone)
      | _ => none
  | a, b, (pa, ()), (.vec v0, .vec v1, ()) =>
    if v0 == v1 then none
    else if _ : a = b ∧ armIsBridgeSubVec a ∧ a.size = 64 then
      match pa with
      | .vec vs =>
        some ((if v0 == vs then [] else [armNeonI (.VBIT2 .orr v0 vs vs)]) ++
          [armNeonI (.EXT_16B v1 vs vs 8)], maskNone)
      | .imm c =>
        some (armVmovi64Ins v0 ((toBits a c.1).setWidth 64) ++
          armVmovi64Ins v1 ((toBits b c.2).setWidth 64), maskNone)
      | _ => none
    else none
  | _, _, _, _ => none

/-- Internal instruction stream for `armVop`. -/
def armVopIns {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg VReg ArmCond) sig)
    (dsts : Tup (PDst Reg VReg ArmCond) rs) : Option (List Instr × FlagMask) :=
  match code with
  | .copy t =>
    match armVecSlotWidth t, pas, dsts with
    | some .w64, (pa, ()), (.vec vd, ()) =>
      match pa with
      | .vec vs => some (armVmov128Ins vd vs, maskNone)
      | .imm c => some (armVmovi64Ins vd ((toBits t c).setWidth 64), maskNone)
      | _ => none
    | some .w128, (pa, ()), (.vec vd, ()) =>
      match pa with
      | .vec vs => some (armVmov128Ins vd vs, maskNone)
      | .imm c => some (armVmovi128Ins vd ((toBits t c).setWidth 128), maskNone)
      | _ => none
    | _, _, _ => none
  | .add t =>
    match armArrOf128? t, pas, dsts with
    | some arr, (pa, pb, ()), (.vec vd, ()) =>
      (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VADD arr d a b)).map (·, maskNone)
    | _, _, _ => none
  | .sub t =>
    match armArrOf128? t, pas, dsts with
    | some arr, (pa, pb, ()), (.vec vd, ()) =>
      (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VSUB arr d a b)).map (·, maskNone)
    | _, _, _ => none
  | .and t =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, pb, ()), (.vec vd, ()) =>
        (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VBIT2 .and d a b)).map (·, maskNone)
      | _, _ => none
  | .or t =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, pb, ()), (.vec vd, ()) =>
        (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VBIT2 .orr d a b)).map (·, maskNone)
      | _, _ => none
  | .xor t =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, pb, ()), (.vec vd, ()) =>
        (armEmitVBin3Ins t vd pa pb fun d a b => armNeonI (.VBIT2 .eor d a b)).map (·, maskNone)
      | _, _ => none
  | .not t =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, ()), (.vec vd, ()) =>
        (armEmitVUnarySeqIns t vd pa fun d a => [armNeonI (.VMVN d a)]).map (·, maskNone)
      | _, _ => none
  | .shl t =>
    match pas, dsts with
    | (pa, .imm cb, ()), (.vec vd, ()) =>
      (armUniformShiftSplat? t cb).bind fun (arr, cnt) =>
        (armEmitVUnarySeqIns t vd pa fun d a => [armNeonI (.SHL_I arr d a cnt)]).map (·, maskNone)
    | _, _ => none
  | .lshr t =>
    match pas, dsts with
    | (pa, .imm cb, ()), (.vec vd, ()) =>
      (armUniformShiftSplat? t cb).bind fun (arr, cnt) =>
        (armEmitVUnarySeqIns t vd pa fun d a =>
          if cnt == 0 then [armNeonI (.VBIT2 .orr d a a)]
          else [armNeonI (.USHR_I arr d a cnt)]).map (·, maskNone)
    | _, _ => none
  | .rotr t =>
    match pas, dsts with
    | (pa, .imm cb, ()), (.vec vd, ()) =>
      (armUniformShiftSplat? t cb).bind fun (arr, cnt) =>
        (armEmitVUnarySeqIns t vd pa fun d a =>
          if cnt == 0 then [armNeonI (.VBIT2 .orr d a a)]
          else [ armNeonI (.USHR_I arr .V30 a cnt)
               , armNeonI (.SHL_I arr d a (arr.laneBits - cnt))
               , armNeonI (.VBIT2 .orr d d .V30) ]).map (·, maskNone)
    | _, _ => none
  | .shufd t imm =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, ()), (.vec vd, ()) =>
        let emit? : Option (VReg → VReg → List Instr) :=
          if imm == 0x39#8 then some fun d a => [armNeonI (.EXT_16B d a a 4)]
          else if imm == 0x4E#8 then some fun d a => [armNeonI (.EXT_16B d a a 8)]
          else if imm == 0x93#8 then some fun d a => [armNeonI (.EXT_16B d a a 12)]
          else if imm == 0xE4#8 then some fun d a => [armNeonI (.VBIT2 .orr d a a)]
          else none
        emit?.bind fun emit => (armEmitVUnarySeqIns t vd pa emit).map (·, maskNone)
      | _, _ => none
  | .blendw t imm =>
    if !armIs128Vec t then none
    else match pas, dsts with
      | (pa, pb, ()), (.vec vd, ()) => (armEmitBlendwIns t vd imm pa pb).map (·, maskNone)
      | _, _ => none
  | .mkpair _ _ => armEmitMkpairIns pas dsts
  | .unpair _ _ => armEmitUnpairIns pas dsts
  | _ => none

/-- AArch64 NEON vector opcode lowering (`VecIsa.vop`). -/
def armVop {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg VReg ArmCond) sig)
    (dsts : Tup (PDst Reg VReg ArmCond) rs) (_vh : VariantHint) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armVopIns code pas dsts)

/-- Phase-1 AAPCS64 AArch64 NEON `VecIsa` instance. -/
@[reducible] def armVec : VecIsa Reg VReg ArmCond Directive where
  vecScratch := armVecScratch
  vecAllocatable := armVecAllocatable
  vecArgRegs := armVecArgRegs
  vecRetRegs := armVecRetRegs
  isAbiVec := armIsAbiVec
  vecSlotWidth := armVecSlotWidth
  vmov := armVmov
  vmovi := armVmovi
  vslotSt := armVslotSt
  vslotLd := armVslotLd
  vop := armVop
  vload := armVload
  vstore := armVstore
  supportsVecOp := armSupportsVecOp

/-! ## 5. NEON Machine Model (`armNeonMach`) & Frame Predicates (`armNeonFramePreds`) -/

/-- Extended AArch64 NEON machine data: concrete Kraken `MachineData` (`regs`, 128-bit `vregs`,
`status`, `dmem`) plus an abstract 384-bit ghost bank `hi` untouched by all real instructions and
used solely to close the unreachable `.w256`/`.w512` cases of `VecTarget`. -/
structure ArmNeonMData where
  base : MachineData
  hi : VReg → BitVec 384 := fun _ => 0#384

/-- Machine state for `armNeonMach`. -/
structure ArmNeonState where
  data : ArmNeonMData
  pc : Int64

/-- True iff directive `d` is an unreachable `> 128`-bit wide-slot `.byteArray` sentinel. -/
def isArmWideSentinelDir : Directive → Bool
  | .byteArray arr => (decodeArmWideSentinel arr).isSome
  | _ => false

/-- Detect an unreachable `> 128`-bit wide-slot sentinel at the end of `directivesAtAddress`. -/
def armWideSentinelAt : List (Kraken.Sized Directive) → Option (ArmWideSentinel × Nat)
  | [] => none
  | sd :: rest =>
    if sd.size == 0 then armWideSentinelAt rest
    else match rest, sd.directive with
      | [], .byteArray arr => (decodeArmWideSentinel arr).map (·, sd.size)
      | _, _ => none

/-- Abstract step for unreachable `> 128`-bit sentinels (never executed in `abiClean` programs). -/
def armWideStep (ws : ArmWideSentinel) (s : ArmNeonMData) (nextPc : Int64)
    (post : ArmNeonState → Prop) : Prop :=
  match ws with
  | .vmov vd vs =>
    post ⟨⟨{ s.base with vregs := s.base.vregs.set128 vd (s.base.vregs.get128 vs) },
      fun r => if r = vd then s.hi vs else s.hi r⟩, nextPc⟩
  | .vslotSt is512 off vr =>
    let w : SlotWidth := if is512 then .w512 else .w256
    let addr := s.base.regs.SP.toBitVec + off
    let nbytes := 8 * w.slots
    let v512 : BitVec 512 := s.hi vr ++ s.base.vregs.get128 vr
    s.base.regs.SP.toNat % 16 = 0 ∧ (Mem.loadInt s.base.dmem addr nbytes).isSome ∧
      post ⟨⟨{ s.base with
        dmem := Mem.storeInt s.base.dmem addr nbytes (v512.setWidth w.bits).toInt }, s.hi⟩, nextPc⟩
  | .vslotLd is512 vd off =>
    let w : SlotWidth := if is512 then .w512 else .w256
    let addr := s.base.regs.SP.toBitVec + off
    let nbytes := 8 * w.slots
    match Mem.loadInt s.base.dmem addr nbytes with
    | none => False
    | some iv =>
      let bv : BitVec 512 := (BitVec.ofInt w.bits iv).setWidth 512
      post ⟨⟨{ s.base with vregs := s.base.vregs.set128 vd (bv.extractLsb' 0 128) },
        fun r => if r = vd then bv.extractLsb' 128 384 else s.hi r⟩, nextPc⟩

/-- Single-step relation of `armNeonMach`: identical to real Kraken `step1 Host.exe` (leaving
ghost `hi` untouched) for every non-sentinel instruction/directive. -/
def armNeonStep (h : Host) (st : ArmNeonState) (post : ArmNeonState → Prop) : Prop :=
  letI := h
  match armWideSentinelAt (Host.exe.directivesAtAddress st.pc) with
  | some (ws, sz) => armWideStep ws st.data (st.pc + Int64.ofNat sz) post
  | none => step1 Host.exe ⟨st.data.base, st.pc⟩ fun st' =>
      post ⟨⟨st'.data, st.data.hi⟩, st'.pc⟩

/-- Kraken AArch64 NEON packaged as a `LeanQbe.T.Machine Reg VReg ArmCond Directive`. -/
@[reducible] def armNeonMach : Machine Reg VReg ArmCond Directive where
  MData := ArmNeonMData
  Addr := Int64
  State := ArmNeonState
  Host := Host
  getGpr s r := get s.base r
  getVec s v := s.hi v ++ s.base.vregs.get128 v
  evalCond s c := c.interp s.base.status
  mem s := s.base.dmem
  mkState s a := ⟨s, a⟩
  pc st := st.pc
  data st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog h := @Host.prog h
  addrOf h k := @Host.addrOf h k
  labelAddr := hostLabel
  addrBits a := a.toBitVec
  ofBits bv := Int64.ofBitVec bv
  addrBits_ofBits bv := Int64.toBitVec_ofBitVec bv
  ofBits_addrBits _ := Int64.ofBitVec_toBitVec _
  step := armNeonStep

/-- AAPCS64 Arm64 NEON frame predicates matching `armFramePreds`. -/
@[reducible] def armNeonFramePreds : FramePreds armNeonMach where
  RetAddr sp ra := armFramePreds.RetAddr sp ra
  raReg s ra := armFramePreds.raReg s.base ra
  spEntry sp := armFramePreds.spEntry sp
  spOk sp := armFramePreds.spOk sp
  Saved sp ra ns := armFramePreds.Saved sp ra ns
  CsFrame sp ra ns savedVals := armFramePreds.CsFrame sp ra ns savedVals

end LeanQbe.T.Arm64
