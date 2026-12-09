/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.SuperOpSpec
public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.Pack64NatDiv
public import LeanQbe.T.FastInterp.Pack64StdKernel
import Std.Data.HashMap

/-!
# Packed 8-Byte Little-Endian Bytecode Encoding and Translation Validator (`Pack64`)

Defines `PackedProg`: an 8-byte-per-instruction little-endian `ByteArray` bytecode representation
using `disp41` + `K=32` superinstruction opcode numbering (`0..40` primary hot ops + `K=32`
superops, `41..126` secondary ops including promoted 64-bit constant-pool/signed/32-bit ops, `255`
cold `Array Instr` escape mapping to `127` under `op & 127`), flattened comparison opcodes, a
deduplicated 64-bit constant pool (`consts : ByteArray`), and `fns`/`fnNames` metadata.

Also provides:
* Untrusted encoder `packProg : Prog → PackedProg` (fusing CFG-safe superops via `scanSuperOps`)
* Pure Boolean translation validator `checkPacked : Prog → PackedProg → Bool` checking metadata
  parity, `verifySuperWords P pp.words`, and `decodePacked pp pc = some P.code[pc]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Reserved opcode for `LimbKernel` macro-op dispatch (`128`, 256-way switch table). -/
public abbrev limbOpcode : UInt8 := 128

/-- Reserved opcode for `NatDivKernel` (`bn_divmod`) macro-op dispatch (`129`). -/
public abbrev natDivOpcode : UInt8 := 129

/-- Reserved opcode for unified stdlib kernel macro-op dispatch (`130`, alias of
`stdKernelOpcode`). -/
public abbrev memKernelOpcode : UInt8 := stdKernelOpcode

/-- Packed opcode for conditional `Instr.select d c a b` (`136`, reserving `131..135`). -/
public abbrev selectOpcode : UInt8 := 136

/-- Packed opcode for scaled 8-byte load `Instr.ld8x d b i disp (-1)` (`137`). -/
public abbrev ld8xOpcode : UInt8 := 137

/-- Packed opcode for scaled 8-byte store `Instr.st8x v b i disp` (`138`). -/
public abbrev st8xOpcode : UInt8 := 138

/-- Packed opcode for displaced 4-byte load `Instr.ld4d d b disp 0xffffffff` (`139`). -/
public abbrev ld4dOpcode : UInt8 := 139

/-- Packed opcode for displaced 4-byte store `Instr.st4d v b disp` (`140`). -/
public abbrev st4dOpcode : UInt8 := 140

/-- Packed opcode for displaced 1-byte load `Instr.ld1d d b disp 0xff` (`141`). -/
public abbrev ld1dOpcode : UInt8 := 141

/-- Packed opcode for displaced 1-byte store `Instr.st1d v b disp` (`142`). -/
public abbrev st1dOpcode : UInt8 := 142

/-- Packed 8-byte little-endian FastInterp program with deduplicated 64-bit constant pool,
cold `Instr` fallback table, validated `LimbKernelDesc` & `StdKernelEntry` side-tables, and
uninit-entry dirty-frame eligibility flag (`0` proof dependencies, `M1`-clean). -/
public structure PackedProg where
  words : ByteArray
  consts : ByteArray
  cold : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  limbs : Array LimbKernelDesc := #[]
  stdKernels : Array StdKernelEntry := #[]
  dirtyOk : Bool := false
  deriving Inhabited

/-- Maximum packed bytecode size (`< 2^32`, guaranteeing `8 * code.size < 2^32 ≤ USize.size`). -/
@[expose] public def packWordsLimit : Nat := 4294967296

/-- Maximum `Prog.code.size` (`< 2^29`, so `code.size * 8 < 2^32`). -/
@[expose] public def packCodeLimit : Nat := 536870912

/-- Byte-offset addition stays strictly below `sz < 2^32`. -/
public theorem pack_usize_add_lt {off : USize} {k sz : Nat}
    (hoff : off.toNat + 8 ≤ sz) (hsz : sz < packWordsLimit) (hk : k < 8) :
    (off + USize.ofNat k).toNat < sz := by
  unfold packWordsLimit at hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hk_lt : k < 2 ^ System.Platform.numBits := by omega
  have hsum : off.toNat + k < 2 ^ System.Platform.numBits := by omega
  have hof : (USize.ofNat k).toNat = k := by
    change k % USize.size = k
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using hk_lt)
  rw [USize.toNat_add, hof, Nat.mod_eq_of_lt hsum]
  omega

/-- Byte-offset `+ 4` stays `4` bytes within `sz < 2^32` for `ugetUInt32LE`. -/
public theorem pack_usize_add4_le {off : USize} {sz : Nat}
    (hoff : off.toNat + 8 ≤ sz) (hsz : sz < packWordsLimit) :
    (off + 4).toNat + 4 ≤ sz := by
  unfold packWordsLimit at hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h4_lt : 4 < 2 ^ System.Platform.numBits := by omega
  have hsum : off.toNat + 4 < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt h4_lt, Nat.mod_eq_of_lt hsum]
  omega

/-- Arithmetic helper proving `(c.toUSize * 8).toNat = c.toNat * 8` for `c : UInt8`. -/
public theorem pack_u8_mul8_toNat (c : UInt8) :
    (c.toUSize * 8).toNat = c.toNat * 8 := by
  have hc : c.toNat < 256 := c.toFin.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hm : c.toNat * 8 < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_mul, UInt8.toNat_toUSize, USize.toNat_ofNat,
    Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hm]

/-- Arithmetic helper proving `c.toNat * 8 + 8 ≤ sz → (c.toUSize * 8).toNat + 8 ≤ sz`. -/
public theorem pack_u8_mul8_le {c : UInt8} {sz : Nat} (h : c.toNat * 8 + 8 ≤ sz) :
    (c.toUSize * 8).toNat + 8 ≤ sz := by
  rw [pack_u8_mul8_toNat]; exact h

/-- Arithmetic helper proving `(c.toUSize * 8).toNat = c.toNat * 8` for `c : UInt16`. -/
public theorem pack_u16_mul8_toNat (c : UInt16) :
    (c.toUSize * 8).toNat = c.toNat * 8 := by
  have hc : c.toNat < 65536 := c.toFin.isLt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hm : c.toNat * 8 < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_mul, UInt16.toNat_toUSize, USize.toNat_ofNat,
    Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hm]

/-- Arithmetic helper proving `c.toNat * 8 + 8 ≤ sz → (c.toUSize * 8).toNat + 8 ≤ sz`. -/
public theorem pack_u16_mul8_le {c : UInt16} {sz : Nat} (h : c.toNat * 8 + 8 ≤ sz) :
    (c.toUSize * 8).toNat + 8 ≤ sz := by
  rw [pack_u16_mul8_toNat]; exact h

/-- Arithmetic helper proving `idx.toNat < sz → idx.toUSize.toNat < sz`. -/
public theorem pack_u32_toUSize_lt {idx : UInt32} {sz : Nat}
    (h : idx.toNat < sz) : idx.toUSize.toNat < sz := by
  rw [UInt32.toNat_toUSize]; exact h

/-- Arithmetic helper proving `(USize.ofNat (pc * 8)).toNat + 8 ≤ sz` when `sz < 2^32`. -/
public theorem pack_ofNat_mul8_le {pc sz : Nat}
    (h : pc * 8 + 8 ≤ sz) (hsz : sz < packWordsLimit) :
    (USize.ofNat (pc * 8)).toNat + 8 ≤ sz := by
  unfold packWordsLimit at hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hlt : pc * 8 < 2 ^ System.Platform.numBits := by omega
  have heq : (USize.ofNat (pc * 8)).toNat = pc * 8 := by
    change (pc * 8) % USize.size = pc * 8
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using hlt)
  omega

@[expose, always_inline] public def pb0 (w : ByteArray) {off : USize}
    (hoff : off.toNat + 8 ≤ w.size) : UInt8 :=
  w.uget off (by omega)

@[expose, always_inline] public def pb1 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt8 :=
  w.uget (off + 1) (pack_usize_add_lt hoff hsz (k := 1) (by decide))

@[expose, always_inline] public def pb2 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt8 :=
  w.uget (off + 2) (pack_usize_add_lt hoff hsz (k := 2) (by decide))

@[expose, always_inline] public def pb3 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt8 :=
  w.uget (off + 3) (pack_usize_add_lt hoff hsz (k := 3) (by decide))

@[expose, always_inline] public def pb4 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt8 :=
  w.uget (off + 4) (pack_usize_add_lt hoff hsz (k := 4) (by decide))

@[expose, always_inline] public def pb5 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt8 :=
  w.uget (off + 5) (pack_usize_add_lt hoff hsz (k := 5) (by decide))

@[expose, always_inline] public def ps1 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : Slot :=
  (pb1 w off hoff hsz).toUInt16

@[expose, always_inline] public def ps2 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : Slot :=
  (pb2 w off hoff hsz).toUInt16

@[expose, always_inline] public def ps3 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : Slot :=
  (pb3 w off hoff hsz).toUInt16

@[expose, always_inline] public def ps4 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : Slot :=
  (pb4 w off hoff hsz).toUInt16

@[expose, always_inline] public def ps5 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : Slot :=
  (pb5 w off hoff hsz).toUInt16

@[expose, always_inline] public def pimm (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt32 :=
  w.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)

@[expose, always_inline] public def decC (consts : ByteArray) (idx : UInt8) : Option UInt64 :=
  if h : idx.toNat * 8 + 8 ≤ consts.size then
    some (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le h))
  else
    none

@[expose, always_inline] public def decC16 (consts : ByteArray) (idx : UInt16) :
    Option UInt64 :=
  if h : idx.toNat * 8 + 8 ≤ consts.size then
    some (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u16_mul8_le h))
  else
    none

/-- Decode a pre-scaled byte branch target `imm32 = tgt * 8` (`imm32 &&& 7 = 0`). -/
@[expose, always_inline] public def decTgt (imm32 : UInt32) (f : UInt32 → Instr) : Option Instr :=
  if imm32 &&& 7 == 0 then some (f (imm32 >>> 3)) else none

/-- Decode a constant-pool branch with pre-scaled byte branch target `imm32 = tgt * 8`. -/
@[expose, always_inline] public def decCTgt (consts : ByteArray) (idx : UInt8) (imm32 : UInt32)
    (f : UInt64 → UInt32 → Instr) : Option Instr :=
  if imm32 &&& 7 == 0 then (decC consts idx).map fun c => f c (imm32 >>> 3) else none

/-- Read 16-bit function index packed into `(b2, b3)` of a `limbOpcode` word. -/
@[expose, always_inline] public def pfn23 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt16 :=
  (pb2 w off hoff hsz).toUInt16 ||| ((pb3 w off hoff hsz).toUInt16 <<< 8)

/-- Read 16-bit function index packed into `(b1, b2)` of a `natDivOpcode` word. -/
@[expose, always_inline] public def pfn12 (w : ByteArray) (off : USize)
    (hoff : off.toNat + 8 ≤ w.size) (hsz : w.size < packWordsLimit) : UInt16 :=
  (pb1 w off hoff hsz).toUInt16 ||| ((pb2 w off hoff hsz).toUInt16 <<< 8)

/-- Decode one packed 8-byte instruction word at byte offset `off`.
Layout: `op:u8 | b1:u8 | b2:u8 | b3:u8 | imm32:u32` (with pre-scaled byte targets `tgt * 8`
for branch/jump opcodes, optional `b4`/`b5` for 5-slot/pool ops, `128` = `LimbKernel`,
`129` = `NatDivKernel`, `255` = cold escape). -/
@[expose, always_inline] public def decodeWord (words consts : ByteArray) (cold : Array Instr)
    (off : USize) (hoff : off.toNat + 8 ≤ words.size)
    (hsz : words.size < packWordsLimit) : Option Instr :=
  let op := pb0 words hoff
  let b2 := pb2 words off hoff hsz
  let b3 := pb3 words off hoff hsz
  let s1 := ps1 words off hoff hsz
  let s2 := ps2 words off hoff hsz
  let s3 := ps3 words off hoff hsz
  let imm32 := pimm words off hoff hsz
  match op with
  | 0 => decTgt imm32 (.jult s1 s2)
  | 1 => decTgt imm32 (.jeqI s1 b2.toUInt64)
  | 3 => decTgt imm32 (.juge s1 s2)
  | 4 => some (.ld4x s1 s2 s3 imm32.toUInt64 0xffffffff)
  | 6 => some (.st4 s1 s2)
  | 9 => some (.addM s1 s2 s3 0xffffffffffffffff)
  | 10 => some (.movI s1 imm32.toUInt64)
  | 11 => some (.addI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 12 => some (.lshrI s1 s2 b3)
  | 13 => decTgt imm32 (.jnz s1)
  | 16 => some (.mov s1 s2)
  | 17 => some (.addI s1 s2 imm32.toUInt64 0xffffffff)
  | 18 => some (.ld8d s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 21 => some (.shlI s1 s2 b3 0xffffffff)
  | 22 => some (.st4x s1 s2 s3 imm32.toUInt64)
  | 25 => some (.ld4 s1 s2 0xffffffff)
  | 26 => some (.andI s1 s2 imm32.toUInt64)
  | 27 => decTgt imm32 (.jneI s1 b2.toUInt64)
  | 28 => some (.ld8 s1 s2 0xffffffffffffffff)
  | 29 => some (.shlI s1 s2 b3 0xffffffffffffffff)
  | 31 => some (.xorI s1 s2 imm32.toUInt64)
  | 32 => some (.or s1 s2 s3)
  | 34 => decCTgt consts b2 imm32 (.jneI s1)
  | 35 => decTgt imm32 (.jeq s1 s2)
  | 37 => some (.trunc s1 s2 0xffffffff)
  | 39 => some (.subI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 41 => some (.ld1 s1 s2 0xff)
  | 42 => some (.st8 s1 s2)
  | 44 => some (.xor s1 s2 s3)
  | 45 => decTgt imm32 .jmp
  | 46 => decTgt imm32 (.jne s1 s2)
  | 47 => some (.mulI s1 s2 imm32.toUInt64 0xffffffff)
  | 48 => some (.and s1 s2 s3)
  | 50 => decCTgt consts b2 imm32 (.jtst s1)
  | 51 => some (.addM s1 s2 s3 0xffffffff)
  | 57 => some (.mulI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 58 => some (.subI s1 s2 imm32.toUInt64 0xffffffff)
  | 61 => decTgt imm32 (.jtst s1 b2.toUInt64)
  | 65 => some (.subM s1 s2 s3 0xffffffffffffffff)
  | 66 => some (.ld1x s1 s2 s3 imm32.toUInt64 0xff)
  | 67 => decCTgt consts b2 imm32 (.jeqI s1)
  | 68 => some (.ret s1)
  | 70 => some (.call imm32 s1 s2)
  | 72 => decTgt imm32 (.jntst s1 b2.toUInt64)
  | 74 => some (.cmpI 5 s1 s2 imm32.toUInt64 b3)
  | 75 => some (.orI s1 s2 imm32.toUInt64)
  | 77 => some (.st1 s1 s2)
  | 78 => some (.cmpI 2 s1 s2 imm32.toUInt64 b3)
  | 80 => some (.mulM s1 s2 s3 0xffffffffffffffff)
  | 81 => some (.lshr s1 s2 s3 64)
  | 82 => (decC16 consts imm32.toUInt16).map fun c => .andI s1 s2 c
  | 83 => some (.shlM s1 s2 s3 64 0xffffffffffffffff)
  | 84 => some (.subM s1 s2 s3 0xffffffff)
  | 85 =>
    let s4 := ps4 words off hoff hsz
    let s5 := ps5 words off hoff hsz
    some (.addc s1 s2 s3 s4 s5 64 0xffffffffffffffff)
  | 86 =>
    let b4 := pb4 words off hoff hsz
    (decC consts b3).map fun c => .cmpI 5 s1 s2 c b4
  | 87 => (decC16 consts imm32.toUInt16).map fun c => .movI s1 c
  | 88 => some (.cmpI 9 s1 s2 imm32.toUInt64 56)
  | 89 =>
    let s4 := ps4 words off hoff hsz
    some (.umulw s1 s2 s3 s4 64 0xffffffffffffffff)
  | 90 => some (.cmpI 0 s1 s2 imm32.toUInt64 b3)
  | 91 => decTgt imm32 (.jvge s1 s2)
  | 92 => (decC16 consts imm32.toUInt16).map fun c => .orI s1 s2 c
  | 93 => some (.notM s1 s2 0xffffffffffffffff)
  | 94 => some (.cmpI 1 s1 s2 imm32.toUInt64 b3)
  | 95 => some (.st8d s1 s2 imm32.toUInt64)
  | 96 => some (.trunc s1 s2 0xff)
  | 97 => decCTgt consts b2 imm32 (.jntst s1)
  | 98 => decTgt imm32 (.jslt8 s1)
  | 99 =>
    let b4 := pb4 words off hoff hsz
    (decC consts b3).map fun c => .cmpI 2 s1 s2 c b4
  | 100 => some (.cmp 0 s1 s2 s3 (pb4 words off hoff hsz))
  | 101 => some (.cmpI 6 s1 s2 imm32.toUInt64 0)
  | 102 => some (.st1x s1 s2 s3 imm32.toUInt64)
  | 103 => decTgt imm32 (.incjlt s1 s2)
  | 104 => some (.cmp 5 s1 s2 s3 (pb4 words off hoff hsz))
  | 105 => some (.cmp 4 s1 s2 s3 (pb4 words off hoff hsz))
  | 106 => some (.cmp 3 s1 s2 s3 (pb4 words off hoff hsz))
  | 107 =>
    let s4 := ps4 words off hoff hsz
    let s5 := ps5 words off hoff hsz
    some (.subb s1 s2 s3 s4 s5 0xffffffffffffffff)
  | 108 => some (.cmpI 3 s1 s2 imm32.toUInt64 b3)
  | 109 => some (.cmpI 4 s1 s2 imm32.toUInt64 b3)
  | 110 => some (.cmp 2 s1 s2 s3 (pb4 words off hoff hsz))
  | 111 => some (.cmp 1 s1 s2 s3 (pb4 words off hoff hsz))
  | 112 => decTgt imm32 (.jvgt s1 s2)
  | 113 => decTgt imm32 (.jsgt8 s1)
  | 114 => (decC16 consts imm32.toUInt16).map fun c => .addI s1 s2 c 0xffffffffffffffff
  | 115 => (decC16 consts imm32.toUInt16).map fun c => .mulI s1 s2 c 0xffffffffffffffff
  | 116 => (decC16 consts imm32.toUInt16).map fun c => .subI s1 s2 c 0xffffffffffffffff
  | 117 => some (.sext s1 s2 b3 0xffffffffffffffff)
  | 118 => some (.ashrI s1 s2 b3 (pb4 words off hoff hsz) 0xffffffffffffffff)
  | 119 => some (.negM s1 s2 0xffffffffffffffff)
  | 120 => some (.shlM s1 s2 s3 32 0xffffffff)
  | 121 => some (.lshr s1 s2 s3 32)
  | 122 => some (.notM s1 s2 0xffffffff)
  | 123 => some (.cmpI 6 s1 s2 imm32.toUInt64 b3)
  | 124 => some (.cmpI 7 s1 s2 imm32.toUInt64 b3)
  | 125 => some (.cmpI 8 s1 s2 imm32.toUInt64 b3)
  | 126 => some (.cmpI 9 s1 s2 imm32.toUInt64 b3)
  | 128 =>
    if h : imm32.toNat < cold.size then
      some (cold.uget imm32.toUSize (pack_u32_toUSize_lt h))
    else
      none
  | 129 =>
    if h : imm32.toNat < cold.size then
      some (cold.uget imm32.toUSize (pack_u32_toUSize_lt h))
    else
      none
  | 130 =>
    if h : imm32.toNat < cold.size then
      some (cold.uget imm32.toUSize (pack_u32_toUSize_lt h))
    else
      none
  | 136 =>
    let s4 := ps4 words off hoff hsz
    some (.select s1 s2 s3 s4)
  | 137 => some (.ld8x s1 s2 s3 imm32.toUInt64 0xffffffffffffffff)
  | 138 => some (.st8x s1 s2 s3 imm32.toUInt64)
  | 139 => some (.ld4d s1 s2 imm32.toUInt64 0xffffffff)
  | 140 => some (.st4d s1 s2 imm32.toUInt64)
  | 141 => some (.ld1d s1 s2 imm32.toUInt64 0xff)
  | 142 => some (.st1d s1 s2 imm32.toUInt64)
  | 255 =>
    if h : imm32.toNat < cold.size then
      some (cold.uget imm32.toUSize (pack_u32_toUSize_lt h))
    else
      none
  | _ => none

/-- Total decoded instruction at bytecode PC `pc : Nat` (handling both base opcodes via
`decodeWord` and superop leading bytes via `decodeBaseWord`). -/
@[expose] public def decodePacked (pp : PackedProg) (pc : Nat) : Option Instr :=
  if h : pc * 8 + 8 ≤ pp.words.size ∧ pp.words.size < packWordsLimit then
    let off := USize.ofNat (pc * 8)
    let hoff := pack_ofNat_mul8_le h.1 h.2
    match superDescOfOp? (pb0 pp.words hoff) with
    | some desc => some (decodeBaseWord desc.shape.firstKind pp.words off hoff h.2)
    | none => decodeWord pp.words pp.consts pp.cold off hoff h.2
  else
    none

/-- Check that every slot read by `src` is marked live in liveness row `row`. -/
@[expose] public def limbSrcSlotsLive (row : Array Bool) (src : LimbSrc) : Bool :=
  match src with
  | .zero => true
  | .uncond ptr => row.getD ptr.toNat false
  | .cond ptr len => row.getD ptr.toNat false && row.getD len.toNat false

/-- Check that every input slot of `desc` is marked live at `desc.headerOff` in `row`. -/
@[expose] public def limbDescSlotsLive (row : Array Bool) (desc : LimbKernelDesc) : Bool :=
  row.getD desc.sIdx.toNat false &&
  row.getD desc.sLim.toNat false &&
  row.getD desc.sCarry.toNat false &&
  row.getD desc.sOut.toNat false &&
  limbSrcSlotsLive row desc.srcA &&
  limbSrcSlotsLive row desc.srcB

/-- Check that every non-`sIdx`/non-`sCarry` slot live at `desc.exitOff` is also live at
`desc.headerOff` (validates liveness propagation for `execLimbKernelHi_refines_frame`). -/
@[expose] public def limbExitLiveSubHdr (ns : Nat) (hdrRow exitRow : Array Bool)
    (desc : LimbKernelDesc) : Bool :=
  allBelow ns fun u =>
    !exitRow.getD u false || u == desc.sIdx.toNat || u == desc.sCarry.toNat ||
      hdrRow.getD u false

/-- Validate that `desc` is a verified `LimbKernel` inside `fn` against `fnLiveTable`
(`computeLiveHintsBits` projected via `bitsToRow`, matching `CallBankLiveLemmas.fnLiveTable`
definitionally). -/
@[expose] public def checkLimbDescInFn (P : Prog) (fn : FnInfo) (desc : LimbKernelDesc) : Bool :=
  let slice := extractSlice P.code fn
  if !slice.any isCarryInstr then false
  else
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    checkFnLive P.fns fn slice liveIn &&
    decide (checkLimbKernelAt P.fns fn slice liveIn desc.headerOff = some desc) &&
    limbDescSlotsLive (liveIn.getD desc.headerOff #[]) desc

@[expose] public def anyBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => anyBelow k p || p k

/-- Validate every `LimbKernelDesc` entry in the `PackedProg.limbs` side-table against `P`. -/
@[expose] public def checkLimbSideTable (P : Prog) (limbs : Array LimbKernelDesc) : Bool :=
  allBelow limbs.size fun i =>
    match limbs[i]? with
    | none => false
    | some desc =>
      anyBelow P.fns.size fun fnIdx =>
        match P.fns[fnIdx]? with
        | none => false
        | some fn => checkLimbDescInFn P fn desc

/-- Metadata validation for `PackedProg` against `Prog`, including `limbs` side-table validation
and the `dirtyOk` uninit-entry liveness gate (`P.wf && progClosed P && checkProgLiveEntry P`). -/
@[expose] public def checkMeta (P : Prog) (pp : PackedProg) : Bool :=
  decide (P.code.size < packCodeLimit) &&
  decide (pp.words.size == P.code.size * 8) &&
  decide (pp.consts.size % 8 == 0) &&
  decide (pp.consts.size < packWordsLimit) &&
  decide (pp.cold.size < packWordsLimit) &&
  decide (pp.limbs.size < packWordsLimit) &&
  (pp.fns == P.fns) &&
  (pp.fnNames == P.fnNames) &&
  checkLimbSideTable P pp.limbs &&
  (!pp.dirtyOk || (P.wf && progClosed P && checkProgLiveEntry P)) &&
  decide (pp.stdKernels.size < 65536)

/-- Validate every `limbOpcode` (`128`) and `natDivOpcode` (`129`) word at `pc ∈ [i .. code.size)`
in `pp.words`, ensuring side-table indices, function ownership, liveness, and canonical bytecode
slices all hold. -/
@[expose] public def verifyMacroWordsLoop (P : Prog) (pp : PackedProg)
    (hw : pp.words.size = P.code.size * 8) (hlt : pp.words.size < packWordsLimit)
    (i : Nat) : Bool :=
  if hi : i < P.code.size then
    let off := USize.ofNat (i * 8)
    have hoff : off.toNat + 8 ≤ pp.words.size := pack_ofNat_mul8_le (by omega) hlt
    let op := pb0 pp.words hoff
    let ok :=
      if op == limbOpcode then
        let limbIdx := (pb1 pp.words off hoff hlt).toNat
        let fnIdx := (pfn23 pp.words off hoff hlt).toNat
        pp.dirtyOk && P.wf && progClosed P &&
        match pp.limbs[limbIdx]?, P.fns[fnIdx]? with
        | some desc, some fn =>
          let slice := extractSlice P.code fn
          let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
          decide (i = fn.entry.toNat + desc.headerOff) &&
          decide (desc.exitOff < fn.codeLen.toNat) &&
          decide (fn.entry.toNat + desc.exitOff < P.code.size) &&
          checkFnEntryUnique P fnIdx i &&
          checkFnEntryUnique P fnIdx (fn.entry.toNat + desc.exitOff) &&
          limbExitLiveSubHdr fn.numSlots.toNat (liveIn.getD desc.headerOff #[])
            (liveIn.getD desc.exitOff #[]) desc &&
          checkLimbDescInFn P fn desc
        | _, _ => false
      else if op == natDivOpcode then
        let fnIdx := (pfn12 pp.words off hoff hlt).toNat
        P.wf && progClosed P &&
        match P.fns[fnIdx]? with
        | some fn =>
          decide (i = fn.entry.toNat) &&
          checkBnDivModCanon P fnIdx
        | none => false
      else if op == stdKernelOpcode then
        let subop := pb1 pp.words off hoff hlt
        let kIdx := (pfn23 pp.words off hoff hlt).toNat
        match pp.stdKernels[kIdx]? with
        | some ent =>
          (subop == ent.desc.subop) &&
          match P.fns[ent.fnIdx.toNat]? with
          | some fn => checkStdKernelWord P pp.dirtyOk ent.fnIdx.toNat fn i ent.desc
          | none => false
        | none => false
      else
        true
    ok && verifyMacroWordsLoop P pp hw hlt (i + 1)
  else
    true
termination_by P.code.size - i

/-- Byte-level validator for all `limbOpcode` (`128`) and `natDivOpcode` (`129`) words in `pp`. -/
@[expose] public def verifyMacroWords (P : Prog) (pp : PackedProg) : Bool :=
  if hw : pp.words.size = P.code.size * 8 then
    if hlt : pp.words.size < packWordsLimit then
      verifyMacroWordsLoop P pp hw hlt 0
    else false
  else false

/-- Validate dead-intermediate-slot / overwrite requirements for a `skipDead ≠ 0` superinstruction
at instruction index `pc` inside `words` (with `liveBits? = some (computeLiveHintsBits ...)` when
`pp.dirtyOk = true`, or `none` when `pp.dirtyOk = false`). -/
@[expose] public def superDeadAt (desc : SuperDesc) (words : ByteArray) (codeSize : Nat)
    (hw : words.size = codeSize * 8) (hlt : words.size < packWordsLimit)
    (pc entry : Nat) (liveBits? : Option (Array (Array UInt64))) : Bool :=
  if desc.skipDead == 0 then true
  else
    let L := desc.shape.len
    have hLge : 2 ≤ L := by cases hsh : desc.shape <;> simp [L, hsh, SuperShape.len]
    if hL : pc + L ≤ codeSize then
      let d1 := words[pc * 8 + 1]'(by omega)
      if desc.skipDead == 1 then
        let overwritten :=
          if desc.op == 2 then
            if h2 : pc + 2 < codeSize then
              d1 == words[(pc + 1) * 8 + 1]'(by omega) ||
              d1 == words[(pc + 2) * 8 + 1]'(by omega)
            else false
          else false
        if overwritten then true
        else
          match liveBits? with
          | none => false
          | some liveBits =>
            if entry ≤ pc then
              let k := pc - entry
              let ftDead := !liveBitGet (liveBits.getD (k + L) #[]) d1.toNat
              if desc.op == 23 || desc.op == 56 then
                let offLast := USize.ofNat ((pc + 1) * 8)
                have hoffLast : offLast.toNat + 8 ≤ words.size :=
                  pack_ofNat_mul8_le (by omega) hlt
                let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
                ftDead && decide (entry ≤ tgt) &&
                  !liveBitGet (liveBits.getD (tgt - entry) #[]) d1.toNat
              else ftDead
            else false
      else if desc.skipDead == 3 then
        if h2 : pc + 2 < codeSize then
          let d2 := words[(pc + 1) * 8 + 1]'(by omega)
          let d3 := words[(pc + 2) * 8 + 1]'(by omega)
          let d3Wr := desc.op == 33
          if d3Wr && d1 == d3 && d2 == d3 then true
          else
            match liveBits? with
            | none => false
            | some liveBits =>
              if entry ≤ pc then
                let k := pc - entry
                let rowFt := liveBits.getD (k + 3) #[]
                let ftOk :=
                  (d3Wr && d1 == d3 || !liveBitGet rowFt d1.toNat) &&
                  (d3Wr && d2 == d3 || !liveBitGet rowFt d2.toNat)
                if desc.op == 71 then
                  let offLast := USize.ofNat ((pc + 2) * 8)
                  have hoffLast : offLast.toNat + 8 ≤ words.size :=
                    pack_ofNat_mul8_le (by omega) hlt
                  let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
                  let rowTgt := liveBits.getD (tgt - entry) #[]
                  ftOk && decide (entry ≤ tgt) &&
                    !liveBitGet rowTgt d1.toNat && !liveBitGet rowTgt d2.toNat
                else ftOk
              else false
        else false
      else false
    else false

/-- Check whether function `fn` contains any `skipDead ≠ 0` superinstruction in `words`. -/
@[expose] public def fnHasSkipDeadSuper (words : ByteArray) (codeSize : Nat)
    (hw : words.size = codeSize * 8) (fn : FnInfo) : Bool :=
  anyBelow fn.codeLen.toNat fun k =>
    let pc := fn.entry.toNat + k
    if hpc : pc < codeSize then
      match superDescOfOp? (words[pc * 8]'(by omega)) with
      | some desc => desc.skipDead != 0
      | none => false
    else false

/-- Byte-level validator for dead-intermediate-slot superinstructions (`skipDead ≠ 0`):
when `pp.dirtyOk = false`, only unconditionally overwritten intermediate slots are permitted;
when `pp.dirtyOk = true`, every `skipDead ≠ 0` superop inside every function `fn ∈ P.fns` is
validated against `computeLiveHintsBits P.fns fn (extractSlice P.code fn)`. -/
@[expose] public def verifySuperDead (P : Prog) (pp : PackedProg) : Bool :=
  if hw : pp.words.size = P.code.size * 8 then
    if hlt : pp.words.size < packWordsLimit then
      if pp.dirtyOk then
        allBelow P.fns.size fun fnIdx =>
          match P.fns[fnIdx]? with
          | none => false
          | some fn =>
            if !fnHasSkipDeadSuper pp.words P.code.size hw fn then true
            else
              let slice := extractSlice P.code fn
              let liveBits := computeLiveHintsBits P.fns fn slice
              allBelow fn.codeLen.toNat fun k =>
                let pc := fn.entry.toNat + k
                if hpc : pc < P.code.size then
                  match superDescOfOp? (pp.words[pc * 8]'(by omega)) with
                  | none => true
                  | some desc =>
                    superDeadAt desc pp.words P.code.size hw hlt pc fn.entry.toNat (some liveBits)
                else true
      else
        allBelow P.code.size fun pc =>
          if hpc : pc < P.code.size then
            match superDescOfOp? (pp.words[pc * 8]'(by omega)) with
            | none => true
            | some desc => superDeadAt desc pp.words P.code.size hw hlt pc 0 none
          else true
    else false
  else false

@[expose] public def checkLoop (P : Prog) (pp : PackedProg) (hm : checkMeta P pp = true)
    (i : Nat) : Bool :=
  if hi : i < P.code.size then
    let ok :=
      match decodePacked pp i with
      | none => false
      | some ins => ins == P.code[i]
    ok && checkLoop P pp hm (i + 1)
  else
    true
termination_by P.code.size - i

/-- Pure Boolean translation validator verifying metadata match, `verifySuperWords P pp.words`,
`verifySuperDead P pp`, `verifyMacroWords` (`128`/`129`/`130`), and exact `decodePacked` recovery
of every `P.code[pc]`. -/
@[expose] public def checkPacked (P : Prog) (pp : PackedProg) : Bool :=
  if hm : checkMeta P pp = true then
    verifySuperWords P pp.words && verifySuperDead P pp &&
      verifyMacroWords P pp && checkLoop P pp hm 0
  else
    false

/-! ## Structural Validator Soundness and Opcode Projection Lemmas -/

private theorem pack_allBelow_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

private theorem pack_anyBelow_iff (n : Nat) (p : Nat → Bool) :
    anyBelow n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hp)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hp⟩
      · exact Or.inr hp

public theorem checkLimbSideTable_sound {P : Prog} {limbs : Array LimbKernelDesc}
    (h : checkLimbSideTable P limbs = true) {i : Nat} (hi : i < limbs.size) :
    ∃ (fnIdx : Nat) (hfn : fnIdx < P.fns.size),
      let fn := P.fns[fnIdx]'hfn
      let slice := extractSlice P.code fn
      let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
      checkFnLive P.fns fn slice liveIn = true ∧
      checkLimbKernelAt P.fns fn slice liveIn (limbs[i]'hi).headerOff = some (limbs[i]'hi) ∧
      limbDescSlotsLive (liveIn.getD (limbs[i]'hi).headerOff #[]) (limbs[i]'hi) = true := by
  have hall := (pack_allBelow_iff limbs.size _).mp h i hi
  rw [Array.getElem?_eq_getElem hi] at hall
  obtain ⟨fnIdx, hfn, hmatch⟩ := (pack_anyBelow_iff P.fns.size _).mp hall
  rw [Array.getElem?_eq_getElem hfn] at hmatch
  dsimp only [checkLimbDescInFn] at hmatch
  split at hmatch
  · cases hmatch
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact ⟨fnIdx, hfn, hmatch.1.1, hmatch.1.2, hmatch.2⟩

public theorem checkMeta_code_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    P.code.size < packCodeLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1

public theorem checkMeta_words_size {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.words.size = P.code.size * 8 := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.2

public theorem checkMeta_words_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.words.size < packWordsLimit := by
  have hc := checkMeta_code_lt h
  have hw := checkMeta_words_size h
  unfold packCodeLimit at hc
  unfold packWordsLimit
  omega

public theorem checkMeta_consts_mod {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.consts.size % 8 = 0 := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

public theorem checkMeta_consts_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.consts.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2

public theorem checkMeta_cold_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.cold.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

public theorem checkMeta_limbs_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.limbs.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

public theorem checkMeta_fns_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fns = P.fns := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

public theorem checkMeta_fnNames_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fnNames = P.fnNames := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

public theorem checkMeta_limbs_valid {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    checkLimbSideTable P pp.limbs = true := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

public theorem checkMeta_dirtyOk_sound {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true)
    (hdir : pp.dirtyOk = true) :
    P.wf = true ∧ progClosed P = true ∧ checkProgLiveEntry P = true := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, hdir, Bool.not_true] at h
  rcases h.1.2 with hf | hok
  · cases hf
  · exact ⟨hok.1.1, hok.1.2, hok.2⟩

public theorem checkMeta_stdKernels_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.stdKernels.size < 65536 := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem checkLoop_sound (P : Prog) (pp : PackedProg) (hm : checkMeta P pp = true) :
    ∀ i : Nat, checkLoop P pp hm i = true →
      ∀ j : Nat, i ≤ j → (hj : j < P.code.size) →
        decodePacked pp j = some (P.code[j]'hj)
  | i, hloop, j, hij, hj => by
    unfold checkLoop at hloop
    have hi : i < P.code.size := Nat.lt_of_le_of_lt hij hj
    split at hloop
    · simp only [Bool.and_eq_true] at hloop
      by_cases hEq : j = i
      · subst hEq
        cases hdec : decodePacked pp j with
        | none => rw [hdec] at hloop; cases hloop.1
        | some ins =>
          rw [hdec] at hloop
          have hins : ins = P.code[j] := by simpa using hloop.1
          rw [hins]
      · exact checkLoop_sound P pp hm (i + 1) hloop.2 j (by omega) hj
    · next hnot => exact absurd hi hnot
termination_by i => P.code.size - i

/-- Byte-level superinstruction validator guarantee extracted from `checkPacked`. -/
public theorem checkPacked_verifySuperWords {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) : verifySuperWords P pp.words = true := by
  unfold checkPacked at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  · cases h

/-- Dead-intermediate-slot superinstruction validator guarantee extracted from `checkPacked`. -/
public theorem checkPacked_verifySuperDead {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) : verifySuperDead P pp = true := by
  unfold checkPacked at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  · cases h

/-- Byte-level macro-op validator guarantee extracted from `checkPacked`. -/
public theorem checkPacked_verifyMacroWords {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) : verifyMacroWords P pp = true := by
  unfold checkPacked at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.2
  · cases h

/-- Translation validator soundness: `checkPacked P pp = true` implies `checkMeta P pp = true`
and `decodePacked pp pc = some P.code[pc]` for every valid `pc < P.code.size`. -/
public theorem checkPacked_sound {P : Prog} {pp : PackedProg} (h : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size), decodePacked pp pc = some (P.code[pc]'hpc) := by
  unfold checkPacked at h
  split at h
  · next hm =>
    simp only [Bool.and_eq_true] at h
    exact ⟨hm, fun pc hpc => checkLoop_sound P pp hm 0 h.2 pc (Nat.zero_le _) hpc⟩
  · cases h

/-- Extract `superDeadAt` soundness for a `dirtyOk = true` program at any PC in `P.fns[fnIdx]`. -/
public theorem checkPacked_superDead_dirty {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) (hdir : pp.dirtyOk = true)
    {fnIdx : Nat} (hfn : fnIdx < P.fns.size)
    {k : Nat} (hk : k < (P.fns[fnIdx]'hfn).codeLen.toNat)
    {pc : Nat} (hpc_eq : pc = (P.fns[fnIdx]'hfn).entry.toNat + k) (hpc : pc < P.code.size)
    {desc : SuperDesc}
    (hdesc : superDescOfOp? (pp.words[pc * 8]'(by
      have := checkMeta_words_size (checkPacked_sound h).1; omega)) = some desc) :
    superDeadAt desc pp.words P.code.size
      (checkMeta_words_size (checkPacked_sound h).1)
      (checkMeta_words_lt (checkPacked_sound h).1)
      pc (P.fns[fnIdx]'hfn).entry.toNat
      (some (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
        (extractSlice P.code (P.fns[fnIdx]'hfn)))) = true := by
  have hsd := checkPacked_verifySuperDead h
  unfold verifySuperDead at hsd
  have hm := (checkPacked_sound h).1
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  rw [dite_eq_left hw, dite_eq_left hlt] at hsd
  simp only [hdir, ↓reduceIte] at hsd
  have hfnOk := (pack_allBelow_iff P.fns.size _).mp hsd fnIdx hfn
  rw [Array.getElem?_eq_getElem hfn] at hfnOk
  dsimp only at hfnOk
  subst hpc_eq
  by_cases hhas : fnHasSkipDeadSuper pp.words P.code.size hw (P.fns[fnIdx]'hfn) = true
  · simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfnOk
    have hkOk := (pack_allBelow_iff (P.fns[fnIdx]'hfn).codeLen.toNat _).mp hfnOk k hk
    rw [dite_eq_left hpc, hdesc] at hkOk
    exact hkOk
  · have hskip0 : desc.skipDead = 0 := by
      cases hne : (desc.skipDead != 0) with
      | false => simpa using hne
      | true =>
        exfalso; apply hhas
        unfold fnHasSkipDeadSuper
        exact (pack_anyBelow_iff _ _).mpr ⟨k, hk, by
          dsimp only; rw [dite_eq_left hpc, hdesc]; exact hne⟩
    unfold superDeadAt
    simp [hskip0]

/-- Extract `superDeadAt` soundness for a `dirtyOk = false` program (overwritten slots only). -/
public theorem checkPacked_superDead_clean {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) (hndir : pp.dirtyOk = false)
    {pc : Nat} (hpc : pc < P.code.size)
    {desc : SuperDesc}
    (hdesc : superDescOfOp? (pp.words[pc * 8]'(by
      have := checkMeta_words_size (checkPacked_sound h).1; omega)) = some desc) :
    superDeadAt desc pp.words P.code.size
      (checkMeta_words_size (checkPacked_sound h).1)
      (checkMeta_words_lt (checkPacked_sound h).1)
      pc 0 none = true := by
  have hsd := checkPacked_verifySuperDead h
  unfold verifySuperDead at hsd
  have hm := (checkPacked_sound h).1
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  rw [dite_eq_left hw, dite_eq_left hlt] at hsd
  simp only [hndir, Bool.false_eq_true, ↓reduceIte] at hsd
  have hpcOk := (pack_allBelow_iff P.code.size _).mp hsd pc hpc
  rw [dite_eq_left hpc, hdesc] at hpcOk
  exact hpcOk

private theorem decodeSlot_congr_off (words consts : ByteArray) (cold : Array Instr)
    {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 8 ≤ words.size) (h2 : off2.toNat + 8 ≤ words.size)
    (hsz : words.size < packWordsLimit) :
    (match superDescOfOp? (pb0 words h1) with
     | some desc => some (decodeBaseWord desc.shape.firstKind words off1 h1 hsz)
     | none => decodeWord words consts cold off1 h1 hsz) =
    (match superDescOfOp? (pb0 words h2) with
     | some desc => some (decodeBaseWord desc.shape.firstKind words off2 h2 hsz)
     | none => decodeWord words consts cold off2 h2 hsz) := by
  subst heq; rfl

/-- Arithmetic helper proving `(pc * 8).toNat = pc.toNat * 8` when `pc.toNat < P.code.size`. -/
public theorem pack_pc_mul8_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (hpc : pc.toNat < P.code.size) :
    (pc * 8).toNat = pc.toNat * 8 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8 : 8 < 2 ^ System.Platform.numBits := by omega
  have hm8 : pc.toNat * 8 < 2 ^ System.Platform.numBits := by omega
  rw [USize.toNat_mul, USize.toNat_ofNat, Nat.mod_eq_of_lt h8, Nat.mod_eq_of_lt hm8]

private theorem checkPacked_at_pc {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size) :
    (match superDescOfOp? (@pb0 pp.words (pc * 8) (by
      have hm := (checkPacked_sound h).1
      rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega)) with
     | some desc =>
       some (decodeBaseWord desc.shape.firstKind pp.words (pc * 8)
         (by have hm := (checkPacked_sound h).1
             rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega)
         (checkMeta_words_lt (checkPacked_sound h).1))
     | none =>
       decodeWord pp.words pp.consts pp.cold (pc * 8)
         (by have hm := (checkPacked_sound h).1
             rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega)
         (checkMeta_words_lt (checkPacked_sound h).1)) =
    some (P.code.uget pc hpc) := by
  have ⟨hm, hdec⟩ := checkPacked_sound h
  have h0 := hdec pc.toNat hpc
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hltU : pc.toNat * 8 < 2 ^ System.Platform.numBits := by omega
  have hof : USize.ofNat (pc.toNat * 8) = pc * 8 := by
    apply USize.toNat.inj
    rw [pack_pc_mul8_toNat hm hpc]
    change (pc.toNat * 8) % USize.size = pc.toNat * 8
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using hltU)
  unfold decodePacked at h0
  split at h0
  · next hfit =>
    have h2 := decodeSlot_congr_off pp.words pp.consts pp.cold hof
      (pack_ofNat_mul8_le hfit.1 hfit.2) (by rw [pack_pc_mul8_toNat hm hpc, hw]; omega) hlt
    rw [← h2]
    simpa [Array.uget] using h0
  · next hnot =>
    exact absurd ⟨by rw [hw]; omega, hlt⟩ hnot

/-- Non-superop `USize` decode theorem for `Pack64VM`: when `superDescOfOp? op = none`,
`decodeWord` at `pc * 8` yields `some (P.code.uget pc hpc)`. -/
public theorem decodeWord_of_checkPacked_base {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size)
    (hns : superDescOfOp? (@pb0 pp.words (pc * 8) (by
      have hm := (checkPacked_sound h).1
      rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega)) = none) :
    decodeWord pp.words pp.consts pp.cold (pc * 8)
      (by
        have hm := (checkPacked_sound h).1
        rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]
        omega)
      (checkMeta_words_lt (checkPacked_sound h).1) = some (P.code.uget pc hpc) := by
  have hat := checkPacked_at_pc h hpc
  rw [hns] at hat
  exact hat

/-- Superop leading-word `USize` decode theorem: when `superDescOfOp? op = some desc`,
`decodeBaseWord desc.shape.firstKind` at `pc * 8` equals `P.code.uget pc hpc`. -/
public theorem decodeBaseWord_of_checkPacked {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size)
    {desc : SuperDesc}
    (hs : superDescOfOp? (@pb0 pp.words (pc * 8) (by
      have hm := (checkPacked_sound h).1
      rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega)) = some desc) :
    decodeBaseWord desc.shape.firstKind pp.words (pc * 8)
      (by
        have hm := (checkPacked_sound h).1
        rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]
        omega)
      (checkMeta_words_lt (checkPacked_sound h).1) = P.code.uget pc hpc := by
  have hat := checkPacked_at_pc h hpc
  rw [hs] at hat
  exact Option.some.inj hat

/-- Projection helper for constant-pool opcodes in `decodeWord`. -/
public theorem decC_eq_some {consts : ByteArray} {idx : UInt8} {c : UInt64}
    (h : decC consts idx = some c) :
    ∃ (hc : idx.toNat * 8 + 8 ≤ consts.size),
      consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hc) = c := by
  unfold decC at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

/-- Projection helper for 16-bit constant-pool opcodes in `decodeWord`. -/
public theorem decC16_eq_some {consts : ByteArray} {idx : UInt16} {c : UInt64}
    (h : decC16 consts idx = some c) :
    ∃ (hc : idx.toNat * 8 + 8 ≤ consts.size),
      consts.ugetUInt64LE (idx.toUSize * 8) (pack_u16_mul8_le hc) = c := by
  unfold decC16 at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

/-- Projection helper for `.cold` opcode (`255`) in `decodeWord`. -/
public theorem decodeWord_cold_eq {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr}
    (hop : pb0 words hoff = 255)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ∃ (hc : (words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat < cold.size),
      cold[(words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat]'hc = ins := by
  unfold decodeWord at hdec
  rw [hop] at hdec
  change (if h : (pimm words off hoff hsz).toNat < cold.size then
    some (cold.uget (pimm words off hoff hsz).toUSize
      (pack_u32_toUSize_lt h)) else none) = some ins at hdec
  split at hdec
  · next hc => cases hdec; exact ⟨hc, rfl⟩
  · cases hdec

/-- Projection helper for `limbOpcode` (`128`) in `decodeWord`. -/
public theorem decodeWord_limb_eq {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr}
    (hop : pb0 words hoff = 128)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ∃ (hc : (words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat < cold.size),
      cold[(words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat]'hc = ins := by
  unfold decodeWord at hdec
  rw [hop] at hdec
  change (if h : (pimm words off hoff hsz).toNat < cold.size then
    some (cold.uget (pimm words off hoff hsz).toUSize
      (pack_u32_toUSize_lt h)) else none) = some ins at hdec
  split at hdec
  · next hc => cases hdec; exact ⟨hc, rfl⟩
  · cases hdec

/-- Projection helper for `natDivOpcode` (`129`) in `decodeWord`. -/
public theorem decodeWord_natDiv_eq {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr}
    (hop : pb0 words hoff = 129)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ∃ (hc : (words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat < cold.size),
      cold[(words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat]'hc = ins := by
  unfold decodeWord at hdec
  rw [hop] at hdec
  change (if h : (pimm words off hoff hsz).toNat < cold.size then
    some (cold.uget (pimm words off hoff hsz).toUSize
      (pack_u32_toUSize_lt h)) else none) = some ins at hdec
  split at hdec
  · next hc => cases hdec; exact ⟨hc, rfl⟩
  · cases hdec

/-- Projection helper for `stdKernelOpcode` (`130`) in `decodeWord`. -/
public theorem decodeWord_stdKernel_eq {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr}
    (hop : pb0 words hoff = 130)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ∃ (hc : (words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat < cold.size),
      cold[(words.ugetUInt32LE (off + 4) (pack_usize_add4_le hoff hsz)).toNat]'hc = ins := by
  unfold decodeWord at hdec
  rw [hop] at hdec
  change (if h : (pimm words off hoff hsz).toNat < cold.size then
    some (cold.uget (pimm words off hoff hsz).toUSize
      (pack_u32_toUSize_lt h)) else none) = some ins at hdec
  split at hdec
  · next hc => cases hdec; exact ⟨hc, rfl⟩
  · cases hdec

/-- Every valid `decodeWord` opcode is `< 127` (not a superop), `128`, `129`, `130`, `136..142`,
or `255`. -/
public theorem decodeWord_op_valid {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ((pb0 words hoff).toNat < 127 ∧ superDescOfOp? (pb0 words hoff) = none) ∨
    pb0 words hoff = 128 ∨ pb0 words hoff = 129 ∨ pb0 words hoff = 130 ∨
    (136 ≤ (pb0 words hoff).toNat ∧ (pb0 words hoff).toNat ≤ 142) ∨ pb0 words hoff = 255 := by
  unfold decodeWord at hdec
  dsimp only at hdec
  split at hdec <;>
    first | (cases hdec; done) | (rename_i _ heq; rw [heq]; decide)

/-- Pre-scaled branch target arithmetic:
`imm32 &&& 7 = 0 → (imm32 >>> 3).toUSize * 8 = imm32.toUSize`. -/
public theorem u32_and7_eq_zero_shr3_mul8 {imm32 : UInt32} (h : imm32 &&& 7 = 0) :
    (imm32 >>> 3).toUSize * 8 = imm32.toUSize := by
  have hmod : imm32.toNat % 8 = 0 := by
    have h0 := congrArg UInt32.toNat h
    rw [UInt32.toNat_and] at h0
    change (imm32.toNat &&& (2 ^ 3 - 1)) = 0 at h0
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h0
  have hshr : (imm32 >>> 3).toNat = imm32.toNat / 8 := by
    rw [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hlt : imm32.toNat < 2 ^ 32 := imm32.toNat_lt
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (show 8 < 2 ^ System.Platform.numBits by omega))
  apply USize.toNat.inj
  rw [USize.toNat_mul, UInt32.toNat_toUSize, UInt32.toNat_toUSize, hshr, h8,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Pre-scaled `pcByte` step invariant: `(pc + 1) * 8 = pc * 8 + 8`. -/
public theorem pack_pcByte_add8 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) :
    (pc + 1) * 8 = pc * 8 + 8 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 1 < 2 ^ System.Platform.numBits))
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  apply USize.toNat.inj
  rw [pack_pc_mul8_toNat hm (by omega : (pc + 1).toNat < P.code.size), hpc1,
    USize.toNat_add, pack_pc_mul8_toNat hm (by omega), h8, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Pre-scaled `pcByte` 2-op step invariant: `(pc + 2) * 8 = pc * 8 + 16`. -/
public theorem pack_pcByte_add16 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) :
    (pc + 2) * 8 = pc * 8 + 16 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 2 < 2 ^ System.Platform.numBits))
  have h16 : (16 : USize).toNat = 16 := by
    change 16 % USize.size = 16
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 16 < 2 ^ System.Platform.numBits))
  have hpc2 : (pc + 2).toNat = pc.toNat + 2 := by
    rw [USize.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
  apply USize.toNat.inj
  rw [pack_pc_mul8_toNat hm (by omega : (pc + 2).toNat < P.code.size), hpc2,
    USize.toNat_add, pack_pc_mul8_toNat hm (by omega), h16, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Pre-scaled `pcByte` 3-op step invariant: `(pc + 3) * 8 = pc * 8 + 24`. -/
public theorem pack_pcByte_add24 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 3 < P.code.size) :
    (pc + 3) * 8 = pc * 8 + 24 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 3 < 2 ^ System.Platform.numBits))
  have h24 : (24 : USize).toNat = 24 := by
    change 24 % USize.size = 24
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 24 < 2 ^ System.Platform.numBits))
  have hpc3 : (pc + 3).toNat = pc.toNat + 3 := by
    rw [USize.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]
  apply USize.toNat.inj
  rw [pack_pc_mul8_toNat hm (by omega : (pc + 3).toNat < P.code.size), hpc3,
    USize.toNat_add, pack_pc_mul8_toNat hm (by omega), h24, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Recover unscaled `pc` from `pcByte = pc * 8`: `(pc * 8) >>> 3 = pc`. -/
public theorem pack_pcByte_shr3 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (hpc : pc.toNat < P.code.size) :
    (pc * 8) >>> 3 = pc := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 3 < 2 ^ System.Platform.numBits))
  have hnb : 3 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  apply USize.toNat.inj
  rw [USize.toNat_shiftRight, pack_pc_mul8_toNat hm hpc, h3, Nat.mod_eq_of_lt hnb,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Scale unscaled `pc` by `8` using shift: `pc <<< 3 = pc * 8`. -/
public theorem pack_pc_shl3_eq_mul8 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (hpc : pc.toNat < P.code.size) :
    pc <<< 3 = pc * 8 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 3 < 2 ^ System.Platform.numBits))
  have hnb : 3 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  apply USize.toNat.inj
  rw [USize.toNat_shiftLeft, pack_pc_mul8_toNat hm hpc, h3, Nat.mod_eq_of_lt hnb,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem verifyMacroWordsLoop_spec (P : Prog) (pp : PackedProg)
    (hw : pp.words.size = P.code.size * 8) (hlt : pp.words.size < packWordsLimit) :
    ∀ i : Nat, verifyMacroWordsLoop P pp hw hlt i = true →
      ∀ pc : Nat, i ≤ pc → (hpc : pc < P.code.size) →
        let off := USize.ofNat (pc * 8)
        let hoff : off.toNat + 8 ≤ pp.words.size := pack_ofNat_mul8_le (by omega) hlt
        let op := pb0 pp.words hoff
        (op = limbOpcode →
          let limbIdx := (pb1 pp.words off hoff hlt).toNat
          let fnIdx := (pfn23 pp.words off hoff hlt).toNat
          pp.dirtyOk = true ∧ P.wf = true ∧ progClosed P = true ∧
          ∃ (hl : limbIdx < pp.limbs.size) (hfn : fnIdx < P.fns.size),
            let desc := pp.limbs[limbIdx]'hl
            let fn := P.fns[fnIdx]'hfn
            let liveIn :=
              (computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map
                (bitsToRow fn.numSlots.toNat)
            pc = fn.entry.toNat + desc.headerOff ∧
            desc.exitOff < fn.codeLen.toNat ∧
            fn.entry.toNat + desc.exitOff < P.code.size ∧
            checkFnEntryUnique P fnIdx pc = true ∧
            checkFnEntryUnique P fnIdx (fn.entry.toNat + desc.exitOff) = true ∧
            limbExitLiveSubHdr fn.numSlots.toNat (liveIn.getD desc.headerOff #[])
              (liveIn.getD desc.exitOff #[]) desc = true ∧
            checkLimbDescInFn P fn desc = true) ∧
        (op = natDivOpcode →
          let fnIdx := (pfn12 pp.words off hoff hlt).toNat
          P.wf = true ∧ progClosed P = true ∧
          ∃ (hfn : fnIdx < P.fns.size),
            pc = (P.fns[fnIdx]'hfn).entry.toNat ∧
            checkBnDivModCanon P fnIdx = true) ∧
        (op = stdKernelOpcode →
          let subop := pb1 pp.words off hoff hlt
          let kIdx := (pfn23 pp.words off hoff hlt).toNat
          ∃ (hk : kIdx < pp.stdKernels.size),
            let ent := pp.stdKernels[kIdx]'hk
            subop = ent.desc.subop ∧
            ∃ (hfn : ent.fnIdx.toNat < P.fns.size),
              checkStdKernelWord P pp.dirtyOk ent.fnIdx.toNat (P.fns[ent.fnIdx.toNat]'hfn) pc
                ent.desc = true)
  | i, hloop, pc, hipc, hpc => by
    unfold verifyMacroWordsLoop at hloop
    have hi : i < P.code.size := Nat.lt_of_le_of_lt hipc hpc
    simp only [hi, ↓reduceDIte, Bool.and_eq_true] at hloop
    by_cases heq : pc = i
    · subst heq
      have hok := hloop.1
      refine ⟨?_, ?_, ?_⟩
      · intro h128
        simp only [h128, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨hdir, hwf⟩, hcl⟩, hmatch⟩
        cases hl : pp.limbs[(pb1 pp.words (USize.ofNat (pc * 8)) _ hlt).toNat]? with
        | none => rw [hl] at hmatch; cases hmatch
        | some desc =>
          cases hfn : P.fns[(pfn23 pp.words (USize.ofNat (pc * 8)) _ hlt).toNat]? with
          | none => rw [hl, hfn] at hmatch; cases hmatch
          | some fn =>
            rw [hl, hfn] at hmatch
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
            have hlLt := (Array.getElem?_eq_some_iff.mp hl).1
            have hlEq := (Array.getElem?_eq_some_iff.mp hl).2
            have hfLt := (Array.getElem?_eq_some_iff.mp hfn).1
            have hfEq := (Array.getElem?_eq_some_iff.mp hfn).2
            refine ⟨hdir, hwf, hcl, hlLt, hfLt, ?_⟩
            dsimp only
            rw [hlEq, hfEq]
            exact ⟨hmatch.1.1.1.1.1.1, hmatch.1.1.1.1.1.2, hmatch.1.1.1.1.2, hmatch.1.1.1.2,
              hmatch.1.1.2, hmatch.1.2, hmatch.2⟩
      · intro h129
        have hne : (natDivOpcode == limbOpcode) = false := by decide
        simp only [h129, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hwf, hcl⟩, hmatch⟩
        cases hfn : P.fns[(pfn12 pp.words (USize.ofNat (pc * 8)) _ hlt).toNat]? with
        | none => rw [hfn] at hmatch; cases hmatch
        | some fn =>
          rw [hfn] at hmatch
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
          have hfLt := (Array.getElem?_eq_some_iff.mp hfn).1
          have hfEq := (Array.getElem?_eq_some_iff.mp hfn).2
          refine ⟨hwf, hcl, hfLt, ?_⟩
          rw [hfEq]; exact hmatch
      · intro h130
        have hne1 : (stdKernelOpcode == limbOpcode) = false := by decide
        have hne2 : (stdKernelOpcode == natDivOpcode) = false := by decide
        simp only [h130, hne1, hne2, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hok
        cases hk : pp.stdKernels[(pfn23 pp.words (USize.ofNat (pc * 8)) _ hlt).toNat]? with
        | none => rw [hk] at hok; cases hok
        | some ent =>
          rw [hk] at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨hsub, hfnM⟩ := hok
          cases hfn : P.fns[ent.fnIdx.toNat]? with
          | none => rw [hfn] at hfnM; cases hfnM
          | some fn =>
            rw [hfn] at hfnM
            have hkLt := (Array.getElem?_eq_some_iff.mp hk).1
            have hkEq := (Array.getElem?_eq_some_iff.mp hk).2
            have hfLt := (Array.getElem?_eq_some_iff.mp hfn).1
            have hfEq := (Array.getElem?_eq_some_iff.mp hfn).2
            refine ⟨hkLt, ?_⟩
            dsimp only
            rw [hkEq]
            exact ⟨hsub, hfLt, hfEq.symm ▸ hfnM⟩
    · exact verifyMacroWordsLoop_spec P pp hw hlt (i + 1) hloop.2 pc (by omega) hpc
termination_by i => P.code.size - i

private theorem ofNat_mul8_eq_pc_mul8 {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (hpc : pc.toNat < P.code.size) :
    USize.ofNat (pc.toNat * 8) = pc * 8 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  apply USize.toNat.inj
  rw [pack_pc_mul8_toNat hm hpc]
  change (pc.toNat * 8) % USize.size = pc.toNat * 8
  exact Nat.mod_eq_of_lt
    (by simpa [USize.size] using (by omega : pc.toNat * 8 < 2 ^ System.Platform.numBits))

private theorem pb1_congr_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pb1 w o1 h1 hz = pb1 w o2 h2 hz := by subst heq; rfl

private theorem pfn23_congr_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pfn23 w o1 h1 hz = pfn23 w o2 h2 hz := by subst heq; rfl

private theorem pfn12_congr_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pfn12 w o1 h1 hz = pfn12 w o2 h2 hz := by subst heq; rfl

private theorem pb0_congr_off {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) :
    @pb0 w o1 h1 = @pb0 w o2 h2 := by subst heq; rfl

/-- Soundness of `verifyMacroWords` at a `limbOpcode` (`128`) PC. -/
public theorem checkPacked_limb_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = limbOpcode) :
    let hlt := checkMeta_words_lt (checkPacked_sound hchk).1
    let limbIdx := (pb1 pp.words (pc * 8) hf hlt).toNat
    let fnIdx := (pfn23 pp.words (pc * 8) hf hlt).toNat
    pp.dirtyOk = true ∧ P.wf = true ∧ progClosed P = true ∧
    ∃ (hl : limbIdx < pp.limbs.size) (hfn : fnIdx < P.fns.size),
      let desc := pp.limbs[limbIdx]'hl
      let fn := P.fns[fnIdx]'hfn
      let liveIn :=
        (computeLiveHintsBits P.fns fn (extractSlice P.code fn)).map (bitsToRow fn.numSlots.toNat)
      pc.toNat = fn.entry.toNat + desc.headerOff ∧
      desc.exitOff < fn.codeLen.toNat ∧
      fn.entry.toNat + desc.exitOff < P.code.size ∧
      checkFnEntryUnique P fnIdx pc.toNat = true ∧
      checkFnEntryUnique P fnIdx (fn.entry.toNat + desc.exitOff) = true ∧
      limbExitLiveSubHdr fn.numSlots.toNat (liveIn.getD desc.headerOff #[])
        (liveIn.getD desc.exitOff #[]) desc = true ∧
      checkLimbDescInFn P fn desc = true := by
  have hm := (checkPacked_sound hchk).1
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  have hvm := checkPacked_verifyMacroWords hchk
  unfold verifyMacroWords at hvm
  rw [dite_eq_left hw, dite_eq_left hlt] at hvm
  have hspec := (verifyMacroWordsLoop_spec P pp hw hlt 0 hvm pc.toNat (Nat.zero_le _) hpc).1
  have hof := ofNat_mul8_eq_pc_mul8 hm hpc
  have hop' : @pb0 pp.words (USize.ofNat (pc.toNat * 8)) (pack_ofNat_mul8_le (by omega) hlt) =
      limbOpcode := (pb0_congr_off hof _ hf).trans hop
  have hres := hspec hop'
  rw [pb1_congr_off hof _ hf hlt, pfn23_congr_off hof _ hf hlt] at hres
  exact hres

/-- Soundness of `verifyMacroWords` at a `natDivOpcode` (`129`) PC. -/
public theorem checkPacked_natDiv_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = natDivOpcode) :
    let hlt := checkMeta_words_lt (checkPacked_sound hchk).1
    let fnIdx := (pfn12 pp.words (pc * 8) hf hlt).toNat
    P.wf = true ∧ progClosed P = true ∧
    ∃ (hfn : fnIdx < P.fns.size),
      pc.toNat = (P.fns[fnIdx]'hfn).entry.toNat ∧
      checkBnDivModCanon P fnIdx = true := by
  have hm := (checkPacked_sound hchk).1
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  have hvm := checkPacked_verifyMacroWords hchk
  unfold verifyMacroWords at hvm
  rw [dite_eq_left hw, dite_eq_left hlt] at hvm
  have hspec := (verifyMacroWordsLoop_spec P pp hw hlt 0 hvm pc.toNat (Nat.zero_le _) hpc).2.1
  have hof := ofNat_mul8_eq_pc_mul8 hm hpc
  have hop' : @pb0 pp.words (USize.ofNat (pc.toNat * 8)) (pack_ofNat_mul8_le (by omega) hlt) =
      natDivOpcode := (pb0_congr_off hof _ hf).trans hop
  have hres := hspec hop'
  rw [pfn12_congr_off hof _ hf hlt] at hres
  exact hres

/-- Soundness of `verifyMacroWords` at a `stdKernelOpcode` (`130`) PC. -/
public theorem checkPacked_stdKernel_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size)
    {hf : (pc * 8).toNat + 8 ≤ pp.words.size}
    (hop : @pb0 pp.words (pc * 8) hf = stdKernelOpcode) :
    let hlt := checkMeta_words_lt (checkPacked_sound hchk).1
    let subop := pb1 pp.words (pc * 8) hf hlt
    let kIdx := (pfn23 pp.words (pc * 8) hf hlt).toNat
    ∃ (hk : kIdx < pp.stdKernels.size),
      let ent := pp.stdKernels[kIdx]'hk
      subop = ent.desc.subop ∧
      ∃ (hfn : ent.fnIdx.toNat < P.fns.size),
        checkStdKernelWord P pp.dirtyOk ent.fnIdx.toNat (P.fns[ent.fnIdx.toNat]'hfn) pc.toNat
          ent.desc = true := by
  have hm := (checkPacked_sound hchk).1
  have hw := checkMeta_words_size hm
  have hlt := checkMeta_words_lt hm
  have hvm := checkPacked_verifyMacroWords hchk
  unfold verifyMacroWords at hvm
  rw [dite_eq_left hw, dite_eq_left hlt] at hvm
  have hspec := (verifyMacroWordsLoop_spec P pp hw hlt 0 hvm pc.toNat (Nat.zero_le _) hpc).2.2
  have hof := ofNat_mul8_eq_pc_mul8 hm hpc
  have hop' : @pb0 pp.words (USize.ofNat (pc.toNat * 8)) (pack_ofNat_mul8_le (by omega) hlt) =
      stdKernelOpcode := (pb0_congr_off hof _ hf).trans hop
  have hres := hspec hop'
  rw [pb1_congr_off hof _ hf hlt, pfn23_congr_off hof _ hf hlt] at hres
  exact hres

/-! ## Untrusted Packed Bytecode Encoder (`packProg`) -/

private structure PackSt where
  words : ByteArray
  consts : ByteArray
  poolMap : Std.HashMap UInt64 UInt16
  cold : Array Instr

@[inline] private def pushWord (st : PackSt) (op b1 b2 b3 : UInt8) (imm32 : UInt32) : PackSt :=
  let w := st.words
    |>.push op |>.push b1 |>.push b2 |>.push b3
    |>.push imm32.toUInt8
    |>.push (imm32 >>> 8).toUInt8
    |>.push (imm32 >>> 16).toUInt8
    |>.push (imm32 >>> 24).toUInt8
  { st with words := w }

@[inline] private def pushWord5 (st : PackSt) (op b1 b2 b3 b4 b5 : UInt8) : PackSt :=
  let w := st.words
    |>.push op |>.push b1 |>.push b2 |>.push b3
    |>.push b4 |>.push b5 |>.push 0 |>.push 0
  { st with words := w }

private def internConst (st : PackSt) (v : UInt64) : PackSt × Option UInt16 :=
  match st.poolMap[v]? with
  | some idx => (st, some idx)
  | none =>
    let n := st.consts.size / 8
    if n < 65536 then
      let idx := UInt16.ofNat n
      let c := st.consts
        |>.push v.toUInt8
        |>.push (v >>> 8).toUInt8
        |>.push (v >>> 16).toUInt8
        |>.push (v >>> 24).toUInt8
        |>.push (v >>> 32).toUInt8
        |>.push (v >>> 40).toUInt8
        |>.push (v >>> 48).toUInt8
        |>.push (v >>> 56).toUInt8
      ({ st with consts := c, poolMap := st.poolMap.insert v idx }, some idx)
    else
      (st, none)

private def internConst8 (st : PackSt) (v : UInt64) : PackSt × Option UInt8 :=
  match st.poolMap[v]? with
  | some idx => if idx.toNat < 256 then (st, some idx.toUInt8) else (st, none)
  | none =>
    if st.consts.size / 8 < 256 then
      let (st', oidx) := internConst st v
      (st', oidx.map UInt16.toUInt8)
    else
      (st, none)

@[inline] private def pushCold (st : PackSt) (ins : Instr) : PackSt :=
  let idx := UInt32.ofNat st.cold.size
  pushWord { st with cold := st.cold.push ins } 255 0 0 0 idx

@[inline] private def sOk (s : Slot) : Bool := s.toNat < 256

@[inline] private def tgtOk (tgt : UInt32) : Bool := tgt.toNat < packCodeLimit

@[inline] private def pushBr (st : PackSt) (ins : Instr) (op b1 b2 b3 : UInt8) (tgt : UInt32) :
    PackSt :=
  if tgtOk tgt then pushWord st op b1 b2 b3 (tgt <<< 3) else pushCold st ins

private def encodeOne (st : PackSt) (ins : Instr) : PackSt :=
  match ins with
  | .jmp tgt => pushBr st ins 45 0 0 0 tgt
  | .addM d a b m =>
    if sOk d && sOk a && sOk b then
      if m == 0xffffffffffffffff then pushWord st 9 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if m == 0xffffffff then pushWord st 51 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .addI d a imm m =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then
        if m == 0xffffffffffffffff then pushWord st 11 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if m == 0xffffffff then pushWord st 17 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else pushCold st ins
      else if m == 0xffffffffffffffff then
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 114 d.toUInt8 a.toUInt8 0 idx.toUInt32
        | none => pushCold st' ins
      else pushCold st ins
    else pushCold st ins
  | .jult a b tgt =>
    if sOk a && sOk b then pushBr st ins 0 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .shlI d a amt m =>
    if sOk d && sOk a then
      if m == 0xffffffffffffffff then pushWord st 29 d.toUInt8 a.toUInt8 amt 0
      else if m == 0xffffffff then pushWord st 21 d.toUInt8 a.toUInt8 amt 0
      else pushCold st ins
    else pushCold st ins
  | .ld4x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xffffffff then
      pushWord st 4 d.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .movI d imm =>
    if sOk d then
      if imm ≤ 0xffffffff then pushWord st 10 d.toUInt8 0 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 87 d.toUInt8 0 0 idx.toUInt32
        | none => pushCold st' ins
    else pushCold st ins
  | .ld4 d a m =>
    if sOk d && sOk a && m == 0xffffffff then pushWord st 25 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .ld8 d a m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then pushWord st 28 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .jnz c tgt =>
    if sOk c then pushBr st ins 13 c.toUInt8 0 0 tgt else pushCold st ins
  | .st4 v a =>
    if sOk v && sOk a then pushWord st 6 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .jeqI a imm tgt =>
    if sOk a && tgtOk tgt then
      if imm < 256 then pushWord st 1 a.toUInt8 imm.toUInt8 0 (tgt <<< 3)
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 67 a.toUInt8 idx 0 (tgt <<< 3)
        | none => pushCold st' ins
    else pushCold st ins
  | .lshrI d a amt =>
    if sOk d && sOk a then pushWord st 12 d.toUInt8 a.toUInt8 amt 0 else pushCold st ins
  | .jneI a imm tgt =>
    if sOk a && tgtOk tgt then
      if imm < 256 then pushWord st 27 a.toUInt8 imm.toUInt8 0 (tgt <<< 3)
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 34 a.toUInt8 idx 0 (tgt <<< 3)
        | none => pushCold st' ins
    else pushCold st ins
  | .mov d a =>
    if sOk d && sOk a then pushWord st 16 d.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .juge a b tgt =>
    if sOk a && sOk b then pushBr st ins 3 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .st4x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 22 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld8d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xffffffffffffffff then
      pushWord st 18 d.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .jtst a imm tgt =>
    if sOk a && tgtOk tgt then
      if imm < 256 then pushWord st 61 a.toUInt8 imm.toUInt8 0 (tgt <<< 3)
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 50 a.toUInt8 idx 0 (tgt <<< 3)
        | none => pushCold st' ins
    else pushCold st ins
  | .st8 v a =>
    if sOk v && sOk a then pushWord st 42 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .subI d a imm m =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then
        if m == 0xffffffffffffffff then pushWord st 39 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if m == 0xffffffff then pushWord st 58 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else pushCold st ins
      else if m == 0xffffffffffffffff then
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 116 d.toUInt8 a.toUInt8 0 idx.toUInt32
        | none => pushCold st' ins
      else pushCold st ins
    else pushCold st ins
  | .st1 v a =>
    if sOk v && sOk a then pushWord st 77 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .andI d a imm =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then pushWord st 26 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 82 d.toUInt8 a.toUInt8 0 idx.toUInt32
        | none => pushCold st' ins
    else pushCold st ins
  | .ld1x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xff then
      pushWord st 66 d.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld1 d a m =>
    if sOk d && sOk a && m == 0xff then pushWord st 41 d.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .trunc d a m =>
    if sOk d && sOk a then
      if m == 0xffffffff then pushWord st 37 d.toUInt8 a.toUInt8 0 0
      else if m == 0xff then pushWord st 96 d.toUInt8 a.toUInt8 0 0
      else pushCold st ins
    else pushCold st ins
  | .cmpI o d a imm sh =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then
        if o == 5 then pushWord st 74 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 2 then pushWord st 78 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 1 then pushWord st 94 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 0 then pushWord st 90 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 3 then pushWord st 108 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 4 then pushWord st 109 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 9 && sh == 56 then pushWord st 88 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if o == 6 && sh == 0 then pushWord st 101 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if o == 6 then pushWord st 123 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 7 then pushWord st 124 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 8 then pushWord st 125 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 9 then pushWord st 126 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else pushCold st ins
      else if o == 5 then
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord5 st' 86 d.toUInt8 a.toUInt8 idx sh 0
        | none => pushCold st' ins
      else if o == 2 then
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord5 st' 99 d.toUInt8 a.toUInt8 idx sh 0
        | none => pushCold st' ins
      else pushCold st ins
    else pushCold st ins
  | .cmp o d a b sh =>
    if sOk d && sOk a && sOk b then
      if o == 5 then pushWord5 st 104 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 2 then pushWord5 st 110 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 3 then pushWord5 st 106 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 4 then pushWord5 st 105 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 0 then pushWord5 st 100 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 1 then pushWord5 st 111 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else pushCold st ins
    else pushCold st ins
  | .or d a b =>
    if sOk d && sOk a && sOk b then pushWord st 32 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .subM d a b m =>
    if sOk d && sOk a && sOk b then
      if m == 0xffffffffffffffff then pushWord st 65 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if m == 0xffffffff then pushWord st 84 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .xorI d a imm =>
    if sOk d && sOk a && imm ≤ 0xffffffff then pushWord st 31 d.toUInt8 a.toUInt8 0 imm.toUInt32
    else pushCold st ins
  | .jeq a b tgt =>
    if sOk a && sOk b then pushBr st ins 35 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .xor d a b =>
    if sOk d && sOk a && sOk b then pushWord st 44 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .orI d a imm =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then pushWord st 75 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 92 d.toUInt8 a.toUInt8 0 idx.toUInt32
        | none => pushCold st' ins
    else pushCold st ins
  | .ret rb =>
    if sOk rb then pushWord st 68 rb.toUInt8 0 0 0 else pushCold st ins
  | .call fnIdx ab rb =>
    if sOk ab && sOk rb then pushWord st 70 ab.toUInt8 rb.toUInt8 0 fnIdx else pushCold st ins
  | .jne a b tgt =>
    if sOk a && sOk b then pushBr st ins 46 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .jvge b i tgt =>
    if sOk b && sOk i then pushBr st ins 91 b.toUInt8 i.toUInt8 0 tgt else pushCold st ins
  | .jntst a imm tgt =>
    if sOk a && tgtOk tgt then
      if imm < 256 then pushWord st 72 a.toUInt8 imm.toUInt8 0 (tgt <<< 3)
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 97 a.toUInt8 idx 0 (tgt <<< 3)
        | none => pushCold st' ins
    else pushCold st ins
  | .mulI d a imm m =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then
        if m == 0xffffffff then pushWord st 47 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if m == 0xffffffffffffffff then pushWord st 57 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else pushCold st ins
      else if m == 0xffffffffffffffff then
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 115 d.toUInt8 a.toUInt8 0 idx.toUInt32
        | none => pushCold st' ins
      else pushCold st ins
    else pushCold st ins
  | .mulM d a b m =>
    if sOk d && sOk a && sOk b && m == 0xffffffffffffffff then
      pushWord st 80 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .lshr d a b n =>
    if sOk d && sOk a && sOk b then
      if n == 64 then pushWord st 81 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if n == 32 then pushWord st 121 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .and d a b =>
    if sOk d && sOk a && sOk b then pushWord st 48 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .shlM d a b n m =>
    if sOk d && sOk a && sOk b then
      if n == 64 && m == 0xffffffffffffffff then pushWord st 83 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if n == 32 && m == 0xffffffff then pushWord st 120 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .jslt8 a tgt =>
    if sOk a then pushBr st ins 98 a.toUInt8 0 0 tgt else pushCold st ins
  | .st8d v b disp =>
    if sOk v && sOk b && disp ≤ 0xffffffff then
      pushWord st 95 v.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .notM d a m =>
    if sOk d && sOk a then
      if m == 0xffffffffffffffff then pushWord st 93 d.toUInt8 a.toUInt8 0 0
      else if m == 0xffffffff then pushWord st 122 d.toUInt8 a.toUInt8 0 0
      else pushCold st ins
    else pushCold st ins
  | .negM d a m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then pushWord st 119 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .sext d a sh m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then pushWord st 117 d.toUInt8 a.toUInt8 sh 0
    else pushCold st ins
  | .ashrI d a amt sh m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then
      pushWord5 st 118 d.toUInt8 a.toUInt8 amt sh 0
    else pushCold st ins
  | .subb d0 d1 a b c m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && sOk c && m == 0xffffffffffffffff then
      pushWord5 st 107 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 c.toUInt8
    else pushCold st ins
  | .addc d0 d1 a b c n m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && sOk c && n == 64 && m == 0xffffffffffffffff then
      pushWord5 st 85 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 c.toUInt8
    else pushCold st ins
  | .umulw d0 d1 a b n m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && n == 64 && m == 0xffffffffffffffff then
      pushWord5 st 89 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .st1x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 102 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .incjlt i lim tgt =>
    if sOk i && sOk lim then pushBr st ins 103 i.toUInt8 lim.toUInt8 0 tgt else pushCold st ins
  | .jvgt b i tgt =>
    if sOk b && sOk i then pushBr st ins 112 b.toUInt8 i.toUInt8 0 tgt else pushCold st ins
  | .jsgt8 a tgt =>
    if sOk a then pushBr st ins 113 a.toUInt8 0 0 tgt else pushCold st ins
  | .select d c a b =>
    if sOk d && sOk c && sOk a && sOk b then
      pushWord5 st 136 d.toUInt8 c.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .ld8x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xffffffffffffffff then
      pushWord st 137 d.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .st8x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 138 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld4d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xffffffff then
      pushWord st 139 d.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .st4d v b disp =>
    if sOk v && sOk b && disp ≤ 0xffffffff then
      pushWord st 140 v.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .ld1d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xff then
      pushWord st 141 d.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .st1d v b disp =>
    if sOk v && sOk b && disp ≤ 0xffffffff then
      pushWord st 142 v.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | _ => pushCold st ins

@[inline] private def writeWordAt (w : ByteArray) (pc : Nat)
    (op b1 b2 b3 : UInt8) (imm32 : UInt32) : ByteArray :=
  let off := pc * 8
  w.set! off op
    |>.set! (off + 1) b1
    |>.set! (off + 2) b2
    |>.set! (off + 3) b3
    |>.set! (off + 4) imm32.toUInt8
    |>.set! (off + 5) (imm32 >>> 8).toUInt8
    |>.set! (off + 6) (imm32 >>> 16).toUInt8
    |>.set! (off + 7) (imm32 >>> 24).toUInt8

@[inline] private def clearPlanAround (plan : Array UInt8) (pc : Nat) : Array UInt8 :=
  let p1 := if pc < plan.size then plan.set! pc 0 else plan
  let p2 := if pc ≥ 1 && pc - 1 < p1.size then p1.set! (pc - 1) 0 else p1
  if pc ≥ 2 && pc - 2 < p2.size then p2.set! (pc - 2) 0 else p2

/-- Untrusted bytecode packer encoding `P : Prog` into 8-byte little-endian `PackedProg`,
fusing CFG-safe superops and automatically attaching `LimbKernel` (`128`), `NatDivKernel` (`129`),
and unified `StdKernel` (`130`) macro-op dispatches whenever validated. Soundness is established
purely at runtime by `checkPacked P pp = true`. -/
public def packProg (P : Prog) : PackedProg := Id.run do
  let mut st : PackSt :=
    { words := ByteArray.emptyWithCapacity (P.code.size * 8)
    , consts := ByteArray.emptyWithCapacity 1024
    , poolMap := {}
    , cold := #[] }
  for ins in P.code do
    st := encodeOne st ins
  let dirtyOk := P.wf && progClosed P && checkProgLiveEntry P
  let wfClosed := P.wf && progClosed P
  let limbPairs := recognizeProgLimbKernels P
  let limbsRaw := limbPairs.map Prod.snd
  let limbsOk := if checkLimbSideTable P limbsRaw then limbsRaw else #[]
  let natDivFns := if wfClosed then findBnDivModFns P else #[]
  let mut plan := scanSuperOps P
  let mut w := st.words
  let mut cold := st.cold
  let mut skipPcs := Array.replicate P.code.size false
  -- Clear `plan[pc-2..pc]` and record `skipPcs` for `LimbKernel` (`128`) and `NatDiv` (`129`).
  if dirtyOk && !limbsOk.isEmpty && limbsOk.size < 256 && w.size == P.code.size * 8 then
    for k in [:limbPairs.size] do
      let (fnIdx, desc) := limbPairs[k]!
      if fnIdx < P.fns.size && fnIdx < 65536 then
        let fn := P.fns[fnIdx]!
        let pc := fn.entry.toNat + desc.headerOff
        let slice := extractSlice P.code fn
        let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
        if pc < P.code.size && desc.exitOff < fn.codeLen.toNat &&
            fn.entry.toNat + desc.exitOff < P.code.size &&
            checkFnEntryUnique P fnIdx pc &&
            checkFnEntryUnique P fnIdx (fn.entry.toNat + desc.exitOff) &&
            limbExitLiveSubHdr fn.numSlots.toNat (liveIn.getD desc.headerOff #[])
              (liveIn.getD desc.exitOff #[]) desc &&
            checkLimbDescInFn P fn desc then
          plan := clearPlanAround plan pc
          skipPcs := skipPcs.set! pc true
  if wfClosed && !natDivFns.isEmpty && w.size == P.code.size * 8 then
    for fnIdx in natDivFns do
      if fnIdx < P.fns.size && fnIdx < 65536 then
        let fn := P.fns[fnIdx]!
        let pc := fn.entry.toNat
        if pc < P.code.size then
          plan := clearPlanAround plan pc
          skipPcs := skipPcs.set! pc true
  let stdPairs :=
    if wfClosed && w.size == P.code.size * 8 then recognizeProgStdKernels P dirtyOk skipPcs else #[]
  for (pc, _) in stdPairs do
    plan := clearPlanAround plan pc
  -- Patch superops (skipping any macro-op PCs, overlaps, or `skipDead` sites failing liveness).
  if verifySuperScan P plan && w.size == P.code.size * 8 && w.size < packWordsLimit then
        -- Precompute per-PC owner function entry and liveness table when `dirtyOk = true`.
        let fnLive : Array (Option (Array (Array UInt64))) :=
          if dirtyOk then
            P.fns.map fun fn =>
              let hasSkip := anyBelow fn.codeLen.toNat fun k =>
                let pc := fn.entry.toNat + k
                if pc < plan.size then
                  let tag := plan[pc]!.toNat
                  if tag != 0 then
                    match superTable[tag - 1]? with
                    | some d => d.skipDead != 0
                    | none => false
                  else false
                else false
              if hasSkip then
                some (computeLiveHintsBits P.fns fn (extractSlice P.code fn))
              else none
          else #[]
        let mut pcFnEntry : Array Nat := Array.replicate P.code.size 0
        let mut pcFnIdx : Array Nat := Array.replicate P.code.size P.fns.size
        if dirtyOk then
          for fnIdx in [:P.fns.size] do
            let fn := P.fns[fnIdx]!
            for k in [:fn.codeLen.toNat] do
              let pc := fn.entry.toNat + k
              if pc < P.code.size then
                pcFnEntry := pcFnEntry.set! pc fn.entry.toNat
                pcFnIdx := pcFnIdx.set! pc fnIdx
        for pc in [:P.code.size] do
          let tag := plan[pc]!.toNat
          if tag != 0 then
            match superTable[tag - 1]? with
            | some desc =>
              if desc.skipDead == 0 then
                w := w.set! (pc * 8) desc.op
              else
                let liveOpt : Option (Array (Array UInt64)) :=
                  if dirtyOk then
                    let fi := pcFnIdx[pc]!
                    if fi < fnLive.size then fnLive[fi]! else none
                  else none
                let entry := if dirtyOk then pcFnEntry[pc]! else 0
                if hwNow : w.size = P.code.size * 8 then
                  if hltNow : w.size < packWordsLimit then
                    if superDeadAt desc w P.code.size hwNow hltNow pc entry liveOpt then
                      w := w.set! (pc * 8) desc.op
                    else if desc.op == 2 then
                      -- Fallback `shlI64+addM64+ld8` with live `d1` to pair `op=5` (`shl+addM`).
                      w := w.set! (pc * 8) 5
            | none => pure ()
  -- Patch `LimbKernel` (`128`) macro-op words (preserving original instruction in `cold`).
  if dirtyOk && !limbsOk.isEmpty && limbsOk.size < 256 && w.size == P.code.size * 8 then
    for k in [:limbPairs.size] do
      let (fnIdx, desc) := limbPairs[k]!
      if fnIdx < P.fns.size && fnIdx < 65536 then
        let fn := P.fns[fnIdx]!
        let pc := fn.entry.toNat + desc.headerOff
        let slice := extractSlice P.code fn
        let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
        if pc < P.code.size && desc.exitOff < fn.codeLen.toNat &&
            fn.entry.toNat + desc.exitOff < P.code.size &&
            checkFnEntryUnique P fnIdx pc &&
            checkFnEntryUnique P fnIdx (fn.entry.toNat + desc.exitOff) &&
            limbExitLiveSubHdr fn.numSlots.toNat (liveIn.getD desc.headerOff #[])
              (liveIn.getD desc.exitOff #[]) desc &&
            checkLimbDescInFn P fn desc then
          let coldIdx := UInt32.ofNat cold.size
          cold := cold.push P.code[pc]!
          let fn16 := UInt16.ofNat fnIdx
          w := writeWordAt w pc limbOpcode (UInt8.ofNat k) fn16.toUInt8 (fn16 >>> 8).toUInt8 coldIdx
  -- Patch `NatDivKernel` (`129`) macro-op words (preserving original instruction in `cold`).
  if wfClosed && !natDivFns.isEmpty && w.size == P.code.size * 8 then
    for fnIdx in natDivFns do
      if fnIdx < P.fns.size && fnIdx < 65536 then
        let fn := P.fns[fnIdx]!
        let pc := fn.entry.toNat
        if pc < P.code.size then
          let coldIdx := UInt32.ofNat cold.size
          cold := cold.push P.code[pc]!
          let fn16 := UInt16.ofNat fnIdx
          w := writeWordAt w pc natDivOpcode fn16.toUInt8 (fn16 >>> 8).toUInt8 0 coldIdx
  -- Patch unified `StdKernel` (`130`) macro-op words (preserving original instruction in `cold`).
  let mut stdKernels : Array StdKernelEntry := #[]
  if !stdPairs.isEmpty && stdPairs.size < 65536 && w.size == P.code.size * 8 then
    for k in [:stdPairs.size] do
      let (pc, ent) := stdPairs[k]!
      if pc < P.code.size then
        let k16 := UInt16.ofNat stdKernels.size
        stdKernels := stdKernels.push ent
        let coldIdx := UInt32.ofNat cold.size
        cold := cold.push P.code[pc]!
        w := writeWordAt w pc stdKernelOpcode ent.desc.subop k16.toUInt8 (k16 >>> 8).toUInt8
          coldIdx
  return {
    words := w
    consts := st.consts
    cold := cold
    fns := P.fns
    fnNames := P.fnNames
    limbs := limbsOk
    stdKernels := stdKernels
    dirtyOk := dirtyOk
  }

end LeanQbe.T.FastInterp
