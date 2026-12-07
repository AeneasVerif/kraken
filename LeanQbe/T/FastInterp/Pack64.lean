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

/-- Reserved secondary opcode for `LimbKernel` macro-op dispatch (`112`, outside `0..40` primary
table so primary `stepPacked` stays at `<= 42` literals). -/
public abbrev limbOpcode : UInt8 := 112

/-- Packed 8-byte little-endian FastInterp program with deduplicated 64-bit constant pool,
cold `Instr` fallback table, validated `LimbKernelDesc` side-table, and uninit-entry dirty-frame
eligibility flag (`0` proof dependencies, `M1`-clean). -/
public structure PackedProg where
  words : ByteArray
  consts : ByteArray
  cold : Array Instr
  fns : Array FnInfo
  fnNames : Array String
  limbs : Array LimbKernelDesc := #[]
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

/-- Decode one packed 8-byte instruction word at byte offset `off`.
Layout: `op:u8 | b1:u8 | b2:u8 | b3:u8 | imm32:u32` (with optional `b4` at `off+4`,
`b5` at `off+5` for 5-slot/pool ops). -/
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
  | 0 => some (.jult s1 s2 imm32)
  | 1 => some (.jeqI s1 b2.toUInt64 imm32)
  | 3 => some (.juge s1 s2 imm32)
  | 4 => some (.ld4x s1 s2 s3 imm32.toUInt64 0xffffffff)
  | 6 => some (.st4 s1 s2)
  | 9 => some (.addM s1 s2 s3 0xffffffffffffffff)
  | 10 => some (.movI s1 imm32.toUInt64)
  | 11 => some (.addI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 12 => some (.lshrI s1 s2 b3)
  | 13 => some (.jnz s1 imm32)
  | 16 => some (.mov s1 s2)
  | 17 => some (.addI s1 s2 imm32.toUInt64 0xffffffff)
  | 18 => some (.ld8d s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 21 => some (.shlI s1 s2 b3 0xffffffff)
  | 22 => some (.st4x s1 s2 s3 imm32.toUInt64)
  | 25 => some (.ld4 s1 s2 0xffffffff)
  | 26 => some (.andI s1 s2 imm32.toUInt64)
  | 27 => some (.jneI s1 b2.toUInt64 imm32)
  | 28 => some (.ld8 s1 s2 0xffffffffffffffff)
  | 29 => some (.shlI s1 s2 b3 0xffffffffffffffff)
  | 31 => some (.xorI s1 s2 imm32.toUInt64)
  | 32 => some (.or s1 s2 s3)
  | 34 => (decC consts b2).map fun c => .jneI s1 c imm32
  | 35 => some (.jeq s1 s2 imm32)
  | 37 => some (.trunc s1 s2 0xffffffff)
  | 39 => some (.subI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 41 => some (.ld1 s1 s2 0xff)
  | 42 => some (.st8 s1 s2)
  | 44 => some (.xor s1 s2 s3)
  | 45 => some (.jmp imm32)
  | 46 => some (.jne s1 s2 imm32)
  | 47 => some (.mulI s1 s2 imm32.toUInt64 0xffffffff)
  | 48 => some (.and s1 s2 s3)
  | 50 => (decC consts b2).map fun c => .jtst s1 c imm32
  | 51 => some (.addM s1 s2 s3 0xffffffff)
  | 57 => some (.mulI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 58 => some (.subI s1 s2 imm32.toUInt64 0xffffffff)
  | 61 => some (.jtst s1 b2.toUInt64 imm32)
  | 65 => some (.subM s1 s2 s3 0xffffffffffffffff)
  | 66 => some (.ld1x s1 s2 s3 imm32.toUInt64 0xff)
  | 67 => (decC consts b2).map fun c => .jeqI s1 c imm32
  | 68 => some (.ret s1)
  | 70 => some (.call imm32 s1 s2)
  | 72 => some (.jntst s1 b2.toUInt64 imm32)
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
  | 91 => some (.jvge s1 s2 imm32)
  | 92 => (decC16 consts imm32.toUInt16).map fun c => .orI s1 s2 c
  | 93 => some (.notM s1 s2 0xffffffffffffffff)
  | 94 => some (.cmpI 1 s1 s2 imm32.toUInt64 b3)
  | 95 => some (.st8d s1 s2 imm32.toUInt64)
  | 96 => some (.trunc s1 s2 0xff)
  | 97 => (decC consts b2).map fun c => .jntst s1 c imm32
  | 98 => some (.jslt8 s1 imm32)
  | 99 =>
    let b4 := pb4 words off hoff hsz
    (decC consts b3).map fun c => .cmpI 2 s1 s2 c b4
  | 100 => some (.cmp 0 s1 s2 s3 (pb4 words off hoff hsz))
  | 101 => some (.cmpI 6 s1 s2 imm32.toUInt64 0)
  | 102 => some (.st1x s1 s2 s3 imm32.toUInt64)
  | 103 => some (.incjlt s1 s2 imm32)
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
  | 112 => some (.jvgt s1 s2 imm32)
  | 113 => some (.jsgt8 s1 imm32)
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

/-- Validate that `desc` is a verified `LimbKernel` inside `fn` (checking `checkFnLive`,
`checkLimbKernelAt`, and header-entry slot liveness; does not require `checkKernelNoInteriorTargets`
since rotated pre-header skip jumps target `exitOff`). -/
@[expose] public def checkLimbDescInFn (P : Prog) (fn : FnInfo) (desc : LimbKernelDesc) : Bool :=
  let slice := extractSlice P.code fn
  if !slice.any isCarryInstr then false
  else
    let liveIn := computeLiveHints P.fns fn slice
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
  (!pp.dirtyOk || (P.wf && progClosed P && checkProgLiveEntry P))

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
and exact `decodePacked` recovery of every instruction `P.code[pc]` (`0` axioms, `M1`-clean). -/
@[expose] public def checkPacked (P : Prog) (pp : PackedProg) : Bool :=
  if hm : checkMeta P pp = true then
    verifySuperWords P pp.words && checkLoop P pp hm 0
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
      let liveIn := computeLiveHints P.fns fn slice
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
  exact h.1.1.1.1.1.1.1.1.1

public theorem checkMeta_words_size {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.words.size = P.code.size * 8 := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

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
  exact h.1.1.1.1.1.1.1.2

public theorem checkMeta_consts_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.consts.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

public theorem checkMeta_cold_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.cold.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

public theorem checkMeta_limbs_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.limbs.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

public theorem checkMeta_fns_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fns = P.fns := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

public theorem checkMeta_fnNames_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fnNames = P.fnNames := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

public theorem checkMeta_limbs_valid {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    checkLimbSideTable P pp.limbs = true := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

public theorem checkMeta_dirtyOk_sound {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true)
    (hdir : pp.dirtyOk = true) :
    P.wf = true ∧ progClosed P = true ∧ checkProgLiveEntry P = true := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, hdir, Bool.not_true] at h
  rcases h.2 with hf | hok
  · cases hf
  · exact ⟨hok.1.1, hok.1.2, hok.2⟩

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
  · rw [Bool.and_eq_true] at h
    exact h.1
  · cases h

/-- Translation validator soundness: `checkPacked P pp = true` implies `checkMeta P pp = true`
and `decodePacked pp pc = some P.code[pc]` for every valid `pc < P.code.size`. -/
public theorem checkPacked_sound {P : Prog} {pp : PackedProg} (h : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size), decodePacked pp pc = some (P.code[pc]'hpc) := by
  unfold checkPacked at h
  split at h
  · next hm =>
    rw [Bool.and_eq_true] at h
    exact ⟨hm, fun pc hpc => checkLoop_sound P pp hm 0 h.2 pc (Nat.zero_le _) hpc⟩
  · cases h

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

/-- Every valid `decodeWord` opcode is `< 127` (not a superop) or `255` (cold escape). -/
public theorem decodeWord_op_valid {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    ((pb0 words hoff).toNat < 127 ∧ superDescOfOp? (pb0 words hoff) = none) ∨
    pb0 words hoff = 255 := by
  unfold decodeWord at hdec
  dsimp only at hdec
  split at hdec <;>
    first | (cases hdec; done) | (rename_i _ heq; rw [heq]; decide)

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

private def encodeOne (st : PackSt) (ins : Instr) : PackSt :=
  match ins with
  | .jmp tgt => pushWord st 45 0 0 0 tgt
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
    if sOk a && sOk b then pushWord st 0 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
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
    if sOk c then pushWord st 13 c.toUInt8 0 0 tgt else pushCold st ins
  | .st4 v a =>
    if sOk v && sOk a then pushWord st 6 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .jeqI a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 1 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 67 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .lshrI d a amt =>
    if sOk d && sOk a then pushWord st 12 d.toUInt8 a.toUInt8 amt 0 else pushCold st ins
  | .jneI a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 27 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 34 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .mov d a =>
    if sOk d && sOk a then pushWord st 16 d.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .juge a b tgt =>
    if sOk a && sOk b then pushWord st 3 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .st4x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 22 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld8d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xffffffffffffffff then
      pushWord st 18 d.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .jtst a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 61 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 50 a.toUInt8 idx 0 tgt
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
    if sOk a && sOk b then pushWord st 35 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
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
    if sOk a && sOk b then pushWord st 46 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .jvge b i tgt =>
    if sOk b && sOk i then pushWord st 91 b.toUInt8 i.toUInt8 0 tgt else pushCold st ins
  | .jntst a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 72 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst8 st imm
        match oidx with
        | some idx => pushWord st' 97 a.toUInt8 idx 0 tgt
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
    if sOk a then pushWord st 98 a.toUInt8 0 0 tgt else pushCold st ins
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
    if sOk i && sOk lim then pushWord st 103 i.toUInt8 lim.toUInt8 0 tgt else pushCold st ins
  | .jvgt b i tgt =>
    if sOk b && sOk i then pushWord st 112 b.toUInt8 i.toUInt8 0 tgt else pushCold st ins
  | .jsgt8 a tgt =>
    if sOk a then pushWord st 113 a.toUInt8 0 0 tgt else pushCold st ins
  | _ => pushCold st ins


/-- Untrusted bytecode packer encoding `P : Prog` into 8-byte little-endian `PackedProg`.
Soundness is established purely at runtime by `checkPacked P pp = true`. -/
public def packProg (P : Prog) : PackedProg := Id.run do
  let mut st : PackSt :=
    { words := ByteArray.emptyWithCapacity (P.code.size * 8)
    , consts := ByteArray.emptyWithCapacity 1024
    , poolMap := {}
    , cold := #[] }
  for ins in P.code do
    st := encodeOne st ins
  let plan := scanSuperOps P
  let words :=
    if verifySuperScan P plan && decide (st.words.size = P.code.size * 8) then
      Id.run do
        let mut w := st.words
        for pc in [:P.code.size] do
          let tag := plan[pc]!.toNat
          if tag != 0 then
            match superTable[tag - 1]? with
            | some desc => w := w.set! (pc * 8) desc.op
            | none => pure ()
        return w
    else
      st.words
  let limbs := (recognizeProgLimbKernels P).map Prod.snd
  let limbsOk := if checkLimbSideTable P limbs then limbs else #[]
  let dirtyOk := P.wf && progClosed P && checkProgLiveEntry P
  return ⟨words, st.consts, st.cold, P.fns, P.fnNames, limbsOk, dirtyOk⟩

end LeanQbe.T.FastInterp
