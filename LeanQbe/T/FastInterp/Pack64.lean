/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.ByteArrayLE
public import LeanQbe.T.FastInterp.Descr
import Std.Data.HashMap

/-!
# Packed 8-Byte Little-Endian Bytecode Encoding and Translation Validator (`Pack64`)

Defines `PackedProg`: an 8-byte-per-instruction little-endian `ByteArray` bytecode representation
using hot-first opcode numbering (`0..41` top Kissat ops, `42..79` warm Kissat/BigNum ops, `80`
cold `Array Instr` escape), flattened comparison opcodes, a deduplicated 64-bit constant pool
(`consts : ByteArray`), and `fns`/`fnNames` metadata.

Also provides:
* Untrusted encoder `packProg : Prog → PackedProg`
* Pure Boolean translation validator `checkPacked : Prog → PackedProg → Bool` checking
  metadata parity and `decodePacked pp pc = some P.code[pc]` for every `pc < P.code.size`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Packed 8-byte little-endian FastInterp program with deduplicated 64-bit constant pool and
cold `Instr` fallback table (`0` proof dependencies, `M1`-clean). -/
public structure PackedProg where
  words : ByteArray
  consts : ByteArray
  cold : Array Instr
  fns : Array FnInfo
  fnNames : Array String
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
  | 0 => some (.jmp imm32)
  | 1 => some (.addM s1 s2 s3 0xffffffffffffffff)
  | 2 => some (.addI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 3 => some (.jult s1 s2 imm32)
  | 4 => some (.shlI s1 s2 b3 0xffffffffffffffff)
  | 5 => some (.ld4x s1 s2 s3 imm32.toUInt64 0xffffffff)
  | 6 => some (.movI s1 imm32.toUInt64)
  | 7 => some (.ld4 s1 s2 0xffffffff)
  | 8 => some (.ld8 s1 s2 0xffffffffffffffff)
  | 9 => some (.jnz s1 imm32)
  | 10 => some (.st4 s1 s2)
  | 11 => some (.jeqI s1 b2.toUInt64 imm32)
  | 12 => some (.lshrI s1 s2 b3)
  | 13 => some (.jneI s1 b2.toUInt64 imm32)
  | 14 => some (.addI s1 s2 imm32.toUInt64 0xffffffff)
  | 15 => some (.mov s1 s2)
  | 16 => some (.juge s1 s2 imm32)
  | 17 => some (.st4x s1 s2 s3 imm32.toUInt64)
  | 18 => some (.ld8d s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 19 => some (.jtst s1 b2.toUInt64 imm32)
  | 20 => some (.st8 s1 s2)
  | 21 => some (.subI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 22 => some (.st1 s1 s2)
  | 23 => some (.andI s1 s2 imm32.toUInt64)
  | 24 => some (.cmpI 5 s1 s2 imm32.toUInt64 b3)
  | 25 => some (.ld1x s1 s2 s3 imm32.toUInt64 0xff)
  | 26 => some (.ld1 s1 s2 0xff)
  | 27 => some (.trunc s1 s2 0xffffffff)
  | 28 => some (.cmpI 2 s1 s2 imm32.toUInt64 b3)
  | 29 => some (.addM s1 s2 s3 0xffffffff)
  | 30 => some (.or s1 s2 s3)
  | 31 => some (.shlI s1 s2 b3 0xffffffff)
  | 32 => some (.subM s1 s2 s3 0xffffffffffffffff)
  | 33 => some (.xorI s1 s2 imm32.toUInt64)
  | 34 => some (.mulI s1 s2 imm32.toUInt64 0xffffffff)
  | 35 => some (.jeq s1 s2 imm32)
  | 36 => some (.incjlt s1 s2 imm32)
  | 37 => some (.jntst s1 b2.toUInt64 imm32)
  | 38 => some (.orI s1 s2 imm32.toUInt64)
  | 39 => some (.subI s1 s2 imm32.toUInt64 0xffffffff)
  | 40 => some (.ret s1)
  | 41 => some (.call imm32 s1 s2)
  | 42 => (decC consts b2).map fun c => .jtst s1 c imm32
  | 43 => (decC consts b3).map fun c => .orI s1 s2 c
  | 44 => some (.jne s1 s2 imm32)
  | 45 => some (.jvge s1 s2 imm32)
  | 46 => some (.xor s1 s2 s3)
  | 47 => (decC consts b2).map fun c => .jntst s1 c imm32
  | 48 => (decC consts b3).map fun c => .andI s1 s2 c
  | 49 => some (.mulM s1 s2 s3 0xffffffffffffffff)
  | 50 => some (.lshr s1 s2 s3 64)
  | 51 => some (.and s1 s2 s3)
  | 52 =>
    let b4 := pb4 words off hoff hsz
    (decC consts b3).map fun c => .cmpI 5 s1 s2 c b4
  | 53 => some (.shlM s1 s2 s3 64 0xffffffffffffffff)
  | 54 => some (.trunc s1 s2 0xff)
  | 55 => some (.jslt8 s1 imm32)
  | 56 =>
    let b4 := pb4 words off hoff hsz
    (decC consts b3).map fun c => .cmpI 2 s1 s2 c b4
  | 57 => some (.st8d s1 s2 imm32.toUInt64)
  | 58 => some (.mulI s1 s2 imm32.toUInt64 0xffffffffffffffff)
  | 59 => some (.notM s1 s2 0xffffffffffffffff)
  | 60 => (decC consts b2).map fun c => .movI s1 c
  | 61 => (decC consts b2).map fun c => .jneI s1 c imm32
  | 62 => (decC consts b2).map fun c => .jeqI s1 c imm32
  | 63 =>
    let s4 := ps4 words off hoff hsz
    let s5 := ps5 words off hoff hsz
    some (.subb s1 s2 s3 s4 s5 0xffffffffffffffff)
  | 64 =>
    let s4 := ps4 words off hoff hsz
    let s5 := ps5 words off hoff hsz
    some (.addc s1 s2 s3 s4 s5 64 0xffffffffffffffff)
  | 65 =>
    let s4 := ps4 words off hoff hsz
    some (.umulw s1 s2 s3 s4 64 0xffffffffffffffff)
  | 66 => some (.cmpI 1 s1 s2 imm32.toUInt64 b3)
  | 67 => some (.cmpI 0 s1 s2 imm32.toUInt64 b3)
  | 68 => some (.cmpI 3 s1 s2 imm32.toUInt64 b3)
  | 69 => some (.cmpI 4 s1 s2 imm32.toUInt64 b3)
  | 70 => some (.cmpI 9 s1 s2 imm32.toUInt64 56)
  | 71 => some (.cmpI 6 s1 s2 imm32.toUInt64 0)
  | 72 => some (.cmp 5 s1 s2 s3 (pb4 words off hoff hsz))
  | 73 => some (.cmp 2 s1 s2 s3 (pb4 words off hoff hsz))
  | 74 => some (.cmp 3 s1 s2 s3 (pb4 words off hoff hsz))
  | 75 => some (.cmp 4 s1 s2 s3 (pb4 words off hoff hsz))
  | 76 => some (.cmp 0 s1 s2 s3 (pb4 words off hoff hsz))
  | 77 => some (.cmp 1 s1 s2 s3 (pb4 words off hoff hsz))
  | 78 => some (.subM s1 s2 s3 0xffffffff)
  | 79 => some (.st1x s1 s2 s3 imm32.toUInt64)
  | 80 =>
    if h : imm32.toNat < cold.size then
      some (cold.uget imm32.toUSize (pack_u32_toUSize_lt h))
    else
      none
  | _ => none

/-- Total decoded instruction at bytecode PC `pc : Nat`. -/
@[expose] public def decodePacked (pp : PackedProg) (pc : Nat) : Option Instr :=
  if h : pc * 8 + 8 ≤ pp.words.size ∧ pp.words.size < packWordsLimit then
    decodeWord pp.words pp.consts pp.cold (USize.ofNat (pc * 8))
      (pack_ofNat_mul8_le h.1 h.2) h.2
  else
    none

/-- Metadata validation for `PackedProg` against `Prog`. -/
@[expose] public def checkMeta (P : Prog) (pp : PackedProg) : Bool :=
  decide (P.code.size < packCodeLimit) &&
  decide (pp.words.size == P.code.size * 8) &&
  decide (pp.consts.size % 8 == 0) &&
  decide (pp.consts.size < packWordsLimit) &&
  decide (pp.cold.size < packWordsLimit) &&
  (pp.fns == P.fns) &&
  (pp.fnNames == P.fnNames)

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

/-- Pure Boolean translation validator verifying metadata match and exact `decodePacked`
recovery of every instruction `P.code[pc]` (`0` axioms, `M1`-clean). -/
@[expose] public def checkPacked (P : Prog) (pp : PackedProg) : Bool :=
  if hm : checkMeta P pp = true then
    checkLoop P pp hm 0
  else
    false

/-! ## Structural Validator Soundness and Opcode Projection Lemmas -/

public theorem checkMeta_code_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    P.code.size < packCodeLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

public theorem checkMeta_words_size {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.words.size = P.code.size * 8 := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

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
  exact h.1.1.1.1.2

public theorem checkMeta_consts_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.consts.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

public theorem checkMeta_cold_lt {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.cold.size < packWordsLimit := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

public theorem checkMeta_fns_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fns = P.fns := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

public theorem checkMeta_fnNames_eq {P : Prog} {pp : PackedProg} (h : checkMeta P pp = true) :
    pp.fnNames = P.fnNames := by
  unfold checkMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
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

/-- Translation validator soundness: `checkPacked P pp = true` implies `checkMeta P pp = true`
and `decodePacked pp pc = some P.code[pc]` for every valid `pc < P.code.size`. -/
public theorem checkPacked_sound {P : Prog} {pp : PackedProg} (h : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size), decodePacked pp pc = some (P.code[pc]'hpc) := by
  unfold checkPacked at h
  split at h
  · next hm =>
    exact ⟨hm, fun pc hpc => checkLoop_sound P pp hm 0 h pc (Nat.zero_le _) hpc⟩
  · cases h

/-- Congruence on offset for `decodeWord`. -/
public theorem decodeWord_congr_off (words consts : ByteArray) (cold : Array Instr)
    {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 8 ≤ words.size) (h2 : off2.toNat + 8 ≤ words.size)
    (hsz : words.size < packWordsLimit) :
    decodeWord words consts cold off1 h1 hsz = decodeWord words consts cold off2 h2 hsz := by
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

/-- Combined `USize` decode theorem for `Pack64VM`: given `checkPacked P pp = true` and
`hpc : pc.toNat < P.code.size`, `decodeWord` at `off = pc * 8` yields `some (P.code.uget pc hpc)`.
-/
public theorem decodeWord_of_checkPacked {P : Prog} {pp : PackedProg}
    (h : checkPacked P pp = true) {pc : USize} (hpc : pc.toNat < P.code.size) :
    decodeWord pp.words pp.consts pp.cold (pc * 8)
      (by
        have hm := (checkPacked_sound h).1
        rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]
        omega)
      (checkMeta_words_lt (checkPacked_sound h).1) = some (P.code.uget pc hpc) := by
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
    have h2 : decodeWord pp.words pp.consts pp.cold (pc * 8)
        (by rw [pack_pc_mul8_toNat hm hpc, hw]; omega) hlt = some (P.code[pc.toNat]'hpc) := by
      rw [← decodeWord_congr_off pp.words pp.consts pp.cold hof
        (pack_ofNat_mul8_le hfit.1 hfit.2) (by rw [pack_pc_mul8_toNat hm hpc, hw]; omega) hlt]
      exact h0
    simpa [Array.uget] using h2
  · next hnot =>
    exact absurd ⟨by rw [hw]; omega, hlt⟩ hnot

/-- Projection helper for constant-pool opcodes in `decodeWord`. -/
public theorem decC_eq_some {consts : ByteArray} {idx : UInt8} {c : UInt64}
    (h : decC consts idx = some c) :
    ∃ (hc : idx.toNat * 8 + 8 ≤ consts.size),
      consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hc) = c := by
  unfold decC at h
  split at h
  · next hc => cases h; exact ⟨hc, rfl⟩
  · cases h

/-- Projection helper for `.cold` opcode (`80`) in `decodeWord`. -/
public theorem decodeWord_cold_eq {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr}
    (hop : pb0 words hoff = 80)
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

/-- Every valid decoded instruction word has opcode `< 81`. -/
public theorem decodeWord_lt_81 {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {ins : Instr} (hdec : decodeWord words consts cold off hoff hsz = some ins) :
    (pb0 words hoff).toNat < 81 := by
  unfold decodeWord at hdec
  dsimp only at hdec
  split at hdec <;>
    first | (cases hdec; done) | (rename_i _ heq; rw [heq]; decide)

/-! ## Untrusted Packed Bytecode Encoder (`packProg`) -/

private structure PackSt where
  words : ByteArray
  consts : ByteArray
  poolMap : Std.HashMap UInt64 UInt8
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

private def internConst (st : PackSt) (v : UInt64) : PackSt × Option UInt8 :=
  match st.poolMap[v]? with
  | some idx => (st, some idx)
  | none =>
    let n := st.consts.size / 8
    if n < 256 then
      let idx := UInt8.ofNat n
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

@[inline] private def pushCold (st : PackSt) (ins : Instr) : PackSt :=
  let idx := UInt32.ofNat st.cold.size
  pushWord { st with cold := st.cold.push ins } 80 0 0 0 idx

@[inline] private def sOk (s : Slot) : Bool := s.toNat < 256

private def encodeOne (st : PackSt) (ins : Instr) : PackSt :=
  match ins with
  | .jmp tgt => pushWord st 0 0 0 0 tgt
  | .addM d a b m =>
    if sOk d && sOk a && sOk b then
      if m == 0xffffffffffffffff then pushWord st 1 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if m == 0xffffffff then pushWord st 29 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .addI d a imm m =>
    if sOk d && sOk a && imm ≤ 0xffffffff then
      if m == 0xffffffffffffffff then pushWord st 2 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else if m == 0xffffffff then pushWord st 14 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else pushCold st ins
    else pushCold st ins
  | .jult a b tgt =>
    if sOk a && sOk b then pushWord st 3 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .shlI d a amt m =>
    if sOk d && sOk a then
      if m == 0xffffffffffffffff then pushWord st 4 d.toUInt8 a.toUInt8 amt 0
      else if m == 0xffffffff then pushWord st 31 d.toUInt8 a.toUInt8 amt 0
      else pushCold st ins
    else pushCold st ins
  | .ld4x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xffffffff then
      pushWord st 5 d.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .movI d imm =>
    if sOk d then
      if imm ≤ 0xffffffff then pushWord st 6 d.toUInt8 0 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 60 d.toUInt8 idx 0 0
        | none => pushCold st' ins
    else pushCold st ins
  | .ld4 d a m =>
    if sOk d && sOk a && m == 0xffffffff then pushWord st 7 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .ld8 d a m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then pushWord st 8 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .jnz c tgt =>
    if sOk c then pushWord st 9 c.toUInt8 0 0 tgt else pushCold st ins
  | .st4 v a =>
    if sOk v && sOk a then pushWord st 10 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .jeqI a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 11 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 62 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .lshrI d a amt =>
    if sOk d && sOk a then pushWord st 12 d.toUInt8 a.toUInt8 amt 0 else pushCold st ins
  | .jneI a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 13 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 61 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .mov d a =>
    if sOk d && sOk a then pushWord st 15 d.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .juge a b tgt =>
    if sOk a && sOk b then pushWord st 16 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .st4x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 17 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld8d d b disp m =>
    if sOk d && sOk b && disp ≤ 0xffffffff && m == 0xffffffffffffffff then
      pushWord st 18 d.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .jtst a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 19 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 42 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .st8 v a =>
    if sOk v && sOk a then pushWord st 20 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .subI d a imm m =>
    if sOk d && sOk a && imm ≤ 0xffffffff then
      if m == 0xffffffffffffffff then pushWord st 21 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else if m == 0xffffffff then pushWord st 39 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else pushCold st ins
    else pushCold st ins
  | .st1 v a =>
    if sOk v && sOk a then pushWord st 22 v.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .andI d a imm =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then pushWord st 23 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 48 d.toUInt8 a.toUInt8 idx 0
        | none => pushCold st' ins
    else pushCold st ins
  | .ld1x d b i disp m =>
    if sOk d && sOk b && sOk i && disp ≤ 0xffffffff && m == 0xff then
      pushWord st 25 d.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .ld1 d a m =>
    if sOk d && sOk a && m == 0xff then pushWord st 26 d.toUInt8 a.toUInt8 0 0 else pushCold st ins
  | .trunc d a m =>
    if sOk d && sOk a then
      if m == 0xffffffff then pushWord st 27 d.toUInt8 a.toUInt8 0 0
      else if m == 0xff then pushWord st 54 d.toUInt8 a.toUInt8 0 0
      else pushCold st ins
    else pushCold st ins
  | .cmpI o d a imm sh =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then
        if o == 5 then pushWord st 24 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 2 then pushWord st 28 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 1 then pushWord st 66 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 0 then pushWord st 67 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 3 then pushWord st 68 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 4 then pushWord st 69 d.toUInt8 a.toUInt8 sh imm.toUInt32
        else if o == 9 && sh == 56 then pushWord st 70 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else if o == 6 && sh == 0 then pushWord st 71 d.toUInt8 a.toUInt8 0 imm.toUInt32
        else pushCold st ins
      else if o == 5 then
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord5 st' 52 d.toUInt8 a.toUInt8 idx sh 0
        | none => pushCold st' ins
      else if o == 2 then
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord5 st' 56 d.toUInt8 a.toUInt8 idx sh 0
        | none => pushCold st' ins
      else pushCold st ins
    else pushCold st ins
  | .cmp o d a b sh =>
    if sOk d && sOk a && sOk b then
      if o == 5 then pushWord5 st 72 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 2 then pushWord5 st 73 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 3 then pushWord5 st 74 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 4 then pushWord5 st 75 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 0 then pushWord5 st 76 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else if o == 1 then pushWord5 st 77 d.toUInt8 a.toUInt8 b.toUInt8 sh 0
      else pushCold st ins
    else pushCold st ins
  | .or d a b =>
    if sOk d && sOk a && sOk b then pushWord st 30 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .subM d a b m =>
    if sOk d && sOk a && sOk b then
      if m == 0xffffffffffffffff then pushWord st 32 d.toUInt8 a.toUInt8 b.toUInt8 0
      else if m == 0xffffffff then pushWord st 78 d.toUInt8 a.toUInt8 b.toUInt8 0
      else pushCold st ins
    else pushCold st ins
  | .xorI d a imm =>
    if sOk d && sOk a && imm ≤ 0xffffffff then pushWord st 33 d.toUInt8 a.toUInt8 0 imm.toUInt32
    else pushCold st ins
  | .jeq a b tgt =>
    if sOk a && sOk b then pushWord st 35 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .xor d a b =>
    if sOk d && sOk a && sOk b then pushWord st 46 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .orI d a imm =>
    if sOk d && sOk a then
      if imm ≤ 0xffffffff then pushWord st 38 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 43 d.toUInt8 a.toUInt8 idx 0
        | none => pushCold st' ins
    else pushCold st ins
  | .ret rb =>
    if sOk rb then pushWord st 40 rb.toUInt8 0 0 0 else pushCold st ins
  | .call fnIdx ab rb =>
    if sOk ab && sOk rb then pushWord st 41 ab.toUInt8 rb.toUInt8 0 fnIdx else pushCold st ins
  | .jne a b tgt =>
    if sOk a && sOk b then pushWord st 44 a.toUInt8 b.toUInt8 0 tgt else pushCold st ins
  | .jvge b i tgt =>
    if sOk b && sOk i then pushWord st 45 b.toUInt8 i.toUInt8 0 tgt else pushCold st ins
  | .jntst a imm tgt =>
    if sOk a then
      if imm < 256 then pushWord st 37 a.toUInt8 imm.toUInt8 0 tgt
      else
        let (st', oidx) := internConst st imm
        match oidx with
        | some idx => pushWord st' 47 a.toUInt8 idx 0 tgt
        | none => pushCold st' ins
    else pushCold st ins
  | .mulI d a imm m =>
    if sOk d && sOk a && imm ≤ 0xffffffff then
      if m == 0xffffffff then pushWord st 34 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else if m == 0xffffffffffffffff then pushWord st 58 d.toUInt8 a.toUInt8 0 imm.toUInt32
      else pushCold st ins
    else pushCold st ins
  | .mulM d a b m =>
    if sOk d && sOk a && sOk b && m == 0xffffffffffffffff then
      pushWord st 49 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .lshr d a b n =>
    if sOk d && sOk a && sOk b && n == 64 then
      pushWord st 50 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .and d a b =>
    if sOk d && sOk a && sOk b then pushWord st 51 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .shlM d a b n m =>
    if sOk d && sOk a && sOk b && n == 64 && m == 0xffffffffffffffff then
      pushWord st 53 d.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .jslt8 a tgt =>
    if sOk a then pushWord st 55 a.toUInt8 0 0 tgt else pushCold st ins
  | .st8d v b disp =>
    if sOk v && sOk b && disp ≤ 0xffffffff then
      pushWord st 57 v.toUInt8 b.toUInt8 0 disp.toUInt32
    else pushCold st ins
  | .notM d a m =>
    if sOk d && sOk a && m == 0xffffffffffffffff then pushWord st 59 d.toUInt8 a.toUInt8 0 0
    else pushCold st ins
  | .subb d0 d1 a b c m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && sOk c && m == 0xffffffffffffffff then
      pushWord5 st 63 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 c.toUInt8
    else pushCold st ins
  | .addc d0 d1 a b c n m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && sOk c && n == 64 && m == 0xffffffffffffffff then
      pushWord5 st 64 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 c.toUInt8
    else pushCold st ins
  | .umulw d0 d1 a b n m =>
    if sOk d0 && sOk d1 && sOk a && sOk b && n == 64 && m == 0xffffffffffffffff then
      pushWord5 st 65 d0.toUInt8 d1.toUInt8 a.toUInt8 b.toUInt8 0
    else pushCold st ins
  | .st1x v b i disp =>
    if sOk v && sOk b && sOk i && disp ≤ 0xffffffff then
      pushWord st 79 v.toUInt8 b.toUInt8 i.toUInt8 disp.toUInt32
    else pushCold st ins
  | .incjlt i lim tgt =>
    if sOk i && sOk lim then pushWord st 36 i.toUInt8 lim.toUInt8 0 tgt else pushCold st ins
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
  return ⟨st.words, st.consts, st.cold, P.fns, P.fnNames⟩

end LeanQbe.T.FastInterp
