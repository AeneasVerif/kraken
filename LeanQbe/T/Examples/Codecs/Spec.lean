/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Specifications for Verified Systems Codecs (`Codecs.Spec`)

Pure, `Init`-only (`0` compiler, IR, or ISA imports, `<= std3`) mathematical specifications and
algebraic equivalence proofs for:
1. **Castagnoli CRC32C (`0x82F63B78`, RFC 3720)**: bitwise LSB-first specification `crc32cSpec` and
   algebraic GF(2)-linearity equivalence to the Slicing-by-8 (`T_0..T_7`) table update.
2. **LZ4 Block Format**: pure decoder `lz4Decode : List UInt8 → Option (List UInt8)` (handling
   extended literal/match lengths, 16-bit offsets, overlapping RLE match copies, and exact
   end-of-block / malformed-stream rejection), inductive sequence soundness `Lz4Encodes`, and a
   pure hash-table LZ4 block encoder `lz4Encode` with round-trip theorem
   `∀ src, lz4Decode (lz4Encode src) = some src`.
3. **RFC 3629 UTF-8 & Bjoern Hoehrmann Byte-Class DFA**: computable Table 3-7 validator `validUtf8`,
   generative scalar-encoding characterization `Utf8Valid`, 12-class 9-state Hoehrmann DFA
   (`utf8ByteClass`, `utf8DfaStep`, `validUtf8Dfa`), equivalence `validUtf8Dfa = validUtf8`, and
   branchless 64-bit register-packed step formulas (`c0Utf8ByteClass`, `c0Utf8DfaStep`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Codecs

@[expose] public section

/-! ## 1. Castagnoli CRC32C (`0x82F63B78`, RFC 3720) & Slicing-by-8 Algebra -/

/-- Reflected Castagnoli CRC32C polynomial (`0x82F63B78`, bit-reversal of `0x1EDC6F41`). -/
def crc32cPoly : BitVec 32 := 0x82F63B78#32

/-- Single LSB-first CRC32C bit transition given input bit `bit`. -/
def crc32cStepBit (crc : BitVec 32) (bit : Bool) : BitVec 32 :=
  let lsb := crc.getLsbD 0 != bit
  (crc >>> 1) ^^^ (if lsb then crc32cPoly else 0#32)

/-- Zero-input single-bit CRC32C linear shift-XOR step (`bit = false`). -/
def crc32cStep0Bit (c : BitVec 32) : BitVec 32 :=
  (c >>> 1) ^^^ (if c.getLsbD 0 then crc32cPoly else 0#32)

/-- `k` consecutive zero-input CRC32C bit steps. -/
def crc32cStep0N : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | k + 1, c => crc32cStep0N k (crc32cStep0Bit c)

/-- 8-bit (1-byte) zero-input CRC32C linear operator. -/
def crc32cStep0 (c : BitVec 32) : BitVec 32 :=
  crc32cStep0N 8 c

/-- Feed the lowest `k` bits of byte `b` (`0 .. k - 1`, LSB-first) via `crc32cStepBit`. -/
def crc32cByteBitsAux (b : UInt8) : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | k + 1, c => crc32cStepBit (crc32cByteBitsAux b k c) (b.toBitVec.getLsbD k)

/-- Bitwise 1-byte CRC32C update feeding all 8 bits of `b` LSB-first. -/
def crc32cByteBits (crc : BitVec 32) (b : UInt8) : BitVec 32 :=
  crc32cByteBitsAux b 8 crc

/-- Multi-byte bitwise CRC32C update starting from `init`. -/
def crc32cBitUpdate (init : BitVec 32) (bs : List UInt8) : BitVec 32 :=
  bs.foldl crc32cByteBits init

/-- Pure bitwise RFC 3720 / Castagnoli CRC32C specification (`init = 0xFFFFFFFF`, `xorout`). -/
def crc32cSpec (bs : List UInt8) : BitVec 32 :=
  ~~~(crc32cBitUpdate 0xFFFFFFFF#32 bs)

/-- Slicing-by-`k` CRC32C lookup table entry `T_k[i % 256]` (`k = 0..7`). -/
def crc32cTable : Nat → Nat → BitVec 32
  | 0, i => crc32cStep0 (BitVec.ofNat 32 (i % 256))
  | k + 1, i =>
    let prev := crc32cTable k i
    (prev >>> 8) ^^^ crc32cTable 0 (prev &&& 0xFF#32).toNat

/-- Slicing-by-8 64-bit word update consuming 8 bytes packed as little-endian `(w0, w1)`. -/
def crc32cSlice8Step (crc w0 w1 : BitVec 32) : BitVec 32 :=
  let d0 := crc ^^^ w0
  let d1 := w1
  crc32cTable 7 (d0 &&& 0xFF#32).toNat ^^^
  crc32cTable 6 ((d0 >>> 8) &&& 0xFF#32).toNat ^^^
  crc32cTable 5 ((d0 >>> 16) &&& 0xFF#32).toNat ^^^
  crc32cTable 4 (d0 >>> 24).toNat ^^^
  crc32cTable 3 (d1 &&& 0xFF#32).toNat ^^^
  crc32cTable 2 ((d1 >>> 8) &&& 0xFF#32).toNat ^^^
  crc32cTable 1 ((d1 >>> 16) &&& 0xFF#32).toNat ^^^
  crc32cTable 0 (d1 >>> 24).toNat

/-- Table-driven CRC32C update processing 8 bytes at a time via `crc32cSlice8Step`. -/
def crc32cSlice8Update (crc : BitVec 32) : List UInt8 → BitVec 32
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let w0 := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
    let w1 := BitVec.ofNat 32 (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
    crc32cSlice8Update (crc32cSlice8Step crc w0 w1) rest
  | rest => crc32cBitUpdate crc rest

/-! ## 2. LZ4 Block Format Specification (`lz4Decode` & `lz4Encode`) -/

/-- Worst-case LZ4 block compressed byte bound (`LZ4_COMPRESSBOUND(n)`). -/
def lz4MaxCompressedSize (n : Nat) : Nat :=
  n + n / 255 + 16

/-- Decode variable-length LZ4 length extension bytes (`255` continuation bytes). -/
def lz4ReadExtLen (acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b == 255 then
      lz4ReadExtLen (acc + 255) rest
    else
      some (acc + b.toNat, rest)

/-- Copy `k` match bytes from offset `off` (`1 ≤ off ≤ out.length`), supporting overlapping
RLE copies (`k > off`). -/
def lz4CopyMatch (out : List UInt8) (off : Nat) : Nat → List UInt8
  | 0 => out
  | k + 1 => lz4CopyMatch (out ++ [out.getD (out.length - off) 0]) off k

private theorem lz4ReadExtLen_len_le {acc : Nat} {xs rest : List UInt8} {n : Nat}
    (h : lz4ReadExtLen acc xs = some (n, rest)) : rest.length < xs.length := by
  induction xs generalizing acc with
  | nil => simp [lz4ReadExtLen] at h
  | cons b tl ih =>
    simp only [lz4ReadExtLen] at h
    split at h
    · have := ih h; simp only [List.length_cons]; omega
    · cases h; simp

/-- Pure LZ4 block format decoder (`lz4DecodeLoop out src`).
Every valid non-empty LZ4 block ends immediately after the literals of its final sequence. -/
def lz4DecodeLoop (out : List UInt8) : List UInt8 → Option (List UInt8)
  | [] => none
  | tok :: r0 =>
    let litBase := tok.toNat >>> 4
    let mlBase := tok.toNat &&& 0xF
    match hLit : (if litBase == 15 then lz4ReadExtLen 15 r0 else some (litBase, r0)) with
    | none => none
    | some (litLen, r1) =>
      if r1.length < litLen then none
      else
        let out1 := out ++ r1.take litLen
        let r2 := r1.drop litLen
        match hR2 : r2 with
        | [] => some out1
        | [ _ ] => none
        | o0 :: o1 :: r3 =>
          let off := o0.toNat + 256 * o1.toNat
          if off == 0 || off > out1.length then none
          else
            let mlInit := mlBase + 4
            match hMl : (if mlBase == 15 then lz4ReadExtLen mlInit r3 else some (mlInit, r3)) with
            | none => none
            | some (ml, r4) =>
              have hr1 : r1.length ≤ r0.length := by
                split at hLit
                · exact Nat.le_of_lt (lz4ReadExtLen_len_le hLit)
                · cases hLit; exact Nat.le_refl _
              have hr4 : r4.length ≤ r3.length := by
                split at hMl
                · exact Nat.le_of_lt (lz4ReadExtLen_len_le hMl)
                · cases hMl; exact Nat.le_refl _
              have hdec : r4.length < (tok :: r0).length := by
                have hr2 : r2.length = r1.length - litLen := List.length_drop
                have hr3 : r3.length + 2 ≤ r1.length := by
                  have : r2.length = r3.length + 2 := by simp [hR2]
                  omega
                simp only [List.length_cons]
                omega
              lz4DecodeLoop (lz4CopyMatch out1 off ml) r4
termination_by src => src.length

/-- Top-level pure LZ4 block decoder (`List UInt8 → Option (List UInt8)`). -/
def lz4Decode (src : List UInt8) : Option (List UInt8) :=
  lz4DecodeLoop [] src

/-- Encode an LZ4 extended length tail (`255`s followed by `< 255`). -/
def lz4WriteExtLen (n : Nat) : List UInt8 :=
  if h : n < 255 then
    [UInt8.ofNat n]
  else
    255 :: lz4WriteExtLen (n - 255)
termination_by n

/-- Encode a single LZ4 sequence: `lits` plus optional `(off, matchLen)` (`matchLen ≥ 4`). -/
def lz4EncodeSeq (lits : List UInt8) (matchInfo : Option (Nat × Nat)) : List UInt8 :=
  let litLen := lits.length
  let litBase := min litLen 15
  let litExt := if litLen ≥ 15 then lz4WriteExtLen (litLen - 15) else []
  match matchInfo with
  | none =>
    [UInt8.ofNat (litBase <<< 4)] ++ litExt ++ lits
  | some (off, ml) =>
    let mlAdj := ml - 4
    let mlBase := min mlAdj 15
    let tok := UInt8.ofNat ((litBase <<< 4) ||| mlBase)
    let mlExt := if mlAdj ≥ 15 then lz4WriteExtLen (mlAdj - 15) else []
    let offBytes := [UInt8.ofNat (off % 256), UInt8.ofNat ((off / 256) % 256)]
    [tok] ++ litExt ++ lits ++ offBytes ++ mlExt

/-- Structural LZ4 sequence-encoding witness: `enc` is a valid LZ4 sequence stream encoding
`rem` immediately after already-emitted prefix `acc`. -/
inductive Lz4Encodes : List UInt8 → List UInt8 → List UInt8 → Prop where
  | final (acc rem : List UInt8) :
      Lz4Encodes acc rem (lz4EncodeSeq rem none)
  | step {acc lits matchBytes rem restEnc : List UInt8} {off ml : Nat} :
      1 ≤ off → off ≤ (acc ++ lits).length → off < 65536 →
      4 ≤ ml → matchBytes.length = ml →
      lz4CopyMatch (acc ++ lits) off ml = acc ++ lits ++ matchBytes →
      Lz4Encodes (acc ++ lits ++ matchBytes) rem restEnc →
      Lz4Encodes acc (lits ++ matchBytes ++ rem)
        (lz4EncodeSeq lits (some (off, ml)) ++ restEnc)

/-- Pure 32-bit little-endian word read from `Arr : Array UInt8` at `i`. -/
def arrReadU32 (arr : Array UInt8) (i : Nat) : UInt32 :=
  let b0 := (arr[i]?.getD 0).toUInt32
  let b1 := (arr[i + 1]?.getD 0).toUInt32
  let b2 := (arr[i + 2]?.getD 0).toUInt32
  let b3 := (arr[i + 3]?.getD 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- 12-bit Knuth multiplicative hash for LZ4 4-byte prefixes (`0 .. 4095`). -/
def lz4Hash4 (v : UInt32) : Nat :=
  ((v * (2654435761 : UInt32)) >>> 20).toNat % 4096

/-- Longest match length starting at `(ref, ip)` bounded by `limit`. -/
def lz4ExtendMatch (arr : Array UInt8) (limit ref ip m : Nat) : Nat :=
  if h : ip + m < limit then
    if arr[ref + m]? == arr[ip + m]? then
      lz4ExtendMatch arr limit ref ip (m + 1)
    else m
  else m
termination_by limit - (ip + m)

/-- Inner compression loop for `lz4Encode`. -/
def lz4EncodeLoop (arr : Array UInt8) (limit : Nat) :
    Nat → Nat → Array Nat → List UInt8 → List UInt8
  | anchor, ip, htbl, accEnc =>
    if h : ip < limit then
      let hIdx := lz4Hash4 (arrReadU32 arr ip)
      let ref := htbl[hIdx]?.getD 0
      let htbl' := htbl.set! hIdx ip
      if ref < ip && ip - ref < 65536 && arrReadU32 arr ref == arrReadU32 arr ip then
        let off := ip - ref
        let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
        let lits := (arr.toList.drop anchor).take (ip - anchor)
        let seq := lz4EncodeSeq lits (some (off, ml))
        let nextIp := ip + ml
        lz4EncodeLoop arr limit nextIp nextIp htbl' (accEnc ++ seq)
      else
        lz4EncodeLoop arr limit anchor (ip + 1) htbl' accEnc
    else
      let rem := arr.toList.drop anchor
      accEnc ++ lz4EncodeSeq rem none
termination_by _ ip _ _ => limit - ip

/-- Pure constructive hash-table LZ4 block compressor (`List UInt8 → List UInt8`). -/
def lz4Encode (src : List UInt8) : List UInt8 :=
  let n := src.length
  if n < 13 then
    lz4EncodeSeq src none
  else
    let arr := src.toArray
    let limit := n - 5
    let h0 := (Array.replicate 4096 0).set! (lz4Hash4 (arrReadU32 arr 0)) 0
    lz4EncodeLoop arr limit 0 1 h0 []

/-! ## 3. RFC 3629 UTF-8 & Bjoern Hoehrmann Byte-Class DFA -/

/-- Valid Unicode scalar value per RFC 3629 §3 (`0x0000..0xD7FF` or `0xE000..0x10FFFF`). -/
def isUnicodeScalar (cp : Nat) : Bool :=
  decide (cp ≤ 0x10FFFF) && !(decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF))

/-- Canonical shortest-form RFC 3629 §3 UTF-8 encoder for a Unicode scalar value `cp`. -/
def utf8EncodeScalar (cp : Nat) : List UInt8 :=
  if cp ≤ 0x7F then
    [UInt8.ofNat cp]
  else if cp ≤ 0x7FF then
    [UInt8.ofNat (0xC0 + cp / 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else if cp ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

/-- Generative RFC 3629 UTF-8 validity predicate. -/
def Utf8Valid (bs : List UInt8) : Prop :=
  ∃ cps : List Nat,
    (∀ cp ∈ cps, isUnicodeScalar cp = true) ∧
    cps.flatMap utf8EncodeScalar = bs

/-- Continuation byte predicate `0x80..0xBF` (`(b & 0xC0) == 0x80`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  (b &&& 0xC0) == 0x80

/-- Computable RFC 3629 §4 / Unicode Standard Table 3-7 UTF-8 validator. -/
def validUtf8 : List UInt8 → Bool
  | [] => true
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      validUtf8 rest
    else if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then
      match rest with
      | b1 :: rest' => isUtf8Cont b1 && validUtf8 rest'
      | _ => false
    else if 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF then
      match rest with
      | b1 :: b2 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 &&
          !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
          !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) &&
          validUtf8 rest'
      | _ => false
    else if 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
          !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
          !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) &&
          validUtf8 rest'
      | _ => false
    else
      false

/-- 12-class Hoehrmann-style UTF-8 byte classifier (`0..11`). -/
def utf8ByteClass (b : UInt8) : Nat :=
  let n := b.toNat
  if n < 0x80 then 0
  else if n < 0x90 then 1
  else if n < 0xA0 then 2
  else if n < 0xC0 then 3
  else if n < 0xC2 then 11
  else if n < 0xE0 then 4
  else if n == 0xE0 then 5
  else if n == 0xED then 7
  else if n < 0xF0 then 6
  else if n == 0xF0 then 8
  else if n < 0xF4 then 9
  else if n == 0xF4 then 10
  else 11

/-- 9-state (`0 = accept`, `1 = error`, `2..8 = pending`) Hoehrmann-style DFA transition. -/
def utf8DfaStep (state cls : Nat) : Nat :=
  match state with
  | 0 =>
    match cls with
    | 0 => 0
    | 4 => 2
    | 5 => 4
    | 6 => 3
    | 7 => 5
    | 8 => 6
    | 9 => 7
    | 10 => 8
    | _ => 1
  | 2 => if cls == 1 || cls == 2 || cls == 3 then 0 else 1
  | 3 => if cls == 1 || cls == 2 || cls == 3 then 2 else 1
  | 4 => if cls == 3 then 2 else 1
  | 5 => if cls == 1 || cls == 2 then 2 else 1
  | 6 => if cls == 2 || cls == 3 then 3 else 1
  | 7 => if cls == 1 || cls == 2 || cls == 3 then 3 else 1
  | 8 => if cls == 1 then 3 else 1
  | _ => 1

/-- Run the Hoehrmann UTF-8 byte-class DFA from `state` over `bs`. -/
def utf8DfaRun (state : Nat) (bs : List UInt8) : Nat :=
  bs.foldl (fun s b => utf8DfaStep s (utf8ByteClass b)) state

/-- Pure DFA UTF-8 validation specification (`utf8DfaRun 0 bs == 0`). -/
def validUtf8Dfa (bs : List UInt8) : Bool :=
  utf8DfaRun 0 bs == 0

/-- Branchless 64-bit register-packed byte classifier matching `utf8_byte_class` in C0. -/
def c0Utf8ByteClass (b : BitVec 64) : BitVec 64 :=
  let hi := b >>> 4
  let base := (0xB644332100000000#64 >>> (hi <<< 2)) &&& 15#64
  let dC0 := if (b >>> 1) == 96#64 then 7#64 else 0#64
  let dE0 := if b == 224#64 then 1#64 else 0#64
  let dED := if b == 237#64 then 1#64 else 0#64
  let dF0 := if b == 240#64 then 3#64 else 0#64
  let dF1 := if (b - 241#64).ult 3#64 then 2#64 else 0#64
  let dF4 := if b == 244#64 then 1#64 else 0#64
  base + dC0 - dE0 + dED - dF0 - dF1 - dF4

/-- Branchless 64-bit register-packed DFA step matching `utf8_dfa_step` in C0. -/
def c0Utf8DfaStep (state cls : BitVec 64) : BitVec 64 :=
  let s0Next := (0x187653421110#64 >>> (cls <<< 2)) &&& 15#64
  let isc : BitVec 64 := if (cls - 1#64).ult 3#64 then 1#64 else 0#64
  let cmask := ((1#64 <<< (cls &&& 3#64)) >>> 1) * isc
  let allowBits : BitVec 64 := 0x01F9CFC0#64
  let ok : BitVec 64 := if ((allowBits >>> (state * 3#64)) &&& cmask) != 0#64 then 1#64 else 0#64
  let validNext := (0x333222010#64 >>> (state <<< 2)) &&& 3#64
  let non0Next := 1#64 ^^^ (ok * (validNext ^^^ 1#64))
  let is0 : BitVec 64 := if state == 0#64 then 1#64 else 0#64
  (is0 * s0Next) + ((1#64 - is0) * non0Next)

end

public section

/-! ## 4. CRC32C Algebraic Equivalence Proofs (`<= std3`) -/

private theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

private theorem bv32_bit1_getLsbD (m : Fin 32) :
    (1#32 : BitVec 32).getLsbD m.val = decide (m.val = 0) := by
  decide +revert

private theorem bv32_and1_ne0_iff (x : BitVec 32) :
    ((x &&& 1#32) != 0#32) = x.getLsbD 0 := by
  by_cases h : x.getLsbD 0
  · have ha : x &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, bv32_bit1_getLsbD ⟨i, hi⟩]
      cases i with
      | zero => rw [h]; rfl
      | succ k => simp
    rw [ha, h]; rfl
  · have hx0 : x.getLsbD 0 = false := Bool.eq_false_iff.mpr h
    have ha : x &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, bv32_bit1_getLsbD ⟨i, hi⟩]
      cases i with
      | zero => rw [hx0]; rfl
      | succ k => simp
    rw [ha, hx0]; rfl

theorem crc32cStep0Bit_eq_and1 (c : BitVec 32) :
    crc32cStep0Bit c = (c >>> 1) ^^^ (if (c &&& 1#32) != 0#32 then crc32cPoly else 0#32) := by
  simp [crc32cStep0Bit, bv32_and1_ne0_iff]

theorem crc32cStep0Bit_xor (x y : BitVec 32) :
    crc32cStep0Bit (x ^^^ y) = crc32cStep0Bit x ^^^ crc32cStep0Bit y := by
  dsimp only [crc32cStep0Bit]
  rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;>
    simp only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
  · rw [BitVec.xor_assoc]
  · rw [BitVec.xor_assoc, BitVec.xor_comm (y >>> 1) crc32cPoly, ← BitVec.xor_assoc]
  · rw [BitVec.xor_assoc, ← BitVec.xor_assoc crc32cPoly _,
      BitVec.xor_comm crc32cPoly (y >>> 1), BitVec.xor_assoc (y >>> 1),
      BitVec.xor_self, BitVec.xor_zero]

theorem crc32cStep0N_xor :
    ∀ (k : Nat) (x y : BitVec 32),
      crc32cStep0N k (x ^^^ y) = crc32cStep0N k x ^^^ crc32cStep0N k y
  | 0, _, _ => rfl
  | k + 1, x, y => by
    simp only [crc32cStep0N, crc32cStep0Bit_xor]
    exact crc32cStep0N_xor k _ _

theorem crc32cStep0_xor (x y : BitVec 32) :
    crc32cStep0 (x ^^^ y) = crc32cStep0 x ^^^ crc32cStep0 y :=
  crc32cStep0N_xor 8 x y

theorem crc32cStep0N_add :
    ∀ (a b : Nat) (x : BitVec 32), crc32cStep0N (a + b) x = crc32cStep0N a (crc32cStep0N b x)
  | _, 0, x => rfl
  | a, b + 1, x => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [crc32cStep0N]
    exact crc32cStep0N_add a b (crc32cStep0Bit x)

private theorem crc32cStep0N_zero : ∀ k : Nat, crc32cStep0N k 0#32 = 0#32
  | 0 => rfl
  | k + 1 => by simp [crc32cStep0N, crc32cStep0Bit, crc32cStep0N_zero k]

private theorem crc32cStep0Bit_comm_N : ∀ (k : Nat) (x : BitVec 32),
    crc32cStep0Bit (crc32cStep0N k x) = crc32cStep0N (k + 1) x
  | 0, x => rfl
  | k + 1, x => by
    simp only [crc32cStep0N]
    exact crc32cStep0Bit_comm_N k (crc32cStep0Bit x)

private theorem bv32_shr1_shl1_of_lt {z : BitVec 32} (hz : z.toNat < 2 ^ 31) :
    (z <<< 1) >>> 1 = z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 by decide, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem crc32cStep0Bit_shl1 {z : BitVec 32} (hz : z.toNat < 2 ^ 31) :
    crc32cStep0Bit (z <<< 1) = z := by
  dsimp only [crc32cStep0Bit]
  have hlsb : (z <<< 1).getLsbD 0 = false := by
    simp
  rw [hlsb]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
  exact bv32_shr1_shl1_of_lt hz

theorem crc32cStep0N_shl :
    ∀ (k : Nat) (z : BitVec 32), k ≤ 31 → z.toNat < 2 ^ (32 - k) →
      crc32cStep0N k (z <<< k) = z
  | 0, z, _, _ => by simp [crc32cStep0N]
  | k + 1, z, hk, hz => by
    have hpow : 2 ^ (32 - (k + 1)) * 2 = 2 ^ (32 - k) := by
      rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ]
    have hshl_lt : (z <<< k).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hmul : z.toNat * 2 ^ k < 2 ^ (32 - (k + 1)) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hz (Nat.pow_pos (by decide))
      have hp : 2 ^ (32 - (k + 1)) * 2 ^ k = 2 ^ 31 := by
        rw [← Nat.pow_add, show 32 - (k + 1) + k = 31 by omega]
      rw [hp] at hmul
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hmul
    have hshl_eq : z <<< (k + 1) = (z <<< k) <<< 1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hik : k + 1 ≤ i
        · have hn1 : ¬ (i < 1) := by omega
          have hn2 : ¬ (i < k + 1) := by omega
          have his : i - 1 < 32 := by omega
          have hnk1 : ¬ (i - 1 < k) := by omega
          have hsub : i - 1 - k = i - (k + 1) := by omega
          simp [hn1, hn2, his, hnk1, hsub]
        · have hn1 : ¬ (i < 1) := by omega
          have hlt2 : i < k + 1 := by omega
          have his : i - 1 < 32 := by omega
          have hlt3 : i - 1 < k := by omega
          simp [hn1, hlt2, his, hlt3]
    simp only [crc32cStep0N, hshl_eq, crc32cStep0Bit_shl1 hshl_lt]
    exact crc32cStep0N_shl k z (by omega) (by omega)

private theorem crc32cStepBit_eq_step0Bit (c : BitVec 32) (bit : Bool) :
    crc32cStepBit c bit = crc32cStep0Bit (c ^^^ (if bit then 1#32 else 0#32)) := by
  dsimp only [crc32cStepBit, crc32cStep0Bit]
  cases bit <;> simp [BitVec.ushiftRight_xor_distrib]

private def lowBits32 (b : BitVec 8) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => lowBits32 b k ^^^ (if b.getLsbD k then 1#32 <<< k else 0#32)

private theorem lowBits32_getLsbD (b : BitVec 8) (i : Nat) (hi : i < 32) :
    ∀ k ≤ 8, (lowBits32 b k).getLsbD i = (decide (i < k) && b.getLsbD i)
  | 0, _ => by simp [lowBits32]
  | k + 1, hk => by
    rw [lowBits32, BitVec.getLsbD_xor, lowBits32_getLsbD b i hi k (by omega)]
    by_cases hik : i = k
    · subst hik
      cases b.getLsbD i
      · simp
      · simp [hi]
    · by_cases hilt : i < k
      · cases b.getLsbD k <;>
          simp [hilt, show i < k + 1 by omega]
      · cases b.getLsbD k <;>
          simp [hilt, show ¬ (i < k + 1) by omega, show i - k ≠ 0 by omega]

private theorem lowBits32_succ (b : BitVec 8) (k : Nat) :
    lowBits32 b (k + 1) = lowBits32 b k ^^^ (if b.getLsbD k then 1#32 <<< k else 0#32) :=
  rfl

private theorem pow2_32_sub_gt1 (k : Fin 8) : (1 : Nat) < 2 ^ (32 - k.val) := by
  decide +revert

private theorem crc32cByteBitsAux_eq (b : UInt8) :
    ∀ k ≤ 8, ∀ c : BitVec 32,
      crc32cByteBitsAux b k c = crc32cStep0N k (c ^^^ lowBits32 b.toBitVec k)
  | 0, _, c => by simp [crc32cByteBitsAux, crc32cStep0N, lowBits32]
  | k + 1, hk, c => by
    have ih := crc32cByteBitsAux_eq b k (by omega) c
    simp only [crc32cByteBitsAux, ih, crc32cStepBit_eq_step0Bit]
    have hlt1 : (1 : Nat) < 2 ^ (32 - k) := pow2_32_sub_gt1 ⟨k, by omega⟩
    have hbit : (if b.toBitVec.getLsbD k then (1#32 : BitVec 32) else 0#32) =
        crc32cStep0N k (if b.toBitVec.getLsbD k then 1#32 <<< k else 0#32) := by
      cases b.toBitVec.getLsbD k
      · simp [crc32cStep0N_zero]
      · exact (crc32cStep0N_shl k 1#32 (by omega) (by simpa using hlt1)).symm
    rw [hbit, ← crc32cStep0N_xor, BitVec.xor_assoc, ← lowBits32_succ b.toBitVec k]
    rw [crc32cStep0Bit_comm_N]

private theorem lowBits32_8 (b : UInt8) : lowBits32 b.toBitVec 8 = b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowBits32_getLsbD b.toBitVec i hi 8 (Nat.le_refl 8), BitVec.getLsbD_setWidth]
  by_cases hi8 : i < 8
  · simp [hi, hi8]
  · have hge : b.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, hi8, hge]

/-- Bitwise 1-byte CRC32C equals applying linear `crc32cStep0` to `crc ^^^ b`. -/
theorem crc32cByteBits_eq_step0 (crc : BitVec 32) (b : UInt8) :
    crc32cByteBits crc b = crc32cStep0 (crc ^^^ b.toBitVec.setWidth 32) := by
  dsimp only [crc32cByteBits, crc32cStep0]
  rw [crc32cByteBitsAux_eq b 8 (Nat.le_refl 8) crc, lowBits32_8]

private theorem bv32_maskFF_getLsbD (i : Fin 32) :
    (0xFF#32 : BitVec 32).getLsbD i.val = decide (i.val < 8) := by
  decide +revert

private theorem bv32_split_low8 (x : BitVec 32) :
    x = (x &&& 0xFF#32) ^^^ ((x >>> 8) <<< 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, bv32_maskFF_getLsbD ⟨i, hi⟩]
  by_cases hi8 : i < 8
  · simp [hi8]
  · have ha : 8 + (i - 8) = i := by omega
    simp [hi8, ha]

private theorem bv32_shr8_lt (x : BitVec 32) : (x >>> 8).toNat < 2 ^ 24 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

private theorem bv32_andFF_lt (x : BitVec 32) : (x &&& 0xFF#32).toNat < 256 := by
  rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 255 by decide]
  have := Nat.and_le_right (n := x.toNat) (m := 255)
  omega

/-- Single-table identity for `crc32cStep0`: `crc32cStep0 x = (x >>> 8) ^^^ T_0[x & 0xFF]`. -/
theorem crc32cStep0_eq_table0 (x : BitVec 32) :
    crc32cStep0 x = (x >>> 8) ^^^ crc32cTable 0 (x &&& 0xFF#32).toNat := by
  conv => lhs; rw [bv32_split_low8 x]
  rw [crc32cStep0_xor]
  simp only [crc32cStep0]
  rw [crc32cStep0N_shl 8 (x >>> 8) (by decide) (bv32_shr8_lt x)]
  have hmod : (x &&& 0xFF#32).toNat % 256 = (x &&& 0xFF#32).toNat :=
    Nat.mod_eq_of_lt (bv32_andFF_lt x)
  simp only [crc32cTable, hmod, BitVec.ofNat_toNat, BitVec.setWidth_eq, crc32cStep0]
  rw [BitVec.xor_comm]

theorem crc32cTable_succ_eq_step0 (k i : Nat) :
    crc32cTable (k + 1) i = crc32cStep0 (crc32cTable k i) := by
  rw [crc32cTable, ← crc32cStep0_eq_table0]

theorem crc32cTable_eq_iter :
    ∀ k i : Nat, crc32cTable k i = crc32cStep0N (8 * (k + 1)) (BitVec.ofNat 32 (i % 256))
  | 0, i => by simp [crc32cTable, crc32cStep0]
  | k + 1, i => by
    rw [crc32cTable_succ_eq_step0, crc32cTable_eq_iter k i, crc32cStep0, ← crc32cStep0N_add,
      show 8 + 8 * (k + 1) = 8 * (k + 1 + 1) by omega]

private theorem crc32cStepByte_eq_table0 (crc : BitVec 32) (b : UInt8) :
    crc32cByteBits crc b =
      (crc >>> 8) ^^^ crc32cTable 0 ((crc ^^^ b.toBitVec.setWidth 32) &&& 0xFF#32).toNat := by
  rw [crc32cByteBits_eq_step0, crc32cStep0_eq_table0, BitVec.ushiftRight_xor_distrib]
  have hz : b.toBitVec.setWidth 32 >>> 8 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have hb := b.toNat_lt
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hz, BitVec.xor_zero]

private theorem pow2_256_mul_le (k : Fin 25) : 256 * 2 ^ k.val ≤ 2 ^ 32 := by
  decide +revert

private theorem bv32_u8_shl_eq (b : UInt8) (k : Nat) (hk : k ≤ 24) :
    b.toBitVec.setWidth 32 <<< k = BitVec.ofNat 32 (b.toNat * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toNat_lt
  have hpow : 256 * 2 ^ k ≤ 2 ^ 32 := pow2_256_mul_le ⟨k, by omega⟩
  have hlt : b.toNat * 2 ^ k < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide : 0 < 2))) hpow
  have hlt1 : b.toNat < 2 ^ 32 := Nat.lt_trans hb (by decide)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt]

private theorem bv32_decomp_bytes (x : BitVec 32) :
    x = (x &&& 0xFF#32) ^^^
      (((x >>> 8) &&& 0xFF#32) <<< 8) ^^^
      (((x >>> 16) &&& 0xFF#32) <<< 16) ^^^
      ((x >>> 24) <<< 24) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, bv32_maskFF_getLsbD ⟨i, hi⟩]
  by_cases h8 : i < 8
  · simp only [decide_eq_true h8, Bool.and_true, decide_eq_true (show i < 16 by omega),
      decide_eq_true (show i < 24 by omega), Bool.not_true, Bool.false_and,
      Bool.bne_false]
  · by_cases h16 : i < 16
    · have hs8 : i - 8 < 32 := by omega
      have ha8 : 8 + (i - 8) = i := by omega
      rw [bv32_maskFF_getLsbD ⟨i - 8, hs8⟩, ha8]
      simp only [decide_eq_false h8, Bool.and_false, Bool.not_false, Bool.true_and,
        decide_eq_true (show i - 8 < 8 by omega), decide_eq_true h16, Bool.and_true,
        decide_eq_true (show i < 24 by omega), Bool.not_true, Bool.false_and,
        Bool.false_bne, Bool.bne_false]
    · by_cases h24 : i < 24
      · have hs8 : i - 8 < 32 := by omega
        have hs16 : i - 16 < 32 := by omega
        have ha16 : 16 + (i - 16) = i := by omega
        rw [bv32_maskFF_getLsbD ⟨i - 8, hs8⟩, bv32_maskFF_getLsbD ⟨i - 16, hs16⟩, ha16]
        simp only [decide_eq_false h8, Bool.and_false,
          decide_eq_false (show ¬ (i - 8 < 8) by omega),
          decide_eq_false h16, Bool.not_false, Bool.true_and,
          decide_eq_true (show i - 16 < 8 by omega), decide_eq_true h24, Bool.and_true,
          Bool.not_true, Bool.false_and, Bool.false_bne, Bool.bne_false]
      · have hs8 : i - 8 < 32 := by omega
        have hs16 : i - 16 < 32 := by omega
        have hs24 : i - 24 < 32 := by omega
        have ha24 : 24 + (i - 24) = i := by omega
        rw [bv32_maskFF_getLsbD ⟨i - 8, hs8⟩, bv32_maskFF_getLsbD ⟨i - 16, hs16⟩, ha24]
        simp only [decide_eq_false h8, decide_eq_false (show ¬ (i - 8 < 8) by omega),
          decide_eq_false h16, decide_eq_false (show ¬ (i - 16 < 8) by omega),
          decide_eq_false h24, Bool.and_false, Bool.not_false, Bool.true_and,
          Bool.false_bne, Bool.bne_false]

private theorem bv32_pack4Bytes_xor (b0 b1 b2 b3 : UInt8) :
    BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) =
      b0.toBitVec.setWidth 32 ^^^
      (b1.toBitVec.setWidth 32 <<< 8) ^^^
      (b2.toBitVec.setWidth 32 <<< 16) ^^^
      (b3.toBitVec.setWidth 32 <<< 24) := by
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  have hb3 : b3.toNat < 256 := b3.toNat_lt
  have hff : (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  let w := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
  have hw_lt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
    omega
  have hw0 : w &&& 0xFF#32 = b0.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
    simp only [w, BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)]
    omega
  have hw1 : (w >>> 8) &&& 0xFF#32 = b1.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
    simp only [w, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32)]
    omega
  have hw2 : (w >>> 16) &&& 0xFF#32 = b2.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hff, Nat.and_two_pow_sub_one_eq_mod]
    simp only [w, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32)]
    omega
  have hw3 : w >>> 24 = b3.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega : b3.toNat < 2 ^ 32)]
    omega
  change w = _
  rw [bv32_decomp_bytes w, hw0, hw1, hw2, hw3]

private theorem crc32cBitUpdate_four (crc : BitVec 32) (b0 b1 b2 b3 : UInt8) :
    crc32cBitUpdate crc [b0, b1, b2, b3] =
      crc32cStep0N 32 (crc ^^^ BitVec.ofNat 32
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))) := by
  have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have h1 : b1.toBitVec.setWidth 32 = crc32cStep0N 8 (b1.toBitVec.setWidth 32 <<< 8) := by
    rw [crc32cStep0N_shl 8 _ (by decide) (by simp; omega)]
  have h2 : b2.toBitVec.setWidth 32 = crc32cStep0N 16 (b2.toBitVec.setWidth 32 <<< 16) := by
    rw [crc32cStep0N_shl 16 _ (by decide) (by simp; omega)]
  have h3 : b3.toBitVec.setWidth 32 = crc32cStep0N 24 (b3.toBitVec.setWidth 32 <<< 24) := by
    rw [crc32cStep0N_shl 24 _ (by decide) (by simp; omega)]
  simp only [crc32cBitUpdate, List.foldl_cons, List.foldl_nil, crc32cByteBits_eq_step0,
    crc32cStep0]
  rw [h1, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 8, show (8 + 8 : Nat) = 16 by decide]
  rw [h2, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 16, show (8 + 16 : Nat) = 24 by decide]
  rw [h3, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 24, show (8 + 24 : Nat) = 32 by decide]
  rw [bv32_pack4Bytes_xor]
  simp only [BitVec.xor_assoc]

private theorem crc32cStep0N_byte0 (m : Nat) (b : BitVec 32) (hb : b.toNat < 256) :
    crc32cStep0N (8 * (m + 1)) b = crc32cTable m b.toNat := by
  have hb_eq : BitVec.ofNat 32 (b.toNat % 256) = b := by
    rw [Nat.mod_eq_of_lt hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp [crc32cTable_eq_iter, hb_eq]

private theorem crc32cStep0N_byte8 (m : Nat) (hm : 1 ≤ m) (b : BitVec 32) (hb : b.toNat < 256) :
    crc32cStep0N (8 * (m + 1)) (b <<< 8) = crc32cTable (m - 1) b.toNat := by
  have hb_eq : BitVec.ofNat 32 (b.toNat % 256) = b := by
    rw [Nat.mod_eq_of_lt hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases m with
  | zero => omega
  | succ m' =>
    have hsplit : 8 * (m' + 1 + 1) = 8 * (m' + 1) + 8 := by omega
    rw [hsplit, crc32cStep0N_add, crc32cStep0N_shl 8 b (by decide) (by omega)]
    simp [crc32cTable_eq_iter, hb_eq]

private theorem crc32cStep0N_byte16 (m : Nat) (hm : 2 ≤ m) (b : BitVec 32) (hb : b.toNat < 256) :
    crc32cStep0N (8 * (m + 1)) (b <<< 16) = crc32cTable (m - 2) b.toNat := by
  have hb_eq : BitVec.ofNat 32 (b.toNat % 256) = b := by
    rw [Nat.mod_eq_of_lt hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases m with _ | _ | m'
  · omega
  · omega
  · have hsplit : 8 * (m' + 2 + 1) = 8 * (m' + 1) + 16 := by omega
    rw [hsplit, crc32cStep0N_add, crc32cStep0N_shl 16 b (by decide) (by omega)]
    simp [crc32cTable_eq_iter, hb_eq]

private theorem crc32cStep0N_byte24 (m : Nat) (hm : 3 ≤ m) (b : BitVec 32) (hb : b.toNat < 256) :
    crc32cStep0N (8 * (m + 1)) (b <<< 24) = crc32cTable (m - 3) b.toNat := by
  have hb_eq : BitVec.ofNat 32 (b.toNat % 256) = b := by
    rw [Nat.mod_eq_of_lt hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases m with _ | _ | _ | m'
  · omega
  · omega
  · omega
  · have hsplit : 8 * (m' + 3 + 1) = 8 * (m' + 1) + 24 := by omega
    rw [hsplit, crc32cStep0N_add, crc32cStep0N_shl 24 b (by decide) (by omega)]
    simp [crc32cTable_eq_iter, hb_eq]

private theorem crc32cStep0N_bytes4 (m : Nat) (hm : 3 ≤ m) (x : BitVec 32) :
    crc32cStep0N (8 * (m + 1)) x =
      crc32cTable m (x &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 1) ((x >>> 8) &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 2) ((x >>> 16) &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 3) (x >>> 24).toNat := by
  conv => lhs; rw [bv32_decomp_bytes x]
  rw [crc32cStep0N_xor, crc32cStep0N_xor, crc32cStep0N_xor]
  rw [crc32cStep0N_byte0 m _ (bv32_andFF_lt x),
    crc32cStep0N_byte8 m (by omega) _ (bv32_andFF_lt _),
    crc32cStep0N_byte16 m (by omega) _ (bv32_andFF_lt _),
    crc32cStep0N_byte24 m (by omega) (x >>> 24) (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := x.isLt; omega)]

/-- Main 8-byte Slicing-by-8 identity: `crc32cSlice8Step` equals 8 bitwise updates. -/
theorem crc32cSlice8Step_eq_bitUpdate (crc : BitVec 32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let w0 := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
    let w1 := BitVec.ofNat 32 (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))
    crc32cSlice8Step crc w0 w1 = crc32cBitUpdate crc [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [crc32cSlice8Step]
  have h8 : crc32cBitUpdate crc [b0, b1, b2, b3, b4, b5, b6, b7] =
      crc32cBitUpdate (crc32cBitUpdate crc [b0, b1, b2, b3]) [b4, b5, b6, b7] := rfl
  rw [h8, crc32cBitUpdate_four, crc32cBitUpdate_four]
  rw [crc32cStep0N_xor, ← crc32cStep0N_add 32 32]
  have h64 : crc32cStep0N (32 + 32) (crc ^^^ BitVec.ofNat 32
      (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))) =
      crc32cStep0N (8 * (7 + 1)) _ := rfl
  have h32 : crc32cStep0N 32 (BitVec.ofNat 32
      (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))) =
      crc32cStep0N (8 * (3 + 1)) _ := rfl
  rw [h64, h32, crc32cStep0N_bytes4 7 (by decide), crc32cStep0N_bytes4 3 (by decide)]
  simp only [Nat.reduceSub, BitVec.xor_assoc]

/-- Slicing-by-8 equivalence across arbitrary-length byte lists (`<= std3`). -/
theorem crc32cSlice8Update_eq_bitUpdate (crc : BitVec 32) (bs : List UInt8) :
    crc32cSlice8Update crc bs = crc32cBitUpdate crc bs := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    simp only [crc32cSlice8Update]
    rw [crc32cSlice8Step_eq_bitUpdate, crc32cSlice8Update_eq_bitUpdate]
    rfl
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | [_, _, _, _, _, _, _] => rfl
termination_by bs.length

/-! ## 5. LZ4 Block Round-Trip Theorems (`<= std3`) -/

theorem lz4CopyMatch_length (out : List UInt8) (off : Nat) :
    ∀ k : Nat, (lz4CopyMatch out off k).length = out.length + k
  | 0 => rfl
  | k + 1 => by
    simp only [lz4CopyMatch, lz4CopyMatch_length, List.length_append, List.length_singleton]
    omega

theorem lz4CopyMatch_eq_append_of_match (full : List UInt8) (pos off ml : Nat)
    (hoff1 : 1 ≤ off) (hoff2 : off ≤ pos) (hbnd : pos + ml ≤ full.length)
    (hmatch : ∀ k < ml, full.getD (pos - off + k) 0 = full.getD (pos + k) 0) :
    lz4CopyMatch (full.take pos) off ml = full.take (pos + ml) := by
  suffices h : ∀ j ≤ ml, ∀ acc, acc = full.take (pos + j) →
      lz4CopyMatch acc off (ml - j) = full.take (pos + ml) from
    h 0 (Nat.zero_le ml) (full.take pos) (by simp)
  intro j hj acc hacc
  induction hrem : ml - j generalizing j acc with
  | zero =>
    have hjm : j = ml := by omega
    subst hjm; subst hacc; rfl
  | succ k ih =>
    have hjlt : j < ml := by omega
    have haccLen : acc.length = pos + j := by
      rw [hacc, List.length_take_of_le (by omega)]
    have hidx_lt : acc.length - off < acc.length := by omega
    have hbyte : acc.getD (acc.length - off) 0 = full.getD (pos + j) 0 := by
      rw [haccLen, hacc]
      have htk : (full.take (pos + j)).getD (pos + j - off) 0 = full.getD (pos + j - off) 0 := by
        rw [List.getD, List.getD, List.getElem?_take_of_lt (by omega)]
      rw [htk, show pos + j - off = pos - off + j by omega, hmatch j hjlt]
    have hstep : acc ++ [acc.getD (acc.length - off) 0] = full.take (pos + (j + 1)) := by
      rw [hbyte, hacc, show pos + (j + 1) = (pos + j) + 1 by omega, List.take_add_one]
      have hltf : pos + j < full.length := by omega
      rw [List.getElem?_eq_getElem hltf, Option.toList_some]
      simp [List.getD, hltf]
    simp only [lz4CopyMatch]
    exact ih (j + 1) (by omega) _ hstep (by omega)

theorem lz4ReadExtLen_writeExtLen (acc n : Nat) (rest : List UInt8) :
    lz4ReadExtLen acc (lz4WriteExtLen n ++ rest) = some (acc + n, rest) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold lz4WriteExtLen
    by_cases h : n < 255
    · simp only [h, ↓reduceDIte, List.singleton_append, lz4ReadExtLen]
      have hval : (UInt8.ofNat n).toNat = n := by
        rw [u8_ofNat_toNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hne : (UInt8.ofNat n == 255) = false := by
        apply Bool.eq_false_iff.mpr
        intro heq
        have ht := congrArg UInt8.toNat (beq_iff_eq.mp heq)
        rw [hval] at ht
        have : (255 : UInt8).toNat = 255 := rfl
        omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hval]
    · simp only [h, ↓reduceDIte, List.cons_append, lz4ReadExtLen, beq_self_eq_true, ↓reduceIte]
      rw [ih (n - 255) (by omega) (acc + 255), show acc + 255 + (n - 255) = acc + n by omega]

private theorem nat_nibble_or (a b : Nat) (ha : a < 16) (hb : b < 16) :
    (a * 16) ||| b = a * 16 + b := by
  have h : ∀ x y : Fin 16, (x.val * 16) ||| y.val = x.val * 16 + y.val := by decide +revert
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private theorem lz4_ext_lit_step (lits tail : List UInt8) :
    (if (min lits.length 15 == 15) = true then
      lz4ReadExtLen 15
        ((if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++ lits ++ tail)
    else
      some (min lits.length 15,
        (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++ lits ++ tail)) =
    some (lits.length, lits ++ tail) := by
  by_cases h15 : lits.length ≥ 15
  · have hm : min lits.length 15 = 15 := Nat.min_eq_right h15
    simp only [hm, h15, beq_self_eq_true, ↓reduceIte, List.append_assoc,
      lz4ReadExtLen_writeExtLen, show 15 + (lits.length - 15) = lits.length by omega]
  · have hm : min lits.length 15 = lits.length := Nat.min_eq_left (by omega)
    have hne15 : (lits.length == 15) = false := beq_false_of_ne (by omega)
    simp only [hm, h15, hne15, Bool.false_eq_true, ↓reduceIte, List.nil_append]

private theorem lz4_ext_ml_step (ml : Nat) (hml4 : 4 ≤ ml) (rest : List UInt8) :
    (if (min (ml - 4) 15 == 15) = true then
      lz4ReadExtLen (min (ml - 4) 15 + 4)
        ((if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)
    else
      some (min (ml - 4) 15 + 4,
        (if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)) =
    some (ml, rest) := by
  by_cases hm15 : ml - 4 ≥ 15
  · have hmm : min (ml - 4) 15 = 15 := Nat.min_eq_right hm15
    simp only [hmm, hm15, ↓reduceIte, beq_self_eq_true, lz4ReadExtLen_writeExtLen,
      show 15 + 4 + (ml - 4 - 15) = ml by omega]
  · have hmm : min (ml - 4) 15 = ml - 4 := Nat.min_eq_left (by omega)
    have hne : (ml - 4 == 15) = false := beq_false_of_ne (by omega)
    simp only [hmm, hm15, hne, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      show ml - 4 + 4 = ml by omega]

private theorem lz4DecodeLoop_seq (acc lits : List UInt8) (rest : List UInt8) :
    (matchInfo : Option (Nat × Nat)) →
    (hmatch : match matchInfo with
      | none => rest = []
      | some (off, ml) => 1 ≤ off ∧ off ≤ (acc ++ lits).length ∧ off < 65536 ∧ 4 ≤ ml) →
    lz4DecodeLoop acc (lz4EncodeSeq lits matchInfo ++ rest) =
      match matchInfo with
      | none => some (acc ++ lits)
      | some (off, ml) => lz4DecodeLoop (lz4CopyMatch (acc ++ lits) off ml) rest
  | none, hnone => by
    subst hnone
    dsimp only [lz4EncodeSeq]
    have htokNat : (UInt8.ofNat (min lits.length 15 <<< 4)).toNat =
        min lits.length 15 * 16 := by
      rw [u8_ofNat_toNat, Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide,
        Nat.mod_eq_of_lt (by omega)]
    have hlitB : (UInt8.ofNat (min lits.length 15 <<< 4)).toNat >>> 4 = min lits.length 15 := by
      rw [htokNat, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 by decide]; omega
    have hLitVal := lz4_ext_lit_step lits []
    simp only [List.append_nil] at hLitVal
    simp only [List.append_nil, List.cons_append, List.nil_append]
    conv => lhs; unfold lz4DecodeLoop
    dsimp only
    rw [hlitB]
    split
    · rename_i hLitNone
      rw [hLitVal] at hLitNone
      cases hLitNone
    · rename_i litLen r1 hLitSome
      rw [hLitVal] at hLitSome
      injection hLitSome with hPair
      injection hPair with hLenEq hRestEq
      subst hLenEq hRestEq
      have hlen : ¬ (lits.length < lits.length) := by omega
      simp only [hlen, ↓reduceIte]
      split
      · rw [List.take_of_length_le (Nat.le_refl _)]
      · rename_i hdrop
        rw [List.drop_eq_nil_of_le (Nat.le_refl _)] at hdrop
        cases hdrop
      · rename_i hdrop
        rw [List.drop_eq_nil_of_le (Nat.le_refl _)] at hdrop
        cases hdrop
  | some (off, ml), ⟨hoff1, hoff2, hoff65, hml4⟩ => by
    dsimp only [lz4EncodeSeq]
    have htokNat : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat =
        min lits.length 15 * 16 + min (ml - 4) 15 := by
      rw [u8_ofNat_toNat, Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide,
        nat_nibble_or _ _ (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlitB : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat >>> 4 =
        min lits.length 15 := by
      rw [htokNat, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 by decide]; omega
    have hmlB : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat &&& 0xF =
        min (ml - 4) 15 := by
      rw [htokNat, show (0xF : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hoffEq : (UInt8.ofNat (off % 256)).toNat +
        256 * (UInt8.ofNat ((off / 256) % 256)).toNat = off := by
      rw [u8_ofNat_toNat, u8_ofNat_toNat, Nat.mod_mod_of_dvd _ (by decide),
        Nat.mod_eq_of_lt (by omega : off / 256 < 256)]
      omega
    have hoffFail : (off == 0 || off > (acc ++ lits).length) = false := by
      have hne0 : (off == 0) = false := beq_false_of_ne (by omega)
      have hngt : decide (off > (acc ++ lits).length) = false := decide_eq_false (by omega)
      rw [hne0, hngt]
      rfl
    let tail := UInt8.ofNat (off % 256) :: UInt8.ofNat ((off / 256) % 256) ::
      ((if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)
    have hLitVal := lz4_ext_lit_step lits tail
    simp only [List.append_assoc, tail] at hLitVal
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    conv => lhs; unfold lz4DecodeLoop
    dsimp only
    rw [hlitB, hmlB]
    split
    · rename_i hLitNone
      rw [hLitVal] at hLitNone
      cases hLitNone
    · rename_i litLen r1 hLitSome
      rw [hLitVal] at hLitSome
      injection hLitSome with hPair
      injection hPair with hLenEq hRestEq
      subst hLenEq hRestEq
      have hnotlt : ¬ ((lits ++ tail).length < lits.length) := by
        simp only [List.length_append]
        omega
      dsimp only [tail] at hnotlt
      simp only [hnotlt, ↓reduceIte]
      split
      · rename_i hdrop
        rw [List.drop_left] at hdrop
        cases hdrop
      · rename_i hdrop
        rw [List.drop_left] at hdrop
        cases hdrop
      · rename_i o0 o1 r3 hdrop
        rw [List.drop_left] at hdrop
        injection hdrop with hO0 hRestDrop
        injection hRestDrop with hO1 hR3Eq
        subst hO0 hO1 hR3Eq
        rw [List.take_left, hoffEq, hoffFail]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hMlVal := lz4_ext_ml_step ml hml4 rest
        split
        · rename_i hMlNone
          rw [hMlVal] at hMlNone
          cases hMlNone
        · rename_i ml1 r4 hMlSome
          rw [hMlVal] at hMlSome
          injection hMlSome with hMlPair
          injection hMlPair with hMlEq hR4Eq
          subst hMlEq hR4Eq
          rfl

/-- Soundness of `Lz4Encodes`: every valid LZ4 sequence stream decodes back to `acc ++ rem`. -/
theorem lz4DecodeLoop_of_encodes {acc rem enc : List UInt8} (h : Lz4Encodes acc rem enc) :
    lz4DecodeLoop acc enc = some (acc ++ rem) := by
  induction h with
  | final acc rem =>
    simpa using lz4DecodeLoop_seq acc rem [] none rfl
  | @step acc lits matchBytes rem restEnc off ml h1 h2 h65 hml _ hcp _ ih =>
    rw [lz4DecodeLoop_seq acc lits restEnc (some (off, ml)) ⟨h1, h2, h65, hml⟩]
    dsimp only
    rw [hcp, ih]
    simp [List.append_assoc]

theorem lz4Decode_of_encodes {src enc : List UInt8} (h : Lz4Encodes [] src enc) :
    lz4Decode enc = some src := by
  simpa [lz4Decode] using lz4DecodeLoop_of_encodes h

private theorem u8_shl8_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 8).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 8 := by
  decide +revert

private theorem u8_shl16_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 16).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 16 := by
  decide +revert

private theorem u8_shl24_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 24).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 24 := by
  decide +revert

private theorem u8_split_hi_lo (b : UInt8) :
    ∃ hi lo : Fin 16, UInt8.ofNat (16 * hi.val + lo.val) = b := by
  have hb := b.toNat_lt
  refine ⟨⟨b.toNat / 16, by omega⟩, ⟨b.toNat % 16, by omega⟩, ?_⟩
  rw [show 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat by omega, UInt8.ofNat_toNat]

private theorem u8_toUInt32_toBitVec (b : UInt8) :
    b.toUInt32.toBitVec = b.toBitVec.setWidth 32 := rfl

private theorem u32_pack4_toBitVec (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec =
      BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
  rw [bv32_pack4Bytes_xor]
  obtain ⟨hi1, lo1, h1⟩ := u8_split_hi_lo b1
  obtain ⟨hi2, lo2, h2⟩ := u8_split_hi_lo b2
  obtain ⟨hi3, lo3, h3⟩ := u8_split_hi_lo b3
  have hshl1 : (b1.toUInt32 <<< 8).toBitVec = b1.toBitVec.setWidth 32 <<< 8 := by
    rw [← h1]; exact u8_shl8_fin hi1 lo1
  have hshl2 : (b2.toUInt32 <<< 16).toBitVec = b2.toBitVec.setWidth 32 <<< 16 := by
    rw [← h2]; exact u8_shl16_fin hi2 lo2
  have hshl3 : (b3.toUInt32 <<< 24).toBitVec = b3.toBitVec.setWidth 32 <<< 24 := by
    rw [← h3]; exact u8_shl24_fin hi3 lo3
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    u8_toUInt32_toBitVec, hshl1, hshl2, hshl3, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp only [decide_eq_true h8, decide_eq_true (show i < 16 by omega),
      decide_eq_true (show i < 24 by omega), Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.xor_false]
  · have hb0 : b0.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    by_cases h16 : i < 16
    · simp only [hb0, decide_eq_false h8, Bool.not_false, Bool.true_and,
        decide_eq_true h16, decide_eq_true (show i < 24 by omega), Bool.not_true,
        Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_xor, Bool.xor_false,
        show i - 8 < 32 by omega, decide_true]
    · have hb1 : b1.toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      by_cases h24 : i < 24
      · simp only [hb0, hb1, decide_eq_false h8, decide_eq_false h16, Bool.not_false,
          Bool.true_and, decide_eq_true h24, Bool.not_true, Bool.false_and,
          Bool.false_or, Bool.or_false, Bool.false_xor, Bool.xor_false,
          show i - 8 < 32 by omega, show i - 16 < 32 by omega, decide_true]
      · have hb2 : b2.toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp only [hb0, hb1, hb2, decide_eq_false h8, decide_eq_false h16, decide_eq_false h24,
          Bool.not_false, Bool.true_and, Bool.false_or, Bool.or_false,
          Bool.false_xor, Bool.xor_false, show i - 8 < 32 by omega,
          show i - 16 < 32 by omega, show i - 24 < 32 by omega, decide_true]

private theorem arrReadU32_eq {arr : Array UInt8} {a b : Nat}
    (ha : a + 4 ≤ arr.size) (hb : b + 4 ≤ arr.size)
    (heq : arrReadU32 arr a = arrReadU32 arr b) :
    ∀ k < 4, arr[a + k]? = arr[b + k]? := by
  have hget (p : Nat) (hp : p + 4 ≤ arr.size) :
      (arrReadU32 arr p).toNat =
        arr[p].toNat + 256 * (arr[p + 1].toNat +
          256 * (arr[p + 2].toNat + 256 * arr[p + 3].toNat)) := by
    have h0 : arr[p]?.getD 0 = arr[p] := by simp [show p < arr.size by omega]
    have h1 : arr[p + 1]?.getD 0 = arr[p + 1] := by simp [show p + 1 < arr.size by omega]
    have h2 : arr[p + 2]?.getD 0 = arr[p + 2] := by simp [show p + 2 < arr.size by omega]
    have h3 : arr[p + 3]?.getD 0 = arr[p + 3] := by simp [show p + 3 < arr.size by omega]
    dsimp only [arrReadU32]
    rw [h0, h1, h2, h3, UInt32.toNat, u32_pack4_toBitVec, BitVec.toNat_ofNat]
    have ha0 := arr[p].toNat_lt; have ha1 := arr[p + 1].toNat_lt
    have ha2 := arr[p + 2].toNat_lt; have ha3 := arr[p + 3].toNat_lt
    exact Nat.mod_eq_of_lt (by omega)
  have hnat : (arrReadU32 arr a).toNat = (arrReadU32 arr b).toNat := congrArg UInt32.toNat heq
  rw [hget a ha, hget b hb] at hnat
  have ha0 := arr[a].toNat_lt; have ha1 := arr[a + 1].toNat_lt
  have ha2 := arr[a + 2].toNat_lt; have ha3 := arr[a + 3].toNat_lt
  have hb0 := arr[b].toNat_lt; have hb1 := arr[b + 1].toNat_lt
  have hb2 := arr[b + 2].toNat_lt; have hb3 := arr[b + 3].toNat_lt
  have he0 : arr[a] = arr[b] := UInt8.toNat_inj.mp (by omega)
  have he1 : arr[a + 1] = arr[b + 1] := UInt8.toNat_inj.mp (by omega)
  have he2 : arr[a + 2] = arr[b + 2] := UInt8.toNat_inj.mp (by omega)
  have he3 : arr[a + 3] = arr[b + 3] := UInt8.toNat_inj.mp (by omega)
  intro k hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
  · simp [show a < arr.size by omega, show b < arr.size by omega, he0]
  · simp [show a + 1 < arr.size by omega, show b + 1 < arr.size by omega, he1]
  · simp [show a + 2 < arr.size by omega, show b + 2 < arr.size by omega, he2]
  · simp [show a + 3 < arr.size by omega, show b + 3 < arr.size by omega, he3]

theorem lz4ExtendMatch_ge (arr : Array UInt8) (limit ref ip m : Nat) :
    m ≤ lz4ExtendMatch arr limit ref ip m := by
  unfold lz4ExtendMatch
  split
  · split
    · have ih := lz4ExtendMatch_ge arr limit ref ip (m + 1)
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by limit - (ip + m)

theorem lz4ExtendMatch_le (arr : Array UInt8) (limit ref ip m : Nat) (h : ip + m ≤ limit) :
    ip + lz4ExtendMatch arr limit ref ip m ≤ limit := by
  unfold lz4ExtendMatch
  split
  · split
    · exact lz4ExtendMatch_le arr limit ref ip (m + 1) (by omega)
    · omega
  · omega
termination_by limit - (ip + m)

theorem lz4ExtendMatch_match (arr : Array UInt8) (limit ref ip m k : Nat)
    (hkm : m ≤ k) (hk : k < lz4ExtendMatch arr limit ref ip m) :
    arr[ref + k]? = arr[ip + k]? := by
  unfold lz4ExtendMatch at hk
  split at hk
  · split at hk
    · rename_i _ heq
      by_cases hmk : k = m
      · subst hmk; exact beq_iff_eq.mp heq
      · exact lz4ExtendMatch_match arr limit ref ip (m + 1) k (by omega) hk
    · omega
  · omega
termination_by limit - (ip + m)

private theorem lz4EncodeLoop_append (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (acc : List UInt8) :
    lz4EncodeLoop arr limit anchor ip htbl acc =
      acc ++ lz4EncodeLoop arr limit anchor ip htbl [] := by
  unfold lz4EncodeLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hcond
      conv => rhs; simp only [hlt, hcond, ↓reduceDIte, ↓reduceIte, List.nil_append]
      rw [lz4EncodeLoop_append arr limit (ip + max 4 (lz4ExtendMatch arr limit
        (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
        (ip + max 4 (lz4ExtendMatch arr limit
        (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
        (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (acc ++ _),
        lz4EncodeLoop_append arr limit (ip + max 4 (lz4ExtendMatch arr limit
        (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
        (ip + max 4 (lz4ExtendMatch arr limit
        (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
        (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip)
        (lz4EncodeSeq ((arr.toList.drop anchor).take (ip - anchor)) _),
        List.append_assoc]
    · exact lz4EncodeLoop_append arr limit anchor (ip + 1) _ acc
  · rfl
termination_by limit - ip

theorem lz4EncodeLoop_encodes (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (ha : anchor ≤ ip) (hip : ip ≤ arr.size) (hlim : limit + 4 ≤ arr.size) :
    Lz4Encodes (arr.toList.take anchor) (arr.toList.drop anchor)
      (lz4EncodeLoop arr limit anchor ip htbl []) := by
  unfold lz4EncodeLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hcond
      let ref := htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0
      have href : ref < ip := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.1
      have h65 : ip - ref < 65536 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.2
      have hu32 : arrReadU32 arr ref = arrReadU32 arr ip := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      have hge4 : 4 ≤ lz4ExtendMatch arr limit ref ip 4 :=
        lz4ExtendMatch_ge arr limit ref ip 4
      let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
      have hml_eq : ml = lz4ExtendMatch arr limit ref ip 4 := Nat.max_eq_right hge4
      have hip4 : ip + 4 ≤ arr.size := by omega
      have href4 : ref + 4 ≤ arr.size := by omega
      have hipMl : ip + ml ≤ arr.size := by
        rw [hml_eq]
        by_cases hip4lim : ip + 4 ≤ limit
        · have := lz4ExtendMatch_le arr limit ref ip 4 hip4lim
          omega
        · have hex : lz4ExtendMatch arr limit ref ip 4 = 4 := by
            unfold lz4ExtendMatch
            have : ¬ (ip + 4 < limit) := by omega
            simp [this]
          rw [hex]; omega
      let lits := (arr.toList.drop anchor).take (ip - anchor)
      let matchBytes := (arr.toList.drop ip).take ml
      let rem := arr.toList.drop (ip + ml)
      have hl1 : arr.toList.take anchor ++ lits = arr.toList.take ip := by
        dsimp only [lits]
        rw [← List.take_append_drop anchor (arr.toList.take ip)]
        congr 1
        · rw [List.take_take, Nat.min_eq_left ha]
        · rw [List.drop_take]
      have hl2 : arr.toList.take anchor ++ lits ++ matchBytes = arr.toList.take (ip + ml) := by
        rw [hl1]
        dsimp only [matchBytes]
        rw [← List.take_append_drop ip (arr.toList.take (ip + ml))]
        congr 1
        · rw [List.take_take, Nat.min_eq_left (by omega)]
        · rw [List.drop_take]
          congr 1
          omega
      have hl3 : lits ++ matchBytes ++ rem = arr.toList.drop anchor := by
        have hlen1 : arr.toList.take anchor ++ (lits ++ matchBytes ++ rem) = arr.toList := by
          rw [← List.append_assoc, ← List.append_assoc, hl2]
          exact List.take_append_drop (ip + ml) arr.toList
        have hlen2 : arr.toList.take anchor ++ arr.toList.drop anchor = arr.toList :=
          List.take_append_drop anchor arr.toList
        exact List.append_cancel_left (hlen1.trans hlen2.symm)
      have hoff1 : 1 ≤ ip - ref := by omega
      have hoff2 : ip - ref ≤ (arr.toList.take anchor ++ lits).length := by
        rw [hl1, List.length_take_of_le (by simp; omega)]
        omega
      have hmbLen : matchBytes.length = ml := by
        dsimp only [matchBytes]
        rw [List.length_take_of_le (by simp [List.length_drop]; omega)]
      have hmatchBytes : ∀ k < ml,
          arr.toList.getD (ip - (ip - ref) + k) 0 = arr.toList.getD (ip + k) 0 := by
        intro k hk
        rw [show ip - (ip - ref) + k = ref + k by omega]
        have heqOpt : arr[ref + k]? = arr[ip + k]? := by
          by_cases hk4 : k < 4
          · exact arrReadU32_eq href4 hip4 hu32 k hk4
          · rw [hml_eq] at hk
            exact lz4ExtendMatch_match arr limit ref ip 4 k (by omega) hk
        have hg1 : arr.toList.getD (ref + k) 0 = arr[ref + k]?.getD 0 := by
          simp [List.getD]
        have hg2 : arr.toList.getD (ip + k) 0 = arr[ip + k]?.getD 0 := by
          simp [List.getD]
        rw [hg1, hg2, heqOpt]
      have hcp : lz4CopyMatch (arr.toList.take anchor ++ lits) (ip - ref) ml =
          arr.toList.take anchor ++ lits ++ matchBytes := by
        conv => lhs; rw [hl1]
        conv => rhs; rw [hl2]
        exact lz4CopyMatch_eq_append_of_match arr.toList ip (ip - ref) ml hoff1
          (by omega) (by simp; omega) hmatchBytes
      have hih := lz4EncodeLoop_encodes arr limit (ip + ml) (ip + ml)
        (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (Nat.le_refl _) hipMl hlim
      rw [← hl2] at hih
      rw [lz4EncodeLoop_append, List.nil_append]
      conv => arg 2; rw [← hl3]
      exact Lz4Encodes.step hoff1 hoff2 h65 (by omega) hmbLen hcp hih
    · exact lz4EncodeLoop_encodes arr limit anchor (ip + 1) _ (by omega) (by omega) hlim
  · simpa using Lz4Encodes.final (arr.toList.take anchor) (arr.toList.drop anchor)
termination_by limit - ip

/-- Constructive LZ4 encode soundness witness. -/
theorem lz4Encode_encodes (src : List UInt8) : Lz4Encodes [] src (lz4Encode src) := by
  dsimp only [lz4Encode]
  split
  · simpa using Lz4Encodes.final [] src
  · rename_i hn
    have hloop := lz4EncodeLoop_encodes src.toArray (src.length - 5) 0 1
      ((Array.replicate 4096 0).set! (lz4Hash4 (arrReadU32 src.toArray 0)) 0)
      (by decide) (by simp; omega) (by simp; omega)
    simpa using hloop

/-- End-to-end pure LZ4 block format round-trip theorem (`<= std3`). -/
theorem lz4Decode_lz4Encode (src : List UInt8) : lz4Decode (lz4Encode src) = some src :=
  lz4Decode_of_encodes (lz4Encode_encodes src)

theorem lz4WriteExtLen_len (n : Nat) :
    (lz4WriteExtLen n).length = n / 255 + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold lz4WriteExtLen
    by_cases h : n < 255
    · simp [h, Nat.div_eq_of_lt h]
    · simp only [h, ↓reduceDIte, List.length_cons, ih (n - 255) (by omega)]
      have hdiv : n / 255 = (n - 255) / 255 + 1 := by
        have hpos : 0 < 255 := by decide
        conv => lhs; rw [show n = (n - 255) + 1 * 255 by omega, Nat.add_mul_div_right _ _ hpos]
      omega

theorem lz4EncodeSeq_final_len (lits : List UInt8) :
    (lz4EncodeSeq lits none).length ≤ lits.length + lits.length / 255 + 2 := by
  dsimp only [lz4EncodeSeq]
  simp only [List.length_append, List.length_singleton]
  split
  · rename_i h15
    rw [lz4WriteExtLen_len]
    have hd : (lits.length - 15) / 255 ≤ lits.length / 255 :=
      Nat.div_le_div_right (by omega)
    omega
  · simp; omega

theorem lz4EncodeSeq_match_len (lits : List UInt8) (off ml : Nat) (hml : 4 ≤ ml) :
    (lz4EncodeSeq lits (some (off, ml))).length ≤
      lits.length + ml + (lits.length + ml) / 255 := by
  dsimp only [lz4EncodeSeq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hdivSum : lits.length / 255 + ml / 255 ≤ (lits.length + ml) / 255 := by
    have h1 : 255 * (lits.length / 255 + ml / 255) =
        255 * (lits.length / 255) + 255 * (ml / 255) := Nat.mul_add 255 _ _
    have h2 : 255 * (lits.length / 255 + ml / 255) ≤ lits.length + ml := by omega
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [Nat.mul_comm]; exact h2)
  by_cases hl15 : lits.length ≥ 15
  · simp only [hl15, ↓reduceIte, lz4WriteExtLen_len]
    have hdl : (lits.length - 15) / 255 ≤ lits.length / 255 := Nat.div_le_div_right (by omega)
    by_cases hm15 : ml - 4 ≥ 15
    · simp only [hm15, ↓reduceIte, lz4WriteExtLen_len]
      have hdm : (ml - 4 - 15) / 255 ≤ ml / 255 := Nat.div_le_div_right (by omega)
      omega
    · simp only [hm15, ↓reduceIte, List.length_nil]; omega
  · simp only [hl15, ↓reduceIte, List.length_nil]
    by_cases hm15 : ml - 4 ≥ 15
    · simp only [hm15, ↓reduceIte, lz4WriteExtLen_len]
      have hdm : (ml - 4 - 15) / 255 ≤ ml / 255 := Nat.div_le_div_right (by omega)
      omega
    · simp only [hm15, ↓reduceIte, List.length_nil]; omega

private theorem lz4EncodeLoop_len_le (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (ha : anchor ≤ ip) (hip : ip ≤ arr.size) (hlim : limit + 4 ≤ arr.size) :
    (lz4EncodeLoop arr limit anchor ip htbl []).length ≤
      (arr.size - anchor) + (arr.size - anchor) / 255 + 2 := by
  unfold lz4EncodeLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hcond
      let ref := htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0
      have hge4 : 4 ≤ lz4ExtendMatch arr limit ref ip 4 :=
        lz4ExtendMatch_ge arr limit ref ip 4
      let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
      have hml_eq : ml = lz4ExtendMatch arr limit ref ip 4 := Nat.max_eq_right hge4
      have hipMl : ip + ml ≤ arr.size := by
        rw [hml_eq]
        by_cases hip4lim : ip + 4 ≤ limit
        · have := lz4ExtendMatch_le arr limit ref ip 4 hip4lim; omega
        · have hex : lz4ExtendMatch arr limit ref ip 4 = 4 := by
            unfold lz4ExtendMatch
            have : ¬ (ip + 4 < limit) := by omega
            simp [this]
          rw [hex]; omega
      rw [lz4EncodeLoop_append, List.nil_append, List.length_append]
      have hih := lz4EncodeLoop_len_le arr limit (ip + ml) (ip + ml)
        (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (Nat.le_refl _) hipMl hlim
      have hseq := lz4EncodeSeq_match_len ((arr.toList.drop anchor).take (ip - anchor))
        (ip - ref) ml (by omega)
      have hlitsLen : ((arr.toList.drop anchor).take (ip - anchor)).length = ip - anchor := by
        rw [List.length_take_of_le (by simp [List.length_drop]; omega)]
      rw [hlitsLen] at hseq
      have hdivSum : ((ip - anchor) + ml) / 255 + (arr.size - (ip + ml)) / 255 ≤
          (arr.size - anchor) / 255 := by
        have h1 : 255 * (((ip - anchor) + ml) / 255 + (arr.size - (ip + ml)) / 255) =
            255 * (((ip - anchor) + ml) / 255) + 255 * ((arr.size - (ip + ml)) / 255) :=
          Nat.mul_add 255 _ _
        have hmul : 255 * (((ip - anchor) + ml) / 255 + (arr.size - (ip + ml)) / 255) ≤
            arr.size - anchor := by
          rw [h1]
          omega
        exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by rw [Nat.mul_comm]; exact hmul)
      have hcomb :
          (lz4EncodeSeq ((arr.toList.drop anchor).take (ip - anchor))
              (some (ip - ref, ml))).length +
            (lz4EncodeLoop arr limit (ip + ml) (ip + ml)
              (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) []).length ≤
            (arr.size - anchor) + (arr.size - anchor) / 255 + 2 := by
        have hadd := Nat.add_le_add hseq hih
        have hrhs : (ip - anchor + ml + (ip - anchor + ml) / 255) +
            (arr.size - (ip + ml) + (arr.size - (ip + ml)) / 255 + 2) ≤
            (arr.size - anchor) + (arr.size - anchor) / 255 + 2 := by
          omega
        exact Nat.le_trans hadd hrhs
      exact hcomb
    · exact lz4EncodeLoop_len_le arr limit anchor (ip + 1) _ (by omega) (by omega) hlim
  · simp only [List.nil_append]
    have hfin := lz4EncodeSeq_final_len (arr.toList.drop anchor)
    simpa [List.length_drop] using hfin
termination_by limit - ip

/-- Pure compressed-output worst-case size bound (`<= lz4MaxCompressedSize src.length`). -/
theorem lz4Encode_len_le (src : List UInt8) :
    (lz4Encode src).length ≤ lz4MaxCompressedSize src.length := by
  dsimp only [lz4Encode, lz4MaxCompressedSize]
  split
  · have hfin := lz4EncodeSeq_final_len src
    omega
  · rename_i hn
    have hloop := lz4EncodeLoop_len_le src.toArray (src.length - 5) 0 1
      ((Array.replicate 4096 0).set! (lz4Hash4 (arrReadU32 src.toArray 0)) 0)
      (by decide) (by simp; omega) (by simp; omega)
    have hsz : src.toArray.size = src.length := by simp
    rw [hsz, Nat.sub_zero] at hloop
    omega

/-! ## 6. RFC 3629 UTF-8 & Hoehrmann DFA Equivalence Proofs (`<= std3`) -/

private theorem validUtf8_cons (b0 : UInt8) (rest : List UInt8) :
    validUtf8 (b0 :: rest) =
      (if b0.toNat < 0x80 then
        validUtf8 rest
      else if 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF then
        match rest with
        | b1 :: rest' => isUtf8Cont b1 && validUtf8 rest'
        | _ => false
      else if 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF then
        match rest with
        | b1 :: b2 :: rest' =>
          isUtf8Cont b1 && isUtf8Cont b2 &&
            !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
            !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) &&
            validUtf8 rest'
        | _ => false
      else if 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
          isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
            !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
            !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) &&
            validUtf8 rest'
        | _ => false
      else
        false) := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩ <;>
    (conv => lhs; unfold validUtf8) <;> rfl

private theorem isUtf8Cont_of_80 (k : Fin 64) :
    isUtf8Cont (UInt8.ofNat (0x80 + k.val)) = true := by
  decide +revert

private theorem isUtf8Cont_iff_fin (hi lo : Fin 16) :
    isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) =
      decide (0x80 ≤ 16 * hi.val + lo.val ∧ 16 * hi.val + lo.val ≤ 0xBF) := by
  decide +revert

private theorem isUtf8Cont_iff (b : UInt8) :
    isUtf8Cont b = true ↔ 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := isUtf8Cont_iff_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rw [h, hnat] at h1
  rw [h1, decide_eq_true_iff]

private theorem u8_lt80_ofNat (cp : Nat) (h : cp ≤ 0x7F) :
    (UInt8.ofNat cp).toNat < 0x80 := by
  rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem u8_ofNat_eq_of_lt (n : Nat) (b : UInt8) (hn : n < 256) (heq : n = b.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.toNat_inj.mp
  rw [u8_ofNat_toNat, Nat.mod_eq_of_lt hn, heq]

private theorem utf8Encode2_prop (b0 b1 : UInt8)
    (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) :
    isUnicodeScalar ((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)) = true ∧
      utf8EncodeScalar ((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)) = [b0, b1] := by
  let cp := (b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)
  change isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1]
  dsimp only [isUnicodeScalar, utf8EncodeScalar]
  have hlo : 0x80 ≤ cp := by omega
  have hhi : cp ≤ 0x7FF := by omega
  refine ⟨?_, ?_⟩
  · simp [show cp ≤ 0x10FFFF by omega, show ¬ (0xD800 ≤ cp) by omega]
  · simp only [show ¬ (cp ≤ 0x7F) by omega, ↓reduceIte, hhi]
    have e0 : UInt8.ofNat (0xC0 + cp / 64) = b0 := u8_ofNat_eq_of_lt _ b0 (by omega) (by omega)
    have e1 : UInt8.ofNat (0x80 + cp % 64) = b1 := u8_ofNat_eq_of_lt _ b1 (by omega) (by omega)
    rw [e0, e1]

private theorem utf8Encode3_prop (b0 b1 b2 : UInt8)
    (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
    (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)
    (hn0 : ¬ (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0))
    (hned : ¬ (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)) :
    isUnicodeScalar
        ((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)) = true ∧
      utf8EncodeScalar
        ((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)) = [b0, b1, b2] := by
  let cp := (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
  change isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1, b2]
  dsimp only [isUnicodeScalar, utf8EncodeScalar]
  have hlo : 0x800 ≤ cp := by omega
  have hhi : cp ≤ 0xFFFF := by omega
  have hns : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by omega
  refine ⟨?_, ?_⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    by_cases hs : 0xD800 ≤ cp
    · simp [hs, show ¬ (cp ≤ 0xDFFF) by omega]
    · simp [hs]
  · simp only [show ¬ (cp ≤ 0x7F) by omega, show ¬ (cp ≤ 0x7FF) by omega, hhi, ↓reduceIte]
    have e0 : UInt8.ofNat (0xE0 + cp / 4096) = b0 :=
      u8_ofNat_eq_of_lt _ b0 (by omega) (by omega)
    have e1 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b1 :=
      u8_ofNat_eq_of_lt _ b1 (by omega) (by omega)
    have e2 : UInt8.ofNat (0x80 + cp % 64) = b2 :=
      u8_ofNat_eq_of_lt _ b2 (by omega) (by omega)
    rw [e0, e1, e2]

private theorem utf8Encode4_prop (b0 b1 b2 b3 : UInt8)
    (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF)
    (hn0 : ¬ (b0.toNat = 0xF0 ∧ b1.toNat < 0x90))
    (hn4 : ¬ (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)) :
    isUnicodeScalar ((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
        (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)) = true ∧
      utf8EncodeScalar ((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
        (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)) = [b0, b1, b2, b3] := by
  let cp := (b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
    (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
  change isUnicodeScalar cp = true ∧ utf8EncodeScalar cp = [b0, b1, b2, b3]
  dsimp only [isUnicodeScalar, utf8EncodeScalar]
  have hlo : 0x10000 ≤ cp := by omega
  have hhi : cp ≤ 0x10FFFF := by omega
  refine ⟨?_, ?_⟩
  · simp [hhi, show ¬ (cp ≤ 0xDFFF) by omega]
  · simp only [show ¬ (cp ≤ 0x7F) by omega, show ¬ (cp ≤ 0x7FF) by omega,
      show ¬ (cp ≤ 0xFFFF) by omega, ↓reduceIte]
    have e0 : UInt8.ofNat (0xF0 + cp / 262144) = b0 :=
      u8_ofNat_eq_of_lt _ b0 (by omega) (by omega)
    have e1 : UInt8.ofNat (0x80 + (cp / 4096) % 64) = b1 :=
      u8_ofNat_eq_of_lt _ b1 (by omega) (by omega)
    have e2 : UInt8.ofNat (0x80 + (cp / 64) % 64) = b2 :=
      u8_ofNat_eq_of_lt _ b2 (by omega) (by omega)
    have e3 : UInt8.ofNat (0x80 + cp % 64) = b3 :=
      u8_ofNat_eq_of_lt _ b3 (by omega) (by omega)
    rw [e0, e1, e2, e3]

private theorem utf8EncodeScalar_valid (cp : Nat) (h : isUnicodeScalar cp = true)
    (rest : List UInt8) : validUtf8 (utf8EncodeScalar cp ++ rest) = validUtf8 rest := by
  dsimp only [isUnicodeScalar, utf8EncodeScalar] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hle, hsurr⟩
  have hnot_surr : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by
    intro ⟨h1, h2⟩
    simp [h1, h2] at hsurr
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.singleton_append]
    rw [validUtf8_cons]
    simp only [u8_lt80_ofNat cp h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cp ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      have hlo : ¬ ((UInt8.ofNat (0xC0 + cp / 64)).toNat < 0x80) := by
        rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
      have h2b : 0xC2 ≤ (UInt8.ofNat (0xC0 + cp / 64)).toNat ∧
          (UInt8.ofNat (0xC0 + cp / 64)).toNat ≤ 0xDF := by
        rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hc : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
        isUtf8Cont_of_80 ⟨cp % 64, by omega⟩
      rw [validUtf8_cons]
      simp only [hlo, ↓reduceIte, h2b, and_self, hc, Bool.true_and]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : cp ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        have hn1 : ¬ ((UInt8.ofNat (0xE0 + cp / 4096)).toNat < 0x80) := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hn2 : ¬ (0xC2 ≤ (UInt8.ofNat (0xE0 + cp / 4096)).toNat ∧
            (UInt8.ofNat (0xE0 + cp / 4096)).toNat ≤ 0xDF) := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h3b : 0xE0 ≤ (UInt8.ofNat (0xE0 + cp / 4096)).toNat ∧
            (UInt8.ofNat (0xE0 + cp / 4096)).toNat ≤ 0xEF := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hc1 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 64) % 64)) = true :=
          isUtf8Cont_of_80 ⟨(cp / 64) % 64, by omega⟩
        have hc2 : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
          isUtf8Cont_of_80 ⟨cp % 64, by omega⟩
        have hne0 : decide ((UInt8.ofNat (0xE0 + cp / 4096)).toNat = 0xE0 ∧
            (UInt8.ofNat (0x80 + (cp / 64) % 64)).toNat < 0xA0) = false := by
          apply decide_eq_false
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega),
            u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hned : decide ((UInt8.ofNat (0xE0 + cp / 4096)).toNat = 0xED ∧
            0xA0 ≤ (UInt8.ofNat (0x80 + (cp / 64) % 64)).toNat) = false := by
          apply decide_eq_false
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega),
            u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [validUtf8_cons]
        simp only [hn1, ↓reduceIte, hn2, h3b, and_self, hc1, hc2, hne0, hned,
          Bool.not_false, Bool.true_and]
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        have hn1 : ¬ ((UInt8.ofNat (0xF0 + cp / 262144)).toNat < 0x80) := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hn2 : ¬ (0xC2 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat ∧
            (UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xDF) := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hn3 : ¬ (0xE0 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat ∧
            (UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xEF) := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have h4b : 0xF0 ≤ (UInt8.ofNat (0xF0 + cp / 262144)).toNat ∧
            (UInt8.ofNat (0xF0 + cp / 262144)).toNat ≤ 0xF4 := by
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hc1 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 4096) % 64)) = true :=
          isUtf8Cont_of_80 ⟨(cp / 4096) % 64, by omega⟩
        have hc2 : isUtf8Cont (UInt8.ofNat (0x80 + (cp / 64) % 64)) = true :=
          isUtf8Cont_of_80 ⟨(cp / 64) % 64, by omega⟩
        have hc3 : isUtf8Cont (UInt8.ofNat (0x80 + cp % 64)) = true :=
          isUtf8Cont_of_80 ⟨cp % 64, by omega⟩
        have hnf0 : decide ((UInt8.ofNat (0xF0 + cp / 262144)).toNat = 0xF0 ∧
            (UInt8.ofNat (0x80 + (cp / 4096) % 64)).toNat < 0x90) = false := by
          apply decide_eq_false
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega),
            u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          omega
        have hnf4 : decide ((UInt8.ofNat (0xF0 + cp / 262144)).toNat = 0xF4 ∧
            0x90 ≤ (UInt8.ofNat (0x80 + (cp / 4096) % 64)).toNat) = false := by
          apply decide_eq_false
          rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega),
            u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [validUtf8_cons]
        simp only [hn1, ↓reduceIte, hn2, hn3, h4b, and_self, hc1, hc2, hc3, hnf0, hnf4,
          Bool.not_false, Bool.true_and]

private theorem utf8Valid_to_validUtf8 (bs : List UInt8) (h : Utf8Valid bs) :
    validUtf8 bs = true := by
  rcases h with ⟨cps, hcps, rfl⟩
  induction cps with
  | nil => rfl
  | cons cp tl ih =>
    simp only [List.flatMap_cons]
    rw [utf8EncodeScalar_valid cp (hcps cp (by simp)),
      ih (fun c hc => hcps c (by simp [hc]))]

private theorem validUtf8_to_utf8Valid :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → validUtf8 bs = true → Utf8Valid bs
  | _, [], _, _ => ⟨[], by simp, rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, b0 :: rest, hlen, hv => by
    rw [validUtf8_cons] at hv
    by_cases h1 : b0.toNat < 0x80
    · simp only [h1, ↓reduceIte] at hv
      rcases validUtf8_to_utf8Valid n rest (by simp at hlen; omega) hv with ⟨cps, hcps, hflat⟩
      refine ⟨b0.toNat :: cps, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · simp [isUnicodeScalar]; omega
        · exact hcps c hmem
      · simp [List.flatMap_cons, utf8EncodeScalar, show b0.toNat ≤ 0x7F by omega, hflat]
    · simp only [h1, ↓reduceIte] at hv
      by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · simp only [h2, and_self, ↓reduceIte] at hv
        rcases rest with _ | ⟨b1, rest'⟩
        · simp at hv
        · simp only [Bool.and_eq_true] at hv
          rcases hv with ⟨hc1, hv'⟩
          obtain ⟨hb1lo, hb1hi⟩ := (isUtf8Cont_iff b1).mp hc1
          rcases validUtf8_to_utf8Valid n rest' (by simp at hlen; omega) hv' with
            ⟨cps, hcps, hflat⟩
          obtain ⟨hscal, henc⟩ := utf8Encode2_prop b0 b1 h2 ⟨hb1lo, hb1hi⟩
          refine ⟨((b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)) :: cps, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with hceq | hmem
            · rw [hceq]; exact hscal
            · exact hcps c hmem
          · simp [List.flatMap_cons, henc, hflat]
      · simp only [h2, ↓reduceIte] at hv
        by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
        · simp only [h3, and_self, ↓reduceIte] at hv
          rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
          · simp at hv
          · simp at hv
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
            rcases hv with ⟨⟨⟨⟨hc1, hc2⟩, hn0⟩, hned⟩, hv'⟩
            obtain ⟨hb1lo, hb1hi⟩ := (isUtf8Cont_iff b1).mp hc1
            obtain ⟨hb2lo, hb2hi⟩ := (isUtf8Cont_iff b2).mp hc2
            rcases validUtf8_to_utf8Valid n rest' (by simp at hlen; omega) hv' with
              ⟨cps, hcps, hflat⟩
            obtain ⟨hscal, henc⟩ :=
              utf8Encode3_prop b0 b1 b2 h3 ⟨hb1lo, hb1hi⟩ ⟨hb2lo, hb2hi⟩ hn0 hned
            refine ⟨((b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 +
                (b2.toNat - 0x80)) :: cps, ?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with hceq | hmem
              · rw [hceq]; exact hscal
              · exact hcps c hmem
            · simp [List.flatMap_cons, henc, hflat]
        · simp only [h3, ↓reduceIte] at hv
          by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
          · simp only [h4, and_self, ↓reduceIte] at hv
            rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
            · simp at hv
            · simp at hv
            · simp at hv
            · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
              rcases hv with ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hnf0⟩, hnf4⟩, hv'⟩
              obtain ⟨hb1lo, hb1hi⟩ := (isUtf8Cont_iff b1).mp hc1
              obtain ⟨hb2lo, hb2hi⟩ := (isUtf8Cont_iff b2).mp hc2
              obtain ⟨hb3lo, hb3hi⟩ := (isUtf8Cont_iff b3).mp hc3
              rcases validUtf8_to_utf8Valid n rest' (by simp at hlen; omega) hv' with
                ⟨cps, hcps, hflat⟩
              obtain ⟨hscal, henc⟩ := utf8Encode4_prop b0 b1 b2 b3 h4
                ⟨hb1lo, hb1hi⟩ ⟨hb2lo, hb2hi⟩ ⟨hb3lo, hb3hi⟩ hnf0 hnf4
              refine ⟨((b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
                  (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)) :: cps, ?_, ?_⟩
              · intro c hc
                rcases List.mem_cons.mp hc with hceq | hmem
                · rw [hceq]; exact hscal
                · exact hcps c hmem
              · simp [List.flatMap_cons, henc, hflat]
          · simp [h4] at hv

/-- Pure equivalence between Table 3-7 `validUtf8` and generative RFC 3629 `Utf8Valid`. -/
theorem validUtf8_iff_utf8Valid (bs : List UInt8) : validUtf8 bs = true ↔ Utf8Valid bs :=
  ⟨validUtf8_to_utf8Valid bs.length bs (Nat.le_refl _), utf8Valid_to_validUtf8 bs⟩

theorem utf8DfaStep_1_sink (cls : Nat) : utf8DfaStep 1 cls = 1 := rfl

theorem utf8DfaRun_state1 (bs : List UInt8) : utf8DfaRun 1 bs = 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [utf8DfaRun, List.foldl_cons, utf8DfaStep_1_sink]
    exact ih

private theorem utf8ByteClass_lt_fin (hi lo : Fin 16) :
    utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val)) < 12 := by
  decide +revert

theorem utf8ByteClass_lt (b : UInt8) : utf8ByteClass b < 12 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  rw [← h]; exact utf8ByteClass_lt_fin hi lo

private theorem utf8DfaStep_lt_fin (s : Fin 9) (c : Fin 12) :
    utf8DfaStep s.val c.val < 9 := by
  decide +revert

theorem utf8DfaStep_lt {s c : Nat} (hs : s < 9) (hc : c < 12) : utf8DfaStep s c < 9 :=
  utf8DfaStep_lt_fin ⟨s, hs⟩ ⟨c, hc⟩

private theorem utf8DfaStep0_eq_fin (hi lo : Fin 16) :
    utf8DfaStep 0 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if 16 * hi.val + lo.val < 0x80 then 0
      else if 0xC2 ≤ 16 * hi.val + lo.val ∧ 16 * hi.val + lo.val ≤ 0xDF then 2
      else if 16 * hi.val + lo.val = 0xE0 then 4
      else if 16 * hi.val + lo.val = 0xED then 5
      else if 0xE1 ≤ 16 * hi.val + lo.val ∧ 16 * hi.val + lo.val ≤ 0xEF then 3
      else if 16 * hi.val + lo.val = 0xF0 then 6
      else if 16 * hi.val + lo.val = 0xF4 then 8
      else if 0xF1 ≤ 16 * hi.val + lo.val ∧ 16 * hi.val + lo.val ≤ 0xF3 then 7
      else 1 := by
  decide +revert

private theorem utf8DfaStep0_eq (b : UInt8) :
    utf8DfaStep 0 (utf8ByteClass b) =
      if b.toNat < 0x80 then 0
      else if 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF then 2
      else if b.toNat = 0xE0 then 4
      else if b.toNat = 0xED then 5
      else if 0xE1 ≤ b.toNat ∧ b.toNat ≤ 0xEF then 3
      else if b.toNat = 0xF0 then 6
      else if b.toNat = 0xF4 then 8
      else if 0xF1 ≤ b.toNat ∧ b.toNat ≤ 0xF3 then 7
      else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep0_eq_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem utf8DfaStep2_fin (hi lo : Fin 16) :
    utf8DfaStep 2 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 0 else 1 := by
  decide +revert

private theorem utf8DfaStep2_eq (b : UInt8) :
    utf8DfaStep 2 (utf8ByteClass b) = if isUtf8Cont b then 0 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep2_fin hi lo
  rwa [h] at h1

private theorem utf8DfaStep3_fin (hi lo : Fin 16) :
    utf8DfaStep 3 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 2 else 1 := by
  decide +revert

private theorem utf8DfaStep3_eq (b : UInt8) :
    utf8DfaStep 3 (utf8ByteClass b) = if isUtf8Cont b then 2 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep3_fin hi lo
  rwa [h] at h1

private theorem utf8DfaStep4_fin (hi lo : Fin 16) :
    utf8DfaStep 4 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (0xA0 ≤ 16 * hi.val + lo.val) then 2 else 1 := by
  decide +revert

private theorem utf8DfaStep5_fin (hi lo : Fin 16) :
    utf8DfaStep 5 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (16 * hi.val + lo.val < 0xA0) then 2 else 1 := by
  decide +revert

private theorem utf8DfaStep6_fin (hi lo : Fin 16) :
    utf8DfaStep 6 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (0x90 ≤ 16 * hi.val + lo.val) then 3 else 1 := by
  decide +revert

private theorem utf8DfaStep7_fin (hi lo : Fin 16) :
    utf8DfaStep 7 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 3 else 1 := by
  decide +revert

private theorem utf8DfaStep8_fin (hi lo : Fin 16) :
    utf8DfaStep 8 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (16 * hi.val + lo.val < 0x90) then 3 else 1 := by
  decide +revert

private theorem utf8DfaStep4_eq (b : UInt8) :
    utf8DfaStep 4 (utf8ByteClass b) =
      if isUtf8Cont b && decide (0xA0 ≤ b.toNat) then 2 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep4_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem utf8DfaStep5_eq (b : UInt8) :
    utf8DfaStep 5 (utf8ByteClass b) =
      if isUtf8Cont b && decide (b.toNat < 0xA0) then 2 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep5_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem utf8DfaStep6_eq (b : UInt8) :
    utf8DfaStep 6 (utf8ByteClass b) =
      if isUtf8Cont b && decide (0x90 ≤ b.toNat) then 3 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep6_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem utf8DfaStep7_eq (b : UInt8) :
    utf8DfaStep 7 (utf8ByteClass b) = if isUtf8Cont b then 3 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep7_fin hi lo
  rwa [h] at h1

private theorem utf8DfaStep8_eq (b : UInt8) :
    utf8DfaStep 8 (utf8ByteClass b) =
      if isUtf8Cont b && decide (b.toNat < 0x90) then 3 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := utf8DfaStep8_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem utf8DfaRun_2step (b0 b1 : UInt8) (hb0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) :
    utf8DfaStep (utf8DfaStep 0 (utf8ByteClass b0)) (utf8ByteClass b1) =
      if isUtf8Cont b1 &&
        !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
        !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)
      then 2 else 1 := by
  rw [utf8DfaStep0_eq b0]
  by_cases h1 : b0.toNat = 0xE0
  · simp only [h1, show ¬ (0xE0 < 0x80) by decide,
      show ¬ (0xC2 ≤ 0xE0 ∧ 0xE0 ≤ 0xDF) by decide, ↓reduceIte, utf8DfaStep4_eq]
    cases isUtf8Cont b1 <;> by_cases hge : 0xA0 ≤ b1.toNat <;>
      simp [hge, show ¬ (b1.toNat < 0xA0) ↔ 0xA0 ≤ b1.toNat by omega]
  · by_cases h2 : b0.toNat = 0xED
    · simp only [h2, show ¬ (0xED < 0x80) by decide,
        show ¬ (0xC2 ≤ 0xED ∧ 0xED ≤ 0xDF) by decide, show (0xED = 0xE0) = False by decide,
        ↓reduceIte, utf8DfaStep5_eq]
      cases isUtf8Cont b1 <;> by_cases hlt : b1.toNat < 0xA0 <;>
        simp [hlt, show ¬ (0xA0 ≤ b1.toNat) ↔ b1.toNat < 0xA0 by omega]
    · simp [show ¬ (b0.toNat < 0x80) by omega,
        show ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) by omega,
        h1, h2, show 0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF by omega, utf8DfaStep3_eq]

private theorem utf8DfaRun_3step (b0 b1 : UInt8) (hb0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4) :
    utf8DfaStep (utf8DfaStep 0 (utf8ByteClass b0)) (utf8ByteClass b1) =
      if isUtf8Cont b1 &&
        !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
        !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)
      then 3 else 1 := by
  rw [utf8DfaStep0_eq b0]
  by_cases h1 : b0.toNat = 0xF0
  · simp only [h1, show ¬ (0xF0 < 0x80) by decide,
      show ¬ (0xC2 ≤ 0xF0 ∧ 0xF0 ≤ 0xDF) by decide, show (0xF0 = 0xE0) = False by decide,
      show (0xF0 = 0xED) = False by decide, show ¬ (0xE1 ≤ 0xF0 ∧ 0xF0 ≤ 0xEF) by decide,
      ↓reduceIte, utf8DfaStep6_eq]
    cases isUtf8Cont b1 <;> by_cases hge : 0x90 ≤ b1.toNat <;>
      simp [hge, show ¬ (b1.toNat < 0x90) ↔ 0x90 ≤ b1.toNat by omega]
  · by_cases h2 : b0.toNat = 0xF4
    · simp only [h2, show ¬ (0xF4 < 0x80) by decide,
        show ¬ (0xC2 ≤ 0xF4 ∧ 0xF4 ≤ 0xDF) by decide, show (0xF4 = 0xE0) = False by decide,
        show (0xF4 = 0xED) = False by decide, show ¬ (0xE1 ≤ 0xF4 ∧ 0xF4 ≤ 0xEF) by decide,
        show (0xF4 = 0xF0) = False by decide, ↓reduceIte, utf8DfaStep8_eq]
      cases isUtf8Cont b1 <;> by_cases hlt : b1.toNat < 0x90 <;>
        simp [hlt, show ¬ (0x90 ≤ b1.toNat) ↔ b1.toNat < 0x90 by omega]
    · simp [show ¬ (b0.toNat < 0x80) by omega,
        show ¬ (0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF) by omega,
        show ¬ (b0.toNat = 0xE0) by omega, show ¬ (b0.toNat = 0xED) by omega,
        show ¬ (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) by omega,
        h1, h2, show 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 by omega, utf8DfaStep7_eq]

private theorem utf8DfaRun_eq_validUtf8_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → (utf8DfaRun 0 bs == 0) = validUtf8 bs
  | _, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, b0 :: rest, hlen => by
    have hfold1 : ∀ xs : List UInt8,
        List.foldl (fun s b => utf8DfaStep s (utf8ByteClass b)) 1 xs = 1 :=
      utf8DfaRun_state1
    simp only [utf8DfaRun, List.foldl_cons]
    rw [validUtf8_cons]
    by_cases h1 : b0.toNat < 0x80
    · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 0 := by simp [utf8DfaStep0_eq b0, h1]
      rw [hs]
      simp only [h1, ↓reduceIte]
      exact utf8DfaRun_eq_validUtf8_aux n rest (by simp at hlen; omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 2 := by
          simp [utf8DfaStep0_eq b0, h1, h2]
        rw [hs]
        simp only [h2, and_self, ↓reduceIte]
        rcases rest with _ | ⟨b1, rest'⟩
        · simp
        · simp only [List.foldl_cons, utf8DfaStep2_eq b1]
          cases hc : isUtf8Cont b1
          · simp [hfold1 rest']
          · simpa [hc, utf8DfaRun] using
              utf8DfaRun_eq_validUtf8_aux n rest' (by simp at hlen; omega)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF
        · simp only [h3, and_self, ↓reduceIte]
          rcases rest with _ | ⟨b1, _ | ⟨b2, rest'⟩⟩
          · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 4 ∨
                utf8DfaStep 0 (utf8ByteClass b0) = 5 ∨
                utf8DfaStep 0 (utf8ByteClass b0) = 3 := by
              rw [utf8DfaStep0_eq b0]
              by_cases he0 : b0.toNat = 0xE0
              · simp [he0]
              · by_cases hed : b0.toNat = 0xED
                · simp [hed]
                · simp [h1, h2, he0, hed, show 0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF by omega]
            rcases hs with hs | hs | hs <;> simp [hs]
          · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_2step b0 b1 h3]
            split <;> simp
          · simp only [List.foldl_cons, utf8DfaRun_2step b0 b1 h3]
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.true_and, utf8DfaStep2_eq b2]
              cases hc2 : isUtf8Cont b2
              · simp [hfold1 rest']
              · simp only [↓reduceIte, Bool.true_and]
                simpa [utf8DfaRun] using
                  utf8DfaRun_eq_validUtf8_aux n rest' (by simp at hlen; omega)
            · rename_i hcond
              cases hc1 : isUtf8Cont b1 <;>
                cases hn0 : decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) <;>
                cases hed : decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) <;>
                simp_all [utf8DfaStep_1_sink, hfold1 rest']
        · simp only [h3, ↓reduceIte]
          by_cases h4 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4
          · simp only [h4, and_self, ↓reduceIte]
            rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest'⟩⟩⟩
            · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 6 ∨
                  utf8DfaStep 0 (utf8ByteClass b0) = 8 ∨
                  utf8DfaStep 0 (utf8ByteClass b0) = 7 := by
                rw [utf8DfaStep0_eq b0]
                by_cases hf0 : b0.toNat = 0xF0
                · simp [hf0]
                · by_cases hf4 : b0.toNat = 0xF4
                  · simp [hf4]
                  · simp [h1, h2, hf0, hf4, show ¬ (b0.toNat = 0xE0) by omega,
                      show ¬ (b0.toNat = 0xED) by omega,
                      show ¬ (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) by omega,
                      show 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 by omega]
              rcases hs with hs | hs | hs <;> simp [hs]
            · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_3step b0 b1 h4]
              split <;> simp
            · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_3step b0 b1 h4]
              split
              · simp only [utf8DfaStep3_eq b2]; cases isUtf8Cont b2 <;> simp
              · simp [utf8DfaStep_1_sink]
            · simp only [List.foldl_cons, utf8DfaRun_3step b0 b1 h4]
              split
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.true_and, utf8DfaStep3_eq b2]
                cases hc2 : isUtf8Cont b2
                · simp [utf8DfaStep_1_sink, hfold1 rest']
                · simp only [↓reduceIte, utf8DfaStep2_eq b3, Bool.true_and]
                  cases hc3 : isUtf8Cont b3
                  · simp [hfold1 rest']
                  · simp only [↓reduceIte, Bool.true_and]
                    simpa [utf8DfaRun] using
                      utf8DfaRun_eq_validUtf8_aux n rest' (by simp at hlen; omega)
              · rename_i hcond
                cases hc1 : isUtf8Cont b1 <;>
                  cases hf0 : decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) <;>
                  cases hf4 : decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) <;>
                  simp_all [utf8DfaStep_1_sink, hfold1 rest']
          · simp only [h4, ↓reduceIte]
            have hs : utf8DfaStep 0 (utf8ByteClass b0) = 1 := by
              rw [utf8DfaStep0_eq b0]
              simp [h1, h2,
                show ¬ (b0.toNat = 0xE0) by omega, show ¬ (b0.toNat = 0xED) by omega,
                show ¬ (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) by omega,
                show ¬ (b0.toNat = 0xF0) by omega, show ¬ (b0.toNat = 0xF4) by omega,
                show ¬ (0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3) by omega]
            rw [hs, hfold1 rest]
            rfl

/-- Pure equivalence between Hoehrmann UTF-8 DFA and Table 3-7 `validUtf8` (`<= std3`). -/
theorem validUtf8Dfa_eq_validUtf8 (bs : List UInt8) : validUtf8Dfa bs = validUtf8 bs :=
  utf8DfaRun_eq_validUtf8_aux bs.length bs (Nat.le_refl _)

theorem utf8DfaRun_append (s : Nat) (xs ys : List UInt8) :
    utf8DfaRun s (xs ++ ys) = utf8DfaRun (utf8DfaRun s xs) ys := by
  simp [utf8DfaRun, List.foldl_append]

theorem utf8DfaRun_ascii (xs : List UInt8) (h : ∀ b ∈ xs, b.toNat < 0x80) :
    utf8DfaRun 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b tl ih =>
    have hb : b.toNat < 0x80 := h b (by simp)
    have hs : utf8DfaStep 0 (utf8ByteClass b) = 0 := by simp [utf8DfaStep0_eq b, hb]
    simp only [utf8DfaRun, List.foldl_cons, hs]
    exact ih (fun x hx => h x (by simp [hx]))

theorem validUtf8_ascii_prefix (xs ys : List UInt8) (h : ∀ b ∈ xs, b.toNat < 0x80) :
    validUtf8 (xs ++ ys) = validUtf8 ys := by
  rw [← validUtf8Dfa_eq_validUtf8, ← validUtf8Dfa_eq_validUtf8]
  simp only [validUtf8Dfa, utf8DfaRun_append, utf8DfaRun_ascii xs h]

private theorem c0Utf8ByteClass_fin (hi lo : Fin 16) :
    c0Utf8ByteClass (BitVec.ofNat 64 (16 * hi.val + lo.val)) =
      BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) := by
  decide +revert

/-- Equivalence of C0 register-packed `c0Utf8ByteClass` with `utf8ByteClass` (`<= std3`). -/
theorem c0Utf8ByteClass_eq (b : UInt8) :
    c0Utf8ByteClass (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (utf8ByteClass b) := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have h1 := c0Utf8ByteClass_fin hi lo
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h
    rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at ht
    exact ht
  rwa [h, hnat] at h1

private theorem c0Utf8DfaStep_fin (s : Fin 9) (c : Fin 12) :
    c0Utf8DfaStep (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) =
      BitVec.ofNat 64 (utf8DfaStep s.val c.val) := by
  decide +revert

/-- Equivalence of C0 register-packed `c0Utf8DfaStep` with `utf8DfaStep` (`<= std3`). -/
theorem c0Utf8DfaStep_eq {s c : Nat} (hs : s < 9) (hc : c < 12) :
    c0Utf8DfaStep (BitVec.ofNat 64 s) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (utf8DfaStep s c) :=
  c0Utf8DfaStep_fin ⟨s, hs⟩ ⟨c, hc⟩

end

end LeanQbe.T.Examples.Codecs