/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Utf8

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
    (prev >>> 8) ^^^ crc32cStep0 (BitVec.ofNat 32 ((prev &&& 0xFF#32).toNat % 256))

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
    by_cases hb : (b == 255) = true
    · rw [ite_eq_left hb] at h; exact Nat.lt_succ_of_lt (ih h)
    · rw [ite_eq_right hb] at h; cases h; exact Nat.lt_succ_self _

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
                by_cases h15 : (litBase == 15) = true
                · rw [ite_eq_left h15] at hLit; exact Nat.le_of_lt (lz4ReadExtLen_len_le hLit)
                · rw [ite_eq_right h15] at hLit; cases hLit; exact Nat.le_refl _
              have hr4 : r4.length ≤ r3.length := by
                by_cases h15 : (mlBase == 15) = true
                · rw [ite_eq_left h15] at hMl; exact Nat.le_of_lt (lz4ReadExtLen_len_le hMl)
                · rw [ite_eq_right h15] at hMl; cases hMl; exact Nat.le_refl _
              have hdec : r4.length < (tok :: r0).length := by
                have hr2 : r2.length = r1.length - litLen := List.length_drop
                have hr3 : r3.length + 2 = r2.length := by rw [hR2]; rfl
                exact Nat.lt_succ_of_le (Nat.le_trans hr4
                  (Nat.le_trans (Nat.le_add_right r3.length 2)
                    (Nat.le_trans (hr3.trans hr2 ▸ Nat.sub_le r1.length litLen) hr1)))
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

/-- Structurally recursive fuel-bounded inner compression loop for `lz4Encode`. -/
def lz4EncodeLoopAux (arr : Array UInt8) (limit : Nat) :
    Nat → Nat → Nat → Array Nat → List UInt8 → List UInt8
  | 0, anchor, _, _, accEnc =>
    let rem := arr.toList.drop anchor
    accEnc ++ lz4EncodeSeq rem none
  | fuel + 1, anchor, ip, htbl, accEnc =>
    if ip < limit then
      let hIdx := lz4Hash4 (arrReadU32 arr ip)
      let ref := htbl[hIdx]?.getD 0
      let htbl' := htbl.set! hIdx ip
      if ref < ip && ip - ref < 65536 && arrReadU32 arr ref == arrReadU32 arr ip then
        let off := ip - ref
        let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
        let lits := (arr.toList.drop anchor).take (ip - anchor)
        let seq := lz4EncodeSeq lits (some (off, ml))
        let nextIp := ip + ml
        lz4EncodeLoopAux arr limit fuel nextIp nextIp htbl' (accEnc ++ seq)
      else
        lz4EncodeLoopAux arr limit fuel anchor (ip + 1) htbl' accEnc
    else
      let rem := arr.toList.drop anchor
      accEnc ++ lz4EncodeSeq rem none

/-- Inner compression loop for `lz4Encode`. -/
def lz4EncodeLoop (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (accEnc : List UInt8) : List UInt8 :=
  lz4EncodeLoopAux arr limit (limit - ip) anchor ip htbl accEnc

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
  Frontend.Bare.isUnicodeScalar cp

/-- Canonical shortest-form RFC 3629 §3 UTF-8 encoder for a Unicode scalar value `cp`. -/
def utf8EncodeScalar (cp : Nat) : List UInt8 :=
  Frontend.Bare.utf8EncodeScalar cp

/-- Generative RFC 3629 UTF-8 validity predicate. -/
def Utf8Valid (bs : List UInt8) : Prop :=
  Frontend.Bare.Utf8ValidList bs

/-- Continuation byte predicate `0x80..0xBF` (`(b & 0xC0) == 0x80`). -/
def isUtf8Cont (b : UInt8) : Bool :=
  Frontend.Bare.isUtf8Cont b

/-- Computable RFC 3629 §4 / Unicode Standard Table 3-7 UTF-8 validator. -/
def validUtf8 (bs : List UInt8) : Bool :=
  Frontend.Bare.utf8ValidList bs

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

/-- Extract byte subslice `bs[lo .. hi)`. -/
def sliceRange (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (bs.drop lo).take (hi - lo)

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

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_pack2_lt {a b k : Nat} (ha : a < 256) (hb : b < k) : a + 256 * b < 256 * k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (256 * b))
    (by rw [Nat.mul_comm 256 b, Nat.add_comm 256, ← Nat.succ_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left 256 hb)
private theorem n_pack4_lt {a b c d : Nat}
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    a + 256 * (b + 256 * (c + 256 * d)) < 2 ^ 32 :=
  n_pack2_lt ha (n_pack2_lt hb (n_pack2_lt hc hd))
private theorem n_pack2_mod {a b : Nat} (ha : a < 256) : (a + 256 * b) % 256 = a := by
  rw [Nat.mul_comm 256 b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
private theorem n_pack2_div {a b : Nat} (ha : a < 256) : (a + 256 * b) / 256 = b := by
  rw [Nat.mul_comm 256 b, Nat.add_mul_div_right _ _ (d_true rfl), Nat.div_eq_of_lt ha, Nat.zero_add]
private theorem n_pack2_inj {a b c d : Nat} (ha : a < 256) (hc : c < 256)
    (h : a + 256 * b = c + 256 * d) : a = c ∧ b = d :=
  ⟨by have h1 := congrArg (· % 256) h; rwa [n_pack2_mod ha, n_pack2_mod hc] at h1,
   by have h1 := congrArg (· / 256) h; rwa [n_pack2_div ha, n_pack2_div hc] at h1⟩
private theorem n_div_add_le {a b d : Nat} (hd : 0 < d) : a / d + b / d ≤ (a + b) / d := by
  refine (Nat.le_div_iff_mul_le hd).mpr ?_
  rw [Nat.add_mul, Nat.mul_comm _ d, Nat.mul_comm _ d]
  exact Nat.add_le_add (Nat.mul_div_le a d) (Nat.mul_div_le b d)
private theorem n_lt4_cases {k : Nat} (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k => cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k => cases k with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k => cases k with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ _ => exact absurd hk (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))))
private theorem bool_and5_false {a b c d e : Bool} (h : (a && c && d) = false) :
    (a && b && c && d && e) = false := by
  rw [Bool.and_right_comm a b c, Bool.and_right_comm (a && c) b d, h,
    Bool.false_and, Bool.false_and]
private theorem bool_and6_false {a b c d e f : Bool} (h : (a && d && e) = false) :
    (a && b && c && d && e && f) = false := by
  rw [Bool.and_assoc a b c, Bool.and_right_comm a (b && c) d,
    Bool.and_right_comm (a && d) (b && c) e, h, Bool.false_and, Bool.false_and]
private theorem n_not_lt_of_ge (c : Nat) {a b : Nat} (h : a ≤ b) (hc : decide (c ≤ a) = true) :
    ¬(b < c) := Nat.not_lt.mpr (Nat.le_trans (d_true hc) h)
private theorem n_not_le_of_ge (c : Nat) {a b : Nat} (h : a ≤ b) (hc : decide (c < a) = true) :
    ¬(b ≤ c) := Nat.not_le.mpr (Nat.lt_of_lt_of_le (d_true hc) h)
private theorem n_ne_of_ge (c : Nat) {a b : Nat} (h : a ≤ b) (hc : decide (c < a) = true) :
    b ≠ c := Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hc) h)

private theorem u8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']
private theorem bv32_bit1_getLsbD (m : Fin 32) :
    (1#32 : BitVec 32).getLsbD m.val = decide (m.val = 0) := by decide +revert
private theorem bv32_maskFF_getLsbD (i : Fin 32) :
    (0xFF#32 : BitVec 32).getLsbD i.val = decide (i.val < 8) := by decide +revert
private theorem bv32_one_bit (k : Nat) : (1#32 : BitVec 32).getLsbD k = decide (k = 0) := by
  by_cases hk : k < 32
  · exact bv32_bit1_getLsbD ⟨k, hk⟩
  · have hge : 32 ≤ k := Nat.le_of_not_lt hk
    have hpow : (2 : Nat) ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (d_true rfl) hge
    rw [BitVec.getLsbD, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (d_true rfl) hpow),
      decide_eq_false (n_ne_of_ge 0 hge rfl)]
private theorem bv32_ff_bit (k : Nat) : (0xFF#32 : BitVec 32).getLsbD k = decide (k < 8) := by
  by_cases hk : k < 32
  · exact bv32_maskFF_getLsbD ⟨k, hk⟩
  · have hge : 32 ≤ k := Nat.le_of_not_lt hk
    have hpow : (2 : Nat) ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (d_true rfl) hge
    rw [BitVec.getLsbD, show (0xFF#32 : BitVec 32).toNat = 255 from rfl,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (d_true rfl) hpow),
      decide_eq_false (n_not_lt_of_ge 8 hge rfl)]
private theorem bv32_and1_ne0_iff (x : BitVec 32) :
    ((x &&& 1#32) != 0#32) = x.getLsbD 0 := by
  by_cases h : x.getLsbD 0
  · have ha : x &&& 1#32 = 1#32 := BitVec.eq_of_getLsbD_eq fun i _ => by
      simp only [BitVec.getLsbD_and, bv32_one_bit]; by_cases hi0 : i = 0 <;> simp [hi0, h]
    rw [ha, h]; rfl
  · have h0 : x[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using h
    have ha : x &&& 1#32 = 0#32 := BitVec.eq_of_getLsbD_eq fun i _ => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv32_one_bit]
      by_cases hi0 : i = 0 <;> simp [hi0, h0]
    rw [ha, Bool.eq_false_iff.mpr h]; rfl
theorem crc32cStep0Bit_eq_and1 (c : BitVec 32) :
    crc32cStep0Bit c = (c >>> 1) ^^^ (if (c &&& 1#32) != 0#32 then crc32cPoly else 0#32) := by
  simp [crc32cStep0Bit, bv32_and1_ne0_iff]
theorem crc32cStep0Bit_xor (x y : BitVec 32) :
    crc32cStep0Bit (x ^^^ y) = crc32cStep0Bit x ^^^ crc32cStep0Bit y := by
  dsimp only [crc32cStep0Bit]; rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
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
  | k + 1, x, y => by simp only [crc32cStep0N, crc32cStep0Bit_xor]; exact crc32cStep0N_xor k _ _
theorem crc32cStep0_xor (x y : BitVec 32) :
    crc32cStep0 (x ^^^ y) = crc32cStep0 x ^^^ crc32cStep0 y := crc32cStep0N_xor 8 x y
theorem crc32cStep0N_add :
    ∀ (a b : Nat) (x : BitVec 32), crc32cStep0N (a + b) x = crc32cStep0N a (crc32cStep0N b x)
  | _, 0, x => rfl
  | a, b + 1, x => by
    rw [← Nat.add_assoc]; simp only [crc32cStep0N]; exact crc32cStep0N_add a b (crc32cStep0Bit x)
private theorem crc32cStep0N_zero : ∀ k : Nat, crc32cStep0N k 0#32 = 0#32
  | 0 => rfl
  | k + 1 => by simp [crc32cStep0N, crc32cStep0Bit, crc32cStep0N_zero k]
private theorem crc32cStep0Bit_comm_N : ∀ (k : Nat) (x : BitVec 32),
    crc32cStep0Bit (crc32cStep0N k x) = crc32cStep0N (k + 1) x
  | 0, x => rfl
  | k + 1, x => by simp only [crc32cStep0N]; exact crc32cStep0Bit_comm_N k (crc32cStep0Bit x)
private theorem bv32_shr1_shl1_of_lt {z : BitVec 32} (hz : z.toNat < 2 ^ 31) :
    (z <<< 1) >>> 1 = z := by
  apply BitVec.eq_of_toNat_eq
  have hmul : z.toNat * 2 < 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hz (d_true rfl)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl, Nat.mod_eq_of_lt hmul,
    Nat.mul_div_cancel _ (d_true rfl)]
private theorem crc32cStep0Bit_shl1 {z : BitVec 32} (hz : z.toNat < 2 ^ 31) :
    crc32cStep0Bit (z <<< 1) = z := by
  dsimp only [crc32cStep0Bit]; rw [show (z <<< 1).getLsbD 0 = false by simp]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]; exact bv32_shr1_shl1_of_lt hz
theorem crc32cStep0N_shl :
    ∀ (k : Nat) (z : BitVec 32), k ≤ 31 → z.toNat < 2 ^ (32 - k) →
      crc32cStep0N k (z <<< k) = z
  | 0, z, _, _ => by simp [crc32cStep0N]
  | k + 1, z, hk, hz => by
    have hkLe : k ≤ 31 := Nat.le_of_succ_le hk
    have hsub : 32 - k = (32 - (k + 1)) + 1 := by
      rw [Nat.sub_add_eq]
      exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hkLe (d_true rfl)))).symm
    have hpow : 2 ^ (32 - (k + 1)) * 2 = 2 ^ (32 - k) := by rw [hsub, Nat.pow_succ]
    have hshl_lt : (z <<< k).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hmul : z.toNat * 2 ^ k < 2 ^ (32 - (k + 1)) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hz (Nat.two_pow_pos k)
      have hp : 2 ^ (32 - (k + 1)) * 2 ^ k = 2 ^ 31 := by
        rw [← Nat.pow_add, Nat.sub_add_eq, show 32 - k - 1 = 31 - k from Nat.sub_right_comm 32 k 1,
          Nat.sub_add_cancel hkLe]
      rw [hp] at hmul; rw [Nat.mod_eq_of_lt (Nat.lt_trans hmul (d_true rfl))]; exact hmul
    have hshl_eq : z <<< (k + 1) = (z <<< k) <<< 1 := BitVec.shiftLeft_add z k 1
    simp only [crc32cStep0N, hshl_eq, crc32cStep0Bit_shl1 hshl_lt]
    exact crc32cStep0N_shl k z hkLe
      (Nat.lt_of_lt_of_le hz (hpow ▸ Nat.le_mul_of_pos_right _ (d_true rfl)))
private theorem crc32cStepBit_eq_step0Bit (c : BitVec 32) (bit : Bool) :
    crc32cStepBit c bit = crc32cStep0Bit (c ^^^ (if bit then 1#32 else 0#32)) := by
  dsimp only [crc32cStepBit, crc32cStep0Bit]; cases bit <;> simp [BitVec.ushiftRight_xor_distrib]
private def lowBits32 (b : BitVec 8) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => lowBits32 b k ^^^ (if b.getLsbD k then 1#32 <<< k else 0#32)
private theorem lowBits32_getLsbD (b : BitVec 8) (i : Nat) (hi : i < 32) :
    ∀ k ≤ 8, (lowBits32 b k).getLsbD i = (decide (i < k) && b.getLsbD i)
  | 0, _ => by simp [lowBits32]
  | k + 1, hk => by
    rw [lowBits32, BitVec.getLsbD_xor, lowBits32_getLsbD b i hi k (Nat.le_of_succ_le hk)]
    by_cases hik : i = k
    · subst hik; cases b.getLsbD i <;> simp [hi]
    · by_cases hilt : i < k
      · cases b.getLsbD k <;> simp [hilt, Nat.lt_succ_of_lt hilt]
      · have hgt : k < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hilt) (Ne.symm hik)
        cases b.getLsbD k <;> simp [hilt, Nat.not_lt.mpr hgt, Nat.ne_of_gt (Nat.sub_pos_of_lt hgt)]
private theorem lowBits32_succ (b : BitVec 8) (k : Nat) :
    lowBits32 b (k + 1) = lowBits32 b k ^^^ (if b.getLsbD k then 1#32 <<< k else 0#32) := rfl
private theorem pow2_32_sub_gt1 (k : Fin 8) : (1 : Nat) < 2 ^ (32 - k.val) := by decide +revert
private theorem crc32cByteBitsAux_eq (b : UInt8) :
    ∀ k ≤ 8, ∀ c : BitVec 32,
      crc32cByteBitsAux b k c = crc32cStep0N k (c ^^^ lowBits32 b.toBitVec k)
  | 0, _, c => by simp [crc32cByteBitsAux, crc32cStep0N, lowBits32]
  | k + 1, hk, c => by
    have hkLt8 : k < 8 := hk
    have ih := crc32cByteBitsAux_eq b k (Nat.le_of_lt hkLt8) c
    simp only [crc32cByteBitsAux, ih, crc32cStepBit_eq_step0Bit]
    have hlt1 : (1 : Nat) < 2 ^ (32 - k) := pow2_32_sub_gt1 ⟨k, hkLt8⟩
    have hbit : (if b.toBitVec.getLsbD k then (1#32 : BitVec 32) else 0#32) =
        crc32cStep0N k (if b.toBitVec.getLsbD k then 1#32 <<< k else 0#32) := by
      cases b.toBitVec.getLsbD k
      · simp [crc32cStep0N_zero]
      · exact (crc32cStep0N_shl k 1#32 (Nat.le_trans (Nat.le_of_lt hkLt8) (d_true rfl))
          (by simpa using hlt1)).symm
    rw [hbit, ← crc32cStep0N_xor, BitVec.xor_assoc, ← lowBits32_succ b.toBitVec k,
      crc32cStep0Bit_comm_N]
private theorem lowBits32_8 (b : UInt8) : lowBits32 b.toBitVec 8 = b.toBitVec.setWidth 32 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [lowBits32_getLsbD b.toBitVec i hi 8 (Nat.le_refl 8), BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [hi, h8]
    · simp [hi, h8, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h8)]
/-- Bitwise 1-byte CRC32C equals applying linear `crc32cStep0` to `crc ^^^ b`. -/
theorem crc32cByteBits_eq_step0 (crc : BitVec 32) (b : UInt8) :
    crc32cByteBits crc b = crc32cStep0 (crc ^^^ b.toBitVec.setWidth 32) := by
  dsimp only [crc32cByteBits, crc32cStep0]
  rw [crc32cByteBitsAux_eq b 8 (Nat.le_refl 8) crc, lowBits32_8]
private theorem bv32_split_low8 (x : BitVec 32) :
    x = (x &&& 0xFF#32) ^^^ ((x >>> 8) <<< 8) :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, bv32_ff_bit, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, Nat.add_comm 8, Nat.sub_add_cancel (Nat.le_of_not_lt h8)]
private theorem bv32_shr8_lt (x : BitVec 32) : (x >>> 8).toNat < 2 ^ 24 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr x.isLt
private theorem bv32_andFF_lt (x : BitVec 32) : (x &&& 0xFF#32).toNat < 256 := by
  rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 255 from rfl]
  exact Nat.lt_succ_of_le (Nat.and_le_right (n := x.toNat) (m := 255))
/-- Single-table identity for `crc32cStep0`: `crc32cStep0 x = (x >>> 8) ^^^ T_0[x & 0xFF]`. -/
theorem crc32cStep0_eq_table0 (x : BitVec 32) :
    crc32cStep0 x = (x >>> 8) ^^^ crc32cTable 0 (x &&& 0xFF#32).toNat := by
  conv => lhs; rw [bv32_split_low8 x]
  rw [crc32cStep0_xor]; simp only [crc32cStep0]
  rw [crc32cStep0N_shl 8 (x >>> 8) (d_true rfl) (bv32_shr8_lt x)]
  have hmod : (x &&& 0xFF#32).toNat % 256 = (x &&& 0xFF#32).toNat :=
    Nat.mod_eq_of_lt (bv32_andFF_lt x)
  simp only [crc32cTable, hmod, BitVec.ofNat_toNat, BitVec.setWidth_eq, crc32cStep0]
  rw [BitVec.xor_comm]
theorem crc32cTable_succ_eq_step0 (k i : Nat) :
    crc32cTable (k + 1) i = crc32cStep0 (crc32cTable k i) :=
  (crc32cStep0_eq_table0 (crc32cTable k i)).symm
theorem crc32cTable_eq_iter :
    ∀ k i : Nat, crc32cTable k i = crc32cStep0N (8 * (k + 1)) (BitVec.ofNat 32 (i % 256))
  | 0, i => by simp [crc32cTable, crc32cStep0]
  | k + 1, i => by
    rw [crc32cTable_succ_eq_step0, crc32cTable_eq_iter k i, crc32cStep0, ← crc32cStep0N_add,
      Nat.add_comm 8, ← Nat.mul_add_one]
private theorem bv32_shr_add (x : BitVec 32) (a b : Nat) : (x >>> a) >>> b = x >>> (a + b) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
private theorem bv32_decomp_bytes (x : BitVec 32) :
    x = (x &&& 0xFF#32) ^^^
      (((x >>> 8) &&& 0xFF#32) <<< 8) ^^^
      (((x >>> 16) &&& 0xFF#32) <<< 16) ^^^
      ((x >>> 24) <<< 24) := by
  have h1 := bv32_split_low8 x
  have h2 := bv32_split_low8 (x >>> 8)
  have h3 := bv32_split_low8 (x >>> 16)
  rw [bv32_shr_add] at h2 h3
  conv => lhs; rw [h1, h2, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add, h3,
    BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add, ← BitVec.xor_assoc, ← BitVec.xor_assoc]
private theorem bv32_andFF_eq_u8 {b : UInt8} {x : BitVec 32} (h : x.toNat % 256 = b.toNat) :
    x &&& 0xFF#32 = b.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (d_true rfl))]
private theorem bv32_pack4Bytes_xor (b0 b1 b2 b3 : UInt8) :
    BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) =
      b0.toBitVec.setWidth 32 ^^^
      (b1.toBitVec.setWidth 32 <<< 8) ^^^
      (b2.toBitVec.setWidth 32 <<< 16) ^^^
      (b3.toBitVec.setWidth 32 <<< 24) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  let w := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
  have hwNat : w.toNat = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    simp only [w, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (n_pack4_lt hb0 hb1 hb2 hb3)
  have hw0 := bv32_andFF_eq_u8 (b := b0) (x := w) (by rw [hwNat, n_pack2_mod hb0])
  have hw1 := bv32_andFF_eq_u8 (b := b1) (x := w >>> 8) (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 from rfl,
      hwNat, n_pack2_div hb0, n_pack2_mod hb1])
  have hw2 := bv32_andFF_eq_u8 (b := b2) (x := w >>> 16) (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 16 = 256 * 256 from rfl,
      hwNat, ← Nat.div_div_eq_div_mul, n_pack2_div hb0, n_pack2_div hb1, n_pack2_mod hb2])
  have hw3 : w >>> 24 = b3.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 24 = 256 * 256 * 256 from rfl,
      hwNat, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, n_pack2_div hb0, n_pack2_div hb1,
      n_pack2_div hb2, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (Nat.lt_trans hb3 (d_true rfl))]
  change w = _; rw [bv32_decomp_bytes w, hw0, hw1, hw2, hw3]
private theorem u8_setWidth32_toNat (b : UInt8) : (b.toBitVec.setWidth 32).toNat = b.toNat := by
  rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (d_true rfl))]
private theorem crc32cBitUpdate_four (crc : BitVec 32) (b0 b1 b2 b3 : UInt8) :
    crc32cBitUpdate crc [b0, b1, b2, b3] =
      crc32cStep0N 32 (crc ^^^ BitVec.ofNat 32
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))) := by
  have h1 : b1.toBitVec.setWidth 32 = crc32cStep0N 8 (b1.toBitVec.setWidth 32 <<< 8) := by
    rw [crc32cStep0N_shl 8 _ (d_true rfl)
      (u8_setWidth32_toNat b1 ▸ Nat.lt_trans b1.toNat_lt (d_true rfl))]
  have h2 : b2.toBitVec.setWidth 32 = crc32cStep0N 16 (b2.toBitVec.setWidth 32 <<< 16) := by
    rw [crc32cStep0N_shl 16 _ (d_true rfl)
      (u8_setWidth32_toNat b2 ▸ Nat.lt_trans b2.toNat_lt (d_true rfl))]
  have h3 : b3.toBitVec.setWidth 32 = crc32cStep0N 24 (b3.toBitVec.setWidth 32 <<< 24) := by
    rw [crc32cStep0N_shl 24 _ (d_true rfl) (u8_setWidth32_toNat b3 ▸ b3.toNat_lt)]
  simp only [crc32cBitUpdate, List.foldl_cons, List.foldl_nil, crc32cByteBits_eq_step0, crc32cStep0]
  rw [h1, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 8, show (8 + 8 : Nat) = 16 from rfl,
    h2, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 16, show (8 + 16 : Nat) = 24 from rfl,
    h3, ← crc32cStep0N_xor, ← crc32cStep0N_add 8 24, show (8 + 24 : Nat) = 32 from rfl,
    bv32_pack4Bytes_xor]
  simp only [BitVec.xor_assoc]
private theorem crc32cStep0N_byte_shl (j m : Nat) (hj : j ≤ 3) (hm : j ≤ m)
    (b : BitVec 32) (hb : b.toNat < 256) :
    crc32cStep0N (8 * (m + 1)) (b <<< (8 * j)) = crc32cTable (m - j) b.toNat := by
  have hb_eq : BitVec.ofNat 32 (b.toNat % 256) = b := by
    rw [Nat.mod_eq_of_lt hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpow : b.toNat < 2 ^ (32 - 8 * j) := Nat.lt_of_lt_of_le hb (by
    rcases n_lt4_cases (Nat.lt_succ_of_le hj) with rfl | rfl | rfl | rfl <;> exact d_true rfl)
  have h8j : 8 * j ≤ 31 := Nat.le_trans (Nat.mul_le_mul_left 8 hj) (d_true rfl)
  have hsplit : 8 * (m + 1) = 8 * (m - j + 1) + 8 * j := by
    rw [← Nat.mul_add, Nat.add_right_comm, Nat.sub_add_cancel hm]
  rw [hsplit, crc32cStep0N_add, crc32cStep0N_shl (8 * j) b h8j hpow]
  simp [crc32cTable_eq_iter, hb_eq]
private theorem crc32cStep0N_bytes4 (m : Nat) (hm : 3 ≤ m) (x : BitVec 32) :
    crc32cStep0N (8 * (m + 1)) x =
      crc32cTable m (x &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 1) ((x >>> 8) &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 2) ((x >>> 16) &&& 0xFF#32).toNat ^^^
      crc32cTable (m - 3) (x >>> 24).toNat := by
  conv => lhs; rw [bv32_decomp_bytes x]
  rw [crc32cStep0N_xor, crc32cStep0N_xor, crc32cStep0N_xor]
  have hshr24 : (x >>> 24).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr x.isLt
  rw [show (x &&& 0xFF#32) = (x &&& 0xFF#32) <<< (8 * 0) by simp,
    crc32cStep0N_byte_shl 0 m (d_true rfl) (Nat.zero_le m) _ (bv32_andFF_lt x),
    crc32cStep0N_byte_shl 1 m (d_true rfl) (Nat.le_trans (d_true rfl) hm) _ (bv32_andFF_lt _),
    crc32cStep0N_byte_shl 2 m (d_true rfl) (Nat.le_trans (d_true rfl) hm) _ (bv32_andFF_lt _),
    crc32cStep0N_byte_shl 3 m (Nat.le_refl 3) hm (x >>> 24) hshr24]
  simp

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
    simp only [lz4CopyMatch, lz4CopyMatch_length, List.length_append, List.length_singleton,
      Nat.add_assoc, Nat.add_comm 1 k]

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
    have hjm : j = ml := Nat.le_antisymm hj (Nat.sub_eq_zero_iff_le.mp hrem)
    subst hjm; subst hacc; rfl
  | succ k ih =>
    have hjlt : j < ml := Nat.sub_pos_iff_lt.mp (hrem ▸ Nat.succ_pos k)
    have hposj_le : pos + j ≤ full.length :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hjlt) pos) hbnd
    have haccLen : acc.length = pos + j := by rw [hacc, List.length_take_of_le hposj_le]
    have hidx_lt : pos + j - off < pos + j :=
      Nat.sub_lt (Nat.lt_of_lt_of_le hoff1 (Nat.le_trans hoff2 (Nat.le_add_right pos j))) hoff1
    have hbyte : acc.getD (acc.length - off) 0 = full.getD (pos + j) 0 := by
      rw [haccLen, hacc]
      have htk : (full.take (pos + j)).getD (pos + j - off) 0 = full.getD (pos + j - off) 0 := by
        rw [List.getD, List.getD, List.getElem?_take_of_lt hidx_lt]
      rw [htk, Nat.sub_add_comm hoff2, hmatch j hjlt]
    have hstep : acc ++ [acc.getD (acc.length - off) 0] = full.take (pos + (j + 1)) := by
      rw [hbyte, hacc, ← Nat.add_assoc, List.take_add_one]
      have hltf : pos + j < full.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt pos) hbnd
      rw [List.getElem?_eq_getElem hltf, Option.toList_some]; simp [List.getD, hltf]
    simp only [lz4CopyMatch]
    exact ih (j + 1) (Nat.succ_le_of_lt hjlt) _ hstep (by rw [Nat.sub_add_eq, hrem]; rfl)

theorem lz4ReadExtLen_writeExtLen (acc n : Nat) (rest : List UInt8) :
    lz4ReadExtLen acc (lz4WriteExtLen n ++ rest) = some (acc + n, rest) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold lz4WriteExtLen
    by_cases h : n < 255
    · simp only [h, ↓reduceDIte, List.singleton_append, lz4ReadExtLen]
      have hval : (UInt8.ofNat n).toNat = n := by
        rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (Nat.lt_trans h (d_true rfl))]
      have hne : (UInt8.ofNat n == 255) = false := Bool.eq_false_iff.mpr fun heq => by
        have ht := congrArg UInt8.toNat (beq_iff_eq.mp heq)
        rw [hval] at ht; exact Nat.ne_of_lt h ht
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hval]
    · have hge : 255 ≤ n := Nat.le_of_not_lt h
      simp only [h, ↓reduceDIte, List.cons_append, lz4ReadExtLen, beq_self_eq_true, ↓reduceIte]
      rw [ih (n - 255) (Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) hge) (d_true rfl)) (acc + 255),
        Nat.add_assoc, Nat.add_comm 255 (n - 255), Nat.sub_add_cancel hge]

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
      lz4ReadExtLen_writeExtLen, Nat.add_comm 15, Nat.sub_add_cancel h15]
  · have hlt : lits.length < 15 := Nat.lt_of_not_ge h15
    have hm : min lits.length 15 = lits.length := Nat.min_eq_left (Nat.le_of_lt hlt)
    have hne15 : (lits.length == 15) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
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
    have hadd : 15 + 4 + (ml - 4 - 15) = ml := by
      rw [Nat.add_right_comm, Nat.add_comm 15, Nat.sub_add_cancel hm15, Nat.sub_add_cancel hml4]
    simp only [hmm, hm15, ↓reduceIte, beq_self_eq_true, lz4ReadExtLen_writeExtLen, hadd]
  · have hlt : ml - 4 < 15 := Nat.lt_of_not_ge hm15
    have hmm : min (ml - 4) 15 = ml - 4 := Nat.min_eq_left (Nat.le_of_lt hlt)
    have hne : (ml - 4 == 15) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp only [hmm, hm15, hne, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      Nat.sub_add_cancel hml4]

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
    have hminLt : min lits.length 15 < 16 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (d_true rfl)
    have htokNat : (UInt8.ofNat (min lits.length 15 <<< 4)).toNat = min lits.length 15 * 16 := by
      rw [u8_ofNat_toNat, Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 from rfl,
        Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hminLt (d_true rfl))]
    have hlitB : (UInt8.ofNat (min lits.length 15 <<< 4)).toNat >>> 4 = min lits.length 15 := by
      rw [htokNat, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 from rfl,
        Nat.mul_div_cancel _ (d_true rfl)]
    have hLitVal := lz4_ext_lit_step lits []
    simp only [List.append_nil] at hLitVal
    simp only [List.append_nil, List.cons_append, List.nil_append]
    conv => lhs; unfold lz4DecodeLoop
    dsimp only; rw [hlitB]
    generalize (if (min lits.length 15 == 15) = true then
      lz4ReadExtLen 15 ((if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++
        lits)
      else some (min lits.length 15,
        (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++ lits)) = litOpt
      at hLitVal ⊢
    subst hLitVal; dsimp only
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have hDrop : lits.drop lits.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
    generalize lits.drop lits.length = r2Opt at hDrop ⊢
    subst hDrop; dsimp only; rw [List.take_of_length_le (Nat.le_refl _)]
  | some (off, ml), ⟨hoff1, hoff2, hoff65, hml4⟩ => by
    dsimp only [lz4EncodeSeq]
    have hlLt : min lits.length 15 < 16 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (d_true rfl)
    have hmLt : min (ml - 4) 15 < 16 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (d_true rfl)
    have htokLt : min lits.length 15 * 16 + min (ml - 4) 15 < 256 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmLt _)
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 16 hlLt)
    have htokNat : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat =
        min lits.length 15 * 16 + min (ml - 4) 15 := by
      rw [u8_ofNat_toNat, Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 from rfl,
        nat_nibble_or _ _ hlLt hmLt, Nat.mod_eq_of_lt htokLt]
    have hlitB : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat >>> 4 =
        min lits.length 15 := by
      rw [htokNat, Nat.shiftRight_eq_div_pow, show (2 ^ 4 : Nat) = 16 from rfl,
        Nat.add_comm, Nat.add_mul_div_right _ _ (d_true rfl), Nat.div_eq_of_lt hmLt, Nat.zero_add]
    have hmlB : (UInt8.ofNat ((min lits.length 15 <<< 4) ||| min (ml - 4) 15)).toNat &&& 0xF =
        min (ml - 4) 15 := by
      rw [htokNat, show (0xF : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmLt]
    have hoffEq : (UInt8.ofNat (off % 256)).toNat +
        256 * (UInt8.ofNat ((off / 256) % 256)).toNat = off := by
      have hdivLt : off / 256 < 256 := (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr hoff65
      rw [u8_ofNat_toNat, u8_ofNat_toNat, Nat.mod_mod_of_dvd _ (d_true rfl),
        Nat.mod_eq_of_lt hdivLt, Nat.mod_eq_of_lt hdivLt, Nat.add_comm, Nat.div_add_mod]
    have hoffFail : (off == 0 || off > (acc ++ lits).length) = false := by
      rw [beq_false_of_ne (Nat.ne_of_gt hoff1), decide_eq_false (Nat.not_lt.mpr hoff2)]; rfl
    let tail := UInt8.ofNat (off % 256) :: UInt8.ofNat ((off / 256) % 256) ::
      ((if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)
    have hLitVal := lz4_ext_lit_step lits tail
    simp only [List.append_assoc, tail] at hLitVal
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    conv => lhs; unfold lz4DecodeLoop
    dsimp only; rw [hlitB, hmlB]
    generalize (if (min lits.length 15 == 15) = true then
      lz4ReadExtLen 15 ((if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++
        (lits ++ tail))
      else some (min lits.length 15,
        (if lits.length ≥ 15 then lz4WriteExtLen (lits.length - 15) else []) ++ (lits ++ tail))) =
      litOpt at hLitVal ⊢
    subst hLitVal; dsimp only
    have hnotlt : ¬ ((lits ++ tail).length < lits.length) := by
      rw [List.length_append]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    dsimp only [tail] at hnotlt; simp only [hnotlt, ↓reduceIte]
    have hDrop : (lits ++ tail).drop lits.length = tail := List.drop_left
    generalize (lits ++ tail).drop lits.length = r2Opt at hDrop ⊢
    subst hDrop; dsimp only [tail]
    rw [List.take_left, hoffEq, hoffFail]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hMlVal := lz4_ext_ml_step ml hml4 rest
    generalize (if (min (ml - 4) 15 == 15) = true then
      lz4ReadExtLen (min (ml - 4) 15 + 4)
        ((if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)
      else some (min (ml - 4) 15 + 4,
        (if ml - 4 ≥ 15 then lz4WriteExtLen (ml - 4 - 15) else []) ++ rest)) = mlOpt at hMlVal ⊢
    subst hMlVal; rfl

/-- Soundness of `Lz4Encodes`: every valid LZ4 sequence stream decodes back to `acc ++ rem`. -/
theorem lz4DecodeLoop_of_encodes {acc rem enc : List UInt8} (h : Lz4Encodes acc rem enc) :
    lz4DecodeLoop acc enc = some (acc ++ rem) := by
  induction h with
  | final acc rem =>
    simpa using lz4DecodeLoop_seq acc rem [] none rfl
  | @step acc lits matchBytes rem restEnc off ml h1 h2 h65 hml _ hcp _ ih =>
    rw [lz4DecodeLoop_seq acc lits restEnc (some (off, ml)) ⟨h1, h2, h65, hml⟩]
    dsimp only; rw [hcp, ih]; simp [List.append_assoc]

theorem lz4Decode_of_encodes {src enc : List UInt8} (h : Lz4Encodes [] src enc) :
    lz4Decode enc = some src := by
  simpa [lz4Decode] using lz4DecodeLoop_of_encodes h

private theorem u8_shl8_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 8).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 8 := by decide +revert
private theorem u8_shl16_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 16).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 16 := by decide +revert
private theorem u8_shl24_fin (hi lo : Fin 16) :
    ((UInt8.ofNat (16 * hi.val + lo.val)).toUInt32 <<< 24).toBitVec =
      (UInt8.ofNat (16 * hi.val + lo.val)).toBitVec.setWidth 32 <<< 24 := by decide +revert

private theorem u8_split_hi_lo (b : UInt8) :
    ∃ hi lo : Fin 16, UInt8.ofNat (16 * hi.val + lo.val) = b := by
  refine ⟨⟨b.toNat / 16, (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr b.toNat_lt⟩,
    ⟨b.toNat % 16, Nat.mod_lt _ (d_true rfl)⟩, ?_⟩
  rw [Nat.div_add_mod, UInt8.ofNat_toNat]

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
  have hge8 : ∀ (u : UInt8) (k : Nat), 8 ≤ k → (u.toBitVec.setWidth 32).getLsbD k = false :=
    fun u k hk => by rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ hk, Bool.and_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, hshl1, hshl2, hshl3, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, Nat.lt_trans h8 (d_true rfl : 8 < 16), Nat.lt_trans h8 (d_true rfl : 8 < 24)]
  · have h8' := Nat.le_of_not_lt h8
    by_cases h16 : i < 16
    · simp [h8, h16, Nat.lt_trans h16 (d_true rfl : 16 < 24), hge8 b0 i h8']
    · have h16' := Nat.le_of_not_lt h16
      have h8s : 8 ≤ i - 8 := Nat.le_sub_of_add_le h16'
      by_cases h24 : i < 24
      · simp [h8, h16, h24, hge8 b0 i h8', hge8 b1 (i - 8) h8s]
      · have h24' := Nat.le_of_not_lt h24
        have h16s : 8 ≤ i - 16 := Nat.le_sub_of_add_le h24'
        simp [h8, h16, h24, hge8 b0 i h8', hge8 b1 (i - 8) (Nat.le_trans h8s (Nat.le_refl _)),
          hge8 b2 (i - 16) h16s]

private theorem arrReadU32_eq {arr : Array UInt8} {a b : Nat}
    (ha : a + 4 ≤ arr.size) (hb : b + 4 ≤ arr.size)
    (heq : arrReadU32 arr a = arrReadU32 arr b) :
    ∀ k < 4, arr[a + k]? = arr[b + k]? := by
  have hlt (p k : Nat) (hp : p + 4 ≤ arr.size) (hk : k < 4) : p + k < arr.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk p) hp
  have hget (p : Nat) (hp : p + 4 ≤ arr.size) :
      (arrReadU32 arr p).toNat =
        (arr[p]'(hlt p 0 hp (d_true rfl))).toNat +
          256 * ((arr[p + 1]'(hlt p 1 hp (d_true rfl))).toNat +
            256 * ((arr[p + 2]'(hlt p 2 hp (d_true rfl))).toNat +
              256 * (arr[p + 3]'(hlt p 3 hp (d_true rfl))).toNat)) := by
    have h0lt : p < arr.size := hlt p 0 hp (d_true rfl)
    have h0 : arr[p]?.getD 0 = arr[p]'h0lt := by simp [h0lt]
    have h1 : arr[p + 1]?.getD 0 = arr[p + 1]'(hlt p 1 hp (d_true rfl)) := by
      simp [hlt p 1 hp (d_true rfl)]
    have h2 : arr[p + 2]?.getD 0 = arr[p + 2]'(hlt p 2 hp (d_true rfl)) := by
      simp [hlt p 2 hp (d_true rfl)]
    have h3 : arr[p + 3]?.getD 0 = arr[p + 3]'(hlt p 3 hp (d_true rfl)) := by
      simp [hlt p 3 hp (d_true rfl)]
    dsimp only [arrReadU32]
    rw [h0, h1, h2, h3, UInt32.toNat, u32_pack4_toBitVec, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt
      (n_pack4_lt (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _))
  have hnat : (arrReadU32 arr a).toNat = (arrReadU32 arr b).toNat := congrArg UInt32.toNat heq
  rw [hget a ha, hget b hb] at hnat
  have ⟨e0, r1⟩ := n_pack2_inj (UInt8.toNat_lt _) (UInt8.toNat_lt _) hnat
  have ⟨e1, r2⟩ := n_pack2_inj (UInt8.toNat_lt _) (UInt8.toNat_lt _) r1
  have ⟨e2, e3⟩ := n_pack2_inj (UInt8.toNat_lt _) (UInt8.toNat_lt _) r2
  intro k hk
  have ha0 : a < arr.size := hlt a 0 ha (d_true rfl)
  have hb0 : b < arr.size := hlt b 0 hb (d_true rfl)
  rcases n_lt4_cases hk with rfl | rfl | rfl | rfl
  · simp [ha0, hb0, UInt8.toNat_inj.mp e0]
  · simp [hlt a 1 ha (d_true rfl), hlt b 1 hb (d_true rfl), UInt8.toNat_inj.mp e1]
  · simp [hlt a 2 ha (d_true rfl), hlt b 2 hb (d_true rfl), UInt8.toNat_inj.mp e2]
  · simp [hlt a 3 ha (d_true rfl), hlt b 3 hb (d_true rfl), UInt8.toNat_inj.mp e3]

theorem lz4ExtendMatch_ge (arr : Array UInt8) (limit ref ip m : Nat) :
    m ≤ lz4ExtendMatch arr limit ref ip m := by
  unfold lz4ExtendMatch
  by_cases h1 : ip + m < limit
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (arr[ref + m]? == arr[ip + m]?) = true
    · simp only [h2, ↓reduceIte]
      exact Nat.le_trans (Nat.le_succ m) (lz4ExtendMatch_ge arr limit ref ip (m + 1))
    · simp only [h2]; exact Nat.le_refl _
  · simp only [h1, ↓reduceDIte]; exact Nat.le_refl _
termination_by limit - (ip + m)

theorem lz4ExtendMatch_le (arr : Array UInt8) (limit ref ip m : Nat) (h : ip + m ≤ limit) :
    ip + lz4ExtendMatch arr limit ref ip m ≤ limit := by
  unfold lz4ExtendMatch
  by_cases h1 : ip + m < limit
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (arr[ref + m]? == arr[ip + m]?) = true
    · simp only [h2, ↓reduceIte]
      exact lz4ExtendMatch_le arr limit ref ip (m + 1) (Nat.add_assoc ip m 1 ▸ Nat.succ_le_of_lt h1)
    · simp only [h2]; exact h
  · simp only [h1, ↓reduceDIte]; exact h
termination_by limit - (ip + m)

theorem lz4ExtendMatch_match (arr : Array UInt8) (limit ref ip m k : Nat)
    (hkm : m ≤ k) (hk : k < lz4ExtendMatch arr limit ref ip m) :
    arr[ref + k]? = arr[ip + k]? := by
  unfold lz4ExtendMatch at hk
  by_cases h1 : ip + m < limit
  · simp only [h1, ↓reduceDIte] at hk
    by_cases h2 : (arr[ref + m]? == arr[ip + m]?) = true
    · simp only [h2, ↓reduceIte] at hk
      by_cases hmk : k = m
      · subst hmk; exact beq_iff_eq.mp h2
      · exact lz4ExtendMatch_match arr limit ref ip (m + 1) k
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkm (Ne.symm hmk))) hk
    · simp only [h2] at hk; exact absurd hk (Nat.not_lt.mpr hkm)
  · simp only [h1, ↓reduceDIte] at hk; exact absurd hk (Nat.not_lt.mpr hkm)
termination_by limit - (ip + m)

private theorem lz4EncodeLoopAux_append (arr : Array UInt8) (limit : Nat) :
    ∀ (fuel anchor ip : Nat) (htbl : Array Nat) (acc : List UInt8),
      lz4EncodeLoopAux arr limit fuel anchor ip htbl acc =
        acc ++ lz4EncodeLoopAux arr limit fuel anchor ip htbl []
  | 0, _, _, _, _ => by simp only [lz4EncodeLoopAux, List.nil_append]
  | fuel + 1, anchor, ip, htbl, acc => by
    dsimp only [lz4EncodeLoopAux]
    by_cases hlt : ip < limit
    · simp only [hlt, ↓reduceIte]
      let ref := htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0
      by_cases hcond : (decide (ref < ip) && decide (ip - ref < 65536) &&
          (arrReadU32 arr ref == arrReadU32 arr ip)) = true
      · simp only [ref] at hcond
        simp only [hcond, ↓reduceIte, List.nil_append]
        rw [lz4EncodeLoopAux_append arr limit fuel (ip + max 4 (lz4ExtendMatch arr limit
          (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
          (ip + max 4 (lz4ExtendMatch arr limit
          (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
          (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (acc ++ _),
          lz4EncodeLoopAux_append arr limit fuel (ip + max 4 (lz4ExtendMatch arr limit
          (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
          (ip + max 4 (lz4ExtendMatch arr limit
          (htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0) ip 4))
          (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip)
          (lz4EncodeSeq ((arr.toList.drop anchor).take (ip - anchor)) _),
          List.append_assoc]
      · simp only [ref] at hcond
        simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact lz4EncodeLoopAux_append arr limit fuel anchor (ip + 1) _ acc
    · simp only [hlt, ↓reduceIte, List.nil_append]

private theorem lz4_ip_ml_le (arr : Array UInt8) (limit ref ip : Nat)
    (hlt : ip < limit) (hlim : limit + 4 ≤ arr.size) :
    ip + max 4 (lz4ExtendMatch arr limit ref ip 4) ≤ arr.size := by
  rw [Nat.max_eq_right (lz4ExtendMatch_ge arr limit ref ip 4)]
  by_cases hip4lim : ip + 4 ≤ limit
  · exact Nat.le_trans (lz4ExtendMatch_le arr limit ref ip 4 hip4lim)
      (Nat.le_trans (Nat.le_add_right limit 4) hlim)
  · have hex : lz4ExtendMatch arr limit ref ip 4 = 4 := by
      unfold lz4ExtendMatch; simp [Nat.not_lt.mpr (Nat.le_of_not_le hip4lim)]
    rw [hex]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hlt) 4) hlim

private theorem lz4EncodeLoopAux_encodes (arr : Array UInt8) (limit : Nat) :
    ∀ (fuel anchor ip : Nat) (htbl : Array Nat),
      anchor ≤ ip → ip ≤ arr.size → limit + 4 ≤ arr.size →
      Lz4Encodes (arr.toList.take anchor) (arr.toList.drop anchor)
        (lz4EncodeLoopAux arr limit fuel anchor ip htbl [])
  | 0, anchor, _, _, _, _, _ => by
    simp only [lz4EncodeLoopAux, List.nil_append]
    exact Lz4Encodes.final (arr.toList.take anchor) (arr.toList.drop anchor)
  | fuel + 1, anchor, ip, htbl, ha, hip, hlim => by
    dsimp only [lz4EncodeLoopAux]
    by_cases hlt : ip < limit
    · simp only [hlt, ↓reduceIte]
      let ref := htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0
      by_cases hcond : (decide (ref < ip) && decide (ip - ref < 65536) &&
          (arrReadU32 arr ref == arrReadU32 arr ip)) = true
      · simp only [ref] at hcond; simp only [hcond, ↓reduceIte]
        have href : ref < ip := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.1
        have h65 : ip - ref < 65536 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.2
        have hu32 : arrReadU32 arr ref = arrReadU32 arr ip := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
        have hge4 : 4 ≤ lz4ExtendMatch arr limit ref ip 4 := lz4ExtendMatch_ge arr limit ref ip 4
        let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
        have hml_eq : ml = lz4ExtendMatch arr limit ref ip 4 := Nat.max_eq_right hge4
        have hip4 : ip + 4 ≤ arr.size :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hlt) 4) hlim
        have href4 : ref + 4 ≤ arr.size :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt href) 4) hip4
        have hipMl : ip + ml ≤ arr.size := lz4_ip_ml_le arr limit ref ip hlt hlim
        let lits := (arr.toList.drop anchor).take (ip - anchor)
        let matchBytes := (arr.toList.drop ip).take ml
        let rem := arr.toList.drop (ip + ml)
        have hl1 : arr.toList.take anchor ++ lits = arr.toList.take ip := by
          dsimp only [lits]; rw [← List.take_append_drop anchor (arr.toList.take ip)]
          congr 1
          · rw [List.take_take, Nat.min_eq_left ha]
          · rw [List.drop_take]
        have hl2 : arr.toList.take anchor ++ lits ++ matchBytes = arr.toList.take (ip + ml) := by
          rw [hl1]; dsimp only [matchBytes]
          rw [← List.take_append_drop ip (arr.toList.take (ip + ml))]
          congr 1
          · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right ip ml)]
          · rw [List.drop_take, Nat.add_sub_cancel_left]
        have hl3 : lits ++ matchBytes ++ rem = arr.toList.drop anchor := by
          have hlen1 : arr.toList.take anchor ++ (lits ++ matchBytes ++ rem) = arr.toList := by
            rw [← List.append_assoc, ← List.append_assoc, hl2]
            exact List.take_append_drop (ip + ml) arr.toList
          exact List.append_cancel_left (hlen1.trans (List.take_append_drop anchor arr.toList).symm)
        have hoff1 : 1 ≤ ip - ref := Nat.sub_pos_of_lt href
        have hoff2 : ip - ref ≤ (arr.toList.take anchor ++ lits).length := by
          rw [hl1, List.length_take_of_le (by rw [Array.length_toList]; exact hip)]
          exact Nat.sub_le ip ref
        have hmbLen : matchBytes.length = ml := by
          dsimp only [matchBytes]
          rw [List.length_take_of_le (by
            rw [List.length_drop, Array.length_toList]; exact Nat.le_sub_of_add_le' hipMl)]
        have hmatchBytes : ∀ k < ml,
            arr.toList.getD (ip - (ip - ref) + k) 0 = arr.toList.getD (ip + k) 0 := by
          intro k hk
          rw [Nat.sub_sub_self (Nat.le_of_lt href)]
          have heqOpt : arr[ref + k]? = arr[ip + k]? := by
            by_cases hk4 : k < 4
            · exact arrReadU32_eq href4 hip4 hu32 k hk4
            · rw [hml_eq] at hk
              exact lz4ExtendMatch_match arr limit ref ip 4 k (Nat.le_of_not_lt hk4) hk
          have hg1 : arr.toList.getD (ref + k) 0 = arr[ref + k]?.getD 0 := by simp [List.getD]
          have hg2 : arr.toList.getD (ip + k) 0 = arr[ip + k]?.getD 0 := by simp [List.getD]
          rw [hg1, hg2, heqOpt]
        have hcp : lz4CopyMatch (arr.toList.take anchor ++ lits) (ip - ref) ml =
            arr.toList.take anchor ++ lits ++ matchBytes := by
          conv => lhs; rw [hl1]
          conv => rhs; rw [hl2]
          exact lz4CopyMatch_eq_append_of_match arr.toList ip (ip - ref) ml hoff1
            (Nat.sub_le ip ref) (by rw [Array.length_toList]; exact hipMl) hmatchBytes
        have hih := lz4EncodeLoopAux_encodes arr limit fuel (ip + ml) (ip + ml)
          (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (Nat.le_refl _) hipMl hlim
        rw [← hl2] at hih
        rw [lz4EncodeLoopAux_append, List.nil_append]
        conv => arg 2; rw [← hl3]
        exact Lz4Encodes.step hoff1 hoff2 h65 (Nat.le_max_left 4 _) hmbLen hcp hih
      · simp only [ref] at hcond
        simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        have hip1 : ip + 1 ≤ arr.size :=
          Nat.le_trans (Nat.succ_le_of_lt hlt) (Nat.le_trans (Nat.le_add_right limit 4) hlim)
        exact lz4EncodeLoopAux_encodes arr limit fuel anchor (ip + 1) _
          (Nat.le_succ_of_le ha) hip1 hlim
    · simp only [hlt, ↓reduceIte, List.nil_append]
      exact Lz4Encodes.final (arr.toList.take anchor) (arr.toList.drop anchor)

theorem lz4EncodeLoop_encodes (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (ha : anchor ≤ ip) (hip : ip ≤ arr.size) (hlim : limit + 4 ≤ arr.size) :
    Lz4Encodes (arr.toList.take anchor) (arr.toList.drop anchor)
      (lz4EncodeLoop arr limit anchor ip htbl []) :=
  lz4EncodeLoopAux_encodes arr limit (limit - ip) anchor ip htbl ha hip hlim

/-- Constructive LZ4 encode soundness witness. -/
theorem lz4Encode_encodes (src : List UInt8) : Lz4Encodes [] src (lz4Encode src) := by
  dsimp only [lz4Encode]
  by_cases hn : src.length < 13
  · simp only [hn, ↓reduceIte]; exact Lz4Encodes.final [] src
  · simp only [hn, ↓reduceIte]
    have hge13 : 13 ≤ src.length := Nat.le_of_not_lt hn
    have h1 : 1 ≤ src.toArray.size := by
      rw [List.size_toArray]; exact Nat.le_trans (d_true rfl) hge13
    have hlim : src.length - 5 + 4 ≤ src.toArray.size := by
      rw [List.size_toArray]
      exact Nat.le_trans (Nat.add_le_add_left (d_true rfl : 4 ≤ 5) _)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (d_true rfl) hge13)))
    have hloop := lz4EncodeLoop_encodes src.toArray (src.length - 5) 0 1
      ((Array.replicate 4096 0).set! (lz4Hash4 (arrReadU32 src.toArray 0)) 0)
      (d_true rfl) h1 hlim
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
    · have hge : 255 ≤ n := Nat.le_of_not_lt h
      simp only [h, ↓reduceDIte, List.length_cons,
        ih (n - 255) (Nat.sub_lt (Nat.lt_of_lt_of_le (d_true rfl) hge) (d_true rfl))]
      have hdiv : n / 255 = (n - 255) / 255 + 1 := by
        conv => lhs; rw [show n = (n - 255) + 1 * 255 by rw [Nat.one_mul, Nat.sub_add_cancel hge]]
        rw [Nat.add_mul_div_right _ _ (d_true rfl)]
      rw [hdiv]

theorem lz4EncodeSeq_final_len (lits : List UInt8) :
    (lz4EncodeSeq lits none).length ≤ lits.length + lits.length / 255 + 2 := by
  dsimp only [lz4EncodeSeq]
  simp only [List.length_append, List.length_singleton]
  by_cases h15 : lits.length ≥ 15
  · simp only [h15, ↓reduceIte, lz4WriteExtLen_len]
    have hd : (lits.length - 15) / 255 ≤ lits.length / 255 := Nat.div_le_div_right (Nat.sub_le _ _)
    rw [Nat.add_assoc 1, Nat.add_comm 1, Nat.add_right_comm _ 1, Nat.add_comm _ lits.length,
      Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right hd 2) lits.length
  · simp only [h15, ↓reduceIte, List.length_nil, Nat.add_zero]
    rw [Nat.add_comm 1 lits.length, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans (d_true rfl : 1 ≤ 2) (Nat.le_add_left 2 _)) lits.length

theorem lz4EncodeSeq_match_len (lits : List UInt8) (off ml : Nat) (hml : 4 ≤ ml) :
    (lz4EncodeSeq lits (some (off, ml))).length ≤
      lits.length + ml + (lits.length + ml) / 255 := by
  dsimp only [lz4EncodeSeq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hdivSum : lits.length / 255 + ml / 255 ≤ (lits.length + ml) / 255 :=
    n_div_add_le (d_true rfl)
  have hdl : (lits.length - 15) / 255 ≤ lits.length / 255 := Nat.div_le_div_right (Nat.sub_le _ _)
  have hdm : (ml - 4 - 15) / 255 ≤ ml / 255 :=
    Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
  by_cases hl15 : lits.length ≥ 15
  · simp only [hl15, ↓reduceIte, lz4WriteExtLen_len]
    by_cases hm15 : ml - 4 ≥ 15
    · simp only [hm15, ↓reduceIte, lz4WriteExtLen_len]
      have hml5 : 5 ≤ ml := Nat.le_trans (d_true rfl)
        (Nat.sub_add_cancel hml ▸ Nat.add_le_add_right hm15 4)
      have h5 : 1 + ((lits.length - 15) / 255 + 1) + lits.length + 2 + ((ml - 4 - 15) / 255 + 1) =
          lits.length + 5 + ((lits.length - 15) / 255 + (ml - 4 - 15) / 255) := by
        rw [Nat.add_comm 1 (_ + 1), ← Nat.add_assoc _ 1 1, Nat.add_right_comm _ 2 lits.length,
          Nat.add_assoc (_ + lits.length) 2 2, Nat.add_assoc (_ + lits.length) 4,
          Nat.add_comm 4 (_ + 1), Nat.add_assoc _ 1 4, Nat.add_comm (_ / 255) 5,
          ← Nat.add_assoc (_ + lits.length) 5, Nat.add_comm (_ / 255) lits.length,
          Nat.add_assoc lits.length _ 5, Nat.add_comm (_ / 255) 5, ← Nat.add_assoc lits.length 5,
          Nat.add_assoc (lits.length + 5)]
      rw [h5]
      exact Nat.add_le_add (Nat.add_le_add_left hml5 lits.length)
        (Nat.le_trans (Nat.add_le_add hdl hdm) hdivSum)
    · simp only [hm15, ↓reduceIte, List.length_nil, Nat.add_zero]
      have h4 : 1 + ((lits.length - 15) / 255 + 1) + lits.length + 2 =
          lits.length + 4 + (lits.length - 15) / 255 := by
        rw [Nat.add_comm 1 (_ + 1), ← Nat.add_assoc _ 1 1, Nat.add_right_comm _ 2 lits.length,
          Nat.add_assoc (_ + lits.length) 2 2, Nat.add_comm (_ / 255) lits.length,
          Nat.add_right_comm lits.length]
      rw [h4]
      exact Nat.add_le_add (Nat.add_le_add_left hml lits.length)
        (Nat.le_trans hdl (Nat.le_trans (Nat.le_add_right _ _) hdivSum))
  · simp only [hl15, ↓reduceIte, List.length_nil, Nat.add_zero]
    by_cases hm15 : ml - 4 ≥ 15
    · simp only [hm15, ↓reduceIte, lz4WriteExtLen_len]
      have h4 : 1 + lits.length + 2 + ((ml - 4 - 15) / 255 + 1) =
          lits.length + 4 + (ml - 4 - 15) / 255 := by
        rw [Nat.add_comm 1 lits.length, Nat.add_assoc lits.length 1 2, Nat.add_assoc lits.length 3,
          Nat.add_comm 3 (_ + 1), Nat.add_assoc _ 1 3, Nat.add_comm (_ / 255) 4, ← Nat.add_assoc]
      rw [h4]
      exact Nat.add_le_add (Nat.add_le_add_left hml lits.length)
        (Nat.le_trans hdm (Nat.le_trans (Nat.le_add_left _ _) hdivSum))
    · simp only [hm15, ↓reduceIte, List.length_nil, Nat.add_zero]
      have h3 : 1 + lits.length + 2 = lits.length + 3 := by
        rw [Nat.add_comm 1 lits.length, Nat.add_assoc]
      rw [h3]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (d_true rfl) hml) lits.length)
        (Nat.le_add_right _ _)

private theorem lz4EncodeLoopAux_len_le (arr : Array UInt8) (limit : Nat) :
    ∀ (fuel anchor ip : Nat) (htbl : Array Nat),
      anchor ≤ ip → ip ≤ arr.size → limit + 4 ≤ arr.size →
      (lz4EncodeLoopAux arr limit fuel anchor ip htbl []).length ≤
        (arr.size - anchor) + (arr.size - anchor) / 255 + 2
  | 0, anchor, _, _, _, _, _ => by
    simp only [lz4EncodeLoopAux, List.nil_append]
    have hfin := lz4EncodeSeq_final_len (arr.toList.drop anchor)
    simpa [List.length_drop] using hfin
  | fuel + 1, anchor, ip, htbl, ha, hip, hlim => by
    dsimp only [lz4EncodeLoopAux]
    by_cases hlt : ip < limit
    · simp only [hlt, ↓reduceIte]
      let ref := htbl[lz4Hash4 (arrReadU32 arr ip)]?.getD 0
      by_cases hcond : (decide (ref < ip) && decide (ip - ref < 65536) &&
          (arrReadU32 arr ref == arrReadU32 arr ip)) = true
      · simp only [ref] at hcond; simp only [hcond, ↓reduceIte]
        have hge4 : 4 ≤ lz4ExtendMatch arr limit ref ip 4 := lz4ExtendMatch_ge arr limit ref ip 4
        let ml := max 4 (lz4ExtendMatch arr limit ref ip 4)
        have hml_eq : ml = lz4ExtendMatch arr limit ref ip 4 := Nat.max_eq_right hge4
        have hipMl : ip + ml ≤ arr.size := lz4_ip_ml_le arr limit ref ip hlt hlim
        rw [lz4EncodeLoopAux_append, List.nil_append, List.length_append]
        have hih := lz4EncodeLoopAux_len_le arr limit fuel (ip + ml) (ip + ml)
          (htbl.set! (lz4Hash4 (arrReadU32 arr ip)) ip) (Nat.le_refl _) hipMl hlim
        have hseq := lz4EncodeSeq_match_len ((arr.toList.drop anchor).take (ip - anchor))
          (ip - ref) ml (hml_eq ▸ hge4)
        have hlitsLen : ((arr.toList.drop anchor).take (ip - anchor)).length = ip - anchor := by
          rw [List.length_take_of_le (by
            rw [List.length_drop, Array.length_toList]; exact Nat.sub_le_sub_right hip anchor)]
        rw [hlitsLen] at hseq
        have hspan : (ip - anchor + ml) + (arr.size - (ip + ml)) = arr.size - anchor := by
          have h1 : anchor ≤ ip + ml := Nat.le_trans ha (Nat.le_add_right ip ml)
          rw [← Nat.sub_add_comm ha, Nat.add_comm (ip + ml - anchor),
            ← Nat.add_sub_assoc h1, Nat.add_comm (arr.size - (ip + ml)),
            Nat.add_comm (ip + ml), Nat.sub_add_cancel hipMl]
        have hdivSum : ((ip - anchor) + ml) / 255 + (arr.size - (ip + ml)) / 255 ≤
            (arr.size - anchor) / 255 := hspan ▸ n_div_add_le (d_true rfl)
        have hadd := Nat.add_le_add hseq hih
        have hrhs : (ip - anchor + ml + (ip - anchor + ml) / 255) +
            (arr.size - (ip + ml) + (arr.size - (ip + ml)) / 255 + 2) ≤
            (arr.size - anchor) + (arr.size - anchor) / 255 + 2 := by
          have hre : (ip - anchor + ml + (ip - anchor + ml) / 255) +
              (arr.size - (ip + ml) + (arr.size - (ip + ml)) / 255 + 2) =
              ((ip - anchor + ml) + (arr.size - (ip + ml))) +
                ((ip - anchor + ml) / 255 + (arr.size - (ip + ml)) / 255) + 2 := by
            rw [← Nat.add_assoc (_ + _), Nat.add_assoc (ip - anchor + ml),
              Nat.add_left_comm ((ip - anchor + ml) / 255), ← Nat.add_assoc (ip - anchor + ml)]
          rw [hre, hspan]; exact Nat.add_le_add_right (Nat.add_le_add_left hdivSum _) 2
        exact Nat.le_trans hadd hrhs
      · simp only [ref] at hcond
        simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        have hip1 : ip + 1 ≤ arr.size :=
          Nat.le_trans (Nat.succ_le_of_lt hlt) (Nat.le_trans (Nat.le_add_right limit 4) hlim)
        exact lz4EncodeLoopAux_len_le arr limit fuel anchor (ip + 1) _
          (Nat.le_succ_of_le ha) hip1 hlim
    · simp only [hlt, ↓reduceIte, List.nil_append]
      have hfin := lz4EncodeSeq_final_len (arr.toList.drop anchor)
      simpa [List.length_drop] using hfin

private theorem lz4EncodeLoop_len_le (arr : Array UInt8) (limit anchor ip : Nat)
    (htbl : Array Nat) (ha : anchor ≤ ip) (hip : ip ≤ arr.size) (hlim : limit + 4 ≤ arr.size) :
    (lz4EncodeLoop arr limit anchor ip htbl []).length ≤
      (arr.size - anchor) + (arr.size - anchor) / 255 + 2 :=
  lz4EncodeLoopAux_len_le arr limit (limit - ip) anchor ip htbl ha hip hlim

/-- Pure compressed-output worst-case size bound (`<= lz4MaxCompressedSize src.length`). -/
theorem lz4Encode_len_le (src : List UInt8) :
    (lz4Encode src).length ≤ lz4MaxCompressedSize src.length := by
  dsimp only [lz4Encode, lz4MaxCompressedSize]
  by_cases hn : src.length < 13
  · simp only [hn, ↓reduceIte]
    exact Nat.le_trans (lz4EncodeSeq_final_len src) (Nat.add_le_add_left (d_true rfl) _)
  · simp only [hn, ↓reduceIte]
    have hge13 : 13 ≤ src.length := Nat.le_of_not_lt hn
    have h1 : 1 ≤ src.toArray.size := by
      rw [List.size_toArray]; exact Nat.le_trans (d_true rfl) hge13
    have hlim : src.length - 5 + 4 ≤ src.toArray.size := by
      rw [List.size_toArray]
      exact Nat.le_trans (Nat.add_le_add_left (d_true rfl : 4 ≤ 5) _)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (d_true rfl) hge13)))
    have hloop := lz4EncodeLoop_len_le src.toArray (src.length - 5) 0 1
      ((Array.replicate 4096 0).set! (lz4Hash4 (arrReadU32 src.toArray 0)) 0)
      (d_true rfl) h1 hlim
    rw [List.size_toArray, Nat.sub_zero] at hloop
    exact Nat.le_trans hloop (Nat.add_le_add_left (d_true rfl) _)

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
    (conv => lhs; unfold validUtf8 Frontend.Bare.utf8ValidList) <;> rfl

/-- Pure equivalence between Table 3-7 `validUtf8` and generative RFC 3629 `Utf8Valid`. -/
theorem validUtf8_iff_utf8Valid (bs : List UInt8) : validUtf8 bs = true ↔ Utf8Valid bs :=
  Frontend.Bare.utf8ValidList_iff_Utf8ValidList bs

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

private theorem u8_split_hi_lo_nat (b : UInt8) :
    ∃ hi lo : Fin 16, UInt8.ofNat (16 * hi.val + lo.val) = b ∧ 16 * hi.val + lo.val = b.toNat := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b
  have hlt : 16 * hi.val + lo.val < 256 := by
    have h1 := Nat.add_lt_add_left lo.isLt (16 * hi.val)
    rw [← Nat.mul_succ] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 16 hi.isLt)
  have hnat : 16 * hi.val + lo.val = b.toNat := by
    have ht := congrArg UInt8.toNat h; rwa [u8_ofNat_toNat, Nat.mod_eq_of_lt hlt] at ht
  exact ⟨hi, lo, h, hnat⟩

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
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b
  have h1 := utf8DfaStep0_eq_fin hi lo; rwa [h, hnat] at h1

private theorem utf8DfaStep2_fin (hi lo : Fin 16) :
    utf8DfaStep 2 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 0 else 1 := by decide +revert
private theorem utf8DfaStep2_eq (b : UInt8) :
    utf8DfaStep 2 (utf8ByteClass b) = if isUtf8Cont b then 0 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b; have h1 := utf8DfaStep2_fin hi lo; rwa [h] at h1
private theorem utf8DfaStep3_fin (hi lo : Fin 16) :
    utf8DfaStep 3 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 2 else 1 := by decide +revert
private theorem utf8DfaStep3_eq (b : UInt8) :
    utf8DfaStep 3 (utf8ByteClass b) = if isUtf8Cont b then 2 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b; have h1 := utf8DfaStep3_fin hi lo; rwa [h] at h1
private theorem utf8DfaStep4_fin (hi lo : Fin 16) :
    utf8DfaStep 4 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (0xA0 ≤ 16 * hi.val + lo.val) then 2 else 1 := by decide +revert
private theorem utf8DfaStep5_fin (hi lo : Fin 16) :
    utf8DfaStep 5 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (16 * hi.val + lo.val < 0xA0) then 2 else 1 := by decide +revert
private theorem utf8DfaStep6_fin (hi lo : Fin 16) :
    utf8DfaStep 6 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (0x90 ≤ 16 * hi.val + lo.val) then 3 else 1 := by decide +revert
private theorem utf8DfaStep7_fin (hi lo : Fin 16) :
    utf8DfaStep 7 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) then 3 else 1 := by decide +revert
private theorem utf8DfaStep8_fin (hi lo : Fin 16) :
    utf8DfaStep 8 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) =
      if isUtf8Cont (UInt8.ofNat (16 * hi.val + lo.val)) &&
        decide (16 * hi.val + lo.val < 0x90) then 3 else 1 := by decide +revert
private theorem utf8DfaStep4_eq (b : UInt8) :
    utf8DfaStep 4 (utf8ByteClass b) =
      if isUtf8Cont b && decide (0xA0 ≤ b.toNat) then 2 else 1 := by
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b; have h1 := utf8DfaStep4_fin hi lo
  rwa [h, hnat] at h1
private theorem utf8DfaStep5_eq (b : UInt8) :
    utf8DfaStep 5 (utf8ByteClass b) =
      if isUtf8Cont b && decide (b.toNat < 0xA0) then 2 else 1 := by
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b; have h1 := utf8DfaStep5_fin hi lo
  rwa [h, hnat] at h1
private theorem utf8DfaStep6_eq (b : UInt8) :
    utf8DfaStep 6 (utf8ByteClass b) =
      if isUtf8Cont b && decide (0x90 ≤ b.toNat) then 3 else 1 := by
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b; have h1 := utf8DfaStep6_fin hi lo
  rwa [h, hnat] at h1
private theorem utf8DfaStep7_eq (b : UInt8) :
    utf8DfaStep 7 (utf8ByteClass b) = if isUtf8Cont b then 3 else 1 := by
  obtain ⟨hi, lo, h⟩ := u8_split_hi_lo b; have h1 := utf8DfaStep7_fin hi lo; rwa [h] at h1
private theorem utf8DfaStep8_eq (b : UInt8) :
    utf8DfaStep 8 (utf8ByteClass b) =
      if isUtf8Cont b && decide (b.toNat < 0x90) then 3 else 1 := by
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b; have h1 := utf8DfaStep8_fin hi lo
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
      simp [hge, Nat.not_lt]
  · by_cases h2 : b0.toNat = 0xED
    · simp only [h2, show ¬ (0xED < 0x80) by decide,
        show ¬ (0xC2 ≤ 0xED ∧ 0xED ≤ 0xDF) by decide, show (0xED = 0xE0) = False by decide,
        ↓reduceIte, utf8DfaStep5_eq]
      cases isUtf8Cont b1 <;> by_cases hlt : b1.toNat < 0xA0 <;>
        simp [hlt, Nat.not_le]
    · simp [n_not_lt_of_ge 0x80 hb0.1 rfl, n_not_le_of_ge 0xDF hb0.1 rfl, h1, h2,
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hb0.1 (Ne.symm h1)), hb0.2, utf8DfaStep3_eq]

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
      simp [hge, Nat.not_lt]
  · by_cases h2 : b0.toNat = 0xF4
    · simp only [h2, show ¬ (0xF4 < 0x80) by decide,
        show ¬ (0xC2 ≤ 0xF4 ∧ 0xF4 ≤ 0xDF) by decide, show (0xF4 = 0xE0) = False by decide,
        show (0xF4 = 0xED) = False by decide, show ¬ (0xE1 ≤ 0xF4 ∧ 0xF4 ≤ 0xEF) by decide,
        show (0xF4 = 0xF0) = False by decide, ↓reduceIte, utf8DfaStep8_eq]
      cases isUtf8Cont b1 <;> by_cases hlt : b1.toNat < 0x90 <;>
        simp [hlt, Nat.not_le]
    · simp [n_not_lt_of_ge 0x80 hb0.1 rfl, n_not_le_of_ge 0xDF hb0.1 rfl,
        n_ne_of_ge 0xE0 hb0.1 rfl, n_ne_of_ge 0xED hb0.1 rfl,
        n_not_le_of_ge 0xEF hb0.1 rfl, h1, h2,
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hb0.1 (Ne.symm h1)),
        Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hb0.2 h2), utf8DfaStep7_eq]

private theorem utf8DfaRun_eq_validUtf8_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → (utf8DfaRun 0 bs == 0) = validUtf8 bs
  | _, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, b0 :: rest, hlen => by
    have hfold1 : ∀ xs : List UInt8,
        List.foldl (fun s b => utf8DfaStep s (utf8ByteClass b)) 1 xs = 1 :=
      utf8DfaRun_state1
    have hrest : rest.length ≤ n := Nat.le_of_succ_le_succ hlen
    simp only [utf8DfaRun, List.foldl_cons]
    rw [validUtf8_cons]
    by_cases h1 : b0.toNat < 0x80
    · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 0 := by simp [utf8DfaStep0_eq b0, h1]
      rw [hs]; simp only [h1, ↓reduceIte]
      exact utf8DfaRun_eq_validUtf8_aux n rest hrest
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF
      · have hs : utf8DfaStep 0 (utf8ByteClass b0) = 2 := by simp [utf8DfaStep0_eq b0, h1, h2]
        rw [hs]; simp only [h2, and_self, ↓reduceIte]
        rcases rest with _ | ⟨b1, rest'⟩
        · simp
        · simp only [List.foldl_cons, utf8DfaStep2_eq b1]
          cases hc : isUtf8Cont b1
          · simp [hfold1 rest']
          · simpa [hc, utf8DfaRun] using
              utf8DfaRun_eq_validUtf8_aux n rest' (Nat.le_trans (Nat.le_succ _) hrest)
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
                · simp [h1, h2, he0, hed,
                    Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h3.1 (Ne.symm he0)), h3.2]
            rcases hs with hs | hs | hs <;> simp [hs]
          · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_2step b0 b1 h3]
            cases isUtf8Cont b1 && !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
              !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat) <;> rfl
          · simp only [List.foldl_cons, utf8DfaRun_2step b0 b1 h3]
            cases hcond : isUtf8Cont b1 && !decide (b0.toNat = 0xE0 ∧ b1.toNat < 0xA0) &&
              !decide (b0.toNat = 0xED ∧ 0xA0 ≤ b1.toNat)
            · simp only [Bool.false_eq_true, ↓reduceIte, utf8DfaStep_1_sink, hfold1 rest']
              rw [bool_and5_false hcond]; rfl
            · simp only [↓reduceIte, utf8DfaStep2_eq b2]
              simp only [Bool.and_eq_true] at hcond
              simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.true_and]
              cases hc2 : isUtf8Cont b2
              · simp [hfold1 rest']
              · simp only [↓reduceIte, Bool.true_and]
                simpa [utf8DfaRun] using utf8DfaRun_eq_validUtf8_aux n rest'
                  (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) hrest)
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
                  · simp [h1, h2, hf0, hf4, n_ne_of_ge 0xE0 h4.1 rfl,
                      n_ne_of_ge 0xED h4.1 rfl, n_not_le_of_ge 0xEF h4.1 rfl,
                      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h4.1 (Ne.symm hf0)),
                      Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h4.2 hf4)]
              rcases hs with hs | hs | hs <;> simp [hs]
            · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_3step b0 b1 h4]
              cases isUtf8Cont b1 && !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
                !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat) <;> rfl
            · simp only [List.foldl_cons, List.foldl_nil, utf8DfaRun_3step b0 b1 h4]
              cases isUtf8Cont b1 && !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
                !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)
              · simp [utf8DfaStep_1_sink]
              · simp only [↓reduceIte, utf8DfaStep3_eq b2]; cases isUtf8Cont b2 <;> rfl
            · simp only [List.foldl_cons, utf8DfaRun_3step b0 b1 h4]
              cases hcond : isUtf8Cont b1 && !decide (b0.toNat = 0xF0 ∧ b1.toNat < 0x90) &&
                !decide (b0.toNat = 0xF4 ∧ 0x90 ≤ b1.toNat)
              · simp only [Bool.false_eq_true, ↓reduceIte, utf8DfaStep_1_sink, hfold1 rest']
                rw [bool_and6_false hcond]; rfl
              · simp only [↓reduceIte, utf8DfaStep3_eq b2]
                simp only [Bool.and_eq_true] at hcond
                simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.true_and]
                cases hc2 : isUtf8Cont b2
                · simp [utf8DfaStep_1_sink, hfold1 rest']
                · simp only [↓reduceIte, utf8DfaStep2_eq b3, Bool.true_and]
                  cases hc3 : isUtf8Cont b3
                  · simp [hfold1 rest']
                  · simp only [↓reduceIte, Bool.true_and]
                    simpa [utf8DfaRun] using utf8DfaRun_eq_validUtf8_aux n rest'
                      (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
                        (Nat.le_succ _)) hrest)
          · simp only [h4, ↓reduceIte]
            have hneE0 : b0.toNat ≠ 0xE0 := fun h => h3 ⟨Nat.le_of_eq h.symm, h ▸ d_true rfl⟩
            have hneED : b0.toNat ≠ 0xED := fun h => h3 ⟨h ▸ d_true rfl, h ▸ d_true rfl⟩
            have hnotE : ¬ (0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF) := fun ⟨a, b⟩ =>
              h3 ⟨Nat.le_trans (d_true rfl) a, b⟩
            have hneF0 : b0.toNat ≠ 0xF0 := fun h => h4 ⟨Nat.le_of_eq h.symm, h ▸ d_true rfl⟩
            have hneF4 : b0.toNat ≠ 0xF4 := fun h => h4 ⟨h ▸ d_true rfl, Nat.le_of_eq h⟩
            have hnotF : ¬ (0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3) := fun ⟨a, b⟩ =>
              h4 ⟨Nat.le_trans (d_true rfl) a, Nat.le_trans b (d_true rfl)⟩
            have hs : utf8DfaStep 0 (utf8ByteClass b0) = 1 := by
              rw [utf8DfaStep0_eq b0]
              simp [h1, h2, hneE0, hneED, hnotE, hneF0, hneF4, hnotF]
            rw [hs, hfold1 rest]; rfl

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
    have hs : utf8DfaStep 0 (utf8ByteClass b) = 0 := by simp [utf8DfaStep0_eq b, h b (by simp)]
    simp only [utf8DfaRun, List.foldl_cons, hs]; exact ih (fun x hx => h x (by simp [hx]))
theorem validUtf8_ascii_prefix (xs ys : List UInt8) (h : ∀ b ∈ xs, b.toNat < 0x80) :
    validUtf8 (xs ++ ys) = validUtf8 ys := by
  rw [← validUtf8Dfa_eq_validUtf8, ← validUtf8Dfa_eq_validUtf8]
  simp only [validUtf8Dfa, utf8DfaRun_append, utf8DfaRun_ascii xs h]
private theorem c0Utf8ByteClass_fin (hi lo : Fin 16) :
    c0Utf8ByteClass (BitVec.ofNat 64 (16 * hi.val + lo.val)) =
      BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) := by decide +revert
/-- Equivalence of C0 register-packed `c0Utf8ByteClass` with `utf8ByteClass` (`<= std3`). -/
theorem c0Utf8ByteClass_eq (b : UInt8) :
    c0Utf8ByteClass (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (utf8ByteClass b) := by
  obtain ⟨hi, lo, h, hnat⟩ := u8_split_hi_lo_nat b
  have h1 := c0Utf8ByteClass_fin hi lo; rwa [h, hnat] at h1
private theorem c0Utf8DfaStep_fin (s : Fin 9) (c : Fin 12) :
    c0Utf8DfaStep (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) =
      BitVec.ofNat 64 (utf8DfaStep s.val c.val) := by decide +revert
/-- Equivalence of C0 register-packed `c0Utf8DfaStep` with `utf8DfaStep` (`<= std3`). -/
theorem c0Utf8DfaStep_eq {s c : Nat} (hs : s < 9) (hc : c < 12) :
    c0Utf8DfaStep (BitVec.ofNat 64 s) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (utf8DfaStep s c) :=
  c0Utf8DfaStep_fin ⟨s, hs⟩ ⟨c, hc⟩
theorem sliceRange_len (src : List UInt8) (lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ src.length) :
    (sliceRange src lo hi).length = hi - lo := by
  have _ := h1
  unfold sliceRange; rw [List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.sub_le_sub_right h2 lo)]
theorem sliceRange_len_add (src : List UInt8) (lo len : Nat) (h : lo + len ≤ src.length) :
    (sliceRange src lo (lo + len)).length = len := by
  rw [sliceRange_len src lo (lo + len) (Nat.le_add_right lo len) h, Nat.add_sub_cancel_left]
theorem sliceRange_succ (src : List UInt8) (lo j : Nat) (h : lo + j < src.length) :
    sliceRange src lo (lo + (j + 1)) = sliceRange src lo (lo + j) ++ [src[lo + j]'h] := by
  unfold sliceRange
  have hj : j < (src.drop lo).length := by
    rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm j lo ▸ h)
  have hd : src[lo + j]'h = (src.drop lo)[j]'hj := by simp
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd, List.take_add_one]; simp
theorem sliceRange_self_empty (src : List UInt8) (lo : Nat) : sliceRange src lo lo = [] := by
  simp [sliceRange]
theorem sliceRange_take_prefix (src : List UInt8) (n lo hi : Nat) (h : hi ≤ n) :
    sliceRange (src.take n) lo hi = sliceRange src lo hi := by
  unfold sliceRange
  rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right h lo)]
theorem sliceRange_1_drop (src : List UInt8) (n k : Nat) (_h1 : n ≤ src.length)
    (h2 : k ≤ n - 1) :
    sliceRange src 1 (1 + k) = ((src.take n).drop 1).take k := by
  unfold sliceRange
  rw [List.drop_take, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left h2]
theorem sliceRange_split (xs : List UInt8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    sliceRange xs a c = sliceRange xs a b ++ sliceRange xs b c := by
  unfold sliceRange
  have hsub : c - a = (b - a) + (c - b) := by
    rw [← Nat.sub_add_comm hab, Nat.add_comm b (c - b), Nat.sub_add_cancel hbc]
  rw [hsub, List.take_add, List.drop_drop, Nat.add_comm a (b - a), Nat.sub_add_cancel hab]

end

end LeanQbe.T.Examples.Codecs