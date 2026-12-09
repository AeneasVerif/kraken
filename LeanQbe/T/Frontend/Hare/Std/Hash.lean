/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Bytes

/-!
# Verified Hare Standard Library: `hash` Suite (`Hare.Std.Hash`)

Complete verified Hare Core PHOAS hash suite compiled via `ClosedModule.toT_ok` (`<= std3`,
`0` sorry, `0` unsafe, abort-free `A := fun _ _ => False`):
1. **`fnv32a`** — FNV-1a 32-bit hash (matches Hare's own Type-ID hash).
2. **`fnv64a`** — FNV-1a 64-bit hash.
3. **`adler32`** — RFC 1950 §9 Adler-32 checksum (mod `65521`).
4. **`crc32_ieee`** — IEEE 802.3 CRC-32 (reflected polynomial `0xEDB88320`).
5. **`crc64_iso`** — ISO 3309 CRC-64 (reflected polynomial `0xD800000000000000`,
   matching Hare `hash::crc64::ISO`).
6. **`siphash_2_4`** — Aumasson–Bernstein SipHash-2-4 keyed PRF (`siphash_2_4_spec`),
   pure wrapping 64-bit ARX rounds with zero lookup tables.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std.Hash

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open LeanQbe.T.Frontend.Hare.Std.Bytes
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Pure Mathematical Hash Specifications -/

/-- FNV-1a 32-bit single-byte update step. -/
def fnv32aStep (h : BitVec 32) (b : UInt8) : BitVec 32 :=
  (h ^^^ b.toBitVec.setWidth 32) * 0x01000193#32

/-- Pure specification of FNV-1a 32-bit hash. -/
def fnv32aSpec (bs : List UInt8) : BitVec 32 :=
  bs.foldl fnv32aStep 0x811c9dc5#32

/-- FNV-1a 64-bit single-byte update step. -/
def fnv64aStep (h : BitVec 64) (b : UInt8) : BitVec 64 :=
  (h ^^^ b.toBitVec.setWidth 64) * 0x00000100000001b3#64

/-- Pure specification of FNV-1a 64-bit hash. -/
def fnv64aSpec (bs : List UInt8) : BitVec 64 :=
  bs.foldl fnv64aStep 0xcbf29ce484222325#64

/-- RFC 1950 §9 Adler-32 single-byte state update `(s1, s2)`. -/
def adler32Step (st : BitVec 32 × BitVec 32) (b : UInt8) : BitVec 32 × BitVec 32 :=
  let s1 := (st.1 + b.toBitVec.setWidth 32) % 65521#32
  let s2 := (st.2 + s1) % 65521#32
  (s1, s2)

/-- Pure specification of RFC 1950 Adler-32 checksum. -/
def adler32Spec (bs : List UInt8) : BitVec 32 :=
  let st := bs.foldl adler32Step (1#32, 0#32)
  (st.2 <<< 16) ||| st.1

/-- One bit-shift step of reflected CRC-32 (IEEE 802.3 polynomial `0xEDB88320`). -/
def crc32BitStep (c : BitVec 32) : BitVec 32 :=
  if (c &&& 1#32) != 0#32 then (c >>> 1) ^^^ 0xEDB88320#32 else c >>> 1

/-- Iterate `crc32BitStep` `n` times. -/
def crc32Bits : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | n + 1, c => crc32Bits n (crc32BitStep c)

/-- Single-byte IEEE CRC-32 update step. -/
def crc32IeeeStep (crc : BitVec 32) (b : UInt8) : BitVec 32 :=
  crc32Bits 8 (crc ^^^ b.toBitVec.setWidth 32)

/-- Pure specification of IEEE 802.3 CRC-32. -/
def crc32IeeeSpec (bs : List UInt8) : BitVec 32 :=
  (bs.foldl crc32IeeeStep 0xFFFFFFFF#32) ^^^ 0xFFFFFFFF#32

/-- One bit-shift step of reflected CRC-64 (ISO 3309 polynomial `0xD800000000000000`). -/
def crc64BitStep (c : BitVec 64) : BitVec 64 :=
  if (c &&& 1#64) != 0#64 then (c >>> 1) ^^^ 0xD800000000000000#64 else c >>> 1

/-- Iterate `crc64BitStep` `n` times. -/
def crc64Bits : Nat → BitVec 64 → BitVec 64
  | 0, c => c
  | n + 1, c => crc64Bits n (crc64BitStep c)

/-- Single-byte ISO CRC-64 update step. -/
def crc64IsoStep (crc : BitVec 64) (b : UInt8) : BitVec 64 :=
  crc64Bits 8 (crc ^^^ b.toBitVec.setWidth 64)

/-- Pure specification of ISO 3309 CRC-64 (matching Hare `hash::crc64::ISO`). -/
def crc64IsoSpec (bs : List UInt8) : BitVec 64 :=
  (bs.foldl crc64IsoStep 0xFFFFFFFFFFFFFFFF#64) ^^^ 0xFFFFFFFFFFFFFFFF#64

/-- 64-bit left rotation by `k < 64` bits. -/
def rotl64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  (x <<< k) ||| (x >>> (64 - k))

/-- Internal 4-word SipHash state `(v0, v1, v2, v3)`. -/
abbrev SipState := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- Single Aumasson–Bernstein SipRound ARX permutation. -/
def sipRoundSpec (st : SipState) : SipState :=
  let (v0, v1, v2, v3) := st
  let v0 := v0 + v1
  let v1 := rotl64 v1 13 ^^^ v0
  let v0 := rotl64 v0 32
  let v2 := v2 + v3
  let v3 := rotl64 v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl64 v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl64 v1 17 ^^^ v2
  let v2 := rotl64 v2 32
  (v0, v1, v2, v3)

/-- Little-endian packing of `count` bytes from `bs` starting at `off` (used for 8-byte blocks
and tail blocks in SipHash-2-4). -/
def packLe64Aux (bs : List UInt8) (off : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | j + 1, acc =>
      let prev := packLe64Aux bs off j acc
      let b : BitVec 64 := (bs.getD (off + j) 0).toBitVec.setWidth 64
      prev ||| (b <<< (j * 8))

/-- Pack `count` bytes from `bs[off .. off + count)` in little-endian order into a `u64`. -/
def packLe64Spec (bs : List UInt8) (off count : Nat) : BitVec 64 :=
  packLe64Aux bs off count 0#64

/-- Absorb one 64-bit message word `w` with `c = 2` SipRounds. -/
def sipAbsorb2 (st : SipState) (w : BitVec 64) : SipState :=
  let (v0, v1, v2, v3) := st
  let st1 := sipRoundSpec (sipRoundSpec (v0, v1, v2, v3 ^^^ w))
  (st1.1 ^^^ w, st1.2.1, st1.2.2.1, st1.2.2.2)

/-- Absorb all full 8-byte little-endian blocks `0, 8, ..., 8*(n/8 - 1)`. -/
def sipBlocksSpec (bs : List UInt8) : Nat → SipState → SipState
  | 0, st => st
  | k + 1, st =>
      let prev := sipBlocksSpec bs k st
      sipAbsorb2 prev (packLe64Spec bs (k * 8) 8)

/-- Finalize SipHash-2-4 with `v2 ^= 0xFF` and `d = 4` SipRounds. -/
def sipFinalize4 (st : SipState) : BitVec 64 :=
  let st3 : SipState := (st.1, st.2.1, st.2.2.1 ^^^ 0xFF#64, st.2.2.2)
  let r4 := sipRoundSpec (sipRoundSpec (sipRoundSpec (sipRoundSpec st3)))
  r4.1 ^^^ r4.2.1 ^^^ r4.2.2.1 ^^^ r4.2.2.2

/-- Pure specification of Aumasson–Bernstein SipHash-2-4 (`c = 2`, `d = 4`). -/
def siphash24Spec (k0 k1 : BitVec 64) (bs : List UInt8) : BitVec 64 :=
  let init : SipState :=
    ( k0 ^^^ 0x736f6d6570736575#64
    , k1 ^^^ 0x646f72616e646f6d#64
    , k0 ^^^ 0x6c7967656e657261#64
    , k1 ^^^ 0x7465646279746573#64
    )
  let nBlocks := bs.length / 8
  let st1 := sipBlocksSpec bs nBlocks init
  let rem := bs.length % 8
  let b : BitVec 64 :=
    ((BitVec.ofNat 64 bs.length &&& 0xFF#64) <<< 56) ||| packLe64Spec bs (nBlocks * 8) rem
  sipFinalize4 (sipAbsorb2 st1 b)

/-! ## 2. Hare Core PHOAS Hash Module (`hashMod`) -/

/-- Tuple type for internal SipHash state `(u64, u64, u64, u64)`. -/
abbrev SipStateTy : HareTy := .tuple [.u64, .u64, .u64, .u64]

/-- Export signatures of `hashMod`. -/
abbrev hashExports : List FnSig :=
  [ ([.slice .u8], .u32)
  , ([.slice .u8], .u64)
  , ([.slice .u8], .u32)
  , ([.slice .u8], .u32)
  , ([.slice .u8], .u64)
  , ([.u64, .u64, .slice .u8], .u64)
  ]

/-- 64-bit left rotation function body `rotl64(x, k)` (`1 ≤ k ≤ 63`). -/
def rotl64Body {V L F} : Tup V [.u64, .u64] → Expr V L F .u64 .u64
  | (x, k, ()) =>
      bitOr (.var x <<ₕ .var k) (.var x >>ₕ (u64 64#64 -ₕ .var k))

def fnv32aBody {V L F} : Tup V [.slice .u8] → Expr V L F .u32 .u32
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.mkTuple (.cons (size 0#64) (.cons (u32 0x811c9dc5#32) .nil)))
        fun _ lBrk st =>
          letₕ i := .projTuple .here (.var st);
          letₕ h := .projTuple (.there .here) (.var st);
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ b := .cast (.intCast .u8 .u32) (.sliceIndex (.var s) (.var i));
            letₕ h' := bitXor (.var h) (.var b) *ₕ u32 0x01000193#32;
            .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var h') .nil))
          elseₕ
            Expr.break_ lBrk (.var h)

def fnv64aBody {V L F} : Tup V [.slice .u8] → Expr V L F .u64 .u64
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.mkTuple (.cons (size 0#64) (.cons (u64 0xcbf29ce484222325#64) .nil)))
        fun _ lBrk st =>
          letₕ i := .projTuple .here (.var st);
          letₕ h := .projTuple (.there .here) (.var st);
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ b := .cast (.intCast .u8 .u64) (.sliceIndex (.var s) (.var i));
            letₕ h' := bitXor (.var h) (.var b) *ₕ u64 0x00000100000001b3#64;
            .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var h') .nil))
          elseₕ
            Expr.break_ lBrk (.var h)

def adler32Body {V L F} : Tup V [.slice .u8] → Expr V L F .u32 .u32
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.mkTuple (.cons (size 0#64) (.cons (u32 1#32) (.cons (u32 0#32) .nil))))
        fun _ lBrk st =>
          letₕ i := .projTuple .here (.var st);
          letₕ s1 := .projTuple (.there .here) (.var st);
          letₕ s2 := .projTuple (.there (.there .here)) (.var st);
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ b := .cast (.intCast .u8 .u32) (.sliceIndex (.var s) (.var i));
            letₕ s1' := (.var s1 +ₕ .var b) %ₕ u32 65521#32;
            letₕ s2' := (.var s2 +ₕ .var s1') %ₕ u32 65521#32;
            .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var s1') (.cons (.var s2') .nil)))
          elseₕ
            Expr.break_ lBrk (bitOr (.var s2 <<ₕ u32 16#32) (.var s1))

def crc32ByteBody {V L F} : Tup V [.u32, .u8] → Expr V L F .u32 .u32
  | (crc, b, ()) =>
      letₕ c0 := bitXor (.var crc) (.cast (.intCast .u8 .u32) (.var b));
      .loop (.mkTuple (.cons (u32 0#32) (.cons (.var c0) .nil)))
        fun _ lBrk st =>
          letₕ k := .projTuple .here (.var st);
          letₕ c := .projTuple (.there .here) (.var st);
          ifₕ (.var k <ₕ u32 8#32) thenₕ
            letₕ shr1 := .var c >>ₕ u32 1#32;
            letₕ c' :=
              ifₕ (bitAnd (.var c) (u32 1#32) !=ₕ u32 0#32) thenₕ
                bitXor (.var shr1) (u32 0xEDB88320#32)
              elseₕ
                .var shr1;
            .mkTuple (.cons (.var k +ₕ u32 1#32) (.cons (.var c') .nil))
          elseₕ
            Expr.break_ lBrk (.var c)

def crc32IeeeBody {V L F} (fByte : F [.u32, .u8] .u32) :
    Tup V [.slice .u8] → Expr V L F .u32 .u32
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.mkTuple (.cons (size 0#64) (.cons (u32 0xFFFFFFFF#32) .nil)))
        fun _ lBrk st =>
          letₕ i := .projTuple .here (.var st);
          letₕ crc := .projTuple (.there .here) (.var st);
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ b := .sliceIndex (.var s) (.var i);
            letₕ crc' := call2 fByte (.var crc) (.var b);
            .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var crc') .nil))
          elseₕ
            Expr.break_ lBrk (bitXor (.var crc) (u32 0xFFFFFFFF#32))

def crc64ByteBody {V L F} : Tup V [.u64, .u8] → Expr V L F .u64 .u64
  | (crc, b, ()) =>
      letₕ c0 := bitXor (.var crc) (.cast (.intCast .u8 .u64) (.var b));
      .loop (.mkTuple (.cons (u32 0#32) (.cons (.var c0) .nil)))
        fun _ lBrk st =>
          letₕ k := .projTuple .here (.var st);
          letₕ c := .projTuple (.there .here) (.var st);
          ifₕ (.var k <ₕ u32 8#32) thenₕ
            letₕ shr1 := .var c >>ₕ u64 1#64;
            letₕ c' :=
              ifₕ (bitAnd (.var c) (u64 1#64) !=ₕ u64 0#64) thenₕ
                bitXor (.var shr1) (u64 0xD800000000000000#64)
              elseₕ
                .var shr1;
            .mkTuple (.cons (.var k +ₕ u32 1#32) (.cons (.var c') .nil))
          elseₕ
            Expr.break_ lBrk (.var c)

def crc64IsoBody {V L F} (fByte : F [.u64, .u8] .u64) :
    Tup V [.slice .u8] → Expr V L F .u64 .u64
  | (s, ()) =>
      letₕ n := .sliceLen (.var s);
      .loop (.mkTuple (.cons (size 0#64) (.cons (u64 0xFFFFFFFFFFFFFFFF#64) .nil)))
        fun _ lBrk st =>
          letₕ i := .projTuple .here (.var st);
          letₕ crc := .projTuple (.there .here) (.var st);
          ifₕ (.var i <ₕ .var n) thenₕ
            letₕ b := .sliceIndex (.var s) (.var i);
            letₕ crc' := call2 fByte (.var crc) (.var b);
            .mkTuple (.cons (.var i +ₕ size 1#64) (.cons (.var crc') .nil))
          elseₕ
            Expr.break_ lBrk (bitXor (.var crc) (u64 0xFFFFFFFFFFFFFFFF#64))

def packLe64Body {V L F} : Tup V [.slice .u8, .size, .size] → Expr V L F .u64 .u64
  | (s, off, cnt, ()) =>
      .loop (.mkTuple (.cons (size 0#64) (.cons (u64 0#64) .nil)))
        fun _ lBrk st =>
          letₕ j := .projTuple .here (.var st);
          letₕ acc := .projTuple (.there .here) (.var st);
          ifₕ (.var j <ₕ .var cnt) thenₕ
            letₕ idx := .var off +ₕ .var j;
            letₕ b := .cast (.intCast .u8 .u64) (.sliceIndex (.var s) (.var idx));
            letₕ sh := .var j *ₕ size 8#64;
            letₕ acc' := bitOr (.var acc) (.var b <<ₕ .var sh);
            .mkTuple (.cons (.var j +ₕ size 1#64) (.cons (.var acc') .nil))
          elseₕ
            Expr.break_ lBrk (.var acc)

def sipRoundBody {V L F} (fRotl : F [.u64, .u64] .u64) :
    Tup V [.u64, .u64, .u64, .u64] → Expr V L F SipStateTy SipStateTy
  | (v0, v1, v2, v3, ()) =>
      letₕ a0 := .var v0 +ₕ .var v1;
      letₕ r1 := call2 fRotl (.var v1) (u64 13#64);
      letₕ a1 := bitXor (.var r1) (.var a0);
      letₕ b0 := call2 fRotl (.var a0) (u64 32#64);
      letₕ a2 := .var v2 +ₕ .var v3;
      letₕ r3 := call2 fRotl (.var v3) (u64 16#64);
      letₕ a3 := bitXor (.var r3) (.var a2);
      letₕ c0 := .var b0 +ₕ .var a3;
      letₕ r3' := call2 fRotl (.var a3) (u64 21#64);
      letₕ b3 := bitXor (.var r3') (.var c0);
      letₕ b2 := .var a2 +ₕ .var a1;
      letₕ r1' := call2 fRotl (.var a1) (u64 17#64);
      letₕ b1 := bitXor (.var r1') (.var b2);
      letₕ c2 := call2 fRotl (.var b2) (u64 32#64);
      .mkTuple (.cons (.var c0) (.cons (.var b1) (.cons (.var c2) (.cons (.var b3) .nil))))

def sipAbsorb2Body {V L F} (fRound : F [.u64, .u64, .u64, .u64] SipStateTy) :
    Tup V [.u64, .u64, .u64, .u64, .u64] → Expr V L F SipStateTy SipStateTy
  | (v0, v1, v2, v3, w, ()) =>
      letₕ v3' := bitXor (.var v3) (.var w);
      letₕ r1 := .call fRound
        (.cons (.var v0) (.cons (.var v1) (.cons (.var v2) (.cons (.var v3') .nil))));
      letₕ r2 := .call fRound
        (.cons (.projTuple .here (.var r1))
          (.cons (.projTuple (.there .here) (.var r1))
            (.cons (.projTuple (.there (.there .here)) (.var r1))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r1)) .nil))));
      letₕ nv0 := bitXor (.projTuple .here (.var r2)) (.var w);
      .mkTuple (.cons (.var nv0)
        (.cons (.projTuple (.there .here) (.var r2))
          (.cons (.projTuple (.there (.there .here)) (.var r2))
            (.cons (.projTuple (.there (.there (.there .here))) (.var r2)) .nil))))

def sipFinalize4Body {V L F} (fRound : F [.u64, .u64, .u64, .u64] SipStateTy) :
    Tup V [.u64, .u64, .u64, .u64] → Expr V L F .u64 .u64
  | (f0, f1, f2In, f3, ()) =>
      letₕ f2 := bitXor (.var f2In) (u64 0xFF#64);
      letₕ r1 := .call fRound
        (.cons (.var f0) (.cons (.var f1) (.cons (.var f2) (.cons (.var f3) .nil))));
      letₕ r2 := .call fRound
        (.cons (.projTuple .here (.var r1))
          (.cons (.projTuple (.there .here) (.var r1))
            (.cons (.projTuple (.there (.there .here)) (.var r1))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r1)) .nil))));
      letₕ r3 := .call fRound
        (.cons (.projTuple .here (.var r2))
          (.cons (.projTuple (.there .here) (.var r2))
            (.cons (.projTuple (.there (.there .here)) (.var r2))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r2)) .nil))));
      letₕ r4 := .call fRound
        (.cons (.projTuple .here (.var r3))
          (.cons (.projTuple (.there .here) (.var r3))
            (.cons (.projTuple (.there (.there .here)) (.var r3))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r3)) .nil))));
      bitXor
        (bitXor (.projTuple .here (.var r4)) (.projTuple (.there .here) (.var r4)))
        (bitXor (.projTuple (.there (.there .here)) (.var r4))
          (.projTuple (.there (.there (.there .here))) (.var r4)))

def siphash24Body {V L F}
    (fPack : F [.slice .u8, .size, .size] .u64)
    (fAbsorb : F [.u64, .u64, .u64, .u64, .u64] SipStateTy)
    (fFinal : F [.u64, .u64, .u64, .u64] .u64) :
    Tup V [.u64, .u64, .slice .u8] → Expr V L F .u64 .u64
  | (k0, k1, s, ()) =>
      letₕ n := .sliceLen (.var s);
      letₕ fullLen := .var n -ₕ (.var n %ₕ size 8#64);
      letₕ i0 := bitXor (.var k0) (u64 0x736f6d6570736575#64);
      letₕ i1 := bitXor (.var k1) (u64 0x646f72616e646f6d#64);
      letₕ i2 := bitXor (.var k0) (u64 0x6c7967656e657261#64);
      letₕ i3 := bitXor (.var k1) (u64 0x7465646279746573#64);
      letₕ stAfterBlocks :=
        .loop (.mkTuple (.cons (size 0#64)
            (.cons (.var i0) (.cons (.var i1) (.cons (.var i2) (.cons (.var i3) .nil))))))
          fun _ lBrk st =>
            letₕ off := .projTuple .here (.var st);
            letₕ v0 := .projTuple (.there .here) (.var st);
            letₕ v1 := .projTuple (.there (.there .here)) (.var st);
            letₕ v2 := .projTuple (.there (.there (.there .here))) (.var st);
            letₕ v3 := .projTuple (.there (.there (.there (.there .here)))) (.var st);
            ifₕ (.var off <ₕ .var fullLen) thenₕ
              letₕ w := call3 fPack (.var s) (.var off) (size 8#64);
              letₕ nxt := .call fAbsorb
                (.cons (.var v0) (.cons (.var v1)
                  (.cons (.var v2) (.cons (.var v3) (.cons (.var w) .nil)))));
              .mkTuple (.cons (.var off +ₕ size 8#64)
                (.cons (.projTuple .here (.var nxt))
                  (.cons (.projTuple (.there .here) (.var nxt))
                    (.cons (.projTuple (.there (.there .here)) (.var nxt))
                      (.cons (.projTuple (.there (.there (.there .here))) (.var nxt)) .nil)))))
            elseₕ
              Expr.break_ lBrk
                (.mkTuple (.cons (.var v0) (.cons (.var v1) (.cons (.var v2)
                  (.cons (.var v3) .nil)))));
      letₕ rem := .var n -ₕ .var fullLen;
      letₕ tailLow := call3 fPack (.var s) (.var fullLen) (.var rem);
      letₕ nU64 := .cast (.intCast .size .u64) (.var n);
      letₕ lenByte := bitAnd (.var nU64) (u64 0xFF#64) <<ₕ u64 56#64;
      letₕ b := bitOr (.var lenByte) (.var tailLow);
      letₕ stTail := .call fAbsorb
        (.cons (.projTuple .here (.var stAfterBlocks))
          (.cons (.projTuple (.there .here) (.var stAfterBlocks))
            (.cons (.projTuple (.there (.there .here)) (.var stAfterBlocks))
              (.cons (.projTuple (.there (.there (.there .here))) (.var stAfterBlocks))
                (.cons (.var b) .nil)))));
      .call fFinal
        (.cons (.projTuple .here (.var stTail))
          (.cons (.projTuple (.there .here) (.var stTail))
            (.cons (.projTuple (.there (.there .here)) (.var stTail))
              (.cons (.projTuple (.there (.there (.there .here))) (.var stTail)) .nil))))

/-- Verified Hare Core `hash` stdlib module (`fnv32a`, `fnv64a`, `adler32`, `crc32_ieee`,
`crc64_iso`, `siphash_2_4`). -/
def hashMod : ClosedModule hashExports :=
  fun _ _ _ =>
    .letFn (as := [.slice .u8]) (r := .u32) "fnv32a" fnv32aBody fun fFnv32 =>
    .letFn (as := [.slice .u8]) (r := .u64) "fnv64a" fnv64aBody fun fFnv64 =>
    .letFn (as := [.slice .u8]) (r := .u32) "adler32" adler32Body fun fAdler =>
    .letFn (as := [.u32, .u8]) (r := .u32) "crc32_byte" crc32ByteBody fun fCrc32Byte =>
    .letFn (as := [.slice .u8]) (r := .u32) "crc32_ieee" (crc32IeeeBody fCrc32Byte) fun fCrc32 =>
    .letFn (as := [.u64, .u8]) (r := .u64) "crc64_byte" crc64ByteBody fun fCrc64Byte =>
    .letFn (as := [.slice .u8]) (r := .u64) "crc64_iso" (crc64IsoBody fCrc64Byte) fun fCrc64 =>
    .letFn (as := [.slice .u8, .size, .size]) (r := .u64) "pack_le64" packLe64Body fun fPack =>
    .letFn (as := [.u64, .u64]) (r := .u64) "rotl64" rotl64Body fun fRotl =>
    .letFn (as := [.u64, .u64, .u64, .u64]) (r := SipStateTy) "sipround"
      (sipRoundBody fRotl) fun fRnd =>
    .letFn (as := [.u64, .u64, .u64, .u64, .u64]) (r := SipStateTy) "sip_absorb2"
      (sipAbsorb2Body fRnd) fun fAbsorb =>
    .letFn (as := [.u64, .u64, .u64, .u64]) (r := .u64) "sip_finalize4"
      (sipFinalize4Body fRnd) fun fFinal =>
    .letFn (as := [.u64, .u64, .slice .u8]) (r := .u64) "siphash_2_4"
      (siphash24Body fPack fAbsorb fFinal) fun fSip =>
    .export_ (fFnv32, fFnv64, fAdler, fCrc32, fCrc64, fSip, ())

/-- Compiled `LeanQbe.T.Module` for `hashMod`. -/
def hashTMod : LeanQbe.T.Module := hashMod.toT

/-! ## 3. Exported Function Specifications (Total Abort-Freedom `A := False`) -/

def fnv32aSpecFn : FnSpec [.slice .u8] .u32 :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (fnv32aSpec bs) m

def fnv64aSpecFn : FnSpec [.slice .u8] .u64 :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (fnv64aSpec bs) m

def adler32SpecFn : FnSpec [.slice .u8] .u32 :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (adler32Spec bs) m

def crc32IeeeSpecFn : FnSpec [.slice .u8] .u32 :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (crc32IeeeSpec bs) m

def crc64IsoSpecFn : FnSpec [.slice .u8] .u64 :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (crc64IsoSpec bs) m

def siphash24SpecFn : FnSpec [.u64, .u64, .slice .u8] .u64 :=
  fun (k0, k1, s, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop), sliceBytes s bs R m ∧ Q (siphash24Spec k0 k1 bs) m

def packLe64SpecFn : FnSpec [.slice .u8, .size, .size] .u64 :=
  fun (s, off, cnt, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      sliceBytes s bs R m ∧
      cnt.toNat ≤ 8 ∧
      off.toNat + cnt.toNat ≤ bs.length ∧
      Q (packLe64Spec bs off.toNat cnt.toNat) m

def rotl64SpecFn : FnSpec [.u64, .u64] .u64 :=
  fun (x, k, ()) m Q _ =>
    0 < k.toNat ∧ k.toNat < 64 ∧ Q (rotl64 x k.toNat) m

def sipValToTuple (st : SipState) : ValTuple [.u64, .u64, .u64, .u64] :=
  (st.1, st.2.1, st.2.2.1, st.2.2.2, ())

def sipRoundSpecFn : FnSpec [.u64, .u64, .u64, .u64] SipStateTy :=
  fun (v0, v1, v2, v3, ()) m Q _ => Q (sipValToTuple (sipRoundSpec (v0, v1, v2, v3))) m

def sipAbsorb2SpecFn : FnSpec [.u64, .u64, .u64, .u64, .u64] SipStateTy :=
  fun (v0, v1, v2, v3, w, ()) m Q _ => Q (sipValToTuple (sipAbsorb2 (v0, v1, v2, v3) w)) m

def sipFinalize4SpecFn : FnSpec [.u64, .u64, .u64, .u64] .u64 :=
  fun (v0, v1, v2, v3, ()) m Q _ => Q (sipFinalize4 (v0, v1, v2, v3)) m

/-- Combined export specification tuple for `hashMod`. -/
def hashSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) hashExports :=
  ( fnv32aSpecFn
  , fnv64aSpecFn
  , adler32SpecFn
  , crc32IeeeSpecFn
  , crc64IsoSpecFn
  , siphash24SpecFn
  , ()
  )

end

/-! ## 4. Helper Specs, Well-Formedness, & WP Proofs (`<= std3`) -/

private def crc32ByteSpecFn : FnSpec [.u32, .u8] .u32 :=
  fun (crc, b, ()) m Q _ => Q (crc32IeeeStep crc (UInt8.ofBitVec b)) m

private def crc64ByteSpecFn : FnSpec [.u64, .u8] .u64 :=
  fun (crc, b, ()) m Q _ => Q (crc64IsoStep crc (UInt8.ofBitVec b)) m

private theorem foldl_take_succ {α : Type} (step : α → UInt8 → α) (init : α)
    (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (bs.take (i + 1)).foldl step init = step ((bs.take i).foldl step init) bs[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

local macro "hare_mem_zip" : tactic =>
  `(tactic| (dsimp only [Tup.zip]; repeat (first | exact .head _ | apply List.Mem.tail)))

local macro "hare_mem_elem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | apply List.Mem.tail)))

private theorem crc32Bits_succ (n : Nat) (c : BitVec 32) :
    crc32Bits (n + 1) c = crc32Bits n (crc32BitStep c) := rfl

private theorem crc64Bits_succ (n : Nat) (c : BitVec 64) :
    crc64Bits (n + 1) c = crc64Bits n (crc64BitStep c) := rfl

private theorem packLe64Aux_zero (bs : List UInt8) (off : Nat) (acc : BitVec 64) :
    packLe64Aux bs off 0 acc = acc := rfl

private theorem packLe64Aux_succ (bs : List UInt8) (off j : Nat) (acc : BitVec 64) :
    packLe64Aux bs off (j + 1) acc =
      packLe64Aux bs off j acc ||| ((bs.getD (off + j) 0).toBitVec.setWidth 64 <<< (j * 8)) :=
  rfl

private theorem sipBlocksSpec_zero (bs : List UInt8) (st : SipState) :
    sipBlocksSpec bs 0 st = st := rfl

private theorem sipBlocksSpec_succ (bs : List UInt8) (k : Nat) (st : SipState) :
    sipBlocksSpec bs (k + 1) st =
      sipAbsorb2 (sipBlocksSpec bs k st) (packLe64Spec bs (k * 8) 8) := rfl

private theorem rotl64Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {Gf : FnCtx F₁ F₂} (xs₁ : Tup V₁ [.u64, .u64]) (xs₂ : Tup V₂ [.u64, .u64]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (rotl64Body xs₁) (rotl64Body xs₂) := by
  rcases xs₁ with ⟨x₁, k₁, ⟨⟩⟩; rcases xs₂ with ⟨x₂, k₂, ⟨⟩⟩
  unfold rotl64Body; hare_wf

private theorem fnv32aBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {Gf : FnCtx F₁ F₂} (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (fnv32aBody xs₁) (fnv32aBody xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold fnv32aBody; hare_wf

private theorem fnv64aBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {Gf : FnCtx F₁ F₂} (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (fnv64aBody xs₁) (fnv64aBody xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold fnv64aBody; hare_wf

private theorem adler32Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    {Gf : FnCtx F₁ F₂} (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (adler32Body xs₁) (adler32Body xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold adler32Body; hare_wf

private theorem crc32ByteBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.u32, .u8]) (xs₂ : Tup V₂ [.u32, .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (crc32ByteBody xs₁) (crc32ByteBody xs₂) := by
  rcases xs₁ with ⟨c₁, b₁, ⟨⟩⟩; rcases xs₂ with ⟨c₂, b₂, ⟨⟩⟩
  unfold crc32ByteBody; hare_wf

private theorem crc32IeeeBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u32, .u8] .u32} {f₂ : F₂ [.u32, .u8] .u32}
    (hf : ⟨([.u32, .u8], .u32), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (crc32IeeeBody f₁ xs₁) (crc32IeeeBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold crc32IeeeBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by hare_mem_zip))) (fun _ _ =>
    Expr.Wf.loop (Expr.Wf.mkTuple (.cons (.const _) (.cons (.const _) .nil)))
      (fun _ _ _ _ _ _ =>
        Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
          Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
            Expr.Wf.if_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip)))
              (Expr.Wf.let_ (Expr.Wf.sliceIndex (.var (by hare_mem_zip))
                  (.var (by hare_mem_zip)))
                (fun _ _ =>
                  Expr.Wf.let_ (Expr.Wf.call hf
                      (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil)))
                    (fun _ _ =>
                      Expr.Wf.mkTuple (.cons (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _))
                        (.cons (.var (by hare_mem_zip)) .nil)))))
              (Expr.Wf.jump (by hare_mem_elem)
                (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)))))))

private theorem crc64ByteBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.u64, .u8]) (xs₂ : Tup V₂ [.u64, .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (crc64ByteBody xs₁) (crc64ByteBody xs₂) := by
  rcases xs₁ with ⟨c₁, b₁, ⟨⟩⟩; rcases xs₂ with ⟨c₂, b₂, ⟨⟩⟩
  unfold crc64ByteBody; hare_wf

private theorem crc64IsoBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u64, .u8] .u64} {f₂ : F₂ [.u64, .u8] .u64}
    (hf : ⟨([.u64, .u8], .u64), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.slice .u8]) (xs₂ : Tup V₂ [.slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (crc64IsoBody f₁ xs₁) (crc64IsoBody f₂ xs₂) := by
  rcases xs₁ with ⟨s₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, ⟨⟩⟩
  unfold crc64IsoBody
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by hare_mem_zip))) (fun _ _ =>
    Expr.Wf.loop (Expr.Wf.mkTuple (.cons (.const _) (.cons (.const _) .nil)))
      (fun _ _ _ _ _ _ =>
        Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
          Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
            Expr.Wf.if_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip)))
              (Expr.Wf.let_ (Expr.Wf.sliceIndex (.var (by hare_mem_zip))
                  (.var (by hare_mem_zip)))
                (fun _ _ =>
                  Expr.Wf.let_ (Expr.Wf.call hf
                      (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil)))
                    (fun _ _ =>
                      Expr.Wf.mkTuple (.cons (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _))
                        (.cons (.var (by hare_mem_zip)) .nil)))))
              (Expr.Wf.jump (by hare_mem_elem)
                (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)))))))

private theorem packLe64Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    (xs₁ : Tup V₁ [.slice .u8, .size, .size]) (xs₂ : Tup V₂ [.slice .u8, .size, .size]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf (packLe64Body xs₁) (packLe64Body xs₂) := by
  rcases xs₁ with ⟨s₁, o₁, c₁, ⟨⟩⟩; rcases xs₂ with ⟨s₂, o₂, c₂, ⟨⟩⟩
  unfold packLe64Body; hare_wf

private theorem sipRoundBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fr₁ : F₁ [.u64, .u64] .u64} {fr₂ : F₂ [.u64, .u64] .u64}
    (hfr : ⟨([.u64, .u64], .u64), fr₁, fr₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.u64, .u64, .u64, .u64]) (xs₂ : Tup V₂ [.u64, .u64, .u64, .u64]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (sipRoundBody fr₁ xs₁) (sipRoundBody fr₂ xs₂) := by
  rcases xs₁ with ⟨a₁, b₁, c₁, d₁, ⟨⟩⟩; rcases xs₂ with ⟨a₂, b₂, c₂, d₂, ⟨⟩⟩
  unfold sipRoundBody
  refine Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))
    (fun _ _ =>
  Expr.Wf.mkTuple (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
    (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil))))))))))))))))))

private theorem sipAbsorb2Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u64, .u64, .u64, .u64] SipStateTy}
    {f₂ : F₂ [.u64, .u64, .u64, .u64] SipStateTy}
    (hf : ⟨([.u64, .u64, .u64, .u64], SipStateTy), f₁, f₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.u64, .u64, .u64, .u64, .u64])
    (xs₂ : Tup V₂ [.u64, .u64, .u64, .u64, .u64]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (sipAbsorb2Body f₁ xs₁) (sipAbsorb2Body f₂ xs₂) := by
  rcases xs₁ with ⟨a₁, b₁, c₁, d₁, w₁, ⟨⟩⟩; rcases xs₂ with ⟨a₂, b₂, c₂, d₂, w₂, ⟨⟩⟩
  unfold sipAbsorb2Body
  refine Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip)))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hf (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
    (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil))))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hf
    (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
        (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
          (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) .nil))))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
    (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.mkTuple (.cons (.var (by hare_mem_zip))
    (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
        (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) .nil))))))))

private theorem sipFinalize4Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fr₁ : F₁ [.u64, .u64, .u64, .u64] SipStateTy}
    {fr₂ : F₂ [.u64, .u64, .u64, .u64] SipStateTy}
    (hfr : ⟨([.u64, .u64, .u64, .u64], SipStateTy), fr₁, fr₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.u64, .u64, .u64, .u64]) (xs₂ : Tup V₂ [.u64, .u64, .u64, .u64]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (sipFinalize4Body fr₁ xs₁) (sipFinalize4Body fr₂ xs₂) := by
  rcases xs₁ with ⟨a₁, b₁, c₁, d₁, ⟨⟩⟩; rcases xs₂ with ⟨a₂, b₂, c₂, d₂, ⟨⟩⟩
  unfold sipFinalize4Body
  have callRnd : ∀ {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
      {r₁ : V₁ SipStateTy} {r₂ : V₂ SipStateTy},
      ⟨SipStateTy, r₁, r₂⟩ ∈ Gv →
      Expr.Wf (retTy := .u64) Gv Gl Gf
        (.call fr₁ (.cons (.projTuple .here (.var r₁))
          (.cons (.projTuple (.there .here) (.var r₁))
            (.cons (.projTuple (.there (.there .here)) (.var r₁))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r₁)) .nil)))))
        (.call fr₂ (.cons (.projTuple .here (.var r₂))
          (.cons (.projTuple (.there .here) (.var r₂))
            (.cons (.projTuple (.there (.there .here)) (.var r₂))
              (.cons (.projTuple (.there (.there (.there .here))) (.var r₂)) .nil))))) :=
    fun hr => Expr.Wf.call hfr (.cons (Expr.Wf.projTuple _ (.var hr))
      (.cons (Expr.Wf.projTuple _ (.var hr))
        (.cons (Expr.Wf.projTuple _ (.var hr)) (.cons (Expr.Wf.projTuple _ (.var hr)) .nil))))
  refine Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfr (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
    (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil))))) (fun _ _ =>
  Expr.Wf.let_ (callRnd (by hare_mem_zip)) (fun _ _ =>
  Expr.Wf.let_ (callRnd (by hare_mem_zip)) (fun _ _ =>
  Expr.Wf.let_ (callRnd (by hare_mem_zip)) (fun _ _ =>
  Expr.Wf.binop _
    (Expr.Wf.binop _ (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (Expr.Wf.projTuple _ (.var (by hare_mem_zip))))
    (Expr.Wf.binop _ (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))))))))

private theorem siphash24Body_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {Gf : FnCtx F₁ F₂}
    {fp₁ : F₁ [.slice .u8, .size, .size] .u64} {fp₂ : F₂ [.slice .u8, .size, .size] .u64}
    {fa₁ : F₁ [.u64, .u64, .u64, .u64, .u64] SipStateTy}
    {fa₂ : F₂ [.u64, .u64, .u64, .u64, .u64] SipStateTy}
    {ff₁ : F₁ [.u64, .u64, .u64, .u64] .u64} {ff₂ : F₂ [.u64, .u64, .u64, .u64] .u64}
    (hfp : ⟨([.slice .u8, .size, .size], .u64), fp₁, fp₂⟩ ∈ Gf)
    (hfa : ⟨([.u64, .u64, .u64, .u64, .u64], SipStateTy), fa₁, fa₂⟩ ∈ Gf)
    (hff : ⟨([.u64, .u64, .u64, .u64], .u64), ff₁, ff₂⟩ ∈ Gf)
    (xs₁ : Tup V₁ [.u64, .u64, .slice .u8]) (xs₂ : Tup V₂ [.u64, .u64, .slice .u8]) :
    Expr.Wf (Tup.zip xs₁ xs₂) ([] : LblCtx L₁ L₂) Gf
      (siphash24Body fp₁ fa₁ ff₁ xs₁) (siphash24Body fp₂ fa₂ ff₂ xs₂) := by
  rcases xs₁ with ⟨k0₁, k1₁, s₁, ⟨⟩⟩; rcases xs₂ with ⟨k0₂, k1₂, s₂, ⟨⟩⟩
  unfold siphash24Body
  refine Expr.Wf.let_ (Expr.Wf.sliceLen (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip))
    (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.loop
    (Expr.Wf.mkTuple (.cons (.const _) (.cons (.var (by hare_mem_zip))
      (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
        (.cons (.var (by hare_mem_zip)) .nil))))))
    (fun _ _ _ _ _ _ =>
      Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
      Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
      Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
      Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
      Expr.Wf.let_ (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) (fun _ _ =>
      Expr.Wf.if_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip)))
        (Expr.Wf.let_ (Expr.Wf.call hfp (.cons (.var (by hare_mem_zip))
            (.cons (.var (by hare_mem_zip)) (.cons (.const _) .nil)))) (fun _ _ =>
          Expr.Wf.let_ (Expr.Wf.call hfa (.cons (.var (by hare_mem_zip))
            (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
              (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil))))))
            (fun _ _ =>
              Expr.Wf.mkTuple (.cons (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _))
                (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
                  (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
                    (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
                      (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) .nil))))))))
        (Expr.Wf.jump (by hare_mem_elem)
          (Expr.Wf.mkTuple (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip))
            (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil)))))))))))))
  (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfp (.cons (.var (by hare_mem_zip))
    (.cons (.var (by hare_mem_zip)) (.cons (.var (by hare_mem_zip)) .nil)))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.cast _ (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.const _)) (.const _))
    (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.binop _ (.var (by hare_mem_zip)) (.var (by hare_mem_zip))) (fun _ _ =>
  Expr.Wf.let_ (Expr.Wf.call hfa
    (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
        (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
          (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
            (.cons (.var (by hare_mem_zip)) .nil)))))) (fun _ _ =>
  Expr.Wf.call hff
    (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
      (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
        (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip)))
          (.cons (Expr.Wf.projTuple _ (.var (by hare_mem_zip))) .nil)))))))))))))))))

public theorem hashMod_wf : hashMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold hashMod
  refine Module.Wf.letFn _ fnv32aBody_wf fun _ _ => ?_
  refine Module.Wf.letFn _ fnv64aBody_wf fun _ _ => ?_
  refine Module.Wf.letFn _ adler32Body_wf fun _ _ => ?_
  refine Module.Wf.letFn _ crc32ByteBody_wf fun _ _ => ?_
  refine Module.Wf.letFn _ (crc32IeeeBody_wf (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.letFn _ crc64ByteBody_wf fun _ _ => ?_
  refine Module.Wf.letFn _ (crc64IsoBody_wf (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.letFn _ packLe64Body_wf fun _ _ => ?_
  refine Module.Wf.letFn _ rotl64Body_wf fun _ _ => ?_
  refine Module.Wf.letFn _ (sipRoundBody_wf (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.letFn _ (sipAbsorb2Body_wf (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.letFn _ (sipFinalize4Body_wf (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.letFn _
    (siphash24Body_wf (by hare_mem_elem) (by hare_mem_elem) (by hare_mem_elem)) fun _ _ => ?_
  refine Module.Wf.export_ ?_
  exact TRel.cons (by hare_mem_elem) (TRel.cons (by hare_mem_elem) (TRel.cons (by hare_mem_elem)
    (TRel.cons (by hare_mem_elem) (TRel.cons (by hare_mem_elem)
      (TRel.cons (by hare_mem_elem) .nil)))))

/-! ## 5. Per-Function WP Proofs (`A := False` Abort-Freedom) -/

private theorem fnv32aBody_wp :
    ∀ args m Q A, fnv32aSpecFn args m Q A → Func.wpBody fnv32aBody args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody fnv32aBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      Inv (i, (bs.take i.toNat).foldl fnv32aStep 0x811c9dc5#32, ()) m := by
    intro d
    induction d with
    | zero =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have htake : bs.take i.toNat = bs := List.take_of_length_le (by omega)
        dsimp only [fnv32aSpec] at hQ; rw [htake]; exact hQ
    | succ d ih =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, CastOp.wp,
          HareCmp.evalBits, evalIntCast, IntTy.isSigned]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, ?_⟩
        have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
        have hi' : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := foldl_take_succ fnv32aStep 0x811c9dc5#32 bs i.toNat (by omega)
        have hres := ih (i + 1#64) (by omega)
        dsimp only [fnv32aStep] at hstep; rw [hi', hstep] at hres; exact hres
  simpa only [BitVec.toNat_zero, List.take_zero, List.foldl_nil] using
    hinv bs.length 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem fnv64aBody_wp :
    ∀ args m Q A, fnv64aSpecFn args m Q A → Func.wpBody fnv64aBody args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody fnv64aBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      Inv (i, (bs.take i.toNat).foldl fnv64aStep 0xcbf29ce484222325#64, ()) m := by
    intro d
    induction d with
    | zero =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have htake : bs.take i.toNat = bs := List.take_of_length_le (by omega)
        dsimp only [fnv64aSpec] at hQ; rw [htake]; exact hQ
    | succ d ih =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, CastOp.wp,
          HareCmp.evalBits, evalIntCast, IntTy.isSigned]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, ?_⟩
        have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
        have hi' : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := foldl_take_succ fnv64aStep 0xcbf29ce484222325#64 bs i.toNat (by omega)
        have hres := ih (i + 1#64) (by omega)
        dsimp only [fnv64aStep] at hstep; rw [hi', hstep] at hres; exact hres
  simpa only [BitVec.toNat_zero, List.take_zero, List.foldl_nil] using
    hinv bs.length 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem adler32Body_wp :
    ∀ args m Q A, adler32SpecFn args m Q A → Func.wpBody adler32Body args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody adler32Body
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      let st := (bs.take i.toNat).foldl adler32Step (1#32, 0#32)
      Inv (i, st.1, st.2, ()) m := by
    intro d
    induction d with
    | zero =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits, shlWp,
          evalShlExact, IntTy.isSigned, IntTy.width, List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ r hr => ?_⟩
        have htake : bs.take i.toNat = bs := List.take_of_length_le (by omega)
        have hrEq : r = ((bs.take i.toNat).foldl adler32Step (1#32, 0#32)).2 <<< 16 :=
          hr (by decide)
        rw [hrEq]
        dsimp only [adler32Spec] at hQ; rw [htake]; exact hQ
    | succ d ih =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, CastOp.wp,
          HareCmp.evalBits, remWp, evalIntCast, IntTy.isSigned]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, by decide, by decide, ?_⟩
        have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
        have hi' : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := foldl_take_succ adler32Step (1#32, 0#32) bs i.toNat (by omega)
        have hres := ih (i + 1#64) (by omega)
        dsimp only [adler32Step] at hstep; rw [hi', hstep] at hres; exact hres
  simpa only [BitVec.toNat_zero, List.take_zero, List.foldl_nil] using
    hinv bs.length 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem crc32ByteBody_wp :
    ∀ args m Q A, crc32ByteSpecFn args m Q A → Func.wpBody crc32ByteBody args m Q A := by
  rintro ⟨crc, b, ⟨⟩⟩ m Q A hQ
  dsimp only [crc32ByteSpecFn] at hQ
  unfold Func.wpBody crc32ByteBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    evalIntCast, IntTy.isSigned]
  intro Inv hclosed
  have hinv : ∀ d (k : BitVec 32) (hkd : k.toNat + d = 8) (c : BitVec 32),
      Q (crc32Bits d c) m → Inv (k, c, ()) m := by
    intro d
    induction d with
    | zero =>
        intro k hkd c hqc
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ k.toNat < (8#32 : BitVec 32).toNat := by
          rw [show (8#32 : BitVec 32).toNat = 8 by decide]; omega
        have hult : k.ult 8#32 = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        exact ⟨fun h => absurd h (by rw [hult]; decide), fun _ => hqc⟩
    | succ d ih =>
        intro k hkd c hqc
        apply hclosed
        simp only [vt_get_here, vt_get_there,
          HareCmp.evalBits, shrWp, evalShrExact, IntTy.isSigned, IntTy.width]
        have hlt : k.toNat < (8#32 : BitVec 32).toNat := by
          rw [show (8#32 : BitVec 32).toNat = 8 by decide]; omega
        have hult : k.ult 8#32 = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ r hr => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        have hrEq : r = c >>> 1 := hr (by decide)
        subst hrEq
        have hk' : (k + 1#32).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro hne
          have hbit : ((c &&& 1#32) != 0#32) = true := hne
          refine ih (k + 1#32) (by omega) ((c >>> 1) ^^^ 0xEDB88320#32) ?_
          rw [crc32Bits_succ] at hqc; dsimp only [crc32BitStep] at hqc
          simp only [hbit, ↓reduceIte] at hqc; exact hqc
        · intro heq
          have hbit : ((c &&& 1#32) != 0#32) = false := heq
          refine ih (k + 1#32) (by omega) (c >>> 1) ?_
          rw [crc32Bits_succ] at hqc; dsimp only [crc32BitStep] at hqc
          simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hqc; exact hqc
  exact hinv 8 0#32 (by rw [BitVec.toNat_zero, Nat.zero_add]) _
    (by dsimp only [crc32IeeeStep] at hQ ⊢; exact hQ)

private theorem crc32IeeeBody_wp :
    ∀ args m Q A, crc32IeeeSpecFn args m Q A →
      Func.wpBody (crc32IeeeBody crc32ByteSpecFn) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody crc32IeeeBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      Inv (i, (bs.take i.toNat).foldl crc32IeeeStep 0xFFFFFFFF#32, ()) m := by
    intro d
    induction d with
    | zero =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have htake : bs.take i.toNat = bs := List.take_of_length_le (by omega)
        dsimp only [crc32IeeeSpec] at hQ; rw [htake]; exact hQ
    | succ d ih =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, ?_⟩
        let nxt := crc32IeeeStep ((bs.take i.toNat).foldl crc32IeeeStep 0xFFFFFFFF#32)
          (bs[i.toNat]'(by omega))
        refine ⟨fun v m' => v = nxt ∧ m' = m, fun _ _ => False,
          ⟨rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
        have hi' : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := foldl_take_succ crc32IeeeStep 0xFFFFFFFF#32 bs i.toNat (by omega)
        have hres := ih (i + 1#64) (by omega)
        dsimp only [nxt]; rw [hi', hstep] at hres; exact hres
  simpa only [BitVec.toNat_zero, List.take_zero, List.foldl_nil] using
    hinv bs.length 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem crc64ByteBody_wp :
    ∀ args m Q A, crc64ByteSpecFn args m Q A → Func.wpBody crc64ByteBody args m Q A := by
  rintro ⟨crc, b, ⟨⟩⟩ m Q A hQ
  dsimp only [crc64ByteSpecFn] at hQ
  unfold Func.wpBody crc64ByteBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup, BinOp.wp, CastOp.wp,
    evalIntCast, IntTy.isSigned]
  intro Inv hclosed
  have hinv : ∀ d (k : BitVec 32) (hkd : k.toNat + d = 8) (c : BitVec 64),
      Q (crc64Bits d c) m → Inv (k, c, ()) m := by
    intro d
    induction d with
    | zero =>
        intro k hkd c hqc
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ k.toNat < (8#32 : BitVec 32).toNat := by
          rw [show (8#32 : BitVec 32).toNat = 8 by decide]; omega
        have hult : k.ult 8#32 = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        exact ⟨fun h => absurd h (by rw [hult]; decide), fun _ => hqc⟩
    | succ d ih =>
        intro k hkd c hqc
        apply hclosed
        simp only [vt_get_here, vt_get_there,
          HareCmp.evalBits, shrWp, evalShrExact, IntTy.isSigned, IntTy.width]
        have hlt : k.toNat < (8#32 : BitVec 32).toNat := by
          rw [show (8#32 : BitVec 32).toNat = 8 by decide]; omega
        have hult : k.ult 8#32 = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ r hr => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        have hrEq : r = c >>> 1 := hr (by decide)
        subst hrEq
        have hk' : (k + 1#32).toNat = k.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro hne
          have hbit : ((c &&& 1#64) != 0#64) = true := hne
          refine ih (k + 1#32) (by omega) ((c >>> 1) ^^^ 0xD800000000000000#64) ?_
          rw [crc64Bits_succ] at hqc; dsimp only [crc64BitStep] at hqc
          simp only [hbit, ↓reduceIte] at hqc; exact hqc
        · intro heq
          have hbit : ((c &&& 1#64) != 0#64) = false := heq
          refine ih (k + 1#32) (by omega) (c >>> 1) ?_
          rw [crc64Bits_succ] at hqc; dsimp only [crc64BitStep] at hqc
          simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hqc; exact hqc
  exact hinv 8 0#32 (by rw [BitVec.toNat_zero, Nat.zero_add]) _
    (by dsimp only [crc64IsoStep] at hQ ⊢; exact hQ)

private theorem crc64IsoBody_wp :
    ∀ args m Q A, crc64IsoSpecFn args m Q A →
      Func.wpBody (crc64IsoBody crc64ByteSpecFn) args m Q A := by
  rintro ⟨s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  unfold Func.wpBody crc64IsoBody
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (i : BitVec 64) (hid : i.toNat + d = bs.length),
      Inv (i, (bs.take i.toNat).foldl crc64IsoStep 0xFFFFFFFFFFFFFFFF#64, ()) m := by
    intro d
    induction d with
    | zero =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have htake : bs.take i.toNat = bs := List.take_of_length_le (by omega)
        dsimp only [crc64IsoSpec] at hQ; rw [htake]; exact hQ
    | succ d ih =>
        intro i hid
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits]
        have hlt : i.toNat < s.len.toNat := by omega
        have hult : i.ult s.len = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        simp only [hlt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hlt
        refine ⟨p, _, hp, hload, ?_⟩
        let nxt := crc64IsoStep ((bs.take i.toNat).foldl crc64IsoStep 0xFFFFFFFFFFFFFFFF#64)
          (bs[i.toNat]'(by omega))
        refine ⟨fun v m' => v = nxt ∧ m' = m, fun _ _ => False,
          ⟨rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
        have hi' : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hstep := foldl_take_succ crc64IsoStep 0xFFFFFFFFFFFFFFFF#64 bs i.toNat (by omega)
        have hres := ih (i + 1#64) (by omega)
        dsimp only [nxt]; rw [hi', hstep] at hres; exact hres
  simpa only [BitVec.toNat_zero, List.take_zero, List.foldl_nil] using
    hinv bs.length 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem packLe64Body_wp :
    ∀ args m Q A, packLe64SpecFn args m Q A → Func.wpBody packLe64Body args m Q A := by
  rintro ⟨s, off, cnt, ⟨⟩⟩ m Q A ⟨bs, R, hs, hcntLe, hoffCnt, hQ⟩
  have hlenS := hs.1
  have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  unfold Func.wpBody packLe64Body
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  intro Inv hclosed
  have hinv : ∀ d (j : BitVec 64) (hjd : j.toNat + d = cnt.toNat),
      Inv (j, packLe64Aux bs off.toNat j.toNat 0#64, ()) m := by
    intro d
    induction d with
    | zero =>
        intro j hjd
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, HareCmp.evalBits,
          List.length_nil, Nat.sub_zero, unwind]
        have hnlt : ¬ j.toNat < cnt.toNat := by omega
        have hult : j.ult cnt = false := by dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have hjEq : j.toNat = cnt.toNat := by omega
        dsimp only [packLe64Spec] at hQ; rw [hjEq]; exact hQ
    | succ d ih =>
        intro j hjd
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, BinOp.wp, CastOp.wp,
          HareCmp.evalBits, shlWp, evalShlExact, evalIntCast, IntTy.isSigned, IntTy.width]
        have hlt : j.toNat < cnt.toNat := by omega
        have hult : j.ult cnt = true := by dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        have hidxNat : (off + j).toNat = off.toNat + j.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by show off.toNat + j.toNat < 2 ^ 64; omega)]
        have hidxLt : (off + j).toNat < s.len.toNat := by omega
        simp only [hidxLt, ↓reduceIte]
        obtain ⟨p, hp, hload⟩ := sliceBytes_load hs hidxLt
        refine ⟨p, _, hp, hload, fun r hr => ?_⟩
        have hshNat : (j * 8#64).toNat = j.toNat * 8 := by
          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hrEq : r =
            (bs[(off + j).toNat]'(by omega)).toBitVec.setWidth 64 <<< (j.toNat * 8) := by
          have h1 := hr (by rw [hshNat]; omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hshNat] at h1
          exact h1
        rw [hrEq]
        have hj' : (j + 1#64).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega)]
        have hgetD : bs.getD (off.toNat + j.toNat) 0 = bs[(off + j).toNat]'(by omega) := by
          have h1 : bs.getD (off.toNat + j.toNat) 0 = bs[off.toNat + j.toNat]?.getD 0 := rfl
          rw [h1, List.getElem?_eq_getElem (by omega : off.toNat + j.toNat < bs.length),
            Option.getD_some]
          congr 1
          exact hidxNat.symm
        have hres := ih (j + 1#64) (by omega)
        have hstep : packLe64Aux bs off.toNat (j.toNat + 1) 0#64 =
            packLe64Aux bs off.toNat j.toNat 0#64 |||
              (bs[(off + j).toNat]'(by omega)).toBitVec.setWidth 64 <<< (j.toNat * 8) := by
          rw [packLe64Aux_succ, hgetD]
        rw [hj', hstep] at hres; exact hres
  simpa only [packLe64Aux_zero, BitVec.toNat_zero, Nat.zero_add] using
    hinv cnt.toNat 0#64 (by rw [BitVec.toNat_zero, Nat.zero_add])

private theorem rotl64Body_wp :
    ∀ args m Q A, rotl64SpecFn args m Q A → Func.wpBody rotl64Body args m Q A := by
  rintro ⟨x, k, ⟨⟩⟩ m Q A ⟨hk1, hk2, hQ⟩
  unfold Func.wpBody rotl64Body
  dsimp only [Expr.Wp, BinOp.wp, shlWp, shrWp, evalShlExact, evalShrExact,
    IntTy.isSigned, IntTy.width]
  intro r1 hr1 r2 hr2
  have hsub : (64#64 - k).toNat = 64 - k.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (64#64 : BitVec 64).toNat = 64 by decide]; omega)),
      show (64#64 : BitVec 64).toNat = 64 by decide]
  rw [hr1 hk2, hr2 (by rw [hsub]; omega), hsub]
  exact hQ

private theorem sipRoundBody_wp :
    ∀ args m Q A, sipRoundSpecFn args m Q A →
      Func.wpBody (sipRoundBody rotl64SpecFn) args m Q A := by
  rintro ⟨v0, v1, v2, v3, ⟨⟩⟩ m Q A hQ
  dsimp only [sipRoundSpecFn, sipRoundSpec, sipValToTuple] at hQ
  obtain ⟨a0, ha0⟩ : ∃ x, v0 + v1 = x := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, rotl64 v1 13 = x := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x, r1 ^^^ a0 = x := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ x, rotl64 a0 32 = x := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, v2 + v3 = x := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ x, rotl64 v3 16 = x := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x, r3 ^^^ a2 = x := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, b0 + a3 = x := ⟨_, rfl⟩
  obtain ⟨r3', hr3'⟩ : ∃ x, rotl64 a3 21 = x := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ x, r3' ^^^ c0 = x := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ x, a2 + a1 = x := ⟨_, rfl⟩
  obtain ⟨r1', hr1'⟩ : ∃ x, rotl64 a1 17 = x := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ x, r1' ^^^ b2 = x := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, rotl64 b2 32 = x := ⟨_, rfl⟩
  rw [ha0, hr1, ha1, hb0, ha2, hr3, ha3, hc0, hr3', hb3, hb2, hr1', hb1, hc2] at hQ
  unfold Func.wpBody sipRoundBody
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp]
  rw [ha0]
  refine ⟨fun v m' => v = r1 ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hr1]; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m1 ⟨rfl, hm1⟩; rw [hm1, ha1]
  refine ⟨fun v m' => v = b0 ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hb0]; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m2 ⟨rfl, hm2⟩; rw [hm2, ha2]
  refine ⟨fun v m' => v = r3 ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hr3]; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m3 ⟨rfl, hm3⟩; rw [hm3, ha3, hc0]
  refine ⟨fun v m' => v = r3' ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hr3']; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m4 ⟨rfl, hm4⟩; rw [hm4, hb3, hb2]
  refine ⟨fun v m' => v = r1' ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hr1']; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m5 ⟨rfl, hm5⟩; rw [hm5, hb1]
  refine ⟨fun v m' => v = c2 ∧ m' = m, fun _ _ => False,
    ⟨by decide, by decide, by rw [← hc2]; rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro _ m6 ⟨rfl, hm6⟩; rw [hm6]
  exact hQ

private theorem sipAbsorb2Body_wp :
    ∀ args m Q A, sipAbsorb2SpecFn args m Q A →
      Func.wpBody (sipAbsorb2Body sipRoundSpecFn) args m Q A := by
  rintro ⟨v0, v1, v2, v3, w, ⟨⟩⟩ m Q A hQ
  dsimp only [sipAbsorb2SpecFn, sipAbsorb2] at hQ
  obtain ⟨s1, hs1⟩ : ∃ s1, sipRoundSpec (v0, v1, v2, v3 ^^^ w) = s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, sipRoundSpec s1 = s2 := ⟨_, rfl⟩
  rw [hs1, hs2] at hQ
  unfold Func.wpBody sipAbsorb2Body
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp]
  refine ⟨fun r m' => r = sipValToTuple s1 ∧ m' = m, fun _ _ => False,
    ⟨by rw [hs1], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r1 m1 ⟨rfl, hm1⟩; rw [hm1]
  simp only [sipValToTuple]
  refine ⟨fun r m' => r = sipValToTuple s2 ∧ m' = m, fun _ _ => False,
    ⟨by simp only [vt_get_here, vt_get_there]; rw [hs2], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r2 m2 ⟨rfl, hm2⟩; rw [hm2]
  dsimp only [ValTuple.ofTup, sipValToTuple]
  exact hQ

private theorem sipFinalize4Body_wp :
    ∀ args m Q A, sipFinalize4SpecFn args m Q A →
      Func.wpBody (sipFinalize4Body sipRoundSpecFn) args m Q A := by
  rintro ⟨f0, f1, f2In, f3, ⟨⟩⟩ m Q A hQ
  dsimp only [sipFinalize4SpecFn, sipFinalize4] at hQ
  obtain ⟨s1, hs1⟩ : ∃ s1, sipRoundSpec (f0, f1, f2In ^^^ 0xFF#64, f3) = s1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, sipRoundSpec s1 = s2 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3, sipRoundSpec s2 = s3 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4, sipRoundSpec s3 = s4 := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4] at hQ
  unfold Func.wpBody sipFinalize4Body
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp]
  refine ⟨fun r m' => r = sipValToTuple s1 ∧ m' = m, fun _ _ => False,
    ⟨by rw [hs1], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r1 m1 ⟨rfl, hm1⟩; rw [hm1]
  simp only [sipValToTuple]
  refine ⟨fun r m' => r = sipValToTuple s2 ∧ m' = m, fun _ _ => False,
    ⟨by simp only [vt_get_here, vt_get_there]; rw [hs2], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r2 m2 ⟨rfl, hm2⟩; rw [hm2]
  simp only [sipValToTuple]
  refine ⟨fun r m' => r = sipValToTuple s3 ∧ m' = m, fun _ _ => False,
    ⟨by simp only [vt_get_here, vt_get_there]; rw [hs3], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r3 m3 ⟨rfl, hm3⟩; rw [hm3]
  simp only [sipValToTuple]
  refine ⟨fun r m' => r = sipValToTuple s4 ∧ m' = m, fun _ _ => False,
    ⟨by simp only [vt_get_here, vt_get_there]; rw [hs4], rfl⟩, ?_, fun _ _ h => h.elim⟩
  rintro r4 m4 ⟨rfl, hm4⟩; rw [hm4]
  simp only [sipValToTuple]
  rw [← BitVec.xor_assoc]
  exact hQ

private theorem siphash24Body_wp :
    ∀ args m Q A, siphash24SpecFn args m Q A →
      Func.wpBody (siphash24Body packLe64SpecFn sipAbsorb2SpecFn sipFinalize4SpecFn)
        args m Q A := by
  rintro ⟨k0, k1, s, ⟨⟩⟩ m Q A ⟨bs, R, hs, hQ⟩
  have hlenS := hs.1
  have hbound : bs.length < 2 ^ 64 := sliceBytes_len_lt hs
  obtain ⟨init, hinit⟩ : ∃ init : SipState,
      ( k0 ^^^ 0x736f6d6570736575#64
      , k1 ^^^ 0x646f72616e646f6d#64
      , k0 ^^^ 0x6c7967656e657261#64
      , k1 ^^^ 0x7465646279746573#64
      ) = init := ⟨_, rfl⟩
  have hremNat : (s.len % 8#64).toNat = bs.length % 8 := by
    rw [BitVec.toNat_umod, hlenS]; rfl
  have hfullNat : (s.len - s.len % 8#64).toNat = bs.length / 8 * 8 := by
    have hle : (s.len % 8#64).toNat ≤ s.len.toNat := by omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hlenS, hremNat]
    omega
  unfold Func.wpBody siphash24Body
  dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, remWp, IntTy.isSigned, ValTuple.ofTup]
  refine ⟨by decide, ?_⟩
  intro Inv hclosed
  have hinv : ∀ d (k : Nat) (hkd : k + d = bs.length / 8),
      let st := sipBlocksSpec bs k init
      Inv (BitVec.ofNat 64 (k * 8), st.1, st.2.1, st.2.2.1, st.2.2.2, ()) m := by
    intro d
    induction d with
    | zero =>
        intro k hkd
        apply hclosed
        dsimp only [vt_get_here, vt_get_there, CastOp.wp, HareCmp.evalBits,
          evalIntCast, shlWp, evalShlExact, IntTy.isSigned, IntTy.width,
          List.length_nil, Nat.sub_zero, unwind]
        have hkEq : k = bs.length / 8 := by omega
        have hoffNat : (BitVec.ofNat 64 (k * 8)).toNat = bs.length / 8 * 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hkEq]
        have hnlt : ¬ (BitVec.ofNat 64 (k * 8)).toNat < (s.len - s.len % 8#64).toNat := by omega
        have hult : (BitVec.ofNat 64 (k * 8)).ult (s.len - s.len % 8#64) = false := by
          dsimp only [BitVec.ult]; rw [decide_eq_false hnlt]
        refine ⟨fun h => absurd h (by rw [hult]; decide), fun _ => ?_⟩
        have htailRemNat : (s.len - (s.len - s.len % 8#64)).toNat = bs.length % 8 := by
          have hle : (s.len - s.len % 8#64).toNat ≤ s.len.toNat := by omega
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hlenS, hfullNat]
          omega
        obtain ⟨tailLow, htailLow⟩ :
            ∃ t, packLe64Spec bs (bs.length / 8 * 8) (bs.length % 8) = t := ⟨_, rfl⟩
        refine ⟨fun v m' => v = tailLow ∧ m' = m, fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
        · refine ⟨bs, R, hs, by omega, by omega, ?_, rfl⟩
          rw [hfullNat, htailRemNat, htailLow]
        · rintro vTail m1 ⟨hvTail, hm1⟩; rw [hvTail, hm1]
          intro rLen hrLen
          have hrLenEq : rLen = (s.len &&& 0xFF#64) <<< 56 := by
            have h1 := hrLen (by decide)
            simp only [Bool.false_eq_true, ↓reduceIte,
              show (56#64 : BitVec 64).toNat = 56 by decide] at h1
            exact h1
          rw [hrLenEq]
          have hlenBv : s.len = BitVec.ofNat 64 bs.length :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, hlenS])
          obtain ⟨bWord, hbWord⟩ :
              ∃ bW, ((BitVec.ofNat 64 bs.length &&& 0xFF#64) <<< 56) ||| tailLow = bW := ⟨_, rfl⟩
          obtain ⟨st1, hst1⟩ : ∃ st1, sipBlocksSpec bs (bs.length / 8) init = st1 := ⟨_, rfl⟩
          obtain ⟨st2, hst2⟩ : ∃ st2, sipAbsorb2 st1 bWord = st2 := ⟨_, rfl⟩
          dsimp only [siphash24Spec] at hQ
          rw [hinit, hst1, htailLow, hbWord, hst2] at hQ
          refine ⟨fun v m' => v = sipValToTuple st2 ∧ m' = m, fun _ _ => False,
            ⟨by rw [hkEq, hst1, hlenBv, hbWord, hst2], rfl⟩,
            ?_, fun _ _ h => h.elim⟩
          rintro vT m2 ⟨rfl, hm2⟩; rw [hm2]
          simp only [sipValToTuple]
          refine ⟨fun v m' => v = sipFinalize4 st2 ∧ m' = m, fun _ _ => False,
            ⟨rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
          rintro vF m3 ⟨rfl, hm3⟩; rw [hm3]
          exact hQ
    | succ d ih =>
        intro k hkd
        apply hclosed
        simp only [vt_get_here, vt_get_there, HareCmp.evalBits]
        have hoffNat : (BitVec.ofNat 64 (k * 8)).toNat = k * 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlt : (BitVec.ofNat 64 (k * 8)).toNat < (s.len - s.len % 8#64).toNat := by omega
        have hult : (BitVec.ofNat 64 (k * 8)).ult (s.len - s.len % 8#64) = true := by
          dsimp only [BitVec.ult]; rw [decide_eq_true hlt]
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hult]; decide)⟩
        obtain ⟨w, hw⟩ : ∃ w, packLe64Spec bs (k * 8) 8 = w := ⟨_, rfl⟩
        refine ⟨fun v m' => v = w ∧ m' = m, fun _ _ => False, ?_, ?_, fun _ _ h => h.elim⟩
        · refine ⟨bs, R, hs, by decide, ?_, ?_, rfl⟩
          · rw [hoffNat]; show k * 8 + (8#64 : BitVec 64).toNat ≤ bs.length
            rw [show (8#64 : BitVec 64).toNat = 8 by decide]; omega
          · rw [hoffNat]; exact hw
        · rintro vW m1 ⟨hvW, hm1⟩; rw [hvW, hm1]
          obtain ⟨stNext, hstNext⟩ : ∃ stN, sipAbsorb2 (sipBlocksSpec bs k init) w = stN :=
            ⟨_, rfl⟩
          refine ⟨fun v m' => v = sipValToTuple stNext ∧ m' = m, fun _ _ => False,
            ⟨by rw [hstNext], rfl⟩, ?_, fun _ _ h => h.elim⟩
          rintro vN m2 ⟨rfl, hm2⟩; rw [hm2]
          simp only [sipValToTuple]
          have hoffNext : BitVec.ofNat 64 (k * 8) + 8#64 = BitVec.ofNat 64 ((k + 1) * 8) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hoffNat, show (8#64 : BitVec 64).toNat = 8 by decide,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          have hres := ih (k + 1) (by omega)
          rw [hoffNext]
          rw [sipBlocksSpec_succ, hw, hstNext] at hres; exact hres
  have h0 := hinv (bs.length / 8) 0 (Nat.zero_add _)
  rw [sipBlocksSpec_zero] at h0
  simpa only [Nat.zero_mul, ← hinit] using h0

/-- **Headline SipHash-2-4 functional correctness & abort-freedom theorem (`<= std3`).** -/
public theorem siphash_2_4_spec :
    ∀ args m Q A, siphash24SpecFn args m Q A →
      Func.wpBody (siphash24Body packLe64SpecFn sipAbsorb2SpecFn sipFinalize4SpecFn)
        args m Q A :=
  siphash24Body_wp

public theorem hashMod_wp : hashMod.Wp hashSpecs := by
  unfold ClosedModule.Wp hashMod hashSpecs
  exact ⟨fnv32aSpecFn, fnv32aBody_wp,
    fnv64aSpecFn, fnv64aBody_wp,
    adler32SpecFn, adler32Body_wp,
    crc32ByteSpecFn, crc32ByteBody_wp,
    crc32IeeeSpecFn, crc32IeeeBody_wp,
    crc64ByteSpecFn, crc64ByteBody_wp,
    crc64IsoSpecFn, crc64IsoBody_wp,
    packLe64SpecFn, packLe64Body_wp,
    rotl64SpecFn, rotl64Body_wp,
    sipRoundSpecFn, sipRoundBody_wp,
    sipAbsorb2SpecFn, sipAbsorb2Body_wp,
    sipFinalize4SpecFn, sipFinalize4Body_wp,
    siphash24SpecFn, siphash24Body_wp,
    trel_fnSpec_refl _⟩

/-- **Headline `ClosedModule.toT_ok` theorem for `Hare.Std.Hash` (`<= std3`, abort-free).** -/
public theorem hashMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ hashTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        hashSpecs hashMod.exportSyms :=
  hashMod.toT_ok hashMod_wf hashMod_wp

end LeanQbe.T.Frontend.Hare.Std.Hash
