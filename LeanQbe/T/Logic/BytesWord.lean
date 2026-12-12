/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.BvBits
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# Canonical LE/BE Multi-Byte Word Codecs, `bswap`, & Store Fusion (`LeanQbe.T.Logic.BytesWord`)

Shared pure-kernel (`<= std3`, zero `public meta import`, zero recursive `@[expose] public def`
realizations) byte/word codec and `FrameCalc.Std.Bytes` store/load fusion toolkit:

1. **LE & BE `u16` / `u24` / `u32` / `u64` Byte-Slice <-> `BitVec` / `UInt*` Pack & Unpack**:
   * `byteOf`, `packU{16,24,32,64}{LE,BE}`, `u{16,24,32,64}ToBytes{LE,BE}`,
     `readU{16,24,32,64}{LE,BE}`, `writeU{16,24,32,64}{LE,BE}` with round-trip, length, and
     read-over-write (`self` / disjoint `ne`) theorems, plus `Int.toBytes` / `Int.ofBytes` bridges.
2. **`bswap16` / `bswap32` / `bswap64` Bridges**:
   * Involutivity, LE <-> BE pack/read/serialize equivalence, byte reversal, and C0 shift-mask
     normal forms.
3. **`bytesToWords32/64` <-> `wordsToBytes32/64` (LE & BE)**:
   * Non-recursive `(List.range ...).map` / `List.flatMap` word-slice views with round-trip,
     indexing, update, and `array` / `array64` <-> `bytes` separation-logic bridges.
4. **`FrameCalc.Std.Bytes` Multi-Byte Store/Load Fusion**:
   * One-shot collapse of sequential 1-byte stores and direct `i16`/`i32`/`i64` cell stores.
-/

set_option autoImplicit false

namespace LeanQbe.T.BytesWord

open LeanQbe.T
open LeanQbe.T.FC.Index64

/-! ## 1. Non-Recursive LE/BE `u16` / `u24` / `u32` / `u64` Pack, Unpack, & Slice Definitions -/

@[expose] public def byteOf {w : Nat} (v : BitVec w) (k : Nat) : UInt8 :=
  UInt8.ofBitVec ((v >>> (8 * k)).setWidth 8)

@[expose] public def u8Bv (w : Nat) (b : UInt8) : BitVec w :=
  b.toBitVec.setWidth w

@[expose] public def packU16LE (b0 b1 : UInt8) : BitVec 16 :=
  u8Bv 16 b0 ||| (u8Bv 16 b1 <<< 8)

@[expose] public def packU16BE (b0 b1 : UInt8) : BitVec 16 :=
  (u8Bv 16 b0 <<< 8) ||| u8Bv 16 b1

@[expose] public def packU24LE (b0 b1 b2 : UInt8) : BitVec 24 :=
  u8Bv 24 b0 ||| (u8Bv 24 b1 <<< 8) ||| (u8Bv 24 b2 <<< 16)

@[expose] public def packU24BE (b0 b1 b2 : UInt8) : BitVec 24 :=
  (u8Bv 24 b0 <<< 16) ||| (u8Bv 24 b1 <<< 8) ||| u8Bv 24 b2

@[expose] public def packU32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  u8Bv 32 b0 ||| (u8Bv 32 b1 <<< 8) ||| (u8Bv 32 b2 <<< 16) ||| (u8Bv 32 b3 <<< 24)

@[expose] public def packU32BE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (u8Bv 32 b0 <<< 24) ||| (u8Bv 32 b1 <<< 16) ||| (u8Bv 32 b2 <<< 8) ||| u8Bv 32 b3

@[expose] public def packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  u8Bv 64 b0 ||| (u8Bv 64 b1 <<< 8) ||| (u8Bv 64 b2 <<< 16) ||| (u8Bv 64 b3 <<< 24) |||
  (u8Bv 64 b4 <<< 32) ||| (u8Bv 64 b5 <<< 40) ||| (u8Bv 64 b6 <<< 48) ||| (u8Bv 64 b7 <<< 56)

@[expose] public def packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  (u8Bv 64 b0 <<< 56) ||| (u8Bv 64 b1 <<< 48) ||| (u8Bv 64 b2 <<< 40) ||| (u8Bv 64 b3 <<< 32) |||
  (u8Bv 64 b4 <<< 24) ||| (u8Bv 64 b5 <<< 16) ||| (u8Bv 64 b6 <<< 8) ||| u8Bv 64 b7

@[expose] public def packUInt16LE (b0 b1 : UInt8) : UInt16 := UInt16.ofBitVec (packU16LE b0 b1)
@[expose] public def packUInt16BE (b0 b1 : UInt8) : UInt16 := UInt16.ofBitVec (packU16BE b0 b1)
@[expose] public def packUInt32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofBitVec (packU32LE b0 b1 b2 b3)
@[expose] public def packUInt32BE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofBitVec (packU32BE b0 b1 b2 b3)
@[expose] public def packUInt64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofBitVec (packU64LE b0 b1 b2 b3 b4 b5 b6 b7)
@[expose] public def packUInt64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofBitVec (packU64BE b0 b1 b2 b3 b4 b5 b6 b7)

@[expose] public def u16ToBytesLE (v : BitVec 16) : List UInt8 := [byteOf v 0, byteOf v 1]
@[expose] public def u16ToBytesBE (v : BitVec 16) : List UInt8 := [byteOf v 1, byteOf v 0]

@[expose] public def u24ToBytesLE (v : BitVec 24) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2]
@[expose] public def u24ToBytesBE (v : BitVec 24) : List UInt8 :=
  [byteOf v 2, byteOf v 1, byteOf v 0]

@[expose] public def u32ToBytesLE (v : BitVec 32) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3]
@[expose] public def u32ToBytesBE (v : BitVec 32) : List UInt8 :=
  [byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0]

@[expose] public def u64ToBytesLE (v : BitVec 64) : List UInt8 :=
  [byteOf v 0, byteOf v 1, byteOf v 2, byteOf v 3,
   byteOf v 4, byteOf v 5, byteOf v 6, byteOf v 7]
@[expose] public def u64ToBytesBE (v : BitVec 64) : List UInt8 :=
  [byteOf v 7, byteOf v 6, byteOf v 5, byteOf v 4,
   byteOf v 3, byteOf v 2, byteOf v 1, byteOf v 0]

@[expose] public def readU16LE (bs : List UInt8) (off : Nat) : BitVec 16 :=
  packU16LE (bs.getD off 0) (bs.getD (off + 1) 0)
@[expose] public def readU16BE (bs : List UInt8) (off : Nat) : BitVec 16 :=
  packU16BE (bs.getD off 0) (bs.getD (off + 1) 0)

@[expose] public def readU24LE (bs : List UInt8) (off : Nat) : BitVec 24 :=
  packU24LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)
@[expose] public def readU24BE (bs : List UInt8) (off : Nat) : BitVec 24 :=
  packU24BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0)

@[expose] public def readU32LE (bs : List UInt8) (off : Nat) : BitVec 32 :=
  packU32LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
@[expose] public def readU32BE (bs : List UInt8) (off : Nat) : BitVec 32 :=
  packU32BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)

@[expose] public def readU64LE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  packU64LE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)
@[expose] public def readU64BE (bs : List UInt8) (off : Nat) : BitVec 64 :=
  packU64BE (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)

@[expose] public def writeU16LE (bs : List UInt8) (off : Nat) (v : BitVec 16) : List UInt8 :=
  (bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)
@[expose] public def writeU16BE (bs : List UInt8) (off : Nat) (v : BitVec 16) : List UInt8 :=
  (bs.set off (byteOf v 1)).set (off + 1) (byteOf v 0)

@[expose] public def writeU24LE (bs : List UInt8) (off : Nat) (v : BitVec 24) : List UInt8 :=
  ((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set (off + 2) (byteOf v 2)
@[expose] public def writeU24BE (bs : List UInt8) (off : Nat) (v : BitVec 24) : List UInt8 :=
  ((bs.set off (byteOf v 2)).set (off + 1) (byteOf v 1)).set (off + 2) (byteOf v 0)

@[expose] public def writeU32LE (bs : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  (((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set
    (off + 2) (byteOf v 2)).set (off + 3) (byteOf v 3)
@[expose] public def writeU32BE (bs : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  (((bs.set off (byteOf v 3)).set (off + 1) (byteOf v 2)).set
    (off + 2) (byteOf v 1)).set (off + 3) (byteOf v 0)

@[expose] public def writeU64LE (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  (((((((bs.set off (byteOf v 0)).set (off + 1) (byteOf v 1)).set
    (off + 2) (byteOf v 2)).set (off + 3) (byteOf v 3)).set
    (off + 4) (byteOf v 4)).set (off + 5) (byteOf v 5)).set
    (off + 6) (byteOf v 6)).set (off + 7) (byteOf v 7)
@[expose] public def writeU64BE (bs : List UInt8) (off : Nat) (v : BitVec 64) : List UInt8 :=
  (((((((bs.set off (byteOf v 7)).set (off + 1) (byteOf v 6)).set
    (off + 2) (byteOf v 5)).set (off + 3) (byteOf v 4)).set
    (off + 4) (byteOf v 3)).set (off + 5) (byteOf v 2)).set
    (off + 6) (byteOf v 1)).set (off + 7) (byteOf v 0)

@[expose] public def bswap16 (w : BitVec 16) : BitVec 16 :=
  packU16BE (byteOf w 0) (byteOf w 1)

@[expose] public def bswap32 (w : BitVec 32) : BitVec 32 :=
  packU32BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)

@[expose] public def bswap64 (w : BitVec 64) : BitVec 64 :=
  packU64BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
    (byteOf w 4) (byteOf w 5) (byteOf w 6) (byteOf w 7)

@[expose] public def bytesToWords32 (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length / 4)).map fun i => readU32LE bs (4 * i)

@[expose] public def wordsToBytes32 (ws : List (BitVec 32)) : List UInt8 :=
  ws.flatMap u32ToBytesLE

@[expose] public def bytesToWords32BE (bs : List UInt8) : List (BitVec 32) :=
  (List.range (bs.length / 4)).map fun i => readU32BE bs (4 * i)

@[expose] public def wordsToBytes32BE (ws : List (BitVec 32)) : List UInt8 :=
  ws.flatMap u32ToBytesBE

@[expose] public def bytesToWords64 (bs : List UInt8) : List (BitVec 64) :=
  (List.range (bs.length / 8)).map fun i => readU64LE bs (8 * i)

@[expose] public def wordsToBytes64 (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap u64ToBytesLE

@[expose] public def bytesToWords64BE (bs : List UInt8) : List (BitVec 64) :=
  (List.range (bs.length / 8)).map fun i => readU64BE bs (8 * i)

@[expose] public def wordsToBytes64BE (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap u64ToBytesBE

/-! ## 2. Pack / Unpack Round-Trip & `byteOf` Algebra -/

public section

@[simp, scoped grind =]
theorem byteOf_toBitVec {w : Nat} (v : BitVec w) (k : Nat) :
    (byteOf v k).toBitVec = (v >>> (8 * k)).setWidth 8 :=
  UInt8.toBitVec_ofBitVec _

theorem byteOf_eq_ofNat {w : Nat} (v : BitVec w) (k : Nat) :
    byteOf v k = UInt8.ofNat ((v.toNat >>> (8 * k)) % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [byteOf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

@[simp, scoped grind hom]
theorem u16ToBytesLE_length (v : BitVec 16) : (u16ToBytesLE v).length = 2 := rfl
@[simp, scoped grind hom]
theorem u16ToBytesBE_length (v : BitVec 16) : (u16ToBytesBE v).length = 2 := rfl
@[simp, scoped grind hom]
theorem u24ToBytesLE_length (v : BitVec 24) : (u24ToBytesLE v).length = 3 := rfl
@[simp, scoped grind hom]
theorem u24ToBytesBE_length (v : BitVec 24) : (u24ToBytesBE v).length = 3 := rfl
@[simp, scoped grind hom]
theorem u32ToBytesLE_length (v : BitVec 32) : (u32ToBytesLE v).length = 4 := rfl
@[simp, scoped grind hom]
theorem u32ToBytesBE_length (v : BitVec 32) : (u32ToBytesBE v).length = 4 := rfl
@[simp, scoped grind hom]
theorem u64ToBytesLE_length (v : BitVec 64) : (u64ToBytesLE v).length = 8 := rfl
@[simp, scoped grind hom]
theorem u64ToBytesBE_length (v : BitVec 64) : (u64ToBytesBE v).length = 8 := rfl

@[simp, scoped grind hom]
theorem writeU16LE_length (bs : List UInt8) (off : Nat) (v : BitVec 16) :
    (writeU16LE bs off v).length = bs.length := by simp [writeU16LE]
@[simp, scoped grind hom]
theorem writeU16BE_length (bs : List UInt8) (off : Nat) (v : BitVec 16) :
    (writeU16BE bs off v).length = bs.length := by simp [writeU16BE]
@[simp, scoped grind hom]
theorem writeU24LE_length (bs : List UInt8) (off : Nat) (v : BitVec 24) :
    (writeU24LE bs off v).length = bs.length := by simp [writeU24LE]
@[simp, scoped grind hom]
theorem writeU24BE_length (bs : List UInt8) (off : Nat) (v : BitVec 24) :
    (writeU24BE bs off v).length = bs.length := by simp [writeU24BE]
@[simp, scoped grind hom]
theorem writeU32LE_length (bs : List UInt8) (off : Nat) (v : BitVec 32) :
    (writeU32LE bs off v).length = bs.length := by simp [writeU32LE]
@[simp, scoped grind hom]
theorem writeU32BE_length (bs : List UInt8) (off : Nat) (v : BitVec 32) :
    (writeU32BE bs off v).length = bs.length := by simp [writeU32BE]
@[simp, scoped grind hom]
theorem writeU64LE_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64LE bs off v).length = bs.length := by simp [writeU64LE]
@[simp, scoped grind hom]
theorem writeU64BE_length (bs : List UInt8) (off : Nat) (v : BitVec 64) :
    (writeU64BE bs off v).length = bs.length := by simp [writeU64BE]

theorem packU16LE_byteOf (v : BitVec 16) : packU16LE (byteOf v 0) (byteOf v 1) = v := by
  dsimp only [packU16LE, u8Bv, byteOf]; c0_bv_bits

theorem packU16BE_byteOf (v : BitVec 16) : packU16BE (byteOf v 1) (byteOf v 0) = v := by
  dsimp only [packU16BE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU16LE (b0 b1 : UInt8) :
    byteOf (packU16LE b0 b1) 0 = b0 ∧ byteOf (packU16LE b0 b1) 1 = b1 := by
  dsimp only [packU16LE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU16BE (b0 b1 : UInt8) :
    byteOf (packU16BE b0 b1) 1 = b0 ∧ byteOf (packU16BE b0 b1) 0 = b1 := by
  dsimp only [packU16BE, u8Bv, byteOf]; c0_bv_bits

theorem packU24LE_byteOf (v : BitVec 24) :
    packU24LE (byteOf v 0) (byteOf v 1) (byteOf v 2) = v := by
  dsimp only [packU24LE, u8Bv, byteOf]; c0_bv_bits

theorem packU24BE_byteOf (v : BitVec 24) :
    packU24BE (byteOf v 2) (byteOf v 1) (byteOf v 0) = v := by
  dsimp only [packU24BE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU24LE (b0 b1 b2 : UInt8) :
    byteOf (packU24LE b0 b1 b2) 0 = b0 ∧
    byteOf (packU24LE b0 b1 b2) 1 = b1 ∧
    byteOf (packU24LE b0 b1 b2) 2 = b2 := by
  dsimp only [packU24LE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU24BE (b0 b1 b2 : UInt8) :
    byteOf (packU24BE b0 b1 b2) 2 = b0 ∧
    byteOf (packU24BE b0 b1 b2) 1 = b1 ∧
    byteOf (packU24BE b0 b1 b2) 0 = b2 := by
  dsimp only [packU24BE, u8Bv, byteOf]; c0_bv_bits

theorem packU32LE_byteOf (v : BitVec 32) :
    packU32LE (byteOf v 0) (byteOf v 1) (byteOf v 2) (byteOf v 3) = v := by
  dsimp only [packU32LE, u8Bv, byteOf]; c0_bv_bits

theorem packU32BE_byteOf (v : BitVec 32) :
    packU32BE (byteOf v 3) (byteOf v 2) (byteOf v 1) (byteOf v 0) = v := by
  dsimp only [packU32BE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU32LE (b0 b1 b2 b3 : UInt8) :
    byteOf (packU32LE b0 b1 b2 b3) 0 = b0 ∧
    byteOf (packU32LE b0 b1 b2 b3) 1 = b1 ∧
    byteOf (packU32LE b0 b1 b2 b3) 2 = b2 ∧
    byteOf (packU32LE b0 b1 b2 b3) 3 = b3 := by
  dsimp only [packU32LE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU32BE (b0 b1 b2 b3 : UInt8) :
    byteOf (packU32BE b0 b1 b2 b3) 3 = b0 ∧
    byteOf (packU32BE b0 b1 b2 b3) 2 = b1 ∧
    byteOf (packU32BE b0 b1 b2 b3) 1 = b2 ∧
    byteOf (packU32BE b0 b1 b2 b3) 0 = b3 := by
  dsimp only [packU32BE, u8Bv, byteOf]; c0_bv_bits

theorem packU64LE_byteOf (v : BitVec 64) :
    packU64LE (byteOf v 0) (byteOf v 1) (byteOf v 2) (byteOf v 3)
      (byteOf v 4) (byteOf v 5) (byteOf v 6) (byteOf v 7) = v := by
  dsimp only [packU64LE, u8Bv, byteOf]; c0_bv_bits

theorem packU64BE_byteOf (v : BitVec 64) :
    packU64BE (byteOf v 7) (byteOf v 6) (byteOf v 5) (byteOf v 4)
      (byteOf v 3) (byteOf v 2) (byteOf v 1) (byteOf v 0) = v := by
  dsimp only [packU64BE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    byteOf (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  dsimp only [packU64LE, u8Bv, byteOf]; c0_bv_bits

theorem byteOf_packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 7 = b0 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 6 = b1 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 5 = b2 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 4 = b3 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 3 = b4 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 2 = b5 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 1 = b6 ∧
    byteOf (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) 0 = b7 := by
  dsimp only [packU64BE, u8Bv, byteOf]; c0_bv_bits

@[simp, scoped grind =]
theorem readU16LE_u16ToBytesLE (v : BitVec 16) : readU16LE (u16ToBytesLE v) 0 = v :=
  packU16LE_byteOf v
@[simp, scoped grind =]
theorem readU16BE_u16ToBytesBE (v : BitVec 16) : readU16BE (u16ToBytesBE v) 0 = v :=
  packU16BE_byteOf v
@[simp, scoped grind =]
theorem readU24LE_u24ToBytesLE (v : BitVec 24) : readU24LE (u24ToBytesLE v) 0 = v :=
  packU24LE_byteOf v
@[simp, scoped grind =]
theorem readU24BE_u24ToBytesBE (v : BitVec 24) : readU24BE (u24ToBytesBE v) 0 = v :=
  packU24BE_byteOf v
@[simp, scoped grind =]
theorem readU32LE_u32ToBytesLE (v : BitVec 32) : readU32LE (u32ToBytesLE v) 0 = v :=
  packU32LE_byteOf v
@[simp, scoped grind =]
theorem readU32BE_u32ToBytesBE (v : BitVec 32) : readU32BE (u32ToBytesBE v) 0 = v :=
  packU32BE_byteOf v
@[simp, scoped grind =]
theorem readU64LE_u64ToBytesLE (v : BitVec 64) : readU64LE (u64ToBytesLE v) 0 = v :=
  packU64LE_byteOf v
@[simp, scoped grind =]
theorem readU64BE_u64ToBytesBE (v : BitVec 64) : readU64BE (u64ToBytesBE v) 0 = v :=
  packU64BE_byteOf v

/-! ## 3. `bswap16` / `bswap32` / `bswap64` Involutivity, LE <-> BE, & Shift-Mask Forms -/

theorem bswap16_packU16LE (b0 b1 : UInt8) : bswap16 (packU16LE b0 b1) = packU16BE b0 b1 := by
  obtain ⟨h0, h1⟩ := byteOf_packU16LE b0 b1
  simp only [bswap16, h0, h1]

theorem bswap16_packU16BE (b0 b1 : UInt8) : bswap16 (packU16BE b0 b1) = packU16LE b0 b1 := by
  obtain ⟨h1, h0⟩ := byteOf_packU16BE b0 b1
  unfold bswap16
  rw [h0, h1]
  exact BitVec.or_comm _ _

theorem bswap32_packU32LE (b0 b1 b2 b3 : UInt8) :
    bswap32 (packU32LE b0 b1 b2 b3) = packU32BE b0 b1 b2 b3 := by
  obtain ⟨h0, h1, h2, h3⟩ := byteOf_packU32LE b0 b1 b2 b3
  simp only [bswap32, h0, h1, h2, h3]

theorem bswap32_packU32BE (b0 b1 b2 b3 : UInt8) :
    bswap32 (packU32BE b0 b1 b2 b3) = packU32LE b0 b1 b2 b3 := by
  obtain ⟨h3, h2, h1, h0⟩ := byteOf_packU32BE b0 b1 b2 b3
  unfold bswap32
  rw [h0, h1, h2, h3]
  dsimp only [packU32BE, packU32LE, u8Bv]
  c0_bv_bits

theorem bswap64_packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswap64 (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) = packU64BE b0 b1 b2 b3 b4 b5 b6 b7 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := byteOf_packU64LE b0 b1 b2 b3 b4 b5 b6 b7
  simp only [bswap64, h0, h1, h2, h3, h4, h5, h6, h7]

theorem bswap64_packU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bswap64 (packU64BE b0 b1 b2 b3 b4 b5 b6 b7) = packU64LE b0 b1 b2 b3 b4 b5 b6 b7 := by
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ := byteOf_packU64BE b0 b1 b2 b3 b4 b5 b6 b7
  unfold bswap64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  dsimp only [packU64BE, packU64LE, u8Bv]
  c0_bv_bits

@[simp, scoped grind =]
theorem bswap16_bswap16 (w : BitVec 16) : bswap16 (bswap16 w) = w := by
  conv => lhs; arg 1; unfold bswap16
  rw [bswap16_packU16BE, packU16LE_byteOf]

@[simp, scoped grind =]
theorem bswap32_bswap32 (w : BitVec 32) : bswap32 (bswap32 w) = w := by
  conv => lhs; arg 1; unfold bswap32
  rw [bswap32_packU32BE, packU32LE_byteOf]

@[simp, scoped grind =]
theorem bswap64_bswap64 (w : BitVec 64) : bswap64 (bswap64 w) = w := by
  conv => lhs; arg 1; unfold bswap64
  rw [bswap64_packU64BE, packU64LE_byteOf]

theorem readU16BE_eq_bswap16_readU16LE (bs : List UInt8) (off : Nat) :
    readU16BE bs off = bswap16 (readU16LE bs off) :=
  (bswap16_packU16LE _ _).symm

theorem readU32BE_eq_bswap32_readU32LE (bs : List UInt8) (off : Nat) :
    readU32BE bs off = bswap32 (readU32LE bs off) :=
  (bswap32_packU32LE _ _ _ _).symm

theorem readU64BE_eq_bswap64_readU64LE (bs : List UInt8) (off : Nat) :
    readU64BE bs off = bswap64 (readU64LE bs off) :=
  (bswap64_packU64LE _ _ _ _ _ _ _ _).symm

theorem u32ToBytesBE_eq_u32ToBytesLE_bswap32 (w : BitVec 32) :
    u32ToBytesBE w = u32ToBytesLE (bswap32 w) := by
  obtain ⟨h3, h2, h1, h0⟩ := byteOf_packU32BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
  simp only [u32ToBytesBE, u32ToBytesLE, bswap32, h0, h1, h2, h3]

theorem u64ToBytesBE_eq_u64ToBytesLE_bswap64 (w : BitVec 64) :
    u64ToBytesBE w = u64ToBytesLE (bswap64 w) := by
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ :=
    byteOf_packU64BE (byteOf w 0) (byteOf w 1) (byteOf w 2) (byteOf w 3)
      (byteOf w 4) (byteOf w 5) (byteOf w 6) (byteOf w 7)
  simp only [u64ToBytesBE, u64ToBytesLE, bswap64, h0, h1, h2, h3, h4, h5, h6, h7]

theorem u32ToBytesBE_eq_reverse (w : BitVec 32) :
    u32ToBytesBE w = (u32ToBytesLE w).reverse := rfl

theorem u64ToBytesBE_eq_reverse (w : BitVec 64) :
    u64ToBytesBE w = (u64ToBytesLE w).reverse := rfl

theorem bswap16_eq_shifts (w : BitVec 16) :
    ((w &&& 0x00FF#16) <<< 8) ||| (w >>> 8) = bswap16 w := by
  dsimp only [bswap16, packU16BE, u8Bv, byteOf]; c0_bv_bits

theorem bswap32_eq_shifts (w : BitVec 32) :
    ((w &&& 0x000000FF#32) <<< 24) ||| ((w &&& 0x0000FF00#32) <<< 8) |||
      ((w >>> 8) &&& 0x0000FF00#32) ||| (w >>> 24) = bswap32 w := by
  dsimp only [bswap32, packU32BE, u8Bv, byteOf]; c0_bv_bits

theorem bswap64_eq_shifts (w : BitVec 64) :
    ((w &&& 0x00000000000000FF#64) <<< 56) |||
      ((w &&& 0x000000000000FF00#64) <<< 40) |||
      ((w &&& 0x0000000000FF0000#64) <<< 24) |||
      ((w &&& 0x00000000FF000000#64) <<< 8) |||
      ((w >>> 8) &&& 0x00000000FF000000#64) |||
      ((w >>> 24) &&& 0x0000000000FF0000#64) |||
      ((w >>> 40) &&& 0x000000000000FF00#64) |||
      (w >>> 56) = bswap64 w := by
  dsimp only [bswap64, packU64BE, u8Bv, byteOf]; c0_bv_bits

/-! ## 4. Read-Over-Write, Slice Round-Trips, & `Int.toBytes` / `FrameCalc.Std.Bytes` Bridges -/

theorem readU16LE_drop (bs : List UInt8) (off k : Nat) :
    readU16LE (bs.drop off) k = readU16LE bs (off + k) := by
  simp only [readU16LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU16BE_drop (bs : List UInt8) (off k : Nat) :
    readU16BE (bs.drop off) k = readU16BE bs (off + k) := by
  simp only [readU16BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU24LE_drop (bs : List UInt8) (off k : Nat) :
    readU24LE (bs.drop off) k = readU24LE bs (off + k) := by
  simp only [readU24LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU24BE_drop (bs : List UInt8) (off k : Nat) :
    readU24BE (bs.drop off) k = readU24BE bs (off + k) := by
  simp only [readU24BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU32LE_drop (bs : List UInt8) (off k : Nat) :
    readU32LE (bs.drop off) k = readU32LE bs (off + k) := by
  simp only [readU32LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU32BE_drop (bs : List UInt8) (off k : Nat) :
    readU32BE (bs.drop off) k = readU32BE bs (off + k) := by
  simp only [readU32BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU64LE_drop (bs : List UInt8) (off k : Nat) :
    readU64LE (bs.drop off) k = readU64LE bs (off + k) := by
  simp only [readU64LE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

theorem readU64BE_drop (bs : List UInt8) (off k : Nat) :
    readU64BE (bs.drop off) k = readU64BE bs (off + k) := by
  simp only [readU64BE, LeanQbe.T.FC.getD_drop, Nat.add_assoc]

@[scoped grind =]
theorem readU16LE_writeU16LE_self (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) : readU16LE (writeU16LE bs off v) off = v := by
  unfold readU16LE writeU16LE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU16LE_byteOf v

@[scoped grind =]
theorem readU16BE_writeU16BE_self (bs : List UInt8) (off : Nat) (v : BitVec 16)
    (hbnd : off + 2 ≤ bs.length) : readU16BE (writeU16BE bs off v) off = v := by
  unfold readU16BE writeU16BE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU16BE_byteOf v

@[scoped grind =]
theorem readU24LE_writeU24LE_self (bs : List UInt8) (off : Nat) (v : BitVec 24)
    (hbnd : off + 3 ≤ bs.length) : readU24LE (writeU24LE bs off v) off = v := by
  unfold readU24LE writeU24LE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by simp; omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU24LE_byteOf v

@[scoped grind =]
theorem readU24BE_writeU24BE_self (bs : List UInt8) (off : Nat) (v : BitVec 24)
    (hbnd : off + 3 ≤ bs.length) : readU24BE (writeU24BE bs off v) off = v := by
  unfold readU24BE writeU24BE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by simp; omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU24BE_byteOf v

@[scoped grind =]
theorem readU32LE_writeU32LE_self (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) : readU32LE (writeU32LE bs off v) off = v := by
  unfold readU32LE writeU32LE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp; omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by simp; omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU32LE_byteOf v

@[scoped grind =]
theorem readU32BE_writeU32BE_self (bs : List UInt8) (off : Nat) (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) : readU32BE (writeU32BE bs off v) off = v := by
  unfold readU32BE writeU32BE
  rw [FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), FC.Index64.list_getD_set_ne _ _ _ (by omega),
    list_getD_set_self _ _ _ _ (by simp; omega),
    FC.Index64.list_getD_set_ne _ _ _ (by omega), list_getD_set_self _ _ _ _ (by simp; omega),
    list_getD_set_self _ _ _ _ (by simp; omega)]
  exact packU32BE_byteOf v

theorem readU32LE_writeU32LE_disjoint (bs : List UInt8) {off1 off2 : Nat} (v : BitVec 32)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    readU32LE (writeU32LE bs off1 v) off2 = readU32LE bs off2 := by
  unfold readU32LE writeU32LE
  have step (k : Nat) (hk : k < 4) :
      ((((bs.set off1 (byteOf v 0)).set (off1 + 1) (byteOf v 1)).set
        (off1 + 2) (byteOf v 2)).set (off1 + 3) (byteOf v 3)).getD (off2 + k) 0 =
      bs.getD (off2 + k) 0 := by
    repeat rw [FC.Index64.list_getD_set_ne _ _ _ (by omega)]
  have s0 := step 0 (by omega); simp only [Nat.add_zero] at s0
  rw [s0, step 1 (by omega), step 2 (by omega), step 3 (by omega)]

@[scoped grind =]
theorem readU64LE_writeU64LE_self (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) : readU64LE (writeU64LE bs off v) off = v := by
  have get_k (k : Nat) (hk : k < 8) :
      (writeU64LE bs off v).getD (off + k) 0 = byteOf v k := by
    unfold writeU64LE
    simp only [LeanQbe.T.list_getD_set, List.length_set]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [show off < bs.length by omega, show off + 1 < bs.length by omega,
        show off + 2 < bs.length by omega, show off + 3 < bs.length by omega,
        show off + 4 < bs.length by omega, show off + 5 < bs.length by omega,
        show off + 6 < bs.length by omega, show off + 7 < bs.length by omega]
  have g0 := get_k 0 (by omega); simp only [Nat.add_zero] at g0
  unfold readU64LE
  rw [g0, get_k 1 (by omega), get_k 2 (by omega), get_k 3 (by omega),
    get_k 4 (by omega), get_k 5 (by omega), get_k 6 (by omega), get_k 7 (by omega)]
  exact packU64LE_byteOf v

@[scoped grind =]
theorem readU64BE_writeU64BE_self (bs : List UInt8) (off : Nat) (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) : readU64BE (writeU64BE bs off v) off = v := by
  have get_k (k : Nat) (hk : k < 8) :
      (writeU64BE bs off v).getD (off + k) 0 = byteOf v (7 - k) := by
    unfold writeU64BE
    simp only [LeanQbe.T.list_getD_set, List.length_set]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [show off < bs.length by omega, show off + 1 < bs.length by omega,
        show off + 2 < bs.length by omega, show off + 3 < bs.length by omega,
        show off + 4 < bs.length by omega, show off + 5 < bs.length by omega,
        show off + 6 < bs.length by omega, show off + 7 < bs.length by omega]
  have g0 := get_k 0 (by omega); simp only [Nat.add_zero] at g0
  unfold readU64BE
  rw [g0, get_k 1 (by omega), get_k 2 (by omega), get_k 3 (by omega),
    get_k 4 (by omega), get_k 5 (by omega), get_k 6 (by omega), get_k 7 (by omega)]
  exact packU64BE_byteOf v

theorem readU64LE_writeU64LE_disjoint (bs : List UInt8) {off1 off2 : Nat} (v : BitVec 64)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readU64LE (writeU64LE bs off1 v) off2 = readU64LE bs off2 := by
  have step (k : Nat) (hk : k < 8) :
      (writeU64LE bs off1 v).getD (off2 + k) 0 = bs.getD (off2 + k) 0 := by
    unfold writeU64LE
    repeat rw [FC.Index64.list_getD_set_ne _ _ _ (by omega)]
  have s0 := step 0 (by omega); simp only [Nat.add_zero] at s0
  unfold readU64LE
  rw [s0, step 1 (by omega), step 2 (by omega), step 3 (by omega),
    step 4 (by omega), step 5 (by omega), step 6 (by omega), step 7 (by omega)]

theorem u16ToBytesLE_readU16LE {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    u16ToBytesLE (readU16LE bs off) = (bs.drop off).take 2 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
  unfold readU16LE u16ToBytesLE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1]
  obtain ⟨e0, e1⟩ := byteOf_packU16LE bs[off] bs[off + 1]
  rw [e0, e1]

theorem u16ToBytesBE_readU16BE {bs : List UInt8} {off : Nat} (h : off + 2 ≤ bs.length) :
    u16ToBytesBE (readU16BE bs off) = (bs.drop off).take 2 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
  unfold readU16BE u16ToBytesBE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1]
  obtain ⟨e1, e0⟩ := byteOf_packU16BE bs[off] bs[off + 1]
  rw [e1, e0]

theorem u24ToBytesLE_readU24LE {bs : List UInt8} {off : Nat} (h : off + 3 ≤ bs.length) :
    u24ToBytesLE (readU24LE bs off) = (bs.drop off).take 3 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  unfold readU24LE u24ToBytesLE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1, list_getD_eq_getElem bs 0 h2]
  obtain ⟨e0, e1, e2⟩ := byteOf_packU24LE bs[off] bs[off + 1] bs[off + 2]
  rw [e0, e1, e2]

theorem u24ToBytesBE_readU24BE {bs : List UInt8} {off : Nat} (h : off + 3 ≤ bs.length) :
    u24ToBytesBE (readU24BE bs off) = (bs.drop off).take 3 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons, List.take_zero]
  unfold readU24BE u24ToBytesBE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1, list_getD_eq_getElem bs 0 h2]
  obtain ⟨e2, e1, e0⟩ := byteOf_packU24BE bs[off] bs[off + 1] bs[off + 2]
  rw [e2, e1, e0]

theorem u32ToBytesLE_readU32LE {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    u32ToBytesLE (readU32LE bs off) = (bs.drop off).take 4 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero]
  unfold readU32LE u32ToBytesLE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3]
  obtain ⟨e0, e1, e2, e3⟩ := byteOf_packU32LE bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
  rw [e0, e1, e2, e3]

theorem u32ToBytesBE_readU32BE {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    u32ToBytesBE (readU32BE bs off) = (bs.drop off).take 4 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero]
  unfold readU32BE u32ToBytesBE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3]
  obtain ⟨e3, e2, e1, e0⟩ := byteOf_packU32BE bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
  rw [e3, e2, e1, e0]

theorem u64ToBytesLE_readU64LE {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    u64ToBytesLE (readU64LE bs off) = (bs.drop off).take 8 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have h4 : off + 4 < bs.length := by omega
  have h5 : off + 5 < bs.length := by omega
  have h6 : off + 6 < bs.length := by omega
  have h7 : off + 7 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons,
    List.drop_eq_getElem_cons h4, List.take_succ_cons,
    List.drop_eq_getElem_cons h5, List.take_succ_cons,
    List.drop_eq_getElem_cons h6, List.take_succ_cons,
    List.drop_eq_getElem_cons h7, List.take_succ_cons, List.take_zero]
  unfold readU64LE u64ToBytesLE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3,
    list_getD_eq_getElem bs 0 h4, list_getD_eq_getElem bs 0 h5,
    list_getD_eq_getElem bs 0 h6, list_getD_eq_getElem bs 0 h7]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
    byteOf_packU64LE bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
      bs[off + 4] bs[off + 5] bs[off + 6] bs[off + 7]
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

theorem u64ToBytesBE_readU64BE {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    u64ToBytesBE (readU64BE bs off) = (bs.drop off).take 8 := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have h4 : off + 4 < bs.length := by omega
  have h5 : off + 5 < bs.length := by omega
  have h6 : off + 6 < bs.length := by omega
  have h7 : off + 7 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons,
    List.drop_eq_getElem_cons h4, List.take_succ_cons,
    List.drop_eq_getElem_cons h5, List.take_succ_cons,
    List.drop_eq_getElem_cons h6, List.take_succ_cons,
    List.drop_eq_getElem_cons h7, List.take_succ_cons, List.take_zero]
  unfold readU64BE u64ToBytesBE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3,
    list_getD_eq_getElem bs 0 h4, list_getD_eq_getElem bs 0 h5,
    list_getD_eq_getElem bs 0 h6, list_getD_eq_getElem bs 0 h7]
  obtain ⟨e7, e6, e5, e4, e3, e2, e1, e0⟩ :=
    byteOf_packU64BE bs[off] bs[off + 1] bs[off + 2] bs[off + 3]
      bs[off + 4] bs[off + 5] bs[off + 6] bs[off + 7]
  rw [e7, e6, e5, e4, e3, e2, e1, e0]

private theorem toBytes_bv_eq_toNat (n : Nat) (x : BitVec (8 * n)) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  rw [← Int.toBytes_emod n x.toInt, ← Int.toBytes_emod n (x.toNat : Int)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpow : (↑(2 ^ (8 * n) : Nat) : Int) = (2 : Int) ^ (8 * n) := Int.natCast_pow 2 (8 * n)
  by_cases hmsb : x.msb = true
  · simp only [hmsb, ↓reduceIte]
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte]

private theorem toBytes_nat_succ (k n : Nat) :
    Int.toBytes (k + 1) (n : Int) =
      UInt8.ofNat (n % 256) :: Int.toBytes k ((n / 256 : Nat) : Int) := by
  simp only [Int.toBytes, Int.take]
  have hmod : ((n : Int) % (2 : Int) ^ 8).toNat = n % 256 := by omega
  have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
  rw [hmod, hdiv]

theorem int_toBytes2_eq_u16ToBytesLE (v : BitVec 16) :
    Int.toBytes 2 v.toInt = u16ToBytesLE v := by
  rw [toBytes_bv_eq_toNat 2 v, toBytes_nat_succ 1, toBytes_nat_succ 0]
  simp only [Int.toBytes, u16ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

theorem int_toBytes4_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 v.toInt = u32ToBytesLE v := by
  rw [FC.BytesU32.toBytes4_bv32]
  simp only [u32ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero, Nat.shiftRight_zero]

theorem int_toBytes8_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = u64ToBytesLE v := by
  rw [toBytes_bv_eq_toNat 8 v]
  rw [toBytes_nat_succ 7, toBytes_nat_succ 6, toBytes_nat_succ 5, toBytes_nat_succ 4,
    toBytes_nat_succ 3, toBytes_nat_succ 2, toBytes_nat_succ 1, toBytes_nat_succ 0]
  simp only [Int.toBytes, u64ToBytesLE, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.div_div_eq_div_mul]

theorem int_toBytes2_toNat_eq_u16ToBytesLE (v : BitVec 16) :
    Int.toBytes 2 (v.toNat : Int) = u16ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 2 v, int_toBytes2_eq_u16ToBytesLE]

theorem int_toBytes4_toNat_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 (v.toNat : Int) = u32ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 4 v, int_toBytes4_eq_u32ToBytesLE]

theorem int_toBytes8_toNat_eq_u64ToBytesLE (v : BitVec 64) :
    Int.toBytes 8 (v.toNat : Int) = u64ToBytesLE v := by
  rw [← toBytes_bv_eq_toNat 8 v, int_toBytes8_eq_u64ToBytesLE]

private theorem u8Bv_eq_ofNat {w : Nat} (b : UInt8) : u8Bv w b = BitVec.ofNat w b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  simp [u8Bv, BitVec.toNat_setWidth]

@[scoped grind =]
theorem ofInt16_ofBytes_take2 (bs : List UInt8) (off : Nat) (h : off + 2 ≤ bs.length) :
    BitVec.ofInt 16 (Int.ofBytes ((bs.drop off).take 2)) = readU16LE bs off := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero, bv16_ofInt_ofBytes]
  unfold readU16LE packU16LE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1, u8Bv_eq_ofNat, u8Bv_eq_ofNat]

@[scoped grind =]
theorem ofInt32_ofBytes_take4 (bs : List UInt8) (off : Nat) (h : off + 4 ≤ bs.length) :
    BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) = readU32LE bs off := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons, List.take_zero, bv32_ofInt_ofBytes]
  unfold readU32LE packU32LE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3]
  simp only [u8Bv_eq_ofNat]

@[scoped grind =]
theorem ofInt64_ofBytes_take8 (bs : List UInt8) (off : Nat) (h : off + 8 ≤ bs.length) :
    BitVec.ofInt 64 (Int.ofBytes ((bs.drop off).take 8)) = readU64LE bs off := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have h4 : off + 4 < bs.length := by omega
  have h5 : off + 5 < bs.length := by omega
  have h6 : off + 6 < bs.length := by omega
  have h7 : off + 7 < bs.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons h3, List.take_succ_cons,
    List.drop_eq_getElem_cons h4, List.take_succ_cons,
    List.drop_eq_getElem_cons h5, List.take_succ_cons,
    List.drop_eq_getElem_cons h6, List.take_succ_cons,
    List.drop_eq_getElem_cons h7, List.take_succ_cons, List.take_zero, bv64_ofInt_ofBytes]
  unfold readU64LE packU64LE
  rw [list_getD_eq_getElem bs 0 h0, list_getD_eq_getElem bs 0 h1,
    list_getD_eq_getElem bs 0 h2, list_getD_eq_getElem bs 0 h3,
    list_getD_eq_getElem bs 0 h4, list_getD_eq_getElem bs 0 h5,
    list_getD_eq_getElem bs 0 h6, list_getD_eq_getElem bs 0 h7]
  simp only [u8Bv_eq_ofNat]

theorem readU32LE_mul4_eq_u32AtBytes (bs : List UInt8) (wordIdx : Nat) :
    readU32LE bs (4 * wordIdx) = BitVec.ofNat 32 (FC.BytesU32.u32AtBytes bs wordIdx) := by
  unfold readU32LE packU32LE
  have hpack := FC.BytesU32.u32OfBytesLE_pack (bs.getD (4 * wordIdx) 0)
    (bs.getD (4 * wordIdx + 1) 0) (bs.getD (4 * wordIdx + 2) 0) (bs.getD (4 * wordIdx + 3) 0)
  have hb (b : UInt8) : u8Bv 32 b = (BitVec.ofNat 8 b.toNat).setWidth 32 := by
    have := b.toNat_lt
    apply BitVec.eq_of_toNat_eq
    simp only [u8Bv, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
    omega
  rw [hb, hb, hb, hb, hpack]
  rfl

theorem writeU32LE_mul4_eq_writeU32Bytes (bs : List UInt8) (wordIdx : Nat) (v : BitVec 32) :
    writeU32LE bs (4 * wordIdx) v = FC.BytesU32.writeU32Bytes bs wordIdx v := by
  simp only [writeU32LE, FC.BytesU32.writeU32Bytes, byteOf_eq_ofNat, Nat.mul_zero,
    Nat.shiftRight_zero]

/-! ## 5. `bytesToWords32/64` <-> `wordsToBytes32/64` Round-Trip, Indexing, & `array` Bridges -/

@[simp, scoped grind hom]
theorem bytesToWords32_length (bs : List UInt8) : (bytesToWords32 bs).length = bs.length / 4 := by
  simp [bytesToWords32]

@[simp, scoped grind hom]
theorem bytesToWords32BE_length (bs : List UInt8) :
    (bytesToWords32BE bs).length = bs.length / 4 := by
  simp [bytesToWords32BE]

@[simp, scoped grind hom]
theorem bytesToWords64_length (bs : List UInt8) : (bytesToWords64 bs).length = bs.length / 8 := by
  simp [bytesToWords64]

@[simp, scoped grind hom]
theorem bytesToWords64BE_length (bs : List UInt8) :
    (bytesToWords64BE bs).length = bs.length / 8 := by
  simp [bytesToWords64BE]

@[simp, scoped grind hom]
theorem wordsToBytes32_length (ws : List (BitVec 32)) :
    (wordsToBytes32 ws).length = 4 * ws.length := by
  unfold wordsToBytes32
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, u32ToBytesLE_length, ih]
    omega

@[simp, scoped grind hom]
theorem wordsToBytes32BE_length (ws : List (BitVec 32)) :
    (wordsToBytes32BE ws).length = 4 * ws.length := by
  unfold wordsToBytes32BE
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, u32ToBytesBE_length, ih]
    omega

@[simp, scoped grind hom]
theorem wordsToBytes64_length (ws : List (BitVec 64)) :
    (wordsToBytes64 ws).length = 8 * ws.length := by
  unfold wordsToBytes64
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, u64ToBytesLE_length, ih]
    omega

@[simp, scoped grind hom]
theorem wordsToBytes64BE_length (ws : List (BitVec 64)) :
    (wordsToBytes64BE ws).length = 8 * ws.length := by
  unfold wordsToBytes64BE
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, u64ToBytesBE_length, ih]
    omega

@[simp, scoped grind =]
theorem getElem_bytesToWords32 (bs : List UInt8) (i : Nat) (hi : i < (bytesToWords32 bs).length) :
    (bytesToWords32 bs)[i] = readU32LE bs (4 * i) := by
  simp [bytesToWords32]

@[simp, scoped grind =]
theorem getElem_bytesToWords32BE (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords32BE bs).length) :
    (bytesToWords32BE bs)[i] = readU32BE bs (4 * i) := by
  simp [bytesToWords32BE]

@[simp, scoped grind =]
theorem getElem_bytesToWords64 (bs : List UInt8) (i : Nat) (hi : i < (bytesToWords64 bs).length) :
    (bytesToWords64 bs)[i] = readU64LE bs (8 * i) := by
  simp [bytesToWords64]

@[simp, scoped grind =]
theorem getElem_bytesToWords64BE (bs : List UInt8) (i : Nat)
    (hi : i < (bytesToWords64BE bs).length) :
    (bytesToWords64BE bs)[i] = readU64BE bs (8 * i) := by
  simp [bytesToWords64BE]

private theorem list_flatMap_congr {α β : Type _} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem drop_flatMap_fixed {α β : Type _} (f : α → List β) (k : Nat)
    (hfk : ∀ x, (f x).length = k) (ws : List α) (i : Nat) (hi : i < ws.length) :
    ((ws.flatMap f).drop (k * i)).take k = f ws[i] := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hfk]; exact Nat.le_refl k),
        ← hfk w, List.take_length]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (f w).length ≤ k * (i' + 1) := by rw [hfk, Nat.mul_succ]; omega
      rw [List.drop_append, List.drop_of_length_le hlen, List.nil_append, hfk w,
        show k * (i' + 1) - k = k * i' by rw [Nat.mul_succ]; omega]
      exact ih i' (by simp at hi; omega)

private theorem read_fixed_of_take_eq {bs : List UInt8} {off : Nat} {chunk : List UInt8}
    {k : Nat} (_hk : chunk.length = k) (ht : (bs.drop off).take k = chunk)
    (j : Nat) (hj : j < k) : bs.getD (off + j) 0 = chunk.getD j 0 := by
  have h1 : ((bs.drop off).take k).getD j 0 = chunk.getD j 0 := congrArg (·.getD j 0) ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    ← List.getD_eq_getElem?_getD, LeanQbe.T.FC.getD_drop] at h1
  exact h1

@[simp, scoped grind =]
theorem readU32LE_wordsToBytes32 (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length) :
    readU32LE (wordsToBytes32 ws) (4 * i) = ws[i] := by
  have ht := drop_flatMap_fixed u32ToBytesLE 4 u32ToBytesLE_length ws i hi
  have g := read_fixed_of_take_eq (u32ToBytesLE_length ws[i]) ht
  have g0 := g 0 (by omega); simp only [Nat.add_zero] at g0
  unfold wordsToBytes32 readU32LE
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  exact readU32LE_u32ToBytesLE ws[i]

@[simp, scoped grind =]
theorem readU32BE_wordsToBytes32BE (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length) :
    readU32BE (wordsToBytes32BE ws) (4 * i) = ws[i] := by
  have ht := drop_flatMap_fixed u32ToBytesBE 4 u32ToBytesBE_length ws i hi
  have g := read_fixed_of_take_eq (u32ToBytesBE_length ws[i]) ht
  have g0 := g 0 (by omega); simp only [Nat.add_zero] at g0
  unfold wordsToBytes32BE readU32BE
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  exact readU32BE_u32ToBytesBE ws[i]

@[simp, scoped grind =]
theorem readU64LE_wordsToBytes64 (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length) :
    readU64LE (wordsToBytes64 ws) (8 * i) = ws[i] := by
  have ht := drop_flatMap_fixed u64ToBytesLE 8 u64ToBytesLE_length ws i hi
  have g := read_fixed_of_take_eq (u64ToBytesLE_length ws[i]) ht
  have g0 := g 0 (by omega); simp only [Nat.add_zero] at g0
  unfold wordsToBytes64 readU64LE
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega),
    g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]
  exact readU64LE_u64ToBytesLE ws[i]

@[simp, scoped grind =]
theorem readU64BE_wordsToBytes64BE (ws : List (BitVec 64)) {i : Nat} (hi : i < ws.length) :
    readU64BE (wordsToBytes64BE ws) (8 * i) = ws[i] := by
  have ht := drop_flatMap_fixed u64ToBytesBE 8 u64ToBytesBE_length ws i hi
  have g := read_fixed_of_take_eq (u64ToBytesBE_length ws[i]) ht
  have g0 := g 0 (by omega); simp only [Nat.add_zero] at g0
  unfold wordsToBytes64BE readU64BE
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega),
    g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]
  exact readU64BE_u64ToBytesBE ws[i]

@[simp, scoped grind =]
theorem bytesToWords32_wordsToBytes32 (ws : List (BitVec 32)) :
    bytesToWords32 (wordsToBytes32 ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (by decide : 0 < 4)]
  · intro i h1 h2
    rw [getElem_bytesToWords32, readU32LE_wordsToBytes32 ws h2]

@[simp, scoped grind =]
theorem bytesToWords32BE_wordsToBytes32BE (ws : List (BitVec 32)) :
    bytesToWords32BE (wordsToBytes32BE ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (by decide : 0 < 4)]
  · intro i h1 h2
    rw [getElem_bytesToWords32BE, readU32BE_wordsToBytes32BE ws h2]

@[simp, scoped grind =]
theorem bytesToWords64_wordsToBytes64 (ws : List (BitVec 64)) :
    bytesToWords64 (wordsToBytes64 ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (by decide : 0 < 8)]
  · intro i h1 h2
    rw [getElem_bytesToWords64, readU64LE_wordsToBytes64 ws h2]

@[simp, scoped grind =]
theorem bytesToWords64BE_wordsToBytes64BE (ws : List (BitVec 64)) :
    bytesToWords64BE (wordsToBytes64BE ws) = ws := by
  apply List.ext_getElem
  · simp [Nat.mul_div_right _ (by decide : 0 < 8)]
  · intro i h1 h2
    rw [getElem_bytesToWords64BE, readU64BE_wordsToBytes64BE ws h2]

private theorem flatMap_range_chunks {bs : List UInt8} (k n : Nat) (_hk : 0 < k)
    (hlen : bs.length = k * n) :
    (List.range n).flatMap (fun i => (bs.drop (k * i)).take k) = bs := by
  induction n generalizing bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this; rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, Nat.mul_zero, List.drop_zero,
      List.flatMap_map]
    have hstep : (fun x => (bs.drop (k * (x + 1))).take k) =
        fun x => ((bs.drop k).drop (k * x)).take k := by
      funext x
      rw [List.drop_drop, Nat.mul_succ, Nat.add_comm]
    rw [hstep, ih (bs := bs.drop k) (by rw [List.length_drop, hlen, Nat.mul_succ]; omega),
      List.take_append_drop]

theorem wordsToBytes32_bytesToWords32 {bs : List UInt8} (hmod : bs.length % 4 = 0) :
    wordsToBytes32 (bytesToWords32 bs) = bs := by
  have hlen : bs.length = 4 * (bs.length / 4) := by omega
  unfold wordsToBytes32 bytesToWords32
  rw [List.flatMap_map]
  have heq :
      List.flatMap (fun i => u32ToBytesLE (readU32LE bs (4 * i))) (List.range (bs.length / 4)) =
      List.flatMap (fun i => (bs.drop (4 * i)).take 4) (List.range (bs.length / 4)) := by
    apply list_flatMap_congr
    intro i hi
    have hilt : i < bs.length / 4 := List.mem_range.mp hi
    exact u32ToBytesLE_readU32LE (by omega)
  rw [heq]
  exact flatMap_range_chunks 4 (bs.length / 4) (by decide) hlen

theorem wordsToBytes32BE_bytesToWords32BE {bs : List UInt8} (hmod : bs.length % 4 = 0) :
    wordsToBytes32BE (bytesToWords32BE bs) = bs := by
  have hlen : bs.length = 4 * (bs.length / 4) := by omega
  unfold wordsToBytes32BE bytesToWords32BE
  rw [List.flatMap_map]
  have heq :
      List.flatMap (fun i => u32ToBytesBE (readU32BE bs (4 * i))) (List.range (bs.length / 4)) =
      List.flatMap (fun i => (bs.drop (4 * i)).take 4) (List.range (bs.length / 4)) := by
    apply list_flatMap_congr
    intro i hi
    have hilt : i < bs.length / 4 := List.mem_range.mp hi
    exact u32ToBytesBE_readU32BE (by omega)
  rw [heq]
  exact flatMap_range_chunks 4 (bs.length / 4) (by decide) hlen

theorem wordsToBytes64_bytesToWords64 {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    wordsToBytes64 (bytesToWords64 bs) = bs := by
  have hlen : bs.length = 8 * (bs.length / 8) := by omega
  unfold wordsToBytes64 bytesToWords64
  rw [List.flatMap_map]
  have heq :
      List.flatMap (fun i => u64ToBytesLE (readU64LE bs (8 * i))) (List.range (bs.length / 8)) =
      List.flatMap (fun i => (bs.drop (8 * i)).take 8) (List.range (bs.length / 8)) := by
    apply list_flatMap_congr
    intro i hi
    have hilt : i < bs.length / 8 := List.mem_range.mp hi
    exact u64ToBytesLE_readU64LE (by omega)
  rw [heq]
  exact flatMap_range_chunks 8 (bs.length / 8) (by decide) hlen

theorem wordsToBytes64BE_bytesToWords64BE {bs : List UInt8} (hmod : bs.length % 8 = 0) :
    wordsToBytes64BE (bytesToWords64BE bs) = bs := by
  have hlen : bs.length = 8 * (bs.length / 8) := by omega
  unfold wordsToBytes64BE bytesToWords64BE
  rw [List.flatMap_map]
  have heq :
      List.flatMap (fun i => u64ToBytesBE (readU64BE bs (8 * i))) (List.range (bs.length / 8)) =
      List.flatMap (fun i => (bs.drop (8 * i)).take 8) (List.range (bs.length / 8)) := by
    apply list_flatMap_congr
    intro i hi
    have hilt : i < bs.length / 8 := List.mem_range.mp hi
    exact u64ToBytesBE_readU64BE (by omega)
  rw [heq]
  exact flatMap_range_chunks 8 (bs.length / 8) (by decide) hlen

theorem bytesToWords32_writeU32LE (bs : List UInt8) (idx : Nat) (v : BitVec 32)
    (hidx : idx < bs.length / 4) :
    bytesToWords32 (writeU32LE bs (4 * idx) v) = (bytesToWords32 bs).set idx v := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [getElem_bytesToWords32]
    by_cases hji : j = idx
    · subst hji
      rw [List.getElem_set_self, readU32LE_writeU32LE_self _ _ _ (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hji),
        readU32LE_writeU32LE_disjoint _ _ (by omega), getElem_bytesToWords32]

theorem bytesToWords64_writeU64LE (bs : List UInt8) (idx : Nat) (v : BitVec 64)
    (hidx : idx < bs.length / 8) :
    bytesToWords64 (writeU64LE bs (8 * idx) v) = (bytesToWords64 bs).set idx v := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    rw [getElem_bytesToWords64]
    by_cases hji : j = idx
    · subst hji
      rw [List.getElem_set_self, readU64LE_writeU64LE_self _ _ _ (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hji),
        readU64LE_writeU64LE_disjoint _ _ (by omega), getElem_bytesToWords64]

theorem array64_eq_bytes_wordsToBytes64 (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = bytes p (wordsToBytes64 ws) := by
  rw [array64_eq_word8Array, word8Array_eq p ws h]
  have hfn : bytesN 8 ws = wordsToBytes64 ws := by
    unfold bytesN wordsToBytes64
    apply list_flatMap_congr
    intro w _
    exact int_toBytes8_toNat_eq_u64ToBytesLE w
  rw [hfn]
  rfl

/-! ## 6. `FrameCalc.Std.Bytes` Multi-Byte Store & Cell Fusion Helpers -/

private theorem toBytes1_byteOf {w : Nat} (v : BitVec w) (k : Nat) :
    Int.toBytes 1 (BitVec.setWidth 8 (v >>> (8 * k))).toInt = [byteOf v k] := by
  let x : BitVec 8 := BitVec.setWidth 8 (v >>> (8 * k))
  have htb : Int.toBytes 1 x.toInt = Int.toBytes 1 (x.toNat : Int) := toBytes_bv_eq_toNat 1 x
  have hxn : x.toNat = (byteOf v k).toNat := by simp [x, byteOf, UInt8.toNat_ofBitVec]
  change Int.toBytes 1 x.toInt = [byteOf v k]
  rw [htb, hxn]
  exact toBytes_u8 (byteOf v k)

private theorem list_take_2_drop_eq_set2 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 : α) (hbnd : off + 2 ≤ bs.length) :
    bs.take off ++ [x0, x1] ++ bs.drop (off + 2) = (bs.set off x0).set (off + 1) x1 := by
  induction bs generalizing off with
  | nil => simp at hbnd
  | cons b rest ih =>
    cases off with
    | zero =>
      rcases rest with _ | ⟨b1, tail⟩ <;> simp at hbnd
      rfl
    | succ off' =>
      simp only [List.length_cons] at hbnd
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (b :: ·) (ih off' (by omega))

private theorem list_take_4_drop_eq_set4 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 x3 : α) (hbnd : off + 4 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2, x3] ++ bs.drop (off + 4) =
      (((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3 := by
  induction bs generalizing off with
  | nil => simp at hbnd
  | cons b rest ih =>
    cases off with
    | zero =>
      rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩ <;> simp at hbnd
      rfl
    | succ off' =>
      simp only [List.length_cons] at hbnd
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (b :: ·) (ih off' (by omega))

private theorem list_take_8_drop_eq_set8 {α : Type _} (bs : List α) (off : Nat)
    (x0 x1 x2 x3 x4 x5 x6 x7 : α) (hbnd : off + 8 ≤ bs.length) :
    bs.take off ++ [x0, x1, x2, x3, x4, x5, x6, x7] ++ bs.drop (off + 8) =
      (((((((bs.set off x0).set (off + 1) x1).set (off + 2) x2).set (off + 3) x3).set
        (off + 4) x4).set (off + 5) x5).set (off + 6) x6).set (off + 7) x7 := by
  induction bs generalizing off with
  | nil => simp at hbnd
  | cons b rest ih =>
    cases off with
    | zero =>
      rcases rest with
        _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tail⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hbnd
      rfl
    | succ off' =>
      simp only [List.length_cons] at hbnd
      simp only [List.take_succ_cons, List.drop_succ_cons, List.set_cons_succ, List.cons_append]
      exact congrArg (b :: ·) (ih off' (by omega))

theorem bytes_store_i16_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 2 v.toInt ++ bs.drop (off + 2)) :
    pk = writeU16LE bs off v := by
  rw [hpk, int_toBytes2_eq_u16ToBytesLE]
  exact list_take_2_drop_eq_set2 bs off _ _ hbnd

theorem bytes_store_i32_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 4 v.toInt ++ bs.drop (off + 4)) :
    pk = writeU32LE bs off v := by
  rw [hpk, int_toBytes4_eq_u32ToBytesLE]
  exact list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd

theorem bytes_store_i64_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 8 v.toInt ++ bs.drop (off + 8)) :
    pk = writeU64LE bs off v := by
  rw [hpk, int_toBytes8_eq_u64ToBytesLE]
  exact list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd

theorem bytes_store_i32_bswap_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 4 (bswap32 v).toInt ++ bs.drop (off + 4)) :
    pk = writeU32BE bs off v := by
  rw [hpk, int_toBytes4_eq_u32ToBytesLE, ← u32ToBytesBE_eq_u32ToBytesLE_bswap32]
  exact list_take_4_drop_eq_set4 bs off _ _ _ _ hbnd

theorem bytes_store_i64_bswap_cell {bs pk : List UInt8} {off : Nat} {v : BitVec 64}
    (hbnd : off + 8 ≤ bs.length)
    (hpk : pk = bs.take off ++ Int.toBytes 8 (bswap64 v).toInt ++ bs.drop (off + 8)) :
    pk = writeU64BE bs off v := by
  rw [hpk, int_toBytes8_eq_u64ToBytesLE, ← u64ToBytesBE_eq_u64ToBytesLE_bswap64]
  exact list_take_8_drop_eq_set8 bs off _ _ _ _ _ _ _ _ hbnd

theorem bytes_store_u16_be_chain {bs pk1 pk2 : List UInt8} {off : Nat} {v : BitVec 16}
    (hbnd : off + 2 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk1.drop (off + 2)) :
    pk2 = writeU16BE bs off v := by
  have hp1 : pk1 = bs.set off (byteOf v 1) := by
    rw [h1, show (8 : Nat) = 8 * 1 from rfl, toBytes1_byteOf v 1,
      list_take_cons_drop_eq_set _ _ _ (by omega)]
  have hp2 : pk2 = pk1.set (off + 1) (byteOf v 0) := by
    have hv0 : BitVec.setWidth 8 v = BitVec.setWidth 8 (v >>> (8 * 0)) := by simp
    rw [h2, hv0, toBytes1_byteOf v 0, list_take_cons_drop_eq_set _ _ _ (by simp [hp1]; omega)]
  rw [hp2, hp1]; rfl

theorem bytes_store_u24_be_chain {bs pk1 pk2 pk3 : List UInt8} {off : Nat} {v : BitVec 24}
    (hbnd : off + 3 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk2.drop (off + 3)) :
    pk3 = writeU24BE bs off v := by
  have hp1 : pk1 = bs.set off (byteOf v 2) := by
    rw [h1, show (16 : Nat) = 8 * 2 from rfl, toBytes1_byteOf v 2,
      list_take_cons_drop_eq_set _ _ _ (by omega)]
  have hp2 : pk2 = pk1.set (off + 1) (byteOf v 1) := by
    rw [h2, show (8 : Nat) = 8 * 1 from rfl, toBytes1_byteOf v 1,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp1]; omega)]
  have hp3 : pk3 = pk2.set (off + 2) (byteOf v 0) := by
    have hv0 : BitVec.setWidth 8 v = BitVec.setWidth 8 (v >>> (8 * 0)) := by simp
    rw [h3, hv0, toBytes1_byteOf v 0,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp2, hp1]; omega)]
  rw [hp3, hp2, hp1]; rfl

theorem bytes_store_u32_be_chain {bs pk1 pk2 pk3 pk4 : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 24)).toInt ++
      bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++
      pk3.drop (off + 4)) :
    pk4 = writeU32BE bs off v := by
  have hp1 : pk1 = bs.set off (byteOf v 3) := by
    rw [h1, show (24 : Nat) = 8 * 3 from rfl, toBytes1_byteOf v 3,
      list_take_cons_drop_eq_set _ _ _ (by omega)]
  have hp2 : pk2 = pk1.set (off + 1) (byteOf v 2) := by
    rw [h2, show (16 : Nat) = 8 * 2 from rfl, toBytes1_byteOf v 2,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp1]; omega)]
  have hp3 : pk3 = pk2.set (off + 2) (byteOf v 1) := by
    rw [h3, show (8 : Nat) = 8 * 1 from rfl, toBytes1_byteOf v 1,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp2, hp1]; omega)]
  have hp4 : pk4 = pk3.set (off + 3) (byteOf v 0) := by
    have hv0 : BitVec.setWidth 8 v = BitVec.setWidth 8 (v >>> (8 * 0)) := by simp
    rw [h4, hv0, toBytes1_byteOf v 0,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp3, hp2, hp1]; omega)]
  rw [hp4, hp3, hp2, hp1]; rfl

theorem bytes_store_u32_le_chain {bs pk1 pk2 pk3 pk4 : List UInt8} {off : Nat} {v : BitVec 32}
    (hbnd : off + 4 ≤ bs.length)
    (h1 : pk1 = bs.take off ++ Int.toBytes 1 (BitVec.setWidth 8 v).toInt ++ bs.drop (off + 1))
    (h2 : pk2 = pk1.take (off + 1) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 8)).toInt ++
      pk1.drop (off + 2))
    (h3 : pk3 = pk2.take (off + 2) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 16)).toInt ++
      pk2.drop (off + 3))
    (h4 : pk4 = pk3.take (off + 3) ++ Int.toBytes 1 (BitVec.setWidth 8 (v >>> 24)).toInt ++
      pk3.drop (off + 4)) :
    pk4 = writeU32LE bs off v := by
  have hp1 : pk1 = bs.set off (byteOf v 0) := by
    have hv0 : BitVec.setWidth 8 v = BitVec.setWidth 8 (v >>> (8 * 0)) := by simp
    rw [h1, hv0, toBytes1_byteOf v 0, list_take_cons_drop_eq_set _ _ _ (by omega)]
  have hp2 : pk2 = pk1.set (off + 1) (byteOf v 1) := by
    rw [h2, show (8 : Nat) = 8 * 1 from rfl, toBytes1_byteOf v 1,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp1]; omega)]
  have hp3 : pk3 = pk2.set (off + 2) (byteOf v 2) := by
    rw [h3, show (16 : Nat) = 8 * 2 from rfl, toBytes1_byteOf v 2,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp2, hp1]; omega)]
  have hp4 : pk4 = pk3.set (off + 3) (byteOf v 3) := by
    rw [h4, show (24 : Nat) = 8 * 3 from rfl, toBytes1_byteOf v 3,
      list_take_cons_drop_eq_set _ _ _ (by simp [hp3, hp2, hp1]; omega)]
  rw [hp4, hp3, hp2, hp1]; rfl

end

end LeanQbe.T.BytesWord
