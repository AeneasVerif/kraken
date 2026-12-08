/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# `GrindCheckers.Common.Encode`: Shared Little-Endian `ByteArray` & Limb Encoders

Pure-Lean (`Init`-only, `@[expose]`) little-endian `u32`/`u64`/`i64`/limb `ByteArray` encoders
shared across `AC`, `CC`, `Linarith`, `CommRing`, `Cutsat`, `Field`, and `BvPoly`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.GrindCheckers.Common

/-- Append one 32-bit little-endian word to `ba`. -/
def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  ba.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8

/-- Append one 64-bit little-endian word to `ba`. -/
def pushU64LE (ba : ByteArray) (w : UInt64) : ByteArray :=
  ba.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8
    |>.push (w >>> 32).toUInt8
    |>.push (w >>> 40).toUInt8
    |>.push (w >>> 48).toUInt8
    |>.push (w >>> 56).toUInt8

/-- Encode a signed `Int` (`-2^63 ≤ c < 2^63`) as a two's-complement `UInt64`. -/
def intToU64 (c : Int) : UInt64 :=
  UInt64.ofBitVec (BitVec.ofInt 64 c)

/-- Encode an `Array UInt64` into a little-endian `ByteArray`. -/
def encodeWords64 (ws : Array UInt64) : ByteArray :=
  ws.foldl pushU64LE (ByteArray.emptyWithCapacity (8 * ws.size))

/-- Encode a `List UInt64` into a little-endian `ByteArray`. -/
def wordsListToBA (ws : List UInt64) : ByteArray :=
  ws.foldl pushU64LE (ByteArray.emptyWithCapacity (8 * ws.length))

/-- Encode a `List (BitVec 64)` into a little-endian `ByteArray`. -/
def encodeBv64WordsBA (ws : List (BitVec 64)) : ByteArray :=
  ws.foldl (fun ba w => pushU64LE ba (UInt64.ofBitVec w))
    (ByteArray.emptyWithCapacity (8 * ws.length))

/-- Decompose a `Nat` into base-`2^64` little-endian `UInt64` limbs (`[]` for `0`). -/
def natToLimbsAux : Nat → Nat → List UInt64
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else UInt64.ofNat (n % 2 ^ 64) :: natToLimbsAux fuel (n / 2 ^ 64)

/-- Base-`2^64` little-endian limb `List UInt64` of `n : Nat`. -/
def natToLimbs64 (n : Nat) : List UInt64 :=
  natToLimbsAux (n.log2 / 64 + 2) n

/-- Base-`2^64` little-endian limb `Array UInt64` of `n : Nat`. -/
def natToLimbsU64 (n : Nat) : Array UInt64 :=
  (natToLimbs64 n).toArray

end LeanQbe.T.Examples.GrindCheckers.Common

end
