/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Zero-Import Pure-`Nat` `SizedBytes` & 64-Bit LE Word Codec (`LeanQbe.T.Native.NatBytesCore`)

Self-contained (`0` project imports, pure Lean prelude `Nat`/`List`/`Bool`/`Option` ONLY — zero
`String`, `Array`, `ByteArray`, `Quot`, `BitVec`, `UInt8`, `UInt64`, `Nat.log2`, or proof tactics)
length-sentineled `SizedBytes` and 64-bit little-endian word primitives shared by `Accel/Lqb0`
(keeping `InterpSpec.runSafeLqb0`'s `EnvPinned` kernel trigger closure pure-CIC) and
`LeanQbe.T.Native.NatBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.NatBytesCore

@[expose] public section

abbrev u64Mod : Nat := 18446744073709551616
abbrev u32Mod : Nat := 4294967296

/-- 28-step binary search for the highest byte position `len < 2^28` with `n >>> (8 * len) ≥ 1`.
Guards recursion on `match n with | 0 => 0 | _ + 1 => ...` so symbolic `whnf` stops at depth `1`
(zero symbolic blowup) while concrete `Nat` literals reduce in `28` kernel shifts via `rfl`. -/
def sizedBytesLenAux (n acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    match n with
    | 0 => 0
    | _ + 1 =>
      let step := Nat.shiftLeft 1 k
      let acc' := if Nat.ble 1 (Nat.shiftRight n (8 * (acc + step))) then acc + step else acc
      sizedBytesLenAux n acc' k

/-- Exact length check for a length-sentineled `SizedBytes` `Nat` (`n >>> (8 * len) = 1`,
`len < 2^28`), using only native kernel `Nat.shiftRight` / `Nat.shiftLeft` / `Nat.ble`. -/
def sizedBytesLen? (n : Nat) : Option Nat :=
  let len := sizedBytesLenAux n 0 28
  if Nat.beq (Nat.shiftRight n (8 * len)) 1 then some len else none

/-- Decode the lowest `k` little-endian bytes (`0..255`) of `n`. -/
def decodeBytesNatAux (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (n % 256) :: decodeBytesNatAux (n / 256) k

/-- Decode a valid length-sentineled `SizedBytes` `Nat` into its exact byte list. -/
def decodeBytesNat? (n : Nat) : Option (List Nat) :=
  match sizedBytesLen? n with
  | none => none
  | some len => some (decodeBytesNatAux n len)

/-- Little-endian natural value of a byte list (each byte reduced mod 256). -/
def littleEndianNat : List Nat → Nat
  | [] => 0
  | b :: bs => (b % 256) + 256 * littleEndianNat bs

/-- Encode a byte list as a length-sentineled `SizedBytes` `Nat` literal. -/
def encodeBytesNat (bs : List Nat) : Nat :=
  littleEndianNat bs + Nat.shiftLeft 1 (8 * bs.length)

/-- Extract the `idx`-th 64-bit little-endian word of `prog`. -/
def readWord64 (prog idx : Nat) : Nat :=
  (Nat.shiftRight prog (64 * idx)) % u64Mod

/-- Little-endian natural value of a list of 64-bit words. -/
def littleEndianWords : List Nat → Nat
  | [] => 0
  | w :: ws => (w % u64Mod) + u64Mod * littleEndianWords ws

end

end LeanQbe.T.NatBytesCore

namespace LeanQbe.T.Native.NatBytesCore

export LeanQbe.T.NatBytesCore (
  u64Mod u32Mod sizedBytesLenAux sizedBytesLen? decodeBytesNatAux decodeBytesNat?
  littleEndianNat encodeBytesNat readWord64 littleEndianWords
)

end LeanQbe.T.Native.NatBytesCore
