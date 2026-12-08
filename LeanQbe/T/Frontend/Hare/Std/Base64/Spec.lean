/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Hex
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Pure RFC 4648 Base64 & Base32 Mathematical Specifications -/

/-- Encode a 6-bit value (`0..63`) to RFC 4648 Base64 (`isUrl = false`: `+/` else `-_`). -/
def b64EncodeChar (isUrl : Bool) (n : Nat) : UInt8 :=
  let d := n % 64
  if d < 26 then UInt8.ofNat (d + 65)
  else if d < 52 then UInt8.ofNat (d + 71)
  else if d < 62 then UInt8.ofNat (d - 4)
  else if d == 62 then if isUrl then 45 else 43
  else if isUrl then 95 else 47

/-- Decode an ASCII byte in RFC 4648 Base64 alphabet (`isUrl = false`: `+/` else `-_`). -/
def b64DecodeChar (isUrl : Bool) (c : UInt8) : Option UInt8 :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (UInt8.ofNat (c.toNat - 65))
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then some (UInt8.ofNat (c.toNat - 71))
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (UInt8.ofNat (c.toNat + 4))
  else if c == (if isUrl then 45 else 43) then some 62
  else if c == (if isUrl then 95 else 47) then some 63
  else none

/-- Encoded byte length of `n` bytes in Base64. -/
def b64EncodedLenNat (usePad : Bool) (n : Nat) : Nat :=
  let q := (n / 3) * 4
  match n % 3 with
  | 0 => q
  | 1 => q + if usePad then 4 else 2
  | _ => q + if usePad then 4 else 3

/-- Encode byte list `bs` in RFC 4648 Base64 (`isUrl`, `usePad`). -/
def b64EncodeBytes (isUrl usePad : Bool) : List UInt8 → List UInt8
  | [] => []
  | [b0] =>
      let c0 := b64EncodeChar isUrl (b0.toNat / 4)
      let c1 := b64EncodeChar isUrl ((b0.toNat % 4) * 16)
      if usePad then [c0, c1, 61, 61] else [c0, c1]
  | [b0, b1] =>
      let c0 := b64EncodeChar isUrl (b0.toNat / 4)
      let c1 := b64EncodeChar isUrl ((b0.toNat % 4) * 16 + b1.toNat / 16)
      let c2 := b64EncodeChar isUrl ((b1.toNat % 16) * 4)
      if usePad then [c0, c1, c2, 61] else [c0, c1, c2]
  | b0 :: b1 :: b2 :: rest =>
      let c0 := b64EncodeChar isUrl (b0.toNat / 4)
      let c1 := b64EncodeChar isUrl ((b0.toNat % 4) * 16 + b1.toNat / 16)
      let c2 := b64EncodeChar isUrl ((b1.toNat % 16) * 4 + b2.toNat / 64)
      let c3 := b64EncodeChar isUrl (b2.toNat % 64)
      c0 :: c1 :: c2 :: c3 :: b64EncodeBytes isUrl usePad rest

/-- Strict RFC 4648 Base64 decoder rejecting non-canonical trailing pad bits, invalid lengths, and
misplaced `'='`. -/
def b64DecodeBytes (isUrl usePad : Bool) : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | [a0, a1] =>
      if usePad then none
      else match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1 with
      | some v0, some v1 =>
          if v1.toNat % 16 == 0 then some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)]
          else none
      | _, _ => none
  | [a0, a1, a2] =>
      if usePad then none
      else match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1, b64DecodeChar isUrl a2 with
      | some v0, some v1, some v2 =>
          if v2.toNat % 4 == 0 then
            some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
              UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)]
          else none
      | _, _, _ => none
  | a0 :: a1 :: a2 :: a3 :: rest =>
      if rest.isEmpty && usePad then
        if a2 == 61 && a3 == 61 then
          match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1 with
          | some v0, some v1 =>
              if v1.toNat % 16 == 0 then some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)]
              else none
          | _, _ => none
        else if a2 != 61 && a3 == 61 then
          match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1, b64DecodeChar isUrl a2 with
          | some v0, some v1, some v2 =>
              if v2.toNat % 4 == 0 then
                some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
                  UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)]
              else none
          | _, _, _ => none
        else
          match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1,
              b64DecodeChar isUrl a2, b64DecodeChar isUrl a3 with
          | some v0, some v1, some v2, some v3 =>
              some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
                UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4),
                UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)]
          | _, _, _, _ => none
      else
        match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1,
            b64DecodeChar isUrl a2, b64DecodeChar isUrl a3,
            b64DecodeBytes isUrl usePad rest with
        | some v0, some v1, some v2, some v3, some tl =>
            some (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ::
              UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4) ::
              UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat) :: tl)
        | _, _, _, _, _ => none

/-- Encode a 5-bit value (`0..31`) to RFC 4648 Base32 (`isHex = false`: `A-Z2-7`, else `0-9A-V`). -/
def b32EncodeChar (isHex : Bool) (n : Nat) : UInt8 :=
  let d := n % 32
  if isHex then
    if d < 10 then UInt8.ofNat (d + 48) else UInt8.ofNat (d + 55)
  else
    if d < 26 then UInt8.ofNat (d + 65) else UInt8.ofNat (d + 24)

/-- Decode an ASCII byte in RFC 4648 Base32 alphabet (`isHex = false`: `A-Z2-7`, else `0-9A-V`). -/
def b32DecodeChar (isHex : Bool) (c : UInt8) : Option UInt8 :=
  if isHex then
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (UInt8.ofNat (c.toNat - 48))
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 86 then some (UInt8.ofNat (c.toNat - 55))
    else none
  else
    if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (UInt8.ofNat (c.toNat - 65))
    else if 50 ≤ c.toNat ∧ c.toNat ≤ 55 then some (UInt8.ofNat (c.toNat - 24))
    else none

/-- Encoded byte length of `n` bytes in Base32. -/
def b32EncodedLenNat (usePad : Bool) (n : Nat) : Nat :=
  let q := (n / 5) * 8
  match n % 5 with
  | 0 => q
  | 1 => q + if usePad then 8 else 2
  | 2 => q + if usePad then 8 else 4
  | 3 => q + if usePad then 8 else 5
  | _ => q + if usePad then 8 else 7

/-- Encode byte list `bs` in RFC 4648 Base32 (`isHex`, `usePad`). -/
def b32EncodeBytes (isHex usePad : Bool) : List UInt8 → List UInt8
  | [] => []
  | [b0] =>
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex ((b0.toNat % 8) * 4)
      if usePad then [c0, c1, 61, 61, 61, 61, 61, 61] else [c0, c1]
  | [b0, b1] =>
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex ((b0.toNat % 8) * 4 + b1.toNat / 64)
      let c2 := b32EncodeChar isHex ((b1.toNat % 64) / 2)
      let c3 := b32EncodeChar isHex ((b1.toNat % 2) * 16)
      if usePad then [c0, c1, c2, c3, 61, 61, 61, 61] else [c0, c1, c2, c3]
  | [b0, b1, b2] =>
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex ((b0.toNat % 8) * 4 + b1.toNat / 64)
      let c2 := b32EncodeChar isHex ((b1.toNat % 64) / 2)
      let c3 := b32EncodeChar isHex ((b1.toNat % 2) * 16 + b2.toNat / 16)
      let c4 := b32EncodeChar isHex ((b2.toNat % 16) * 2)
      if usePad then [c0, c1, c2, c3, c4, 61, 61, 61] else [c0, c1, c2, c3, c4]
  | [b0, b1, b2, b3] =>
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex ((b0.toNat % 8) * 4 + b1.toNat / 64)
      let c2 := b32EncodeChar isHex ((b1.toNat % 64) / 2)
      let c3 := b32EncodeChar isHex ((b1.toNat % 2) * 16 + b2.toNat / 16)
      let c4 := b32EncodeChar isHex ((b2.toNat % 16) * 2 + b3.toNat / 128)
      let c5 := b32EncodeChar isHex ((b3.toNat % 128) / 4)
      let c6 := b32EncodeChar isHex ((b3.toNat % 4) * 8)
      if usePad then [c0, c1, c2, c3, c4, c5, c6, 61] else [c0, c1, c2, c3, c4, c5, c6]
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      let c0 := b32EncodeChar isHex (b0.toNat / 8)
      let c1 := b32EncodeChar isHex ((b0.toNat % 8) * 4 + b1.toNat / 64)
      let c2 := b32EncodeChar isHex ((b1.toNat % 64) / 2)
      let c3 := b32EncodeChar isHex ((b1.toNat % 2) * 16 + b2.toNat / 16)
      let c4 := b32EncodeChar isHex ((b2.toNat % 16) * 2 + b3.toNat / 128)
      let c5 := b32EncodeChar isHex ((b3.toNat % 128) / 4)
      let c6 := b32EncodeChar isHex ((b3.toNat % 4) * 8 + b4.toNat / 32)
      let c7 := b32EncodeChar isHex (b4.toNat % 32)
      c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: b32EncodeBytes isHex usePad rest

/-- Decode 2-char Base32 quantum (1 byte). -/
def b32Dec1 (isHex : Bool) (a0 a1 : UInt8) : Option (List UInt8) :=
  match b32DecodeChar isHex a0, b32DecodeChar isHex a1 with
  | some v0, some v1 =>
      if v1.toNat % 4 == 0 then some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)] else none
  | _, _ => none

/-- Decode 4-char Base32 quantum (2 bytes). -/
def b32Dec2 (isHex : Bool) (a0 a1 a2 a3 : UInt8) : Option (List UInt8) :=
  match b32DecodeChar isHex a0, b32DecodeChar isHex a1,
      b32DecodeChar isHex a2, b32DecodeChar isHex a3 with
  | some v0, some v1, some v2, some v3 =>
      if v3.toNat % 16 == 0 then
        some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
          UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)]
      else none
  | _, _, _, _ => none

/-- Decode 5-char Base32 quantum (3 bytes). -/
def b32Dec3 (isHex : Bool) (a0 a1 a2 a3 a4 : UInt8) : Option (List UInt8) :=
  match b32DecodeChar isHex a0, b32DecodeChar isHex a1,
      b32DecodeChar isHex a2, b32DecodeChar isHex a3, b32DecodeChar isHex a4 with
  | some v0, some v1, some v2, some v3, some v4 =>
      if v4.toNat % 2 == 0 then
        some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
          UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
          UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)]
      else none
  | _, _, _, _, _ => none

/-- Decode 7-char Base32 quantum (4 bytes). -/
def b32Dec4 (isHex : Bool) (a0 a1 a2 a3 a4 a5 a6 : UInt8) : Option (List UInt8) :=
  match b32DecodeChar isHex a0, b32DecodeChar isHex a1,
      b32DecodeChar isHex a2, b32DecodeChar isHex a3,
      b32DecodeChar isHex a4, b32DecodeChar isHex a5, b32DecodeChar isHex a6 with
  | some v0, some v1, some v2, some v3, some v4, some v5, some v6 =>
      if v6.toNat % 8 == 0 then
        some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
          UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
          UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
          UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)]
      else none
  | _, _, _, _, _, _, _ => none

/-- Strict RFC 4648 Base32 decoder rejecting non-canonical trailing pad bits, invalid lengths
`% 8 ∈ {1, 3, 6}`, and misplaced `'='`. -/
def b32DecodeBytes (isHex usePad : Bool) : List UInt8 → Option (List UInt8)
  | [] => some []
  | [a0, a1] => if usePad then none else b32Dec1 isHex a0 a1
  | [a0, a1, a2, a3] => if usePad then none else b32Dec2 isHex a0 a1 a2 a3
  | [a0, a1, a2, a3, a4] => if usePad then none else b32Dec3 isHex a0 a1 a2 a3 a4
  | [a0, a1, a2, a3, a4, a5, a6] => if usePad then none else b32Dec4 isHex a0 a1 a2 a3 a4 a5 a6
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      if rest.isEmpty && usePad then
        if a2 == 61 && a3 == 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61 then
          b32Dec1 isHex a0 a1
        else if a2 != 61 && a3 != 61 && a4 == 61 && a5 == 61 && a6 == 61 && a7 == 61 then
          b32Dec2 isHex a0 a1 a2 a3
        else if a2 != 61 && a3 != 61 && a4 != 61 && a5 == 61 && a6 == 61 && a7 == 61 then
          b32Dec3 isHex a0 a1 a2 a3 a4
        else if a2 != 61 && a3 != 61 && a4 != 61 && a5 != 61 && a6 != 61 && a7 == 61 then
          b32Dec4 isHex a0 a1 a2 a3 a4 a5 a6
        else
          match b32DecodeChar isHex a0, b32DecodeChar isHex a1, b32DecodeChar isHex a2,
              b32DecodeChar isHex a3, b32DecodeChar isHex a4, b32DecodeChar isHex a5,
              b32DecodeChar isHex a6, b32DecodeChar isHex a7 with
          | some v0, some v1, some v2, some v3, some v4, some v5, some v6, some v7 =>
              some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
                UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
                UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
                UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8),
                UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)]
          | _, _, _, _, _, _, _, _ => none
      else
        match b32DecodeChar isHex a0, b32DecodeChar isHex a1, b32DecodeChar isHex a2,
            b32DecodeChar isHex a3, b32DecodeChar isHex a4, b32DecodeChar isHex a5,
            b32DecodeChar isHex a6, b32DecodeChar isHex a7,
            b32DecodeBytes isHex usePad rest with
        | some v0, some v1, some v2, some v3, some v4, some v5, some v6, some v7, some tl =>
            some (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ::
              UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16) ::
              UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2) ::
              UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8) ::
              UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat) :: tl)
        | _, _, _, _, _, _, _, _, _ => none
  | _ => none

end

/-! ## 2. Pure Round-Trip & Strict RFC 4648 Canonicality Theorems (`<= std3`) -/

@[expose] public section

private theorem b64EncodedLenNat_add3 (usePad : Bool) (n : Nat) :
    b64EncodedLenNat usePad (n + 3) = b64EncodedLenNat usePad n + 4 := by
  simp only [b64EncodedLenNat, show (n + 3) / 3 = n / 3 + 1 by omega,
    show (n + 3) % 3 = n % 3 by omega]
  rcases Nat.mod_lt n (by decide : 0 < 3) with h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with hm | hm | hm <;> simp [hm] <;> omega

theorem b64EncodeBytes_length (isUrl usePad : Bool) (bs : List UInt8) :
    (b64EncodeBytes isUrl usePad bs).length = b64EncodedLenNat usePad bs.length := by
  match bs with
  | [] => rfl
  | [_] => cases usePad <;> simp [b64EncodeBytes, b64EncodedLenNat]
  | [_, _] => cases usePad <;> simp [b64EncodeBytes, b64EncodedLenNat]
  | _ :: _ :: _ :: rest =>
      have ih := b64EncodeBytes_length isUrl usePad rest
      simp only [b64EncodeBytes, List.length_cons, ih]
      rw [b64EncodedLenNat_add3]

private theorem b32EncodedLenNat_add5 (usePad : Bool) (n : Nat) :
    b32EncodedLenNat usePad (n + 5) = b32EncodedLenNat usePad n + 8 := by
  simp only [b32EncodedLenNat, show (n + 5) / 5 = n / 5 + 1 by omega,
    show (n + 5) % 5 = n % 5 by omega]
  have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases this with hm | hm | hm | hm | hm <;> simp [hm] <;> omega

theorem b32EncodeBytes_length (isHex usePad : Bool) (bs : List UInt8) :
    (b32EncodeBytes isHex usePad bs).length = b32EncodedLenNat usePad bs.length := by
  match bs with
  | [] => rfl
  | [_] => cases usePad <;> simp [b32EncodeBytes, b32EncodedLenNat]
  | [_, _] => cases usePad <;> simp [b32EncodeBytes, b32EncodedLenNat]
  | [_, _, _] => cases usePad <;> simp [b32EncodeBytes, b32EncodedLenNat]
  | [_, _, _, _] => cases usePad <;> simp [b32EncodeBytes, b32EncodedLenNat]
  | _ :: _ :: _ :: _ :: _ :: rest =>
      have ih := b32EncodeBytes_length isHex usePad rest
      simp only [b32EncodeBytes, List.length_cons, ih]
      rw [b32EncodedLenNat_add5]

private theorem b64DecodeChar_encodeChar (isUrl : Bool) (n : Nat) (hn : n < 64) :
    b64DecodeChar isUrl (b64EncodeChar isUrl n) = some (UInt8.ofNat n) := by
  have h64 : ∀ i : Fin 64,
      b64DecodeChar false (b64EncodeChar false i.1) = some (UInt8.ofNat i.1) ∧
      b64DecodeChar true (b64EncodeChar true i.1) = some (UInt8.ofNat i.1) := by
    decide
  cases isUrl
  · exact (h64 ⟨n, hn⟩).1
  · exact (h64 ⟨n, hn⟩).2

public theorem b64EncodeChar_decodeChar (isUrl : Bool) (c d : UInt8)
    (hd : b64DecodeChar isUrl c = some d) :
    b64EncodeChar isUrl d.toNat = c ∧ d.toNat < 64 := by
  have h256 : ∀ i : Fin 256,
      let x := UInt8.ofNat i.1
      (match b64DecodeChar false x with
       | none => true
       | some y => b64EncodeChar false y.toNat == x && decide (y.toNat < 64)) = true ∧
      (match b64DecodeChar true x with
       | none => true
       | some y => b64EncodeChar true y.toNat == x && decide (y.toNat < 64)) = true :=
    forall_fin256 _ (by decide)
  have hf := h256 ⟨c.toNat, c.toNat_lt⟩
  dsimp only at hf
  rw [UInt8.ofNat_toNat] at hf
  cases isUrl
  · have h := hf.1; rw [hd] at h; simp_all
  · have h := hf.2; rw [hd] at h; simp_all

private theorem b64EncodeChar_ne_pad (isUrl : Bool) (n : Nat) :
    b64EncodeChar isUrl n ≠ 61 := by
  have h64 : ∀ i : Fin 64,
      b64EncodeChar false i.1 ≠ 61 ∧ b64EncodeChar true i.1 ≠ 61 := by
    decide
  have hlt : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have heq : b64EncodeChar isUrl n = b64EncodeChar isUrl (n % 64) := by
    unfold b64EncodeChar; simp only [Nat.mod_mod]
  rw [heq]
  cases isUrl
  · exact (h64 ⟨n % 64, hlt⟩).1
  · exact (h64 ⟨n % 64, hlt⟩).2

private theorem b32DecodeChar_encodeChar (isHex : Bool) (n : Nat) (hn : n < 32) :
    b32DecodeChar isHex (b32EncodeChar isHex n) = some (UInt8.ofNat n) := by
  have h32 : ∀ i : Fin 32,
      b32DecodeChar false (b32EncodeChar false i.1) = some (UInt8.ofNat i.1) ∧
      b32DecodeChar true (b32EncodeChar true i.1) = some (UInt8.ofNat i.1) := by
    decide
  cases isHex
  · exact (h32 ⟨n, hn⟩).1
  · exact (h32 ⟨n, hn⟩).2

public theorem b32EncodeChar_decodeChar (isHex : Bool) (c d : UInt8)
    (hd : b32DecodeChar isHex c = some d) :
    b32EncodeChar isHex d.toNat = c ∧ d.toNat < 32 := by
  have h256 : ∀ i : Fin 256,
      let x := UInt8.ofNat i.1
      (match b32DecodeChar false x with
       | none => true
       | some y => b32EncodeChar false y.toNat == x && decide (y.toNat < 32)) = true ∧
      (match b32DecodeChar true x with
       | none => true
       | some y => b32EncodeChar true y.toNat == x && decide (y.toNat < 32)) = true :=
    forall_fin256 _ (by decide)
  have hf := h256 ⟨c.toNat, c.toNat_lt⟩
  dsimp only at hf
  rw [UInt8.ofNat_toNat] at hf
  cases isHex
  · have h := hf.1; rw [hd] at h; simp_all
  · have h := hf.2; rw [hd] at h; simp_all

private theorem b32EncodeChar_ne_pad (isHex : Bool) (n : Nat) :
    b32EncodeChar isHex n ≠ 61 := by
  have h32 : ∀ i : Fin 32,
      b32EncodeChar false i.1 ≠ 61 ∧ b32EncodeChar true i.1 ≠ 61 := by
    decide
  have hlt : n % 32 < 32 := Nat.mod_lt _ (by decide)
  have heq : b32EncodeChar isHex n = b32EncodeChar isHex (n % 32) := by
    unfold b32EncodeChar; simp only [Nat.mod_mod]
  rw [heq]
  cases isHex
  · exact (h32 ⟨n % 32, hlt⟩).1
  · exact (h32 ⟨n % 32, hlt⟩).2

private theorem b64EncodeBytes_eq_nil_iff (isUrl usePad : Bool) (bs : List UInt8) :
    (b64EncodeBytes isUrl usePad bs).isEmpty = bs.isEmpty := by
  match bs with
  | [] => rfl
  | [_] => cases usePad <;> rfl
  | [_, _] => cases usePad <;> rfl
  | _ :: _ :: _ :: _ => rfl

private theorem b32EncodeBytes_eq_nil_iff (isHex usePad : Bool) (bs : List UInt8) :
    (b32EncodeBytes isHex usePad bs).isEmpty = bs.isEmpty := by
  match bs with
  | [] => rfl
  | [_] => cases usePad <;> rfl
  | [_, _] => cases usePad <;> rfl
  | [_, _, _] => cases usePad <;> rfl
  | [_, _, _, _] => cases usePad <;> rfl
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

/-- RFC 4648 Base64 round-trip theorem (`decode (encode bs) = some bs`). -/
theorem b64DecodeBytes_encodeBytes (isUrl usePad : Bool) (bs : List UInt8) :
    b64DecodeBytes isUrl usePad (b64EncodeBytes isUrl usePad bs) = some bs := by
  match bs with
  | [] => rfl
  | [b0] =>
      have hb0 := b0.toNat_lt
      simp only [b64EncodeBytes]
      cases usePad <;> simp only [b64DecodeBytes, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, Bool.true_and, beq_self_eq_true]
      · rw [b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega)]
        simp only [UInt8.toNat_ofNat']
        have hm1 : (b0.toNat % 4 * 16) % 256 = b0.toNat % 4 * 16 := Nat.mod_eq_of_lt (by omega)
        have hm0 : (b0.toNat / 4) % 256 = b0.toNat / 4 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm0, show (b0.toNat % 4 * 16) % 16 = 0 by omega]
        simp only [beq_self_eq_true, ↓reduceIte,
          show b0.toNat / 4 * 4 + b0.toNat % 4 * 16 / 16 = b0.toNat by omega,
          UInt8.ofNat_toNat]
      · rw [b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega)]
        simp only [UInt8.toNat_ofNat']
        have hm1 : (b0.toNat % 4 * 16) % 256 = b0.toNat % 4 * 16 := Nat.mod_eq_of_lt (by omega)
        have hm0 : (b0.toNat / 4) % 256 = b0.toNat / 4 := Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm0, show (b0.toNat % 4 * 16) % 16 = 0 by omega]
        simp only [beq_self_eq_true, ↓reduceIte,
          show b0.toNat / 4 * 4 + b0.toNat % 4 * 16 / 16 = b0.toNat by omega,
          UInt8.ofNat_toNat]
  | [b0, b1] =>
      have hb0 := b0.toNat_lt
      have hb1 := b1.toNat_lt
      simp only [b64EncodeBytes]
      cases usePad <;> simp only [b64DecodeBytes, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, Bool.true_and, beq_self_eq_true]
      · rw [b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega)]
        simp only [UInt8.toNat_ofNat']
        have h0 : b0.toNat / 4 % 256 = b0.toNat / 4 := Nat.mod_eq_of_lt (by omega)
        have h1 : (b0.toNat % 4 * 16 + b1.toNat / 16) % 256 =
            b0.toNat % 4 * 16 + b1.toNat / 16 := Nat.mod_eq_of_lt (by omega)
        have h2 : (b1.toNat % 16 * 4) % 256 = b1.toNat % 16 * 4 := Nat.mod_eq_of_lt (by omega)
        rw [h0, h1, h2, show (b1.toNat % 16 * 4) % 4 = 0 by omega]
        simp only [beq_self_eq_true, ↓reduceIte,
          show b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16 = b0.toNat by omega,
          show (b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 + b1.toNat % 16 * 4 / 4 = b1.toNat
            by omega, UInt8.ofNat_toNat]
      · have hne : (b64EncodeChar isUrl (b1.toNat % 16 * 4) != 61) = true :=
          bne_iff_ne.mpr (b64EncodeChar_ne_pad isUrl _)
        have hbeq : (b64EncodeChar isUrl (b1.toNat % 16 * 4) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hne, Bool.and_true]
        rw [b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega),
          b64DecodeChar_encodeChar isUrl _ (by omega)]
        simp only [UInt8.toNat_ofNat']
        have h0 : b0.toNat / 4 % 256 = b0.toNat / 4 := Nat.mod_eq_of_lt (by omega)
        have h1 : (b0.toNat % 4 * 16 + b1.toNat / 16) % 256 =
            b0.toNat % 4 * 16 + b1.toNat / 16 := Nat.mod_eq_of_lt (by omega)
        have h2 : (b1.toNat % 16 * 4) % 256 = b1.toNat % 16 * 4 := Nat.mod_eq_of_lt (by omega)
        rw [h0, h1, h2, show (b1.toNat % 16 * 4) % 4 = 0 by omega]
        simp only [beq_self_eq_true, ↓reduceIte,
          show b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16 = b0.toNat by omega,
          show (b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 + b1.toNat % 16 * 4 / 4 = b1.toNat
            by omega, UInt8.ofNat_toNat]
  | b0 :: b1 :: b2 :: rest =>
      have hb0 := b0.toNat_lt
      have hb1 := b1.toNat_lt
      have hb2 := b2.toNat_lt
      have ih := b64DecodeBytes_encodeBytes isUrl usePad rest
      simp only [b64EncodeBytes, b64DecodeBytes, b64EncodeBytes_eq_nil_iff]
      have h0 : b0.toNat / 4 % 256 = b0.toNat / 4 := Nat.mod_eq_of_lt (by omega)
      have h1 : (b0.toNat % 4 * 16 + b1.toNat / 16) % 256 =
          b0.toNat % 4 * 16 + b1.toNat / 16 := Nat.mod_eq_of_lt (by omega)
      have h2 : (b1.toNat % 16 * 4 + b2.toNat / 64) % 256 =
          b1.toNat % 16 * 4 + b2.toNat / 64 := Nat.mod_eq_of_lt (by omega)
      have h3 : (b2.toNat % 64) % 256 = b2.toNat % 64 := Nat.mod_eq_of_lt (by omega)
      have hc0 := b64DecodeChar_encodeChar isUrl (b0.toNat / 4) (by omega)
      have hc1 := b64DecodeChar_encodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16) (by omega)
      have hc2 := b64DecodeChar_encodeChar isUrl (b1.toNat % 16 * 4 + b2.toNat / 64) (by omega)
      have hc3 := b64DecodeChar_encodeChar isUrl (b2.toNat % 64) (by omega)
      have hbEq0 : UInt8.ofNat (b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16) =
          b0 := by
        rw [show b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16 = b0.toNat by omega,
          UInt8.ofNat_toNat]
      have hbEq1 : UInt8.ofNat ((b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 +
          (b1.toNat % 16 * 4 + b2.toNat / 64) / 4) = b1 := by
        rw [show (b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 +
            (b1.toNat % 16 * 4 + b2.toNat / 64) / 4 = b1.toNat by omega, UInt8.ofNat_toNat]
      have hbEq2 : UInt8.ofNat ((b1.toNat % 16 * 4 + b2.toNat / 64) % 4 * 64 + b2.toNat % 64) =
          b2 := by
        rw [show (b1.toNat % 16 * 4 + b2.toNat / 64) % 4 * 64 + b2.toNat % 64 = b2.toNat by omega,
          UInt8.ofNat_toNat]
      by_cases hcond : (rest.isEmpty && usePad) = true
      · have hrestNil : rest = [] := by cases rest <;> simp at hcond <;> rfl
        have hp : usePad = true := by cases usePad <;> simp at hcond <;> rfl
        subst hrestNil; subst hp
        have hne2 : (b64EncodeChar isUrl (b1.toNat % 16 * 4 + b2.toNat / 64) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        have hne3 : (b64EncodeChar isUrl (b2.toNat % 64) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, hne2, hne3,
          Bool.false_eq_true, Bool.and_false, hc0, hc1, hc2, hc3]
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, hbEq0, hbEq1, hbEq2]
      · have hf : (rest.isEmpty && usePad) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hc0, hc1, hc2, hc3, ih]
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, hbEq0, hbEq1, hbEq2]

private theorem b64Dec1_sound (isUrl : Bool) (a0 a1 : UInt8) (v0 v1 : UInt8)
    (h0 : b64DecodeChar isUrl a0 = some v0) (h1 : b64DecodeChar isUrl a1 = some v1)
    (hm : v1.toNat % 16 = 0) :
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)
    b64EncodeChar isUrl (b0.toNat / 4) = a0 ∧
      b64EncodeChar isUrl (b0.toNat % 4 * 16) = a1 := by
  obtain ⟨hc0, hv0⟩ := b64EncodeChar_decodeChar isUrl a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b64EncodeChar_decodeChar isUrl a1 v1 h1
  have hb : (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)).toNat =
      v0.toNat * 4 + v1.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
  refine ⟨?_, ?_⟩
  · simp only [hb, show (v0.toNat * 4 + v1.toNat / 16) / 4 = v0.toNat by omega, hc0]
  · simp only [hb, show (v0.toNat * 4 + v1.toNat / 16) % 4 * 16 = v1.toNat by omega, hc1]

private theorem b64Dec2_sound (isUrl : Bool) (a0 a1 a2 : UInt8) (v0 v1 v2 : UInt8)
    (h0 : b64DecodeChar isUrl a0 = some v0) (h1 : b64DecodeChar isUrl a1 = some v1)
    (h2 : b64DecodeChar isUrl a2 = some v2) (hm : v2.toNat % 4 = 0) :
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)
    let b1 := UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4)
    b64EncodeChar isUrl (b0.toNat / 4) = a0 ∧
      b64EncodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16) = a1 ∧
      b64EncodeChar isUrl (b1.toNat % 16 * 4) = a2 := by
  obtain ⟨hc0, hv0⟩ := b64EncodeChar_decodeChar isUrl a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b64EncodeChar_decodeChar isUrl a1 v1 h1
  obtain ⟨hc2, hv2⟩ := b64EncodeChar_decodeChar isUrl a2 v2 h2
  have hb0 : (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)).toNat =
      v0.toNat * 4 + v1.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
  have hb1 : (UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4)).toNat =
      v1.toNat % 16 * 16 + v2.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [hb0, show (v0.toNat * 4 + v1.toNat / 16) / 4 = v0.toNat by omega, hc0]
  · simp only [hb0, hb1, show (v0.toNat * 4 + v1.toNat / 16) % 4 * 16 +
      (v1.toNat % 16 * 16 + v2.toNat / 4) / 16 = v1.toNat by omega, hc1]
  · simp only [hb1, show (v1.toNat % 16 * 16 + v2.toNat / 4) % 16 * 4 = v2.toNat by omega, hc2]

private theorem b64Chunk3_sound (isUrl : Bool) (a0 a1 a2 a3 v0 v1 v2 v3 : UInt8)
    (h0 : b64DecodeChar isUrl a0 = some v0) (h1 : b64DecodeChar isUrl a1 = some v1)
    (h2 : b64DecodeChar isUrl a2 = some v2) (h3 : b64DecodeChar isUrl a3 = some v3) :
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)
    let b1 := UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4)
    let b2 := UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat)
    b64EncodeChar isUrl (b0.toNat / 4) = a0 ∧
      b64EncodeChar isUrl (b0.toNat % 4 * 16 + b1.toNat / 16) = a1 ∧
      b64EncodeChar isUrl (b1.toNat % 16 * 4 + b2.toNat / 64) = a2 ∧
      b64EncodeChar isUrl (b2.toNat % 64) = a3 := by
  obtain ⟨hc0, hv0⟩ := b64EncodeChar_decodeChar isUrl a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b64EncodeChar_decodeChar isUrl a1 v1 h1
  obtain ⟨hc2, hv2⟩ := b64EncodeChar_decodeChar isUrl a2 v2 h2
  obtain ⟨hc3, hv3⟩ := b64EncodeChar_decodeChar isUrl a3 v3 h3
  have hb0 : (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)).toNat =
      v0.toNat * 4 + v1.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
  have hb1 : (UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4)).toNat =
      v1.toNat % 16 * 16 + v2.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
  have hb2 : (UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat)).toNat =
      v2.toNat % 4 * 64 + v3.toNat := by rw [UInt8.toNat_ofNat']; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hb0, show (v0.toNat * 4 + v1.toNat / 16) / 4 = v0.toNat by omega, hc0]
  · simp only [hb0, hb1, show (v0.toNat * 4 + v1.toNat / 16) % 4 * 16 +
      (v1.toNat % 16 * 16 + v2.toNat / 4) / 16 = v1.toNat by omega, hc1]
  · simp only [hb1, hb2, show (v1.toNat % 16 * 16 + v2.toNat / 4) % 16 * 4 +
      (v2.toNat % 4 * 64 + v3.toNat) / 64 = v2.toNat by omega, hc2]
  · simp only [hb2, show (v2.toNat % 4 * 64 + v3.toNat) % 64 = v3.toNat by omega, hc3]

/-- Strict canonicality for RFC 4648 Base64: any accepted encoding of `bs` equals
`b64EncodeBytes isUrl usePad bs`. -/
theorem b64EncodeBytes_of_decodeBytes (isUrl usePad : Bool) (s bs : List UInt8)
    (hd : b64DecodeBytes isUrl usePad s = some bs) :
    b64EncodeBytes isUrl usePad bs = s := by
  match s with
  | [] => simp [b64DecodeBytes] at hd; subst hd; rfl
  | [_] => simp [b64DecodeBytes] at hd
  | [a0, a1] =>
      simp only [b64DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        cases h0 : b64DecodeChar isUrl a0 with
        | none => simp [h0] at hd
        | some v0 => cases h1 : b64DecodeChar isUrl a1 with
          | none => simp [h0, h1] at hd
          | some v1 =>
              simp only [h0, h1] at hd
              by_cases hmod : (v1.toNat % 16 == 0) = true
              · simp only [hmod, ↓reduceIte, Option.some.injEq] at hd; subst hd
                have hm : v1.toNat % 16 = 0 := by simpa using hmod
                obtain ⟨c0, c1⟩ := b64Dec1_sound isUrl a0 a1 v0 v1 h0 h1 hm
                simp only [b64EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte, c0, c1]
              · simp [hmod] at hd
  | [a0, a1, a2] =>
      simp only [b64DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        cases h0 : b64DecodeChar isUrl a0 with
        | none => simp [h0] at hd
        | some v0 => cases h1 : b64DecodeChar isUrl a1 with
          | none => simp [h0, h1] at hd
          | some v1 => cases h2 : b64DecodeChar isUrl a2 with
            | none => simp [h0, h1, h2] at hd
            | some v2 =>
                simp only [h0, h1, h2] at hd
                by_cases hmod : (v2.toNat % 4 == 0) = true
                · simp only [hmod, ↓reduceIte, Option.some.injEq] at hd; subst hd
                  have hm : v2.toNat % 4 = 0 := by simpa using hmod
                  obtain ⟨c0, c1, c2⟩ := b64Dec2_sound isUrl a0 a1 a2 v0 v1 v2 h0 h1 h2 hm
                  simp only [b64EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte, c0, c1, c2]
                · simp [hmod] at hd
  | a0 :: a1 :: a2 :: a3 :: rest =>
      simp only [b64DecodeBytes] at hd
      by_cases hcond : (rest.isEmpty && usePad) = true
      · have hrestNil : rest = [] := by cases rest <;> simp at hcond <;> rfl
        have hp : usePad = true := by cases usePad <;> simp at hcond <;> rfl
        subst hrestNil; simp only [hcond, ↓reduceIte] at hd
        by_cases hp2 : (a2 == 61 && a3 == 61) = true
        · have ha2 : a2 = 61 := by simp_all
          have ha3 : a3 = 61 := by simp_all
          simp only [hp2, ↓reduceIte] at hd
          cases h0 : b64DecodeChar isUrl a0 with
          | none => simp [h0] at hd
          | some v0 => cases h1 : b64DecodeChar isUrl a1 with
            | none => simp [h0, h1] at hd
            | some v1 =>
                simp only [h0, h1] at hd
                by_cases hmod : (v1.toNat % 16 == 0) = true
                · simp only [hmod, ↓reduceIte, Option.some.injEq] at hd; subst hd
                  have hm : v1.toNat % 16 = 0 := by simpa using hmod
                  obtain ⟨c0, c1⟩ := b64Dec1_sound isUrl a0 a1 v0 v1 h0 h1 hm
                  simp only [b64EncodeBytes, hp, ↓reduceIte, c0, c1, ha2, ha3]
                · simp [hmod] at hd
        · simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hp1 : (a2 != 61 && a3 == 61) = true
          · have ha3 : a3 = 61 := by simp_all
            simp only [hp1, ↓reduceIte] at hd
            cases h0 : b64DecodeChar isUrl a0 with
            | none => simp [h0] at hd
            | some v0 => cases h1 : b64DecodeChar isUrl a1 with
              | none => simp [h0, h1] at hd
              | some v1 => cases h2 : b64DecodeChar isUrl a2 with
                | none => simp [h0, h1, h2] at hd
                | some v2 =>
                    simp only [h0, h1, h2] at hd
                    by_cases hmod : (v2.toNat % 4 == 0) = true
                    · simp only [hmod, ↓reduceIte, Option.some.injEq] at hd; subst hd
                      have hm : v2.toNat % 4 = 0 := by simpa using hmod
                      obtain ⟨c0, c1, c2⟩ := b64Dec2_sound isUrl a0 a1 a2 v0 v1 v2 h0 h1 h2 hm
                      simp only [b64EncodeBytes, hp, ↓reduceIte, c0, c1, c2, ha3]
                    · simp [hmod] at hd
          · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hd
            cases h0 : b64DecodeChar isUrl a0 with
            | none => simp [h0] at hd
            | some v0 => cases h1 : b64DecodeChar isUrl a1 with
              | none => simp [h0, h1] at hd
              | some v1 => cases h2 : b64DecodeChar isUrl a2 with
                | none => simp [h0, h1, h2] at hd
                | some v2 => cases h3 : b64DecodeChar isUrl a3 with
                  | none => simp [h0, h1, h2, h3] at hd
                  | some v3 =>
                      simp only [h0, h1, h2, h3, Option.some.injEq] at hd; subst hd
                      obtain ⟨c0, c1, c2, c3⟩ := b64Chunk3_sound isUrl _ _ _ _ _ _ _ _ h0 h1 h2 h3
                      simp only [b64EncodeBytes, c0, c1, c2, c3]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hd
        cases h0 : b64DecodeChar isUrl a0 with
        | none => simp [h0] at hd
        | some v0 => cases h1 : b64DecodeChar isUrl a1 with
          | none => simp [h0, h1] at hd
          | some v1 => cases h2 : b64DecodeChar isUrl a2 with
            | none => simp [h0, h1, h2] at hd
            | some v2 => cases h3 : b64DecodeChar isUrl a3 with
              | none => simp [h0, h1, h2, h3] at hd
              | some v3 => cases hr : b64DecodeBytes isUrl usePad rest with
                | none => simp [h0, h1, h2, h3, hr] at hd
                | some tl =>
                    simp only [h0, h1, h2, h3, hr, Option.some.injEq] at hd; subst hd
                    obtain ⟨c0, c1, c2, c3⟩ := b64Chunk3_sound isUrl _ _ _ _ _ _ _ _ h0 h1 h2 h3
                    have hrec := b64EncodeBytes_of_decodeBytes isUrl usePad rest tl hr
                    simp only [b64EncodeBytes, c0, c1, c2, c3, hrec]

private theorem b32Dec1_encode (isHex : Bool) (b0 : UInt8) :
    b32Dec1 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4)) = some [b0] := by
  have hb0 := b0.toNat_lt
  simp only [b32Dec1]
  rw [b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega)]
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show b0.toNat / 8 < 256 by omega),
    Nat.mod_eq_of_lt (show b0.toNat % 8 * 4 < 256 by omega),
    show b0.toNat % 8 * 4 % 4 = 0 by omega, beq_self_eq_true, ↓reduceIte,
    show b0.toNat / 8 * 8 + b0.toNat % 8 * 4 / 4 = b0.toNat by omega, UInt8.ofNat_toNat]

private theorem b32Dec2_encode (isHex : Bool) (b0 b1 : UInt8) :
    b32Dec2 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16)) = some [b0, b1] := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  simp only [b32Dec2]
  rw [b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega)]
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show b0.toNat / 8 < 256 by omega),
    Nat.mod_eq_of_lt (show b0.toNat % 8 * 4 + b1.toNat / 64 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 64 / 2 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 2 * 16 < 256 by omega),
    show b1.toNat % 2 * 16 % 16 = 0 by omega, beq_self_eq_true, ↓reduceIte,
    show b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4 = b0.toNat by omega,
    show (b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 + b1.toNat % 64 / 2 * 2 +
      b1.toNat % 2 * 16 / 16 = b1.toNat by omega, UInt8.ofNat_toNat]

private theorem b32Dec3_encode (isHex : Bool) (b0 b1 b2 : UInt8) :
    b32Dec3 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16))
      (b32EncodeChar isHex (b2.toNat % 16 * 2)) = some [b0, b1, b2] := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
  simp only [b32Dec3]
  rw [b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega)]
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show b0.toNat / 8 < 256 by omega),
    Nat.mod_eq_of_lt (show b0.toNat % 8 * 4 + b1.toNat / 64 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 64 / 2 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 2 * 16 + b2.toNat / 16 < 256 by omega),
    Nat.mod_eq_of_lt (show b2.toNat % 16 * 2 < 256 by omega),
    show b2.toNat % 16 * 2 % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte,
    show b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4 = b0.toNat by omega,
    show (b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 + b1.toNat % 64 / 2 * 2 +
      (b1.toNat % 2 * 16 + b2.toNat / 16) / 16 = b1.toNat by omega,
    show (b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 + b2.toNat % 16 * 2 / 2 = b2.toNat by omega,
    UInt8.ofNat_toNat]

private theorem b32Dec4_encode (isHex : Bool) (b0 b1 b2 b3 : UInt8) :
    b32Dec4 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16))
      (b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128))
      (b32EncodeChar isHex (b3.toNat % 128 / 4))
      (b32EncodeChar isHex (b3.toNat % 4 * 8)) = some [b0, b1, b2, b3] := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  simp only [b32Dec4]
  rw [b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega),
    b32DecodeChar_encodeChar isHex _ (by omega)]
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show b0.toNat / 8 < 256 by omega),
    Nat.mod_eq_of_lt (show b0.toNat % 8 * 4 + b1.toNat / 64 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 64 / 2 < 256 by omega),
    Nat.mod_eq_of_lt (show b1.toNat % 2 * 16 + b2.toNat / 16 < 256 by omega),
    Nat.mod_eq_of_lt (show b2.toNat % 16 * 2 + b3.toNat / 128 < 256 by omega),
    Nat.mod_eq_of_lt (show b3.toNat % 128 / 4 < 256 by omega),
    Nat.mod_eq_of_lt (show b3.toNat % 4 * 8 < 256 by omega),
    show b3.toNat % 4 * 8 % 8 = 0 by omega, beq_self_eq_true, ↓reduceIte,
    show b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4 = b0.toNat by omega,
    show (b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 + b1.toNat % 64 / 2 * 2 +
      (b1.toNat % 2 * 16 + b2.toNat / 16) / 16 = b1.toNat by omega,
    show (b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 +
      (b2.toNat % 16 * 2 + b3.toNat / 128) / 2 = b2.toNat by omega,
    show (b2.toNat % 16 * 2 + b3.toNat / 128) % 2 * 128 + b3.toNat % 128 / 4 * 4 +
      b3.toNat % 4 * 8 / 8 = b3.toNat by omega,
    UInt8.ofNat_toNat]

/-- RFC 4648 Base32 round-trip theorem (`decode (encode bs) = some bs`). -/
theorem b32DecodeBytes_encodeBytes (isHex usePad : Bool) (bs : List UInt8) :
    b32DecodeBytes isHex usePad (b32EncodeBytes isHex usePad bs) = some bs := by
  match bs with
  | [] => rfl
  | [b0] =>
      simp only [b32EncodeBytes]
      cases usePad <;> simp only [b32DecodeBytes, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, Bool.true_and, beq_self_eq_true, b32Dec1_encode]
  | [b0, b1] =>
      simp only [b32EncodeBytes]
      cases usePad
      · simp only [b32DecodeBytes, Bool.false_eq_true, ↓reduceIte, b32Dec2_encode]
      · have hq2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hn2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn3 : (b32EncodeChar isHex (b1.toNat % 2 * 16) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        simp only [b32DecodeBytes, List.isEmpty_nil, hq2, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hn2, hn3, beq_self_eq_true, Bool.and_self,
          b32Dec2_encode]
  | [b0, b1, b2] =>
      simp only [b32EncodeBytes]
      cases usePad
      · simp only [b32DecodeBytes, Bool.false_eq_true, ↓reduceIte, b32Dec3_encode]
      · have hq2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hq4 : (b32EncodeChar isHex (b2.toNat % 16 * 2) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hn2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn3 : (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn4 : (b32EncodeChar isHex (b2.toNat % 16 * 2) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        simp only [b32DecodeBytes, List.isEmpty_nil, hq2, hq4, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hn2, hn3, hn4, beq_self_eq_true,
          Bool.and_self, b32Dec3_encode]
  | [b0, b1, b2, b3] =>
      simp only [b32EncodeBytes]
      cases usePad
      · simp only [b32DecodeBytes, Bool.false_eq_true, ↓reduceIte, b32Dec4_encode]
      · have hq2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hq4 : (b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hq5 : (b32EncodeChar isHex (b3.toNat % 128 / 4) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        have hn2 : (b32EncodeChar isHex (b1.toNat % 64 / 2) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn3 : (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn4 : (b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn5 : (b32EncodeChar isHex (b3.toNat % 128 / 4) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        have hn6 : (b32EncodeChar isHex (b3.toNat % 4 * 8) != 61) = true :=
          bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex _)
        simp only [b32DecodeBytes, List.isEmpty_nil, hq2, hq4, hq5, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, hn2, hn3, hn4, hn5, hn6,
          beq_self_eq_true, Bool.and_self, b32Dec4_encode]
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
      have hb3 := b3.toNat_lt; have hb4 := b4.toNat_lt
      have ih := b32DecodeBytes_encodeBytes isHex usePad rest
      simp only [b32EncodeBytes, b32DecodeBytes, b32EncodeBytes_eq_nil_iff]
      have h0 : b0.toNat / 8 % 256 = b0.toNat / 8 := Nat.mod_eq_of_lt (by omega)
      have h1 : (b0.toNat % 8 * 4 + b1.toNat / 64) % 256 =
          b0.toNat % 8 * 4 + b1.toNat / 64 := Nat.mod_eq_of_lt (by omega)
      have h2 : (b1.toNat % 64 / 2) % 256 = b1.toNat % 64 / 2 := Nat.mod_eq_of_lt (by omega)
      have h3 : (b1.toNat % 2 * 16 + b2.toNat / 16) % 256 =
          b1.toNat % 2 * 16 + b2.toNat / 16 := Nat.mod_eq_of_lt (by omega)
      have h4 : (b2.toNat % 16 * 2 + b3.toNat / 128) % 256 =
          b2.toNat % 16 * 2 + b3.toNat / 128 := Nat.mod_eq_of_lt (by omega)
      have h5 : (b3.toNat % 128 / 4) % 256 = b3.toNat % 128 / 4 := Nat.mod_eq_of_lt (by omega)
      have h6 : (b3.toNat % 4 * 8 + b4.toNat / 32) % 256 =
          b3.toNat % 4 * 8 + b4.toNat / 32 := Nat.mod_eq_of_lt (by omega)
      have h7 : (b4.toNat % 32) % 256 = b4.toNat % 32 := Nat.mod_eq_of_lt (by omega)
      have hc0 := b32DecodeChar_encodeChar isHex (b0.toNat / 8) (by omega)
      have hc1 := b32DecodeChar_encodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) (by omega)
      have hc2 := b32DecodeChar_encodeChar isHex (b1.toNat % 64 / 2) (by omega)
      have hc3 := b32DecodeChar_encodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) (by omega)
      have hc4 := b32DecodeChar_encodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128) (by omega)
      have hc5 := b32DecodeChar_encodeChar isHex (b3.toNat % 128 / 4) (by omega)
      have hc6 := b32DecodeChar_encodeChar isHex (b3.toNat % 4 * 8 + b4.toNat / 32) (by omega)
      have hc7 := b32DecodeChar_encodeChar isHex (b4.toNat % 32) (by omega)
      have hbEq0 : UInt8.ofNat (b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4) =
          b0 := by
        rw [show b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4 = b0.toNat by omega,
          UInt8.ofNat_toNat]
      have hbEq1 : UInt8.ofNat ((b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 +
          b1.toNat % 64 / 2 * 2 + (b1.toNat % 2 * 16 + b2.toNat / 16) / 16) = b1 := by
        rw [show (b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 + b1.toNat % 64 / 2 * 2 +
            (b1.toNat % 2 * 16 + b2.toNat / 16) / 16 = b1.toNat by omega, UInt8.ofNat_toNat]
      have hbEq2 : UInt8.ofNat ((b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 +
          (b2.toNat % 16 * 2 + b3.toNat / 128) / 2) = b2 := by
        rw [show (b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 +
            (b2.toNat % 16 * 2 + b3.toNat / 128) / 2 = b2.toNat by omega, UInt8.ofNat_toNat]
      have hbEq3 : UInt8.ofNat ((b2.toNat % 16 * 2 + b3.toNat / 128) % 2 * 128 +
          b3.toNat % 128 / 4 * 4 + (b3.toNat % 4 * 8 + b4.toNat / 32) / 8) = b3 := by
        rw [show (b2.toNat % 16 * 2 + b3.toNat / 128) % 2 * 128 + b3.toNat % 128 / 4 * 4 +
            (b3.toNat % 4 * 8 + b4.toNat / 32) / 8 = b3.toNat by omega, UInt8.ofNat_toNat]
      have hbEq4 : UInt8.ofNat ((b3.toNat % 4 * 8 + b4.toNat / 32) % 8 * 32 + b4.toNat % 32) =
          b4 := by
        rw [show (b3.toNat % 4 * 8 + b4.toNat / 32) % 8 * 32 + b4.toNat % 32 = b4.toNat by omega,
          UInt8.ofNat_toNat]
      by_cases hcond : (rest.isEmpty && usePad) = true
      · have hrestNil : rest = [] := by cases rest <;> simp at hcond <;> rfl
        have hp : usePad = true := by cases usePad <;> simp at hcond <;> rfl
        subst hrestNil; subst hp
        have hne7 : (b32EncodeChar isHex (b4.toNat % 32) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, hne7, Bool.and_false,
          Bool.false_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, h4, h5, h6, h7,
          hbEq0, hbEq1, hbEq2, hbEq3, hbEq4]
      · have hf : (rest.isEmpty && usePad) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte,
          hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ih]
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, h4, h5, h6, h7,
          hbEq0, hbEq1, hbEq2, hbEq3, hbEq4]

private theorem b32Dec1_sound (isHex : Bool) (a0 a1 : UInt8) (bs : List UInt8)
    (hd : b32Dec1 isHex a0 a1 = some bs) :
    ∃ b0, bs = [b0] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4) = a1 := by
  simp only [b32Dec1] at hd
  split at hd
  · next v0 v1 h0 h1 =>
      by_cases hm : (v1.toNat % 4 == 0) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; subst hd
        have hmod : v1.toNat % 4 = 0 := by simpa using hm
        obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
        obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
        have hb : (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toNat =
            v0.toNat * 8 + v1.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
        exact ⟨_, rfl,
          by simp only [hb, show (v0.toNat * 8 + v1.toNat / 4) / 8 = v0.toNat by omega, hc0],
          by simp only [hb, show (v0.toNat * 8 + v1.toNat / 4) % 8 * 4 = v1.toNat by omega, hc1]⟩
      · simp [hm] at hd
  · contradiction

private theorem b32Dec2_sound (isHex : Bool) (a0 a1 a2 a3 : UInt8) (bs : List UInt8)
    (hd : b32Dec2 isHex a0 a1 a2 a3 = some bs) :
    ∃ b0 b1, bs = [b0, b1] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16) = a3 := by
  simp only [b32Dec2] at hd
  split at hd
  · next v0 v1 v2 v3 h0 h1 h2 h3 =>
      by_cases hm : (v3.toNat % 16 == 0) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; subst hd
        have hmod : v3.toNat % 16 = 0 := by simpa using hm
        obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
        obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
        obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
        obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
        have hb0 : (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toNat =
            v0.toNat * 8 + v1.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
        have hb1 : (UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16)).toNat =
            v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
        refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
        · simp only [hb0, show (v0.toNat * 8 + v1.toNat / 4) / 8 = v0.toNat by omega, hc0]
        · simp only [hb0, hb1, show (v0.toNat * 8 + v1.toNat / 4) % 8 * 4 +
            (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) / 64 = v1.toNat by omega, hc1]
        · simp only [hb1, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 64 / 2 =
            v2.toNat by omega, hc2]
        · simp only [hb1, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 2 * 16 =
            v3.toNat by omega, hc3]
      · simp [hm] at hd
  · contradiction

private theorem b32Dec3_sound (isHex : Bool) (a0 a1 a2 a3 a4 : UInt8) (bs : List UInt8)
    (hd : b32Dec3 isHex a0 a1 a2 a3 a4 = some bs) :
    ∃ b0 b1 b2, bs = [b0, b1, b2] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) = a3 ∧
      b32EncodeChar isHex (b2.toNat % 16 * 2) = a4 := by
  simp only [b32Dec3] at hd
  split at hd
  · next v0 v1 v2 v3 v4 h0 h1 h2 h3 h4 =>
      by_cases hm : (v4.toNat % 2 == 0) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; subst hd
        have hmod : v4.toNat % 2 = 0 := by simpa using hm
        obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
        obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
        obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
        obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
        obtain ⟨hc4, hv4⟩ := b32EncodeChar_decodeChar isHex a4 v4 h4
        have hb0 : (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toNat =
            v0.toNat * 8 + v1.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
        have hb1 : (UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16)).toNat =
            v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
        have hb2 : (UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2)).toNat =
            v3.toNat % 16 * 16 + v4.toNat / 2 := by rw [UInt8.toNat_ofNat']; omega
        refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hb0, show (v0.toNat * 8 + v1.toNat / 4) / 8 = v0.toNat by omega, hc0]
        · simp only [hb0, hb1, show (v0.toNat * 8 + v1.toNat / 4) % 8 * 4 +
            (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) / 64 = v1.toNat by omega, hc1]
        · simp only [hb1, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 64 / 2 =
            v2.toNat by omega, hc2]
        · simp only [hb1, hb2, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 2 * 16 +
            (v3.toNat % 16 * 16 + v4.toNat / 2) / 16 = v3.toNat by omega, hc3]
        · simp only [hb2, show (v3.toNat % 16 * 16 + v4.toNat / 2) % 16 * 2 =
            v4.toNat by omega, hc4]
      · simp [hm] at hd
  · contradiction

private theorem b32Dec4_sound (isHex : Bool) (a0 a1 a2 a3 a4 a5 a6 : UInt8) (bs : List UInt8)
    (hd : b32Dec4 isHex a0 a1 a2 a3 a4 a5 a6 = some bs) :
    ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) = a3 ∧
      b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128) = a4 ∧
      b32EncodeChar isHex (b3.toNat % 128 / 4) = a5 ∧
      b32EncodeChar isHex (b3.toNat % 4 * 8) = a6 := by
  simp only [b32Dec4] at hd
  split at hd
  · next v0 v1 v2 v3 v4 v5 v6 h0 h1 h2 h3 h4 h5 h6 =>
      by_cases hm : (v6.toNat % 8 == 0) = true
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hd; subst hd
        have hmod : v6.toNat % 8 = 0 := by simpa using hm
        obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
        obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
        obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
        obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
        obtain ⟨hc4, hv4⟩ := b32EncodeChar_decodeChar isHex a4 v4 h4
        obtain ⟨hc5, hv5⟩ := b32EncodeChar_decodeChar isHex a5 v5 h5
        obtain ⟨hc6, hv6⟩ := b32EncodeChar_decodeChar isHex a6 v6 h6
        have hb0 : (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toNat =
            v0.toNat * 8 + v1.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
        have hb1 : (UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16)).toNat =
            v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
        have hb2 : (UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2)).toNat =
            v3.toNat % 16 * 16 + v4.toNat / 2 := by rw [UInt8.toNat_ofNat']; omega
        have hb3 : (UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8)).toNat =
            v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8 := by rw [UInt8.toNat_ofNat']; omega
        refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hb0, show (v0.toNat * 8 + v1.toNat / 4) / 8 = v0.toNat by omega, hc0]
        · simp only [hb0, hb1, show (v0.toNat * 8 + v1.toNat / 4) % 8 * 4 +
            (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) / 64 = v1.toNat by omega, hc1]
        · simp only [hb1, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 64 / 2 =
            v2.toNat by omega, hc2]
        · simp only [hb1, hb2, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 2 * 16 +
            (v3.toNat % 16 * 16 + v4.toNat / 2) / 16 = v3.toNat by omega, hc3]
        · simp only [hb2, hb3, show (v3.toNat % 16 * 16 + v4.toNat / 2) % 16 * 2 +
            (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) / 128 = v4.toNat by omega, hc4]
        · simp only [hb3, show (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) % 128 / 4 =
            v5.toNat by omega, hc5]
        · simp only [hb3, show (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) % 4 * 8 =
            v6.toNat by omega, hc6]
      · simp [hm] at hd
  · contradiction

private theorem b32Chunk5_sound (isHex : Bool) (a0 a1 a2 a3 a4 a5 a6 a7
    v0 v1 v2 v3 v4 v5 v6 v7 : UInt8)
    (h0 : b32DecodeChar isHex a0 = some v0) (h1 : b32DecodeChar isHex a1 = some v1)
    (h2 : b32DecodeChar isHex a2 = some v2) (h3 : b32DecodeChar isHex a3 = some v3)
    (h4 : b32DecodeChar isHex a4 = some v4) (h5 : b32DecodeChar isHex a5 = some v5)
    (h6 : b32DecodeChar isHex a6 = some v6) (h7 : b32DecodeChar isHex a7 = some v7) :
    let b0 := UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)
    let b1 := UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16)
    let b2 := UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2)
    let b3 := UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8)
    let b4 := UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat)
    b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) = a3 ∧
      b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128) = a4 ∧
      b32EncodeChar isHex (b3.toNat % 128 / 4) = a5 ∧
      b32EncodeChar isHex (b3.toNat % 4 * 8 + b4.toNat / 32) = a6 ∧
      b32EncodeChar isHex (b4.toNat % 32) = a7 := by
  obtain ⟨c0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
  obtain ⟨c1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
  obtain ⟨c2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
  obtain ⟨c3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
  obtain ⟨c4, hv4⟩ := b32EncodeChar_decodeChar isHex a4 v4 h4
  obtain ⟨c5, hv5⟩ := b32EncodeChar_decodeChar isHex a5 v5 h5
  obtain ⟨c6, hv6⟩ := b32EncodeChar_decodeChar isHex a6 v6 h6
  obtain ⟨c7, hv7⟩ := b32EncodeChar_decodeChar isHex a7 v7 h7
  have hb0 : (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)).toNat =
      v0.toNat * 8 + v1.toNat / 4 := by rw [UInt8.toNat_ofNat']; omega
  have hb1 : (UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16)).toNat =
      v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16 := by rw [UInt8.toNat_ofNat']; omega
  have hb2 : (UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2)).toNat =
      v3.toNat % 16 * 16 + v4.toNat / 2 := by rw [UInt8.toNat_ofNat']; omega
  have hb3 : (UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8)).toNat =
      v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8 := by rw [UInt8.toNat_ofNat']; omega
  have hb4 : (UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat)).toNat =
      v6.toNat % 8 * 32 + v7.toNat := by rw [UInt8.toNat_ofNat']; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hb0, show (v0.toNat * 8 + v1.toNat / 4) / 8 = v0.toNat by omega, c0]
  · simp only [hb0, hb1, show (v0.toNat * 8 + v1.toNat / 4) % 8 * 4 +
      (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) / 64 = v1.toNat by omega, c1]
  · simp only [hb1, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 64 / 2 =
      v2.toNat by omega, c2]
  · simp only [hb1, hb2, show (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) % 2 * 16 +
      (v3.toNat % 16 * 16 + v4.toNat / 2) / 16 = v3.toNat by omega, c3]
  · simp only [hb2, hb3, show (v3.toNat % 16 * 16 + v4.toNat / 2) % 16 * 2 +
      (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) / 128 = v4.toNat by omega, c4]
  · simp only [hb3, show (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) % 128 / 4 =
      v5.toNat by omega, c5]
  · simp only [hb3, hb4, show (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) % 4 * 8 +
      (v6.toNat % 8 * 32 + v7.toNat) / 32 = v6.toNat by omega, c6]
  · simp only [hb4, show (v6.toNat % 8 * 32 + v7.toNat) % 32 = v7.toNat by omega, c7]

/-- Strict canonicality for RFC 4648 Base32: any accepted encoding of `bs` equals
`b32EncodeBytes isHex usePad bs`. -/
theorem b32EncodeBytes_of_decodeBytes (isHex usePad : Bool) (s bs : List UInt8)
    (hd : b32DecodeBytes isHex usePad s = some bs) :
    b32EncodeBytes isHex usePad bs = s := by
  match s with
  | [] => simp [b32DecodeBytes] at hd; subst hd; rfl
  | [_] => simp [b32DecodeBytes] at hd
  | [a0, a1] =>
      simp only [b32DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, rfl, h0, h1⟩ := b32Dec1_sound isHex a0 a1 bs hd
        simp only [b32EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte, h0, h1]
  | [_, _, _] => simp [b32DecodeBytes] at hd
  | [a0, a1, a2, a3] =>
      simp only [b32DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, rfl, h0, h1, h2, h3⟩ := b32Dec2_sound isHex a0 a1 a2 a3 bs hd
        simp only [b32EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3]
  | [a0, a1, a2, a3, a4] =>
      simp only [b32DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, b2, rfl, h0, h1, h2, h3, h4⟩ := b32Dec3_sound isHex a0 a1 a2 a3 a4 bs hd
        simp only [b32EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, h4]
  | [_, _, _, _, _, _] => simp [b32DecodeBytes] at hd
  | [a0, a1, a2, a3, a4, a5, a6] =>
      simp only [b32DecodeBytes] at hd
      by_cases hp : usePad = true
      · simp [hp] at hd
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, b2, b3, rfl, h0, h1, h2, h3, h4, h5, h6⟩ :=
          b32Dec4_sound isHex a0 a1 a2 a3 a4 a5 a6 bs hd
        simp only [b32EncodeBytes, hp, Bool.false_eq_true, ↓reduceIte,
          h0, h1, h2, h3, h4, h5, h6]
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      simp only [b32DecodeBytes] at hd
      by_cases hcond : (rest.isEmpty && usePad) = true
      · have hrestNil : rest = [] := by cases rest <;> simp at hcond <;> rfl
        have hp : usePad = true := by cases usePad <;> simp at hcond <;> rfl
        subst hrestNil; subst hp
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hd
        by_cases hp6 : (a2 == 61 && a3 == 61 && a4 == 61 && a5 == 61 &&
            a6 == 61 && a7 == 61) = true
        · have h2 : a2 = 61 := by simp_all
          have h3 : a3 = 61 := by simp_all
          have h4 : a4 = 61 := by simp_all
          have h5 : a5 = 61 := by simp_all
          have h6 : a6 = 61 := by simp_all
          have h7 : a7 = 61 := by simp_all
          simp only [hp6, ↓reduceIte] at hd
          obtain ⟨b0, rfl, c0, c1⟩ := b32Dec1_sound isHex a0 a1 bs hd
          simp only [b32EncodeBytes, ↓reduceIte, c0, c1, h2, h3, h4, h5, h6, h7]
        · simp only [hp6, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hp4 : (a2 != 61 && a3 != 61 && a4 == 61 && a5 == 61 &&
              a6 == 61 && a7 == 61) = true
          · have h4 : a4 = 61 := by simp_all
            have h5 : a5 = 61 := by simp_all
            have h6 : a6 = 61 := by simp_all
            have h7 : a7 = 61 := by simp_all
            simp only [hp4, ↓reduceIte] at hd
            obtain ⟨b0, b1, rfl, c0, c1, c2, c3⟩ := b32Dec2_sound isHex a0 a1 a2 a3 bs hd
            simp only [b32EncodeBytes, ↓reduceIte, c0, c1, c2, c3, h4, h5, h6, h7]
          · simp only [hp4, Bool.false_eq_true, ↓reduceIte] at hd
            by_cases hp3 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 == 61 &&
                a6 == 61 && a7 == 61) = true
            · have h5 : a5 = 61 := by simp_all
              have h6 : a6 = 61 := by simp_all
              have h7 : a7 = 61 := by simp_all
              simp only [hp3, ↓reduceIte] at hd
              obtain ⟨b0, b1, b2, rfl, c0, c1, c2, c3, c4⟩ :=
                b32Dec3_sound isHex a0 a1 a2 a3 a4 bs hd
              simp only [b32EncodeBytes, ↓reduceIte, c0, c1, c2, c3, c4, h5, h6, h7]
            · simp only [hp3, Bool.false_eq_true, ↓reduceIte] at hd
              by_cases hp1 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 != 61 &&
                  a6 != 61 && a7 == 61) = true
              · have h7 : a7 = 61 := by simp_all
                simp only [hp1, ↓reduceIte] at hd
                obtain ⟨b0, b1, b2, b3, rfl, c0, c1, c2, c3, c4, c5, c6⟩ :=
                  b32Dec4_sound isHex a0 a1 a2 a3 a4 a5 a6 bs hd
                simp only [b32EncodeBytes, ↓reduceIte, c0, c1, c2, c3, c4, c5, c6, h7]
              · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hd
                split at hd
                · next v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2 h3 h4 h5 h6 h7 =>
                    simp only [Option.some.injEq] at hd; subst hd
                    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := b32Chunk5_sound isHex
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
                    simp only [b32EncodeBytes, c0, c1, c2, c3, c4, c5, c6, c7]
                · contradiction
      · have hf : (rest.isEmpty && usePad) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hd
        split at hd
        · next v0 v1 v2 v3 v4 v5 v6 v7 tl h0 h1 h2 h3 h4 h5 h6 h7 hr =>
            simp only [Option.some.injEq] at hd; subst hd
            obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := b32Chunk5_sound isHex
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
            have hrec := b32EncodeBytes_of_decodeBytes isHex usePad rest tl hr
            simp only [b32EncodeBytes, c0, c1, c2, c3, c4, c5, c6, c7, hrec]
        · contradiction

/-! ## 3. Branchless Constant-Time Character Codecs & Pure Helpers (`<= std3`) -/

/-- Return type for verified Base64/Base32 encoders (`size | errTruncated`). -/
abbrev B64EncodeRetTy : HareTy := .tagged [.size, errTruncated]

/-- Return type for verified Base64/Base32 decoders (`size | errInvalid | errTruncated`). -/
abbrev B64DecodeRetTy : HareTy := .tagged [.size, errInvalid, errTruncated]

/-- Spec for RFC 4648 Base64 encoding into `dst` from `src`. -/
def b64EncodePureSpec (isUrl usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  if dstLen < b64EncodedLenNat usePad sbs.length then .truncated
  else .ok (b64EncodeBytes isUrl usePad sbs)

/-- Spec for RFC 4648 Base64 decoding into `dst` from `src`. -/
def b64DecodePureSpec (isUrl usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  match b64DecodeBytes isUrl usePad sbs with
  | none => .invalid
  | some out => if dstLen < out.length then .truncated else .ok out

/-- Spec for RFC 4648 Base32 encoding into `dst` from `src`. -/
def b32EncodePureSpec (isHex usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  if dstLen < b32EncodedLenNat usePad sbs.length then .truncated
  else .ok (b32EncodeBytes isHex usePad sbs)

/-- Spec for RFC 4648 Base32 decoding into `dst` from `src`. -/
def b32DecodePureSpec (isHex usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  match b32DecodeBytes isHex usePad sbs with
  | none => .invalid
  | some out => if dstLen < out.length then .truncated else .ok out

end

/-! ### 3a. Shared BitVec / List / Memory Helpers -/

private theorem b64EncodeBytes_append_mul3 (isUrl usePad : Bool) (xs ys : List UInt8)
    (hx : xs.length % 3 = 0) :
    b64EncodeBytes isUrl usePad (xs ++ ys) =
      b64EncodeBytes isUrl usePad xs ++ b64EncodeBytes isUrl usePad ys := by
  match xs with
  | [] => rfl
  | [a] => simp at hx
  | [a, b] => simp at hx
  | a :: b :: c :: rest =>
      have hrest : rest.length % 3 = 0 := by simp only [List.length_cons] at hx; omega
      simp only [List.cons_append, b64EncodeBytes,
        b64EncodeBytes_append_mul3 isUrl usePad rest ys hrest]

private theorem b32EncodeBytes_append_mul5 (isHex usePad : Bool) (xs ys : List UInt8)
    (hx : xs.length % 5 = 0) :
    b32EncodeBytes isHex usePad (xs ++ ys) =
      b32EncodeBytes isHex usePad xs ++ b32EncodeBytes isHex usePad ys := by
  match xs with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hx
  | a :: b :: c :: d :: e :: rest =>
      have hrest : rest.length % 5 = 0 := by simp only [List.length_cons] at hx; omega
      simp only [List.cons_append, b32EncodeBytes,
        b32EncodeBytes_append_mul5 isHex usePad rest ys hrest]

private theorem list_drop_eq_take_drop {α : Type} (xs : List α) (n k : Nat) :
    (xs.drop n).take k ++ xs.drop (n + k) = xs.drop n := by
  conv => rhs; rw [← List.take_append_drop (l := xs.drop n) (i := k)]
  simp [List.drop_drop]

theorem sliceBytes_mkLenCap {s : SliceVal} (hwf : s.Wf) {bs : List UInt8} {m : _root_.Mem 64} :
    sliceBytes ⟨s.data, s.len, s.len⟩ bs m ↔ sliceBytes s bs m := by
  constructor
  · intro ⟨_, hlen, hdata⟩; exact ⟨hwf, hlen, hdata⟩
  · intro ⟨_, hlen, hdata⟩; exact ⟨⟨by simp, hwf.2⟩, hlen, hdata⟩

private theorem wp_call_pure2 {a b r retTy : HareTy} (S : FnSpec [a, b] r)
    (x : Val a) (y : Val b) (f : Val a → Val b → Val r)
    (hSpec : ∀ Q A m, Q (f x y) m → S ⟨x, y, ()⟩ m Q A)
    (Q : Post r) (R : Post retTy) (A : AbortPost) (m : _root_.Mem 64)
    (hQ : Q (f x y) m) :
    Expr.Wp [] Q R A (.call S (.cons (.var x) (.cons (.var y) .nil))) m := by
  cases r <;> dsimp only [Expr.Wp, ExprList.Wp, unwind] <;>
    exact ⟨Q, A, hSpec Q A m hQ, fun _ _ h => h, fun _ _ h => h⟩

end LeanQbe.T.Frontend.Hare.Std
