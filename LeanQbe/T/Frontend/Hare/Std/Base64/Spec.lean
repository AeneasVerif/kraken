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
noncomputable def b64EncodeChar (isUrl : Bool) (n : Nat) : UInt8 :=
  let d := n % 64
  if d < 26 then UInt8.ofNat (d + 65)
  else if d < 52 then UInt8.ofNat (d + 71)
  else if d < 62 then UInt8.ofNat (d - 4)
  else if d == 62 then if isUrl then 45 else 43
  else if isUrl then 95 else 47

/-- Decode an ASCII byte in RFC 4648 Base64 alphabet (`isUrl = false`: `+/` else `-_`). -/
noncomputable def b64DecodeChar (isUrl : Bool) (c : UInt8) : Option UInt8 :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (UInt8.ofNat (c.toNat - 65))
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then some (UInt8.ofNat (c.toNat - 71))
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (UInt8.ofNat (c.toNat + 4))
  else if c == (if isUrl then 45 else 43) then some 62
  else if c == (if isUrl then 95 else 47) then some 63
  else none

/-- Encoded byte length of `n` bytes in Base64. -/
noncomputable def b64EncodedLenNat (usePad : Bool) (n : Nat) : Nat :=
  let q := (n / 3) * 4
  match n % 3 with
  | 0 => q
  | 1 => q + if usePad then 4 else 2
  | _ => q + if usePad then 4 else 3

/-- Encode byte list `bs` in RFC 4648 Base64 (`isUrl`, `usePad`). -/
noncomputable def b64EncodeBytes (isUrl usePad : Bool) : List UInt8 → List UInt8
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
noncomputable def b64DecodeBytes (isUrl usePad : Bool) : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | [a0, a1] =>
      if usePad then none
      else
        (b64DecodeChar isUrl a0).bind fun v0 =>
        (b64DecodeChar isUrl a1).bind fun v1 =>
        if v1.toNat % 16 == 0 then some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)]
        else none
  | [a0, a1, a2] =>
      if usePad then none
      else
        (b64DecodeChar isUrl a0).bind fun v0 =>
        (b64DecodeChar isUrl a1).bind fun v1 =>
        (b64DecodeChar isUrl a2).bind fun v2 =>
        if v2.toNat % 4 == 0 then
          some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
            UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)]
        else none
  | a0 :: a1 :: a2 :: a3 :: rest =>
      if rest.isEmpty && usePad then
        if a2 == 61 && a3 == 61 then
          (b64DecodeChar isUrl a0).bind fun v0 =>
          (b64DecodeChar isUrl a1).bind fun v1 =>
          if v1.toNat % 16 == 0 then some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)]
          else none
        else if a2 != 61 && a3 == 61 then
          (b64DecodeChar isUrl a0).bind fun v0 =>
          (b64DecodeChar isUrl a1).bind fun v1 =>
          (b64DecodeChar isUrl a2).bind fun v2 =>
          if v2.toNat % 4 == 0 then
            some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
              UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4)]
          else none
        else
          (b64DecodeChar isUrl a0).bind fun v0 =>
          (b64DecodeChar isUrl a1).bind fun v1 =>
          (b64DecodeChar isUrl a2).bind fun v2 =>
          (b64DecodeChar isUrl a3).bind fun v3 =>
          some [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
            UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4),
            UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat)]
      else
        (b64DecodeChar isUrl a0).bind fun v0 =>
        (b64DecodeChar isUrl a1).bind fun v1 =>
        (b64DecodeChar isUrl a2).bind fun v2 =>
        (b64DecodeChar isUrl a3).bind fun v3 =>
        (b64DecodeBytes isUrl usePad rest).bind fun tl =>
        some (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ::
          UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4) ::
          UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat) :: tl)

/-- Encode a 5-bit value (`0..31`) to RFC 4648 Base32 (`isHex = false`: `A-Z2-7`, else `0-9A-V`). -/
noncomputable def b32EncodeChar (isHex : Bool) (n : Nat) : UInt8 :=
  let d := n % 32
  if isHex then
    if d < 10 then UInt8.ofNat (d + 48) else UInt8.ofNat (d + 55)
  else
    if d < 26 then UInt8.ofNat (d + 65) else UInt8.ofNat (d + 24)

/-- Decode an ASCII byte in RFC 4648 Base32 alphabet (`isHex = false`: `A-Z2-7`, else `0-9A-V`). -/
noncomputable def b32DecodeChar (isHex : Bool) (c : UInt8) : Option UInt8 :=
  if isHex then
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (UInt8.ofNat (c.toNat - 48))
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 86 then some (UInt8.ofNat (c.toNat - 55))
    else none
  else
    if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (UInt8.ofNat (c.toNat - 65))
    else if 50 ≤ c.toNat ∧ c.toNat ≤ 55 then some (UInt8.ofNat (c.toNat - 24))
    else none

/-- Encoded byte length of `n` bytes in Base32. -/
noncomputable def b32EncodedLenNat (usePad : Bool) (n : Nat) : Nat :=
  let q := (n / 5) * 8
  match n % 5 with
  | 0 => q
  | 1 => q + if usePad then 8 else 2
  | 2 => q + if usePad then 8 else 4
  | 3 => q + if usePad then 8 else 5
  | _ => q + if usePad then 8 else 7

/-- Encode byte list `bs` in RFC 4648 Base32 (`isHex`, `usePad`). -/
noncomputable def b32EncodeBytes (isHex usePad : Bool) : List UInt8 → List UInt8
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
noncomputable def b32Dec1 (isHex : Bool) (a0 a1 : UInt8) : Option (List UInt8) :=
  (b32DecodeChar isHex a0).bind fun v0 =>
  (b32DecodeChar isHex a1).bind fun v1 =>
  if v1.toNat % 4 == 0 then some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4)] else none

/-- Decode 4-char Base32 quantum (2 bytes). -/
noncomputable def b32Dec2 (isHex : Bool) (a0 a1 a2 a3 : UInt8) : Option (List UInt8) :=
  (b32DecodeChar isHex a0).bind fun v0 =>
  (b32DecodeChar isHex a1).bind fun v1 =>
  (b32DecodeChar isHex a2).bind fun v2 =>
  (b32DecodeChar isHex a3).bind fun v3 =>
  if v3.toNat % 16 == 0 then
    some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
      UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16)]
  else none

/-- Decode 5-char Base32 quantum (3 bytes). -/
noncomputable def b32Dec3 (isHex : Bool) (a0 a1 a2 a3 a4 : UInt8) : Option (List UInt8) :=
  (b32DecodeChar isHex a0).bind fun v0 =>
  (b32DecodeChar isHex a1).bind fun v1 =>
  (b32DecodeChar isHex a2).bind fun v2 =>
  (b32DecodeChar isHex a3).bind fun v3 =>
  (b32DecodeChar isHex a4).bind fun v4 =>
  if v4.toNat % 2 == 0 then
    some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
      UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
      UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2)]
  else none

/-- Decode 7-char Base32 quantum (4 bytes). -/
noncomputable def b32Dec4 (isHex : Bool) (a0 a1 a2 a3 a4 a5 a6 : UInt8) : Option (List UInt8) :=
  (b32DecodeChar isHex a0).bind fun v0 =>
  (b32DecodeChar isHex a1).bind fun v1 =>
  (b32DecodeChar isHex a2).bind fun v2 =>
  (b32DecodeChar isHex a3).bind fun v3 =>
  (b32DecodeChar isHex a4).bind fun v4 =>
  (b32DecodeChar isHex a5).bind fun v5 =>
  (b32DecodeChar isHex a6).bind fun v6 =>
  if v6.toNat % 8 == 0 then
    some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
      UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
      UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
      UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8)]
  else none

/-- Strict RFC 4648 Base32 decoder rejecting non-canonical trailing pad bits, invalid lengths
`% 8 ∈ {1, 3, 6}`, and misplaced `'='`. -/
noncomputable def b32DecodeBytes (isHex usePad : Bool) : List UInt8 → Option (List UInt8)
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
          (b32DecodeChar isHex a0).bind fun v0 =>
          (b32DecodeChar isHex a1).bind fun v1 =>
          (b32DecodeChar isHex a2).bind fun v2 =>
          (b32DecodeChar isHex a3).bind fun v3 =>
          (b32DecodeChar isHex a4).bind fun v4 =>
          (b32DecodeChar isHex a5).bind fun v5 =>
          (b32DecodeChar isHex a6).bind fun v6 =>
          (b32DecodeChar isHex a7).bind fun v7 =>
          some [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
            UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16),
            UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2),
            UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8),
            UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat)]
      else
        (b32DecodeChar isHex a0).bind fun v0 =>
        (b32DecodeChar isHex a1).bind fun v1 =>
        (b32DecodeChar isHex a2).bind fun v2 =>
        (b32DecodeChar isHex a3).bind fun v3 =>
        (b32DecodeChar isHex a4).bind fun v4 =>
        (b32DecodeChar isHex a5).bind fun v5 =>
        (b32DecodeChar isHex a6).bind fun v6 =>
        (b32DecodeChar isHex a7).bind fun v7 =>
        (b32DecodeBytes isHex usePad rest).bind fun tl =>
        some (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ::
          UInt8.ofNat ((v1.toNat % 4) * 64 + v2.toNat * 2 + v3.toNat / 16) ::
          UInt8.ofNat ((v3.toNat % 16) * 16 + v4.toNat / 2) ::
          UInt8.ofNat ((v4.toNat % 2) * 128 + v5.toNat * 4 + v6.toNat / 8) ::
          UInt8.ofNat ((v6.toNat % 8) * 32 + v7.toNat) :: tl)
  | _ => none

end

/-! ## 2. Pure Round-Trip & Strict RFC 4648 Canonicality Theorems (`<= std3`) -/

public section

private theorem b64EncodedLenNat_add3 (usePad : Bool) (n : Nat) :
    b64EncodedLenNat usePad (n + 3) = b64EncodedLenNat usePad n + 4 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  dsimp only [b64EncodedLenNat]
  rw [show (n + 3) / 3 = n / 3 + 1 by omega, show (n + 3) % 3 = n % 3 by omega]
  rcases h with hm | hm | hm
  · rw [hm]
    exact show (n / 3 + 1) * 4 = n / 3 * 4 + 4 by omega
  · rw [hm]
    exact show (n / 3 + 1) * 4 + (if usePad then 4 else 2) =
      n / 3 * 4 + (if usePad then 4 else 2) + 4 by omega
  · rw [hm]
    exact show (n / 3 + 1) * 4 + (if usePad then 4 else 3) =
      n / 3 * 4 + (if usePad then 4 else 3) + 4 by omega

theorem b64EncodeBytes_length (isUrl usePad : Bool) (bs : List UInt8) :
    (b64EncodeBytes isUrl usePad bs).length = b64EncodedLenNat usePad bs.length := by
  match bs with
  | [] => rfl
  | [_] =>
      dsimp only [b64EncodeBytes, b64EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | [_, _] =>
      dsimp only [b64EncodeBytes, b64EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | a :: b :: c :: rest =>
      have ih := b64EncodeBytes_length isUrl usePad rest
      dsimp only [b64EncodeBytes]
      rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, ih,
        show (a :: b :: c :: rest).length = rest.length + 3 from rfl, b64EncodedLenNat_add3]

private theorem b32EncodedLenNat_add5 (usePad : Bool) (n : Nat) :
    b32EncodedLenNat usePad (n + 5) = b32EncodedLenNat usePad n + 8 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  dsimp only [b32EncodedLenNat]
  rw [show (n + 5) / 5 = n / 5 + 1 by omega, show (n + 5) % 5 = n % 5 by omega]
  rcases h with hm | hm | hm | hm | hm
  · rw [hm]
    exact show (n / 5 + 1) * 8 = n / 5 * 8 + 8 by omega
  · rw [hm]
    exact show (n / 5 + 1) * 8 + (if usePad then 8 else 2) =
      n / 5 * 8 + (if usePad then 8 else 2) + 8 by omega
  · rw [hm]
    exact show (n / 5 + 1) * 8 + (if usePad then 8 else 4) =
      n / 5 * 8 + (if usePad then 8 else 4) + 8 by omega
  · rw [hm]
    exact show (n / 5 + 1) * 8 + (if usePad then 8 else 5) =
      n / 5 * 8 + (if usePad then 8 else 5) + 8 by omega
  · rw [hm]
    exact show (n / 5 + 1) * 8 + (if usePad then 8 else 7) =
      n / 5 * 8 + (if usePad then 8 else 7) + 8 by omega

theorem b32EncodeBytes_length (isHex usePad : Bool) (bs : List UInt8) :
    (b32EncodeBytes isHex usePad bs).length = b32EncodedLenNat usePad bs.length := by
  match bs with
  | [] => rfl
  | [_] =>
      dsimp only [b32EncodeBytes, b32EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | [_, _] =>
      dsimp only [b32EncodeBytes, b32EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | [_, _, _] =>
      dsimp only [b32EncodeBytes, b32EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | [_, _, _, _] =>
      dsimp only [b32EncodeBytes, b32EncodedLenNat]
      cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] <;> decide
  | a :: b :: c :: d :: e :: rest =>
      have ih := b32EncodeBytes_length isHex usePad rest
      dsimp only [b32EncodeBytes]
      rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons,
        List.length_cons, List.length_cons, List.length_cons, List.length_cons, ih,
        show (a :: b :: c :: d :: e :: rest).length = rest.length + 5 from rfl,
        b32EncodedLenNat_add5]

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
  · have h := hf.1; rw [hd] at h
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
  · have h := hf.2; rw [hd] at h
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

private theorem b64EncodeChar_ne_pad (isUrl : Bool) (n : Nat) :
    b64EncodeChar isUrl n ≠ 61 := by
  have h64 : ∀ i : Fin 64,
      b64EncodeChar false i.1 ≠ 61 ∧ b64EncodeChar true i.1 ≠ 61 := by
    decide
  have hlt : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have heq : b64EncodeChar isUrl n = b64EncodeChar isUrl (n % 64) := by
    dsimp only [b64EncodeChar]; rw [Nat.mod_mod]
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
  · have h := hf.1; rw [hd] at h
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
  · have h := hf.2; rw [hd] at h
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

private theorem b32EncodeChar_ne_pad (isHex : Bool) (n : Nat) :
    b32EncodeChar isHex n ≠ 61 := by
  have h32 : ∀ i : Fin 32,
      b32EncodeChar false i.1 ≠ 61 ∧ b32EncodeChar true i.1 ≠ 61 := by
    decide
  have hlt : n % 32 < 32 := Nat.mod_lt _ (by decide)
  have heq : b32EncodeChar isHex n = b32EncodeChar isHex (n % 32) := by
    dsimp only [b32EncodeChar]; rw [Nat.mod_mod]
  rw [heq]
  cases isHex
  · exact (h32 ⟨n % 32, hlt⟩).1
  · exact (h32 ⟨n % 32, hlt⟩).2

private theorem list_isEmpty_and_true {α : Type} {l : List α} {b : Bool}
    (h : (l.isEmpty && b) = true) : l = [] ∧ b = true := by
  cases l <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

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

private theorem mul_add_div_eq {a b m : Nat} (hm : 0 < m) (hb : b < m) :
    (a * m + b) / m = a := by
  rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mul_add_mod_eq {a b m : Nat} (hb : b < m) :
    (a * m + b) % m = b := by
  rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem div_mul_add_mod_eq (x m : Nat) : x / m * m + x % m = x := by
  rw [Nat.mul_comm (x / m) m]; exact Nat.div_add_mod x m

private theorem mul_mod_zero (a m : Nat) : a * m % m = 0 := Nat.mul_mod_left a m

private theorem mul_div_eq (a : Nat) {m : Nat} (hm : 0 < m) : a * m / m = a :=
  Nat.mul_div_left a hm

private theorem mod_mul_add_lt {x m k y d b : Nat} (hm : 0 < m) (hy : y < d * k)
    (hmk : m * k = b) (_hd : 0 < d) :
    x % m * k + y / d < b := by
  have h1 : (x % m + 1) * k ≤ b := hmk ▸ Nat.mul_le_mul_right k (Nat.mod_lt x hm)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 : y / d < k := Nat.div_lt_of_lt_mul (Nat.mul_comm d k ▸ hy)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h1

private theorem b64_c0_lt {b0 : Nat} (h0 : b0 < 256) : b0 / 4 < 64 :=
  Nat.div_lt_of_lt_mul h0
private theorem b64_c1_lt (b0 : Nat) {b1 : Nat} (h1 : b1 < 256) :
    b0 % 4 * 16 + b1 / 16 < 64 :=
  mod_mul_add_lt (by decide) h1 rfl (by decide)
private theorem b64_c2_lt (b1 : Nat) {b2 : Nat} (h2 : b2 < 256) :
    b1 % 16 * 4 + b2 / 64 < 64 :=
  mod_mul_add_lt (by decide) h2 rfl (by decide)
private theorem b64_c3_lt (b2 : Nat) : b2 % 64 < 64 := Nat.mod_lt b2 (by decide)

private theorem u8_ofNat_lt64 {n : Nat} (h : n < 64) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem b64_rt0 (a : Nat) {b : Nat} (hb : b < 256) :
    a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a := by
  rw [mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul hb), div_mul_add_mod_eq]

private theorem b64_rt1 (a : Nat) {b c : Nat} (hb : b < 256) (hc : c < 256) :
    (a % 4 * 16 + b / 16) % 16 * 16 + (b % 16 * 4 + c / 64) / 4 = b := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul hb),
    mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul hc), div_mul_add_mod_eq]

private theorem b64_rt2 (b : Nat) {c : Nat} (hc : c < 256) :
    (b % 16 * 4 + c / 64) % 4 * 64 + c % 64 = c := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul hc), div_mul_add_mod_eq]

private theorem b64_dec0_u8 {v0 v1 : Nat} (h0 : v0 < 64) (h1 : v1 < 64) :
    (UInt8.ofNat (v0 * 4 + v1 / 16)).toNat = v0 * 4 + v1 / 16 := by
  rw [UInt8.toNat_ofNat']
  have h1' : v1 / 16 < 4 := Nat.div_lt_of_lt_mul h1
  have h0' : (v0 + 1) * 4 ≤ 256 := Nat.mul_le_mul_right 4 h0
  rw [Nat.add_mul, Nat.one_mul] at h0'
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1' _) h0')

private theorem b64_dec1_u8 (v1 : Nat) {v2 : Nat} (h2 : v2 < 64) :
    (UInt8.ofNat (v1 % 16 * 16 + v2 / 4)).toNat = v1 % 16 * 16 + v2 / 4 := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (mod_mul_add_lt (by decide) h2 rfl (by decide))

private theorem b64_dec2_u8 (v2 : Nat) {v3 : Nat} (h3 : v3 < 64) :
    (UInt8.ofNat (v2 % 4 * 64 + v3)).toNat = v2 % 4 * 64 + v3 := by
  rw [UInt8.toNat_ofNat']
  have h : v2 % 4 * 64 + v3 / 1 < 256 := mod_mul_add_lt (by decide) h3 rfl (by decide)
  rw [Nat.div_one] at h; exact Nat.mod_eq_of_lt h

/-- RFC 4648 Base64 round-trip theorem (`decode (encode bs) = some bs`). -/
theorem b64DecodeBytes_encodeBytes (isUrl usePad : Bool) (bs : List UInt8) :
    b64DecodeBytes isUrl usePad (b64EncodeBytes isUrl usePad bs) = some bs := by
  match bs with
  | [] => rfl
  | [b0] =>
      have hc0 := b64_c0_lt b0.toNat_lt
      have hc1 : b0.toNat % 4 * 16 < 64 := by
        simpa using b64_c1_lt b0.toNat (b1 := 0) (by decide)
      have hm0 := u8_ofNat_lt64 hc0
      have hm1 := u8_ofNat_lt64 hc1
      have hrt : b0.toNat / 4 * 4 + b0.toNat % 4 * 16 / 16 = b0.toNat := by
        rw [mul_div_eq _ (by decide), div_mul_add_mod_eq]
      dsimp only [b64EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b64DecodeBytes, Option.bind]
        rw [b64DecodeChar_encodeChar isUrl _ hc0, b64DecodeChar_encodeChar isUrl _ hc1]
        dsimp only
        rw [hm1, mul_mod_zero, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm0, hrt, UInt8.ofNat_toNat]
      · simp only [↓reduceIte]
        dsimp only [b64DecodeBytes, List.isEmpty, Option.bind]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [b64DecodeChar_encodeChar isUrl _ hc0, b64DecodeChar_encodeChar isUrl _ hc1]
        dsimp only
        rw [hm1, mul_mod_zero, beq_self_eq_true]
        simp only [↓reduceIte]
        rw [hm0, hrt, UInt8.ofNat_toNat]
  | [b0, b1] =>
      have hc0 := b64_c0_lt b0.toNat_lt
      have hc1 := b64_c1_lt b0.toNat b1.toNat_lt
      have hc2 : b1.toNat % 16 * 4 < 64 := by
        simpa using b64_c2_lt b1.toNat (b2 := 0) (by decide)
      have h0 := u8_ofNat_lt64 hc0
      have h1 := u8_ofNat_lt64 hc1
      have h2 := u8_ofNat_lt64 hc2
      have hrt1 : (b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 +
          b1.toNat % 16 * 4 / 4 = b1.toNat := by
        simpa using b64_rt1 b0.toNat b1.toNat_lt (c := 0) (by decide)
      dsimp only [b64EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b64DecodeBytes, Option.bind]
        rw [b64DecodeChar_encodeChar isUrl _ hc0, b64DecodeChar_encodeChar isUrl _ hc1,
          b64DecodeChar_encodeChar isUrl _ hc2]
        dsimp only
        rw [h2, mul_mod_zero, beq_self_eq_true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h0, h1, b64_rt0 b0.toNat b1.toNat_lt, hrt1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
      · simp only [↓reduceIte]
        dsimp only [b64DecodeBytes, List.isEmpty, Option.bind]
        have hne : (b64EncodeChar isUrl (b1.toNat % 16 * 4) != 61) = true :=
          bne_iff_ne.mpr (b64EncodeChar_ne_pad isUrl _)
        have hbeq : (b64EncodeChar isUrl (b1.toNat % 16 * 4) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        rw [hbeq, hne, beq_self_eq_true]
        simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        rw [b64DecodeChar_encodeChar isUrl _ hc0, b64DecodeChar_encodeChar isUrl _ hc1,
          b64DecodeChar_encodeChar isUrl _ hc2]
        dsimp only
        rw [h2, mul_mod_zero, beq_self_eq_true]
        simp only [↓reduceIte]
        rw [h0, h1, b64_rt0 b0.toNat b1.toNat_lt, hrt1, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
  | b0 :: b1 :: b2 :: rest =>
      have ih := b64DecodeBytes_encodeBytes isUrl usePad rest
      dsimp only [b64EncodeBytes, b64DecodeBytes, Option.bind]
      rw [b64EncodeBytes_eq_nil_iff]
      have hc0l := b64_c0_lt b0.toNat_lt
      have hc1l := b64_c1_lt b0.toNat b1.toNat_lt
      have hc2l := b64_c2_lt b1.toNat b2.toNat_lt
      have hc3l := b64_c3_lt b2.toNat
      have h0 := u8_ofNat_lt64 hc0l
      have h1 := u8_ofNat_lt64 hc1l
      have h2 := u8_ofNat_lt64 hc2l
      have h3 := u8_ofNat_lt64 hc3l
      have hc0 := b64DecodeChar_encodeChar isUrl _ hc0l
      have hc1 := b64DecodeChar_encodeChar isUrl _ hc1l
      have hc2 := b64DecodeChar_encodeChar isUrl _ hc2l
      have hc3 := b64DecodeChar_encodeChar isUrl _ hc3l
      have hbEq0 : UInt8.ofNat (b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16) =
          b0 := by rw [b64_rt0 b0.toNat b1.toNat_lt, UInt8.ofNat_toNat]
      have hbEq1 : UInt8.ofNat ((b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 +
          (b1.toNat % 16 * 4 + b2.toNat / 64) / 4) = b1 := by
        rw [b64_rt1 b0.toNat b1.toNat_lt b2.toNat_lt, UInt8.ofNat_toNat]
      have hbEq2 : UInt8.ofNat ((b1.toNat % 16 * 4 + b2.toNat / 64) % 4 * 64 + b2.toNat % 64) =
          b2 := by rw [b64_rt2 b1.toNat b2.toNat_lt, UInt8.ofNat_toNat]
      by_cases hcond : (rest.isEmpty && usePad) = true
      · obtain ⟨rfl, rfl⟩ := list_isEmpty_and_true hcond
        have hne2 : (b64EncodeChar isUrl (b1.toNat % 16 * 4 + b2.toNat / 64) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        have hne3 : (b64EncodeChar isUrl (b2.toNat % 64) == 61) = false :=
          beq_false_of_ne (b64EncodeChar_ne_pad isUrl _)
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte,
          hne2, hne3, Bool.and_false, Bool.false_eq_true]
        rw [hc0, hc1, hc2, hc3]; dsimp only; rw [h0, h1, h2, h3, hbEq0, hbEq1, hbEq2]
      · have hf : (rest.isEmpty && usePad) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hc0, hc1, hc2, hc3, ih]; dsimp only; rw [h0, h1, h2, h3, hbEq0, hbEq1, hbEq2]

private theorem b64Dec1_sound (isUrl : Bool) (a0 a1 : UInt8) (v0 v1 : UInt8)
    (h0 : b64DecodeChar isUrl a0 = some v0) (h1 : b64DecodeChar isUrl a1 = some v1)
    (hm : v1.toNat % 16 = 0) :
    let b0 := UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16)
    b64EncodeChar isUrl (b0.toNat / 4) = a0 ∧
      b64EncodeChar isUrl (b0.toNat % 4 * 16) = a1 := by
  obtain ⟨hc0, hv0⟩ := b64EncodeChar_decodeChar isUrl a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b64EncodeChar_decodeChar isUrl a1 v1 h1
  have hb := b64_dec0_u8 hv0 hv1
  have hlt1 : v1.toNat / 16 < 4 := Nat.div_lt_of_lt_mul hv1
  refine ⟨?_, ?_⟩
  · rw [hb, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb, mul_add_mod_eq hlt1]
    have hv1Eq : v1.toNat / 16 * 16 = v1.toNat := by
      have h := div_mul_add_mod_eq v1.toNat 16; rwa [hm, Nat.add_zero] at h
    rw [hv1Eq, hc1]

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
  have hb0 := b64_dec0_u8 hv0 hv1
  have hb1 := b64_dec1_u8 v1.toNat hv2
  have hlt1 : v1.toNat / 16 < 4 := Nat.div_lt_of_lt_mul hv1
  have hlt2 : v2.toNat / 4 < 16 := Nat.div_lt_of_lt_mul hv2
  refine ⟨?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1, mul_add_div_eq (by decide) hlt2, div_mul_add_mod_eq, hc1]
  · rw [hb1, mul_add_mod_eq hlt2]
    have hv2Eq : v2.toNat / 4 * 4 = v2.toNat := by
      have h := div_mul_add_mod_eq v2.toNat 4; rwa [hm, Nat.add_zero] at h
    rw [hv2Eq, hc2]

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
  have hb0 := b64_dec0_u8 hv0 hv1
  have hb1 := b64_dec1_u8 v1.toNat hv2
  have hb2 := b64_dec2_u8 v2.toNat hv3
  have hlt1 : v1.toNat / 16 < 4 := Nat.div_lt_of_lt_mul hv1
  have hlt2 : v2.toNat / 4 < 16 := Nat.div_lt_of_lt_mul hv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1, mul_add_div_eq (by decide) hlt2, div_mul_add_mod_eq, hc1]
  · rw [hb1, hb2, mul_add_mod_eq hlt2, mul_add_div_eq (by decide) hv3, div_mul_add_mod_eq, hc2]
  · rw [hb2, mul_add_mod_eq hv3, hc3]

private theorem ite_some_eq_some {c : Prop} [Decidable c] {α : Type} {x y : α} :
    (if c then some x else none) = some y ↔ c ∧ x = y := by
  by_cases hc : c <;> simp [hc]

/-- Strict canonicality for RFC 4648 Base64: any accepted encoding of `bs` equals
`b64EncodeBytes isUrl usePad bs`. -/
theorem b64EncodeBytes_of_decodeBytes (isUrl usePad : Bool) (s bs : List UInt8)
    (hd : b64DecodeBytes isUrl usePad s = some bs) :
    b64EncodeBytes isUrl usePad bs = s := by
  match s with
  | [] => dsimp only [b64DecodeBytes] at hd; cases hd; rfl
  | [_] => dsimp only [b64DecodeBytes] at hd; cases hd
  | [a0, a1] =>
      dsimp only [b64DecodeBytes] at hd
      cases hp : usePad
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff,
          ite_some_eq_some] at hd
        rcases hd with ⟨v0, h0, v1, h1, hm, rfl⟩
        obtain ⟨c0, c1⟩ := b64Dec1_sound isUrl a0 a1 v0 v1 h0 h1 (of_decide_eq_true hm)
        dsimp only [b64EncodeBytes]; simp only [Bool.false_eq_true, ↓reduceIte, c0, c1]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | [a0, a1, a2] =>
      dsimp only [b64DecodeBytes] at hd
      cases hp : usePad
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff,
          ite_some_eq_some] at hd
        rcases hd with ⟨v0, h0, v1, h1, v2, h2, hm, rfl⟩
        obtain ⟨c0, c1, c2⟩ := b64Dec2_sound isUrl a0 a1 a2 v0 v1 v2 h0 h1 h2
          (of_decide_eq_true hm)
        dsimp only [b64EncodeBytes]
        simp only [Bool.false_eq_true, ↓reduceIte, c0, c1, c2]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | a0 :: a1 :: a2 :: a3 :: rest =>
      dsimp only [b64DecodeBytes] at hd
      by_cases hcond : (rest.isEmpty && usePad) = true
      · obtain ⟨rfl, rfl⟩ := list_isEmpty_and_true hcond
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hd
        by_cases hp2 : (a2 == 61 && a3 == 61) = true
        · have ha2 : a2 = 61 := eq_of_beq (Bool.and_eq_true_iff.mp hp2).1
          have ha3 : a3 = 61 := eq_of_beq (Bool.and_eq_true_iff.mp hp2).2
          simp only [hp2, ↓reduceIte, Option.bind_eq_some_iff, ite_some_eq_some] at hd
          rcases hd with ⟨v0, h0, v1, h1, hm, rfl⟩
          obtain ⟨c0, c1⟩ := b64Dec1_sound isUrl a0 a1 v0 v1 h0 h1 (of_decide_eq_true hm)
          dsimp only [b64EncodeBytes]
          simp only [↓reduceIte, c0, c1, ha2, ha3]
        · simp only [Bool.eq_false_iff.mpr hp2, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hp1 : (a2 != 61 && a3 == 61) = true
          · have ha3 : a3 = 61 := eq_of_beq (Bool.and_eq_true_iff.mp hp1).2
            simp only [hp1, ↓reduceIte, Option.bind_eq_some_iff, ite_some_eq_some] at hd
            rcases hd with ⟨v0, h0, v1, h1, v2, h2, hm, rfl⟩
            obtain ⟨c0, c1, c2⟩ := b64Dec2_sound isUrl a0 a1 a2 v0 v1 v2 h0 h1 h2
              (of_decide_eq_true hm)
            dsimp only [b64EncodeBytes]
            simp only [↓reduceIte, c0, c1, c2, ha3]
          · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte,
              Option.bind_eq_some_iff, Option.some.injEq] at hd
            rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, rfl⟩
            obtain ⟨c0, c1, c2, c3⟩ := b64Chunk3_sound isUrl a0 a1 a2 a3 v0 v1 v2 v3 h0 h1 h2 h3
            dsimp only [b64EncodeBytes]; rw [c0, c1, c2, c3]
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
          Option.bind_eq_some_iff, Option.some.injEq] at hd
        rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, tl, hr, rfl⟩
        obtain ⟨c0, c1, c2, c3⟩ := b64Chunk3_sound isUrl a0 a1 a2 a3 v0 v1 v2 v3 h0 h1 h2 h3
        have hrec := b64EncodeBytes_of_decodeBytes isUrl usePad rest tl hr
        dsimp only [b64EncodeBytes]; rw [c0, c1, c2, c3, hrec]

private theorem b32Enc_beq61 (isHex : Bool) (n : Nat) :
    (b32EncodeChar isHex n == 61) = false := beq_false_of_ne (b32EncodeChar_ne_pad isHex n)

private theorem b32Enc_bne61 (isHex : Bool) (n : Nat) :
    (b32EncodeChar isHex n != 61) = true := bne_iff_ne.mpr (b32EncodeChar_ne_pad isHex n)

private theorem b32_c0_lt {b0 : Nat} (h0 : b0 < 256) : b0 / 8 < 32 :=
  Nat.div_lt_of_lt_mul h0
private theorem b32_c1_lt (b0 : Nat) {b1 : Nat} (h1 : b1 < 256) :
    b0 % 8 * 4 + b1 / 64 < 32 :=
  mod_mul_add_lt (by decide) h1 rfl (by decide)
private theorem b32_c2_lt (b1 : Nat) : b1 % 64 / 2 < 32 :=
  Nat.div_lt_of_lt_mul (Nat.mod_lt b1 (by decide))
private theorem b32_c3_lt (b1 : Nat) {b2 : Nat} (h2 : b2 < 256) :
    b1 % 2 * 16 + b2 / 16 < 32 :=
  mod_mul_add_lt (by decide) h2 rfl (by decide)
private theorem b32_c4_lt (b2 : Nat) {b3 : Nat} (h3 : b3 < 256) :
    b2 % 16 * 2 + b3 / 128 < 32 :=
  mod_mul_add_lt (by decide) h3 rfl (by decide)
private theorem b32_c5_lt (b3 : Nat) : b3 % 128 / 4 < 32 :=
  Nat.div_lt_of_lt_mul (Nat.mod_lt b3 (by decide))
private theorem b32_c6_lt (b3 : Nat) {b4 : Nat} (h4 : b4 < 256) :
    b3 % 4 * 8 + b4 / 32 < 32 :=
  mod_mul_add_lt (by decide) h4 rfl (by decide)
private theorem b32_c7_lt (b4 : Nat) : b4 % 32 < 32 :=
  Nat.mod_lt b4 (by decide)

private theorem mod_lt256_of_lt32 {n : Nat} (h : n < 32) : n % 256 = n :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem b32_rt0 (b0 : Nat) {b1 : Nat} (h1 : b1 < 256) :
    b0 / 8 * 8 + (b0 % 8 * 4 + b1 / 64) / 4 = b0 := by
  rw [mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul h1), div_mul_add_mod_eq]

private theorem b32_rt1 (b0 : Nat) {b1 b2 : Nat} (h1 : b1 < 256) (h2 : b2 < 256) :
    (b0 % 8 * 4 + b1 / 64) % 4 * 64 + b1 % 64 / 2 * 2 + (b1 % 2 * 16 + b2 / 16) / 16 = b1 := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul h1),
    mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul h2),
    ← Nat.mod_mod_of_dvd b1 (⟨32, rfl⟩ : 2 ∣ 64), Nat.add_assoc, div_mul_add_mod_eq,
    div_mul_add_mod_eq]

private theorem b32_rt2 (b1 : Nat) {b2 b3 : Nat} (h2 : b2 < 256) (h3 : b3 < 256) :
    (b1 % 2 * 16 + b2 / 16) % 16 * 16 + (b2 % 16 * 2 + b3 / 128) / 2 = b2 := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul h2),
    mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul h3), div_mul_add_mod_eq]

private theorem b32_rt3 (b2 : Nat) {b3 b4 : Nat} (h3 : b3 < 256) (h4 : b4 < 256) :
    (b2 % 16 * 2 + b3 / 128) % 2 * 128 + b3 % 128 / 4 * 4 + (b3 % 4 * 8 + b4 / 32) / 8 = b3 := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul h3),
    mul_add_div_eq (by decide) (Nat.div_lt_of_lt_mul h4),
    ← Nat.mod_mod_of_dvd b3 (⟨32, rfl⟩ : 4 ∣ 128), Nat.add_assoc, div_mul_add_mod_eq,
    div_mul_add_mod_eq]

private theorem b32_rt4 (b3 : Nat) {b4 : Nat} (h4 : b4 < 256) :
    (b3 % 4 * 8 + b4 / 32) % 8 * 32 + b4 % 32 = b4 := by
  rw [mul_add_mod_eq (Nat.div_lt_of_lt_mul h4), div_mul_add_mod_eq]

private theorem b32_dec0_u8 {v0 v1 : Nat} (h0 : v0 < 32) (h1 : v1 < 32) :
    (UInt8.ofNat (v0 * 8 + v1 / 4)).toNat = v0 * 8 + v1 / 4 := by
  rw [UInt8.toNat_ofNat']
  have h1' : v1 / 4 < 8 := Nat.div_lt_of_lt_mul h1
  have h0' : (v0 + 1) * 8 ≤ 256 := Nat.mul_le_mul_right 8 h0
  rw [Nat.add_mul, Nat.one_mul] at h0'
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1' _) h0')

private theorem b32_dec1_u8 (v1 : Nat) {v2 v3 : Nat} (h2 : v2 < 32) (h3 : v3 < 32) :
    (UInt8.ofNat (v1 % 4 * 64 + v2 * 2 + v3 / 16)).toNat =
      v1 % 4 * 64 + v2 * 2 + v3 / 16 := by
  rw [UInt8.toNat_ofNat']
  have ha : (v1 % 4 + 1) * 64 ≤ 256 := Nat.mul_le_mul_right 64 (Nat.mod_lt v1 (by decide))
  have hb : (v2 + 1) * 2 ≤ 64 := Nat.mul_le_mul_right 2 h2
  have hc : v3 / 16 < 2 := Nat.div_lt_of_lt_mul h3
  rw [Nat.add_mul, Nat.one_mul] at ha hb
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left hc _) (Nat.le_trans (Nat.add_le_add_left hb _) ha))

private theorem b32_dec2_u8 (v3 : Nat) {v4 : Nat} (h4 : v4 < 32) :
    (UInt8.ofNat (v3 % 16 * 16 + v4 / 2)).toNat = v3 % 16 * 16 + v4 / 2 := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (mod_mul_add_lt (by decide) h4 rfl (by decide))

private theorem b32_dec3_u8 (v4 : Nat) {v5 v6 : Nat} (h5 : v5 < 32) (h6 : v6 < 32) :
    (UInt8.ofNat (v4 % 2 * 128 + v5 * 4 + v6 / 8)).toNat =
      v4 % 2 * 128 + v5 * 4 + v6 / 8 := by
  rw [UInt8.toNat_ofNat']
  have ha : (v4 % 2 + 1) * 128 ≤ 256 := Nat.mul_le_mul_right 128 (Nat.mod_lt v4 (by decide))
  have hb : (v5 + 1) * 4 ≤ 128 := Nat.mul_le_mul_right 4 h5
  have hc : v6 / 8 < 4 := Nat.div_lt_of_lt_mul h6
  rw [Nat.add_mul, Nat.one_mul] at ha hb
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left hc _) (Nat.le_trans (Nat.add_le_add_left hb _) ha))

private theorem b32_dec4_u8 (v6 : Nat) {v7 : Nat} (h7 : v7 < 32) :
    (UInt8.ofNat (v6 % 8 * 32 + v7)).toNat = v6 % 8 * 32 + v7 := by
  rw [UInt8.toNat_ofNat']
  have h : v6 % 8 * 32 + v7 / 1 < 256 := mod_mul_add_lt (by decide) h7 rfl (by decide)
  rw [Nat.div_one] at h; exact Nat.mod_eq_of_lt h

private theorem b32_3term_div {a b c m k : Nat} (_hm : 0 < m) (_hk : 0 < k)
    (hc : c < k) (hb : b < m) (hmk : m * k = 64) :
    (a * 64 + b * k + c) / 64 = a := by
  have hbc : b * k + c < 64 := by
    have h1 : (b + 1) * k ≤ 64 := hmk ▸ Nat.mul_le_mul_right k hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h1
  rw [Nat.add_assoc, mul_add_div_eq (by decide) hbc]

private theorem b32_3term_mid {a b c m k : Nat} (hk : 0 < k)
    (hc : c < k) (hb : b < m) (hmk : m * k = 64) :
    (a * 64 + b * k + c) % 64 / k = b := by
  have hbc : b * k + c < 64 := by
    have h1 : (b + 1) * k ≤ 64 := hmk ▸ Nat.mul_le_mul_right k hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h1
  rw [Nat.add_assoc, mul_add_mod_eq hbc, mul_add_div_eq hk hc]

private theorem b32_3term_mod {a b c k : Nat} (hc : c < k) (hdvd : k ∣ 64) :
    (a * 64 + b * k + c) % k = c := by
  obtain ⟨q, hq⟩ := hdvd
  have h1 : a * 64 + b * k = (a * q + b) * k := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q k, ← hq]
  rw [h1, mul_add_mod_eq hc]

private theorem b32_3term128_div {a b c : Nat} (hb : b < 32) (hc : c < 4) :
    (a * 128 + b * 4 + c) / 128 = a := by
  have hbc : b * 4 + c < 128 := by
    have h1 : (b + 1) * 4 ≤ 128 := Nat.mul_le_mul_right 4 hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h1
  rw [Nat.add_assoc, mul_add_div_eq (by decide) hbc]

private theorem b32_3term128_mid {a b c : Nat} (hb : b < 32) (hc : c < 4) :
    (a * 128 + b * 4 + c) % 128 / 4 = b := by
  have hbc : b * 4 + c < 128 := by
    have h1 : (b + 1) * 4 ≤ 128 := Nat.mul_le_mul_right 4 hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h1
  rw [Nat.add_assoc, mul_add_mod_eq hbc, mul_add_div_eq (by decide) hc]

private theorem b32_3term128_mod {a b c : Nat} (hc : c < 4) :
    (a * 128 + b * 4 + c) % 4 = c := by
  have h1 : a * 128 + b * 4 = (a * 32 + b) * 4 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [h1, mul_add_mod_eq hc]

private theorem b32Dec1_encode (isHex : Bool) (b0 : UInt8) :
    b32Dec1 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4)) = some [b0] := by
  have hc0 := b32_c0_lt b0.toNat_lt
  have hc1 : b0.toNat % 8 * 4 < 32 := by simpa using b32_c1_lt b0.toNat (b1 := 0) (by decide)
  dsimp only [b32Dec1, Option.bind]
  rw [b32DecodeChar_encodeChar isHex _ hc0, b32DecodeChar_encodeChar isHex _ hc1]
  dsimp only
  simp only [UInt8.toNat_ofNat', mod_lt256_of_lt32 hc0, mod_lt256_of_lt32 hc1,
    mul_mod_zero, beq_self_eq_true, ↓reduceIte,
    mul_div_eq _ (by decide : 0 < 4), div_mul_add_mod_eq, UInt8.ofNat_toNat]

private theorem b32Dec2_encode (isHex : Bool) (b0 b1 : UInt8) :
    b32Dec2 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16)) = some [b0, b1] := by
  have hc0 := b32_c0_lt b0.toNat_lt
  have hc1 := b32_c1_lt b0.toNat b1.toNat_lt
  have hc2 := b32_c2_lt b1.toNat
  have hc3 : b1.toNat % 2 * 16 < 32 := by simpa using b32_c3_lt b1.toNat (b2 := 0) (by decide)
  have hrt1 : (b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 + b1.toNat % 64 / 2 * 2 +
      b1.toNat % 2 * 16 / 16 = b1.toNat := by
    simpa using b32_rt1 b0.toNat b1.toNat_lt (b2 := 0) (by decide)
  dsimp only [b32Dec2, Option.bind]
  rw [b32DecodeChar_encodeChar isHex _ hc0, b32DecodeChar_encodeChar isHex _ hc1,
    b32DecodeChar_encodeChar isHex _ hc2, b32DecodeChar_encodeChar isHex _ hc3]
  dsimp only
  simp only [UInt8.toNat_ofNat', mod_lt256_of_lt32 hc0, mod_lt256_of_lt32 hc1,
    mod_lt256_of_lt32 hc2, mod_lt256_of_lt32 hc3, mul_mod_zero, beq_self_eq_true, ↓reduceIte,
    b32_rt0 b0.toNat b1.toNat_lt, hrt1, UInt8.ofNat_toNat]

private theorem b32Dec3_encode (isHex : Bool) (b0 b1 b2 : UInt8) :
    b32Dec3 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16))
      (b32EncodeChar isHex (b2.toNat % 16 * 2)) = some [b0, b1, b2] := by
  have hc0 := b32_c0_lt b0.toNat_lt
  have hc1 := b32_c1_lt b0.toNat b1.toNat_lt
  have hc2 := b32_c2_lt b1.toNat
  have hc3 := b32_c3_lt b1.toNat b2.toNat_lt
  have hc4 : b2.toNat % 16 * 2 < 32 := by simpa using b32_c4_lt b2.toNat (b3 := 0) (by decide)
  have hrt2 : (b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 +
      b2.toNat % 16 * 2 / 2 = b2.toNat := by
    simpa using b32_rt2 b1.toNat b2.toNat_lt (b3 := 0) (by decide)
  dsimp only [b32Dec3, Option.bind]
  rw [b32DecodeChar_encodeChar isHex _ hc0, b32DecodeChar_encodeChar isHex _ hc1,
    b32DecodeChar_encodeChar isHex _ hc2, b32DecodeChar_encodeChar isHex _ hc3,
    b32DecodeChar_encodeChar isHex _ hc4]
  dsimp only
  simp only [UInt8.toNat_ofNat', mod_lt256_of_lt32 hc0, mod_lt256_of_lt32 hc1,
    mod_lt256_of_lt32 hc2, mod_lt256_of_lt32 hc3, mod_lt256_of_lt32 hc4,
    mul_mod_zero, beq_self_eq_true, ↓reduceIte, b32_rt0 b0.toNat b1.toNat_lt,
    b32_rt1 b0.toNat b1.toNat_lt b2.toNat_lt, hrt2, UInt8.ofNat_toNat]

private theorem b32Dec4_encode (isHex : Bool) (b0 b1 b2 b3 : UInt8) :
    b32Dec4 isHex (b32EncodeChar isHex (b0.toNat / 8))
      (b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64))
      (b32EncodeChar isHex (b1.toNat % 64 / 2))
      (b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16))
      (b32EncodeChar isHex (b2.toNat % 16 * 2 + b3.toNat / 128))
      (b32EncodeChar isHex (b3.toNat % 128 / 4))
      (b32EncodeChar isHex (b3.toNat % 4 * 8)) = some [b0, b1, b2, b3] := by
  have hc0 := b32_c0_lt b0.toNat_lt
  have hc1 := b32_c1_lt b0.toNat b1.toNat_lt
  have hc2 := b32_c2_lt b1.toNat
  have hc3 := b32_c3_lt b1.toNat b2.toNat_lt
  have hc4 := b32_c4_lt b2.toNat b3.toNat_lt
  have hc5 := b32_c5_lt b3.toNat
  have hc6 : b3.toNat % 4 * 8 < 32 := by simpa using b32_c6_lt b3.toNat (b4 := 0) (by decide)
  have hrt3 : (b2.toNat % 16 * 2 + b3.toNat / 128) % 2 * 128 + b3.toNat % 128 / 4 * 4 +
      b3.toNat % 4 * 8 / 8 = b3.toNat := by
    simpa using b32_rt3 b2.toNat b3.toNat_lt (b4 := 0) (by decide)
  dsimp only [b32Dec4, Option.bind]
  rw [b32DecodeChar_encodeChar isHex _ hc0, b32DecodeChar_encodeChar isHex _ hc1,
    b32DecodeChar_encodeChar isHex _ hc2, b32DecodeChar_encodeChar isHex _ hc3,
    b32DecodeChar_encodeChar isHex _ hc4, b32DecodeChar_encodeChar isHex _ hc5,
    b32DecodeChar_encodeChar isHex _ hc6]
  dsimp only
  simp only [UInt8.toNat_ofNat', mod_lt256_of_lt32 hc0, mod_lt256_of_lt32 hc1,
    mod_lt256_of_lt32 hc2, mod_lt256_of_lt32 hc3, mod_lt256_of_lt32 hc4,
    mod_lt256_of_lt32 hc5, mod_lt256_of_lt32 hc6, mul_mod_zero, beq_self_eq_true, ↓reduceIte,
    b32_rt0 b0.toNat b1.toNat_lt, b32_rt1 b0.toNat b1.toNat_lt b2.toNat_lt,
    b32_rt2 b1.toNat b2.toNat_lt b3.toNat_lt, hrt3, UInt8.ofNat_toNat]

/-- RFC 4648 Base32 round-trip theorem (`decode (encode bs) = some bs`). -/
theorem b32DecodeBytes_encodeBytes (isHex usePad : Bool) (bs : List UInt8) :
    b32DecodeBytes isHex usePad (b32EncodeBytes isHex usePad bs) = some bs := by
  match bs with
  | [] => rfl
  | [b0] =>
      dsimp only [b32EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b32DecodeBytes, Option.bind]; exact b32Dec1_encode isHex b0
      · simp only [↓reduceIte]
        dsimp only [b32DecodeBytes, List.isEmpty, Option.bind]
        simp only [Bool.and_self, beq_self_eq_true, ↓reduceIte, b32Dec1_encode]
  | [b0, b1] =>
      dsimp only [b32EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b32DecodeBytes, Option.bind]; exact b32Dec2_encode isHex b0 b1
      · simp only [↓reduceIte]
        dsimp only [b32DecodeBytes, List.isEmpty, Option.bind]
        simp only [b32Enc_beq61, b32Enc_bne61, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, b32Dec2_encode]
  | [b0, b1, b2] =>
      dsimp only [b32EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b32DecodeBytes, Option.bind]; exact b32Dec3_encode isHex b0 b1 b2
      · simp only [↓reduceIte]
        dsimp only [b32DecodeBytes, List.isEmpty, Option.bind]
        simp only [b32Enc_beq61, b32Enc_bne61, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, b32Dec3_encode]
  | [b0, b1, b2, b3] =>
      dsimp only [b32EncodeBytes]
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [b32DecodeBytes, Option.bind]; exact b32Dec4_encode isHex b0 b1 b2 b3
      · simp only [↓reduceIte]
        dsimp only [b32DecodeBytes, List.isEmpty, Option.bind]
        simp only [b32Enc_beq61, b32Enc_bne61, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, b32Dec4_encode]
  | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
      have ih := b32DecodeBytes_encodeBytes isHex usePad rest
      dsimp only [b32EncodeBytes, b32DecodeBytes, Option.bind]
      rw [b32EncodeBytes_eq_nil_iff]
      have hl0 := b32_c0_lt b0.toNat_lt
      have hl1 := b32_c1_lt b0.toNat b1.toNat_lt
      have hl2 := b32_c2_lt b1.toNat
      have hl3 := b32_c3_lt b1.toNat b2.toNat_lt
      have hl4 := b32_c4_lt b2.toNat b3.toNat_lt
      have hl5 := b32_c5_lt b3.toNat
      have hl6 := b32_c6_lt b3.toNat b4.toNat_lt
      have hl7 := b32_c7_lt b4.toNat
      have h0 := mod_lt256_of_lt32 hl0
      have h1 := mod_lt256_of_lt32 hl1
      have h2 := mod_lt256_of_lt32 hl2
      have h3 := mod_lt256_of_lt32 hl3
      have h4 := mod_lt256_of_lt32 hl4
      have h5 := mod_lt256_of_lt32 hl5
      have h6 := mod_lt256_of_lt32 hl6
      have h7 := mod_lt256_of_lt32 hl7
      have hc0 := b32DecodeChar_encodeChar isHex _ hl0
      have hc1 := b32DecodeChar_encodeChar isHex _ hl1
      have hc2 := b32DecodeChar_encodeChar isHex _ hl2
      have hc3 := b32DecodeChar_encodeChar isHex _ hl3
      have hc4 := b32DecodeChar_encodeChar isHex _ hl4
      have hc5 := b32DecodeChar_encodeChar isHex _ hl5
      have hc6 := b32DecodeChar_encodeChar isHex _ hl6
      have hc7 := b32DecodeChar_encodeChar isHex _ hl7
      have hbEq0 : UInt8.ofNat (b0.toNat / 8 * 8 + (b0.toNat % 8 * 4 + b1.toNat / 64) / 4) =
          b0 := by rw [b32_rt0 b0.toNat b1.toNat_lt, UInt8.ofNat_toNat]
      have hbEq1 : UInt8.ofNat ((b0.toNat % 8 * 4 + b1.toNat / 64) % 4 * 64 +
          b1.toNat % 64 / 2 * 2 + (b1.toNat % 2 * 16 + b2.toNat / 16) / 16) = b1 := by
        rw [b32_rt1 b0.toNat b1.toNat_lt b2.toNat_lt, UInt8.ofNat_toNat]
      have hbEq2 : UInt8.ofNat ((b1.toNat % 2 * 16 + b2.toNat / 16) % 16 * 16 +
          (b2.toNat % 16 * 2 + b3.toNat / 128) / 2) = b2 := by
        rw [b32_rt2 b1.toNat b2.toNat_lt b3.toNat_lt, UInt8.ofNat_toNat]
      have hbEq3 : UInt8.ofNat ((b2.toNat % 16 * 2 + b3.toNat / 128) % 2 * 128 +
          b3.toNat % 128 / 4 * 4 + (b3.toNat % 4 * 8 + b4.toNat / 32) / 8) = b3 := by
        rw [b32_rt3 b2.toNat b3.toNat_lt b4.toNat_lt, UInt8.ofNat_toNat]
      have hbEq4 : UInt8.ofNat ((b3.toNat % 4 * 8 + b4.toNat / 32) % 8 * 32 + b4.toNat % 32) =
          b4 := by rw [b32_rt4 b3.toNat b4.toNat_lt, UInt8.ofNat_toNat]
      by_cases hcond : (rest.isEmpty && usePad) = true
      · obtain ⟨rfl, rfl⟩ := list_isEmpty_and_true hcond
        have hne7 : (b32EncodeChar isHex (b4.toNat % 32) == 61) = false :=
          beq_false_of_ne (b32EncodeChar_ne_pad isHex _)
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte,
          hne7, Bool.and_false, Bool.false_eq_true]
        rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
        dsimp only
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, h4, h5, h6, h7,
          hbEq0, hbEq1, hbEq2, hbEq3, hbEq4]
      · have hf : (rest.isEmpty && usePad) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ih]
        dsimp only
        simp only [UInt8.toNat_ofNat', h0, h1, h2, h3, h4, h5, h6, h7,
          hbEq0, hbEq1, hbEq2, hbEq3, hbEq4]

private theorem b32Dec1_sound (isHex : Bool) (a0 a1 : UInt8) (bs : List UInt8)
    (hd : b32Dec1 isHex a0 a1 = some bs) :
    ∃ b0, bs = [b0] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4) = a1 := by
  dsimp only [b32Dec1] at hd
  simp only [Option.bind_eq_some_iff, ite_some_eq_some] at hd
  rcases hd with ⟨v0, h0, v1, h1, hm, rfl⟩
  have hmod : v1.toNat % 4 = 0 := of_decide_eq_true hm
  obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
  have hb := b32_dec0_u8 hv0 hv1
  have hlt1 : v1.toNat / 4 < 8 := Nat.div_lt_of_lt_mul hv1
  have hv1Eq : v1.toNat / 4 * 4 = v1.toNat := by
    have h := div_mul_add_mod_eq v1.toNat 4; rwa [hmod, Nat.add_zero] at h
  exact ⟨_, rfl,
    by rw [hb, mul_add_div_eq (by decide) hlt1, hc0],
    by rw [hb, mul_add_mod_eq hlt1, hv1Eq, hc1]⟩

private theorem b32Dec2_sound (isHex : Bool) (a0 a1 a2 a3 : UInt8) (bs : List UInt8)
    (hd : b32Dec2 isHex a0 a1 a2 a3 = some bs) :
    ∃ b0 b1, bs = [b0, b1] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16) = a3 := by
  dsimp only [b32Dec2] at hd
  simp only [Option.bind_eq_some_iff, ite_some_eq_some] at hd
  rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, hm, rfl⟩
  have hmod : v3.toNat % 16 = 0 := of_decide_eq_true hm
  obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
  obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
  obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
  have hb0 := b32_dec0_u8 hv0 hv1
  have hb1 := b32_dec1_u8 v1.toNat hv2 hv3
  have hlt1 : v1.toNat / 4 < 8 := Nat.div_lt_of_lt_mul hv1
  have hlt3 : v3.toNat / 16 < 2 := Nat.div_lt_of_lt_mul hv3
  have hv3Eq : v3.toNat / 16 * 16 = v3.toNat := by
    have h := div_mul_add_mod_eq v3.toNat 16; rwa [hmod, Nat.add_zero] at h
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1,
      b32_3term_div (m := 32) (by decide) (by decide) hlt3 hv2 rfl, div_mul_add_mod_eq, hc1]
  · rw [hb1, b32_3term_mid (m := 32) (by decide) hlt3 hv2 rfl, hc2]
  · rw [hb1, b32_3term_mod hlt3 ⟨32, rfl⟩, hv3Eq, hc3]

private theorem b32Dec3_sound (isHex : Bool) (a0 a1 a2 a3 a4 : UInt8) (bs : List UInt8)
    (hd : b32Dec3 isHex a0 a1 a2 a3 a4 = some bs) :
    ∃ b0 b1 b2, bs = [b0, b1, b2] ∧
      b32EncodeChar isHex (b0.toNat / 8) = a0 ∧
      b32EncodeChar isHex (b0.toNat % 8 * 4 + b1.toNat / 64) = a1 ∧
      b32EncodeChar isHex (b1.toNat % 64 / 2) = a2 ∧
      b32EncodeChar isHex (b1.toNat % 2 * 16 + b2.toNat / 16) = a3 ∧
      b32EncodeChar isHex (b2.toNat % 16 * 2) = a4 := by
  dsimp only [b32Dec3] at hd
  simp only [Option.bind_eq_some_iff, ite_some_eq_some] at hd
  rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, hm, rfl⟩
  have hmod : v4.toNat % 2 = 0 := of_decide_eq_true hm
  obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
  obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
  obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
  obtain ⟨hc4, hv4⟩ := b32EncodeChar_decodeChar isHex a4 v4 h4
  have hb0 := b32_dec0_u8 hv0 hv1
  have hb1 := b32_dec1_u8 v1.toNat hv2 hv3
  have hb2 := b32_dec2_u8 v3.toNat hv4
  have hlt1 : v1.toNat / 4 < 8 := Nat.div_lt_of_lt_mul hv1
  have hlt3 : v3.toNat / 16 < 2 := Nat.div_lt_of_lt_mul hv3
  have hlt4 : v4.toNat / 2 < 16 := Nat.div_lt_of_lt_mul hv4
  have hv4Eq : v4.toNat / 2 * 2 = v4.toNat := by
    have h := div_mul_add_mod_eq v4.toNat 2; rwa [hmod, Nat.add_zero] at h
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1,
      b32_3term_div (m := 32) (by decide) (by decide) hlt3 hv2 rfl, div_mul_add_mod_eq, hc1]
  · rw [hb1, b32_3term_mid (m := 32) (by decide) hlt3 hv2 rfl, hc2]
  · rw [hb1, hb2, b32_3term_mod hlt3 ⟨32, rfl⟩,
      mul_add_div_eq (by decide) hlt4, div_mul_add_mod_eq, hc3]
  · rw [hb2, mul_add_mod_eq hlt4, hv4Eq, hc4]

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
  dsimp only [b32Dec4] at hd
  simp only [Option.bind_eq_some_iff, ite_some_eq_some] at hd
  rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6, hm, rfl⟩
  have hmod : v6.toNat % 8 = 0 := of_decide_eq_true hm
  obtain ⟨hc0, hv0⟩ := b32EncodeChar_decodeChar isHex a0 v0 h0
  obtain ⟨hc1, hv1⟩ := b32EncodeChar_decodeChar isHex a1 v1 h1
  obtain ⟨hc2, hv2⟩ := b32EncodeChar_decodeChar isHex a2 v2 h2
  obtain ⟨hc3, hv3⟩ := b32EncodeChar_decodeChar isHex a3 v3 h3
  obtain ⟨hc4, hv4⟩ := b32EncodeChar_decodeChar isHex a4 v4 h4
  obtain ⟨hc5, hv5⟩ := b32EncodeChar_decodeChar isHex a5 v5 h5
  obtain ⟨hc6, hv6⟩ := b32EncodeChar_decodeChar isHex a6 v6 h6
  have hb0 := b32_dec0_u8 hv0 hv1
  have hb1 := b32_dec1_u8 v1.toNat hv2 hv3
  have hb2 := b32_dec2_u8 v3.toNat hv4
  have hb3 := b32_dec3_u8 v4.toNat hv5 hv6
  have hlt1 : v1.toNat / 4 < 8 := Nat.div_lt_of_lt_mul hv1
  have hlt3 : v3.toNat / 16 < 2 := Nat.div_lt_of_lt_mul hv3
  have hlt4 : v4.toNat / 2 < 16 := Nat.div_lt_of_lt_mul hv4
  have hlt6 : v6.toNat / 8 < 4 := Nat.div_lt_of_lt_mul hv6
  have hv6Eq : v6.toNat / 8 * 8 = v6.toNat := by
    have h := div_mul_add_mod_eq v6.toNat 8; rwa [hmod, Nat.add_zero] at h
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, hc0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1,
      b32_3term_div (m := 32) (by decide) (by decide) hlt3 hv2 rfl, div_mul_add_mod_eq, hc1]
  · rw [hb1, b32_3term_mid (m := 32) (by decide) hlt3 hv2 rfl, hc2]
  · rw [hb1, hb2, b32_3term_mod hlt3 ⟨32, rfl⟩,
      mul_add_div_eq (by decide) hlt4, div_mul_add_mod_eq, hc3]
  · rw [hb2, hb3, mul_add_mod_eq hlt4, b32_3term128_div hv5 hlt6, div_mul_add_mod_eq, hc4]
  · rw [hb3, b32_3term128_mid hv5 hlt6, hc5]
  · rw [hb3, b32_3term128_mod hlt6, hv6Eq, hc6]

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
  have hb0 := b32_dec0_u8 hv0 hv1
  have hb1 := b32_dec1_u8 v1.toNat hv2 hv3
  have hb2 := b32_dec2_u8 v3.toNat hv4
  have hb3 := b32_dec3_u8 v4.toNat hv5 hv6
  have hb4 := b32_dec4_u8 v6.toNat hv7
  have hlt1 : v1.toNat / 4 < 8 := Nat.div_lt_of_lt_mul hv1
  have hlt3 : v3.toNat / 16 < 2 := Nat.div_lt_of_lt_mul hv3
  have hlt4 : v4.toNat / 2 < 16 := Nat.div_lt_of_lt_mul hv4
  have hlt6 : v6.toNat / 8 < 4 := Nat.div_lt_of_lt_mul hv6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb0, mul_add_div_eq (by decide) hlt1, c0]
  · rw [hb0, hb1, mul_add_mod_eq hlt1,
      b32_3term_div (m := 32) (by decide) (by decide) hlt3 hv2 rfl, div_mul_add_mod_eq, c1]
  · rw [hb1, b32_3term_mid (m := 32) (by decide) hlt3 hv2 rfl, c2]
  · rw [hb1, hb2, b32_3term_mod hlt3 ⟨32, rfl⟩,
      mul_add_div_eq (by decide) hlt4, div_mul_add_mod_eq, c3]
  · rw [hb2, hb3, mul_add_mod_eq hlt4, b32_3term128_div hv5 hlt6, div_mul_add_mod_eq, c4]
  · rw [hb3, b32_3term128_mid hv5 hlt6, c5]
  · rw [hb3, hb4, b32_3term128_mod hlt6, mul_add_div_eq (by decide) hv7, div_mul_add_mod_eq, c6]
  · rw [hb4, mul_add_mod_eq hv7, c7]
/-- Strict canonicality for RFC 4648 Base32: any accepted encoding of `bs` equals
`b32EncodeBytes isHex usePad bs`. -/
theorem b32EncodeBytes_of_decodeBytes (isHex usePad : Bool) (s bs : List UInt8)
    (hd : b32DecodeBytes isHex usePad s = some bs) :
    b32EncodeBytes isHex usePad bs = s := by
  match s with
  | [] => dsimp only [b32DecodeBytes, Option.bind] at hd; cases hd; rfl
  | [_] | [_, _, _] | [_, _, _, _, _, _] => dsimp only [b32DecodeBytes, Option.bind] at hd; cases hd
  | [a0, a1] =>
      dsimp only [b32DecodeBytes, Option.bind] at hd
      cases hp : usePad
      · rw [hp] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, rfl, h0, h1⟩ := b32Dec1_sound isHex a0 a1 bs hd
        dsimp only [b32EncodeBytes]; simp only [Bool.false_eq_true, ↓reduceIte, h0, h1]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | [a0, a1, a2, a3] =>
      dsimp only [b32DecodeBytes, Option.bind] at hd
      cases hp : usePad
      · rw [hp] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, rfl, h0, h1, h2, h3⟩ := b32Dec2_sound isHex a0 a1 a2 a3 bs hd
        dsimp only [b32EncodeBytes]; simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | [a0, a1, a2, a3, a4] =>
      dsimp only [b32DecodeBytes, Option.bind] at hd
      cases hp : usePad
      · rw [hp] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, b2, rfl, h0, h1, h2, h3, h4⟩ :=
          b32Dec3_sound isHex a0 a1 a2 a3 a4 bs hd
        dsimp only [b32EncodeBytes]
        simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, h4]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | [a0, a1, a2, a3, a4, a5, a6] =>
      dsimp only [b32DecodeBytes, Option.bind] at hd
      cases hp : usePad
      · rw [hp] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
        obtain ⟨b0, b1, b2, b3, rfl, h0, h1, h2, h3, h4, h5, h6⟩ :=
          b32Dec4_sound isHex a0 a1 a2 a3 a4 a5 a6 bs hd
        dsimp only [b32EncodeBytes]
        simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6]
      · rw [hp] at hd; simp only [↓reduceIte] at hd; cases hd
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      dsimp only [b32DecodeBytes] at hd
      by_cases hcond : (rest.isEmpty && usePad) = true
      · obtain ⟨rfl, rfl⟩ := list_isEmpty_and_true hcond
        simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hd
        by_cases hp6 : (a2 == 61 && a3 == 61 && a4 == 61 && a5 == 61 &&
            a6 == 61 && a7 == 61) = true
        · have hp6' := hp6
          simp only [Bool.and_eq_true, beq_iff_eq] at hp6'
          obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hp6'
          simp only [hp6, ↓reduceIte] at hd
          obtain ⟨b0, rfl, c0, c1⟩ := b32Dec1_sound isHex a0 a1 bs hd
          dsimp only [b32EncodeBytes]
          simp only [↓reduceIte, c0, c1, h2, h3, h4, h5, h6, h7]
        · simp only [Bool.eq_false_iff.mpr hp6, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hp4 : (a2 != 61 && a3 != 61 && a4 == 61 && a5 == 61 &&
              a6 == 61 && a7 == 61) = true
          · have hp4' := hp4
            simp only [Bool.and_eq_true, beq_iff_eq] at hp4'
            obtain ⟨⟨⟨⟨_, h4⟩, h5⟩, h6⟩, h7⟩ := hp4'
            simp only [hp4, ↓reduceIte] at hd
            obtain ⟨b0, b1, rfl, c0, c1, c2, c3⟩ := b32Dec2_sound isHex a0 a1 a2 a3 bs hd
            dsimp only [b32EncodeBytes]
            simp only [↓reduceIte, c0, c1, c2, c3, h4, h5, h6, h7]
          · simp only [Bool.eq_false_iff.mpr hp4, Bool.false_eq_true, ↓reduceIte] at hd
            by_cases hp3 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 == 61 &&
                a6 == 61 && a7 == 61) = true
            · have hp3' := hp3
              simp only [Bool.and_eq_true, beq_iff_eq] at hp3'
              obtain ⟨⟨⟨_, h5⟩, h6⟩, h7⟩ := hp3'
              simp only [hp3, ↓reduceIte] at hd
              obtain ⟨b0, b1, b2, rfl, c0, c1, c2, c3, c4⟩ :=
                b32Dec3_sound isHex a0 a1 a2 a3 a4 bs hd
              dsimp only [b32EncodeBytes]
              simp only [↓reduceIte, c0, c1, c2, c3, c4, h5, h6, h7]
            · simp only [Bool.eq_false_iff.mpr hp3, Bool.false_eq_true, ↓reduceIte] at hd
              by_cases hp1 : (a2 != 61 && a3 != 61 && a4 != 61 && a5 != 61 &&
                  a6 != 61 && a7 == 61) = true
              · have h7 : a7 = 61 := eq_of_beq (Bool.and_eq_true_iff.mp hp1).2
                simp only [hp1, ↓reduceIte] at hd
                obtain ⟨b0, b1, b2, b3, rfl, c0, c1, c2, c3, c4, c5, c6⟩ :=
                  b32Dec4_sound isHex a0 a1 a2 a3 a4 a5 a6 bs hd
                dsimp only [b32EncodeBytes]
                simp only [↓reduceIte, c0, c1, c2, c3, c4, c5, c6, h7]
              · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte,
                  Option.bind_eq_some_iff, Option.some.injEq] at hd
                rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6,
                  v7, h7, rfl⟩
                obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ :=
                  b32Chunk5_sound isHex a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
                    h0 h1 h2 h3 h4 h5 h6 h7
                dsimp only [b32EncodeBytes]; rw [c0, c1, c2, c3, c4, c5, c6, c7]
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
          Option.bind_eq_some_iff, Option.some.injEq] at hd
        rcases hd with ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6, v7, h7,
          tl, hr, rfl⟩
        obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ :=
          b32Chunk5_sound isHex a0 a1 a2 a3 a4 a5 a6 a7 v0 v1 v2 v3 v4 v5 v6 v7
            h0 h1 h2 h3 h4 h5 h6 h7
        have hrec := b32EncodeBytes_of_decodeBytes isHex usePad rest tl hr
        dsimp only [b32EncodeBytes]; rw [c0, c1, c2, c3, c4, c5, c6, c7, hrec]

end

/-! ## 3. Branchless Constant-Time Character Codecs & Pure Helpers (`<= std3`) -/

@[expose] public section

/-- Spec for RFC 4648 Base64 encoding into `dst` from `src`. -/
noncomputable def b64EncodePureSpec (isUrl usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  if dstLen < b64EncodedLenNat usePad sbs.length then .truncated
  else .ok (b64EncodeBytes isUrl usePad sbs)

/-- Spec for RFC 4648 Base64 decoding into `dst` from `src`. -/
noncomputable def b64DecodePureSpec (isUrl usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  match b64DecodeBytes isUrl usePad sbs with
  | none => .invalid
  | some out => if dstLen < out.length then .truncated else .ok out

/-- Spec for RFC 4648 Base32 encoding into `dst` from `src`. -/
noncomputable def b32EncodePureSpec (isHex usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  if dstLen < b32EncodedLenNat usePad sbs.length then .truncated
  else .ok (b32EncodeBytes isHex usePad sbs)

/-- Spec for RFC 4648 Base32 decoding into `dst` from `src`. -/
noncomputable def b32DecodePureSpec (isHex usePad : Bool) (dstLen : Nat) (sbs : List UInt8) :
    HexDecodeResult :=
  match b32DecodeBytes isHex usePad sbs with
  | none => .invalid
  | some out => if dstLen < out.length then .truncated else .ok out

end

end LeanQbe.T.Frontend.Hare.Std
