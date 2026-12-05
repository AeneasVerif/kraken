/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Linear Memory & Deterministic Layout (`LeanQbe.T.FastInterp.Mem`)

Pure-Lean (zero FFI/foreign calls, total terminating definitions, zero `.toNat` / `Nat` indexing in
hot accessors) linear `ByteArray` memory primitives and deterministic `base = 0` contiguous 3-buffer
layout `[0, len1) [len1, len1 + len2) [len1 + len2, len1 + len2 + outlen)` for FastInterp:

- `p1`, `p2`, `po` (`BitVec 64`) and `p1U64`, `p2U64`, `poU64` (`UInt64`): canonical `base = 0`
  addresses of `(bs1, bs2, out)`.
- `initMem` / `extractOut`: contiguous 3-buffer initialization checking
  `bs1.size + bs2.size + outlen < USize.size`, and output slice extraction.
- `ld1`, `ld2`, `ld4`, `ld8`, `st1`, `st2`, `st4`, `st8`: unchecked, proof-carrying, unboxed
  unrolled little-endian `ByteArray.uget` / `ByteArray.uset` accessors with erased `Prop` bounds
  proofs (zero runtime bounds branches, zero `Option` allocation).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-! ## 1. Deterministic `base = 0` Contiguous 3-Buffer Layout -/

/-- Canonical `BitVec 64` address of `bs1` (`base = 0`). -/
def p1 : BitVec 64 := 0

/-- Canonical `BitVec 64` address of `bs2` (`len1`). -/
def p2 (len1 : Nat) : BitVec 64 := BitVec.ofNat 64 len1

/-- Canonical `BitVec 64` address of `out` (`len1 + len2`). -/
def po (len1 len2 : Nat) : BitVec 64 := BitVec.ofNat 64 (len1 + len2)

/-- Canonical `UInt64` address of `bs1` (`0`). -/
def p1U64 : UInt64 := 0

/-- Canonical `UInt64` address of `bs2` (`len1`). -/
def p2U64 (len1 : Nat) : UInt64 := UInt64.ofNat len1

/-- Canonical `UInt64` address of `out` (`len1 + len2`). -/
def poU64 (len1 len2 : Nat) : UInt64 := UInt64.ofNat (len1 + len2)

/-- Zero-filled `ByteArray` of `n` bytes. -/
def zeroBytes (n : Nat) : ByteArray :=
  ⟨Array.replicate n 0⟩

/-- Unchecked linear-memory initialization: `bs1 ++ bs2 ++ zeros(outlen)`. -/
def initMemRaw (bs1 bs2 : ByteArray) (outlen : Nat) : ByteArray :=
  bs1 ++ bs2 ++ zeroBytes outlen

/-- Initialize linear memory for `(bs1, bs2, outlen)` at `base = 0`, returning `none` if
`bs1.size + bs2.size + outlen ≥ USize.size`. -/
def initMem (bs1 bs2 : ByteArray) (outlen : Nat) : Option ByteArray :=
  if bs1.size + bs2.size + outlen < USize.size then
    some (initMemRaw bs1 bs2 outlen)
  else
    none

/-- Extract the `outlen` bytes of the third buffer `[len1 + len2, len1 + len2 + outlen)`. -/
def extractOut (len1 len2 outlen : Nat) (mem : ByteArray) : ByteArray :=
  if outlen == 0 then ByteArray.empty else mem.extract (len1 + len2) (len1 + len2 + outlen)

/-! ## 2. Pure-Lean Unrolled Zero-Branch `USize` Loads and Stores -/

/-- Load 1 byte at `USize` offset `off` using an erased bounds proof. -/
@[inline] def ld1 (mem : ByteArray) (off : USize) (h : off.toNat < mem.size) : UInt64 :=
  (mem.uget off h).toUInt64

/-- Load 2 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def ld2 (mem : ByteArray) (off : USize)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) : UInt64 :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have h1 : (off + 1).toNat < mem.size := by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let b0 := (mem.uget off h0).toUInt64
  let b1 := (mem.uget (off + 1) h1).toUInt64
  b0 ||| (b1 <<< 8)

/-- Load 4 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def ld4 (mem : ByteArray) (off : USize)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) : UInt64 :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have hadd : ∀ j : Nat, j ≤ 3 → (off + OfNat.ofNat j).toNat < mem.size := fun j hj => by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let b0 := (mem.uget off h0).toUInt64
  let b1 := (mem.uget (off + 1) (hadd 1 (by decide))).toUInt64
  let b2 := (mem.uget (off + 2) (hadd 2 (by decide))).toUInt64
  let b3 := (mem.uget (off + 3) (hadd 3 (by decide))).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Load 8 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def ld8 (mem : ByteArray) (off : USize)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) : UInt64 :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have hadd : ∀ j : Nat, j ≤ 7 → (off + OfNat.ofNat j).toNat < mem.size := fun j hj => by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let b0 := (mem.uget off h0).toUInt64
  let b1 := (mem.uget (off + 1) (hadd 1 (by decide))).toUInt64
  let b2 := (mem.uget (off + 2) (hadd 2 (by decide))).toUInt64
  let b3 := (mem.uget (off + 3) (hadd 3 (by decide))).toUInt64
  let b4 := (mem.uget (off + 4) (hadd 4 (by decide))).toUInt64
  let b5 := (mem.uget (off + 5) (hadd 5 (by decide))).toUInt64
  let b6 := (mem.uget (off + 6) (hadd 6 (by decide))).toUInt64
  let b7 := (mem.uget (off + 7) (hadd 7 (by decide))).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

/-- Store 1 byte at `USize` offset `off` using an erased bounds proof. -/
@[inline] def st1 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat < mem.size) : ByteArray :=
  mem.uset off v.toUInt8 h

/-- Store 2 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def st2 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have h1 : (off + 1).toNat < mem.size := by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let m0 := mem.uset off v.toUInt8 h0
  have hs0 : m0.size = mem.size := Array.size_uset h0
  m0.uset (off + 1) (v >>> 8).toUInt8 (hs0 ▸ h1)

/-- Store 4 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def st4 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have hadd : ∀ j : Nat, j ≤ 3 → (off + OfNat.ofNat j).toNat < mem.size := fun j hj => by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let m0 := mem.uset off v.toUInt8 h0
  have hs0 : m0.size = mem.size := Array.size_uset h0
  let m1 := m0.uset (off + 1) (v >>> 8).toUInt8 (hs0 ▸ hadd 1 (by decide))
  have hs1 : m1.size = mem.size := (Array.size_uset _).trans hs0
  let m2 := m1.uset (off + 2) (v >>> 16).toUInt8 (hs1 ▸ hadd 2 (by decide))
  have hs2 : m2.size = mem.size := (Array.size_uset _).trans hs1
  m2.uset (off + 3) (v >>> 24).toUInt8 (hs2 ▸ hadd 3 (by decide))

/-- Store 8 bytes little-endian at `USize` offset `off` using erased bounds proofs. -/
@[inline] def st8 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) : ByteArray :=
  have hsz' : mem.size < 2 ^ System.Platform.numBits := hsz
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h0 : off.toNat < mem.size := by omega
  have hadd : ∀ j : Nat, j ≤ 7 → (off + OfNat.ofNat j).toNat < mem.size := fun j hj => by
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let m0 := mem.uset off v.toUInt8 h0
  have hs0 : m0.size = mem.size := Array.size_uset h0
  let m1 := m0.uset (off + 1) (v >>> 8).toUInt8 (hs0 ▸ hadd 1 (by decide))
  have hs1 : m1.size = mem.size := (Array.size_uset _).trans hs0
  let m2 := m1.uset (off + 2) (v >>> 16).toUInt8 (hs1 ▸ hadd 2 (by decide))
  have hs2 : m2.size = mem.size := (Array.size_uset _).trans hs1
  let m3 := m2.uset (off + 3) (v >>> 24).toUInt8 (hs2 ▸ hadd 3 (by decide))
  have hs3 : m3.size = mem.size := (Array.size_uset _).trans hs2
  let m4 := m3.uset (off + 4) (v >>> 32).toUInt8 (hs3 ▸ hadd 4 (by decide))
  have hs4 : m4.size = mem.size := (Array.size_uset _).trans hs3
  let m5 := m4.uset (off + 5) (v >>> 40).toUInt8 (hs4 ▸ hadd 5 (by decide))
  have hs5 : m5.size = mem.size := (Array.size_uset _).trans hs4
  let m6 := m5.uset (off + 6) (v >>> 48).toUInt8 (hs5 ▸ hadd 6 (by decide))
  have hs6 : m6.size = mem.size := (Array.size_uset _).trans hs5
  m6.uset (off + 7) (v >>> 56).toUInt8 (hs6 ▸ hadd 7 (by decide))

/-! ## 3. 40-Bit BasicAA Masked Stores (`st2Mask40`, `st4Mask40`, `st8Mask40`) -/

/-- Mask a `USize` offset to 40 bits (`off &&& 0xFFFFFFFFFF`). On 64-bit targets LLVM BasicAA
proves `m_data + off40 + k` (`k ≤ 7`) cannot wrap around 64 bits and alias `m_rc`, collapsing
multi-byte store exclusivity checks to a single RC check. -/
@[inline] def mask40USize (off : USize) : USize :=
  off &&& (0xFFFFFFFFFF : UInt64).toUSize

theorem mask40USize_eq {off : USize} (h40 : off.toNat < 2 ^ 40) :
    mask40USize off = off := by
  unfold mask40USize
  apply USize.toNat.inj
  rw [USize.toNat_and, UInt64.toNat_toUSize]
  rcases System.Platform.numBits_eq with h32 | h64
  · have hsz : USize.size = 2 ^ 32 := by simp [USize.size, h32]
    have hlt : off.toNat < 2 ^ 32 := hsz ▸ off.toBitVec.isLt
    have hm : (0xFFFFFFFFFF : UInt64).toNat % USize.size = 2 ^ 32 - 1 := by
      rw [hsz]; decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  · have hsz : USize.size = 2 ^ 64 := by simp [USize.size, h64]
    have hm : (0xFFFFFFFFFF : UInt64).toNat % USize.size = 2 ^ 40 - 1 := by
      rw [hsz]; decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h40]

/-- Store 2 bytes little-endian at 40-bit masked `USize` offset `off`. -/
@[inline] def st2Mask40 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) : ByteArray :=
  let off40 := mask40USize off
  have hEq : off40 = off := mask40USize_eq (by omega)
  st2 mem off40 v (hEq.symm ▸ h) hsz

/-- Store 4 bytes little-endian at 40-bit masked `USize` offset `off` (1 RC check). -/
@[inline] def st4Mask40 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) : ByteArray :=
  let off40 := mask40USize off
  have hEq : off40 = off := mask40USize_eq (by omega)
  st4 mem off40 v (hEq.symm ▸ h) hsz

/-- Store 8 bytes little-endian at 40-bit masked `USize` offset `off` (1 RC check). -/
@[inline] def st8Mask40 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) : ByteArray :=
  let off40 := mask40USize off
  have hEq : off40 = off := mask40USize_eq (by omega)
  st8 mem off40 v (hEq.symm ▸ h) hsz

theorem st2Mask40_eq_st2 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) :
    st2Mask40 mem off v h hsz h40 = st2 mem off v h hsz := by
  have helper : ∀ (o : USize) (ho : o.toNat + 1 < mem.size),
      o = off → st2 mem o v ho hsz = st2 mem off v h hsz := by
    rintro _ _ rfl; rfl
  unfold st2Mask40
  exact helper (mask40USize off) _ (mask40USize_eq (by omega))

theorem st4Mask40_eq_st4 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) :
    st4Mask40 mem off v h hsz h40 = st4 mem off v h hsz := by
  have helper : ∀ (o : USize) (ho : o.toNat + 3 < mem.size),
      o = off → st4 mem o v ho hsz = st4 mem off v h hsz := by
    rintro _ _ rfl; rfl
  unfold st4Mask40
  exact helper (mask40USize off) _ (mask40USize_eq (by omega))

theorem st8Mask40_eq_st8 (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size)
    (h40 : mem.size < 2 ^ 40) :
    st8Mask40 mem off v h hsz h40 = st8 mem off v h hsz := by
  have helper : ∀ (o : USize) (ho : o.toNat + 7 < mem.size),
      o = off → st8 mem o v ho hsz = st8 mem off v h hsz := by
    rintro _ _ rfl; rfl
  unfold st8Mask40
  exact helper (mask40USize off) _ (mask40USize_eq (by omega))

end LeanQbe.T.FastInterp
