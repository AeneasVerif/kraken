/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.BytesUnaligned
public import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas

/-!
# CEC v2 Shared Byte / Typed-Array / Region Bridges (`Cec/Proofs/Common/Bytes.lean`)

Delegates generic `byteArr`/`bytes`/`region`/`array64`/`array (t := i32)` bridges to
`LeanQbe.T.FC.RegionBytes` and adds CEC-specific `rd32At` & `StreamReadable` (`hintsBs`) helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.Common

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

/-! ## Pointer Arithmetic & `rd32At` Helpers -/

public theorem ptr_add_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p :=
  RegionBytes.ptr_add_zero p

public theorem ptr_add_ofNat_assoc (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) :=
  RegionBytes.ptr_add_ofNat_assoc p a b

public theorem ptr_add_sub_cancel_toNat {a b : BitVec 64} (hle : a.toNat ≤ b.toNat) :
    a + BitVec.ofNat 64 (b.toNat - a.toNat) = b :=
  RegionBytes.ptr_add_sub_cancel_toNat hle

public theorem rd32At_drop (bs : List UInt8) (off i : Nat) :
    rd32At (bs.drop off) i = rd32At bs (off + i) := by
  simp [rd32At, Nat.add_assoc]

public theorem rd32At_append_left (xs ys : List UInt8) {off : Nat}
    (hoff : off + 4 ≤ xs.length) :
    rd32At (xs ++ ys) off = rd32At xs off := by
  have hget : ∀ k, k < 4 → (xs ++ ys).getD (off + k) 0 = xs.getD (off + k) 0 := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : off + k < xs.length)]
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [rd32At, h0, h1, h2, h3]

public theorem rd32At_take (bs : List UInt8) {off k : Nat} (hk : off + 4 ≤ k) :
    rd32At (bs.take k) off = rd32At bs off := by
  have hget : ∀ j, j < 4 → (bs.take k).getD (off + j) 0 = bs.getD (off + j) 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : off + j < k)]
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [rd32At, h0, h1, h2, h3]

public theorem u32LE_toBitVec_eq (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
      (b3.toUInt32 <<< 24)).toBitVec =
    BitVec.ofNat 32 b0.toNat |||
      (BitVec.ofNat 32 b1.toNat <<< 8) |||
      (BitVec.ofNat 32 b2.toNat <<< 16) |||
      (BitVec.ofNat 32 b3.toNat <<< 24) := by
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  have hu : ∀ x : UInt8, x.toUInt32.toBitVec = BitVec.ofNat 32 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hx := x.toNat_lt
    simp [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]
  simp only [hu]
  rfl

private theorem take4_drop_eq (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = [bs[off], bs[off + 1], bs[off + 2], bs[off + 3]] := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hlen4 : 4 ≤ (bs.drop off).length := by simp; omega
  rcases hd0 : bs.drop off with _ | ⟨x0, tl0⟩
  · simp [hd0] at hlen4
  rcases hd1 : tl0 with _ | ⟨x1, tl1⟩
  · simp [hd0, hd1] at hlen4
  rcases hd2 : tl1 with _ | ⟨x2, tl2⟩
  · simp [hd0, hd1, hd2] at hlen4
  rcases hd3 : tl2 with _ | ⟨x3, tl3⟩
  · simp [hd0, hd1, hd2, hd3] at hlen4
  have hx0 : x0 = bs[off] := by
    have := congrArg (·[0]?) hd0
    simpa [List.getElem?_drop, h0] using this.symm
  have hx1 : x1 = bs[off + 1] := by
    have := congrArg (·[1]?) hd0
    simpa [hd1, List.getElem?_drop, h1] using this.symm
  have hx2 : x2 = bs[off + 2] := by
    have := congrArg (·[2]?) hd0
    simpa [hd1, hd2, List.getElem?_drop, h2] using this.symm
  have hx3 : x3 = bs[off + 3] := by
    have := congrArg (·[3]?) hd0
    simpa [hd1, hd2, hd3, List.getElem?_drop, h3] using this.symm
  simp [hx0, hx1, hx2, hx3]

public theorem rd32At_toBitVec_eq_ofInt_ofBytes (bs : List UInt8) {off : Nat}
    (h : off + 4 ≤ bs.length) :
    (rd32At bs off).toBitVec = BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  have hget : ∀ k, (hk : k < bs.length) → bs.getD k 0 = bs[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  rw [take4_drop_eq bs h, bv32_ofInt_ofBytes]
  simp only [rd32At, hget off h0, hget (off + 1) h1, hget (off + 2) h2, hget (off + 3) h3]
  exact u32LE_toBitVec_eq _ _ _ _

/-! ## `bytesMem` ↔ `bytes` ↔ `Eq (bs.At a)` ↔ `region` (via `FrameCalc.Std.RegionBytes`) -/

@[simp]
public theorem bytesMem_nil (a : BitVec 64) : bytesMem a [] = emp :=
  RegionBytes.byteArr_nil a

public theorem bytesMem_cons (a : BitVec 64) (b : UInt8) (bs : List UInt8) :
    bytesMem a (b :: bs) = (cell (t := i8) a b.toBitVec ⋆ bytesMem (a + 1#64) bs) :=
  RegionBytes.byteArr_cons a b bs

public theorem bytesMem_len0 {a : BitVec 64} {bs : List UInt8} (h : bs.length = 0) :
    bytesMem a bs = emp :=
  RegionBytes.byteArr_len0 h

public theorem bytesMem_append (a : BitVec 64) (xs ys : List UInt8) :
    bytesMem a (xs ++ ys) = (bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) :=
  RegionBytes.byteArr_append a xs ys

public theorem bytesMem_eq_bytes (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    bytesMem a bs = bytes a bs :=
  RegionBytes.byteArr_eq_bytes a bs hfit

public theorem bytesMem_eq_At (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    bytesMem a bs = Eq (bs.At a) :=
  RegionBytes.byteArr_eq_At a bs hfit

public theorem bytesMem_to_bytes {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) : bytes a bs m :=
  RegionBytes.byteArr_to_bytes hfit hm

public theorem bytes_to_bytesMem {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) : bytesMem a bs m :=
  RegionBytes.bytes_to_byteArr hfit hm

public theorem bytesMem_to_bytes_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytesMem a bs ⋆ R) m) :
    (bytes a bs ⋆ R) m :=
  RegionBytes.byteArr_to_bytes_frame hfit hm

public theorem bytes_to_bytesMem_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytes a bs ⋆ R) m) :
    (bytesMem a bs ⋆ R) m :=
  RegionBytes.bytes_to_byteArr_frame hfit hm

public theorem bytesMem_to_region {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    region a bs.length m :=
  RegionBytes.byteArr_to_region hfit hm

public theorem bytesMem_to_region_len {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hlen : bs.length = n) (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    region a n m :=
  RegionBytes.byteArr_to_region_len hlen hn hm

public theorem bytesMem_to_region_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytesMem a bs ⋆ R) m) :
    (region a bs.length ⋆ R) m :=
  RegionBytes.byteArr_to_region_frame hfit hm

public theorem region_to_bytesMem {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a n m) : ∃ bs : List UInt8, bs.length = n ∧ bytesMem a bs m :=
  RegionBytes.region_to_byteArr hn hm

public theorem region_to_bytesMem_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytesMem a bs ⋆ R) m :=
  RegionBytes.region_to_byteArr_frame hn hm

/-! ## `bytesMem` & `region` Split / Join / Slice / `StreamReadable` -/

public theorem bytesMem_split (a : BitVec 64) (bs : List UInt8) {off : Nat}
    (hoff : off ≤ bs.length) :
    bytesMem a bs =
      (bytesMem a (bs.take off) ⋆ bytesMem (a + BitVec.ofNat 64 off) (bs.drop off)) :=
  RegionBytes.byteArr_split a bs hoff

public theorem bytesMem_join {a p : BitVec 64} {xs ys : List UInt8}
    (hp : p = a + BitVec.ofNat 64 xs.length) :
    (bytesMem a xs ⋆ bytesMem p ys) = bytesMem a (xs ++ ys) :=
  RegionBytes.byteArr_join hp

public theorem bytesMem_slice (a : BitVec 64) (bs : List UInt8) {off len : Nat}
    (hle : off + len ≤ bs.length) :
    bytesMem a bs =
      (bytesMem a (bs.take off) ⋆
        bytesMem (a + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        bytesMem (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) :=
  RegionBytes.byteArr_slice a bs hle

public theorem bytesMem_replace {a : BitVec 64} {bs mid : List UInt8} {off len : Nat}
    (hlen : mid.length = len) (hle : off + len ≤ bs.length) :
    (bytesMem a (bs.take off) ⋆ bytesMem (a + BitVec.ofNat 64 off) mid ⋆
      bytesMem (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) =
      bytesMem a (bs.take off ++ mid ++ bs.drop (off + len)) :=
  RegionBytes.byteArr_replace hlen hle

public theorem region_merge_of_sum {a p : BitVec 64} {n1 n2 n : Nat}
    (hp : p = a + BitVec.ofNat 64 n1) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region p n2) = region a n :=
  RegionBytes.region_merge_of_sum hp hsum hfit

public theorem region_split_eq {a : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  RegionBytes.region_split_eq hsum hfit

public theorem stream_hints_split {base pos endPtr : BitVec 64} {bs : List UInt8}
    (hs : StreamReadable base pos endPtr bs) :
    bytesMem base bs =
      (bytesMem base (bs.take (pos.toNat - base.toNat)) ⋆
        bytesMem pos (bs.drop (pos.toNat - base.toNat))) := by
  rcases hs with ⟨h1, h2, h3⟩
  have hoff : pos.toNat - base.toNat ≤ bs.length := by omega
  have hp : pos = base + BitVec.ofNat 64 (pos.toNat - base.toNat) :=
    (ptr_add_sub_cancel_toNat h1).symm
  have hs' := bytesMem_split base bs hoff
  rw [← hp] at hs'
  exact hs'

public theorem stream_hints_join {base pos endPtr : BitVec 64} {bs rem : List UInt8}
    (hs : StreamReadable base pos endPtr bs) :
    (bytesMem base (bs.take (pos.toNat - base.toNat)) ⋆ bytesMem pos rem) =
      bytesMem base (bs.take (pos.toNat - base.toNat) ++ rem) := by
  rcases hs with ⟨h1, h2, h3⟩
  have hoff : pos.toNat - base.toNat ≤ bs.length := by omega
  have hlen : (bs.take (pos.toNat - base.toNat)).length = pos.toNat - base.toNat := by
    simp [List.length_take, Nat.min_eq_left hoff]
  exact bytesMem_join (by rw [hlen]; exact (ptr_add_sub_cancel_toNat h1).symm)

public theorem streamReadable_advance {base pos endPtr : BitVec 64} {bs : List UInt8} {k : Nat}
    (hs : StreamReadable base pos endPtr bs) (hk : k ≤ endPtr.toNat - pos.toNat) :
    StreamReadable base (pos + BitVec.ofNat 64 k) endPtr bs := by
  rcases hs with ⟨h1, h2, h3⟩
  have hlt : endPtr.toNat < 2 ^ 64 := endPtr.isLt
  have hadd : (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, h3⟩

public theorem streamReadable_empty_of_eq {base pos endPtr : BitVec 64} {bs : List UInt8}
    (hs : StreamReadable base pos endPtr bs) (heq : pos = endPtr) :
    bs.drop (pos.toNat - base.toNat) = [] := by
  rcases hs with ⟨h1, h2, h3⟩
  subst heq
  apply List.drop_eq_nil_of_le
  omega

/-! ## `array64` / `array (t := i32)` ↔ `bytesMem` / `bytes` / `region` -/

public theorem array64_split (a : BitVec 64) (xs : List (BitVec 64)) {k : Nat}
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) :=
  RegionBytes.array64_split a xs hk

public theorem array64_join {a p : BitVec 64} {xs ys : List (BitVec 64)}
    (hp : p = a + BitVec.ofNat 64 (8 * xs.length)) :
    (array64 a xs ⋆ array64 p ys) = array64 a (xs ++ ys) :=
  RegionBytes.array64_join hp

public theorem array_i32_split (a : BitVec 64) (xs : List (BitVec 32)) {k : Nat}
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) :=
  RegionBytes.array_i32_split a xs hk

public theorem array_i32_join {a p : BitVec 64} {xs ys : List (BitVec 32)}
    (hp : p = a + BitVec.ofNat 64 (4 * xs.length)) :
    (array (t := i32) a xs ⋆ array (t := i32) p ys) = array (t := i32) a (xs ++ ys) :=
  RegionBytes.array_i32_join hp

public theorem array64_to_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ bytes a bs m :=
  RegionBytes.array64_to_bytes_ex a xs hfit hm

public theorem array_i32_to_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ bytes a bs m :=
  RegionBytes.array_i32_to_bytes_ex a xs hfit hm

public theorem array64_to_bytesMem (a : BitVec 64) (xs : List (BitVec 64)) {m : Mem 64}
    (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ bytesMem a bs m :=
  RegionBytes.array64_to_byteArr a xs hm

public theorem array_i32_to_bytesMem (a : BitVec 64) (xs : List (BitVec 32)) {m : Mem 64}
    (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ bytesMem a bs m :=
  RegionBytes.array_i32_to_byteArr a xs hm

public theorem array64_to_bytesMem_frame {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ (bytesMem a bs ⋆ R) m :=
  RegionBytes.array64_to_byteArr_frame hm

public theorem array_i32_to_bytesMem_frame {a : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ (bytesMem a bs ⋆ R) m :=
  RegionBytes.array_i32_to_byteArr_frame hm

public theorem array64_to_region_len {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hlen : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    region a (8 * n) m :=
  RegionBytes.array64_to_region_len hlen hfit hm

public theorem array_i32_to_region_len {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) {m : Mem 64}
    (hm : array (t := i32) a xs m) : region a (4 * n) m :=
  RegionBytes.array_i32_to_region_len hlen hfit hm

public theorem region_to_array64_len {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (8 * k) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  RegionBytes.region_to_array64_len k hk hm

public theorem bytesMem_to_array64 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  RegionBytes.byteArr_to_array64 k hlen hk hm

public theorem bytes_to_array64 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  RegionBytes.bytes_to_array64 k hlen hk hm

public theorem region_to_array_i32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  RegionBytes.region_to_array_i32 k hk hm

public theorem bytesMem_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  RegionBytes.byteArr_to_array_i32 k hlen hk hm

public theorem bytes_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  RegionBytes.bytes_to_array_i32 k hlen hk hm

public theorem bytesMem_to_array64_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem a bs ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array64 a xs ⋆ R) m :=
  RegionBytes.byteArr_to_array64_frame k hlen hk hm

public theorem bytesMem_to_array_i32_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem a bs ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ (array (t := i32) a xs ⋆ R) m :=
  RegionBytes.byteArr_to_array_i32_frame k hlen hk hm

public theorem bytesMem_split_prefix_region_frame {wPtr : BitVec 64} {workBs : List UInt8}
    {sz wCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : workBs.length = wCap) (hSz : sz ≤ wCap) (hFit : wCap ≤ 2 ^ 64)
    (hm : (bytesMem wPtr workBs ⋆ R) m) :
    (region wPtr sz ⋆ (region (wPtr + BitVec.ofNat 64 sz) (wCap - sz) ⋆ R)) m :=
  RegionBytes.byteArr_split_prefix_region_frame hLen hSz hFit hm

public theorem bytesMem_carve_region_frame {wPtr cx : BitVec 64} {workBs : List UInt8} {sz : Nat}
    {R : Mem 64 → Prop}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + workBs.length)
    (hNw : wPtr.toNat + workBs.length < 2 ^ 64)
    {m : Mem 64} (hm : (bytesMem wPtr workBs ⋆ R) m) :
    (region cx sz ⋆
      bytesMem wPtr (workBs.take (cx.toNat - wPtr.toNat)) ⋆
      bytesMem (cx + BitVec.ofNat 64 sz) (workBs.drop (cx.toNat - wPtr.toNat + sz)) ⋆ R) m :=
  RegionBytes.byteArr_carve_region_frame hLo hHi hNw hm

public theorem bytesMem_glue_region_frame {wPtr cx : BitVec 64} {sz wCap : Nat}
    {workPre : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + wCap)
    (hNw : wPtr.toNat + wCap < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hm : (bytesMem wPtr workPre ⋆ region cx sz ⋆
      region (cx + BitVec.ofNat 64 sz) (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆ R) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap ∧ (bytesMem wPtr workBs' ⋆ R) m :=
  RegionBytes.byteArr_glue_region_frame hLo hHi hNw hPreLen hm

public theorem bytesMem_glue_mid_post_frame {wPtr cx : BitVec 64} {sz wCap : Nat}
    {workPre workPost : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + wCap)
    (hNw : wPtr.toNat + wCap < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hPostLen : workPost.length = wPtr.toNat + wCap - (cx.toNat + sz))
    (hm : (bytesMem wPtr workPre ⋆ region cx sz ⋆
      bytesMem (cx + BitVec.ofNat 64 sz) workPost ⋆ R) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap ∧ (bytesMem wPtr workBs' ⋆ R) m :=
  RegionBytes.byteArr_glue_mid_post_frame hLo hHi hNw hPreLen hPostLen hm

end LeanQbe.T.Examples.Cec.Proofs.Common
