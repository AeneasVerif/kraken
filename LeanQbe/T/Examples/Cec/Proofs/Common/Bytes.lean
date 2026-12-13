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
import LeanQbe.T.Logic.BytesWord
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

public theorem rd32At_toBitVec_eq_ofInt_ofBytes (bs : List UInt8) {off : Nat}
    (h : off + 4 ≤ bs.length) :
    (rd32At bs off).toBitVec = BitVec.ofInt 32 (Int.ofBytes ((bs.drop off).take 4)) := by
  rw [BytesWord.ofInt32_ofBytes_take4 bs off h]
  have hu (x : UInt8) : BytesWord.u8Bv 32 x = BitVec.ofNat 32 x.toNat := by
    apply BitVec.eq_of_toNat_eq; have := x.toNat_lt; simp [BytesWord.u8Bv, BitVec.toNat_setWidth]
  dsimp only [rd32At, BytesWord.readU32LE, BytesWord.packU32LE]
  rw [u32LE_toBitVec_eq, hu, hu, hu, hu]

/-! ## `bytesMem` ↔ `bytes` ↔ `Eq (bs.At a)` ↔ `region` (via `FrameCalc.Std.RegionBytes`) -/

@[simp]
public theorem bytesMem_nil (a : BitVec 64) : bytesMem a [] = emp :=
  RegionBytes.byteArr_nil a

public theorem bytesMem_cons (a : BitVec 64) (b : UInt8) (bs : List UInt8) :
    bytesMem a (b :: bs) = (cell (t := i8) a b.toBitVec ⋆ bytesMem (a + 1#64) bs) :=
  RegionBytes.byteArr_cons a b bs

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

public theorem streamReadable_advance {base pos endPtr : BitVec 64} {bs : List UInt8} {k : Nat}
    (hs : StreamReadable base pos endPtr bs) (hk : k ≤ endPtr.toNat - pos.toNat) :
    StreamReadable base (pos + BitVec.ofNat 64 k) endPtr bs := by
  rcases hs with ⟨h1, h2, h3⟩
  have hlt : endPtr.toNat < 2 ^ 64 := endPtr.isLt
  have hadd : (pos + BitVec.ofNat 64 k).toNat = pos.toNat + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, h3⟩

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


/-! ## Shared Loop, Index, & `BitVec 32` Arithmetic Helpers -/

public theorem cec_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_succ_lt_self n i h

public theorem cec_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.not_lt.mp h2)

public theorem cec_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2

public theorem cec_lt_of_lt_le_eq {a b c d : Nat} (h1 : a < b) (h2 : b ≤ c) (h3 : d = c) :
    a < d := h3 ▸ Nat.lt_of_lt_of_le h1 h2

public theorem cec_lt_of_lt_lt_le {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c ≤ d) :
    a < d := Nat.lt_of_lt_of_le (Nat.lt_trans h1 h2) h3

public theorem cec_eq_succ_of_le_not_le {a b : Nat} (h1 : a ≤ b + 1) (h2 : ¬ a ≤ b) :
    a = b + 1 := by omega

public theorem cec_fit4_of_lt32 {n : Nat} (h : n < 2 ^ 32) : 4 * n ≤ 2 ^ 64 := by omega

public theorem cec_fit4_2w {p w : Nat} (h1 : p = 2 * w) (h2 : w ≤ 128) : 4 * p ≤ 2 ^ 64 := by
  omega

public theorem cec_fit4_le128 {t w : Nat} (h1 : t = w) (h2 : w ≤ 128) : 4 * t ≤ 2 ^ 64 := by
  omega

public theorem cec_one32_le_succ (n : Nat) : (1#32 : BitVec 32).toNat ≤ n + 1 :=
  Nat.succ_le_succ (Nat.zero_le n)

public theorem cec_bv32_add1_lt {x lim : BitVec 32} (h : x.toNat < lim.toNat) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) lim.isLt)

public theorem cec_bv32_add1_lit_lt {x lim : BitVec 32} (h : x.toNat < lim.toNat) :
    (x + 1#32).toNat = x.toNat + 1 :=
  cec_bv32_add1_lt h

public theorem cec_bv32_add1_le {x lim : BitVec 32} (h1 : x.toNat ≤ lim.toNat)
    (h2 : lim.toNat + 1 < 2 ^ 32) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

public theorem cec_bv32_eq_of_le_not_lt {a b : BitVec 32} (h1 : a.toNat ≤ b.toNat)
    (h2 : ¬ a.toNat < b.toNat) : a = b :=
  BitVec.eq_of_toNat_eq (cec_eq_of_le_not_lt h1 h2)

public theorem cec_bv32_two_mul_le128 {w : BitVec 32} (hw : w.toNat ≤ 128) :
    (2#32 * w).toNat = 2 * w.toNat := by
  rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem cec_bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

public theorem cec_bv64_setWidth32_eq_ofNat (j : BitVec 32) :
    BitVec.setWidth 64 j = BitVec.ofNat 64 j.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem cec_bv32_two_mul_plus1_toNat {v : BitVec 32} (h : 2 * v.toNat + 1 < 2 ^ 32) :
    (2#32 * v + 1#32).toNat = 2 * v.toNat + 1 := by
  have hv : 2#32 * v + 1#32 = BitVec.ofNat 32 (2 * v.toNat + 1) := by
    simp [BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem cec_nat_two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v) % 2 = 0 by omega, show (2 * v + 1) % 2 = 1 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

public theorem cec_rd32_pack4_eq (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    (BitVec.setWidth 32 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 [b0, b1, b2, b3]))) |||
      BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 1 [b0, b1, b2, b3])))) <<< 8#32 |||
      BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 2 [b0, b1, b2, b3])))) <<< 16#32 |||
      BitVec.setWidth 32
        (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop 3 [b0, b1, b2, b3])))) <<< 24#32) =
      (rd32At (b0 :: b1 :: b2 :: b3 :: rest) 0).toBitVec := by
  have hu (b : UInt8) : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  dsimp only [List.take, List.drop]
  rw [ofInt_ofBytes_singleton b0, ofInt_ofBytes_singleton b1,
    ofInt_ofBytes_singleton b2, ofInt_ofBytes_singleton b3, hu, hu, hu, hu]
  simpa [rd32At, List.getD] using (u32LE_toBitVec_eq b0 b1 b2 b3).symm

end LeanQbe.T.Examples.Cec.Proofs.Common
