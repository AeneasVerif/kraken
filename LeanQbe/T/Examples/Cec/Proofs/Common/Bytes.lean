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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# CEC v2 Shared Byte / Typed-Array / Region Bridges (`Cec/Proofs/Common/Bytes.lean`)

Provides conflict-free shared separation-logic bridges across `Cec.Proofs.*`:
- `bytesMem ↔ bytes ↔ Eq (bs.At a) ↔ region`
- `bytesMem` split / join / slice / replace & `StreamReadable` (`hintsBs`) helpers
- `array64` / `array (t := i32)` ↔ `bytesMem` / `bytes` / `region` conversions & splits
- `rd32At` ↔ `Int.ofBytes` byte-stream lemmas
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Common

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

private theorem i8_bytes_eq : i8.bytes = 1 := by decide
private theorem i32_bytes_eq : i32.bytes = 4 := by decide

private theorem toBytes_ofInt_bv (b : Nat) (x : Int) :
    Int.toBytes b (BitVec.ofInt (8 * b) x).toInt = Int.toBytes b x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * b) := Int.pow_pos (by decide)
  have hnonneg : (0 : Int) ≤ x % (2 ^ (8 * b) : Int) :=
    Int.emod_nonneg x (Int.ne_of_gt hpos)
  have hx : ((BitVec.ofInt (8 * b) x).toNat : Int) = x % (2 ^ (8 * b) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg hnonneg
  rw [hx]
  by_cases hmsb : (BitVec.ofInt (8 * b) x).msb = true
  · simp only [hmsb, ↓reduceIte]
    have hpow : (↑(2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) := by
      exact Int.natCast_pow 2 (8 * b)
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero]
    simp only [Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Int.emod_emod]

/-! ## Pointer Arithmetic & `rd32At` Helpers -/

public theorem ptr_add_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := by
  simp

public theorem ptr_add_ofNat_assoc (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  exact BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod_mod _ _ _).symm ▸ Nat.mod_add_mod _ _ _)

public theorem ptr_add_sub_cancel_toNat {a b : BitVec 64} (hle : a.toNat ≤ b.toNat) :
    a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  exact BitVec.eq_of_toNat_eq (by
    have hb : b.toNat < 2 ^ 64 := b.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega)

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

/-! ## `bytesMem` ↔ `bytes` ↔ `Eq (bs.At a)` ↔ `region` -/

private theorem bytesOf_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => simp [bytesOf]
  | cons b bs ih =>
    have hb : Int.toBytes i8.bytes
        ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := by
      have hb1 : i8.bytes = 1 := by decide
      rw [hb1, show 8 * 1 = 8 by decide]
      have hbv : (toBits i8 b.toBitVec).setWidth 8 = BitVec.ofInt 8 (b.toNat : Int) := by
        apply BitVec.eq_of_toNat_eq
        have hlt := b.toNat_lt
        simp only [toBits, BitVec.toNat_setWidth, BitVec.toNat_ofInt, UInt8.toNat_toBitVec]
        rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 8),
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hbv]
      have h1 := toBytes_ofInt_bv 1 (b.toNat : Int)
      rw [show 8 * 1 = 8 by decide] at h1
      rw [h1, toBytes_u8]
    rw [List.map_cons]
    change Int.toBytes i8.bytes ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt ++
        bytesOf (t := i8) (bs.map UInt8.toBitVec) = b :: bs
    rw [hb, ih, List.cons_append, List.nil_append]

@[simp]
public theorem bytesMem_nil (a : BitVec 64) : bytesMem a [] = emp := by
  simp only [bytesMem, List.map_nil]
  exact array_nil (t := i8) a

public theorem bytesMem_cons (a : BitVec 64) (b : UInt8) (bs : List UInt8) :
    bytesMem a (b :: bs) = (cell (t := i8) a b.toBitVec ⋆ bytesMem (a + 1#64) bs) := by
  have h1 : BitVec.ofNat 64 i8.bytes = 1#64 := by simp [i8_bytes_eq]
  simp only [bytesMem, List.map_cons]
  rw [array_cons (t := i8), h1]

public theorem bytesMem_len0 {a : BitVec 64} {bs : List UInt8} (h : bs.length = 0) :
    bytesMem a bs = emp := by
  cases bs with
  | nil => exact bytesMem_nil a
  | cons => simp at h

public theorem bytesMem_append (a : BitVec 64) (xs ys : List UInt8) :
    bytesMem a (xs ++ ys) = (bytesMem a xs ⋆ bytesMem (a + BitVec.ofNat 64 xs.length) ys) := by
  simp only [bytesMem, List.map_append]
  rw [array_append (t := i8)]
  simp only [i8_bytes_eq, List.length_map, Nat.one_mul]

public theorem bytesMem_eq_bytes (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    bytesMem a bs = bytes a bs := by
  funext m; apply propext; constructor
  · intro hm
    have hlen : i8.bytes * (bs.map UInt8.toBitVec).length ≤ 2 ^ 64 := by
      simp [i8_bytes_eq, hfit]
    have h := array_eq_bytesOf (t := i8) a (bs.map UInt8.toBitVec) hlen hm
    rw [bytesOf_map_toBitVec] at h
    exact h.symm
  · intro hm
    have hm' : m = bs.At a := hm.symm
    subst hm'
    have hlen : i8.bytes * (bs.map UInt8.toBitVec).length ≤ 2 ^ 64 := by
      simp [i8_bytes_eq, hfit]
    have h := array_bytes (t := i8) a (bs.map UInt8.toBitVec) hlen
    rw [bytesOf_map_toBitVec] at h
    exact h

public theorem bytesMem_eq_At (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    bytesMem a bs = Eq (bs.At a) :=
  bytesMem_eq_bytes a bs hfit

public theorem bytesMem_to_bytes {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) : bytes a bs m :=
  (congrFun (bytesMem_eq_bytes a bs hfit) m).mp hm

public theorem bytes_to_bytesMem {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) : bytesMem a bs m :=
  (congrFun (bytesMem_eq_bytes a bs hfit) m).mpr hm

public theorem bytesMem_to_bytes_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytesMem a bs ⋆ R) m) :
    (bytes a bs ⋆ R) m := by
  rwa [bytesMem_eq_bytes a bs hfit] at hm

public theorem bytes_to_bytesMem_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytes a bs ⋆ R) m) :
    (bytesMem a bs ⋆ R) m := by
  rwa [← bytesMem_eq_bytes a bs hfit] at hm

public theorem bytesMem_to_region {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    region a bs.length m :=
  bytes_to_region (bytesMem_to_bytes hfit hm)

public theorem bytesMem_to_region_len {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hlen : bs.length = n) (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    region a n m := by
  subst hlen; exact bytesMem_to_region hn hm

public theorem bytesMem_to_region_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytesMem a bs ⋆ R) m) :
    (region a bs.length ⋆ R) m :=
  sep_mono (fun _ => bytesMem_to_region hfit) hm

public theorem region_to_bytesMem {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a n m) : ∃ bs : List UInt8, bs.length = n ∧ bytesMem a bs m := by
  obtain ⟨bs, hlen, hb⟩ := hm
  exact ⟨bs, hlen, bytes_to_bytesMem (hlen ▸ hn) hb.symm⟩

public theorem region_to_bytesMem_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytesMem a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := region_to_bytesMem hn hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

/-! ## `bytesMem` & `region` Split / Join / Slice / `StreamReadable` (`m8`) -/

public theorem bytesMem_split (a : BitVec 64) (bs : List UInt8) {off : Nat}
    (hoff : off ≤ bs.length) :
    bytesMem a bs =
      (bytesMem a (bs.take off) ⋆ bytesMem (a + BitVec.ofNat 64 off) (bs.drop off)) := by
  have hlen : (bs.take off).length = off := by simp [List.length_take, Nat.min_eq_left hoff]
  have happ := bytesMem_append a (bs.take off) (bs.drop off)
  rw [List.take_append_drop, hlen] at happ
  exact happ

public theorem bytesMem_join {a p : BitVec 64} {xs ys : List UInt8}
    (hp : p = a + BitVec.ofNat 64 xs.length) :
    (bytesMem a xs ⋆ bytesMem p ys) = bytesMem a (xs ++ ys) := by
  subst hp; exact (bytesMem_append a xs ys).symm

public theorem bytesMem_slice (a : BitVec 64) (bs : List UInt8) {off len : Nat}
    (hle : off + len ≤ bs.length) :
    bytesMem a bs =
      (bytesMem a (bs.take off) ⋆
        bytesMem (a + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        bytesMem (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) := by
  have h1 := bytesMem_split a bs (by omega : off ≤ bs.length)
  have h2 := bytesMem_split (a + BitVec.ofNat 64 off) (bs.drop off)
    (by simp; omega : len ≤ (bs.drop off).length)
  rw [ptr_add_ofNat_assoc, List.drop_drop] at h2
  rw [h1, h2, sep_assoc]

public theorem bytesMem_replace {a : BitVec 64} {bs mid : List UInt8} {off len : Nat}
    (hlen : mid.length = len) (hle : off + len ≤ bs.length) :
    (bytesMem a (bs.take off) ⋆ bytesMem (a + BitVec.ofNat 64 off) mid ⋆
      bytesMem (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) =
      bytesMem a (bs.take off ++ mid ++ bs.drop (off + len)) := by
  have hoff : off ≤ bs.length := by omega
  have htake : (bs.take off).length = off := by simp [List.length_take, Nat.min_eq_left hoff]
  have hp1 : a + BitVec.ofNat 64 off = a + BitVec.ofNat 64 (bs.take off).length := by rw [htake]
  have hp2 : a + BitVec.ofNat 64 (off + len) =
      a + BitVec.ofNat 64 (bs.take off ++ mid).length := by
    simp [List.length_append, htake, hlen]
  rw [bytesMem_join hp1, bytesMem_join hp2]

public theorem region_merge_of_sum {a p : BitVec 64} {n1 n2 n : Nat}
    (hp : p = a + BitVec.ofNat 64 n1) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region p n2) = region a n := by
  subst hp; subst hsum; exact region_merge_eq rfl hfit

public theorem region_split_eq {a : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  subst hsum; exact region_split hfit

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

/-! ## `array64` / `array (t := i32)` ↔ `bytesMem` / `bytes` / `region` (`m7`) -/

public theorem array64_split (a : BitVec 64) (xs : List (BitVec 64)) {k : Nat}
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk]
  have happ := array64_append a (xs.take k) (xs.drop k)
  rw [List.take_append_drop, hlen] at happ
  exact happ

public theorem array64_join {a p : BitVec 64} {xs ys : List (BitVec 64)}
    (hp : p = a + BitVec.ofNat 64 (8 * xs.length)) :
    (array64 a xs ⋆ array64 p ys) = array64 a (xs ++ ys) := by
  subst hp; exact (array64_append a xs ys).symm

public theorem array_i32_split (a : BitVec 64) (xs : List (BitVec 32)) {k : Nat}
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk]
  have happ := array_append (t := i32) a (xs.take k) (xs.drop k)
  rw [List.take_append_drop, hlen, i32_bytes_eq] at happ
  exact happ

public theorem array_i32_join {a p : BitVec 64} {xs ys : List (BitVec 32)}
    (hp : p = a + BitVec.ofNat 64 (4 * xs.length)) :
    (array (t := i32) a xs ⋆ array (t := i32) p ys) = array (t := i32) a (xs ++ ys) := by
  subst hp
  have happ := (array_append (t := i32) a xs ys).symm
  rwa [i32_bytes_eq] at happ

public theorem array64_to_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ bytes a bs m :=
  ⟨bytesOf (t := i64) xs, FC.bytesOf_i64_length xs, FC.array64_to_bytes a xs hfit m hm⟩

public theorem array_i32_to_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ bytes a bs m :=
  ⟨bytesOf (t := i32) xs, FC.bytesOf_i32_length xs, FC.array_i32_to_bytes a xs hfit m hm⟩

public theorem array64_to_bytesMem (a : BitVec 64) (xs : List (BitVec 64)) {m : Mem 64}
    (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ bytesMem a bs m := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil] at hm
    exact ⟨[], by simp, by simpa using hm⟩
  | cons x xs ih =>
    rw [array64_cons] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨bs, hlen, hmr⟩ := ih (a + 8#64) hr
    have hb0 : bytesMem a (Int.toBytes 8 x.toInt) ml :=
      bytes_to_bytesMem (by simp [Int.toBytes_length]) hl
    have hb_len : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length _ _
    refine ⟨Int.toBytes 8 x.toInt ++ bs, by simp [hb_len, hlen]; omega, ?_⟩
    rw [bytesMem_append, hb_len]
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

public theorem array_i32_to_bytesMem (a : BitVec 64) (xs : List (BitVec 32)) {m : Mem 64}
    (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ bytesMem a bs m := by
  induction xs generalizing a m with
  | nil =>
    rw [array_nil (t := i32)] at hm
    exact ⟨[], by simp, by simpa using hm⟩
  | cons x xs ih =>
    rw [array_cons (t := i32)] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨bs, hlen, hmr⟩ := ih (a + BitVec.ofNat 64 i32.bytes) hr
    have hb0 : bytesMem a (Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt) ml :=
      bytes_to_bytesMem (by simp [Int.toBytes_length]) hl
    have hb_len : (Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt).length = 4 :=
      Int.toBytes_length _ _
    refine ⟨Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt ++ bs,
      by simp [hlen]; omega, ?_⟩
    rw [bytesMem_append, hb_len]
    rw [i32_bytes_eq] at hmr
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

public theorem array64_to_bytesMem_frame {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ (bytesMem a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := array64_to_bytesMem a xs hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

public theorem array_i32_to_bytesMem_frame {a : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ (bytesMem a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := array_i32_to_bytesMem a xs hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

public theorem array64_to_region_len {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hlen : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    region a (8 * n) m := by
  subst hlen
  obtain ⟨bs, hbs, hb⟩ := array64_to_bytes a xs hfit hm
  exact hbs ▸ bytes_to_region hb

public theorem array_i32_to_region_len {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) {m : Mem 64}
    (hm : array (t := i32) a xs m) : region a (4 * n) m := by
  subst hlen
  obtain ⟨bs, hbs, hb⟩ := array_i32_to_bytes a xs hfit hm
  exact hbs ▸ bytes_to_region hb

public theorem region_to_array64_len {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (8 * k) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  region_to_array64 k hk hm

public theorem bytesMem_to_array64 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  region_to_array64 k hk (bytesMem_to_region_len hlen hk hm)

public theorem bytes_to_array64 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  region_to_array64 k hk (hlen ▸ bytes_to_region hm)

public theorem region_to_array_i32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m := by
  induction k generalizing a m with
  | zero =>
    rw [Nat.mul_zero] at hm
    obtain ⟨bs, hbs, hb⟩ := hm
    cases bs with
    | nil =>
      have he : emp m := (congrFun (FC.bytes_nil a) m).mp hb.symm
      refine ⟨[], rfl, ?_⟩
      rw [array_nil (t := i32)]
      exact he
    | cons => simp at hbs
  | succ k ih =>
    have h4 : 4 + 4 * k ≤ 2 ^ 64 := by omega
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, region_split h4] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨xs, hlen, hmr⟩ := ih (a := a + BitVec.ofNat 64 4) (by omega) hr
    obtain ⟨bs4, hbs4, hbl⟩ := hl
    rcases bs4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try (simp at hbs4; done)
    let x : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3])
    have hcell : cell (t := i32) a x ml := by
      have hb4 : i32.bytes = 4 := by decide
      have htb : Int.toBytes i32.bytes ((toBits i32 x).setWidth (8 * i32.bytes)).toInt =
          [b0, b1, b2, b3] := by
        rw [hb4, show 8 * 4 = 32 by decide]
        simp only [x, toBits, BitVec.setWidth_eq]
        rw [show (32 : Nat) = 8 * 4 by decide]
        rw [toBytes_ofInt_bv 4 (Int.ofBytes [b0, b1, b2, b3])]
        exact Int.toBytes_ofBytes 4 [b0, b1, b2, b3] (by simp)
      have hcb := cell_bytes (t := i32) a x
      rw [htb, hbl.symm] at hcb
      exact hcb
    refine ⟨x :: xs, by simp [hlen], ?_⟩
    rw [array_cons (t := i32), i32_bytes_eq]
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hcell, hmr⟩

public theorem bytesMem_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytesMem a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  region_to_array_i32 k hk (bytesMem_to_region_len hlen hk hm)

public theorem bytes_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  region_to_array_i32 k hk (hlen ▸ bytes_to_region hm)

public theorem bytesMem_to_array64_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem a bs ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array64 a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨xs, hlen', hal⟩ := bytesMem_to_array64 k hlen hk hl
  exact ⟨xs, hlen', sep_iff.mpr ⟨ml, mr, hun, hdisj, hal, hr⟩⟩

public theorem bytesMem_to_array_i32_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem a bs ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ (array (t := i32) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨xs, hlen', hal⟩ := bytesMem_to_array_i32 k hlen hk hl
  exact ⟨xs, hlen', sep_iff.mpr ⟨ml, mr, hun, hdisj, hal, hr⟩⟩

end LeanQbe.T.Examples.Cec.Proofs.Common
