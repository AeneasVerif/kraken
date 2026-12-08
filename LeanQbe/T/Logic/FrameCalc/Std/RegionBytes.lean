/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith

/-!
# `framecalc` standard module: `RegionBytes`

Shared pure kernel bridges (`<= std3`) connecting:
* `byteArr a bs := array (t := i8) a (bs.map UInt8.toBitVec)` ↔ `bytes` ↔ `Eq (bs.At a)` ↔ `region`
* `array64` / `array (t := i32)` ↔ `bytes` / `byteArr` / `region` splits, joins, and carving
* Contiguous workspace carving (`byteArr_carve_region_frame`, `byteArr_split_prefix_region_frame`)
  and re-gluing (`byteArr_glue_region_frame`, `byteArr_glue_mid_post_frame`) for struct init
* Pointer & alignment arithmetic helpers (`ptr_add_ofNat_assoc`, `bv64_mod8_zero_of_and7`,
  `bv64_and_f8_le`, `bv64_no_wrap_of_not_lt`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.FC.RegionBytes

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC

/-- Byte-array separation predicate (`array (t := i8) ptr (bs.map UInt8.toBitVec)`). -/
@[expose] public def byteArr (ptr : BitVec 64) (bs : List UInt8) : Mem 64 → Prop :=
  array (t := i8) ptr (bs.map UInt8.toBitVec)

private theorem i8_bytes_eq : i8.bytes = 1 := by decide
private theorem i32_bytes_eq : i32.bytes = 4 := by decide
private theorem i64_bytes_eq : i64.bytes = 8 := by decide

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
    have hpow : (↑(2 ^ (8 * b) : Nat) : Int) = (2 : Int) ^ (8 * b) := Int.natCast_pow 2 (8 * b)
    rw [hpow, Int.sub_emod, Int.emod_self, Int.sub_zero]
    simp only [Int.emod_emod]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Int.emod_emod]

/-! ## 1. Pointer & Alignment Arithmetic Helpers -/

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

public theorem bv64_no_wrap_of_not_lt {a b : BitVec 64} (h : ¬ a + b < a) :
    a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.lt_def, BitVec.toNat_add] at h
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · exact hsum
  · exfalso; apply h
    rw [show (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 from by omega]
    omega

public theorem bv64_mod8_zero_of_and7 {a : BitVec 64} (h : (a &&& 7#64) = 0#64) :
    a.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
  have h7 : (7 : Nat) % 2 ^ 64 = 7 := by decide
  have h0 : (0 : Nat) % 2 ^ 64 = 0 := rfl
  rw [h7, h0] at h1
  have hmod : a.toNat &&& 7 = a.toNat % 8 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  omega

public theorem bv64_and_f8_le (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

/-! ## 2. `byteArr` ↔ `bytes` ↔ `Eq (bs.At a)` ↔ `region` -/

private theorem bytesOf_map_toBitVec (bs : List UInt8) :
    bytesOf (t := i8) (bs.map UInt8.toBitVec) = bs := by
  induction bs with
  | nil => simp [bytesOf]
  | cons b bs ih =>
    have hb : Int.toBytes i8.bytes
        ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := by
      rw [i8_bytes_eq, show 8 * 1 = 8 by decide]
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
public theorem byteArr_nil (a : BitVec 64) : byteArr a [] = emp := by
  simp only [byteArr, List.map_nil]
  exact array_nil (t := i8) a

public theorem byteArr_cons (a : BitVec 64) (b : UInt8) (bs : List UInt8) :
    byteArr a (b :: bs) = (cell (t := i8) a b.toBitVec ⋆ byteArr (a + 1#64) bs) := by
  have h1 : BitVec.ofNat 64 i8.bytes = 1#64 := by simp [i8_bytes_eq]
  simp only [byteArr, List.map_cons]
  rw [array_cons (t := i8), h1]

public theorem byteArr_len0 {a : BitVec 64} {bs : List UInt8} (h : bs.length = 0) :
    byteArr a bs = emp := by
  cases bs with
  | nil => exact byteArr_nil a
  | cons => simp at h

public theorem byteArr_append (a : BitVec 64) (xs ys : List UInt8) :
    byteArr a (xs ++ ys) = (byteArr a xs ⋆ byteArr (a + BitVec.ofNat 64 xs.length) ys) := by
  simp only [byteArr, List.map_append]
  rw [array_append (t := i8)]
  simp only [i8_bytes_eq, List.length_map, Nat.one_mul]

public theorem byteArr_eq_bytes (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    byteArr a bs = bytes a bs := by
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

public theorem byteArr_eq_At (a : BitVec 64) (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64) :
    byteArr a bs = Eq (bs.At a) :=
  byteArr_eq_bytes a bs hfit

public theorem byteArr_to_bytes {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : byteArr a bs m) : bytes a bs m :=
  (congrFun (byteArr_eq_bytes a bs hfit) m).mp hm

public theorem bytes_to_byteArr {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) : byteArr a bs m :=
  (congrFun (byteArr_eq_bytes a bs hfit) m).mpr hm

public theorem byteArr_to_bytes_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (byteArr a bs ⋆ R) m) :
    (bytes a bs ⋆ R) m := by
  rwa [byteArr_eq_bytes a bs hfit] at hm

public theorem bytes_to_byteArr_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (bytes a bs ⋆ R) m) :
    (byteArr a bs ⋆ R) m := by
  rwa [← byteArr_eq_bytes a bs hfit] at hm

public theorem byteArr_to_region {a : BitVec 64} {bs : List UInt8}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : byteArr a bs m) :
    region a bs.length m :=
  bytes_to_region (byteArr_to_bytes hfit hm)

public theorem byteArr_to_region_len {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hlen : bs.length = n) (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : byteArr a bs m) :
    region a n m := by
  subst hlen; exact byteArr_to_region hn hm

public theorem byteArr_to_region_frame {a : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hfit : bs.length ≤ 2 ^ 64) {m : Mem 64} (hm : (byteArr a bs ⋆ R) m) :
    (region a bs.length ⋆ R) m :=
  sep_mono (fun _ => byteArr_to_region hfit) hm

public theorem region_to_byteArr {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) {m : Mem 64}
    (hm : region a n m) : ∃ bs : List UInt8, bs.length = n ∧ byteArr a bs m := by
  obtain ⟨bs, hlen, hb⟩ := hm
  exact ⟨bs, hlen, bytes_to_byteArr (hlen ▸ hn) hb.symm⟩

public theorem region_to_byteArr_frame {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    (hn : n ≤ 2 ^ 64) {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (byteArr a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := region_to_byteArr hn hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

/-! ## 3. `byteArr` & `region` Split / Join / Slice / Replace -/

public theorem byteArr_split (a : BitVec 64) (bs : List UInt8) {off : Nat}
    (hoff : off ≤ bs.length) :
    byteArr a bs =
      (byteArr a (bs.take off) ⋆ byteArr (a + BitVec.ofNat 64 off) (bs.drop off)) := by
  have hlen : (bs.take off).length = off := by simp [List.length_take, Nat.min_eq_left hoff]
  have happ := byteArr_append a (bs.take off) (bs.drop off)
  rw [List.take_append_drop, hlen] at happ
  exact happ

public theorem byteArr_join {a p : BitVec 64} {xs ys : List UInt8}
    (hp : p = a + BitVec.ofNat 64 xs.length) :
    (byteArr a xs ⋆ byteArr p ys) = byteArr a (xs ++ ys) := by
  subst hp; exact (byteArr_append a xs ys).symm

public theorem byteArr_slice (a : BitVec 64) (bs : List UInt8) {off len : Nat}
    (hle : off + len ≤ bs.length) :
    byteArr a bs =
      (byteArr a (bs.take off) ⋆
        byteArr (a + BitVec.ofNat 64 off) ((bs.drop off).take len) ⋆
        byteArr (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) := by
  have h1 := byteArr_split a bs (by omega : off ≤ bs.length)
  have h2 := byteArr_split (a + BitVec.ofNat 64 off) (bs.drop off)
    (by simp; omega : len ≤ (bs.drop off).length)
  rw [ptr_add_ofNat_assoc, List.drop_drop] at h2
  rw [h1, h2, sep_assoc]

public theorem byteArr_replace {a : BitVec 64} {bs mid : List UInt8} {off len : Nat}
    (hlen : mid.length = len) (hle : off + len ≤ bs.length) :
    (byteArr a (bs.take off) ⋆ byteArr (a + BitVec.ofNat 64 off) mid ⋆
      byteArr (a + BitVec.ofNat 64 (off + len)) (bs.drop (off + len))) =
      byteArr a (bs.take off ++ mid ++ bs.drop (off + len)) := by
  have hoff : off ≤ bs.length := by omega
  have htake : (bs.take off).length = off := by simp [List.length_take, Nat.min_eq_left hoff]
  have hp1 : a + BitVec.ofNat 64 off = a + BitVec.ofNat 64 (bs.take off).length := by rw [htake]
  have hp2 : a + BitVec.ofNat 64 (off + len) =
      a + BitVec.ofNat 64 (bs.take off ++ mid).length := by
    simp [List.length_append, htake, hlen]
  rw [byteArr_join hp1, byteArr_join hp2]

public theorem region_merge_of_sum {a p : BitVec 64} {n1 n2 n : Nat}
    (hp : p = a + BitVec.ofNat 64 n1) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region p n2) = region a n := by
  subst hp; subst hsum; exact region_merge_eq rfl hfit

public theorem region_split_eq {a : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    region a n = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) := by
  subst hsum; exact region_split hfit

/-! ## 4. Typed Array (`array64` / `array (t := i32)`) ↔ `bytes` / `byteArr` / `region` -/

public theorem array64_eq_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact (array_eq_bytesOf (t := i64) a xs (i64_bytes_eq ▸ hfit) hm).symm
  · intro hm
    rw [← hm, array64_eq_array]
    exact array_bytes (t := i64) a xs (i64_bytes_eq ▸ hfit)

public theorem array_i32_eq_bytes (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (i32_bytes_eq ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (i32_bytes_eq ▸ hfit)

public theorem toInt_i64_setWidth (x : BitVec 64) :
    ((toBits i64 x).setWidth (8 * i64.bytes)).toInt = x.toInt := rfl

public theorem toInt_i32_setWidth (x : BitVec 32) :
    ((toBits i32 x).setWidth (8 * i32.bytes)).toInt = x.toInt := rfl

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

public theorem array64_to_bytes_ex (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ bytes a bs m :=
  ⟨bytesOf (t := i64) xs, FC.bytesOf_i64_length xs, FC.array64_to_bytes a xs hfit m hm⟩

public theorem array_i32_to_bytes_ex (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ bytes a bs m :=
  ⟨bytesOf (t := i32) xs, FC.bytesOf_i32_length xs, FC.array_i32_to_bytes a xs hfit m hm⟩

public theorem array64_to_byteArr (a : BitVec 64) (xs : List (BitVec 64)) {m : Mem 64}
    (hm : array64 a xs m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ byteArr a bs m := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil] at hm
    exact ⟨[], by simp, by rw [byteArr_nil]; exact hm⟩
  | cons x xs ih =>
    rw [array64_cons] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨bs, hlen, hmr⟩ := ih (a + 8#64) hr
    have hb0 : byteArr a (Int.toBytes 8 x.toInt) ml :=
      bytes_to_byteArr (by simp [Int.toBytes_length]) hl
    have hb_len : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length _ _
    refine ⟨Int.toBytes 8 x.toInt ++ bs, by simp [hb_len, hlen]; omega, ?_⟩
    rw [byteArr_append, hb_len]
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

public theorem array_i32_to_byteArr (a : BitVec 64) (xs : List (BitVec 32)) {m : Mem 64}
    (hm : array (t := i32) a xs m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ byteArr a bs m := by
  induction xs generalizing a m with
  | nil =>
    rw [array_nil (t := i32)] at hm
    exact ⟨[], by simp, by rw [byteArr_nil]; exact hm⟩
  | cons x xs ih =>
    rw [array_cons (t := i32)] at hm
    rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
    obtain ⟨bs, hlen, hmr⟩ := ih (a + BitVec.ofNat 64 i32.bytes) hr
    have hb0 : byteArr a (Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt) ml :=
      bytes_to_byteArr (by simp [Int.toBytes_length]) hl
    have hb_len : (Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt).length = 4 :=
      Int.toBytes_length _ _
    refine ⟨Int.toBytes 4 ((toBits i32 x).setWidth (8 * i32.bytes)).toInt ++ bs,
      by simp [hlen]; omega, ?_⟩
    rw [byteArr_append, hb_len]
    rw [i32_bytes_eq] at hmr
    exact sep_iff.mpr ⟨ml, mr, hun, hdisj, hb0, hmr⟩

public theorem array64_to_byteArr_frame {a : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * xs.length ∧ (byteArr a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := array64_to_byteArr a xs hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

public theorem array_i32_to_byteArr_frame {a : BitVec 64} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a xs ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 4 * xs.length ∧ (byteArr a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨bs, hlen, hbl⟩ := array_i32_to_byteArr a xs hl
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hbl, hr⟩⟩

public theorem array64_to_region_len {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hlen : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    region a (8 * n) m := by
  subst hlen
  obtain ⟨bs, hbs, hb⟩ := array64_to_bytes_ex a xs hfit hm
  exact hbs ▸ bytes_to_region hb

public theorem array_i32_to_region_len {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) {m : Mem 64}
    (hm : array (t := i32) a xs m) : region a (4 * n) m := by
  subst hlen
  obtain ⟨bs, hbs, hb⟩ := array_i32_to_bytes_ex a xs hfit hm
  exact hbs ▸ bytes_to_region hb

public theorem region_to_array64_len {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (8 * k) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  region_to_array64 k hk hm

public theorem byteArr_to_array64 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64} (hm : byteArr a bs m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs m :=
  region_to_array64 k hk (byteArr_to_region_len hlen hk hm)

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
      have htb : Int.toBytes i32.bytes ((toBits i32 x).setWidth (8 * i32.bytes)).toInt =
          [b0, b1, b2, b3] := by
        rw [i32_bytes_eq, show 8 * 4 = 32 by decide]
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

public theorem byteArr_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : byteArr a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  region_to_array_i32 k hk (byteArr_to_region_len hlen hk hm)

public theorem bytes_to_array_i32 {a : BitVec 64} {bs : List UInt8} (k : Nat)
    (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64} (hm : bytes a bs m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m :=
  region_to_array_i32 k hk (hlen ▸ bytes_to_region hm)

public theorem byteArr_to_array64_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 8 * k) (hk : 8 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (byteArr a bs ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array64 a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨xs, hlen', hal⟩ := byteArr_to_array64 k hlen hk hl
  exact ⟨xs, hlen', sep_iff.mpr ⟨ml, mr, hun, hdisj, hal, hr⟩⟩

public theorem byteArr_to_array_i32_frame {a : BitVec 64} {bs : List UInt8} (k : Nat)
    {R : Mem 64 → Prop} (hlen : bs.length = 4 * k) (hk : 4 * k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (byteArr a bs ⋆ R) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ (array (t := i32) a xs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨xs, hlen', hal⟩ := byteArr_to_array_i32 k hlen hk hl
  exact ⟨xs, hlen', sep_iff.mpr ⟨ml, mr, hun, hdisj, hal, hr⟩⟩

/-! ## 5. Workspace Struct Carving & Gluing Combinators -/

/-- Carve a `cnt`-element `i32` array from the front of `region p rem`. -/
public theorem region_carve_array32_frame {p : BitVec 64} {cnt rem : Nat}
    (h : 4 * cnt ≤ rem) (hrem : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = cnt ∧
      (region (p + BitVec.ofNat 64 (4 * cnt)) (rem - 4 * cnt) ⋆ (array (t := i32) p ws ⋆ R)) m := by
  rw [region_split_eq (n1 := 4 * cnt) (n2 := rem - 4 * cnt) (by omega) hrem, sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mA, mB, hun, hd, hA, hB⟩
  obtain ⟨ws, hl, hw⟩ := region_to_array_i32 cnt (by omega) hA
  have hJ := sep_iff.mpr ⟨mA, mB, hun, hd, hw, hB⟩
  exact ⟨ws, hl, by framecalc using hJ⟩

/-- Carve a `cnt`-element `i64` array from the front of `region p rem`. -/
public theorem region_carve_array64_frame {p : BitVec 64} {cnt rem : Nat}
    (h : 8 * cnt ≤ rem) (hrem : rem ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p rem ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = cnt ∧
      (region (p + BitVec.ofNat 64 (8 * cnt)) (rem - 8 * cnt) ⋆ (array64 p ws ⋆ R)) m := by
  rw [region_split_eq (n1 := 8 * cnt) (n2 := rem - 8 * cnt) (by omega) hrem, sep_assoc] at hm
  rcases sep_iff.mp hm with ⟨mA, mB, hun, hd, hA, hB⟩
  obtain ⟨ws, hl, hw⟩ := region_to_array64_len cnt (by omega) hA
  have hJ := sep_iff.mpr ⟨mA, mB, hun, hd, hw, hB⟩
  exact ⟨ws, hl, by framecalc using hJ⟩

/-- Split a `byteArr wPtr workBs` workspace of length `wCap` into a prefix `region wPtr sz` and
remaining tail `region (wPtr + sz) (wCap - sz)` under frame `R`. -/
public theorem byteArr_split_prefix_region_frame {wPtr : BitVec 64} {workBs : List UInt8}
    {sz wCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : workBs.length = wCap) (hSz : sz ≤ wCap) (hFit : wCap ≤ 2 ^ 64)
    (hm : (byteArr wPtr workBs ⋆ R) m) :
    (region wPtr sz ⋆ (region (wPtr + BitVec.ofNat 64 sz) (wCap - sz) ⋆ R)) m := by
  rcases sep_iff.mp hm with ⟨mW, mR, hun, hd, hW, hR⟩
  have hReg := byteArr_to_region_len hLen hFit hW
  rw [region_split_eq (n1 := sz) (n2 := wCap - sz) (by omega) hFit] at hReg
  have hJ := sep_iff.mpr ⟨mW, mR, hun, hd, hReg, hR⟩
  framecalc using hJ

/-- Carve a `sz`-byte `region cx sz` out of `byteArr wPtr workBs` at pointer
`cx ∈ [wPtr, wPtr + len]`, leaving `byteArr wPtr (workBs.take off)` before and
`byteArr (cx + sz) (workBs.drop (off + sz))` after. -/
public theorem byteArr_carve_region {wPtr cx : BitVec 64} {workBs : List UInt8} {sz : Nat}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + workBs.length)
    (hNw : wPtr.toNat + workBs.length < 2 ^ 64)
    {m : Mem 64} (hm : byteArr wPtr workBs m) :
    (byteArr wPtr (workBs.take (cx.toNat - wPtr.toNat)) ⋆
      region cx sz ⋆
      byteArr (cx + BitVec.ofNat 64 sz) (workBs.drop (cx.toNat - wPtr.toNat + sz))) m := by
  let off := cx.toNat - wPtr.toNat
  have hSl := byteArr_slice wPtr workBs (off := off) (len := sz) (by omega)
  have hCx : wPtr + BitVec.ofNat 64 off = cx := ptr_add_sub_cancel_toNat hLo
  have hEnd : wPtr + BitVec.ofNat 64 (off + sz) = cx + BitVec.ofNat 64 sz := by
    rw [← ptr_add_ofNat_assoc, hCx]
  rw [hSl, hCx, hEnd] at hm
  have hMidLen : ((workBs.drop off).take sz).length = sz := by simp; omega
  rcases sep_iff.mp hm with ⟨mL, mPost, hu1, hd1, hmL, hmPost⟩
  rcases sep_iff.mp hmL with ⟨mPre, mMid, hu2, hd2, hmPre, hmMid⟩
  have hReg : region cx sz mMid := byteArr_to_region_len hMidLen (by omega) hmMid
  exact sep_iff.mpr ⟨mL, mPost, hu1, hd1, sep_iff.mpr ⟨mPre, mMid, hu2, hd2, hmPre, hReg⟩, hmPost⟩

/-- Framed version of `byteArr_carve_region`. -/
public theorem byteArr_carve_region_frame {wPtr cx : BitVec 64} {workBs : List UInt8} {sz : Nat}
    {R : Mem 64 → Prop}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + workBs.length)
    (hNw : wPtr.toNat + workBs.length < 2 ^ 64)
    {m : Mem 64} (hm : (byteArr wPtr workBs ⋆ R) m) :
    (region cx sz ⋆
      byteArr wPtr (workBs.take (cx.toNat - wPtr.toNat)) ⋆
      byteArr (cx + BitVec.ofNat 64 sz) (workBs.drop (cx.toNat - wPtr.toNat + sz)) ⋆ R) m := by
  have hm' : ((byteArr wPtr (workBs.take (cx.toNat - wPtr.toNat)) ⋆
      region cx sz ⋆
      byteArr (cx + BitVec.ofNat 64 sz) (workBs.drop (cx.toNat - wPtr.toNat + sz))) ⋆ R) m :=
    sep_mono (fun _ h => byteArr_carve_region hLo hHi hNw h) hm
  framecalc using hm'

/-- Glue `byteArr wPtr workPre ⋆ region cx sz ⋆ region (cx + sz) (wPtr + wCap - (cx + sz)) ⋆ R`
back into an existential `workBs'` of length `wCap`. -/
public theorem byteArr_glue_region_frame {wPtr cx : BitVec 64} {sz wCap : Nat}
    {workPre : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + wCap)
    (hNw : wPtr.toNat + wCap < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hm : (byteArr wPtr workPre ⋆ region cx sz ⋆
      region (cx + BitVec.ofNat 64 sz) (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆ R) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap ∧ (byteArr wPtr workBs' ⋆ R) m := by
  have hCx : cx = wPtr + BitVec.ofNat 64 workPre.length := by
    rw [hPreLen]; exact (ptr_add_sub_cancel_toNat hLo).symm
  have hEnd : cx + BitVec.ofNat 64 sz = wPtr + BitVec.ofNat 64 (workPre.length + sz) := by
    rw [hCx, ptr_add_ofNat_assoc]
  have hm1 : (region wPtr workPre.length ⋆
      region (wPtr + BitVec.ofNat 64 workPre.length) sz ⋆
      region (wPtr + BitVec.ofNat 64 (workPre.length + sz))
        (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆ R) m := by
    rw [← hCx, ← hEnd]
    have hPreR : ∀ m1, byteArr wPtr workPre m1 → region wPtr workPre.length m1 :=
      fun _ h => byteArr_to_region (by omega) h
    have hmA : (byteArr wPtr workPre ⋆
        (region cx sz ⋆
          region (cx + BitVec.ofNat 64 sz) (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆ R)) m := by
      framecalc using hm
    have hmB := sep_mono hPreR hmA
    framecalc using hmB
  have hm2 : ((region wPtr workPre.length ⋆
      region (wPtr + BitVec.ofNat 64 workPre.length) sz) ⋆
      (region (wPtr + BitVec.ofNat 64 (workPre.length + sz))
        (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆ R)) m := by
    framecalc using hm1
  rw [region_merge_of_sum rfl rfl (by omega)] at hm2
  have hm3 : ((region wPtr (workPre.length + sz) ⋆
      region (wPtr + BitVec.ofNat 64 (workPre.length + sz))
        (wPtr.toNat + wCap - (cx.toNat + sz))) ⋆ R) m := by
    framecalc using hm2
  rw [region_merge_of_sum rfl (by omega : workPre.length + sz +
      (wPtr.toNat + wCap - (cx.toNat + sz)) = wCap) (by omega)] at hm3
  exact region_to_byteArr_frame (by omega) hm3

/-- Glue `byteArr wPtr workPre ⋆ region cx sz ⋆ byteArr (cx + sz) workPost ⋆ R`
back into an existential `workBs'` of length `wCap`. -/
public theorem byteArr_glue_mid_post_frame {wPtr cx : BitVec 64} {sz wCap : Nat}
    {workPre workPost : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + sz ≤ wPtr.toNat + wCap)
    (hNw : wPtr.toNat + wCap < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hPostLen : workPost.length = wPtr.toNat + wCap - (cx.toNat + sz))
    (hm : (byteArr wPtr workPre ⋆ region cx sz ⋆
      byteArr (cx + BitVec.ofNat 64 sz) workPost ⋆ R) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap ∧ (byteArr wPtr workBs' ⋆ R) m := by
  have hmA : (byteArr (cx + BitVec.ofNat 64 sz) workPost ⋆
      (byteArr wPtr workPre ⋆ region cx sz ⋆ R)) m := by
    framecalc using hm
  have hmB : (region (cx + BitVec.ofNat 64 sz) (wPtr.toNat + wCap - (cx.toNat + sz)) ⋆
      (byteArr wPtr workPre ⋆ region cx sz ⋆ R)) m :=
    sep_mono (fun _ h => byteArr_to_region_len hPostLen (by omega) h) hmA
  exact byteArr_glue_region_frame hLo hHi hNw hPreLen (by framecalc using hmB)

end LeanQbe.T.FC.RegionBytes
