/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Bytestring
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Bytestring.Cbs`

Shared `region` ↔ `CBS` / scalar-cell conversions, `BytesReadable` RAM/RO loaders and
stackalloc lifting, and big-endian `u16`/`u24` decoding lemmas for all `8` `CBS` proofs
(`<= std3`, zero `public section`, `framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. `region` ↔ `CBS` & Scalar Cell Conversions -/

/-- Convert arbitrary 16-byte `region p 16` into an initialized `CBS` struct at `p`. -/
public theorem region16_to_cbs (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) : ∃ (cbs0 : CBS), (Eq (cbs0.At p) ⋆ R) m := by
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm
  let d0 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.take 8))
  let l0 : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))
  refine ⟨{ data := d0, len := l0 }, ?_⟩
  have htb : ({ data := d0, len := l0 } : CBS).toBytes = bs := by
    change Int.toBytes 8 d0.toInt ++ Int.toBytes 8 l0.toInt = bs
    have h1 := FC.toBytes_ofInt_ofBytes_eq 8 (bs.take 8) (by simp [hbsL])
    have h2 := FC.toBytes_ofInt_ofBytes_eq 8 (bs.drop 8) (by simp [hbsL])
    rw [show (8 * 8 : Nat) = 64 from rfl] at h1 h2
    rw [h1, h2, List.take_append_drop]
  have hAt : ({ data := d0, len := l0 } : CBS).At p = bs.At p := by
    change ({ data := d0, len := l0 } : CBS).toBytes.At p = bs.At p; rw [htb]
  rwa [hAt]

/-- Convert `cell (t := .bits (8 * b)) p v` back to `region p b`. -/
public theorem cell_bits_to_region {b : Nat} {p : BitVec 64} {v : BitVec (8 * b)}
    {m : Mem 64} (hb : 0 < b) (h : cell (t := .bits (8 * b)) p v m) : region p b m := by
  have htb : (Ty.bits (8 * b)).bytes = b := by simp [Ty.bytes, Ty.size]; omega
  unfold cell at h; dsimp only [toBits] at h; rw [htb] at h
  have _ := hb
  exact ⟨Int.toBytes b (v.setWidth (8 * b)).toInt, Int.toBytes_length _ _, h.symm⟩

/-! ## 2. `BytesReadable` Byte Loading & Stackalloc Lifting -/

/-- Load byte `i` from a `BytesReadable` slice (RAM or `.rodata`). -/
public theorem cbs_load_byte_readable (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) (i : Nat) (hi : i < bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  rcases hr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length i R m rfl hi hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length i R_ro m hdisj rfl hi hmax hro

/-- Equal-length byte arrays at the same base address preserve disjointness from `ro.mem`. -/
public theorem bytesAt_inter_ro_eq_empty {ro : RoState} {p : BitVec 64} {bs1 bs2 : List UInt8}
    (hdisj : (bs1.At p).inter ro.mem = ∅) (hlen : bs2.length = bs1.length) :
    (bs2.At p).inter ro.mem = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 p a).mp ha.1
  have hmem1 : p + BitVec.ofNat 64 i ∈ bs1.At p :=
    (mem_At_iff bs1 p _).mpr ⟨i, hlen ▸ hi, rfl⟩
  have hnot := eq_empty_iff_forall_not_mem.mp hdisj (p + BitVec.ofNat 64 i)
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hnot
  exact hnot ⟨hmem1, ha.2⟩

/-- Lift `BytesReadable ro m p bs` across a disjoint stackalloc frame `sbs.At q`. -/
public theorem bytesReadable_of_sep_roDisj {ro : RoState} {m m_all : Mem 64} {p q : BitVec 64}
    {bs sbs : List UInt8} (hr : BytesReadable ro m p bs)
    (hdisj : (sbs.At q).inter ro.mem = ∅) (hm : (Eq m ⋆ Eq (sbs.At q)) m_all) :
    BytesReadable ro m_all p bs := by
  obtain ⟨m1, m2, rfl, hd12, rfl, rfl⟩ := sep_iff.mp hm
  rcases hr with ⟨R, hmR⟩ | ⟨hmDisj, R_ro, hro⟩
  · refine Or.inl ⟨R ⋆ Eq (sbs.At q), ?_⟩
    have h1 : ((Eq (bs.At p) ⋆ R) ⋆ Eq (sbs.At q)) (m.union (sbs.At q)) :=
      sep_iff.mpr ⟨m, sbs.At q, rfl, hd12, hmR, rfl⟩
    fperm h1
  · refine Or.inr ⟨?_, R_ro, hro⟩
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at ha
    rcases ha.1 with h1 | h2
    · have hnot := eq_empty_iff_forall_not_mem.mp hmDisj a
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hnot; exact hnot ⟨h1, ha.2⟩
    · have hnot := eq_empty_iff_forall_not_mem.mp hdisj a
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hnot; exact hnot ⟨h2, ha.2⟩

/-! ## 3. Big-Endian `u16` & `u24` Decoding Lemmas -/

private theorem bv_u8_shl_toNat (w : Nat) (b : UInt8) (k : Nat) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (b.toBitVec.setWidth w <<< k).toNat = b.toNat * 2 ^ k := by
  have hb := b.toNat_lt; have hpos := Nat.two_pow_pos k
  have hmul : b.toNat * 2 ^ k < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb hpos) hk
  have hbw : b.toNat < 2 ^ w := by
    have := Nat.mul_le_mul_left b.toNat (show 1 ≤ 2 ^ k from hpos); omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem bv_or_u8_shl {w : Nat} {a : BitVec w} (b : UInt8) (k na : Nat)
    (ha : a.toNat = na * 2 ^ (k + 8)) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (a ||| (b.toBitVec.setWidth w <<< k)).toNat = (na * 256 + b.toNat) * 2 ^ k := by
  have hlt : b.toNat * 2 ^ k < 2 ^ (k + 8) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos k)
  have hor : (na * 2 ^ (k + 8)) ||| (b.toNat * 2 ^ k) = na * 2 ^ (k + 8) + b.toNat * 2 ^ k := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, ha, bv_u8_shl_toNat w b k hk, hor, Nat.pow_add,
    Nat.mul_comm (2 ^ k) (2 ^ 8), ← Nat.mul_assoc, ← Nat.add_mul]

public theorem cbs_decode_u16_eq (b0 b1 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 8) ||| b1.toBitVec.setWidth 32).setWidth 16 =
      (UInt16.ofNat (b0.toNat * 256 + b1.toNat)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h := bv_or_u8_shl b1 0 b0.toNat (bv_u8_shl_toNat 32 b0 8 (by decide)) (by decide)
  simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at h
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  rw [BitVec.toNat_setWidth, h, UInt16.toNat_toBitVec, UInt16.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]

public theorem cbs_decode_u24_eq (b0 b1 b2 : UInt8) :
    (((b0.toBitVec.setWidth 32 <<< 16) ||| (b1.toBitVec.setWidth 32 <<< 8)) |||
        b2.toBitVec.setWidth 32) =
      (UInt32.ofNat (b0.toNat * 65536 + b1.toNat * 256 + b2.toNat)).toBitVec := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 8 b0.toNat (bv_u8_shl_toNat 32 b0 16 (by decide)) (by decide)
  have s2 := bv_or_u8_shl b2 0 _ s1 (by decide)
  simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at s2
  rw [s2, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

#assert_std3 region16_to_cbs
#assert_std3 cell_bits_to_region
#assert_std3 cbs_load_byte_readable
#assert_std3 bytesAt_inter_ro_eq_empty
#assert_std3 bytesReadable_of_sep_roDisj
#assert_std3 cbs_decode_u16_eq
#assert_std3 cbs_decode_u24_eq

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
