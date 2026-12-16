/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.Ops
public import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.TyLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Linear Memory Refinement & Accessor Lemmas (`LeanQbe.T.FastInterp.MemLemmas`)

Proofs (`<= std3`, zero FFI, strict module imports, never assuming `USize.size = 2^64`) tying the
zero-branch proof-carrying `USize` `ByteArray` primitives in `LeanQbe.T.FastInterp.Mem` to:
- `Nat`-indexed spec twins `ld1Spec/2/4/8`, `st1Spec/2/4/8` (`readBytesNatIn` / `writeBytesNatIn`).
- One-directional `base = 0` memory refinement `MemRefines (mem : ByteArray) (m : Mem 64)` and
  bounds/value/preservation bridges (`memRefines_loadVal_bounds`, `ldK_of_loadVal`,
  `ldBool_of_loadVal`, `memRefines_storeMem_bounds`, `stK_of_storeMem`, size preservation).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Spec Definitions (`MemRefines`, `ldKSpec`, `stKSpec`) -/

/-- One-directional `base = 0` memory refinement: every byte mapped in `m` at `p : BitVec 64`
is present at `p.toNat` in `mem` with the same value. -/
@[expose] public def MemRefines (mem : ByteArray) (m : Mem 64) : Prop :=
  ∀ (p : BitVec 64) (b : UInt8), m.get? p = some b →
    ∃ h : p.toNat < mem.size, mem[p.toNat] = b

/-- `Nat`-indexed spec twin for `k`-byte little-endian loads. -/
@[expose] public def ldKSpec (k : Nat) (mem : ByteArray) (off : Nat) : UInt64 :=
  UInt64.ofNat (readBytesNatIn mem off k)

public abbrev ld1Spec := ldKSpec 1
public abbrev ld2Spec := ldKSpec 2
public abbrev ld4Spec := ldKSpec 4
public abbrev ld8Spec := ldKSpec 8

/-- `Nat`-indexed spec twin for `k`-byte little-endian stores. -/
@[expose] public def stKSpec (k : Nat) (mem : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  writeBytesNatIn mem off k v.toNat

public abbrev st1Spec := stKSpec 1
public abbrev st2Spec := stKSpec 2
public abbrev st4Spec := stKSpec 4
public abbrev st8Spec := stKSpec 8

/-! ## 2. `USize` and `ByteArray.uget` / `uset` Helpers -/

private theorem u64_toUSize_of_lt {x : UInt64} (hx : x.toNat < USize.size) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hx]

public theorem ba_uget_eq_get! (a : ByteArray) (i : USize) (h : i.toNat < a.size) :
    a.uget i h = a.get! i.toNat := by
  rw [ba_get!_eq a i.toNat h]
  rfl

public theorem ba_uset_eq_set! (a : ByteArray) (i : USize) (b : UInt8) (h : i.toNat < a.size) :
    a.uset i b h = a.set! i.toNat b := by
  apply ByteArray.ext_getElem
  · exact (Array.size_uset h).trans (ByteArray.size_set! a i.toNat b).symm
  · intro j hj1 hj2
    have hsz1 : (a.uset i b h).size = a.size := Array.size_uset h
    have hj : j < a.size := hsz1 ▸ hj1
    show (a.data.uset i b h)[j] = (a.set! i.toNat b)[j]'hj2
    rw [ByteArray.getElem_set! a i.toNat j b h hj]
    exact Array.getElem_set h _

/-! ## 3. Bitwise Packing Equivalence (`ld1/2/4/8_eq_spec`) -/

private theorem u64_or_shl_byte (lo : UInt64) (b : UInt8) (s : Nat)
    (hlo : lo.toNat < 2 ^ s) (hs : s + 8 ≤ 64) :
    (lo ||| (b.toUInt64 <<< OfNat.ofNat s)).toNat = lo.toNat + 2 ^ s * b.toNat ∧
    (lo ||| (b.toUInt64 <<< OfNat.ofNat s)).toNat < 2 ^ (s + 8) := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hs64 : s < 64 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hs
  have hs264 : s < 2 ^ 64 := Nat.lt_trans hs64 (by decide)
  have hsh : (b.toUInt64 <<< OfNat.ofNat s).toNat = b.toNat * 2 ^ s := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hs264,
      Nat.mod_eq_of_lt hs64, Nat.shiftLeft_eq, UInt8.toNat_toUInt64]
    have hpow64 : b.toNat * 2 ^ s < 2 ^ 64 := by
      have h28 : 2 ^ 8 * 2 ^ s = 2 ^ (s + 8) := by rw [Nat.add_comm, Nat.pow_add]
      have hpow_le : 2 ^ (s + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hs
      calc b.toNat * 2 ^ s < 2 ^ 8 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s)
        _ = 2 ^ (s + 8) := h28
        _ ≤ 2 ^ 64 := hpow_le
    exact Nat.mod_eq_of_lt hpow64
  rw [UInt64.toNat_or, hsh]
  have hdisj : lo.toNat ||| b.toNat * 2 ^ s = lo.toNat + 2 ^ s * b.toNat := by
    rw [Nat.mul_comm (2 ^ s) b.toNat, ← Nat.shiftLeft_eq, Nat.add_comm, Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt (a := b.toNat) hlo).symm
  refine ⟨hdisj, ?_⟩
  rw [hdisj, Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide]
  calc lo.toNat + 2 ^ s * b.toNat < 2 ^ s + 2 ^ s * b.toNat := Nat.add_lt_add_right hlo _
    _ = 2 ^ s * (1 + b.toNat) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ 2 ^ s * 256 := Nat.mul_le_mul_left _ (Nat.add_comm 1 b.toNat ▸ Nat.succ_le_of_lt hb)

private theorem usize_add_ofNat_toNat {off : USize} {j : Nat}
    (hfit : off.toNat + j < USize.size) (hj : j < 2 ^ 32) :
    (off + OfNat.ofNat j).toNat = off.toNat + j := by
  have hj_sz : j < USize.size := Nat.lt_of_lt_of_le hj USize.le_size
  rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt hj_sz, Nat.mod_eq_of_lt hfit]

private theorem uget_add_eq_get! {mem : ByteArray} {off : USize} {j : Nat}
    (h : (off + OfNat.ofNat j).toNat < mem.size)
    (hfit : off.toNat + j < USize.size) (hj : j < 2 ^ 32) :
    mem.uget (off + OfNat.ofNat j) h = mem.get! (off.toNat + j) := by
  rw [ba_uget_eq_get!, usize_add_ofNat_toNat hfit hj]

private theorem uget_eq_get! {mem : ByteArray} {off : USize} (h : off.toNat < mem.size) :
    mem.uget off h = mem.get! off.toNat :=
  ba_uget_eq_get! mem off h

private theorem readBytesNatIn_1 (mem : ByteArray) (off : Nat) :
    readBytesNatIn mem off 1 = (mem.get! off).toNat := rfl

private theorem nat_ofBytes_step (b : UInt8) (bs : List UInt8) :
    Nat.ofBytes (b :: bs) = b.toNat + 2 ^ 8 * Nat.ofBytes bs := by
  rw [Nat.ofBytes_cons, Nat.add_comm, Nat.mul_comm]

private theorem nat_ofBytes_2 (b0 b1 : UInt8) :
    Nat.ofBytes [b0, b1] = b0.toNat + 2 ^ 8 * b1.toNat := by
  rw [nat_ofBytes_step, nat_ofBytes_step, show Nat.ofBytes [] = 0 from rfl,
    Nat.mul_zero, Nat.add_zero]

private theorem nat_ofBytes_4 (b0 b1 b2 b3 : UInt8) :
    Nat.ofBytes [b0, b1, b2, b3] =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
  rw [nat_ofBytes_step, nat_ofBytes_step, nat_ofBytes_2]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

private theorem nat_ofBytes_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Nat.ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
  rw [nat_ofBytes_step, nat_ofBytes_step, nat_ofBytes_step, nat_ofBytes_step, nat_ofBytes_4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

private theorem add_lt_of_add_le {off k m sz : Nat} (hk : k ≤ m) (h : off + m < sz) :
    off + k < sz :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hk off) h

public theorem ld1_eq_spec (mem : ByteArray) (off : USize) (h : off.toNat < mem.size) :
    ld1 mem off h = ld1Spec mem off.toNat := by
  unfold ld1 ld1Spec ldKSpec
  rw [readBytesNatIn_1, uget_eq_get!]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (mem.get! off.toNat).toUInt64.toNat = (UInt64.ofNat (mem.get! off.toNat).toNat).toNat
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans (mem.get! off.toNat).toNat_lt (by decide))]

public theorem ld2_eq_spec (mem : ByteArray) (off : USize)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    ld2 mem off h hsz = ld2Spec mem off.toNat := by
  unfold ld2 ld2Spec ldKSpec
  dsimp only
  rw [uget_eq_get!, uget_add_eq_get! (off := off) (j := 1) _ (Nat.lt_trans h hsz) (by decide)]
  have s0 : (mem.get! off.toNat).toUInt64.toNat = (mem.get! off.toNat).toNat ∧
      (mem.get! off.toNat).toUInt64.toNat < 2 ^ 8 := by
    rw [UInt8.toNat_toUInt64]; exact ⟨rfl, (mem.get! off.toNat).toNat_lt⟩
  have s1 := u64_or_shl_byte (mem.get! off.toNat).toUInt64 (mem.get! (off.toNat + 1)) 8
    s0.2 (by decide)
  rw [s0.1] at s1
  have hspec : (UInt64.ofNat (readBytesNatIn mem off.toNat 2)).toNat =
      (mem.get! off.toNat).toNat + 2 ^ 8 * (mem.get! (off.toNat + 1)).toNat := by
    rw [readBytesNatIn_eq, show baSlice mem off.toNat 2 =
      [mem.get! off.toNat, mem.get! (off.toNat + 1)] from rfl, nat_ofBytes_2, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (s1.1 ▸ s1.2) (by decide))
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (s1.1.trans hspec.symm))

private theorem u32_or_toUInt64 (a b : UInt32) :
    (a ||| b).toUInt64 = a.toUInt64 ||| b.toUInt64 := by
  apply UInt64.toNat.inj
  simp [UInt32.toNat_toUInt64]

private theorem u8_toUInt32_shl_toUInt64 (b : UInt8) (s : Nat) (hs : s ≤ 24) :
    (b.toUInt32 <<< UInt32.ofNat s).toUInt64 = b.toUInt64 <<< UInt64.ofNat s := by
  apply UInt64.toNat.inj
  have hs32lt : s < 32 := Nat.lt_of_le_of_lt hs (by decide)
  have hs64lt : s < 64 := Nat.lt_trans hs32lt (by decide)
  have hs32 : (UInt32.ofNat s).toNat % 32 = s := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hs32lt (by decide)),
      Nat.mod_eq_of_lt hs32lt]
  have hs64 : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hs64lt (by decide)),
      Nat.mod_eq_of_lt hs64lt]
  rw [UInt32.toNat_toUInt64, UInt32.toNat_shiftLeft, UInt64.toNat_shiftLeft, hs32, hs64,
    UInt8.toNat_toUInt32, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  have h32 : b.toNat * 2 ^ s < 2 ^ 32 := by
    calc b.toNat * 2 ^ s < 2 ^ 8 * 2 ^ 24 :=
        Nat.mul_lt_mul_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hs) (by decide)
      _ = 2 ^ 32 := by decide
  have h64 : b.toNat * 2 ^ s < 2 ^ 64 := Nat.lt_trans h32 (by decide)
  rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]

public theorem ld4_eq_spec (mem : ByteArray) (off : USize)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz = ld4Spec mem off.toNat := by
  let _ := hsz
  unfold ld4 ld4Spec ldKSpec
  rw [ByteArray.ugetUInt32LE_eq_bytes,
    u32_or_toUInt64, u32_or_toUInt64, u32_or_toUInt64,
    show (mem[off.toNat].toUInt32).toUInt64 = mem[off.toNat].toUInt64 from rfl,
    show ((8 : UInt32)) = UInt32.ofNat 8 from rfl,
    show ((16 : UInt32)) = UInt32.ofNat 16 from rfl,
    show ((24 : UInt32)) = UInt32.ofNat 24 from rfl,
    u8_toUInt32_shl_toUInt64 _ 8 (by decide),
    u8_toUInt32_shl_toUInt64 _ 16 (by decide),
    u8_toUInt32_shl_toUInt64 _ 24 (by decide),
    show (UInt64.ofNat 8) = 8 from rfl,
    show (UInt64.ofNat 16) = 16 from rfl,
    show (UInt64.ofNat 24) = 24 from rfl,
    ← ba_get!_eq mem off.toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h),
    ← ba_get!_eq mem (off.toNat + 1) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 2) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 3) h]
  have s0 : (mem.get! off.toNat).toUInt64.toNat = (mem.get! off.toNat).toNat ∧
      (mem.get! off.toNat).toUInt64.toNat < 2 ^ 8 := by
    rw [UInt8.toNat_toUInt64]; exact ⟨rfl, (mem.get! off.toNat).toNat_lt⟩
  have s1 := u64_or_shl_byte _ (mem.get! (off.toNat + 1)) 8 s0.2 (by decide)
  rw [s0.1] at s1
  have s2 := u64_or_shl_byte _ (mem.get! (off.toNat + 2)) 16 s1.2 (by decide)
  rw [s1.1] at s2
  have s3 := u64_or_shl_byte _ (mem.get! (off.toNat + 3)) 24 s2.2 (by decide)
  rw [s2.1] at s3
  have hspec : (UInt64.ofNat (readBytesNatIn mem off.toNat 4)).toNat =
      (mem.get! off.toNat).toNat + 2 ^ 8 * (mem.get! (off.toNat + 1)).toNat +
      2 ^ 16 * (mem.get! (off.toNat + 2)).toNat + 2 ^ 24 * (mem.get! (off.toNat + 3)).toNat := by
    rw [readBytesNatIn_eq, show baSlice mem off.toNat 4 =
      [mem.get! off.toNat, mem.get! (off.toNat + 1), mem.get! (off.toNat + 2),
        mem.get! (off.toNat + 3)] from rfl, nat_ofBytes_4, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (s3.1 ▸ s3.2) (by decide))
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (s3.1.trans hspec.symm))

public theorem ld8_eq_spec (mem : ByteArray) (off : USize)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    ld8 mem off h hsz = ld8Spec mem off.toNat := by
  let _ := hsz
  unfold ld8 ld8Spec ldKSpec
  rw [ByteArray.ugetUInt64LE_eq_bytes,
    ← ba_get!_eq mem off.toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) h),
    ← ba_get!_eq mem (off.toNat + 1) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 2) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 3) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 4) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 5) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 6) (add_lt_of_add_le (by decide) h),
    ← ba_get!_eq mem (off.toNat + 7) h]
  have s0 : (mem.get! off.toNat).toUInt64.toNat = (mem.get! off.toNat).toNat ∧
      (mem.get! off.toNat).toUInt64.toNat < 2 ^ 8 := by
    rw [UInt8.toNat_toUInt64]; exact ⟨rfl, (mem.get! off.toNat).toNat_lt⟩
  have s1 := u64_or_shl_byte _ (mem.get! (off.toNat + 1)) 8 s0.2 (by decide)
  rw [s0.1] at s1
  have s2 := u64_or_shl_byte _ (mem.get! (off.toNat + 2)) 16 s1.2 (by decide)
  rw [s1.1] at s2
  have s3 := u64_or_shl_byte _ (mem.get! (off.toNat + 3)) 24 s2.2 (by decide)
  rw [s2.1] at s3
  have s4 := u64_or_shl_byte _ (mem.get! (off.toNat + 4)) 32 s3.2 (by decide)
  rw [s3.1] at s4
  have s5 := u64_or_shl_byte _ (mem.get! (off.toNat + 5)) 40 s4.2 (by decide)
  rw [s4.1] at s5
  have s6 := u64_or_shl_byte _ (mem.get! (off.toNat + 6)) 48 s5.2 (by decide)
  rw [s5.1] at s6
  have s7 := u64_or_shl_byte _ (mem.get! (off.toNat + 7)) 56 s6.2 (by decide)
  rw [s6.1] at s7
  have hspec : (UInt64.ofNat (readBytesNatIn mem off.toNat 8)).toNat =
      (mem.get! off.toNat).toNat + 2 ^ 8 * (mem.get! (off.toNat + 1)).toNat +
      2 ^ 16 * (mem.get! (off.toNat + 2)).toNat + 2 ^ 24 * (mem.get! (off.toNat + 3)).toNat +
      2 ^ 32 * (mem.get! (off.toNat + 4)).toNat + 2 ^ 40 * (mem.get! (off.toNat + 5)).toNat +
      2 ^ 48 * (mem.get! (off.toNat + 6)).toNat + 2 ^ 56 * (mem.get! (off.toNat + 7)).toNat := by
    rw [readBytesNatIn_eq, show baSlice mem off.toNat 8 =
      [mem.get! off.toNat, mem.get! (off.toNat + 1), mem.get! (off.toNat + 2),
        mem.get! (off.toNat + 3), mem.get! (off.toNat + 4), mem.get! (off.toNat + 5),
        mem.get! (off.toNat + 6), mem.get! (off.toNat + 7)] from rfl,
      nat_ofBytes_8, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (s7.1 ▸ s7.2)
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (s7.1.trans hspec.symm))

/-! ## 4. Store Equivalence (`st1/2/4/8_eq_spec`) & Size Preservation -/

private theorem u64_toUInt8_eq_ofNat_and_255 (v : UInt64) :
    v.toUInt8 = UInt8.ofNat (v.toNat &&& 255) := by
  rw [Nat.and_two_pow_sub_one_eq_mod v.toNat 8]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change v.toUInt8.toNat = (UInt8.ofNat (v.toNat % 2 ^ 8)).toNat
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
  simp

public theorem st1_eq_spec (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat < mem.size) :
    st1 mem off v h = st1Spec mem off.toNat v := by
  unfold st1 st1Spec stKSpec
  simp only [writeBytesNatIn, beq_iff_eq]
  rw [ba_uset_eq_set!, u64_toUInt8_eq_ofNat_and_255]
  rfl

public theorem st2_eq_spec (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    st2 mem off v h hsz = st2Spec mem off.toNat v := by
  unfold st2 st2Spec stKSpec
  simp only [ba_uset_eq_set!]
  rw [usize_add_ofNat_toNat (Nat.lt_trans h hsz) (by decide)]
  simp [writeBytesNatIn, writeU16LE]

private theorem u64_toUInt32_shr_toUInt8 (v : UInt64) (s : Nat) (hs : s ≤ 24) :
    (v.toUInt32 >>> UInt32.ofNat s).toUInt8 = (v >>> UInt64.ofNat s).toUInt8 := by
  apply UInt8.toNat.inj
  apply Nat.eq_of_testBit_eq
  intro idx
  simp only [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt64.toNat_shiftRight, UInt64.toNat_toUInt32]
  have hs32lt : s < 32 := Nat.lt_of_le_of_lt hs (by decide)
  have hs64lt : s < 64 := Nat.lt_trans hs32lt (by decide)
  have hs32 : (UInt32.ofNat s).toNat % 32 = s := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hs32lt (by decide)),
      Nat.mod_eq_of_lt hs32lt]
  have hs64 : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hs64lt (by decide)),
      Nat.mod_eq_of_lt hs64lt]
  rw [hs32, hs64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hidx : idx < 8
  · have h32 : s + idx < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx s)
      (Nat.add_le_add_right hs 8)
    simp only [hidx, decide_true, Bool.true_and, h32]
  · simp only [hidx, decide_false, Bool.false_and]

private theorem ba_getElem_eq_getElem! (a : ByteArray) (j : Nat) (hj : j < a.size) :
    a[j]'hj = a[j]! :=
  (getElem!_pos a j hj).symm

section
@[grind =] public theorem ba_size_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) : (a.usetUInt32LE i v h).size = a.size :=
  ByteArray.size_usetUInt32LE a i v h

@[grind =] public theorem ba_size_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) : (a.usetUInt64LE i v h).size = a.size :=
  ByteArray.size_usetUInt64LE a i v h

@[grind =] public theorem ba_ugetUInt32LE_usetUInt32LE_self (a : ByteArray) (i : USize)
    (v : UInt32) (h : i.toNat + 4 ≤ a.size)
    (h' : i.toNat + 4 ≤ (a.usetUInt32LE i v h).size) :
    (a.usetUInt32LE i v h).ugetUInt32LE i h' = v :=
  ByteArray.ugetUInt32LE_usetUInt32LE_self a i v h

@[grind =] public theorem ba_ugetUInt64LE_usetUInt64LE_self (a : ByteArray) (i : USize)
    (v : UInt64) (h : i.toNat + 8 ≤ a.size)
    (h' : i.toNat + 8 ≤ (a.usetUInt64LE i v h).size) :
    (a.usetUInt64LE i v h).ugetUInt64LE i h' = v :=
  ByteArray.ugetUInt64LE_usetUInt64LE_self a i v h

@[grind =] public theorem ba_size_uset (a : ByteArray) (i : USize) (b : UInt8)
    (h : i.toNat < a.size) : (a.uset i b h).size = a.size :=
  Array.size_uset h

public theorem ba_getElem_usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size) :
    (a.usetUInt32LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 4 then
        (v >>> UInt32.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← ByteArray.size_usetUInt32LE a i v h]; exact hj) :=
  ByteArray.getElem_usetUInt32LE a i v h j hj

public theorem ba_getElem_usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size) :
    (a.usetUInt64LE i v h)[j]'hj =
      if i.toNat ≤ j ∧ j < i.toNat + 8 then
        (v >>> UInt64.ofNat ((j - i.toNat) * 8)).toUInt8
      else
        a[j]'(by rw [← ByteArray.size_usetUInt64LE a i v h]; exact hj) :=
  ByteArray.getElem_usetUInt64LE a i v h j hj

@[grind =] public theorem ba_getElem_usetUInt32LE_in (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size)
    (hlo : i.toNat ≤ j) (hhi : j < i.toNat + 4) :
    (a.usetUInt32LE i v h)[j]'hj = (v >>> UInt32.ofNat ((j - i.toNat) * 8)).toUInt8 := by
  rw [ByteArray.getElem_usetUInt32LE]; simp only [hlo, hhi, and_self, ↓reduceIte]

@[grind =] public theorem ba_getElem_usetUInt32LE_lt (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size)
    (hlt : j < i.toNat) :
    (a.usetUInt32LE i v h)[j]'hj =
      a[j]'(by rw [← ByteArray.size_usetUInt32LE a i v h]; exact hj) := by
  rw [ByteArray.getElem_usetUInt32LE]
  simp only [Nat.not_le.mpr hlt, false_and, ↓reduceIte]

@[grind =] public theorem ba_getElem_usetUInt32LE_ge (a : ByteArray) (i : USize) (v : UInt32)
    (h : i.toNat + 4 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt32LE i v h).size)
    (hge : i.toNat + 4 ≤ j) :
    (a.usetUInt32LE i v h)[j]'hj =
      a[j]'(by rw [← ByteArray.size_usetUInt32LE a i v h]; exact hj) := by
  rw [ByteArray.getElem_usetUInt32LE]
  simp only [Nat.not_lt.mpr hge, and_false, ↓reduceIte]

@[grind =] public theorem ba_getElem_usetUInt64LE_in (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size)
    (hlo : i.toNat ≤ j) (hhi : j < i.toNat + 8) :
    (a.usetUInt64LE i v h)[j]'hj = (v >>> UInt64.ofNat ((j - i.toNat) * 8)).toUInt8 := by
  rw [ByteArray.getElem_usetUInt64LE]; simp only [hlo, hhi, and_self, ↓reduceIte]

@[grind =] public theorem ba_getElem_usetUInt64LE_lt (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size)
    (hlt : j < i.toNat) :
    (a.usetUInt64LE i v h)[j]'hj =
      a[j]'(by rw [← ByteArray.size_usetUInt64LE a i v h]; exact hj) := by
  rw [ByteArray.getElem_usetUInt64LE]
  simp only [Nat.not_le.mpr hlt, false_and, ↓reduceIte]

@[grind =] public theorem ba_getElem_usetUInt64LE_ge (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) (j : Nat) (hj : j < (a.usetUInt64LE i v h).size)
    (hge : i.toNat + 8 ≤ j) :
    (a.usetUInt64LE i v h)[j]'hj =
      a[j]'(by rw [← ByteArray.size_usetUInt64LE a i v h]; exact hj) := by
  rw [ByteArray.getElem_usetUInt64LE]
  simp only [Nat.not_lt.mpr hge, and_false, ↓reduceIte]

private theorem usetUInt32LE_byte_disj (a : ByteArray) (i j : USize) (v : UInt32)
    (hi : i.toNat + 4 ≤ a.size) (hdisj : j.toNat + 4 ≤ i.toNat ∨ i.toNat + 4 ≤ j.toNat)
    (k : Nat) (hk : k < 4) (h1 : j.toNat + k < (a.usetUInt32LE i v hi).size)
    (h2 : j.toNat + k < a.size) :
    (a.usetUInt32LE i v hi)[j.toNat + k]'h1 = a[j.toNat + k]'h2 := by
  rcases hdisj with hlt | hge
  · exact ba_getElem_usetUInt32LE_lt a i v hi _ h1
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk j.toNat) hlt)
  · exact ba_getElem_usetUInt32LE_ge a i v hi _ h1 (Nat.le_trans hge (Nat.le_add_right _ k))

private theorem usetUInt64LE_byte_disj (a : ByteArray) (i j : USize) (v : UInt64)
    (hi : i.toNat + 8 ≤ a.size) (hdisj : j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat)
    (k : Nat) (hk : k < 8) (h1 : j.toNat + k < (a.usetUInt64LE i v hi).size)
    (h2 : j.toNat + k < a.size) :
    (a.usetUInt64LE i v hi)[j.toNat + k]'h1 = a[j.toNat + k]'h2 := by
  rcases hdisj with hlt | hge
  · exact ba_getElem_usetUInt64LE_lt a i v hi _ h1
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk j.toNat) hlt)
  · exact ba_getElem_usetUInt64LE_ge a i v hi _ h1 (Nat.le_trans hge (Nat.le_add_right _ k))

@[grind =] public theorem ba_ugetUInt32LE_usetUInt32LE_disjoint (a : ByteArray)
    (i j : USize) (v : UInt32) (hi : i.toNat + 4 ≤ a.size) (hj : j.toNat + 4 ≤ a.size)
    (hj' : j.toNat + 4 ≤ (a.usetUInt32LE i v hi).size)
    (hdisj : j.toNat + 4 ≤ i.toNat ∨ i.toNat + 4 ≤ j.toNat) :
    (a.usetUInt32LE i v hi).ugetUInt32LE j hj' = a.ugetUInt32LE j hj := by
  rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
  have h0 := usetUInt32LE_byte_disj a i j v hi hdisj 0 (by decide)
    (Nat.add_zero j.toNat ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hj')
    (Nat.add_zero j.toNat ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hj)
  simp only [Nat.add_zero] at h0
  rw [h0,
    usetUInt32LE_byte_disj a i j v hi hdisj 1 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hj),
    usetUInt32LE_byte_disj a i j v hi hdisj 2 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hj),
    usetUInt32LE_byte_disj a i j v hi hdisj 3 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hj)]

@[grind =] public theorem ba_ugetUInt64LE_usetUInt64LE_disjoint (a : ByteArray)
    (i j : USize) (v : UInt64) (hi : i.toNat + 8 ≤ a.size) (hj : j.toNat + 8 ≤ a.size)
    (hj' : j.toNat + 8 ≤ (a.usetUInt64LE i v hi).size)
    (hdisj : j.toNat + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j.toNat) :
    (a.usetUInt64LE i v hi).ugetUInt64LE j hj' = a.ugetUInt64LE j hj := by
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have h0 := usetUInt64LE_byte_disj a i j v hi hdisj 0 (by decide)
    (Nat.add_zero j.toNat ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hj')
    (Nat.add_zero j.toNat ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) hj)
  simp only [Nat.add_zero] at h0
  rw [h0,
    usetUInt64LE_byte_disj a i j v hi hdisj 1 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 2 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 3 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 4 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 5 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 5 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 6 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 6 < 8) _) hj),
    usetUInt64LE_byte_disj a i j v hi hdisj 7 (by decide) _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 8) _) hj)]

private theorem ba_getElem!_set!_ite {a : ByteArray} {k j : Nat} {b : UInt8} (hk : k < a.size) :
    (a.set! k b)[j]! = if k = j then b else a[j]! := by
  by_cases h : k = j
  · subst h; simp only [↓reduceIte]; exact ByteArray.getElem!_set!_self a k b hk
  · simp only [h, ↓reduceIte]; exact ByteArray.getElem!_set!_ne a k j b h

private theorem ba_set!_size_lt {a : ByteArray} {k m : Nat} {b : UInt8} (h : m < a.size) :
    m < (a.set! k b).size :=
  (ba_size_set! a k b).symm ▸ h

private theorem usetUInt32LE_eq_writeU32LE (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 4 ≤ mem.size) :
    mem.usetUInt32LE off v.toUInt32 h = writeU32LE mem off.toNat v := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_usetUInt32LE, writeU32LE]
  · intro j hj1 hj2
    have hj : j < mem.size := by rwa [ByteArray.size_usetUInt32LE] at hj1
    rw [ByteArray.getElem_usetUInt32LE, ba_getElem_eq_getElem! _ j hj2]
    unfold writeU32LE
    have h0 : off.toNat < mem.size :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) h
    have h1 : off.toNat + 1 < mem.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) h
    have h2 : off.toNat + 2 < mem.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) h
    have h3 : off.toNat + 3 < mem.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) h
    rw [ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt h3))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt h2)),
      ba_getElem!_set!_ite (ba_set!_size_lt h1),
      ba_getElem!_set!_ite h0]
    by_cases hlo : off.toNat ≤ j
    · by_cases hhi : j < off.toNat + 4
      · simp only [hlo, hhi, and_self, ↓reduceIte]
        have hdlt : j - off.toNat < 4 :=
          Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm off.toNat 4 ▸ hhi)
        have hjeq : j = off.toNat + (j - off.toNat) := (Nat.add_sub_of_le hlo).symm
        match hd : j - off.toNat with
        | 0 =>
          have hj0 : j = off.toNat := by rw [hjeq, hd, Nat.add_zero]
          subst hj0
          have hn1 : off.toNat + 1 ≠ off.toNat := Nat.ne_of_gt (Nat.lt_succ_self _)
          have hn2 : off.toNat + 2 ≠ off.toNat := Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
          have hn3 : off.toNat + 3 ≠ off.toNat := Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
          simp only [hn3, hn2, hn1, ↓reduceIte]
          exact u64_toUInt32_shr_toUInt8 v 0 (by decide)
        | 1 =>
          have hj1' : j = off.toNat + 1 := by rw [hjeq, hd]
          subst hj1'
          have hn2 : off.toNat + 2 ≠ off.toNat + 1 :=
            Nat.ne_of_gt (Nat.add_lt_add_left (by decide) _)
          have hn3 : off.toNat + 3 ≠ off.toNat + 1 :=
            Nat.ne_of_gt (Nat.add_lt_add_left (by decide) _)
          simp only [hn3, hn2, ↓reduceIte]
          exact u64_toUInt32_shr_toUInt8 v 8 (by decide)
        | 2 =>
          have hj2' : j = off.toNat + 2 := by rw [hjeq, hd]
          subst hj2'
          have hn3 : off.toNat + 3 ≠ off.toNat + 2 :=
            Nat.ne_of_gt (Nat.add_lt_add_left (by decide) _)
          simp only [hn3, ↓reduceIte]
          exact u64_toUInt32_shr_toUInt8 v 16 (by decide)
        | 3 =>
          have hj3' : j = off.toNat + 3 := by rw [hjeq, hd]
          subst hj3'
          simp only [↓reduceIte]
          exact u64_toUInt32_shr_toUInt8 v 24 (by decide)
        | k + 4 =>
          rw [hd] at hdlt; exact absurd hdlt (Nat.not_lt.mpr (Nat.le_add_left 4 k))
      · have hge : off.toNat + 4 ≤ j := Nat.le_of_not_lt hhi
        have hn : ∀ c < 4, off.toNat + c ≠ j := fun c hc =>
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) hge)
        have hn0 : off.toNat ≠ j := Nat.add_zero off.toNat ▸ hn 0 (by decide)
        simp only [hhi, and_false, ↓reduceIte, hn0, hn 1 (by decide), hn 2 (by decide),
          hn 3 (by decide)]
        exact (getElem!_pos mem j hj).symm
    · have hlt : j < off.toNat := Nat.lt_of_not_ge hlo
      have hn : ∀ c, off.toNat + c ≠ j := fun c =>
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ c))
      have hn0 : off.toNat ≠ j := Nat.ne_of_gt hlt
      simp only [hlo, false_and, ↓reduceIte, hn0, hn 1, hn 2, hn 3]
      exact (getElem!_pos mem j hj).symm

private theorem usetUInt64LE_eq_writeU64LE (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ mem.size) :
    mem.usetUInt64LE off v h = writeU64LE mem off.toNat v := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_usetUInt64LE, writeU64LE]
  · intro j hj1 hj2
    have hj : j < mem.size := by rwa [ByteArray.size_usetUInt64LE] at hj1
    rw [ByteArray.getElem_usetUInt64LE, ba_getElem_eq_getElem! _ j hj2]
    unfold writeU64LE
    have hlt_m : ∀ c < 8, off.toNat + c < mem.size := fun c hc =>
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h
    have h0 : off.toNat < mem.size := Nat.add_zero off.toNat ▸ hlt_m 0 (by decide)
    rw [ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt
          (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt
            (ba_set!_size_lt (hlt_m 7 (by decide))))))))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt
          (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt (hlt_m 6 (by decide)))))))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt
          (ba_set!_size_lt (ba_set!_size_lt (hlt_m 5 (by decide))))))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (ba_set!_size_lt
          (ba_set!_size_lt (hlt_m 4 (by decide)))))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt
          (ba_set!_size_lt (hlt_m 3 (by decide))))),
      ba_getElem!_set!_ite (ba_set!_size_lt (ba_set!_size_lt (hlt_m 2 (by decide)))),
      ba_getElem!_set!_ite (ba_set!_size_lt (hlt_m 1 (by decide))),
      ba_getElem!_set!_ite h0]
    have hgt : ∀ a b, b < a → off.toNat + a ≠ off.toNat + b := fun a b hba =>
      Nat.ne_of_gt (Nat.add_lt_add_left hba off.toNat)
    by_cases hlo : off.toNat ≤ j
    · by_cases hhi : j < off.toNat + 8
      · simp only [hlo, hhi, and_self, ↓reduceIte]
        have hdlt : j - off.toNat < 8 :=
          Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm off.toNat 8 ▸ hhi)
        have hjeq : j = off.toNat + (j - off.toNat) := (Nat.add_sub_of_le hlo).symm
        match hd : j - off.toNat with
        | 0 =>
          have hj' : j = off.toNat := by rw [hjeq, hd, Nat.add_zero]
          subst hj'
          have hgt0 : ∀ a, 0 < a → off.toNat + a ≠ off.toNat := fun a ha =>
            Nat.ne_of_gt (Nat.lt_add_of_pos_right ha)
          simp only [hgt0 7 (by decide), hgt0 6 (by decide), hgt0 5 (by decide),
            hgt0 4 (by decide), hgt0 3 (by decide), hgt0 2 (by decide), hgt0 1 (by decide),
            ↓reduceIte]; rfl
        | 1 =>
          have hj' : j = off.toNat + 1 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 1 (by decide), hgt 6 1 (by decide), hgt 5 1 (by decide),
            hgt 4 1 (by decide), hgt 3 1 (by decide), hgt 2 1 (by decide), ↓reduceIte]; rfl
        | 2 =>
          have hj' : j = off.toNat + 2 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 2 (by decide), hgt 6 2 (by decide), hgt 5 2 (by decide),
            hgt 4 2 (by decide), hgt 3 2 (by decide), ↓reduceIte]; rfl
        | 3 =>
          have hj' : j = off.toNat + 3 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 3 (by decide), hgt 6 3 (by decide), hgt 5 3 (by decide),
            hgt 4 3 (by decide), ↓reduceIte]; rfl
        | 4 =>
          have hj' : j = off.toNat + 4 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 4 (by decide), hgt 6 4 (by decide), hgt 5 4 (by decide),
            ↓reduceIte]; rfl
        | 5 =>
          have hj' : j = off.toNat + 5 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 5 (by decide), hgt 6 5 (by decide), ↓reduceIte]; rfl
        | 6 =>
          have hj' : j = off.toNat + 6 := by rw [hjeq, hd]
          subst hj'
          simp only [hgt 7 6 (by decide), ↓reduceIte]; rfl
        | 7 =>
          have hj' : j = off.toNat + 7 := by rw [hjeq, hd]
          subst hj'
          simp only [↓reduceIte]; rfl
        | k + 8 =>
          rw [hd] at hdlt; exact absurd hdlt (Nat.not_lt.mpr (Nat.le_add_left 8 k))
      · have hge : off.toNat + 8 ≤ j := Nat.le_of_not_lt hhi
        have hn : ∀ c < 8, off.toNat + c ≠ j := fun c hc =>
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) hge)
        have hn0 : off.toNat ≠ j := Nat.add_zero off.toNat ▸ hn 0 (by decide)
        simp only [hhi, and_false, ↓reduceIte, hn0, hn 1 (by decide), hn 2 (by decide),
          hn 3 (by decide), hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn 7 (by decide)]
        exact (getElem!_pos mem j hj).symm
    · have hlt : j < off.toNat := Nat.lt_of_not_ge hlo
      have hn : ∀ c, off.toNat + c ≠ j := fun c =>
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ c))
      have hn0 : off.toNat ≠ j := Nat.ne_of_gt hlt
      simp only [hlo, false_and, ↓reduceIte, hn0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, hn 7]
      exact (getElem!_pos mem j hj).symm

end

public theorem st4_eq_spec (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    st4 mem off v h hsz = st4Spec mem off.toNat v := by
  let _ := hsz
  unfold st4 st4Spec stKSpec
  rw [usetUInt32LE_eq_writeU32LE mem off v (Nat.succ_le_of_lt h)]
  simp [writeBytesNatIn, writeU32LE]

public theorem st8_eq_spec (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    st8 mem off v h hsz = st8Spec mem off.toNat v := by
  let _ := hsz
  unfold st8 st8Spec stKSpec
  rw [usetUInt64LE_eq_writeU64LE mem off v (Nat.succ_le_of_lt h)]
  simp [writeBytesNatIn, writeU64LE]

public theorem st1_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat < mem.size) : (st1 mem off v h).size = mem.size := by
  rw [st1_eq_spec]; exact writeBytesNatIn_size mem off.toNat 1 v.toNat

public theorem st2_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    (st2 mem off v h hsz).size = mem.size := by
  rw [st2_eq_spec]; exact writeBytesNatIn_size mem off.toNat 2 v.toNat

public theorem st4_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (st4 mem off v h hsz).size = mem.size := by
  rw [st4_eq_spec]; exact writeBytesNatIn_size mem off.toNat 4 v.toNat

public theorem st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem off v h hsz).size = mem.size := by
  rw [st8_eq_spec]; exact writeBytesNatIn_size mem off.toNat 8 v.toNat

/-! ## 5. `MemRefines` Bounds & Refinement Bridges for `loadVal` and `storeMem` -/

private theorem bv64_add_toNat_no_wrap {p : BitVec 64} {mem : ByteArray} {k : Nat}
    (hsz : mem.size < USize.size)
    (hmem : ∀ j < k, (p + BitVec.ofNat 64 j).toNat < mem.size) :
    ∀ j < k, (p + BitVec.ofNat 64 j).toNat = p.toNat + j ∧ p.toNat + j < mem.size := by
  have hmem64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
  intro j hj
  induction j with
  | zero =>
    have h0 := hmem 0 hj
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    refine ⟨?_, ?_⟩
    · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero]
    · simpa only [Nat.add_zero] using h0
  | succ j ih =>
    have ihj := ih (Nat.lt_of_succ_lt hj)
    have hlt64 : p.toNat + (j + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ihj.2) hmem64
    have hj1lt : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ p.toNat) hlt64
    have hnat : (p + BitVec.ofNat 64 (j + 1)).toNat = p.toNat + (j + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1lt, Nat.mod_eq_of_lt hlt64]
    have hlt_mem := hmem (j + 1) hj
    rw [hnat] at hlt_mem
    exact ⟨hnat, hlt_mem⟩

private theorem mapM_id_some_iff {α : Type} :
    ∀ {xs : List (Option α)} {ys : List α}, xs.mapM id = some ys →
      ∃ hlen : ys.length = xs.length, ∀ (i : Nat) (hi : i < xs.length),
        xs[i] = some (ys[i]'(hlen ▸ hi))
  | [], [], _ => ⟨rfl, fun _ hi => nomatch hi⟩
  | [], _ :: _, h => by simp at h
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hx, bs', hrest, rfl⟩ := h
    obtain ⟨hlen, hget⟩ := mapM_id_some_iff hrest
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact hx
    | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem loadBytes_some_spec {m : Mem 64} {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (h : m.loadBytes p k = some bs) :
    ∃ hlen : bs.length = k, ∀ (j : Nat) (hj : j < k),
      m.get? (p + BitVec.ofNat 64 j) = some (bs[j]'(hlen ▸ hj)) := by
  rw [mem_loadBytes_def] at h
  obtain ⟨hlen, hget⟩ := mapM_id_some_iff h
  rw [List.length_map, List.length_range] at hlen
  refine ⟨hlen, fun j hj => ?_⟩
  have hj' : j < ((List.range k).map (fun i => m.get? (p + BitVec.ofNat 64 i))).length := by
    simp [hj]
  have hg := hget j hj'
  simpa using hg

/-- If `MemRefines mem m` and `m.loadBytes p k = some bs` (`k ≥ 1`), then `p.toNat + k ≤ mem.size`
and `baSlice mem p.toNat k = bs`. -/
public theorem memRefines_loadBytes {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {k : Nat} {bs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size) (hk : 1 ≤ k)
    (hload : m.loadBytes p k = some bs) :
    p.toNat + k ≤ mem.size ∧ baSlice mem p.toNat k = bs := by
  obtain ⟨hbs_len, hget⟩ := loadBytes_some_spec hload
  have hmem : ∀ j < k, (p + BitVec.ofNat 64 j).toNat < mem.size := fun j hj =>
    (href _ _ (hget j hj)).1
  have hnowrap := bv64_add_toNat_no_wrap hsz hmem
  have hfit : p.toNat + k ≤ mem.size := by
    have hk1 := (hnowrap (k - 1) (Nat.sub_lt hk (by decide))).2
    have hsucc : p.toNat + (k - 1) + 1 = p.toNat + k := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hk]
    exact hsucc ▸ Nat.succ_le_of_lt hk1
  refine ⟨hfit, ?_⟩
  apply List.ext_getElem
  · rw [baSlice_length, hbs_len]
  · intro j hj1 hj2
    rw [baSlice_length] at hj1
    rw [baSlice_getElem mem _ k j hj1]
    obtain ⟨hadd, hlt⟩ := hnowrap j hj1
    obtain ⟨hm_lt, hm_eq⟩ := href _ _ (hget j hj1)
    rw [ba_get!_eq mem _ hlt]
    have hidx : mem[p.toNat + j]'hlt = mem[(p + BitVec.ofNat 64 j).toNat]'hm_lt := by
      congr 1; exact hadd.symm
    rw [hidx, hm_eq]

private theorem off_u64_toUSize_toNat {p : BitVec 64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hlt : p.toNat < mem.size) :
    (UInt64.ofBitVec p).toUSize.toNat = p.toNat := by
  have h1 : (UInt64.ofBitVec p).toNat = p.toNat := rfl
  rw [u64_toUSize_of_lt (h1.symm ▸ Nat.lt_trans hlt hsz), h1]

private theorem p_lt_of_add_le {p k sz : Nat} (hk : 1 ≤ k) (hfit : p + k ≤ sz) : p < sz :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hfit

/-- Erased bounds-proof derivation for `loadVal`: `loadVal m t a = some v` implies
`a.toNat + t.bytes ≤ mem.size` and `(UInt64.ofBitVec a).toUSize.toNat = a.toNat`. -/
public theorem memRefines_loadVal_bounds {mem : ByteArray} {m : Mem 64}
    {t : Ty} {a : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hbytes : 1 ≤ t.bytes) (hload : loadVal m t a = some v) :
    a.toNat + t.bytes ≤ mem.size ∧ (UInt64.ofBitVec a).toUSize.toNat = a.toNat := by
  cases t <;>
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hload <;>
    exact
      let ⟨_, ⟨_, hbs, _⟩, _⟩ := hload
      have hfit := (memRefines_loadBytes href hsz hbytes hbs).1
      ⟨hfit, off_u64_toUSize_toNat hsz (p_lt_of_add_le hbytes hfit)⟩

public theorem ld1_of_loadBytes {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : m.loadBytes p 1 = some bs)
    (h : (UInt64.ofBitVec p).toUSize.toNat < mem.size) :
    ld1 mem (UInt64.ofBitVec p).toUSize h = UInt64.ofNat (Nat.ofBytes bs) := by
  obtain ⟨hfit, hslice⟩ := memRefines_loadBytes href hsz (by decide) hload
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [ld1_eq_spec]
  unfold ld1Spec ldKSpec
  rw [hoff, readBytesNatIn_eq, hslice]

public theorem ld2_of_loadBytes {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : m.loadBytes p 2 = some bs)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 1 < mem.size) :
    ld2 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat (Nat.ofBytes bs) := by
  obtain ⟨hfit, hslice⟩ := memRefines_loadBytes href hsz (by decide) hload
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [ld2_eq_spec]
  unfold ld2Spec ldKSpec
  rw [hoff, readBytesNatIn_eq, hslice]

public theorem ld4_of_loadBytes {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : m.loadBytes p 4 = some bs)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 3 < mem.size) :
    ld4 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat (Nat.ofBytes bs) := by
  obtain ⟨hfit, hslice⟩ := memRefines_loadBytes href hsz (by decide) hload
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [ld4_eq_spec]
  unfold ld4Spec ldKSpec
  rw [hoff, readBytesNatIn_eq, hslice]

public theorem ld8_of_loadBytes {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : m.loadBytes p 8 = some bs)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 7 < mem.size) :
    ld8 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat (Nat.ofBytes bs) := by
  obtain ⟨hfit, hslice⟩ := memRefines_loadBytes href hsz (by decide) hload
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [ld8_eq_spec]
  unfold ld8Spec ldKSpec
  rw [hoff, readBytesNatIn_eq, hslice]

private theorem nat_ofBytes_lt_pow {bs : List UInt8} :
    Nat.ofBytes bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [Nat.ofBytes]
  | cons b bs ih =>
    rw [Nat.ofBytes_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add,
      show (2 ^ 8 : Nat) = 256 by decide, Nat.mul_comm (2 ^ (8 * bs.length)) 256,
      Nat.add_comm, Nat.mul_comm (Nat.ofBytes bs) 256]
    have hb : b.toNat < 256 := b.toNat_lt
    calc b.toNat + 256 * Nat.ofBytes bs
        < 256 + 256 * Nat.ofBytes bs := Nat.add_lt_add_right hb _
      _ = 256 * (1 + Nat.ofBytes bs) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 256 * 2 ^ (8 * bs.length) :=
          Nat.mul_le_mul_left 256 (Nat.add_comm 1 _ ▸ Nat.succ_le_of_lt ih)

private theorem ofInt_nat_toNat_eq {n : Nat} {bs : List UInt8} (hle : 8 * bs.length = n) :
    (BitVec.ofInt n (Nat.ofBytes bs : Int)).toNat = Nat.ofBytes bs := by
  rw [BitVec.toNat_ofInt]
  have hlt : Nat.ofBytes bs < 2 ^ n := by rw [← hle]; exact nat_ofBytes_lt_pow
  have hmod : ((Nat.ofBytes bs : Int) % ((2 ^ n : Nat) : Int)) =
      ((Nat.ofBytes bs % 2 ^ n : Nat) : Int) := by
    rw [← Int.natCast_emod]
  rw [hmod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]

public theorem ld1_of_loadVal {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m (.bits 8) p = some v)
    (h : (UInt64.ofBitVec p).toUSize.toNat < mem.size) :
    ld1 mem (UInt64.ofBitVec p).toUSize h = UInt64.ofNat v.toNat := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    ofBits, Option.some.injEq] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, rfl⟩ := hload
  have hbs_len : bs.length = 1 := (loadBytes_some_spec hbs).1
  rw [ld1_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes,
    ofInt_nat_toNat_eq (by rw [hbs_len])]

public theorem ld2_of_loadVal {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 16}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m (.bits 16) p = some v)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 1 < mem.size) :
    ld2 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat v.toNat := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    ofBits, Option.some.injEq] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, rfl⟩ := hload
  have hbs_len : bs.length = 2 := (loadBytes_some_spec hbs).1
  rw [ld2_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes,
    ofInt_nat_toNat_eq (by rw [hbs_len])]

public theorem ld4_of_loadVal {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 32}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m (.bits 32) p = some v)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 3 < mem.size) :
    ld4 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat v.toNat := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    ofBits, Option.some.injEq] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, rfl⟩ := hload
  have hbs_len : bs.length = 4 := (loadBytes_some_spec hbs).1
  rw [ld4_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes,
    ofInt_nat_toNat_eq (by rw [hbs_len])]

public theorem ld8_of_loadVal {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {v : BitVec 64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m (.bits 64) p = some v)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 7 < mem.size) :
    ld8 mem (UInt64.ofBitVec p).toUSize h hsz = UInt64.ofNat v.toNat := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    ofBits, Option.some.injEq] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, rfl⟩ := hload
  have hbs_len : bs.length = 8 := (loadBytes_some_spec hbs).1
  rw [ld8_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes,
    ofInt_nat_toNat_eq (by rw [hbs_len])]

private theorem ofInt_nat_toNat_mod {n : Nat} {bs : List UInt8} (hle : 8 * bs.length ≤ 64) :
    (BitVec.ofInt n (Nat.ofBytes bs : Int)).toNat =
      (UInt64.ofNat (Nat.ofBytes bs)).toNat % 2 ^ n := by
  have hlt64 : Nat.ofBytes bs < 2 ^ 64 :=
    Nat.lt_of_lt_of_le nat_ofBytes_lt_pow (Nat.pow_le_pow_right (by decide) hle)
  have hmod : ((Nat.ofBytes bs : Int) % ((2 ^ n : Nat) : Int)) =
      ((Nat.ofBytes bs % 2 ^ n : Nat) : Int) := by
    rw [← Int.natCast_emod]
  rw [BitVec.toNat_ofInt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64, hmod, Int.toNat_natCast]

/-- Sub-word/arbitrary-width `loadVal m (.bits n) p` correspondence when `(Ty.bits n).bytes`
is `1`, `2`, `4`, or `8` (result masked modulo `2^n` matches `v.toNat`). -/
public theorem ldK_of_loadVal_bits {mem : ByteArray} {m : Mem 64}
    {n : Nat} {p : BitVec 64} {v : BitVec n}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m (.bits n) p = some v) :
    ((hb : (Ty.bits n).bytes = 1) →
      ∀ (h : (UInt64.ofBitVec p).toUSize.toNat < mem.size),
        (ld1 mem (UInt64.ofBitVec p).toUSize h).toNat % 2 ^ n = v.toNat) ∧
    ((hb : (Ty.bits n).bytes = 2) →
      ∀ (h : (UInt64.ofBitVec p).toUSize.toNat + 1 < mem.size),
        (ld2 mem (UInt64.ofBitVec p).toUSize h hsz).toNat % 2 ^ n = v.toNat) ∧
    ((hb : (Ty.bits n).bytes = 4) →
      ∀ (h : (UInt64.ofBitVec p).toUSize.toNat + 3 < mem.size),
        (ld4 mem (UInt64.ofBitVec p).toUSize h hsz).toNat % 2 ^ n = v.toNat) ∧
    ((hb : (Ty.bits n).bytes = 8) →
      ∀ (h : (UInt64.ofBitVec p).toUSize.toNat + 7 < mem.size),
        (ld8 mem (UInt64.ofBitVec p).toUSize h hsz).toNat % 2 ^ n = v.toNat) := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    ofBits, Option.some.injEq] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, rfl⟩ := hload
  have hbs_len : bs.length = (Ty.bits n).bytes := (loadBytes_some_spec hbs).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb h
    rw [hb] at hbs hbs_len
    rw [ld1_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes]
    exact (ofInt_nat_toNat_mod (by rw [hbs_len]; decide)).symm
  · intro hb h
    rw [hb] at hbs hbs_len
    rw [ld2_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes]
    exact (ofInt_nat_toNat_mod (by rw [hbs_len]; decide)).symm
  · intro hb h
    rw [hb] at hbs hbs_len
    rw [ld4_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes]
    exact (ofInt_nat_toNat_mod (by rw [hbs_len]; decide)).symm
  · intro hb h
    rw [hb] at hbs hbs_len
    rw [ld8_of_loadBytes href hsz hbs h, int_ofBytes_eq_nat_ofBytes]
    exact (ofInt_nat_toNat_mod (by rw [hbs_len]; decide)).symm

/-- For `.bool`, `loadVal m .bool p = some b` proves the byte is `0` or `1`, so zero-branch
`ld1` directly returns `1` or `0`. -/
public theorem ldBool_of_loadVal {mem : ByteArray} {m : Mem 64}
    {p : BitVec 64} {b : Bool}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hload : loadVal m .bool p = some b)
    (h : (UInt64.ofBitVec p).toUSize.toNat < mem.size) :
    ld1 mem (UInt64.ofBitVec p).toUSize h = (if b then 1 else 0) := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hload
  obtain ⟨z, ⟨bs, hbs, rfl⟩, hz⟩ := hload
  have htb : Ty.bool.bytes = 1 := rfl
  rw [htb] at hbs
  obtain ⟨hfit, hslice⟩ := memRefines_loadBytes href hsz (by decide) hbs
  have hbs_len : bs.length = 1 := (loadBytes_some_spec hbs).1
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [ld1_eq_spec]
  unfold ld1Spec ldKSpec
  rw [hoff, readBytesNatIn_eq, hslice]
  cases bs with
  | nil => cases hbs_len
  | cons b0 rest =>
    cases rest with
    | cons _ _ => cases hbs_len
    | nil =>
      have hof : Int.ofBytes [b0] = (b0.toNat : Int) := by simp [Int.ofBytes]
      rw [hof] at hz
      by_cases h0 : b0.toNat = 0
      · have hb0 : b0 = 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        have hbv : b = false := by simp [h0] at hz; exact hz
        subst hb0 hbv; decide
      · by_cases h1 : b0.toNat = 1
        · have hb1 : b0 = 1 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
          have hbv : b = true := by simp [h1] at hz; exact hz
          subst hb1 hbv; decide
        · have hne0 : (b0.toNat : Int) ≠ 0 := fun hc => h0 (Int.ofNat.inj hc)
          have hne1 : (b0.toNat : Int) ≠ 1 := fun hc => h1 (Int.ofNat.inj hc)
          simp [beq_false_of_ne hne0, beq_false_of_ne hne1] at hz

/-- Generic `MemRefines` preservation for writing `newBs` of length `k` at `p`. -/
public theorem memRefines_storeBytes {mem mem' : ByteArray} {m : Mem 64}
    {p : BitVec 64} {k : Nat} {oldBs newBs : List UInt8}
    (href : MemRefines mem m) (hsz : mem.size < USize.size) (hk : 1 ≤ k)
    (hload : m.loadBytes p k = some oldBs) (hnew_len : newBs.length = k)
    (hmem'_sz : mem'.size = mem.size)
    (hmem'_list : mem'.data.toList =
      mem.data.toList.take p.toNat ++ newBs ++ mem.data.toList.drop (p.toNat + k)) :
    MemRefines mem' (m.storeBytes p newBs) := by
  have hmem64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
  obtain ⟨hfit, _⟩ := memRefines_loadBytes href hsz hk hload
  have hbalen : mem.data.toList.length = mem.size := Array.length_toList
  have hp_le : p.toNat ≤ mem.size := Nat.le_trans (Nat.le_add_right _ k) hfit
  have htake_len : (mem.data.toList.take p.toNat).length = p.toNat := by
    rw [List.length_take, hbalen, Nat.min_eq_left hp_le]
  intro q b hq
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union] at hq
  by_cases hmem_at : q ∈ newBs.At p
  · obtain ⟨j, hj, rfl⟩ := (mem_At_iff newBs p q).mp hmem_at
    have hjk : j < k := hnew_len ▸ hj
    have hlt_mem : p.toNat + j < mem.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjk _) hfit
    have hlt64 : p.toNat + j < 2 ^ 64 := Nat.lt_trans hlt_mem hmem64
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left j _) hlt64
    have hnew_lt64 : newBs.length < 2 ^ 64 :=
      hnew_len.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k _) hfit) hmem64
    have hget_at : (newBs.At p)[p + BitVec.ofNat 64 j]? = some newBs[j] := by
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx newBs p j hj64 (Nat.le_of_lt hnew_lt64)]
      exact List.getElem?_eq_getElem hj
    rw [hget_at, Option.some_or, Option.some.injEq] at hq
    subst hq
    have hadd : (p + BitVec.ofNat 64 j).toNat = p.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hlt64]
    have hlt' : (p + BitVec.ofNat 64 j).toNat < mem'.size := hadd.symm ▸ hmem'_sz.symm ▸ hlt_mem
    refine ⟨hlt', ?_⟩
    have hget_m' : mem'[(p + BitVec.ofNat 64 j).toNat]'hlt' =
        mem'.data.toList[(p + BitVec.ofNat 64 j).toNat]'(by
          rw [Array.length_toList]; exact hlt') := by
      show mem'.data[(p + BitVec.ofNat 64 j).toNat] = _
      rw [Array.getElem_toList]
    rw [hget_m']
    simp only [hmem'_list, hadd]
    have hlen_l : p.toNat + j < (mem.data.toList.take p.toNat ++ newBs).length := by
      rw [List.length_append, htake_len]; exact Nat.add_lt_add_left hj _
    rw [List.getElem_append_left hlen_l,
      List.getElem_append_right (htake_len.symm ▸ Nat.le_add_right p.toNat j)]
    congr 1; rw [htake_len, Nat.add_sub_cancel_left]
  · have hnone : (newBs.At p)[q]? = none := ExtHashMap.getElem?_eq_none hmem_at
    rw [hnone, Option.none_or, ← ExtHashMap.get?_eq_getElem?] at hq
    obtain ⟨hq_lt, hq_eq⟩ := href q b hq
    have hq_lt' : q.toNat < mem'.size := hmem'_sz ▸ hq_lt
    refine ⟨hq_lt', ?_⟩
    have hnot_in : ¬ (p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + k) := by
      rintro ⟨h1, h2⟩
      apply hmem_at
      rw [mem_At_iff]
      have hdiff_lt_k : q.toNat - p.toNat < k :=
        Nat.sub_lt_left_of_lt_add h1 (Nat.add_comm p.toNat k ▸ h2)
      refine ⟨q.toNat - p.toNat, hnew_len.symm ▸ hdiff_lt_k, ?_⟩
      apply BitVec.eq_of_toNat_eq
      have hsum_lt : p.toNat + (q.toNat - p.toNat) < 2 ^ 64 := by
        rw [Nat.add_sub_of_le h1]; exact q.isLt
      have hdiff_lt : q.toNat - p.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt,
        Nat.mod_eq_of_lt hsum_lt, Nat.add_sub_of_le h1]
    have hget_m' : mem'[q.toNat]'hq_lt' =
        mem'.data.toList[q.toNat]'(by rw [Array.length_toList]; exact hq_lt') := by
      show mem'.data[q.toNat] = _; rw [Array.getElem_toList]
    have hget_m : mem[q.toNat]'hq_lt =
        mem.data.toList[q.toNat]'(by rw [Array.length_toList]; exact hq_lt) := by
      show mem.data[q.toNat] = _; rw [Array.getElem_toList]
    rw [hget_m', ← hq_eq, hget_m]
    simp only [hmem'_list]
    by_cases h1 : q.toNat < p.toNat
    · have hlen_l : q.toNat < (mem.data.toList.take p.toNat ++ newBs).length := by
        rw [List.length_append, htake_len]
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      rw [List.getElem_append_left hlen_l,
        List.getElem_append_left (htake_len.symm ▸ h1), List.getElem_take]
    · have hge : p.toNat + k ≤ q.toNat :=
        Nat.le_of_not_lt fun h2 => hnot_in ⟨Nat.le_of_not_lt h1, h2⟩
      have hlen_r : (mem.data.toList.take p.toNat ++ newBs).length ≤ q.toNat := by
        rw [List.length_append, htake_len, hnew_len]; exact hge
      rw [List.getElem_append_right hlen_r, List.getElem_drop]
      congr 1; rw [List.length_append, htake_len, hnew_len, Nat.add_sub_of_le hge]

/-- Erased bounds-proof derivation for `storeMem`: `storeOk m t p` implies
`p.toNat + t.bytes ≤ mem.size` and `(UInt64.ofBitVec p).toUSize.toNat = p.toNat`. -/
public theorem memRefines_storeMem_bounds {mem : ByteArray} {m : Mem 64}
    {t : Ty} {p : BitVec 64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hbytes : 1 ≤ t.bytes) (hok : storeOk m t p) :
    p.toNat + t.bytes ≤ mem.size ∧ (UInt64.ofBitVec p).toUSize.toNat = p.toNat := by
  obtain ⟨i, hi⟩ := hok
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨oldBs, hload, -⟩ := hi
  have hfit := (memRefines_loadBytes href hsz hbytes hload).1
  exact ⟨hfit, off_u64_toUSize_toNat hsz (p_lt_of_add_le hbytes hfit)⟩

private theorem stKSpec_of_storeMem {mem : ByteArray} {m : Mem 64}
    {t : Ty} {k : Nat} {p : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hk1 : 1 ≤ k) (htk : t.bytes = k) (htsize : t.size ≤ 64)
    (hok : storeOk m t p) :
    p.toNat + k ≤ mem.size ∧
      (stKSpec k mem p.toNat (UInt64.ofNat (toBits t v).toNat)).size = mem.size ∧
      MemRefines (stKSpec k mem p.toNat (UInt64.ofNat (toBits t v).toNat)) (storeMem m t p v) := by
  obtain ⟨i, hi⟩ := hok
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨oldBs, hload, -⟩ := hi
  rw [htk] at hload
  obtain ⟨hfit, _⟩ := memRefines_loadBytes href hsz hk1 hload
  have hval : (UInt64.ofNat (toBits t v).toNat).toNat = (toBits t v).toNat := by
    rw [UInt64.toNat_ofNat']
    have hlt64 : (toBits t v).toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (toBits t v).isLt (Nat.pow_le_pow_right (by decide) htsize)
    exact Nat.mod_eq_of_lt hlt64
  let mem' := writeBytesNatIn mem p.toNat k (UInt64.ofNat (toBits t v).toNat).toNat
  have hmem'_sz : mem'.size = mem.size := writeBytesNatIn_size ..
  have hmem'_list : mem'.data.toList =
      mem.data.toList.take p.toNat ++ Nat.toBytes k (toBits t v).toNat ++
      mem.data.toList.drop (p.toNat + k) := by
    dsimp only [mem']
    rw [hval]
    exact writeBytesNatIn_data_toList mem p.toNat k (toBits t v).toNat hfit
  have hstore_eq : storeMem m t p v = m.storeBytes p (Nat.toBytes k (toBits t v).toNat) := by
    unfold storeMem
    rw [mem_storeInt_def, htk]
    congr 1
    simpa [htk] using int_toBytes_store_eq t v
  refine ⟨hfit, hmem'_sz, ?_⟩
  rw [hstore_eq]
  exact memRefines_storeBytes href hsz hk1 hload (Nat.toBytes_length k _) hmem'_sz hmem'_list

public theorem st1_of_storeMem {mem : ByteArray} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (htk : t.bytes = 1) (htsize : t.size ≤ 64) (hok : storeOk m t p)
    (h : (UInt64.ofBitVec p).toUSize.toNat < mem.size) :
    (st1 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h).size = mem.size ∧
    MemRefines
      (st1 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h)
      (storeMem m t p v) := by
  obtain ⟨hfit, hmsz, href'⟩ :=
    stKSpec_of_storeMem (k := 1) (v := v) href hsz (by decide) htk htsize hok
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [st1_eq_spec]
  dsimp only [st1Spec]
  rw [hoff]
  exact ⟨hmsz, href'⟩

public theorem st2_of_storeMem {mem : ByteArray} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (htk : t.bytes = 2) (htsize : t.size ≤ 64) (hok : storeOk m t p)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 1 < mem.size) :
    (st2 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz).size =
      mem.size ∧
    MemRefines
      (st2 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz)
      (storeMem m t p v) := by
  obtain ⟨hfit, hmsz, href'⟩ :=
    stKSpec_of_storeMem (k := 2) (v := v) href hsz (by decide) htk htsize hok
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [st2_eq_spec]
  dsimp only [st2Spec]
  rw [hoff]
  exact ⟨hmsz, href'⟩

public theorem st4_of_storeMem {mem : ByteArray} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (htk : t.bytes = 4) (htsize : t.size ≤ 64) (hok : storeOk m t p)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 3 < mem.size) :
    (st4 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz).size =
      mem.size ∧
    MemRefines
      (st4 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz)
      (storeMem m t p v) := by
  obtain ⟨hfit, hmsz, href'⟩ :=
    stKSpec_of_storeMem (k := 4) (v := v) href hsz (by decide) htk htsize hok
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [st4_eq_spec]
  dsimp only [st4Spec]
  rw [hoff]
  exact ⟨hmsz, href'⟩

public theorem st8_of_storeMem {mem : ByteArray} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (htk : t.bytes = 8) (htsize : t.size ≤ 64) (hok : storeOk m t p)
    (h : (UInt64.ofBitVec p).toUSize.toNat + 7 < mem.size) :
    (st8 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz).size =
      mem.size ∧
    MemRefines
      (st8 mem (UInt64.ofBitVec p).toUSize (UInt64.ofNat (toBits t v).toNat) h hsz)
      (storeMem m t p v) := by
  obtain ⟨hfit, hmsz, href'⟩ :=
    stKSpec_of_storeMem (k := 8) (v := v) href hsz (by decide) htk htsize hok
  have hoff := off_u64_toUSize_toNat (p := p) hsz (p_lt_of_add_le (by decide) hfit)
  rw [st8_eq_spec]
  dsimp only [st8Spec]
  rw [hoff]
  exact ⟨hmsz, href'⟩

end LeanQbe.T.FastInterp
