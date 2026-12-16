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
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs1
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Curve25519.Curve25519`

Reusable byte-readability, `Ivec3Mem`, stack-allocation, `bsslCryptoBaseEnv` call-wrapper,
streaming `Sha512AccInv`, and RFC 8032 Ed25519 math lemmas (`<= std3`, zero `public section`,
`framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha512.Ctx
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Separation-Logic, `BytesReadable`, & `MemBytesReadable` Helpers -/

public theorem sep_exists_split {A B : Mem 64 → Prop} {m_out : Mem 64} (h : (A ⋆ B) m_out) :
    ∃ m', (Eq m' ⋆ B) m_out ∧ A m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩

public theorem sep_subst_eq_l {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ A) m1) (h2 : B m0) : (B ⋆ A) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml ▸ h2, hmr⟩

public theorem bytes_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (bytes p bs ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => hl ▸ bytes_to_region h) hm

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := bytes_to_region_sep hl hm

public theorem memBytesReadable_of_sep {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (Eq (bs.At p) ⋆ R) m) : MemBytesReadable m p bs := ⟨R, h⟩

public theorem memBytesReadable_lift {p : BitVec 64} {bs : List UInt8} {A : Mem 64 → Prop}
    {m0 m1 : Mem 64} (hm : (Eq m0 ⋆ A) m1) (hb : MemBytesReadable m0 p bs) :
    MemBytesReadable m1 p bs := by
  obtain ⟨Rb, hRb⟩ := hb; exact ⟨Rb ⋆ A, by have h := sep_subst_eq_l hm hRb; fperm h⟩

public theorem memBytesReadable_slice {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : MemBytesReadable m p bs) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    MemBytesReadable m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  obtain ⟨R, hm⟩ := h
  have h1 : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have ha := List.take_append_drop off bs; have hb := List.take_append_drop len (bs.drop off)
    rw [List.drop_drop] at hb; rw [List.append_assoc, hb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hm
  exact ⟨Eq ((bs.take off).At p) ⋆
    Eq ((bs.drop (off + len)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 len)) ⋆ R,
    by fperm hm⟩

public theorem bytesReadable_slice {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h : BytesReadable ro m p bs) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl (memBytesReadable_slice hram hle hfit)
  · exact Or.inr ⟨hdisj, memBytesReadable_slice hro hle hfit⟩

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hb : BytesReadable ro m p bs) {i : Nat} (hi : i < bs.length)
    (hfit : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  rcases hb with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Base.load_byte_off_ro ro p bs bs.length i R m rfl hi hfit hm
  · exact Base.load_byte_off_ro_mem ro p bs bs.length i R_ro m hdisj rfl hi hfit hro

public theorem load_byte_of_memBytesReadable {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hb : MemBytesReadable m p bs) {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have hs := memBytesReadable_slice hb (off := i) (len := 1) (by omega) hfit
  rw [show (bs.drop i).take 1 = [bs[i]'hi] by rw [List.drop_eq_getElem_cons hi]; rfl] at hs
  obtain ⟨R, hm⟩ := hs
  have hld := Mem.loadInt_sep [bs[i]'hi] (p + BitVec.ofNat 64 i) 1 R m hm rfl (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, i8, hld, Option.bind_some, ofBits]; congr 1
  rw [show Int.ofBytes [bs[i]'hi] = ((bs[i]'hi).toNat : Int) by simp [Int.ofBytes]]
  apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]

public theorem load_cell64_of_sep {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : loadVal m i64 p = some v := by
  rw [cell64_eq_cell] at hm; exact loadVal_cell (t := i64) (by decide) hm

public theorem array64_to_region_sep {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 p ws ⋆ R) m) (hl : 8 * ws.length = n)
    (hfit : n ≤ 2 ^ 64) : (region p n ⋆ R) m := by
  subst hl; exact sep_mono (fun _ h => array64_to_region hfit h) hm

public theorem bytes_nil_eq_emp (p : BitVec 64) : bytes p [] = emp := by
  unfold bytes; rw [← eq_nil_At]

public theorem bytes_split_sep {p : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k) ⋆ R) m := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have hsp : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  unfold bytes at hm ⊢
  rw [hsp, Mem.At_append_sep _ _ p (by simp [List.length_take, List.length_drop]; omega), hlen]
    at hm
  fperm hm

public theorem bytes_append_sep {p : BitVec 64} {a b : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : a.length + b.length ≤ 2 ^ 64)
    (hm : (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b ⋆ R) m) :
    (bytes p (a ++ b) ⋆ R) m := by
  unfold bytes at hm ⊢; rw [Mem.At_append_sep a b p hfit]; fperm hm

public theorem region_split_sep {p : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a + b ≤ 2 ^ 64) (hm : (region p (a + b) ⋆ R) m) :
    (region p a ⋆ region (p + BitVec.ofNat 64 a) b ⋆ R) m := by
  rw [region_split hfit] at hm; fperm hm

public theorem sep_eq_memBytesReadable_split {p : BitVec 64} {bs : List UInt8}
    {A : Mem 64 → Prop} {m0 m : Mem 64} (hm : (A ⋆ Eq m0) m) (hb : MemBytesReadable m0 p bs) :
    ∃ m_rb : Mem 64, (bytes p bs ⋆ A ⋆ Eq m_rb) m ∧
      ∀ (A' : Mem 64 → Prop) (m' : Mem 64), (bytes p bs ⋆ A' ⋆ Eq m_rb) m' → (A' ⋆ Eq m0) m' := by
  obtain ⟨Rb, hRb⟩ := hb; obtain ⟨ml, mr, hu, hd, hml, _⟩ := sep_iff.mp hRb
  have hm0 : (bytes p bs ⋆ Eq mr) m0 := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
  have hsplit : (A ⋆ (bytes p bs ⋆ Eq mr)) m := by
    have h2 := sep_subst_eq_l (by fperm hm : (Eq m0 ⋆ A) m) hm0; fperm h2
  refine ⟨mr, by fperm hsplit, fun A' m' h' => ?_⟩
  obtain ⟨mA, mB, hu1, hd1, hA, hB⟩ := sep_iff.mp (by fperm h' : (A' ⋆ (bytes p bs ⋆ Eq mr)) m')
  obtain ⟨ml', mr', hu2, _, hml', hmr'⟩ := sep_iff.mp hB
  have hBeq : mB = m0 := by rw [← hu2, ← (hml' : bs.At p = ml'), ← (hmr' : mr = mr'), hml, hu]
  exact sep_iff.mpr ⟨mA, mB, hu1, hd1, hA, hBeq.symm⟩

/-! ## 2. `Ivec3Mem` & Byte/Region Store Helpers -/

public theorem region_to_cell64_pair {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ d l : BitVec 64, (cell64 p d ⋆ cell64 (p + 8#64) l ⋆ R) m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)] at hm
  obtain ⟨d, hd⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hm : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  have hd' : (cell64 p d ⋆ (region (p + 8#64) 8 ⋆ R)) m := by simpa only [← cell64_eq_cell] using hd
  obtain ⟨l, hl⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hd' : (region (p + 8#64) 8 ⋆ (cell64 p d ⋆ R)) m))
  have hl' : (cell64 (p + 8#64) l ⋆ (cell64 p d ⋆ R)) m := by simpa only [← cell64_eq_cell] using hl
  exact ⟨d, l, by fperm hl'⟩

public theorem cell64_pair_to_region {p d l : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p d ⋆ cell64 (p + 8#64) l ⋆ R) m) : (region p 16 ⋆ R) m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := p) (by decide)]
  have h1 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm hm : (cell64 p d ⋆ (cell64 (p + 8#64) l ⋆ R)) m)
  have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1 : (cell64 (p + 8#64) l ⋆ (region p 8 ⋆ R)) m)
  fperm h2

public theorem region_to_ivec3Mem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    ∃ d0 l0 d1 l1 d2 l2 : BitVec 64, (Ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ R) m := by
  rw [show (48 : Nat) = 16 + 32 from rfl, region_split (a := p) (by decide),
    show (32 : Nat) = 16 + 16 from rfl, region_split (a := p + 16#64) (by decide),
    show p + 16#64 + 16#64 = p + 32#64 from by bv_omega] at hm
  obtain ⟨d0, l0, h0⟩ := region_to_cell64_pair (p := p) (by fperm hm)
  obtain ⟨d1, l1, h1⟩ := region_to_cell64_pair (p := p + 16#64) (by fperm h0)
  obtain ⟨d2, l2, h2⟩ := region_to_cell64_pair (p := p + 32#64) (by fperm h1)
  have ha1 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have ha2 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
  rw [ha1, ha2] at h2
  exact ⟨d0, l0, d1, l1, d2, l2, by unfold Ivec3Mem; fperm h2⟩

public theorem ivec3Mem_to_region {p d0 l0 d1 l1 d2 l2 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ R) m) : (region p 48 ⋆ R) m := by
  rw [show (48 : Nat) = 16 + 32 from rfl, region_split (a := p) (by decide),
    show (32 : Nat) = 16 + 16 from rfl, region_split (a := p + 16#64) (by decide),
    show p + 16#64 + 16#64 = p + 32#64 from by bv_omega]
  have ha1 : p + 24#64 = p + 16#64 + 8#64 := by bv_omega
  have ha2 : p + 40#64 = p + 32#64 + 8#64 := by bv_omega
  unfold Ivec3Mem at hm; rw [ha1, ha2] at hm
  have h1 := cell64_pair_to_region (p := p) (d := d0) (l := l0) (by fperm hm)
  have h2 := cell64_pair_to_region (p := p + 16#64) (d := d1) (l := l1) (by fperm h1)
  have h3 := cell64_pair_to_region (p := p + 32#64) (d := d2) (l := l2) (by fperm h2)
  fperm h3

public theorem load_ivec3_fields {p d0 l0 d1 l1 d2 l2 : BitVec 64} {A : Mem 64 → Prop}
    {m0 m : Mem 64} (hm : (A ⋆ Eq m0) m)
    (hv : ∃ Rv, (Ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ Rv) m0) :
    loadVal m i64 p = some d0 ∧ loadVal m i64 (p + 8#64) = some l0 ∧
    loadVal m i64 (p + 16#64) = some d1 ∧ loadVal m i64 (p + 16#64 + 8#64) = some l1 ∧
    loadVal m i64 (p + 32#64) = some d2 ∧ loadVal m i64 (p + 32#64 + 8#64) = some l2 := by
  obtain ⟨Rv, hRv⟩ := hv
  have h1 : ((Ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ Rv) ⋆ A) m := sep_subst_eq_l (by fperm hm) hRv
  have ha1 : p + 24#64 = p + 16#64 + 8#64 := by bv_omega
  have ha2 : p + 40#64 = p + 32#64 + 8#64 := by bv_omega
  unfold Ivec3Mem at h1; rw [ha1, ha2] at h1
  exact ⟨load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1),
    load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1),
    load_cell64_of_sep (by fperm h1), load_cell64_of_sep (by fperm h1)⟩

public theorem store_region_off {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) {p : BitVec 64} {n off : Nat}
    (hfit : off + b ≤ n) (hn : n ≤ 2 ^ 64) (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    storeOk m t (p + BitVec.ofNat 64 off) ∧
      (region p n ⋆ R) (storeMem m t (p + BitVec.ofNat 64 off) (ht ▸ v)) := by
  subst ht; subst hb
  obtain ⟨bs, hlen, hbm⟩ := sep_region_to_bytes (a := p) (n := n) (R := R) hm
  let nb := (Ty.bits w).bytes
  have h1 : bs = bs.take off ++ (bs.drop off).take nb ++ bs.drop (off + nb) := by
    have ha := List.take_append_drop off bs; have hbb := List.take_append_drop nb (bs.drop off)
    rw [List.drop_drop] at hbb; rw [List.append_assoc, hbb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take nb).length = nb := by rw [List.length_take, List.length_drop]; omega
  unfold bytes at hbm
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hbm
  have hm1 : (bytes (p + BitVec.ofNat 64 off) ((bs.drop off).take nb) ⋆
      (bytes p (bs.take off) ⋆ bytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 nb)
        (bs.drop (off + nb)) ⋆ R)) m := by unfold bytes; fperm hbm
  have hld := Mem.loadInt_sep _ (p + BitVec.ofNat 64 off) nb _ m hm1 l2 (by omega)
  have hst := Mem.storeInt_sep (p + BitVec.ofNat 64 off) nb _ _ m ⟨hm1, l2⟩ v.toInt
  refine ⟨⟨_, hld⟩, bytes_to_region_sep (bs := bs.take off ++ Int.toBytes nb v.toInt ++
      bs.drop (off + nb)) (by simp [l1, Int.toBytes_length]; omega) ?_⟩
  unfold bytes
  rw [List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, Int.toBytes_length]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length)
      (by simp [Int.toBytes_length]; omega), l1, Int.toBytes_length]
  dsimp only [storeMem, toBits]; rw [show (v.setWidth (8 * nb)).toInt = v.toInt by
    rw [hb8, BitVec.setWidth_eq]]
  unfold bytes at hst; fperm hst

public theorem store_byte_in_bytes {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (i : Nat) (v : BitVec 8) (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 i) ∧
      (bytes p (bs.set i (UInt8.ofBitVec v)) ⋆ R) (storeMem m i8 (p + BitVec.ofNat 64 i) v) := by
  have hsp : bs = bs.take i ++ [bs[i]'hi] ++ bs.drop (i + 1) := by
    have h1 := List.take_append_drop i bs; rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.symm.trans (by simp)
  have hsp2 : bs.set i (UInt8.ofBitVec v) = bs.take i ++ [UInt8.ofBitVec v] ++ bs.drop (i + 1) := by
    have h1 := List.set_eq_take_append_cons_drop (l := bs) (i := i) (a := UInt8.ofBitVec v)
    rw [ite_eq_left hi] at h1; simpa [List.append_assoc] using h1
  have l1 : (bs.take i).length = i := List.length_take_of_le (by omega)
  unfold bytes at hm
  rw [hsp, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take i).length) (by simp; omega), l1] at hm
  have hm1 : (bytes (p + BitVec.ofNat 64 i) [bs[i]'hi] ⋆
      (bytes p (bs.take i) ⋆ bytes (p + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆ R)) m := by
    unfold bytes; fperm hm
  have hld := Mem.loadInt_sep [bs[i]'hi] (p + BitVec.ofNat 64 i) 1 _ m hm1 rfl (by decide)
  have hst := Mem.storeInt_sep (p + BitVec.ofNat 64 i) 1 [bs[i]'hi] _ m ⟨hm1, rfl⟩ v.toInt
  have htb : Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
    have hv := BitVec.ofInt_ofBytes_toBytes 8 1 rfl v
    have hl1 : (Int.toBytes 1 v.toInt).length = 1 := Int.toBytes_length 1 v.toInt
    rcases hcons : Int.toBytes 1 v.toInt with _ | ⟨x, _ | _⟩ <;> try (simp [hcons] at hl1; done)
    rw [hcons, show Int.ofBytes [x] = (x.toNat : Int) by simp [Int.ofBytes]] at hv
    have hx : x = UInt8.ofBitVec v := by
      apply UInt8.eq_of_toBitVec_eq; rw [← hv]
      apply BitVec.eq_of_toNat_eq; simp [UInt8.toNat_toBitVec]
    simp [hx]
  refine ⟨⟨_, hld⟩, ?_⟩
  unfold bytes; rw [hsp2, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take i).length) (by simp; omega), l1]
  dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i8]
  rw [BitVec.setWidth_eq, ← htb]; unfold bytes at hst; fperm hst

/-! ## 3. `wp` & `wpRoInd` Control, StackAlloc, & Callee-Call Combinators -/

public theorem wpRoInd_call_has {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {S : Spec as bs} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} (hHas : Γ.Has f S) (P : Post bs)
    (hPre : S (vals args) m P X) (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m :=
  ⟨P, X, hHas _ _ _ _ hPre, hk, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_loop_pure {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {α : Type}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ J : Cont ts, (∀ a, Inv a → J (proj a) m) → wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) a, Inv a → (∀ a', μ a' < μ a → Inv a' → J (proj a') m) →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj a)) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ k a, μ a = k → Inv a → J (proj a) m := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a hk hi
      exact hc1 (proj a) m (hbody J a hi fun a' hlt hi' => ih (μ a') (hk ▸ hlt) a' rfl hi')
  exact hentry J fun a hi => hRec (μ a) a rfl hi

public theorem wp_call_has {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    (hHas : Γ.Has f S) (P : Post bs) (hPre : S (vals args) m P X)
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f args k) m :=
  ⟨P, X, hHas _ _ _ _ hPre, hk, fun _ _ _ _ hx => hx⟩

public theorem wp_sa_region {Γ : Env} {rs ts : List Ty} {size align : Nat}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (m_all : Mem 64), (region p size ⋆ H) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p size) m_out →
          (∀ m', H' m' → wp Γ Q X (k res) m') → done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out) (body p done) m_all) :
    wp Γ Q X (.stackalloc size align body k) m := by
  refine ⟨hok, fun p bs _ hlen m_all hmall done hdone => ?_⟩
  exact hbody p m_all
    (bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; fperm h)) done
    fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

@[expose] public def zeroU64From {rs : List Ty} (p : Val i64) (off : Nat) :
    Nat → Expr Val Cont rs → Expr Val Cont rs
  | 0, k => k
  | n + 1, k =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (zeroU64From p (off + 8) n k)

private theorem wp_zero_u64_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) (Arg.imm 0#64) (Arg.var p) k) m := by
  have hst := store_region_off (t := i64) rfl rfl rfl (off := 0) (by omega) hn 0#64 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; exact ⟨hst.1, hk _ hst.2⟩

private theorem wp_zero_u64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {off : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.imm off, ()) } fun q =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  have hst := store_region_off (t := i64) rfl rfl rfl (off := off.toNat) hfit hn 0#64 hm
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hst; exact ⟨hst.1, hk _ hst.2⟩

private theorem wp_zeroU64From {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64}, (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (zeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm
  | off, cnt + 1, _, hm, hfit, hsz, hk =>
    wp_zero_u64_off hm (by simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega) hsz fun _ h1 =>
      wp_zeroU64From h1 (by omega) hsz hk

private theorem wp_sa_zeroU64 {Γ : Env} {rs ts : List Ty} {sz al cnt : Nat}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk sz al) (hfit : 8 + 8 * cnt ≤ sz) (hsz : sz ≤ 2 ^ 64)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1) :
    wp Γ Q X (.stackalloc sz al (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_region hm hok fun p _ h0 d hd =>
    wp_zero_u64_0 h0 (by omega) hsz fun _ h1 =>
      wp_zeroU64From h1 (by omega) hsz fun _ h2 => hb p _ h2 d hd

public theorem wp_sa_z1 {Γ : Env} {rs ts : List Ty} (sz cnt : Nat)
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wp Γ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_zeroU64 hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ hfit (by omega) hb

public theorem wp_sa_z8 {Γ : Env} {rs ts : List Ty} (sz cnt : Nat)
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wp Γ Q X (k res) m') → d res m_out) →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wp Γ Q X (.stackalloc sz 8 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (zeroU64From p 8 cnt (b p d))) k) m :=
  wp_sa_zeroU64 hm ⟨by decide, ⟨2, rfl⟩, hsz⟩ hfit (by omega) hb

public theorem wp_zero_u8_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (h1 : 1 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (Arg.imm 0#8) (Arg.var p) k) m := by
  have hst := store_region_off (t := i8) rfl rfl rfl (off := 0) (by omega) hn 0#8 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst; exact ⟨hst.1, hk _ hst.2⟩

public theorem wp_zero_bytes_loop_reg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hn : n < 2 ^ 64) (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => Blocks.cons (fun p_1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var p_1.fst, Arg.imm (BitVec.ofNat 64 n), ()) } fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.var p_1.fst, ()) } fun p_a =>
           Expr.store (t := i8) (Arg.imm 0#8) (Arg.var p_a.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1.fst, Arg.imm 1#64, ()) } fun p_i =>
              Expr.jump Js.fst (Arg.var p_i.fst, ())))
          cont) Blocks.nil)
      (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ()))) m := by
  refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ())) (μ := fun i => n - i)
    (Inv := fun i => i ≤ n) (MemPred := fun _ => region p n) (R := R)
    (hentry := fun J hJ => by dsimp only [wp, vals, Arg.val]; exact hJ 0 m (Nat.zero_le n) hm)
    (hbody := fun J i ml hi hml ih => by
      dsimp only [Blocks.get, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      constructor
      · intro hlt
        have hilt : i < n := by
          change (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 n) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt hn, decide_eq_true_eq] at hlt; exact hlt
        obtain ⟨hst, hm'⟩ := store_region_off (t := i8) (b := 1) rfl rfl rfl (off := i)
          (by omega) (by omega) 0#8 hml
        refine ⟨hst, ?_⟩
        have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hgoal := ih (i + 1) _ (by omega) (by omega) hm'
        dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i8, i64]
        rw [← hadd] at hgoal; simpa [i8, i64] using hgoal
      · intro _; exact hk ml hml)

public theorem wp_jnz_ne0_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wp_jnz_ne1_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var 1#64, Arg.imm 1#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd hf (by decide), fun _ => he⟩

public theorem wp_jnz_eq0_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var 1#32, Arg.imm 0#32, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i32]
  exact ⟨fun hf => absurd hf (by decide), fun _ => he⟩

public theorem wp_jnz_eq0_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs} (hne : v ≠ 0#64) (he : wp Γ Q X e m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun hf => absurd (beq_iff_eq.mp hf) hne, fun _ => he⟩

public theorem wp_jnz_eq0_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var 0#64, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd hf (by decide)⟩

public theorem wp_jnz_ugt0_pos {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs} (hne : v ≠ 0#64) (ht : wp Γ Q X t m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var v, Arg.imm 0#64, ()) } fun p =>
              .jnz (Arg.var p.fst) t e) m := by
  have hgt : (0#64 : BitVec 64).ult v = true := by
    simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
    exact Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
  exact ⟨fun _ => ht, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩

public theorem wp_store_cell64_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p v : BitVec 64) {p' old : BitVec 64} {vArg : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hp : p' = p) (hv : vArg.val = v)
    (hm : (cell64 p old ⋆ R) m) (hk : ∀ m', (cell64 p v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) vArg (Arg.var p') k) m := by
  subst p'; subst hv; obtain ⟨hst, hm'⟩ := store_cell64 vArg.val hm; exact ⟨hst, hk _ hm'⟩

public theorem wp_let_sext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w1 w2 : Nat} {v : BitVec w1} {v' : BitVec w2} {k : Tup Val [Ty.bits w2] → Expr Val Cont rs}
    (hv : BitVec.signExtend w2 v = v') (hk : wp Γ Q X (k (v', ())) m) :
    wp Γ Q X (.let_ { sig := [Ty.bits w1], code := OpCode.sext w1 w2, args := (Arg.imm v, ()) } k)
      m := by
  dsimp only [wp, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1]; rwa [hv]

public theorem wp_let_mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {v' : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hv : a.val * b.val = v') (hk : wp Γ Q X (k (v', ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) } k) m := by
  dsimp only [wp, op2, Op.wp, OpCode.wp, vals, lift2, i64]; rwa [hv]

public theorem wp_let_add_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p z : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hz : z = 0#64) (hk : wp Γ Q X (k (p, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.var z, ()) } k) m := by
  subst hz; dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]; rwa [BitVec.add_zero]

public theorem wp_let_add_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (p + off, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.var off, ()) } k) m := hk

public theorem wp_let_add_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (p + off, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p, Arg.imm off, ()) } k) m := hk

public theorem wp_let_eval {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun vs => wp Γ Q X (k vs) m)) : wp Γ Q X (.let_ op k) m := h

public theorem wp_abs_qx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ (Q' : Post rs) (X' : XPost), Q' = Q → X' = X → wp Γ Q' X' e m) :
    wp Γ Q X e m := h Q X rfl rfl

public theorem bv_se31 : BitVec.signExtend 64 (31 : BitVec 32) = 31#64 := by decide
public theorem bv_se32 : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
public theorem bv_m0_8 : (0#64 : BitVec 64) * 8#64 = 0#64 := by decide
public theorem bv_m0_16 : (0#64 : BitVec 64) * 16#64 = 0#64 := by decide
public theorem bv_m1_16 : (1#64 : BitVec 64) * 16#64 = 16#64 := by decide
public theorem bv_m2_16 : (2#64 : BitVec 64) * 16#64 = 32#64 := by decide

public theorem wp_sext0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_zero hk
public theorem wp_sext1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (1#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_one hk
public theorem wp_sext2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (2#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2#32, ()) } k) m :=
  wp_let_sext Base.bv64_signExtend_two hk
public theorem wp_sext31 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (31#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 31#32, ()) } k) m := wp_let_sext bv_se31 hk
public theorem wp_sext32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (32#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := OpCode.sext 32 64,
                      args := (Arg.imm 32#32, ()) } k) m := wp_let_sext bv_se32 hk
public theorem wp_mul_0_8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 0#64, Arg.imm 8#64, ()) } k) m := wp_let_mul bv_m0_8 hk
public theorem wp_mul_0_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 0#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m0_16 hk
public theorem wp_mul_1_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (16#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 1#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m1_16 hk
public theorem wp_mul_2_16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (32#64, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var 2#64, Arg.imm 16#64, ()) } k) m := wp_let_mul bv_m2_16 hk

@[expose] public def ivecLenExpr {rs : List Ty} (p : Val i64) (idx : BitVec 32)
    (lArg : Arg Val i64) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun s1 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var s1.fst, Arg.imm 16#64, ()) } fun m1 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p, Arg.var m1.fst, ()) } fun a1 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var a1.fst, Arg.imm 8#64, ()) } fun a2 =>
  .store (t := i64) lArg (Arg.var a2.fst) k

@[expose] public def ivecSlotExpr {rs : List Ty} (p : Val i64) (idx : BitVec 32)
    (dArg lArg : Arg Val i64) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm idx, ()) } fun s0 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var s0.fst, Arg.imm 16#64, ()) } fun m0 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p, Arg.var m0.fst, ()) } fun a0 =>
  .store (t := i64) dArg (Arg.var a0.fst) (ivecLenExpr p idx lArg k)

public theorem wp_ivec_len {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p off : BitVec 64) {idx : BitVec 32} {l : BitVec 64} {lArg : Arg Val i64}
    {old : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : p + BitVec.signExtend 64 idx * 16#64 = off) (hl : lArg.val = l)
    (hm : (cell64 (off + 8#64) old ⋆ R) m)
    (hk : ∀ m', (cell64 (off + 8#64) l ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecLenExpr p idx lArg k) m := by
  dsimp only [ivecLenExpr, wp, op1, op2, Op.wp, OpCode.wp, vals, lift1, lift2, i32]
  change storeOk m i64 (p + BitVec.signExtend 64 idx * 16#64 + 8#64) ∧
    wp Γ Q X k (storeMem m i64 (p + BitVec.signExtend 64 idx * 16#64 + 8#64) lArg.val)
  rw [hoff]; subst hl; obtain ⟨h1, hm1⟩ := store_cell64 lArg.val hm; exact ⟨h1, hk _ hm1⟩

public theorem wp_ivec_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p off : BitVec 64) {idx : BitVec 32} {d l : BitVec 64} {dArg lArg : Arg Val i64}
    {o0 o1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hoff : p + BitVec.signExtend 64 idx * 16#64 = off)
    (hd : dArg.val = d) (hl : lArg.val = l)
    (hm : (cell64 off o0 ⋆ cell64 (off + 8#64) o1 ⋆ R) m)
    (hk : ∀ m', (cell64 off d ⋆ cell64 (off + 8#64) l ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecSlotExpr p idx dArg lArg k) m := by
  dsimp only [ivecSlotExpr, wp, op1, op2, Op.wp, OpCode.wp, vals, lift1, lift2, i32]
  change storeOk m i64 (p + BitVec.signExtend 64 idx * 16#64) ∧
    wp Γ Q X (ivecLenExpr p idx lArg k)
      (storeMem m i64 (p + BitVec.signExtend 64 idx * 16#64) dArg.val)
  rw [hoff]; subst hd; subst hl
  obtain ⟨h1, hm1⟩ := store_cell64 dArg.val (by fperm hm : (cell64 off o0 ⋆ _) m)
  exact ⟨h1, wp_ivec_len p off hoff rfl (by fperm hm1) fun _ hm2 => hk _ (by fperm hm2)⟩

public theorem wp_fill_ivec3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p d0 l0 d1 l1 d2 l2 : BitVec 64) {d0A l0A d1A l1A d2A l2A : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hd0 : d0A.val = d0) (hl0 : l0A.val = l0) (hd1 : d1A.val = d1) (hl1 : l1A.val = l1)
    (hd2 : d2A.val = d2) (hl2 : l2A.val = l2) (hm : (region p 48 ⋆ R) m)
    (hk : ∀ m', (Ivec3Mem p d0 l0 d1 l1 d2 l2 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (ivecSlotExpr p 0#32 d0A l0A (ivecSlotExpr p 1#32 d1A l1A
      (ivecSlotExpr p 2#32 d2A l2A k))) m := by
  obtain ⟨_, _, _, _, _, _, hIv0⟩ := region_to_ivec3Mem hm
  have ha1 : p + 24#64 = p + 16#64 + 8#64 := by bv_omega
  have ha2 : p + 40#64 = p + 32#64 + 8#64 := by bv_omega
  unfold Ivec3Mem at hIv0; rw [ha1, ha2] at hIv0
  refine wp_ivec_slot p p (by simp [Base.bv64_signExtend_zero]) hd0 hl0 (by fperm hIv0)
    fun _ h1 => ?_
  refine wp_ivec_slot p (p + 16#64) (by simp [Base.bv64_signExtend_one]) hd1 hl1
    (by fperm h1) fun _ h2 => ?_
  refine wp_ivec_slot p (p + 32#64)
    (by rw [show (2#32 : BitVec 32) = (2 : BitVec 32) from rfl, Base.bv64_signExtend_two, bv_m2_16])
    hd2 hl2 (by fperm h2) fun _ h3 =>
      hk _ (by unfold Ivec3Mem; rw [ha1, ha2]; fperm h3)

/-! ## 4. Callee-Call Wrappers Against Canonical `Spec.Crypto.Mem` & `Ed25519` -/

public theorem wp_call_memzero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p : BitVec 64) {p' : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hp : p' = p) (hn : n < 2 ^ 64)
    (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (bytes p (List.replicate n 0) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
      (Arg.var p', Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  subst p'
  refine wp_call_has hZero (fun () m' => (bytes p (List.replicate n 0) ⋆ R) m') ?_
    fun () m' hm' => hk m' hm'
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact ⟨R, hm, fun _ h => h⟩

public theorem wp_memzero_0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (p : BitVec 64) {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hn : n < 2 ^ 64)
    (hm : (region p n ⋆ R) m) (hk : ∀ m', (region p n ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun q1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var q1.fst, ()) } fun q2 =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
         (Arg.var q2.fst, Arg.imm (BitVec.ofNat 64 n), ()) k) m :=
  wp_sext0 (wp_let_add_0 rfl (wp_call_memzero p hZero rfl hn hm fun m' hm' =>
    hk m' (bytes_to_region_sep (@List.length_replicate UInt8 n 0) hm')))

public theorem wp_call_memcpy_disj {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} (dst src : BitVec 64) {dst' src' : BitVec 64} {bs : List UInt8} {n : Nat}
    {R R_src : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) (hd : dst' = dst) (hs : src' = src)
    (hl : bs.length = n) (hn : n < 2 ^ 64) (hm : (region dst n ⋆ R) m)
    (hsrc : ∀ mr, R mr → (bytes src bs ⋆ R_src) mr)
    (hk : ∀ m', (bytes dst bs ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
      (Arg.var dst', Arg.var src', Arg.imm (BitVec.ofNat 64 n), ()) k) m := by
  subst dst'; subst src'
  refine wp_call_has hCpy (fun () m' => (bytes dst bs ⋆ R) m') ?_ fun () m' hm' => hk m' hm'
  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact Or.inr (Or.inr ⟨bs, R, hl, hm, Or.inl fun mr hmr => ⟨R_src, hsrc mr hmr⟩, fun _ h => h⟩)

public theorem wp_call_ct_memeq {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a b : BitVec 64) {a' b' : BitVec 64} {xs ys : List UInt8} {n : Nat} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) (ha : a' = a) (hb : b' = b)
    (hx : xs.length = n) (hy : ys.length = n) (hn : n < 2 ^ 64)
    (hmx : MemBytesReadable m a xs) (hmy : MemBytesReadable m b ys)
    (hk : wp Γ Q X (k (if xs = ys then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
      (Arg.var a', Arg.var b', Arg.var (BitVec.ofNat 64 n), ()) k) m := by
  subst a'; subst b'
  refine wp_call_has hEq (fun r m' => r.1 = (if xs = ys then 1#64 else 0#64) ∧ m' = m) ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr hm'; exact hk
  dsimp only [bsslCtMemeqSpec, vals, Arg.val]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact ⟨xs, ys, hx, hy, Or.inl hmx, Or.inl hmy, rfl, rfl⟩

public theorem wp_call_bytes6_1in {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fname : Sym} {req0 reqOut : Nat}
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (p0 pout : BitVec 64) {p0' p1 pout' : BitVec 64} {in0Bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCal : Γ.Has fname (bytes6EnvSpec req0 reqOut none extraOk outFn))
    (hp0 : p0' = p0) (hpo : pout' = pout)
    (h0 : in0Bs.length = req0) (hb0 : req0 ≤ Native.maxNativeArenaBytes)
    (hbOut : reqOut ≤ Native.maxNativeArenaBytes) (hex : extraOk in0Bs [])
    (hm : (bytes p0 in0Bs ⋆ region pout reqOut ⋆ R) m)
    (hk : ∀ m', (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fname
      (Arg.var p0', Arg.imm (BitVec.ofNat 64 req0), Arg.var p1, Arg.imm 0#64,
       Arg.var pout', Arg.imm (BitVec.ofNat 64 reqOut), ()) k) m := by
  subst p0'; subst pout'
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hm)
  refine wp_call_has hCal (fun r m' => r.1 = 1#64 ∧
      (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ R) m') ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; exact hk m' hm'
  dsimp only [bytes6EnvSpec, vals, Arg.val]
  refine ⟨in0Bs, [], out0Bs, R, by omega, by decide, by omega, hex, ?_,
    by rw [h0], rfl, by rw [hoLen], ?_⟩
  · have h1 : (bytes p0 in0Bs ⋆ emp ⋆ bytes pout out0Bs ⋆ R) m := by rw [sep_emp]; fperm hm0
    rw [← bytes_nil_eq_emp p1] at h1; exact h1
  · intro rc outBs m' _ _ hiff h1 _ hm'
    have hrc : rc = 1#64 := hiff.mpr ⟨h0, hoLen, trivial⟩
    have hout : outBs = outFn in0Bs [] := h1 hrc; subst hrc hout
    have h2 : (bytes pout (outFn in0Bs []) ⋆ bytes p0 in0Bs ⋆ emp ⋆ R) m' := by
      rw [← bytes_nil_eq_emp p1]; exact hm'
    rw [sep_emp] at h2; exact ⟨rfl, h2⟩

public theorem wp_call_bytes6_2in {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fname : Sym} {req0 req1 reqOut : Nat}
    {extraOk : List UInt8 → List UInt8 → Prop} {outFn : List UInt8 → List UInt8 → List UInt8}
    (p0 p1 pout : BitVec 64) {p0' p1' pout' : BitVec 64} {in0Bs in1Bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCal : Γ.Has fname (bytes6EnvSpec req0 reqOut (some req1) extraOk outFn))
    (hp0 : p0' = p0) (hp1 : p1' = p1) (hpo : pout' = pout)
    (h0 : in0Bs.length = req0) (h1 : in1Bs.length = req1)
    (hb0 : req0 ≤ Native.maxNativeArenaBytes) (hb1 : req1 ≤ Native.maxNativeArenaBytes)
    (hbOut : reqOut ≤ Native.maxNativeArenaBytes) (hex : extraOk in0Bs in1Bs)
    (hm : (bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ region pout reqOut ⋆ R) m)
    (hk : ∀ m', (bytes pout (outFn in0Bs in1Bs) ⋆ bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fname
      (Arg.var p0', Arg.imm (BitVec.ofNat 64 req0), Arg.var p1', Arg.imm (BitVec.ofNat 64 req1),
       Arg.var pout', Arg.imm (BitVec.ofNat 64 reqOut), ()) k) m := by
  subst p0'; subst p1'; subst pout'
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hm)
  refine wp_call_has hCal (fun r m' => r.1 = 1#64 ∧
      (bytes pout (outFn in0Bs in1Bs) ⋆ bytes p0 in0Bs ⋆ bytes p1 in1Bs ⋆ R) m') ?_
    fun ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by subst hr; exact hk m' hm'
  dsimp only [bytes6EnvSpec, vals, Arg.val]
  refine ⟨in0Bs, in1Bs, out0Bs, R, by omega, by omega, by omega, hex,
    by unfold bytes at hm0; fperm hm0, by rw [h0], by rw [h1], by rw [hoLen], ?_⟩
  intro rc outBs m' _ _ hiff hok _ hm'
  have hrc : rc = 1#64 := hiff.mpr ⟨h0, hoLen, h1⟩
  have hout : outBs = outFn in0Bs in1Bs := hok hrc; subst hrc hout; exact ⟨rfl, hm'⟩

public theorem wp_call_ed_decode {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (pin pout : BitVec 64) {pin' p1 pout' : BitVec 64} {inBs : List UInt8}
    {A : Mem 64 → Prop} {m0 m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hDec : Γ.Has "ed25519_point_decode_bytes" ed25519PointDecodeBytesSpec)
    (hpi : pin' = pin) (hpo : pout' = pout)
    (h32 : inBs.length = 32) (hb : MemBytesReadable m0 pin inBs)
    (hm : ((region pout 128 ⋆ A) ⋆ Eq m0) m)
    (hkSome : ∀ P m', edPointDecode inBs = some P →
      ((bytes pout (extPointBytes P) ⋆ A) ⋆ Eq m0) m' → wp Γ Q X (k (1#64, ())) m')
    (hkNone : ∀ m', edPointDecode inBs = none →
      ((region pout 128 ⋆ A) ⋆ Eq m0) m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "ed25519_point_decode_bytes"
      (Arg.var pin', Arg.imm 32#64, Arg.var p1, Arg.imm 0#64, Arg.var pout', Arg.imm 128#64, ()) k)
      m := by
  subst pin'; subst pout'
  obtain ⟨m_rb, hsplit, hrejoin⟩ := sep_eq_memBytesReadable_split hm hb
  obtain ⟨out0Bs, hoLen, hm0⟩ := sep_region_to_bytes (by fperm hsplit)
  refine wp_call_has hDec (fun r m' =>
      match edPointDecode inBs with
      | some P => r.1 = 1#64 ∧ ((bytes pout (extPointBytes P) ⋆ A) ⋆ Eq m0) m'
      | none => r.1 = 0#64 ∧ ((region pout 128 ⋆ A) ⋆ Eq m0) m') ?_ ?_
  · dsimp only [ed25519PointDecodeBytesSpec, vals, Arg.val]
    refine ⟨inBs, [], out0Bs, A ⋆ Eq m_rb, by rw [h32]; decide, by decide, by rw [hoLen]; decide,
      ?_, by rw [h32], rfl, by rw [hoLen], ?_⟩
    · have h1 : (bytes pin inBs ⋆ emp ⋆ bytes pout out0Bs ⋆ (A ⋆ Eq m_rb)) m := by
        rw [sep_emp]; fperm hm0
      rw [← bytes_nil_eq_emp p1] at h1; exact h1
    · intro rc outBs m' _ _ hmatch _ hm'
      have h2 : (bytes pout outBs ⋆ bytes pin inBs ⋆ emp ⋆ (A ⋆ Eq m_rb)) m' := by
        rw [← bytes_nil_eq_emp p1]; exact hm'
      rw [sep_emp] at h2; have hres := hmatch ⟨h32, hoLen⟩
      cases hd : edPointDecode inBs with
      | none =>
        rw [hd] at hres; obtain ⟨rfl, rfl⟩ := hres
        have hreg := bytes_to_region_sep (extPointBytes_length edPointNeutral)
          (by fperm h2 : (bytes pout (extPointBytes edPointNeutral) ⋆
            (bytes pin inBs ⋆ (A ⋆ Eq m_rb))) m')
        exact ⟨rfl, hrejoin _ m' (by fperm hreg)⟩
      | some P =>
        rw [hd] at hres; obtain ⟨rfl, rfl⟩ := hres; exact ⟨rfl, hrejoin _ m' (by fperm h2)⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hpost
    cases hd : edPointDecode inBs with
    | none => rw [hd] at hpost; obtain ⟨rfl, hm'⟩ := hpost; exact hkNone m' hd hm'
    | some P => rw [hd] at hpost; obtain ⟨rfl, hm'⟩ := hpost; exact hkSome P m' hd hm'

/-! ## 5. Pure RFC 8032 Ed25519 & Streaming SHA-512 Math Lemmas -/

public theorem leBytesToNat_append (a b : List UInt8) :
    leBytesToNat (a ++ b) = leBytesToNat a + 2 ^ (8 * a.length) * leBytesToNat b := by
  induction a with
  | nil => simp [leBytesToNat]
  | cons x xs ih =>
    simp only [List.cons_append, leBytesToNat, List.length_cons, ih]
    rw [show 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm], Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

public theorem leBytesToNat_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    leBytesToNat (bs.take (i + 1)) =
      leBytesToNat (bs.take i) + 2 ^ (8 * i) * (bs[i]'hi).toNat := by
  rw [List.take_succ_eq_append_getElem hi, leBytesToNat_append,
    List.length_take_of_le (by omega), leBytesToNat, leBytesToNat, Nat.mul_zero, Nat.add_zero]

public theorem bv64_or_byte_shl (acc : Nat) (b : UInt8) (i : Nat)
    (hi : i < 8) (hacc : acc < 2 ^ (8 * i)) :
    (BitVec.ofNat 64 acc |||
      BitVec.setWidth 64 b.toBitVec <<< ((BitVec.ofNat 64 i * 8#64).toNat % 64)) =
      BitVec.ofNat 64 (acc + 2 ^ (8 * i) * b.toNat) := by
  apply BitVec.eq_of_toNat_eq; have hb : b.toNat < 256 := b.toBitVec.isLt
  have hsh : (BitVec.ofNat 64 i * 8#64).toNat % 64 = 8 * i := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), show (8 : Nat) % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  have hpow : 2 ^ (8 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : b.toNat * 2 ^ (8 * i) < 2 ^ 64 := by
    have := Nat.mul_le_mul (by omega : b.toNat ≤ 255) hpow
    have : 255 * 2 ^ 56 < 2 ^ 64 := by decide
    omega
  have hsum : acc + 2 ^ (8 * i) * b.toNat < 2 ^ 64 := by
    have h2 := Nat.mul_le_mul hpow (by omega : b.toNat + 1 ≤ 256)
    have : 2 ^ 56 * 256 = 2 ^ 64 := by decide
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hbw : (BitVec.setWidth 64 b.toBitVec).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hsh, hbw, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hprod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

public theorem leBytesToNat_32_limbs (s : List UInt8) (hl : s.length = 32) :
    leBytesToNat s = leBytesToNat (s.take 8) + 2 ^ 64 * leBytesToNat ((s.drop 8).take 8) +
      2 ^ 128 * leBytesToNat ((s.drop 16).take 8) +
      2 ^ 192 * leBytesToNat ((s.drop 24).take 8) := by
  have hs0 : s = s.take 8 ++ (s.drop 8).take 8 ++ (s.drop 16).take 8 ++ (s.drop 24).take 8 := by
    have h1 := List.take_append_drop 8 s; have h2 := List.take_append_drop 8 (s.drop 8)
    have h3 := List.take_append_drop 8 (s.drop 16)
    have h4 : (s.drop 24).take 8 = s.drop 24 := List.take_of_length_le (by simp [hl])
    rw [List.drop_drop] at h2 h3
    rw [h4, List.append_assoc, List.append_assoc, h3, ← List.append_assoc,
      List.append_assoc (s.take 8), h2, h1]
  have hres := congrArg leBytesToNat hs0
  rw [leBytesToNat_append, leBytesToNat_append, leBytesToNat_append] at hres
  simpa [List.length_append, hl] using hres

public theorem ed25519_lex4_lt_iff (s0 s1 s2 s3 : Nat)
    (h0 : s0 < 2 ^ 64) (h1 : s1 < 2 ^ 64) (h2 : s2 < 2 ^ 64) (h3 : s3 < 2 ^ 64) :
    (if s3 ≠ 0x1000000000000000 then s3 < 0x1000000000000000
     else if s2 ≠ 0 then s2 < 0
     else if s1 ≠ 0x14def9dea2f79cd6 then s1 < 0x14def9dea2f79cd6
     else s0 < 0x5812631a5cf5d3ed) ↔
    s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 < edL := by
  rw [show edL = 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 +
      2 ^ 128 * 0 + 2 ^ 192 * 0x1000000000000000 by decide]
  by_cases c3 : s3 ≠ 0x1000000000000000
  · rw [ite_eq_left c3]; constructor <;> intro h
    · have := Nat.mul_le_mul_left (2 ^ 192) (by omega : s3 + 1 ≤ 0x1000000000000000); omega
    · rcases Nat.lt_or_ge s3 0x1000000000000000 with hlt | hge
      · exact hlt
      · have := Nat.mul_le_mul_left (2 ^ 192) (by omega : 0x1000000000000000 + 1 ≤ s3)
        have : 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 < 2 ^ 192 := by decide
        omega
  · rw [ite_eq_right c3]
    have e3 : s3 = 0x1000000000000000 := by omega
    subst e3
    by_cases c2 : s2 ≠ 0
    · rw [ite_eq_left c2]; constructor <;> intro h
      · omega
      · have := Nat.mul_le_mul_left (2 ^ 128) (by omega : 1 ≤ s2)
        have : 0x5812631a5cf5d3ed + 2 ^ 64 * 0x14def9dea2f79cd6 < 2 ^ 128 := by decide
        omega
    · rw [ite_eq_right c2]
      have e2 : s2 = 0 := by omega
      subst e2
      by_cases c1 : s1 ≠ 0x14def9dea2f79cd6
      · rw [ite_eq_left c1]; constructor <;> intro h
        · have := Nat.mul_le_mul_left (2 ^ 64) (by omega : s1 + 1 ≤ 0x14def9dea2f79cd6); omega
        · rcases Nat.lt_or_ge s1 0x14def9dea2f79cd6 with hlt | hge
          · exact hlt
          · have := Nat.mul_le_mul_left (2 ^ 64) (by omega : 0x14def9dea2f79cd6 + 1 ≤ s1)
            have : (0x5812631a5cf5d3ed : Nat) < 2 ^ 64 := by decide
            omega
      · rw [ite_eq_right c1]; have e1 : s1 = 0x14def9dea2f79cd6 := by omega
        subst e1; omega

public theorem edPointAdd_bounds (P Q : ExtPoint) : pointBounds (edPointAdd P Q) := by
  have hp : 0 < p25519 := by decide
  exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

public theorem edPointDouble_bounds (P : ExtPoint) : pointBounds (edPointDouble P) := by
  have hp : 0 < p25519 := by decide
  exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

public theorem edScalarmult_bounds (k : Nat) (P : ExtPoint) : pointBounds (edScalarmult k P) := by
  suffices ∀ rem Q, pointBounds Q → pointBounds (edScalarmultAux rem k P Q) from
    this 256 edPointNeutral edPointNeutral_bounds
  intro rem; induction rem with
  | zero => exact fun _ h => h
  | succ _ ih => intro Q _; dsimp only [edScalarmultAux]; split
                 · exact ih _ (edPointAdd_bounds _ _)
                 · exact ih _ (edPointDouble_bounds _)

public theorem edPointDecode_bounds {bs : List UInt8} {P : ExtPoint}
    (h : edPointDecode bs = some P) : pointBounds P := by
  have hv := (edPointDecode_valid h).1.1; exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩

public theorem extPointBytes_decode_eq {P : ExtPoint} (hb : pointBounds P) :
    let bs := extPointBytes P
    (⟨leBytesToNat (bs.take 32), leBytesToNat ((bs.drop 32).take 32),
      leBytesToNat ((bs.drop 64).take 32),
      leBytesToNat ((bs.drop 96).take 32)⟩ : ExtPoint) = P := by
  have ⟨hx, hy, hz, ht⟩ := list_take_drop_pt hb (bs := extPointBytes P) rfl
  rcases P with ⟨X, Y, Z, T⟩; simp only [hx, hy, hz, ht]

public theorem edPointEncode_length (P : ExtPoint) : (edPointEncode P).length = 32 :=
  natToLEBytes_length 32 _

public theorem edScalarmultBaseSpec_length (s : List UInt8) :
    (edScalarmultBaseSpec s).length = 32 := edPointEncode_length _

public theorem edDerivePubkeySpec_length (h : List UInt8) :
    (edDerivePubkeySpec h).length = 32 := edPointEncode_length _

public theorem clampScalarBytes_length32 {bs : List UInt8} (hl : bs.length = 32) :
    (clampScalarBytes bs).length = 32 := by simp [clampScalarBytes, hl]

public theorem bv_u8_clamp0 (b : UInt8) :
    UInt8.ofBitVec ((BitVec.setWidth 32 b.toBitVec &&& 248#32).setWidth 8) = b &&& 0xf8 := by
  apply UInt8.eq_of_toBitVec_eq; ext i _; simp [UInt8.toBitVec_and]

public theorem bv_u8_clamp31 (b : UInt8) :
    UInt8.ofBitVec (((BitVec.setWidth 32 b.toBitVec &&& 127#32) ||| 64#32).setWidth 8) =
      (b &&& 0x7f) ||| 0x40 := by
  apply UInt8.eq_of_toBitVec_eq; ext i _; simp [UInt8.toBitVec_and, UInt8.toBitVec_or]

public theorem clampScalarBytes_eq_set (bs : List UInt8) (hl : bs.length = 32) :
    ((bs.set 0 ((bs[0]'(by omega)) &&& 0xf8)).set 31
      (((bs[31]'(by omega)) &&& 0x7f) ||| 0x40)) = clampScalarBytes bs := by
  apply List.ext_getElem
  · simp [clampScalarBytes, hl]
  · intro i hi1 _; have hi32 : i < 32 := by simp [hl] at hi1; exact hi1
    simp only [clampScalarBytes, List.take_of_length_le (by omega : bs.length ≤ 32), hl,
      List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < bs.length), Option.getD_some]
    by_cases h31 : i = 31
    · subst h31; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      by_cases h0 : i = 0
      · subst h0; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]; simp [h0, h31]

private theorem u8_and_f8_toNat (b : UInt8) : (b &&& 0xf8).toNat = b.toNat / 8 * 8 := by
  have hall : ∀ x : BitVec 8, (x &&& 0xf8#8).toNat = x.toNat / 8 * 8 := by decide
  exact hall b.toBitVec

private theorem u8_clamp31_toNat (b : UInt8) :
    ((b &&& 0x7f) ||| 0x40).toNat = (b.toNat % 128) ||| 64 := by
  have hall : ∀ x : BitVec 8, ((x &&& 0x7f#8) ||| 0x40#8).toNat = (x.toNat % 128) ||| 64 := by
    decide
  exact hall b.toBitVec

public theorem clampScalarBytes_eq_natToLEBytes_clamp {bs : List UInt8} (hl : bs.length = 32) :
    clampScalarBytes bs = natToLEBytes 32 (clampScalarNat (leBytesToNat bs)) := by
  have hlt : leBytesToNat bs < 2 ^ 256 := by have h := leBytesToNat_lt bs; simpa [hl] using h
  have hcl : (clampScalarBytes bs).length = 32 := clampScalarBytes_length32 hl
  suffices hval : leBytesToNat (clampScalarBytes bs) = clampScalarNat (leBytesToNat bs) by
    rw [← hval, ← hcl, natToLEBytes_leBytesToNat]
  let b0 := bs[0]'(by omega); let b31 := bs[31]'(by omega)
  let mid := (bs.drop 1).take 30
  have hmidL : mid.length = 30 := by simp [mid, hl]
  have hbsSplit : bs = [b0] ++ mid ++ [b31] := by
    apply List.ext_getElem
    · simp [hmidL, hl]
    · intro i hi1 hi2
      have hi32 : i < 32 := by omega
      rcases i with _ | j
      · simp [b0]
      · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases h30 : j < 30
        · rw [List.getElem_append_left (by omega)]
          simp [mid]
        · have hj30 : j = 30 := by omega
          subst hj30; rw [List.getElem_append_right (by omega)]; simp [b31, hmidL]
  have hclSplit : clampScalarBytes bs = [b0 &&& 0xf8] ++ mid ++ [(b31 &&& 0x7f) ||| 0x40] := by
    rw [← clampScalarBytes_eq_set bs hl]
    apply List.ext_getElem
    · simp [hmidL, hl]
    · intro i hi1 hi2
      have hi32 : i < 32 := by simp [hl] at hi1; exact hi1
      rcases i with _ | j
      · rw [List.getElem_set_ne (by omega), List.getElem_set_self]; simp [b0]
      · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
        by_cases h30 : j < 30
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_append_left (by omega)]
          simp [mid]
        · have hj30 : j = 30 := by omega
          subst hj30
          rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          simp [b31, hmidL]
  have hnatBs : leBytesToNat bs =
      b0.toNat + 256 * leBytesToNat mid + 2 ^ 248 * b31.toNat := by
    have h := congrArg leBytesToNat hbsSplit
    rw [leBytesToNat_append, leBytesToNat_append] at h
    simpa [leBytesToNat, hmidL] using h
  have hnatCl : leBytesToNat (clampScalarBytes bs) =
      (b0 &&& 0xf8).toNat + 256 * leBytesToNat mid + 2 ^ 248 * ((b31 &&& 0x7f) ||| 0x40).toNat := by
    rw [hclSplit, leBytesToNat_append, leBytesToNat_append]
    simp [leBytesToNat, hmidL]
  have hmidLt : leBytesToNat mid < 2 ^ 240 := by
    have h := leBytesToNat_lt mid; simpa [hmidL] using h
  have hb0Lt : b0.toNat < 256 := b0.toBitVec.isLt
  have hb31Lt : b31.toNat < 256 := b31.toBitVec.isLt
  rw [hnatCl, u8_and_f8_toNat, u8_clamp31_toNat]
  unfold clampScalarNat
  rw [Nat.mod_eq_of_lt hlt, hnatBs]
  have hdiv8 : (b0.toNat + 256 * leBytesToNat mid + 2 ^ 248 * b31.toNat) / 8 * 8 =
      b0.toNat / 8 * 8 + 256 * leBytesToNat mid + 2 ^ 248 * b31.toNat := by omega
  rw [hdiv8]
  have hlow : b0.toNat / 8 * 8 + 256 * leBytesToNat mid < 2 ^ 248 := by omega
  have hmod255 : (b0.toNat / 8 * 8 + 256 * leBytesToNat mid + 2 ^ 248 * b31.toNat) % 2 ^ 255 =
      b0.toNat / 8 * 8 + 256 * leBytesToNat mid + 2 ^ 248 * (b31.toNat % 128) := by
    have h1 : 2 ^ 255 = 2 ^ 248 * 128 := by decide
    have h2 := Nat.div_add_mod b31.toNat 128
    have h3 : b31.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    have h4 : b0.toNat / 8 * 8 + 256 * leBytesToNat mid + 2 ^ 248 * b31.toNat =
        (b0.toNat / 8 * 8 + 256 * leBytesToNat mid + 2 ^ 248 * (b31.toNat % 128)) +
          2 ^ 255 * (b31.toNat / 128) := by rw [h1]; omega
    rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [h1]; omega
  dsimp only; rw [hmod255]
  have hor_shift : ∀ (lo hi : Nat), lo < 2 ^ 248 → hi < 128 →
      (lo + 2 ^ 248 * hi) ||| 2 ^ 254 = lo + 2 ^ 248 * (hi ||| 64) := by
    intro lo hi hlo hhi
    apply Nat.eq_of_testBit_eq; intro k
    have hpow248 : 2 ^ 248 * hi = hi <<< 248 := by rw [Nat.mul_comm, Nat.shiftLeft_eq]
    have hpow248' : 2 ^ 248 * (hi ||| 64) = (hi ||| 64) <<< 248 := by
      rw [Nat.mul_comm, Nat.shiftLeft_eq]
    have h1 : lo + 2 ^ 248 * hi = hi <<< 248 ||| lo := by
      rw [hpow248, Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt hlo]
    have h2 : lo + 2 ^ 248 * (hi ||| 64) = (hi ||| 64) <<< 248 ||| lo := by
      rw [hpow248', Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt hlo]
    rw [h1, h2]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow]
    by_cases hk : k < 248
    · have hne : 254 ≠ k := by omega
      simp [show ¬ (248 ≤ k) by omega, hne]
    · have hge : 248 ≤ k := by omega
      simp only [hge, decide_true, Bool.true_and,
        show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow]
      by_cases h254 : k = 254
      · subst h254; simp
      · have hne6 : 6 ≠ k - 248 := by omega
        have hne254 : 254 ≠ k := by omega
        simp [hne6, hne254]
  exact (hor_shift _ _ hlow (Nat.mod_lt _ (by decide))).symm

/-- Streaming `SHA512_CTX` invariant matching `Sha512.Spec.sha512`. -/
public structure Sha512AccInv (c : Sha512CtxState) (acc : List UInt8) : Prop where
  h_eq : c.h = sha512Chain acc
  p_eq : c.p = sha512Tail acc
  num_eq : c.num.toNat = c.p.length
  md_eq : c.mdLen = 64
  tot_eq : c.totalBytes = acc.length
  tot_lt : acc.length < 2 ^ 96

public theorem sha512AccInv_init : Sha512AccInv Sha512CtxState.init512 [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

private theorem sha512Chain_tail_append (acc data : List UInt8) :
    sha512Chain (acc ++ data) =
      sha512CompressBlocks ((sha512Tail acc ++ data).length / 128)
        (sha512Chain acc) (sha512Tail acc ++ data) 0 ∧
    sha512Tail (acc ++ data) =
      (sha512Tail acc ++ data).drop (128 * ((sha512Tail acc ++ data).length / 128)) := by
  let q := acc.length / 128; let full := acc.take (128 * q)
  have hfL : full.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
  have hacc : full ++ sha512Tail acc = acc := List.take_append_drop (128 * q) acc
  have hpref : sha512Chain full = sha512Chain acc := by
    have hsp := sha512CompressBlocks_split q 0 initState512 full (sha512Tail acc) 0 (by omega)
    dsimp only [sha512CompressBlocks, sha512Chain] at hsp ⊢
    rw [Nat.add_zero, hacc] at hsp; rw [hfL, Nat.mul_div_right q (by decide)]; exact hsp.symm
  have hal := sha512Chain_append_aligned full (sha512Tail acc ++ data) (by omega)
  rwa [← List.append_assoc, hacc, hpref] at hal

private theorem sha512AddLen_totalBytes (c : Sha512CtxState) (len : Nat)
    (hlen64 : len < 2 ^ 64) (hlt : c.totalBytes + len < 2 ^ 96) :
    let p := c.addLen (UInt64.ofNat len); p.1.toNat * 2 ^ 64 + p.2.toNat = c.totalBytes + len := by
  dsimp only [Sha512CtxState.addLen, Sha512CtxState.totalBytes] at hlt ⊢
  have hloLt : c.bytesLow.toNat < 2 ^ 64 := c.bytesLow.toBitVec.isLt
  have hhiLt : c.bytesHigh.toNat < 2 ^ 32 := c.bytesHigh.toBitVec.isLt
  have hlenEq : (UInt64.ofNat len).toNat = len := by simp [Nat.mod_eq_of_lt hlen64]
  have haddNat : (c.bytesLow + UInt64.ofNat len).toNat = (c.bytesLow.toNat + len) % 2 ^ 64 := by
    rw [UInt64.toNat_add, hlenEq]
  by_cases hc : c.bytesLow.toNat + len < 2 ^ 64
  · have hf : ¬ (c.bytesLow + UInt64.ofNat len < UInt64.ofNat len) := by
      rw [UInt64.lt_iff_toNat_lt, haddNat, hlenEq, Nat.mod_eq_of_lt hc]; omega
    simp only [hf, ↓reduceIte, haddNat, Nat.mod_eq_of_lt hc]; omega
  · have ht : c.bytesLow + UInt64.ofNat len < UInt64.ofNat len := by
      rw [UInt64.lt_iff_toNat_lt, haddNat, hlenEq]; omega
    have hhi1 : (c.bytesHigh + 1).toNat = c.bytesHigh.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : c.bytesHigh.toNat + 1 < 2 ^ 32)]
    simp only [ht, ↓reduceIte, hhi1, haddNat]; omega

public theorem sha512AccInv_update {c : Sha512CtxState} {acc data : List UInt8}
    (h : Sha512AccInv c acc) (hlen64 : data.length < 2 ^ 64)
    (hlt : acc.length + data.length < 2 ^ 96) : Sha512AccInv (c.update data) (acc ++ data) := by
  by_cases he : data.isEmpty
  · have hnil : data = [] := List.isEmpty_iff.mp he; subst hnil
    simpa [Sha512CtxState.update] using h
  · have hct := sha512Chain_tail_append acc data
    have hadd := sha512AddLen_totalBytes c data.length hlen64 (h.tot_eq.symm ▸ hlt)
    dsimp only [Sha512CtxState.update]; rw [ite_eq_right he]
    exact ⟨by dsimp only; rw [h.h_eq, h.p_eq, hct.1], by dsimp only; rw [h.p_eq, hct.2],
      by dsimp only; simp [UInt16.toNat_ofNat']; omega, h.md_eq,
      by have htot := h.tot_eq; dsimp only [Sha512CtxState.totalBytes] at hadd htot ⊢
         rw [hadd, htot, List.length_append],
      by rw [List.length_append]; exact hlt⟩

public theorem sha512AccInv_final {c : Sha512CtxState} {acc : List UInt8}
    (h : Sha512AccInv c acc) : c.final = sha512 acc := by
  dsimp only [Sha512CtxState.final, sha512FinalizeTail]; rw [h.h_eq, h.p_eq, h.tot_eq, h.md_eq]
  have hl : (if (sha512Tail acc).length < 112 then
      sha512Compress (sha512Chain acc)
        ((packPaddedBlock (sha512Tail acc) 0x80).withBitLen
          (BitVec.ofNat 64 (8 * acc.length / 2 ^ 64)) (BitVec.ofNat 64 (8 * acc.length)))
    else
      sha512Compress (sha512Compress (sha512Chain acc) (packPaddedBlock (sha512Tail acc) 0x80))
        (lenOnlyBlock (BitVec.ofNat 64 (8 * acc.length / 2 ^ 64))
          (BitVec.ofNat 64 (8 * acc.length)))).toBytesBE.length = 64 := by
    simp [State512.toBytesBE, u64ToBytesBE]
  rw [show (64 : UInt16).toNat = 64 from rfl, List.take_of_length_le (by omega)]
  exact sha512_eq_stream_final acc

#assert_std3 sep_exists_split
#assert_std3 sep_subst_eq_l
#assert_std3 bytes_to_region_sep
#assert_std3 eq_At_to_region_sep
#assert_std3 memBytesReadable_of_sep
#assert_std3 memBytesReadable_lift
#assert_std3 memBytesReadable_slice
#assert_std3 bytesReadable_slice
#assert_std3 load_byte_of_bytesReadable
#assert_std3 load_byte_of_memBytesReadable
#assert_std3 load_cell64_of_sep
#assert_std3 array64_to_region_sep
#assert_std3 bytes_nil_eq_emp
#assert_std3 bytes_split_sep
#assert_std3 bytes_append_sep
#assert_std3 region_split_sep
#assert_std3 sep_eq_memBytesReadable_split
#assert_std3 region_to_cell64_pair
#assert_std3 cell64_pair_to_region
#assert_std3 region_to_ivec3Mem
#assert_std3 ivec3Mem_to_region
#assert_std3 load_ivec3_fields
#assert_std3 store_region_off
#assert_std3 store_byte_in_bytes
#assert_std3 wpRoInd_call_has
#assert_std3 wpRoInd_loop_pure
#assert_std3 wp_call_has
#assert_std3 wp_sa_region
#assert_std3 wp_sa_z1
#assert_std3 wp_sa_z8
#assert_std3 wp_zero_u8_0
#assert_std3 wp_zero_bytes_loop_reg
#assert_std3 wp_jnz_ne0_1
#assert_std3 wp_jnz_ne1_ok
#assert_std3 wp_jnz_eq0_1
#assert_std3 wp_jnz_eq0_ne
#assert_std3 wp_jnz_eq0_zero
#assert_std3 wp_jnz_ugt0_pos
#assert_std3 wp_store_cell64_at
#assert_std3 wp_let_sext
#assert_std3 wp_let_mul
#assert_std3 wp_let_add_0
#assert_std3 wp_let_add_var
#assert_std3 wp_let_add_imm
#assert_std3 wp_let_eval
#assert_std3 wp_abs_qx
#assert_std3 bv_se31
#assert_std3 bv_se32
#assert_std3 bv_m0_8
#assert_std3 bv_m0_16
#assert_std3 bv_m1_16
#assert_std3 bv_m2_16
#assert_std3 wp_sext0
#assert_std3 wp_sext1
#assert_std3 wp_sext2
#assert_std3 wp_sext31
#assert_std3 wp_sext32
#assert_std3 wp_mul_0_8
#assert_std3 wp_mul_0_16
#assert_std3 wp_mul_1_16
#assert_std3 wp_mul_2_16
#assert_std3 wp_ivec_len
#assert_std3 wp_ivec_slot
#assert_std3 wp_fill_ivec3
#assert_std3 wp_call_memzero
#assert_std3 wp_memzero_0
#assert_std3 wp_call_memcpy_disj
#assert_std3 wp_call_ct_memeq
#assert_std3 wp_call_bytes6_1in
#assert_std3 wp_call_bytes6_2in
#assert_std3 wp_call_ed_decode
#assert_std3 leBytesToNat_append
#assert_std3 leBytesToNat_step
#assert_std3 bv64_or_byte_shl
#assert_std3 leBytesToNat_32_limbs
#assert_std3 ed25519_lex4_lt_iff
#assert_std3 edPointAdd_bounds
#assert_std3 edPointDouble_bounds
#assert_std3 edScalarmult_bounds
#assert_std3 edPointDecode_bounds
#assert_std3 extPointBytes_decode_eq
#assert_std3 edPointEncode_length
#assert_std3 edScalarmultBaseSpec_length
#assert_std3 edDerivePubkeySpec_length
#assert_std3 clampScalarBytes_length32
#assert_std3 bv_u8_clamp0
#assert_std3 bv_u8_clamp31
#assert_std3 clampScalarBytes_eq_set
#assert_std3 clampScalarBytes_eq_natToLEBytes_clamp
#assert_std3 sha512AccInv_init
#assert_std3 sha512AccInv_update
#assert_std3 sha512AccInv_final

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
