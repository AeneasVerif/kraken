/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Kernel-Reachable `LeanObj` WP Proofs (`Runtime/ProofsLeanObj2.lean`)

Completes `Γ`-parametric FrameCalc WP soundness proofs (`<= std3`, `0` `sorry`) for all remaining
kernel-reachable `Runtime/LeanObj.lean` functions:
- Ctor accessors & release: `lk_ctor_num_objs`, `lk_ctor_release`, `lk_ctor_get_uint16`,
  `lk_ctor_set_uint16`, `lk_ctor_get_uint32`, `lk_ctor_set_uint32`, `lk_ctor_get_usize`,
  `lk_ctor_set_usize`, `lk_expr_data`.
- Array allocation & accessors: `lk_alloc_array`, `lk_array_size`, `lk_array_capacity`,
  `lk_array_get`, `lk_array_set`.
- UTF-8 string measurement, allocation & construction: `lk_utf8_strlen`, `lk_alloc_string`,
  `lk_mk_string_from_bytes`, `lk_string_capacity`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open scoped LeanQbe.T.FC

/-! ## 1. Pure Models & Headers for `LkArray` and `LkString` -/

public section

/-- Exact `LeanObjHdr` initialized by `lk_alloc_array` (`m_rc = 1`, `m_cs_sz = 0`, `m_tag = 246`).
-/
@[expose] def lkMkArrayHdr : LeanObjHdr :=
  { rc := 1#32, csSz := 0#16, other := 0#8, tag := 246#8 }

/-- Exact `LeanObjHdr` initialized by `lk_alloc_string` (`m_rc = 1`, `m_cs_sz = 0`, `m_tag = 249`).
-/
@[expose] def lkMkStringHdr : LeanObjHdr :=
  { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }

/-- Exact UTF-8 scalar count matching `lk_utf8_strlen` (counts non-continuation bytes
`(b & 0xC0) ≠ 0x80`). -/
@[expose] def lkUtf8Strlen (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => if (b.toNat &&& 0xC0) ≠ 0x80 then acc + 1 else acc) 0

theorem lkUtf8Strlen_le (bs : List UInt8) : lkUtf8Strlen bs ≤ bs.length := by
  unfold lkUtf8Strlen
  suffices ∀ (acc : Nat), bs.foldl
      (fun a b => if (b.toNat &&& 0xC0) ≠ 0x80 then a + 1 else a) acc ≤ acc + bs.length by
    simpa using this 0
  induction bs with
  | nil => intro acc; simp
  | cons b tl ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (if (b.toNat &&& 0xC0) ≠ 0x80 then acc + 1 else acc)
    by_cases hc : (b.toNat &&& 0xC0) ≠ 0x80
    · rw [ite_eq_left hc] at h ⊢; omega
    · rw [ite_eq_right hc] at h ⊢; omega

theorem lkUtf8Strlen_append_singleton (bs : List UInt8) (b : UInt8) :
    lkUtf8Strlen (bs ++ [b]) =
      lkUtf8Strlen bs + if (b.toNat &&& 0xC0) ≠ 0x80 then 1 else 0 := by
  unfold lkUtf8Strlen
  rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  split <;> omega

/-! ## 2. Specifications -/

@[expose] def lkCtorNumObjsSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧ Q (hdr.other.setWidth 32, ()) m

@[expose] def lkCtorReleaseSpec : Spec [i64, i64, i32] [] :=
  fun (rt, o, i, ()) m Q _ =>
    ∃ (old : BitVec 64) (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap)
      (R : Mem 64 → Prop),
      let slot := o + 8#64 + (i.setWidth 64 <<< 3)
      LkDecReady rt H_persist H_heap old H_heap' m ∧
      (cell64 slot old ⋆ LkTwoZoneInv rt H_heap H_persist ⋆ R) m ∧
      ∀ m', (cell64 slot 1#64 ⋆ LkTwoZoneInv rt H_heap' H_persist ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU16Spec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 16) (R : Mem 64 → Prop),
      (cell (t := i16) (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v.setWidth 32, ()) m

@[expose] def lkCtorSetU16Spec : Spec [i64, i32, i32] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 16) (R : Mem 64 → Prop),
      (cell (t := i16) (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell (t := i16) (o + 8#64 + off.setWidth 64) (v.setWidth 16) ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU32RtSpec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkCtorSetU32RtSpec : Spec [i64, i32, i32] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell (t := i32) (o + 8#64 + off.setWidth 64) v ⋆ R) m' → Q () m'

@[expose] def lkCtorGetUsizeSpec : Spec [i64, i32] [i64] := lkCtorGetSpec
@[expose] def lkCtorSetUsizeSpec : Spec [i64, i32, i64] [] := lkCtorSetSpec

@[expose] def lkExprDataRtSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (d : BitVec 64) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆
       cell64 (o + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m ∧
      Q (d, ()) m

@[expose] def lkAllocArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, sz, arrCap, ()) m Q _ =>
    if arrCap.toNat < sz.toNat ∨ 0x10000000 < arrCap.toNat then
      Q (0#64, ()) m
    else
      let total := 24 + arrCap.toNat * 8
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs total ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              total ≤ cap ∧ cap = allocCap total ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LkHeapObj.atPtr p
                 { hdr := lkMkArrayHdr, cap := cap
                   pay := .array arrCap.toNat (List.replicate sz.toNat 1#64) } ⋆ R) m')) →
          Q (p, ()) m'

@[expose] def lkArraySizeSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (sz : BitVec 64) (R : Mem 64 → Prop), (cell64 (o + 8#64) sz ⋆ R) m ∧ Q (sz, ()) m

@[expose] def lkArrayCapacitySpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (cap : BitVec 64) (R : Mem 64 → Prop), (cell64 (o + 16#64) cap ⋆ R) m ∧ Q (cap, ()) m

@[expose] def lkArrayGetSpec : Spec [i64, i64] [i64] :=
  fun (o, i, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 24#64 + (i <<< 3)) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkArraySetSpec : Spec [i64, i64, i64] [] :=
  fun (o, i, v, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 24#64 + (i <<< 3)) old ⋆ R) m ∧
      ∀ m', (cell64 (o + 24#64 + (i <<< 3)) v ⋆ R) m' → Q () m'

@[expose] def lkUtf8StrlenSpec : Spec [i64, i64] [i64] :=
  fun (s, byteLen, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = byteLen.toNat ∧
      (bytes s bs ⋆ R) m ∧
      Q (BitVec.ofNat 64 (lkUtf8Strlen bs), ()) m

@[expose] def lkAllocStringSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sz, strCap, utf8Len, ()) m Q _ =>
    if sz.toNat = 0 ∨ strCap.toNat < sz.toNat ∨ 0x10000000 < strCap.toNat then
      Q (0#64, ()) m
    else
      let total := 32 + strCap.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs total ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              total ≤ cap ∧ cap = allocCap total ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p lkMkStringHdr ⋆
               cell64 (p + 8#64) sz ⋆ cell64 (p + 16#64) strCap ⋆ cell64 (p + 24#64) utf8Len ⋆
               region (p + 32#64) (sz.toNat - 1) ⋆
               cell (t := i8) (p + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 0#8 ⋆
               region (p + BitVec.ofNat 64 (32 + sz.toNat)) (cap - (32 + sz.toNat)) ⋆ R) m')) →
          Q (p, ()) m'

@[expose] def lkMkStringFromBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, src, byteLen, ()) m Q _ =>
    if 0x10000000 ≤ byteLen.toNat then
      Q (0#64, ()) m
    else
      let sz := byteLen.toNat + 1
      let total := 32 + sz
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (bs : List UInt8)
        (R : Mem 64 → Prop),
        bs.length = byteLen.toNat ∧
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ bytes src bs ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs total ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ bytes src bs ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              total ≤ cap ∧ cap = allocCap total ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LkHeapObj.atPtr p
                 { hdr := lkMkStringHdr, cap := cap
                   pay := .string sz sz (lkUtf8Strlen bs) (bs ++ [0]) } ⋆
               bytes src bs ⋆ R) m')) →
          Q (p, ()) m'

@[expose] def lkStringCapacitySpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (cap : BitVec 64) (R : Mem 64 → Prop), (cell64 (o + 16#64) cap ⋆ R) m ∧ Q (cap, ()) m

end

/-! ## 3. Private Helpers -/

private theorem lkMkArrayHdr_toWord :
    (1#64 ||| ((246 : BitVec 64) <<< (56 : Nat))) = lkMkArrayHdr.toWord := by decide

private theorem lkMkStringHdr_toWord :
    (1#64 ||| ((249 : BitVec 64) <<< (56 : Nat))) = lkMkStringHdr.toWord := by decide

private theorem bv8_setWidth64_setWidth32' (x : BitVec 8) :
    (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [BitVec.toNat_setWidth]

private theorem isTaggedScalar_of_mod16' {p : BitVec 64} (h : p.toNat % 16 = 0) :
    isTaggedScalar p = false := isTaggedScalar_of_aligned8 (by unfold aligned; omega)

private theorem bv64_add1_lt {x hi : BitVec 64} (hlt : x.toNat < hi.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  have hhi := hi.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem region_to_3cells_array64 {p : BitVec 64} {n cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 + n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ (w0 w1 w2 : BitVec 64) (xs0 : List (BitVec 64)), xs0.length = n ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       array64 (p + 24#64) xs0 ⋆
       region (p + BitVec.ofNat 64 (24 + n * 8)) (cap - (24 + n * 8)) ⋆ F) m := by
  have hsp : region p cap =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
       region (p + 24#64) (8 * n) ⋆
       region (p + BitVec.ofNat 64 (24 + n * 8)) (cap - (24 + n * 8))) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64 + 8#64) (a := 8 * n) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show p + 24#64 + BitVec.ofNat 64 (8 * n) = p + BitVec.ofNat 64 (24 + n * 8) by
        rw [addr_off_add]; congr 2; omega,
      show cap - 8 - 8 - 8 - 8 * n = cap - (24 + n * 8) by omega]; ac_rfl
  rw [hsp] at hm
  let remReg := region (p + BitVec.ofNat 64 (24 + n * 8)) (cap - (24 + n * 8))
  obtain ⟨w0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by dsimp only [remReg]; ac_rfl) :
      (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m))
  change (cell64 p w0 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
    region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m at hm1
  obtain ⟨w1, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm1 (by ac_rfl) :
      (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m))
  change (cell64 (p + 8#64) w1 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
    region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m at hm2
  obtain ⟨w2, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm2 (by ac_rfl) :
      (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m))
  change (cell64 (p + 16#64) w2 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
    region (p + 24#64) (8 * n) ⋆ remReg ⋆ F)) m at hm3
  have hm4 := sep_mono (P' := fun m' => ∃ xs, xs.length = n ∧ array64 (p + 24#64) xs m')
    (fun _ hx => region_to_array64 n (by omega) hx)
    (sep_cast hm3 (by ac_rfl) :
      (region (p + 24#64) (8 * n) ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ remReg ⋆ F)) m)
  obtain ⟨xs0, hm5⟩ := sep_ex_l.mp hm4; obtain ⟨hxl, hm6⟩ := sep_pure_l.mp hm5
  exact ⟨w0, w1, w2, xs0, hxl, sep_cast hm6 (by dsimp only [remReg]; ac_rfl)⟩

private theorem region_to_4cells_str {p : BitVec 64} {sz cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hpos : 0 < sz) (hle : 32 + sz ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region p cap ⋆ F) m) :
    ∃ (w0 w1 w2 w3 : BitVec 64) (bNul : BitVec 8),
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       region (p + 32#64) (sz - 1) ⋆
       cell (t := i8) (p + 32#64 + BitVec.ofNat 64 (sz - 1)) bNul ⋆
       region (p + BitVec.ofNat 64 (32 + sz)) (cap - (32 + sz)) ⋆ F) m := by
  have hsp : region p cap =
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
       region (p + 32#64) (sz - 1) ⋆
       region (p + 32#64 + BitVec.ofNat 64 (sz - 1)) 1 ⋆
       region (p + BitVec.ofNat 64 (32 + sz)) (cap - (32 + sz))) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show p + 24#64 + 8#64 = p + 32#64 by bv_omega,
      region_split_at (p := p + 32#64) (a := sz - 1) (by omega) (by omega),
      region_split_at (p := p + 32#64 + BitVec.ofNat 64 (sz - 1)) (a := 1) (by omega) (by omega),
      show p + 32#64 + BitVec.ofNat 64 (sz - 1) + 1#64 = p + BitVec.ofNat 64 (32 + sz) by
        rw [addr_off_add, addr_off_add]; congr 2; omega,
      show cap - 8 - 8 - 8 - 8 - (sz - 1) - 1 = cap - (32 + sz) by omega]; ac_rfl
  rw [hsp] at hm
  let tailReg := region (p + 32#64) (sz - 1) ⋆
    region (p + 32#64 + BitVec.ofNat 64 (sz - 1)) 1 ⋆
    region (p + BitVec.ofNat 64 (32 + sz)) (cap - (32 + sz))
  obtain ⟨w0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by dsimp only [tailReg]; ac_rfl) :
      (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m))
  change (cell64 p w0 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
    region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m at hm1
  obtain ⟨w1, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm1 (by ac_rfl) :
      (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
        region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m))
  change (cell64 (p + 8#64) w1 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
    region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m at hm2
  obtain ⟨w2, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm2 (by ac_rfl) :
      (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m))
  change (cell64 (p + 16#64) w2 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
    region (p + 24#64) 8 ⋆ tailReg ⋆ F)) m at hm3
  obtain ⟨w3, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm3 (by ac_rfl) :
      (region (p + 24#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ tailReg ⋆ F)) m))
  change (cell64 (p + 24#64) w3 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
    cell64 (p + 16#64) w2 ⋆ tailReg ⋆ F)) m at hm4
  obtain ⟨bNul, hm5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast hm4 (by dsimp only [tailReg]; ac_rfl) :
      (region (p + 32#64 + BitVec.ofNat 64 (sz - 1)) 1 ⋆
        (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
         region (p + 32#64) (sz - 1) ⋆
         region (p + BitVec.ofNat 64 (32 + sz)) (cap - (32 + sz)) ⋆ F)) m))
  change (cell (t := i8) (p + 32#64 + BitVec.ofNat 64 (sz - 1)) bNul ⋆ _) m at hm5
  exact ⟨w0, w1, w2, w3, bNul, sep_cast hm5 (by ac_rfl)⟩

/-! ## 4. WP Proofs: Ctor Accessors & Release -/

public section

theorem lk_ctor_num_objs_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorNumObjsSpec xs m Q X → Func.wp Γ lk_ctor_num_objs.body xs m Q X := by
  dsimp [lk_ctor_num_objs]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  unfold Func.wp lk_ctor_num_objs_body; change (cell64 o hdr.toWord ⋆ R) m at hm
  have hoth : ((hdr.toWord >>> (48 : BitVec 64)) &&& (255 : BitVec 64)).setWidth 32 =
      hdr.other.setWidth 32 := by
    change ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = _
    rw [leanObjHdr_toWord_other, bv8_setWidth64_setWidth32']
  sym =>
    fsteps
    tactic =>
      change Q (((hdr.toWord >>> (48 : BitVec 64)) &&& (255 : BitVec 64)).setWidth 32, ()) m
      rw [hoth]; exact hQ

theorem lk_ctor_release_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkCtorReleaseSpec xs m Q X → Func.wp Γ lk_ctor_release.body xs m Q X := by
  dsimp [lk_ctor_release]; rintro ⟨rt, o, i, ⟨⟩⟩ m Q X ⟨old, H_heap, H_heap', H_persist, R,
    hready, hm, hQ⟩
  unfold Func.wp lk_ctor_release_body
  obtain ⟨mTZ, mRest, hmu, hd, hmTZ, hmRest⟩ := sep_iff.mp (sep_cast hm (by ac_rfl) :
    (LkTwoZoneInv rt H_heap H_persist ⋆
      (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) old ⋆ R)) m)
  have hmEq : (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) old ⋆ Eq mTZ ⋆ R) m :=
    sep_cast (sep_iff.mpr ⟨mTZ, mRest, hmu, hd, rfl, hmRest⟩) (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hcap : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m1 := fun k hk =>
        lkHasDelCap_of_eq_subheap hmTZ
          (sep_cast hmEq (by ac_rfl) :
            (Eq mTZ ⋆ (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) old ⋆ R)) m)
          (sep_cast hm1 (by ac_rfl) :
            (Eq mTZ ⋆ (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) 1#64 ⋆ R)) m1) k hk
      have hm1' : (LkTwoZoneInv rt H_heap H_persist ⋆
          (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) 1#64 ⋆ R)) m1 :=
        sep_mono (fun _ h => h ▸ hmTZ)
          (sep_cast hm1 (by ac_rfl) :
            (Eq mTZ ⋆ (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) 1#64 ⋆ R)) m1)
      apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkDecSpec_of_ready (lkDecReady_mono hcap hready) hm1' fun _ m2 _ hm2 => ?_
      sym => fsteps; tactic => exact sep_cast hm2 (by ac_rfl)

theorem lk_ctor_get_uint16_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU16Spec xs m Q X → Func.wp Γ lk_ctor_get_uint16.body xs m Q X := by
  dsimp [lk_ctor_get_uint16]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint16_body; sym => fsteps

theorem lk_ctor_set_uint16_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU16Spec xs m Q X → Func.wp Γ lk_ctor_set_uint16.body xs m Q X := by
  dsimp [lk_ctor_set_uint16]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint16_body
  have hmask : (v &&& 65535#32).setWidth 16 = v.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  sym => fsteps; tactic => rename_i hm1; rw [hmask] at hm1; framecalc using hm1

theorem lk_ctor_get_uint32_rt_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU32RtSpec xs m Q X → Func.wp Γ lk_ctor_get_uint32.body xs m Q X := by
  dsimp [lk_ctor_get_uint32]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint32_body; sym => fsteps

theorem lk_ctor_set_uint32_rt_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU32RtSpec xs m Q X → Func.wp Γ lk_ctor_set_uint32.body xs m Q X := by
  dsimp [lk_ctor_set_uint32]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint32_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem lk_ctor_get_usize_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetUsizeSpec xs m Q X → Func.wp Γ lk_ctor_get_usize.body xs m Q X := by
  dsimp [lk_ctor_get_usize]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_usize_body; sym => fsteps

theorem lk_ctor_set_usize_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetUsizeSpec xs m Q X → Func.wp Γ lk_ctor_set_usize.body xs m Q X := by
  dsimp [lk_ctor_set_usize]; rintro ⟨o, i, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_usize_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem lk_expr_data_rt_wp (Γ : Env) :
    ∀ xs m Q X, lkExprDataRtSpec xs m Q X → Func.wp Γ lk_expr_data.body xs m Q X := by
  dsimp [lk_expr_data]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, d, R, hm, hQ⟩
  unfold Func.wp lk_expr_data_body
  change (cell64 o hdr.toWord ⋆ cell64 (o + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m at hm
  have hoth : (hdr.toWord >>> (48 : BitVec 64)) &&& (255 : BitVec 64) = hdr.other.setWidth 64 :=
    leanObjHdr_toWord_other hdr
  sym => fsteps

/-! ## 5. WP Proofs: Array Allocator & Accessors -/

theorem lk_alloc_array_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocArraySpec xs m Q X → Func.wp Γ lk_alloc_array.body xs m Q X := by
  dsimp [lk_alloc_array]; rintro ⟨rt, sz, arrCap, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_alloc_array_body; dsimp only [lkAllocArraySpec] at hspec
  by_cases hbad : arrCap.toNat < sz.toNat ∨ 0x10000000 < arrCap.toNat
  · rw [ite_eq_left hbad] at hspec
    by_cases h1 : arrCap.toNat < sz.toNat
    · have hult : arrCap.ult sz = true := by simp [BitVec.ult, h1]
      sym => fsteps
    · have hult1 : arrCap.ult sz = false := by simp [BitVec.ult, h1]
      have h2 : 0x10000000 < arrCap.toNat := by omega
      have hult2 : (0x10000000#64 : BitVec 64).ult arrCap = true := by simp [BitVec.ult, h2]
      sym => fsteps
  · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
    have hszLe : sz.toNat ≤ arrCap.toNat := by omega
    have hcapLe : arrCap.toNat ≤ 0x10000000 := by omega
    have hult1 : arrCap.ult sz = false := by
      simp [BitVec.ult, show ¬ arrCap.toNat < sz.toNat by omega]
    have hult2 : (0x10000000#64 : BitVec 64).ult arrCap = false := by
      simp [BitVec.ult, show ¬ 0x10000000 < arrCap.toNat by omega]
    let totalNat := 24 + arrCap.toNat * 8
    have htot_eq : (24#64 + (arrCap <<< 3#64)).toNat = totalNat := by
      have hsh : (arrCap <<< 3#64).toNat = arrCap.toNat * 8 := by
        change (arrCap <<< (3 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : arrCap.toNat * 2 ^ 3 < 2 ^ 64)]
      dsimp only [totalNat]
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, hsh,
        Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, sep_cast hm (by ac_rfl), fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp_ne, hp_al, htot_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
        · sym => fsteps; tactic =>
            left; exact ⟨rfl, (congrArg (MultiMayOom regs) htot_eq).mp hoom,
            sep_cast hm1 (by ac_rfl)⟩
        · have htot_le' : totalNat ≤ cap := (congrArg (· ≤ cap) htot_eq).mp htot_le
          have hcap_ac' : cap = allocCap totalNat :=
            (congrArg (fun k => cap = allocCap k) htot_eq).mp hcap_ac
          obtain ⟨w0, w1, w2, xs0, hxs0_len, hm1'⟩ := region_to_3cells_array64
            (n := sz.toNat) (by dsimp only [totalNat] at htot_le'; omega) (by omega)
            (sep_cast hm1 (by ac_rfl) :
              (region p cap ⋆ (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                lkRtMetaMem rt rm ⋆ R)) m1)
          clear hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m2 hm2
              refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                (fun s => (s.1, ())) (fun s => sz.toNat - s.1.toNat)
                (fun s => s.1.toNat ≤ sz.toNat ∧ s.2.length = sz.toNat ∧
                  ∀ j, j < s.1.toNat → s.2[j]? = some 1#64)
                (fun s => array64 (p + 24#64) s.2)
                (cell64 p (1#64 ||| (246#64 <<< 56#64)) ⋆ cell64 (p + 8#64) sz ⋆
                 cell64 (p + 16#64) arrCap ⋆
                 region (p + BitVec.ofNat 64 (24 + sz.toNat * 8)) (cap - (24 + sz.toNat * 8)) ⋆
                 MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm ⋆ R)
                (fun _ hL => hL (0#64, xs0) m2
                  ⟨Nat.zero_le _, hxs0_len, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
                  (by framecalc using hm2))
                fun _ ⟨i, xs'⟩ m3 ⟨hiLe, hxl, hall⟩ hm3 ih => ?_
              dsimp only [Blocks.get] at hiLe hxl hall hm3 ⊢
              by_cases hilt : i.toNat < sz.toNat
              · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
                have hi1 := bv64_add1_lt hilt
                have hst := store_array64 (a := p + 24#64) (xs := xs') (i := i.toNat) (v := 1#64)
                  (m := m3) (hi := by omega)
                  (R := cell64 p (1#64 ||| (246#64 <<< 56#64)) ⋆ cell64 (p + 8#64) sz ⋆
                    cell64 (p + 16#64) arrCap ⋆
                    region (p + BitVec.ofNat 64 (24 + sz.toNat * 8)) (cap - (24 + sz.toNat * 8)) ⋆
                    MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm ⋆ R)
                  hm3
                have haddr :
                    p + 24#64 + BitVec.ofNat 64 (8 * i.toNat) = p + 24#64 + (i * 8#64) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                    show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                sym =>
                  fsteps_nogrp
                  tactic =>
                    rename_i m4 pk hpk_eq _ hm4
                    subst hpk_eq
                    exact ih (i + 1#64, xs'.set i.toNat 1#64) m4 (by dsimp only; omega)
                      ⟨by dsimp only; omega, by simp [hxl], fun j hj => by
                        dsimp only at hj ⊢; by_cases hji : j = i.toNat
                        · subst hji; simp [hxl, hilt]
                        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
                      (by framecalc using hm4)
              · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
                have hxsEq : xs' = List.replicate sz.toNat 1#64 :=
                  list_eq_replicate_of_all hxl (fun j hj => hall j (by omega))
                unfold lkRtMetaMem at hm3
                sym =>
                  fsteps
                  tactic =>
                    rename_i m4 hm4
                    right
                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, isTaggedScalar_of_mod16' hp_al,
                      htot_le', hcap_ac', hcap16, hcap_al, hp_fit, hnone, ?_⟩
                    unfold LkHeapObj.atPtr LkObjPayload.atPtr lkRtMetaMem; dsimp only
                    rw [List.length_replicate,
                      show BitVec.ofNat 64 sz.toNat = sz by simp,
                      show BitVec.ofNat 64 arrCap.toNat = arrCap by simp,
                      show BitVec.ofNat 64 (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat =
                        BitVec.ofNat 64 rm.liveObjs + 1#64 from BitVec.ofNat_toNat 64 _]
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ _ ⋆
                      (cell64 p lkMkArrayHdr.toWord ⋆ _) ⋆ R) m4
                    rw [← lkMkArrayHdr_toWord, ← hxsEq]
                    framecalc using hm4

theorem lk_array_size_wp (Γ : Env) :
    ∀ xs m Q X, lkArraySizeSpec xs m Q X → Func.wp Γ lk_array_size.body xs m Q X := by
  dsimp [lk_array_size]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨sz, R, hm, hQ⟩
  unfold Func.wp lk_array_size_body; sym => fsteps

theorem lk_array_capacity_wp (Γ : Env) :
    ∀ xs m Q X, lkArrayCapacitySpec xs m Q X → Func.wp Γ lk_array_capacity.body xs m Q X := by
  dsimp [lk_array_capacity]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨cap, R, hm, hQ⟩
  unfold Func.wp lk_array_capacity_body; sym => fsteps

theorem lk_array_get_wp (Γ : Env) :
    ∀ xs m Q X, lkArrayGetSpec xs m Q X → Func.wp Γ lk_array_get.body xs m Q X := by
  dsimp [lk_array_get]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_array_get_body; sym => fsteps

theorem lk_array_set_wp (Γ : Env) :
    ∀ xs m Q X, lkArraySetSpec xs m Q X → Func.wp Γ lk_array_set.body xs m Q X := by
  dsimp [lk_array_set]; rintro ⟨o, i, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_array_set_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

/-! ## 6. WP Proofs: UTF-8 String Length, Allocation & Byte-Copy Construction -/

theorem lk_utf8_strlen_wp (Γ : Env) :
    ∀ xs m Q X, lkUtf8StrlenSpec xs m Q X → Func.wp Γ lk_utf8_strlen.body xs m Q X := by
  dsimp [lk_utf8_strlen]; rintro ⟨s, byteLen, ⟨⟩⟩ m Q X ⟨bs, R, hbsLen, hm, hQ⟩
  unfold Func.wp lk_utf8_strlen_body
  have hfit : bs.length ≤ 2 ^ 64 := by rw [hbsLen]; exact Nat.le_of_lt byteLen.isLt
  refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => byteLen.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ byteLen.toNat ∧ st.2.toNat = lkUtf8Strlen (bs.take st.1.toNat))
    (fun _ hL => hL (0#64, 0#64) ⟨Nat.zero_le _, by simp [lkUtf8Strlen]⟩)
    fun _ ⟨i, cnt⟩ ⟨hiLe, hcnt⟩ ih => ?_
  dsimp only [Blocks.get] at hiLe hcnt ⊢
  by_cases hilt : i.toNat < byteLen.toNat
  · have hult : i.ult byteLen = true := by simp [BitVec.ult, hilt]
    have hiB : i.toNat < bs.length := by omega
    have hi1 := bv64_add1_lt hilt
    have hld := load_bytes_at (base := s) (bs := bs) (i := i.toNat) hiB hfit hm
    rw [show BitVec.ofNat 64 i.toNat = i by simp] at hld
    have htake : bs.take (i.toNat + 1) = bs.take i.toNat ++ [bs[i.toNat]'hiB] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
    have hstep := lkUtf8Strlen_append_singleton (bs.take i.toNat) (bs[i.toNat]'hiB)
    have hcntLe : cnt.toNat ≤ i.toNat := by
      have := lkUtf8Strlen_le (bs.take i.toNat)
      rw [List.length_take_of_le (by omega)] at this; omega
    have hcnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
      have := byteLen.isLt
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmaskEq : (((BitVec.ofNat 8 (bs[i.toNat]'hiB).toNat).setWidth 32) &&& 192#32) = 128#32 ↔
        ((bs[i.toNat]'hiB).toNat &&& 0xC0) = 0x80 := by
      have hbLt := (bs[i.toNat]'hiB).toNat_lt
      constructor <;> intro h
      · have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact h
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i ld
        have hldEq : ld = BitVec.ofNat 8 (bs[i.toNat]'hiB).toNat := by
          dsimp only [ld]
          rw [List.drop_eq_getElem_cons hiB]; simp only [List.take_succ_cons, List.take_zero]
          have hlt8 := (bs[i.toNat]'hiB).toNat_lt
          apply BitVec.eq_of_toNat_eq
          simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add,
            BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
            Nat.mod_eq_of_lt hlt8]
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v mJ => mJ = m ∧
            v.toNat = lkUtf8Strlen (bs.take (i.toNat + 1))) ?_ ?_
        · intro _J v mJ ⟨rfl, hv⟩
          sym =>
            fsteps
            tactic =>
              exact ih (i + 1#64, v) (by dsimp only; omega)
                ⟨by dsimp only; omega, by dsimp only; rw [hi1]; exact hv⟩
        · intro _J hJ
          by_cases hcont : ((bs[i.toNat]'hiB).toNat &&& 0xC0) = 0x80
          · have heq32 : (ld.setWidth 32 &&& 192#32) = 128#32 := hldEq ▸ hmaskEq.mpr hcont
            sym =>
              fsteps
              tactic =>
                exact ⟨rfl, by rw [htake, hstep, hcnt]; simp [hcont]⟩
          · have hne32 : (ld.setWidth 32 &&& 192#32) ≠ 128#32 := by
              rw [hldEq]; exact fun h => hcont (hmaskEq.mp h)
            sym =>
              fsteps
              tactic =>
                refine ⟨rfl, ?_⟩
                change (cnt + 1#64).toNat = _
                rw [hcnt1, htake, hstep, hcnt]; simp [hcont]
  · have hult : i.ult byteLen = false := by simp [BitVec.ult, hilt]
    have hiEq : i.toNat = byteLen.toNat := by omega
    have hcntEq : cnt = BitVec.ofNat 64 (lkUtf8Strlen bs) := by
      apply BitVec.eq_of_toNat_eq
      rw [hcnt, hiEq, ← hbsLen, List.take_length, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := lkUtf8Strlen_le bs; have := byteLen.isLt; omega)]
    sym => fsteps; tactic => rw [hcntEq]; exact hQ

theorem lk_alloc_string_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocStringSpec xs m Q X → Func.wp Γ lk_alloc_string.body xs m Q X := by
  dsimp [lk_alloc_string]; rintro ⟨rt, sz, strCap, utf8Len, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_alloc_string_body; dsimp only [lkAllocStringSpec] at hspec
  by_cases hbad : sz.toNat = 0 ∨ strCap.toNat < sz.toNat ∨ 0x10000000 < strCap.toNat
  · rw [ite_eq_left hbad] at hspec
    by_cases h0 : sz = 0#64
    · subst h0; sym => fsteps
    · have hszPos : sz.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      by_cases h1 : strCap.toNat < sz.toNat
      · have hult1 : strCap.ult sz = true := by simp [BitVec.ult, h1]
        sym => fsteps
      · have hult1 : strCap.ult sz = false := by simp [BitVec.ult, h1]
        have h2 : 0x10000000 < strCap.toNat := by omega
        have hult2 : (0x10000000#64 : BitVec 64).ult strCap = true := by simp [BitVec.ult, h2]
        sym => fsteps
  · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
    have hszPos : 0 < sz.toNat := by omega
    have hszNe0 : sz ≠ 0#64 := fun h => by subst h; simp at hszPos
    have hszLe : sz.toNat ≤ strCap.toNat := by omega
    have hcapLe : strCap.toNat ≤ 0x10000000 := by omega
    have hult1 : strCap.ult sz = false := by
      simp [BitVec.ult, show ¬ strCap.toNat < sz.toNat by omega]
    have hult2 : (0x10000000#64 : BitVec 64).ult strCap = false := by
      simp [BitVec.ult, show ¬ 0x10000000 < strCap.toNat by omega]
    let totalNat := 32 + strCap.toNat
    have htot_eq : (32#64 + strCap).toNat = totalNat := by
      dsimp only [totalNat]
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, sep_cast hm (by ac_rfl), fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp_ne, hp_al, htot_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
        · sym => fsteps; tactic =>
            left; exact ⟨rfl, (congrArg (MultiMayOom regs) htot_eq).mp hoom,
            sep_cast hm1 (by ac_rfl)⟩
        · have htot_le' : totalNat ≤ cap := (congrArg (· ≤ cap) htot_eq).mp htot_le
          have hcap_ac' : cap = allocCap totalNat :=
            (congrArg (fun k => cap = allocCap k) htot_eq).mp hcap_ac
          obtain ⟨w0, w1, w2, w3, bNul, hm1'⟩ := region_to_4cells_str hszPos
            (by dsimp only [totalNat] at htot_le'; omega) (by omega)
            (sep_cast hm1 (by ac_rfl) :
              (region p cap ⋆ (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                lkRtMetaMem rt rm ⋆ R)) m1)
          clear hm1
          have hsub1 : BitVec.ofNat 64 (sz.toNat - 1) = sz - 1#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ sz.toNat; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
          have hnulAddr : p + 32#64 + BitVec.ofNat 64 (sz.toNat - 1) = p + 32#64 + sz - 1#64 := by
            rw [hsub1]; bv_omega
          rw [hnulAddr] at hm1'
          unfold lkRtMetaMem at hm1'
          sym =>
            fsteps
            tactic =>
              rename_i m2 hm2
              right
              refine ⟨regs', cap, hgeom, hp_ne, hp_al, isTaggedScalar_of_mod16' hp_al,
                htot_le', hcap_ac', hcap16, hcap_al, hp_fit, hnone, ?_⟩
              unfold lkRtMetaMem; rw [hnulAddr,
                show BitVec.ofNat 64 (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat =
                  BitVec.ofNat 64 rm.liveObjs + 1#64 from BitVec.ofNat_toNat 64 _]
              have hhdr : LeanObjHdr.bytesRep.atPtr p lkMkStringHdr =
                  cell64 p (1#64 ||| ((249 : BitVec 64) <<< (56 : Nat))) := by
                change cell64 p lkMkStringHdr.toWord = _; rw [lkMkStringHdr_toWord]
              rw [hhdr]
              framecalc using hm2

theorem lk_mk_string_from_bytes_wp (Γ : Env)
    (hUtf8 : Γ.Has "lk_utf8_strlen" lkUtf8StrlenSpec)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec) :
    ∀ xs m Q X, lkMkStringFromBytesSpec xs m Q X →
      Func.wp Γ lk_mk_string_from_bytes.body xs m Q X := by
  dsimp [lk_mk_string_from_bytes]; rintro ⟨rt, src, byteLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_mk_string_from_bytes_body; dsimp only [lkMkStringFromBytesSpec] at hspec
  by_cases hbad : 0x10000000 ≤ byteLen.toNat
  · rw [ite_eq_left hbad] at hspec
    have hule : (0x10000000#64 : BitVec 64).ule byteLen = true := by simp [BitVec.ule, hbad]
    sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨regs, live, rm, bs, R, hbsLen, hm, hQ⟩
    have hltMax : byteLen.toNat < 0x10000000 := by omega
    have hule : (0x10000000#64 : BitVec 64).ule byteLen = false := by simp [BitVec.ule, hbad]
    have hszToNat : (byteLen + (1 : BitVec 64)).toNat = byteLen.toNat + 1 := by
      rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hfitBs : bs.length ≤ 2 ^ 64 := by omega
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hUtf8 _ _ _ _ ?_; dsimp only [lkUtf8StrlenSpec, vals, Arg.val]
        refine ⟨bs, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hbsLen,
          by framecalc using hm, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hAllocStr _ _ _ _ ?_
            dsimp only [lkAllocStringSpec, vals, Arg.val]
            change if (byteLen + (1 : BitVec 64)).toNat = 0 ∨
                (byteLen + (1 : BitVec 64)).toNat < (byteLen + (1 : BitVec 64)).toNat ∨
                0x10000000 < (byteLen + (1 : BitVec 64)).toNat then _ else _
            rw [ite_eq_right (by rw [hszToNat]; omega)]
            refine ⟨regs, live, rm, bytes src bs ⋆ R, by framecalc using hm, fun p m1 hres => ?_⟩
            rcases hres with ⟨rfl, hoom, hm1⟩ |
                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, htot_le, hcap_ac,
                 hcap16, hcap_al, hp_fit, hnone, hm1⟩
            · sym => fsteps; tactic =>
                left; rw [hszToNat] at hoom
                exact ⟨rfl, hoom, by framecalc using hm1⟩
            · rw [hszToNat] at hm1 htot_le hcap_ac
              rw [Nat.add_sub_cancel] at hm1
              let rm' : LkRtMeta :=
                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
              let Floop : Mem 64 → Prop :=
                MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p lkMkStringHdr ⋆
                cell64 (p + 8#64) (byteLen + 1#64) ⋆ cell64 (p + 16#64) (byteLen + 1#64) ⋆
                cell64 (p + 24#64) (BitVec.ofNat 64 (lkUtf8Strlen bs)) ⋆
                cell (t := i8) (p + 32#64 + BitVec.ofNat 64 byteLen.toNat) 0#8 ⋆
                region (p + BitVec.ofNat 64 (32 + (byteLen.toNat + 1)))
                  (cap - (32 + (byteLen.toNat + 1))) ⋆ bytes src bs ⋆ R
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_record (ts := [i64]) (α := BitVec 64)
                    (fun i => (i, ())) (fun i => byteLen.toNat - i.toNat)
                    (fun i => i.toNat ≤ byteLen.toNat)
                    (fun i => bytes (p + 32#64) (bs.take i.toNat) ⋆
                      region (p + 32#64 + i) (byteLen.toNat - i.toNat))
                    Floop
                    (fun _ hL => hL 0#64 m1 (Nat.zero_le _) (by
                      dsimp only [Floop]
                      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                        BitVec.add_zero, Nat.sub_zero,
                        show bytes (p + 32#64) [] = emp from (eq_nil_At (p + 32#64)).symm, emp_sep]
                      framecalc using hm1))
                    fun _ i m2 hiLe hm2 ih => ?_
                  dsimp only [Blocks.get] at hiLe hm2 ⊢
                  by_cases hilt : i.toNat < byteLen.toNat
                  · have hult : i.ult byteLen = true := by simp [BitVec.ult, hilt]
                    have hi1 := bv64_add1_lt hilt
                    have hiB : i.toNat < bs.length := by omega
                    have hld := load_bytes_at (base := src) (bs := bs) (i := i.toNat) (m := m2)
                      hiB hfitBs (by dsimp only [Floop] at hm2; framecalc using hm2)
                    rw [show BitVec.ofNat 64 i.toNat = i by simp] at hld
                    have hspR : region (p + 32#64 + i) (byteLen.toNat - i.toNat) =
                        (region (p + 32#64 + i) 1 ⋆
                         region (p + 32#64 + i + 1#64) (byteLen.toNat - (i.toNat + 1))) := by
                      rw [region_split_at (a := 1) (by omega) (by omega),
                        show byteLen.toNat - i.toNat - 1 = byteLen.toNat - (i.toNat + 1) by omega]
                    rw [hspR] at hm2
                    obtain ⟨bOld, hm2'⟩ := sep_ex_l.mp
                      (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
                        (sep_cast hm2 (by ac_rfl) :
                          (region (p + 32#64 + i) 1 ⋆
                            (bytes (p + 32#64) (bs.take i.toNat) ⋆
                             region (p + 32#64 + i + 1#64) (byteLen.toNat - (i.toNat + 1)) ⋆
                             Floop)) m2))
                    change (cell (t := i8) (p + 32#64 + i) bOld ⋆
                      (bytes (p + 32#64) (bs.take i.toNat) ⋆
                       region (p + 32#64 + i + 1#64) (byteLen.toNat - (i.toNat + 1)) ⋆
                       Floop)) m2 at hm2'
                    clear hm2
                    dsimp only [Floop] at hm2'
                    have htake : bs.take (i.toNat + 1) = bs.take i.toNat ++ [bs[i.toNat]'hiB] := by
                      rw [List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          change byteLen.toNat - (i + 1#64).toNat < byteLen.toNat - i.toNat
                          omega
                      · tactic =>
                          change (i + 1#64).toNat ≤ byteLen.toNat
                          omega
                      · tactic =>
                          rename_i ld m3 hm3
                          have hcellEq : cell (t := i8) (p + 32#64 + i) ld =
                              bytes (p + 32#64 + BitVec.ofNat 64 (bs.take i.toNat).length)
                                [bs[i.toNat]'hiB] := by
                            rw [List.length_take_of_le (by omega),
                              show BitVec.ofNat 64 i.toNat = i by simp]
                            unfold cell bytes; dsimp only [Ty.bytes, Ty.size, toBits, ld]
                            rw [show (8 + 7) / 8 = 1 from rfl, show 8 * 1 = 8 from rfl,
                              BitVec.setWidth_eq,
                              FC.toBytes_ofInt_ofBytes 8 1 rfl (by simp; omega),
                              List.drop_eq_getElem_cons hiB]
                            rfl
                          have hmerge : (bytes (p + 32#64) (bs.take i.toNat) ⋆
                              cell (t := i8) (p + 32#64 + i) ld) =
                              bytes (p + 32#64) (bs.take (i.toNat + 1)) := by
                            rw [hcellEq]; unfold bytes
                            rw [htake, eq_append_At (p + 32#64) (bs.take i.toNat) [bs[i.toNat]'hiB]
                              (by
                                rw [List.length_take_of_le (by omega), List.length_singleton]
                                omega)]
                          rw [show (i + (1 : BitVec 64)).toNat = i.toNat + 1 from hi1, ← hmerge,
                            show p + 32#64 + (i + (1 : BitVec 64)) = p + 32#64 + i + 1#64 by
                              bv_omega]
                          dsimp only [Floop]; framecalc using hm3
                  · have hult : i.ult byteLen = false := by simp [BitVec.ult, hilt]
                    have hiEq : i.toNat = byteLen.toNat := by omega
                    rw [hiEq, Nat.sub_self, region_zero, sep_emp, ← hbsLen, List.take_length] at hm2
                    dsimp only [Floop] at hm2
                    rw [show BitVec.ofNat 64 byteLen.toNat = byteLen by simp] at hm2
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m3 hm3
                        right
                        refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, htot_le, hcap_ac,
                          hcap16, hcap_al, hp_fit, hnone, ?_⟩
                        unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only
                        have hcat : bytes (p + 32#64) (bs ++ [0]) =
                            (bytes (p + 32#64) bs ⋆ cell (t := i8) (p + 32#64 + byteLen) 0#8) := by
                          unfold bytes
                          rw [eq_append_At (p + 32#64) bs [0] (by simp [hbsLen]; omega),
                            hbsLen, show BitVec.ofNat 64 byteLen.toNat = byteLen by simp]
                          rfl
                        rw [List.length_append, List.length_singleton, hbsLen, hcat,
                          show BitVec.ofNat 64 (byteLen.toNat + 1) = byteLen + 1#64 by
                            rw [BitVec.ofNat_add]; simp]
                        framecalc using hm3

theorem lk_string_capacity_wp (Γ : Env) :
    ∀ xs m Q X, lkStringCapacitySpec xs m Q X → Func.wp Γ lk_string_capacity.body xs m Q X := by
  dsimp [lk_string_capacity]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨cap, R, hm, hQ⟩
  unfold Func.wp lk_string_capacity_body; sym => fsteps

/-! ## 7. `XFree` Proofs -/

theorem lkCtorNumObjsSpec_xfree : lkCtorNumObjsSpec.XFree := by xfree
theorem lkCtorReleaseSpec_xfree : lkCtorReleaseSpec.XFree := by xfree
theorem lkCtorGetU16Spec_xfree : lkCtorGetU16Spec.XFree := by xfree
theorem lkCtorSetU16Spec_xfree : lkCtorSetU16Spec.XFree := by xfree
theorem lkCtorGetU32RtSpec_xfree : lkCtorGetU32RtSpec.XFree := by xfree
theorem lkCtorSetU32RtSpec_xfree : lkCtorSetU32RtSpec.XFree := by xfree
theorem lkCtorGetUsizeSpec_xfree : lkCtorGetUsizeSpec.XFree := lkCtorGetSpec_xfree
theorem lkCtorSetUsizeSpec_xfree : lkCtorSetUsizeSpec.XFree := lkCtorSetSpec_xfree
theorem lkExprDataRtSpec_xfree : lkExprDataRtSpec.XFree := by xfree
theorem lkAllocArraySpec_xfree : lkAllocArraySpec.XFree := by xfree
theorem lkArraySizeSpec_xfree : lkArraySizeSpec.XFree := by xfree
theorem lkArrayCapacitySpec_xfree : lkArrayCapacitySpec.XFree := by xfree
theorem lkArrayGetSpec_xfree : lkArrayGetSpec.XFree := by xfree
theorem lkArraySetSpec_xfree : lkArraySetSpec.XFree := by xfree
theorem lkUtf8StrlenSpec_xfree : lkUtf8StrlenSpec.XFree := by xfree
theorem lkAllocStringSpec_xfree : lkAllocStringSpec.XFree := by xfree
theorem lkMkStringFromBytesSpec_xfree : lkMkStringFromBytesSpec.XFree := by xfree
theorem lkStringCapacitySpec_xfree : lkStringCapacitySpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
