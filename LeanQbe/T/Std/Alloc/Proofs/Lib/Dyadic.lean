/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Proofs.Lib.PageDll
import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# Dyadic Partition, `dataPagesMem`, & `HeapInv.destroy` Library (`Proofs/Lib/Dyadic.lean`)

Provides spatial, structural, and dyadic arithmetic building blocks for Phase 1a (`PageBuddy`):
- `LayoutWf` address bounds, alignment, and base-0 safety (`hdrAddr ≠ 0`, `dataBase ≥ 336`)
- `pageMetaArray` append/split/replace and `region` collapse
- `dataPagesMem` single-page focus, update, all-interior collapse, and all-free collapse
- `freePagesCount`, `liveAt`, `PagesBlockWf`, `RangeUnclaimed`, `CoveredOutside`, `NoFreeBuddies`
- Dyadic XOR buddy (`pidx ^^^ span`, `pidx &&& ~~~span`) and `clz32`/`ctz32` decomposition lemmas
- `HeapInv.destroy` and `coalesced_single_block_of_pow2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Spec

public section

/-! ## 1. `SameLayout`, `LayoutWf` Accessors & Arithmetic / Base-0 Safety -/

theorem bv32_sw64_mul48 (x : BitVec 32) :
    BitVec.setWidth 64 x * 48#64 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (48 : Nat) % 2 ^ 64 = 48 from rfl,
    Nat.mul_comm]

theorem bv64_shl_small_eq {x : BitVec 32} (hx : x.toNat < 64) :
    (1#64 : BitVec 64) <<< ((BitVec.setWidth 64 x).toNat % 64) =
      1#64 <<< BitVec.ofNat 64 x.toNat := by
  have h1 : (BitVec.setWidth 64 x).toNat % 64 = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hx]
  have h2 : (BitVec.ofNat 64 x.toNat).toNat = x.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.shiftLeft_eq', h2]

theorem bv8_setWidth_eq (x : BitVec 32) : BitVec.setWidth 8 x = BitVec.ofNat 8 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])

theorem bv16_setWidth_eq (x : BitVec 32) : BitVec.setWidth 16 x = BitVec.ofNat 16 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])

theorem bv32_shl_one_eq (x : BitVec 32) : 1#32 <<< x = BitVec.ofNat 32 (1 <<< x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
      BitVec.toNat_ofNat])

theorem heapMem_update_hdr {st : HeapState} {h : BitVec 64} {hdr' : C0HeapHdr}
    {P : Mem 64 → Prop} {m : Mem 64} (hha : h = st.hdrAddr)
    (hgeom : hdr'.meta_ptr = st.hdr.meta_ptr ∧ hdr'.data_base = st.hdr.data_base ∧
      hdr'.data_end = st.hdr.data_end ∧ hdr'.num_pages = st.hdr.num_pages)
    (hm : (bytes h hdr'.toBytes ⋆
      (region st.poolBase st.prefixPad ⋆
       array (t := i32) (h + 80#64) st.buddyHeads ⋆
       array (t := i32) (h + 176#64) st.slabHeads ⋆
       cell (t := i32) (h + 268#64) st.flags ⋆
       pageMetaArray st.metaAddr st.pages ⋆
       dataPagesMem st.dataBase st.pages st.pages.length ⋆
       region st.dataEnd st.tailSlack ⋆ P)) m) :
    (heapMem { st with hdr := hdr' } ⋆ P) m := by
  let st' : HeapState := { st with hdr := hdr' }
  have hts' : st'.tailSlack = st.tailSlack := by
    unfold HeapState.tailSlack HeapState.numPages; dsimp only [st']; rw [hgeom.2.2.2]; rfl
  change (heapMem st' ⋆ P) m; unfold heapMem
  have hma' : st'.metaAddr = st.metaAddr := hgeom.1
  have hdb' : st'.dataBase = st.dataBase := hgeom.2.1
  have hde' : st'.dataEnd = st.dataEnd := hgeom.2.2.1
  rw [show st'.hdrAddr = h from hha.symm, show st'.prefixPad = st.prefixPad from rfl,
    hma', hdb', hde', hts']
  dsimp only [st']
  simp only [sep_assoc] at hm ⊢
  rw [← sep_assoc (bytes h hdr'.toBytes), sep_comm (bytes h hdr'.toBytes), sep_assoc] at hm
  exact hm

theorem layoutWf_cap_lt {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : poolBase.toNat + poolCap < 2 ^ 64 := hw.2.2.1

theorem layoutWf_numPages_le_max {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : st.numPages ≤ maxPages :=
  hw.2.2.2.2.2.2.2.2.2.1

theorem layoutWf_pages_len {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : st.pages.length = st.numPages :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem layoutWf_buddyHeads_len {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : st.buddyHeads.length = numOrders :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem layoutWf_slabHeads_len {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : st.slabHeads.length = numClasses :=
  hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem sameLayout_refl (st : HeapState) : st.SameLayout st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameLayout_symm {st st' : HeapState} (h : st.SameLayout st') : st'.SameLayout st := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm,
    h8.symm, h9.symm, h10.symm, h11.symm, h12.symm, h13.symm, h14.symm⟩

theorem sameLayout_trans {a b c : HeapState} (h1 : a.SameLayout b) (h2 : b.SameLayout c) :
    a.SameLayout c := by
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases h2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
    b12.trans a12, b13.trans a13, b14.trans a14⟩

theorem initPad_le (poolBase : BitVec 64) : initPad poolBase ≤ 16 := by
  unfold initPad; split <;> omega

theorem initPad_add_toNat {poolBase : BitVec 64}
    (hfit : poolBase.toNat + initPad poolBase < 2 ^ 64) :
    (poolBase + BitVec.ofNat 64 (initPad poolBase)).toNat =
      poolBase.toNat + initPad poolBase := by
  have hp := initPad_le poolBase
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem initPad_add_align16 {poolBase : BitVec 64}
    (hfit : poolBase.toNat + initPad poolBase < 2 ^ 64) :
    (poolBase + BitVec.ofNat 64 (initPad poolBase)).toNat % 16 = 0 := by
  rw [initPad_add_toNat hfit]
  unfold initPad
  split
  · rename_i hz; rw [hz]; decide
  · omega

theorem initPad_add_ne_zero {poolBase : BitVec 64}
    (hfit : poolBase.toNat + initPad poolBase < 2 ^ 64) :
    poolBase + BitVec.ofNat 64 (initPad poolBase) ≠ 0#64 := by
  intro hz
  have hto := congrArg BitVec.toNat hz
  rw [initPad_add_toNat hfit] at hto
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0] at hto
  unfold initPad at hto
  split at hto
  · omega
  · rename_i hne
    have hpos : 0 < poolBase.toNat := by
      cases h : poolBase.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hne
      | succ _ => omega
    omega

theorem calcNumPages_pos {poolBase : BitVec 64} {poolCap : Nat}
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap) :
    1 ≤ calcNumPages poolBase poolCap := by
  unfold calcNumPages heapBytes pageStride maxPages at *; omega

theorem calcNumPages_le_max (poolBase : BitVec 64) (poolCap : Nat) :
    calcNumPages poolBase poolCap ≤ maxPages :=
  Nat.min_le_right _ _

theorem calcNumPages_mul_le {poolBase : BitVec 64} {poolCap : Nat}
    (hmin : initPad poolBase + heapBytes + pageStride ≤ poolCap) :
    initPad poolBase + heapBytes + pageStride * calcNumPages poolBase poolCap ≤ poolCap := by
  have hle : calcNumPages poolBase poolCap ≤
      (poolCap - initPad poolBase - heapBytes) / pageStride := Nat.min_le_left _ _
  have hm := Nat.mul_le_mul_left pageStride hle
  have hdiv := Nat.mul_div_le (poolCap - initPad poolBase - heapBytes) pageStride
  unfold heapBytes pageStride at *; omega

theorem layoutWf_hdrAddr_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) :
    h.toNat = poolBase.toNat + st.prefixPad := by
  rcases hw with ⟨rfl, rfl, hcap, hmin, rfl, _⟩
  exact initPad_add_toNat (by unfold heapBytes pageStride at hmin; omega)

theorem layoutWf_hdrAddr_ne_zero {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : h ≠ 0#64 := by
  rcases hw with ⟨rfl, rfl, hcap, hmin, rfl, _⟩
  exact initPad_add_ne_zero (by unfold heapBytes pageStride at hmin; omega)

theorem layoutWf_hdrAddr_align16 {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : h.toNat % 16 = 0 := by
  rcases hw with ⟨rfl, rfl, hcap, hmin, rfl, _⟩
  exact initPad_add_align16 (by unfold heapBytes pageStride at hmin; omega)

theorem layoutWf_total_le_cap {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) :
    st.prefixPad + heapBytes + pageStride * st.numPages ≤ poolCap := by
  rcases hw with ⟨rfl, rfl, _, hmin, _, _, _, hnp, _⟩
  rw [hnp]; exact calcNumPages_mul_le hmin

theorem layoutWf_metaAddr_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) :
    st.metaAddr.toNat = h.toNat + heapBytes := by
  have hhdr := layoutWf_hdrAddr_toNat hw
  have htot := layoutWf_total_le_cap hw
  rcases hw with ⟨rfl, rfl, hcap, _, _, _, _, _, _, _, hmeta, _⟩
  unfold HeapState.metaAddr
  rw [hmeta, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold heapBytes pageStride at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem layoutWf_dataBase_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) :
    st.dataBase.toNat = h.toNat + heapBytes + metaBytes * st.numPages := by
  have hhdr := layoutWf_hdrAddr_toNat hw
  have htot := layoutWf_total_le_cap hw
  rcases hw with ⟨rfl, rfl, hcap, _, _, _, _, _, _, _, _, hdb, _⟩
  unfold HeapState.dataBase
  rw [hdb, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold heapBytes metaBytes pageStride at *
  have h48 : 48 * st.numPages ≤ 4144 * st.numPages := Nat.mul_le_mul_right _ (by decide)
  have hlt1 : 272 + 48 * st.numPages < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem layoutWf_dataEnd_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) :
    st.dataEnd.toNat = st.dataBase.toNat + pageSize * st.numPages := by
  have hhdr := layoutWf_hdrAddr_toNat hw
  have hdb := layoutWf_dataBase_toNat hw
  have htot := layoutWf_total_le_cap hw
  rcases hw with ⟨rfl, rfl, hcap, _, _, _, _, _, _, _, _, _, hde, _⟩
  unfold HeapState.dataEnd
  rw [hde, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold heapBytes metaBytes pageSize pageStride at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem layoutWf_dataBase_ge_336 {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : 336 ≤ st.dataBase.toNat := by
  have hdb := layoutWf_dataBase_toNat hw
  have hnz := layoutWf_hdrAddr_ne_zero hw
  have hal := layoutWf_hdrAddr_align16 hw
  have hge16 : 16 ≤ h.toNat := by
    have hpos : 0 < h.toNat := by
      cases hh : h.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using hh)) hnz
      | succ _ => omega
    omega
  have hnp1 : 1 ≤ st.numPages := hw.2.2.2.2.2.2.2.2.1
  unfold heapBytes metaBytes at hdb; omega

theorem layoutWf_dataBase_align16 {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) : st.dataBase.toNat % 16 = 0 := by
  have hdb := layoutWf_dataBase_toNat hw
  have hal := layoutWf_hdrAddr_align16 hw
  unfold heapBytes metaBytes at hdb; omega

theorem layoutWf_pageAddr_toNat {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx : Nat} (hp : pidx ≤ st.numPages) :
    (st.pageAddr pidx).toNat = st.dataBase.toNat + pidx * pageSize := by
  have hde := layoutWf_dataEnd_toNat hw
  have hhdr := layoutWf_hdrAddr_toNat hw
  have hdb := layoutWf_dataBase_toNat hw
  have htot := layoutWf_total_le_cap hw
  have hcap : poolBase.toNat + poolCap < 2 ^ 64 := hw.2.2.1
  have hlt : pidx * pageSize ≤ pageSize * st.numPages := by
    rw [Nat.mul_comm pidx pageSize]; exact Nat.mul_le_mul_left pageSize hp
  unfold HeapState.pageAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold heapBytes metaBytes pageSize pageStride at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pageAddr_add (st : HeapState) (pidx d : Nat) :
    st.pageAddr (pidx + d) = st.pageAddr pidx + BitVec.ofNat 64 (d * pageSize) := by
  unfold HeapState.pageAddr
  rw [Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem layoutWf_pageAddr_ne_zero {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx : Nat} (hp : pidx ≤ st.numPages) :
    st.pageAddr pidx ≠ 0#64 := by
  intro hz
  have hto := congrArg BitVec.toNat hz
  rw [layoutWf_pageAddr_toNat hw hp] at hto
  have h336 := layoutWf_dataBase_ge_336 hw
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

theorem layoutWf_pageAddr_align16 {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx : Nat} (hp : pidx ≤ st.numPages) :
    (st.pageAddr pidx).toNat % 16 = 0 := by
  rw [layoutWf_pageAddr_toNat hw hp]
  have hal := layoutWf_dataBase_align16 hw
  unfold pageSize; omega

theorem layoutWf_of_sameLayout {st st' : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hs : st'.SameLayout st)
    (hpages : st'.pages.length = st.pages.length)
    (hbh : st'.buddyHeads.length = numOrders) :
    st'.LayoutWf h poolBase poolCap := by
  have hs' := sameLayout_symm hs
  rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h16⟩
  rcases hs' with ⟨s1, s2, s3, s4, s5, s6, s7, _, _, _, s11, s12, _, _⟩
  have hnp : st'.numPages = st.numPages := by unfold HeapState.numPages; rw [s11]
  have hha : st'.hdrAddr = st.hdrAddr := by
    unfold HeapState.hdrAddr HeapState.prefixPad; rw [s1]
  exact ⟨s1.trans h1, s2.trans h2, h3, h4, h5.trans hha.symm, s3.trans h6, s4.trans h7,
    hnp.trans h8, hnp ▸ h9, hnp ▸ h10, s5.trans h11, hnp ▸ s6.trans h12, hnp ▸ s7.trans h13,
    hpages.trans (h14.trans hnp.symm), hbh, by rw [s12]; exact h16⟩

/-! ## 2. `pageMetaArray` Append, Split, Replace & Region Conversion -/

theorem pageMetaArray_nil (a : BitVec 64) : pageMetaArray a [] = emp := rfl

theorem pageMetaArray_cons (a : BitVec 64) (pm : C0PageMeta) (pms : List C0PageMeta) :
    pageMetaArray a (pm :: pms) = (pageMetaCell a pm ⋆ pageMetaArray (a + 48#64) pms) := rfl

theorem pageMetaArray_append (a : BitVec 64) (xs ys : List C0PageMeta) :
    pageMetaArray a (xs ++ ys) =
      (pageMetaArray a xs ⋆ pageMetaArray (a + BitVec.ofNat 64 (48 * xs.length)) ys) := by
  induction xs generalizing a with
  | nil => simp [pageMetaArray_nil, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, pageMetaArray_cons, pageMetaArray_cons, ih, sep_assoc,
      BitVec.add_assoc, List.length_cons, Nat.mul_succ, Nat.add_comm (48 * xs.length) 48,
      BitVec.ofNat_add]

theorem pageMetaArray_split_mul (a : BitVec 64) (xs : List C0PageMeta) (k : Nat)
    (hk : k < xs.length) :
    pageMetaArray a xs =
      (pageMetaCell (a + BitVec.ofNat 64 (48 * k)) (xs[k]'hk) ⋆
        (pageMetaArray a (xs.take k) ⋆
          pageMetaArray (a + BitVec.ofNat 64 (48 * k + 48)) (xs.drop (k + 1)))) := by
  conv => lhs; rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons hk]
  rw [pageMetaArray_append, pageMetaArray_cons, List.length_take_of_le (by omega), sep_comm_l,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pageMetaArray_split_replace_mul (a : BitVec 64) (xs : List C0PageMeta) (v : C0PageMeta)
    (k : Nat) (hk : k < xs.length) :
    pageMetaArray a (xs.set k v) =
      (pageMetaCell (a + BitVec.ofNat 64 (48 * k)) v ⋆
        (pageMetaArray a (xs.take k) ⋆
          pageMetaArray (a + BitVec.ofNat 64 (48 * k + 48)) (xs.drop (k + 1)))) := by
  simp only [List.set_eq_take_append_cons_drop, hk, ↓reduceIte]
  rw [pageMetaArray_append, pageMetaArray_cons, List.length_take_of_le (by omega), sep_comm_l,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pageMetaArray_to_region {a : BitVec 64} {xs : List C0PageMeta} {m : Mem 64}
    (hfit : 48 * xs.length ≤ 2 ^ 64) (hm : pageMetaArray a xs m) :
    region a (48 * xs.length) m := by
  induction xs generalizing a m with
  | nil => simpa [pageMetaArray_nil, region_zero] using hm
  | cons x xs ih =>
    rw [pageMetaArray_cons] at hm
    have hmul : 48 * (x :: xs).length = 48 + 48 * xs.length := by
      simp [List.length_cons, Nat.mul_succ]; omega
    rw [hmul, region_split (hmul ▸ hfit)]
    refine sep_mono2 (fun _ hx => ?_) (fun _ hxs => ih (by omega) hxs) m hm
    have hreg := bytes_to_region hx
    rwa [C0PageMeta.toBytes_length] at hreg

/-! ## 3. `dataPagesMem` Focus, Update, Init & All-Free Collapse -/

theorem dataPagesMem_focus (dataBase : BitVec 64) (pages : List C0PageMeta) :
    ∀ {n idx : Nat}, idx < n →
      dataPagesMem dataBase pages n =
        (pageMem dataBase idx (pages.getD idx default) ⋆
          dataPagesExcl dataBase pages idx n)
  | 0, _, h => nomatch h
  | n + 1, idx, h => by
    unfold dataPagesMem dataPagesExcl
    by_cases heq : n = idx
    · subst heq
      simp only [↓reduceIte, sep_emp]
      have hsame : dataPagesExcl dataBase pages n n = dataPagesMem dataBase pages n := by
        clear h
        suffices ∀ k, k ≤ n → dataPagesExcl dataBase pages n k = dataPagesMem dataBase pages k from
          this n (Nat.le_refl n)
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold dataPagesExcl dataPagesMem
          rw [ih (by omega), ite_eq_right (by omega)]
      rw [hsame, sep_comm]
    · have hlt : idx < n := by omega
      rw [dataPagesMem_focus dataBase pages hlt, ite_eq_right heq]
      ac_rfl

theorem dataPagesExcl_congr (dataBase : BitVec 64) (pages pages' : List C0PageMeta) (excl : Nat) :
    ∀ n, (∀ j, j < n → j ≠ excl →
      pageMem dataBase j (pages'.getD j default) = pageMem dataBase j (pages.getD j default)) →
      dataPagesExcl dataBase pages' excl n = dataPagesExcl dataBase pages excl n
  | 0, _ => rfl
  | n + 1, h => by
    unfold dataPagesExcl
    rw [dataPagesExcl_congr dataBase pages pages' excl n (fun j hj => h j (by omega))]
    by_cases heq : n = excl
    · simp [heq]
    · rw [ite_eq_right heq, ite_eq_right heq, h n (by omega) heq]

theorem dataPagesMem_set_same_pageMem (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx : Nat} (pm : C0PageMeta)
    (hsame : pageMem dataBase idx pm = pageMem dataBase idx (pages.getD idx default)) :
    ∀ n, dataPagesMem dataBase (pages.set idx pm) n = dataPagesMem dataBase pages n := by
  intro n
  by_cases hlt : idx < n
  · rw [dataPagesMem_focus dataBase (pages.set idx pm) hlt,
      dataPagesMem_focus dataBase pages hlt]
    have hexcl : dataPagesExcl dataBase (pages.set idx pm) idx n =
        dataPagesExcl dataBase pages idx n :=
      dataPagesExcl_congr dataBase pages (pages.set idx pm) idx n (fun j _ hne => by
        rw [getD_set_ne_pm pages hne pm])
    rw [hexcl]
    by_cases hlen : idx < pages.length
    · rw [getD_set_self_pm pages hlen pm, hsame]
    · rw [List.set_eq_of_length_le (by omega)]
  · induction n with
    | zero => rfl
    | succ n ih =>
      unfold dataPagesMem
      rw [ih (by omega), getD_set_ne_pm pages (by omega) pm]

theorem pageMem_of_interior (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (h : pm.state = pageInterior) : pageMem dataBase i pm = emp := by
  unfold pageMem pageInterior pageFree pageSlab at *; rw [h]; rfl

theorem pageMem_of_large (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (h : pm.state = pageLarge) : pageMem dataBase i pm = emp := by
  unfold pageMem pageLarge pageFree pageSlab at *; rw [h]; rfl

theorem pageMem_of_free (dataBase : BitVec 64) (i : Nat) {pm : C0PageMeta}
    (h : pm.state = pageFree) :
    pageMem dataBase i pm =
      region (dataBase + BitVec.ofNat 64 (i * pageSize))
        ((1 <<< pm.sc_or_ord.toNat) * pageSize) := by
  unfold pageMem; rw [ite_eq_left h]

theorem dataPagesMem_set_emp_to_free (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx : Nat} (hidx : idx < pages.length) (pm : C0PageMeta)
    (hold : (pages.getD idx default).state = pageInterior)
    (hnew : pm.state = pageFree) :
    dataPagesMem dataBase (pages.set idx pm) pages.length =
      (region (dataBase + BitVec.ofNat 64 (idx * pageSize))
          ((1 <<< pm.sc_or_ord.toNat) * pageSize) ⋆
        dataPagesMem dataBase pages pages.length) := by
  rw [dataPagesMem_focus dataBase (pages.set idx pm) hidx,
    dataPagesMem_focus dataBase pages hidx,
    getD_set_self_pm pages hidx pm,
    pageMem_of_free dataBase idx hnew,
    pageMem_of_interior dataBase idx hold,
    emp_sep,
    dataPagesExcl_congr dataBase pages (pages.set idx pm) idx pages.length
      (fun j _ hne => by rw [getD_set_ne_pm pages hne pm])]

theorem dataPagesMem_set_free_to_emp (dataBase : BitVec 64) (pages : List C0PageMeta)
    {idx : Nat} (hidx : idx < pages.length) (pm : C0PageMeta)
    (hold : (pages.getD idx default).state = pageFree)
    (hnew : pm.state = pageInterior) :
    dataPagesMem dataBase pages pages.length =
      (region (dataBase + BitVec.ofNat 64 (idx * pageSize))
          ((1 <<< (pages.getD idx default).sc_or_ord.toNat) * pageSize) ⋆
        dataPagesMem dataBase (pages.set idx pm) pages.length) := by
  rw [dataPagesMem_focus dataBase pages hidx,
    dataPagesMem_focus dataBase (pages.set idx pm) hidx,
    getD_set_self_pm pages hidx pm,
    pageMem_of_free dataBase idx hold,
    pageMem_of_interior dataBase idx hnew,
    emp_sep,
    dataPagesExcl_congr dataBase pages (pages.set idx pm) idx pages.length
      (fun j _ hne => by rw [getD_set_ne_pm pages hne pm])]

theorem dataPagesMem_all_interior (dataBase : BitVec 64) (pages : List C0PageMeta) :
    ∀ n, (∀ j, j < n → (pages.getD j default).state = pageInterior) →
      dataPagesMem dataBase pages n = emp
  | 0, _ => rfl
  | n + 1, h => by
    unfold dataPagesMem
    rw [dataPagesMem_all_interior dataBase pages n (fun j hj => h j (by omega)),
      pageMem_of_interior dataBase n (h n (by omega)), emp_sep]

theorem dataPagesMem_tail_interior (dataBase : BitVec 64) (pages : List C0PageMeta) (i : Nat) :
    ∀ k, i < k →
      (∀ j, i < j → j < k → (pages.getD j default).state = pageInterior) →
      dataPagesMem dataBase pages k =
        (dataPagesMem dataBase pages i ⋆ pageMem dataBase i (pages.getD i default))
  | 0, h, _ => by omega
  | k + 1, hlt, hint => by
    by_cases heq : i = k
    · subst heq; rfl
    · have hik1 : i < k := by omega
      change (dataPagesMem dataBase pages k ⋆ pageMem dataBase k (pages.getD k default)) = _
      rw [pageMem_of_interior dataBase k (hint k hik1 (by omega)), sep_emp]
      exact dataPagesMem_tail_interior dataBase pages i k hik1 (fun j h1 h2 => hint j h1 (by omega))

/-- Strong-induction collapse: when every page in `[0..n)` is covered by `pageFree` blocks,
`dataPagesMem` collapses into one contiguous `region dataBase (n * 4096)`. -/
theorem dataPagesMem_collapse_prefix (dataBase : BitVec 64) (pages : List C0PageMeta)
    (hbw : PagesBlockWf pages) (hfit : pages.length * pageSize ≤ 2 ^ 64) :
    ∀ k, k ≤ pages.length →
      (∀ i, i < k → (pages.getD i default).state ≠ pageInterior →
        (pages.getD i default).state = pageFree ∧
        i + (1 <<< (pages.getD i default).sc_or_ord.toNat) ≤ k) →
      (∀ j, j < k → PageCovered pages j) →
      dataPagesMem dataBase pages k = region dataBase (k * pageSize) := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih hkle hclosed hcov
  cases k with
  | zero => simp [dataPagesMem, region_zero]
  | succ k' =>
    obtain ⟨i, hile, hilt, hne, hlt_span⟩ := hcov k' (by omega)
    have ⟨hfree, hspan_le⟩ := hclosed i (by omega) hne
    have hsp_eq : blockSpan (pages.getD i default) =
        1 <<< (pages.getD i default).sc_or_ord.toNat := by
      unfold blockSpan; rw [ite_eq_left hfree]
    rw [hsp_eq] at hlt_span
    have hend : i + (1 <<< (pages.getD i default).sc_or_ord.toNat) = k' + 1 := by omega
    have hbw_i := (hbw i hilt).2.1 hfree
    have hint : ∀ j, i < j → j < k' + 1 → (pages.getD j default).state = pageInterior :=
      fun j h1 h2 => hbw_i.2.2.2 j h1 (by omega)
    rw [dataPagesMem_tail_interior dataBase pages i (k' + 1) (by omega) hint,
      pageMem_of_free dataBase i hfree]
    have hclosed_i : ∀ a, a < i → (pages.getD a default).state ≠ pageInterior →
        (pages.getD a default).state = pageFree ∧
        a + (1 <<< (pages.getD a default).sc_or_ord.toNat) ≤ i := by
      intro a ha hane
      have ⟨haf, _⟩ := hclosed a (by omega) hane
      refine ⟨haf, Classical.byContradiction fun hgt => ?_⟩
      exact hne (((hbw a (by omega)).2.1 haf).2.2.2 i ha (by omega))
    rw [ih i (by omega) (by omega) hclosed_i (fun j hj => hcov j (by omega))]
    have hmul_sum : i * pageSize + (1 <<< (pages.getD i default).sc_or_ord.toNat) * pageSize =
        (k' + 1) * pageSize := by
      rw [← Nat.add_mul, hend]
    exact region_merge_eq hmul_sum (by have := Nat.mul_le_mul_right pageSize hkle; omega)

/-! ## 4. `freePagesCount` Lemmas -/

private theorem sum_map_set {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (idx : Nat) (v : α), idx < xs.length →
      ((xs.set idx v).map f).sum + f (xs.getD idx v) = (xs.map f).sum + f v
  | [], _, _, h => nomatch h
  | x :: xs, 0, v, _ => by
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getD_cons_zero]; omega
  | x :: xs, idx + 1, v, h => by
    have ih := sum_map_set f xs idx v (Nat.lt_of_succ_lt_succ h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]; omega

theorem freePagesCount_set (pages : List C0PageMeta) {idx : Nat} (hidx : idx < pages.length)
    (pm : C0PageMeta) :
    freePagesCount (pages.set idx pm) +
        (if (pages.getD idx default).state = pageFree then
          1 <<< (pages.getD idx default).sc_or_ord.toNat else 0) =
      freePagesCount pages +
        (if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0) := by
  unfold freePagesCount
  have h := sum_map_set (fun p : C0PageMeta =>
    if p.state = pageFree then 1 <<< p.sc_or_ord.toNat else 0) pages idx pm hidx
  have hgd : pages.getD idx pm = pages.getD idx default := by
    simp [List.getD_eq_getElem?_getD, hidx]
  rwa [hgd] at h

theorem freePagesCount_all_interior :
    ∀ (pages : List C0PageMeta),
      (∀ i, i < pages.length → (pages.getD i default).state = pageInterior) →
      freePagesCount pages = 0
  | [], _ => rfl
  | p :: ps, h => by
    have hp : p.state = pageInterior := h 0 (by simp)
    have hne : p.state ≠ pageFree := by rw [hp]; decide
    unfold freePagesCount
    simp only [List.map_cons, List.sum_cons, ite_eq_right hne, Nat.zero_add]
    exact freePagesCount_all_interior ps (fun i hi => by
      simpa using h (i + 1) (by simp; omega))

private theorem sum_map_take_append (pages : List C0PageMeta) (i k : Nat) (hik : i < k)
    (hkle : k ≤ pages.length)
    (hint : ∀ j, i < j → j < k → (pages.getD j default).state = pageInterior) :
    ((pages.take k).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum =
      ((pages.take i).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum +
        (if (pages.getD i default).state = pageFree then
          1 <<< (pages.getD i default).sc_or_ord.toNat else 0) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have htake : pages.take (k + 1) = pages.take k ++ [pages[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases heq : i = k
    · subst heq; rw [getD_eq_getElem_pm pages (by omega)]
    · have hik' : i < k := by omega
      have hstate : (pages[k]'(by omega)).state = pageInterior := by
        rw [← getD_eq_getElem_pm pages (by omega)]; exact hint k hik' (by omega)
      have hne : (pages[k]'(by omega)).state ≠ pageFree := by rw [hstate]; decide
      rw [ite_eq_right hne, Nat.add_zero]
      exact ih hik' (by omega) (fun j h1 h2 => hint j h1 (by omega))

/-- When every page in `pages` is covered by `pageFree` blocks,
`freePagesCount pages = pages.length`. -/
theorem freePagesCount_eq_length_of_all_free (pages : List C0PageMeta)
    (hbw : PagesBlockWf pages) (hcov : AllPagesCovered pages)
    (honly : ∀ i, i < pages.length → (pages.getD i default).state ≠ pageLarge ∧
      (pages.getD i default).state ≠ pageSlab) :
    freePagesCount pages = pages.length := by
  suffices hpref : ∀ k, k ≤ pages.length →
      (∀ i, i < k → (pages.getD i default).state ≠ pageInterior →
        (pages.getD i default).state = pageFree ∧
        i + (1 <<< (pages.getD i default).sc_or_ord.toNat) ≤ k) →
      (∀ j, j < k → PageCovered pages j) →
      ((pages.take k).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum = k by
    have hfull := hpref pages.length (Nat.le_refl _) (fun i hi hne => by
      have hle := (hbw i hi).1
      have ⟨hnl, hns⟩ := honly i hi
      have hfree : (pages.getD i default).state = pageFree := by
        unfold pageInterior pageFree pageLarge pageSlab at *; bv_omega
      exact ⟨hfree, ((hbw i hi).2.1 hfree).2.2.1⟩) (fun j hj => (hcov j hj).elim False.elim id)
    simpa [freePagesCount, List.take_length] using hfull
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih hkle hclosed hcovk
  cases k with
  | zero => simp
  | succ k' =>
    obtain ⟨i, hile, hilt, hne, hlt_span⟩ := hcovk k' (by omega)
    have ⟨hfree, hspan_le⟩ := hclosed i (by omega) hne
    have hsp_eq : blockSpan (pages.getD i default) =
        1 <<< (pages.getD i default).sc_or_ord.toNat := by
      unfold blockSpan; rw [ite_eq_left hfree]
    rw [hsp_eq] at hlt_span
    have hend : i + (1 <<< (pages.getD i default).sc_or_ord.toNat) = k' + 1 := by omega
    have hint : ∀ j, i < j → j < k' + 1 → (pages.getD j default).state = pageInterior :=
      fun j h1 h2 => ((hbw i hilt).2.1 hfree).2.2.2 j h1 (by omega)
    rw [sum_map_take_append pages i (k' + 1) (by omega) hkle hint, ite_eq_left hfree]
    have hclosed_i : ∀ a, a < i → (pages.getD a default).state ≠ pageInterior →
        (pages.getD a default).state = pageFree ∧
        a + (1 <<< (pages.getD a default).sc_or_ord.toNat) ≤ i := by
      intro a ha hane
      have ⟨haf, _⟩ := hclosed a (by omega) hane
      refine ⟨haf, Classical.byContradiction fun hgt => ?_⟩
      exact hne (((hbw a (by omega)).2.1 haf).2.2.2 i ha (by omega))
    rw [ih i (by omega) (by omega) hclosed_i (fun j hj => hcovk j (by omega)), hend]

/-! ## 5. `liveAt` Lemmas & `HeapInv.destroy` -/

theorem liveAt_congr {st st' : HeapState} (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    (hpm : ∀ i, i < st.pages.length →
      (st'.pages.getD i default).state = (st.pages.getD i default).state ∧
      (st'.pages.getD i default).sc_or_ord = (st.pages.getD i default).sc_or_ord ∧
      (st'.pages.getD i default).run_pages = (st.pages.getD i default).run_pages ∧
      (st'.pages.getD i default).bm = (st.pages.getD i default).bm) :
    st'.liveAt = st.liveAt := by
  funext p
  unfold HeapState.liveAt
  rw [hdb, hde]
  split
  · dsimp only
    by_cases hp : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length
    · have hp' : (p.toNat - st.dataBase.toNat) >>> pageShift < st'.pages.length := by omega
      rw [List.getElem?_eq_getElem hp', List.getElem?_eq_getElem hp]
      dsimp only
      have ⟨hs, hsc, hrp, hbm⟩ := hpm _ hp
      rw [getD_eq_getElem_pm st'.pages hp', getD_eq_getElem_pm st.pages hp] at hs hsc hrp hbm
      simp only [hs, hsc, hrp, C0PageMeta.isSlotFree, hbm]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

theorem liveAt_eq_of_set_nonlive {st st' : HeapState} {idx : Nat}
    (hdb : st'.dataBase = st.dataBase) (hde : st'.dataEnd = st.dataEnd)
    (hlen : st'.pages.length = st.pages.length)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (h1 : (st.pages.getD idx default).state ≠ pageLarge ∧
      (st.pages.getD idx default).state ≠ pageSlab)
    (h2 : (st'.pages.getD idx default).state ≠ pageLarge ∧
      (st'.pages.getD idx default).state ≠ pageSlab) :
    st'.liveAt = st.liveAt := by
  funext p
  unfold HeapState.liveAt
  rw [hdb, hde]
  split
  · dsimp only
    by_cases hp : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length
    · have hp' : (p.toNat - st.dataBase.toNat) >>> pageShift < st'.pages.length := by omega
      rw [List.getElem?_eq_getElem hp', List.getElem?_eq_getElem hp]
      dsimp only
      by_cases heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx
      · have h1' : (st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]'hp).state ≠ pageLarge ∧
            (st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]'hp).state ≠ pageSlab := by
          rw [← getD_eq_getElem_pm st.pages hp, heq]; exact h1
        have h2' : (st'.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]'hp').state ≠ pageLarge ∧
            (st'.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]'hp').state ≠ pageSlab := by
          rw [← getD_eq_getElem_pm st'.pages hp', heq]; exact h2
        simp only [h1'.1, h1'.2, h2'.1, h2'.2, false_and, ↓reduceIte]
      · have ⟨hs, hsc, hrp, hbm⟩ := hother _ hp heq
        rw [getD_eq_getElem_pm st'.pages hp', getD_eq_getElem_pm st.pages hp] at hs hsc hrp hbm
        simp only [hs, hsc, hrp, C0PageMeta.isSlotFree, hbm]
        rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

theorem pageAddr_decode {st : HeapState} {h poolBase : BitVec 64} {poolCap idx : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hidx : idx < st.numPages) :
    st.dataBase.toNat ≤ (st.pageAddr idx).toNat ∧
    (st.pageAddr idx).toNat < st.dataEnd.toNat ∧
    ((st.pageAddr idx).toNat - st.dataBase.toNat) >>> pageShift = idx ∧
    ((st.pageAddr idx).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
  have hpa := layoutWf_pageAddr_toNat hw (Nat.le_of_lt hidx)
  have hde := layoutWf_dataEnd_toNat hw
  have hoff : (st.pageAddr idx).toNat - st.dataBase.toNat = idx * 4096 := by
    rw [hpa]; unfold pageSize; omega
  refine ⟨by rw [hpa]; omega, by rw [hpa, hde]; unfold pageSize; omega,
    by rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega, ?_⟩
  rw [hoff]; unfold pageMask
  rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem pageAddr_ne_po {st : HeapState} {h poolBase : BitVec 64} {poolCap idx : Nat}
    {p : BitVec 64} (hw : st.LayoutWf h poolBase poolCap) (hidx : idx < st.numPages)
    (hrange : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat)
    (hpeq : p ≠ st.pageAddr idx) (heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx) :
    (p.toNat - st.dataBase.toNat) &&& pageMask ≠ 0 := fun hpo0 => hpeq (BitVec.eq_of_toNat_eq (by
  have hpa := layoutWf_pageAddr_toNat hw (Nat.le_of_lt hidx)
  have hdiv : (p.toNat - st.dataBase.toNat) / 4096 = idx := by
    rwa [Nat.shiftRight_eq_div_pow] at heq
  have hmod : (p.toNat - st.dataBase.toNat) % 4096 = 0 := by
    unfold pageMask at hpo0
    rwa [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hpo0
  rw [hpa]; unfold pageSize; omega))

theorem liveAt_pageAddr_of_nonlive {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) {pidx : Nat} (hp : pidx < st.numPages)
    (hnl : (st.pages.getD pidx default).state ≠ pageLarge)
    (hns : (st.pages.getD pidx default).state ≠ pageSlab) :
    st.liveAt (st.pageAddr pidx) = none := by
  have hplen := layoutWf_pages_len hw
  have ⟨h1, h2, hidx_eq, _⟩ := pageAddr_decode hw hp
  have hp' : pidx < st.pages.length := by omega
  unfold HeapState.liveAt
  rw [ite_eq_left ⟨h1, h2⟩]; dsimp only
  rw [hidx_eq, List.getElem?_eq_getElem hp']
  rw [getD_eq_getElem_pm st.pages hp'] at hnl hns
  simp only [hnl, hns, false_and, ↓reduceIte]

theorem liveAt_set_large {st st' : HeapState} {h poolBase : BitVec 64} {poolCap cap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx : Nat} (hidx : idx < st.numPages)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hnew_s : (st'.pages.getD idx default).state = pageLarge)
    (hnew_r : (st'.pages.getD idx default).run_pages.toNat = cap)
    (hold_nl : (st.pages.getD idx default).state ≠ pageLarge)
    (hold_ns : (st.pages.getD idx default).state ≠ pageSlab) :
    st'.liveAt = st.liveAt.insert (st.pageAddr idx) (cap * pageSize) := by
  have hplen := layoutWf_pages_len hw; have hde_nat := layoutWf_dataEnd_toNat hw
  funext p; unfold AllocMap.insert HeapState.liveAt; rw [hdb, hde]
  by_cases hpeq : p = st.pageAddr idx
  · subst hpeq; have ⟨h1, h2, hidx_eq, hpo_eq⟩ := pageAddr_decode hw hidx
    have hidx' : idx < st'.pages.length := by omega
    rw [ite_eq_left rfl, ite_eq_left ⟨h1, h2⟩]; dsimp only
    rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem hidx']
    rw [getD_eq_getElem_pm st'.pages hidx'] at hnew_s hnew_r
    simp only [hnew_s, hnew_r, and_self, ↓reduceIte]
  · rw [ite_eq_right hpeq]; split
    · rename_i hrange; dsimp only
      have hp_lt : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length := by
        rw [Nat.shiftRight_eq_div_pow]; unfold pageShift pageSize at *; omega
      have hp_lt' : (p.toNat - st.dataBase.toNat) >>> pageShift < st'.pages.length := by omega
      rw [List.getElem?_eq_getElem hp_lt', List.getElem?_eq_getElem hp_lt]; dsimp only
      by_cases heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx
      · have hpo_ne := pageAddr_ne_po hw hidx hrange hpeq heq
        rw [← getD_eq_getElem_pm st'.pages hp_lt', ← getD_eq_getElem_pm st.pages hp_lt, heq]
        simp only [hnew_s, hpo_ne, show pageLarge ≠ pageSlab by decide, hold_nl, hold_ns,
          and_false, ↓reduceIte]
      · have ⟨hs, hsc, hrp, hbm⟩ := hother _ hp_lt heq
        rw [getD_eq_getElem_pm st'.pages hp_lt',
          getD_eq_getElem_pm st.pages hp_lt] at hs hsc hrp hbm
        simp only [hs, hsc, hrp, C0PageMeta.isSlotFree, hbm]; rfl
    · rfl

theorem liveAt_clear_to_interior {st st' : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hw : st.LayoutWf h poolBase poolCap) (hdb : st'.dataBase = st.dataBase)
    (hde : st'.dataEnd = st.dataEnd) (hlen : st'.pages.length = st.pages.length)
    {idx : Nat} (hidx : idx < st.numPages)
    (hother : ∀ j, j < st.pages.length → j ≠ idx →
      (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
      (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
      (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
      (st'.pages.getD j default).bm = (st.pages.getD j default).bm)
    (hold_ns : (st.pages.getD idx default).state ≠ pageSlab)
    (hnew_int : (st'.pages.getD idx default).state = pageInterior) :
    st'.liveAt = st.liveAt.erase (st.pageAddr idx) := by
  have hplen := layoutWf_pages_len hw; have hde_nat := layoutWf_dataEnd_toNat hw
  funext p; unfold AllocMap.erase HeapState.liveAt; rw [hdb, hde]
  by_cases hpeq : p = st.pageAddr idx
  · subst hpeq; have ⟨h1, h2, hidx_eq, _⟩ := pageAddr_decode hw hidx
    have hidx' : idx < st'.pages.length := by omega
    rw [ite_eq_left rfl, ite_eq_left ⟨h1, h2⟩]; dsimp only
    rw [hidx_eq, List.getElem?_eq_getElem hidx', ← getD_eq_getElem_pm st'.pages hidx']
    simp only [hnew_int, show pageInterior ≠ pageLarge by decide,
      show pageInterior ≠ pageSlab by decide,
      false_and, ↓reduceIte]
  · rw [ite_eq_right hpeq]; split
    · rename_i hrange; dsimp only
      have hp_lt : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length := by
        rw [Nat.shiftRight_eq_div_pow]; unfold pageShift pageSize at *; omega
      have hp_lt' : (p.toNat - st.dataBase.toNat) >>> pageShift < st'.pages.length := by omega
      rw [List.getElem?_eq_getElem hp_lt', List.getElem?_eq_getElem hp_lt]; dsimp only
      by_cases heq : (p.toNat - st.dataBase.toNat) >>> pageShift = idx
      · have hpo_ne := pageAddr_ne_po hw hidx hrange hpeq heq
        rw [← getD_eq_getElem_pm st'.pages hp_lt', ← getD_eq_getElem_pm st.pages hp_lt, heq]
        simp only [hnew_int, show pageInterior ≠ pageLarge by decide,
          show pageInterior ≠ pageSlab by decide, hpo_ne, hold_ns, and_false, ↓reduceIte]
      · have ⟨hs, hsc, hrp, hbm⟩ := hother _ hp_lt heq
        rw [getD_eq_getElem_pm st'.pages hp_lt',
          getD_eq_getElem_pm st.pages hp_lt] at hs hsc hrp hbm
        simp only [hs, hsc, hrp, C0PageMeta.isSlotFree, hbm]; rfl
    · rfl

private theorem slab_slot_fits_page : ∀ sc : Fin 23,
    0 < slabStride sc.val ∧ slabCount sc.val * slabStride sc.val ≤ 4096 := by
  decide

/-- When `liveAt = AllocMap.empty`, no page is `pageLarge` or `pageSlab`. -/
theorem all_nonlive_of_liveAt_empty {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hwf : st.Wf h poolBase poolCap) (hempty : st.liveAt = AllocMap.empty) :
    ∀ i, i < st.pages.length →
      (st.pages.getD i default).state ≠ pageLarge ∧
      (st.pages.getD i default).state ≠ pageSlab := by
  have hlay := hwf.1
  have hbw := hwf.2.1.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hde := layoutWf_dataEnd_toNat hlay
  intro i hi
  have hi_np : i < st.numPages := by omega
  constructor
  · intro hlg
    have hval : st.liveAt (st.pageAddr i) = none := by rw [hempty]; rfl
    have hpa := layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hi_np)
    unfold HeapState.liveAt at hval
    have hrange : st.dataBase.toNat ≤ (st.pageAddr i).toNat ∧
        (st.pageAddr i).toNat < st.dataEnd.toNat := by
      rw [hpa, hde]; unfold pageSize; omega
    rw [ite_eq_left hrange] at hval
    dsimp only at hval
    have hoff : (st.pageAddr i).toNat - st.dataBase.toNat = i * 4096 := by
      rw [hpa]; unfold pageSize; omega
    have hidx_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) >>> pageShift = i := by
      rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
    have hpo_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
      rw [hoff]; unfold pageMask
      have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem hi] at hval
    rw [getD_eq_getElem_pm st.pages hi] at hlg
    simp only [hlg, and_self, ↓reduceIte] at hval
    nomatch hval
  · intro hslab
    have hslabWf := (hbw i hi).2.2.2 hslab
    rcases hslabWf with ⟨hsc, _, ⟨s, hs_lt, hs_false⟩, _⟩
    have ⟨hstr_pos, hstr_fit⟩ := slab_slot_fits_page ⟨_, hsc⟩
    dsimp only at hstr_pos hstr_fit
    let sc := (st.pages.getD i default).sc_or_ord.toNat
    let stride := slabStride sc
    have hpo_lt : s * stride < 4096 := by
      have h1 : (s + 1) * stride ≤ slabCount sc * stride := Nat.mul_le_mul_right stride hs_lt
      rw [Nat.succ_mul] at h1
      change s * stride + stride ≤ slabCount sc * stride at h1
      have h2 : slabCount sc * stride ≤ 4096 := hstr_fit
      have h3 : 0 < stride := hstr_pos
      omega
    let p : BitVec 64 := st.dataBase + BitVec.ofNat 64 (i * 4096 + s * stride)
    have hp_toNat : p.toNat = st.dataBase.toNat + i * 4096 + s * stride := by
      have hdb := layoutWf_dataBase_toNat hlay
      have hhdr := layoutWf_hdrAddr_toNat hlay
      have htot := layoutWf_total_le_cap hlay
      have hcap := hlay.2.2.1
      have hlt64 : i * 4096 + s * stride < pageSize * st.numPages := by
        unfold pageSize; omega
      dsimp only [p]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold heapBytes metaBytes pageSize pageStride at *
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hval : st.liveAt p = none := by rw [hempty]; rfl
    unfold HeapState.liveAt at hval
    have hrange : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat := by
      rw [hp_toNat, hde]; unfold pageSize; omega
    rw [ite_eq_left hrange] at hval
    dsimp only at hval
    have hoff : p.toNat - st.dataBase.toNat = i * 4096 + s * stride := by omega
    have hidx_eq : (p.toNat - st.dataBase.toNat) >>> pageShift = i := by
      rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
    have hpo_eq : (p.toNat - st.dataBase.toNat) &&& pageMask = s * stride := by
      rw [hoff]; unfold pageMask
      have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem hi] at hval
    have hgd := getD_eq_getElem_pm st.pages hi
    have hnl : (st.pages[i]'hi).state ≠ pageLarge := by rw [← hgd, hslab]; decide
    have hsl : (st.pages[i]'hi).state = pageSlab := by rwa [← hgd]
    have hmod0 : (s * stride) % slabStride sc = 0 := Nat.mul_mod_left s (slabStride sc)
    have hdiv_eq : (s * stride) / slabStride sc = s := Nat.mul_div_cancel s hstr_pos
    have hfree_f : (st.pages[i]'hi).isSlotFree s = false := by
      unfold C0PageMeta.isSlotFree; rwa [← hgd]
    have hsc_eq : (st.pages[i]'hi).sc_or_ord.toNat = sc := by rw [← hgd]
    have hs_lt' : s < slabCount sc := hs_lt
    simp only [hsl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hsc_eq,
      hmod0, hdiv_eq, hs_lt', hfree_f, Bool.not_false, and_self] at hval
    nomatch hval

/-- Pure-Lean teardown: when `live = AllocMap.empty`, `HeapInv` collapses back to raw
`region poolBase poolCap`. -/
theorem HeapInv.destroy {h poolBase : BitVec 64} {poolCap : Nat} {m : Mem 64}
    (hm : HeapInv h poolBase poolCap AllocMap.empty m) :
    region poolBase poolCap m := by
  rcases hm with ⟨st, hwf, hempty, hmem⟩
  have hlay := hwf.1
  have hbw := hwf.2.1.1
  have hcov := hwf.2.2.1
  have hnonlive := all_nonlive_of_liveAt_empty hwf hempty
  have hhdr := layoutWf_hdrAddr_toNat hlay
  have htot := layoutWf_total_le_cap hlay
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbh : st.buddyHeads.length = numOrders := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsh : st.slabHeads.length = numClasses := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcap64 : poolCap ≤ 2 ^ 64 := by have := hlay.2.2.1; omega
  have hdata_eq : dataPagesMem st.dataBase st.pages st.pages.length =
      region st.dataBase (st.numPages * pageSize) := by
    rw [dataPagesMem_collapse_prefix st.dataBase st.pages hbw
      (by unfold pageSize pageStride heapBytes at *; omega) st.pages.length (Nat.le_refl _)
      (fun i hi hne => by
        have hle := (hbw i hi).1
        have ⟨hnl, hns⟩ := hnonlive i hi
        have hf : (st.pages.getD i default).state = pageFree := by
          unfold pageInterior pageFree pageLarge pageSlab at *; bv_omega
        exact ⟨hf, ((hbw i hi).2.1 hf).2.2.1⟩)
      (fun j hj => (hcov j hj).elim False.elim id), hplen]
  unfold heapMem at hmem
  rw [hdata_eq] at hmem
  have hhdr_reg : ∀ m1, bytes st.hdrAddr st.hdr.toBytes m1 → region st.hdrAddr 80 m1 := by
    intro m1 h1; have r := bytes_to_region h1; rwa [C0HeapHdr.toBytes_length] at r
  have hbh_reg : ∀ m1, array (t := i32) (st.hdrAddr + 80#64) st.buddyHeads m1 →
      region (st.hdrAddr + 80#64) 96 m1 := by
    intro m1 h1
    have hb := array_eq_bytesOf (t := i32) (st.hdrAddr + 80#64) st.buddyHeads
      (by simp [Ty.bytes, Ty.size, i32, hbh, numOrders]) h1
    have r := bytes_to_region hb.symm
    rwa [bytesOf_length, show i32.bytes = 4 from rfl, hbh] at r
  have hsh_reg : ∀ m1, array (t := i32) (st.hdrAddr + 176#64) st.slabHeads m1 →
      region (st.hdrAddr + 176#64) 92 m1 := by
    intro m1 h1
    have hb := array_eq_bytesOf (t := i32) (st.hdrAddr + 176#64) st.slabHeads
      (by simp [Ty.bytes, Ty.size, i32, hsh, numClasses]) h1
    have r := bytes_to_region hb.symm
    rwa [bytesOf_length, show i32.bytes = 4 from rfl, hsh] at r
  have hfl_reg : ∀ m1, cell (t := i32) (st.hdrAddr + 268#64) st.flags m1 →
      region (st.hdrAddr + 268#64) 4 m1 := fun _ h1 => cell_to_region (b := 4) h1
  have hpm_reg : ∀ m1, pageMetaArray st.metaAddr st.pages m1 →
      region st.metaAddr (48 * st.numPages) m1 := fun _ h1 => by
    have r := pageMetaArray_to_region (by unfold pageStride at htot; omega) h1
    rwa [hplen] at r
  have hpool : st.poolBase = poolBase := hlay.1
  have hcap_eq : st.poolCap = poolCap := hlay.2.1
  have hha : h = st.hdrAddr := hlay.2.2.2.2.1
  have hmeta_eq : st.metaAddr = st.hdrAddr + 272#64 := by
    unfold HeapState.metaAddr; rw [hlay.2.2.2.2.2.2.2.2.2.2.1, hha]; rfl
  have hdb_eq : st.dataBase = st.hdrAddr + BitVec.ofNat 64 (272 + 48 * st.numPages) := by
    unfold HeapState.dataBase; rw [hlay.2.2.2.2.2.2.2.2.2.2.2.1, hha]; rfl
  have hde_eq : st.dataEnd = st.hdrAddr + BitVec.ofNat 64 (272 + 4144 * st.numPages) := by
    unfold HeapState.dataEnd; rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.1, hha]; rfl
  have hreg_all :
      (region st.poolBase st.prefixPad ⋆
       region st.hdrAddr 80 ⋆
       region (st.hdrAddr + 80#64) 96 ⋆
       region (st.hdrAddr + 176#64) 92 ⋆
       region (st.hdrAddr + 268#64) 4 ⋆
       region st.metaAddr (48 * st.numPages) ⋆
       region st.dataBase (st.numPages * pageSize) ⋆
       region st.dataEnd st.tailSlack) m := by
    have hmem_r :
        (region st.poolBase st.prefixPad ⋆
          (bytes st.hdrAddr st.hdr.toBytes ⋆
            (array (t := i32) (st.hdrAddr + 80#64) st.buddyHeads ⋆
              (array (t := i32) (st.hdrAddr + 176#64) st.slabHeads ⋆
                (cell (t := i32) (st.hdrAddr + 268#64) st.flags ⋆
                  (pageMetaArray st.metaAddr st.pages ⋆
                    (region st.dataBase (st.numPages * pageSize) ⋆
                      region st.dataEnd st.tailSlack))))))) m :=
      sep_cast hmem (by ac_rfl)
    have h1 :
        (region st.poolBase st.prefixPad ⋆
          (region st.hdrAddr 80 ⋆
            (region (st.hdrAddr + 80#64) 96 ⋆
              (region (st.hdrAddr + 176#64) 92 ⋆
                (region (st.hdrAddr + 268#64) 4 ⋆
                  (region st.metaAddr (48 * st.numPages) ⋆
                    (region st.dataBase (st.numPages * pageSize) ⋆
                      region st.dataEnd st.tailSlack))))))) m :=
      sep_mono_r
        (sep_mono2 hhdr_reg
          (sep_mono2 hbh_reg
            (sep_mono2 hsh_reg
              (sep_mono2 hfl_reg
                (sep_mono2 hpm_reg (fun _ hx => hx)))))) hmem_r
    exact sep_cast h1 (by ac_rfl)
  rw [hmeta_eq, hdb_eq, hde_eq] at hreg_all
  have hmerge1 :
      (region st.hdrAddr 80 ⋆ region (st.hdrAddr + 80#64) 96) = region st.hdrAddr 176 :=
    region_merge_eq rfl (by decide)
  have hmerge2 :
      (region st.hdrAddr 176 ⋆ region (st.hdrAddr + 176#64) 92) = region st.hdrAddr 268 :=
    region_merge_eq rfl (by decide)
  have hmerge3 :
      (region st.hdrAddr 268 ⋆ region (st.hdrAddr + 268#64) 4) = region st.hdrAddr 272 :=
    region_merge_eq rfl (by decide)
  have hmerge4 :
      (region st.hdrAddr 272 ⋆ region (st.hdrAddr + 272#64) (48 * st.numPages)) =
        region st.hdrAddr (272 + 48 * st.numPages) :=
    region_merge_eq rfl (by unfold heapBytes pageStride at htot; omega)
  have hmerge5 :
      (region st.hdrAddr (272 + 48 * st.numPages) ⋆
        region (st.hdrAddr + BitVec.ofNat 64 (272 + 48 * st.numPages)) (st.numPages * pageSize)) =
        region st.hdrAddr (272 + 4144 * st.numPages) :=
    region_merge_eq (by unfold pageSize; omega) (by unfold heapBytes pageStride at htot; omega)
  have hmerge6 :
      (region st.hdrAddr (272 + 4144 * st.numPages) ⋆
        region (st.hdrAddr + BitVec.ofNat 64 (272 + 4144 * st.numPages)) st.tailSlack) =
        region st.hdrAddr (poolCap - st.prefixPad) :=
    region_merge_eq (by unfold HeapState.tailSlack heapBytes pageStride at *; omega) (by omega)
  have hmerge7 :
      (region st.poolBase st.prefixPad ⋆
        region (st.poolBase + BitVec.ofNat 64 st.prefixPad) (poolCap - st.prefixPad)) =
        region st.poolBase poolCap :=
    region_merge_eq (by unfold heapBytes pageStride at htot; omega) hcap64
  have hstep := sep_cast hreg_all (by ac_rfl :
    (region st.poolBase st.prefixPad ⋆
     region st.hdrAddr 80 ⋆
     region (st.hdrAddr + 80#64) 96 ⋆
     region (st.hdrAddr + 176#64) 92 ⋆
     region (st.hdrAddr + 268#64) 4 ⋆
     region (st.hdrAddr + 272#64) (48 * st.numPages) ⋆
     region (st.hdrAddr + BitVec.ofNat 64 (272 + 48 * st.numPages)) (st.numPages * pageSize) ⋆
     region (st.hdrAddr + BitVec.ofNat 64 (272 + 4144 * st.numPages)) st.tailSlack) =
    (region st.poolBase st.prefixPad ⋆
      ((((((region st.hdrAddr 80 ⋆ region (st.hdrAddr + 80#64) 96) ⋆
          region (st.hdrAddr + 176#64) 92) ⋆
          region (st.hdrAddr + 268#64) 4) ⋆
          region (st.hdrAddr + 272#64) (48 * st.numPages)) ⋆
          region (st.hdrAddr + BitVec.ofNat 64 (272 + 48 * st.numPages)) (st.numPages * pageSize)) ⋆
          region (st.hdrAddr + BitVec.ofNat 64 (272 + 4144 * st.numPages)) st.tailSlack)))
  rw [hmerge1, hmerge2, hmerge3, hmerge4, hmerge5, hmerge6] at hstep
  unfold HeapState.hdrAddr at hstep
  rw [hmerge7, hpool] at hstep
  exact hstep

/-! ## 6. Dyadic Arithmetic, XOR Buddy, & `clz32`/`ctz32` Decomposition -/

theorem shiftLeft_one_eq_pow (k : Nat) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem nat_xor_one_eq (q : Nat) :
    q ^^^ 1 = if q % 2 = 0 then q + 1 else q - 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor]
  cases b with
  | zero =>
    rw [show Nat.testBit 1 0 = true from rfl]
    simp only [Nat.testBit_zero]
    by_cases hpar : q % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have h1 : (q + 1) % 2 = 1 := by omega
      simp [h1]
    · simp only [hpar, ↓reduceIte]
      have h1 : q % 2 = 1 := by omega
      have h2 : (q - 1) % 2 = 0 := by omega
      simp [h1, h2]
  | succ b =>
    rw [show Nat.testBit 1 (b + 1) = false from by
      apply Nat.testBit_lt_two_pow
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ b + 1); omega]
    simp only [Bool.bne_false, Nat.testBit_succ]
    have hdiv : (if q % 2 = 0 then q + 1 else q - 1) / 2 = q / 2 := by split <;> omega
    rw [hdiv]

private theorem nat_shiftLeft_xor (a b k : Nat) :
    (a <<< k) ^^^ (b <<< k) = (a ^^^ b) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i <;> simp [hi]

private theorem nat_shiftLeft_and (a b k : Nat) :
    (a <<< k) &&& (b <<< k) = (a &&& b) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i <;> simp [hi]

/-- Core XOR buddy identity for aligned dyadic index `pidx` (`2^ord ∣ pidx`, `ord < 23`). -/
theorem dyadic_xor_buddy {pidx ord : Nat} (hord : ord + 1 < numOrders)
    (halign : pidx % (1 <<< ord) = 0) :
    let span := 1 <<< ord
    let buddy := pidx ^^^ span
    let root := pidx &&& (2 ^ 32 - 1 - span)
    buddy % span = 0 ∧
    buddy ≠ pidx ∧
    (pidx < 2 ^ 32 →
      root % (1 <<< (ord + 1)) = 0 ∧
      ((pidx = root ∧ buddy = root + span) ∨ (buddy = root ∧ pidx = root + span))) := by
  dsimp only
  have hsp : 1 <<< ord = 2 ^ ord := shiftLeft_one_eq_pow ord
  have hsp1 : 1 <<< (ord + 1) = 2 * 2 ^ ord := by
    rw [shiftLeft_one_eq_pow, Nat.pow_succ, Nat.mul_comm]
  have hord23 : ord < 23 := by unfold numOrders at hord; omega
  have hpow_pos : 0 < 2 ^ ord := Nat.two_pow_pos ord
  have hq_mul : pidx = (pidx / 2 ^ ord) * 2 ^ ord := by
    have := Nat.div_add_mod' pidx (2 ^ ord); rw [hsp] at halign; omega
  have hq_shl : pidx = (pidx / 2 ^ ord) <<< ord := by
    rw [Nat.shiftLeft_eq]; exact hq_mul
  have hbuddy_shl : pidx ^^^ (1 <<< ord) = ((pidx / 2 ^ ord) ^^^ 1) <<< ord := by
    conv => lhs; rw [hq_shl]
    exact nat_shiftLeft_xor _ 1 ord
  have hbuddy_eq : pidx ^^^ (1 <<< ord) =
      if (pidx / 2 ^ ord) % 2 = 0 then pidx + 2 ^ ord else pidx - 2 ^ ord := by
    rw [hbuddy_shl, nat_xor_one_eq]
    by_cases hpar : (pidx / 2 ^ ord) % 2 = 0
    · simp only [hpar, ↓reduceIte, Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, ← hq_mul]
    · simp only [hpar, ↓reduceIte, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← hq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbuddy_shl, hsp, Nat.shiftLeft_eq]; exact Nat.mul_mod_left _ _
  · rw [hbuddy_eq]
    by_cases hpar : (pidx / 2 ^ ord) % 2 = 0
    · simp only [hpar, ↓reduceIte]; omega
    · simp only [hpar, ↓reduceIte]
      have hq_pos : 0 < pidx / 2 ^ ord := by
        generalize pidx / 2 ^ ord = q at hpar ⊢; omega
      have hge_pow : 2 ^ ord ≤ pidx := by
        rw [hq_mul]; exact Nat.le_mul_of_pos_left _ hq_pos
      omega
  · intro hlt32
    have hpow_lt32 : 2 ^ ord < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hroot_bv : BitVec.ofNat 32 (pidx &&& (2 ^ 32 - 1 - (1 <<< ord))) =
        BitVec.ofNat 32 (if (pidx / 2 ^ ord) % 2 = 0 then pidx else pidx - 2 ^ ord) := by
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      have hmask_not : BitVec.ofNat 32 (2 ^ 32 - 1 - (1 <<< ord)) =
          ~~~(BitVec.ofNat 32 (1 <<< ord)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hsp,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hlsb_mask : (2 ^ 32 - 1 - (1 <<< ord)).testBit b = decide (b ≠ ord) := by
        have hg := congrArg (fun v : BitVec 32 => v.getLsbD b) hmask_not
        simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_not, hb, decide_true, Bool.true_and,
          hsp, Nat.testBit_two_pow] at hg
        rw [hsp, hg]
        by_cases hbo : b = ord
        · subst hbo; simp
        · simp [hbo, show ord ≠ b by omega]
      simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, Nat.testBit_and, hlsb_mask]
      split
      · rename_i heven
        by_cases hbo : b = ord
        · subst hbo
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp [heven]
        · simp [hbo]
      · rename_i hodd
        have hsub_xor : pidx - 2 ^ ord = pidx ^^^ (1 <<< ord) := by
          rw [hbuddy_eq, ite_eq_right hodd]
        rw [hsub_xor, hsp, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hbo : b = ord
        · subst hbo
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        · simp [hbo, show ord ≠ b by omega]
    have hroot_lt : pidx &&& (2 ^ 32 - 1 - (1 <<< ord)) < 2 ^ 32 :=
      Nat.lt_of_le_of_lt Nat.and_le_left hlt32
    have hroot_eq : pidx &&& (2 ^ 32 - 1 - (1 <<< ord)) =
        if (pidx / 2 ^ ord) % 2 = 0 then pidx else pidx - 2 ^ ord := by
      have hto := congrArg BitVec.toNat hroot_bv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hroot_lt] at hto
      have hif_lt : (if (pidx / 2 ^ ord) % 2 = 0 then pidx else pidx - 2 ^ ord) < 2 ^ 32 := by
        split <;> omega
      rwa [Nat.mod_eq_of_lt hif_lt] at hto
    rw [hroot_eq, hbuddy_eq, hsp, hsp1]
    split
    · rename_i heven
      refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [hq_mul]
      have h2k : pidx / 2 ^ ord = (pidx / 2 ^ ord / 2) * 2 := by omega
      rw [h2k, Nat.mul_assoc]; exact Nat.mul_mod_left _ _
    · rename_i hodd
      have hq_pos : 0 < pidx / 2 ^ ord := by
        generalize pidx / 2 ^ ord = q at hodd ⊢; omega
      have hge_pow : 2 ^ ord ≤ pidx := by
        rw [hq_mul]; exact Nat.le_mul_of_pos_left _ hq_pos
      refine ⟨?_, Or.inr ⟨rfl, (Nat.sub_add_cancel hge_pow).symm⟩⟩
      have hs : pidx - 2 ^ ord = (pidx / 2 ^ ord - 1) * 2 ^ ord := by
        rw [Nat.sub_mul, Nat.one_mul, ← hq_mul]
      have h2k : pidx / 2 ^ ord - 1 = ((pidx / 2 ^ ord - 1) / 2) * 2 := by omega
      rw [hs, h2k, Nat.mul_assoc]; exact Nat.mul_mod_left _ _

/-- `BitVec 32` wrapper for `dyadic_xor_buddy` matching `cur ^ span` and `cur & ~span`. -/
theorem bv32_dyadic_xor_buddy {cur : BitVec 32} {ord : Nat} (hord : ord + 1 < numOrders)
    (halign : cur.toNat % (1 <<< ord) = 0) :
    let span := 1#32 <<< BitVec.ofNat 32 ord
    let buddy := cur ^^^ span
    let root := cur &&& ~~~span
    span.toNat = 1 <<< ord ∧
    buddy.toNat = cur.toNat ^^^ (1 <<< ord) ∧
    buddy.toNat % (1 <<< ord) = 0 ∧
    buddy.toNat ≠ cur.toNat ∧
    root.toNat % (1 <<< (ord + 1)) = 0 ∧
    ((cur.toNat = root.toNat ∧ buddy.toNat = root.toNat + (1 <<< ord)) ∨
     (buddy.toNat = root.toNat ∧ cur.toNat = root.toNat + (1 <<< ord))) := by
  dsimp only
  have hord23 : ord < 23 := by unfold numOrders at hord; omega
  have hsh_nat : (BitVec.ofNat 32 ord).toNat = ord := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hspan_toNat : (1#32 <<< BitVec.ofNat 32 ord).toNat = 1 <<< ord := by
    rw [BitVec.shiftLeft_eq', hsh_nat, BitVec.toNat_shiftLeft,
      show (1#32 : BitVec 32).toNat = 1 from rfl, shiftLeft_one_eq_pow,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  have hbuddy_toNat : (cur ^^^ (1#32 <<< BitVec.ofNat 32 ord)).toNat =
      cur.toNat ^^^ (1 <<< ord) := by
    rw [BitVec.toNat_xor, hspan_toNat]
  have hroot_toNat : (cur &&& ~~~(1#32 <<< BitVec.ofNat 32 ord)).toNat =
      cur.toNat &&& (2 ^ 32 - 1 - (1 <<< ord)) := by
    rw [BitVec.toNat_and, BitVec.toNat_not, hspan_toNat]
  obtain ⟨hb_al, hb_ne, hrest⟩ := dyadic_xor_buddy hord halign
  obtain ⟨hr_al, hcases⟩ := hrest cur.isLt
  rw [hspan_toNat, hbuddy_toNat, hroot_toNat]
  exact ⟨rfl, rfl, hb_al, hb_ne, hr_al, hcases⟩

/-- `c0_clz32` bound: for `rem ≠ 0`, `m = 31 - rem.clz.toNat` satisfies `2^m ≤ rem.toNat`. -/
theorem bv32_clz_pow_le {rem : BitVec 32} (hne : rem ≠ 0#32) :
    rem.clz.toNat ≤ 31 ∧ 1 <<< (31 - rem.clz.toNat) ≤ rem.toNat := by
  have hrev_rev : ∀ x : BitVec 32, x.reverse.reverse = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, hi, decide_true, Bool.true_and]
    have hlt1 : 31 - i < 32 := by omega
    have h32 : 32 - 1 - i = 31 - i := by omega
    have h32' : 32 - 1 - (31 - i) = i := by omega
    rw [h32, decide_eq_true hlt1, Bool.true_and, h32']
  have hrev_zero : (0#32 : BitVec 32).reverse = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_reverse, BitVec.getMsbD]
  have hrev_ne : rem.reverse ≠ 0#32 := by
    intro hr
    apply hne
    have h1 := congrArg BitVec.reverse hr
    rw [hrev_rev, hrev_zero] at h1
    exact h1
  have hctz_eq : rem.reverse.ctz = rem.clz := by
    rw [BitVec.ctz_eq_reverse_clz, hrev_rev]
  have hlt : rem.clz.toNat < 32 := by
    have h := (BitVec.ctz_lt_iff_ne_zero (x := rem.reverse)).mpr hrev_ne
    rw [hctz_eq] at h
    simpa [BitVec.lt_def] using h
  have hrev_lsb : rem.reverse.getLsbD rem.clz.toNat = true := by
    have ht := BitVec.getLsbD_true_ctz_of_ne_zero (x := rem.reverse) hrev_ne
    rwa [hctz_eq] at ht
  have hlsb : rem.getLsbD (31 - rem.clz.toNat) = true := by
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD] at hrev_lsb
    have : 32 - 1 - rem.clz.toNat = 31 - rem.clz.toNat := by omega
    rwa [decide_eq_true hlt, Bool.true_and, this] at hrev_lsb
  have htb : rem.toNat.testBit (31 - rem.clz.toNat) = true := by
    rwa [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat] at hlsb
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
  have hge : 2 ^ (31 - rem.clz.toNat) ≤ rem.toNat := by
    have hpos : 1 ≤ rem.toNat / 2 ^ (31 - rem.clz.toNat) := by
      generalize rem.toNat / 2 ^ (31 - rem.clz.toNat) = q at htb ⊢; omega
    have hdm := Nat.div_add_mod' rem.toNat (2 ^ (31 - rem.clz.toNat))
    have hm := Nat.mul_le_mul_right (2 ^ (31 - rem.clz.toNat)) hpos
    rw [Nat.one_mul] at hm
    omega
  rw [shiftLeft_one_eq_pow]
  exact ⟨by omega, hge⟩

private theorem mod_pow2_eq_zero_of_getLsbD_false (w : BitVec 32) :
    ∀ (k : Nat), k ≤ 32 → (∀ j, j < k → w.getLsbD j = false) → w.toNat % 2 ^ k = 0
  | 0, _, _ => Nat.mod_one _
  | k + 1, hk, hall => by
    have hk_prev := mod_pow2_eq_zero_of_getLsbD_false w k (by omega) (fun j hj => hall j (by omega))
    have hbit : w.getLsbD k = false := hall k (by omega)
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit
    have hdiv := Nat.div_add_mod' w.toNat (2 ^ k)
    have h2 : w.toNat / 2 ^ k = (w.toNat / 2 ^ k / 2) * 2 := by
      have := Nat.div_add_mod' (w.toNat / 2 ^ k) 2; omega
    rw [hk_prev, Nat.add_zero, h2] at hdiv
    rw [← hdiv, Nat.pow_succ', Nat.mul_assoc, Nat.mul_mod_left]

/-- `c0_ctz32` divisibility: for `cur ≠ 0`, `2^ord ∣ cur.toNat` for any `ord ≤ ctz32 cur`. -/
theorem bv32_ctz_dvd {cur : BitVec 32} (hne : cur ≠ 0#32) {ord : Nat}
    (hle : ord ≤ cur.reverse.clz.toNat) :
    cur.reverse.clz.toNat < 32 ∧ cur.toNat % (1 <<< ord) = 0 := by
  have hlt : cur.reverse.clz.toNat < 32 := by
    have h := (BitVec.ctz_lt_iff_ne_zero (x := cur)).mpr hne
    rw [BitVec.ctz_eq_reverse_clz] at h
    simpa [BitVec.lt_def] using h
  have hfalse : ∀ j, j < ord → cur.getLsbD j = false := fun j hj => by
    have hj' : j < cur.ctz.toNat := by rw [BitVec.ctz_eq_reverse_clz]; omega
    exact BitVec.getLsbD_false_of_lt_ctz hj'
  rw [shiftLeft_one_eq_pow]
  exact ⟨hlt, mod_pow2_eq_zero_of_getLsbD_false cur ord (by omega) hfalse⟩

/-! ## 7. Structural Updates for `PagesBlockWf`, `RangeUnclaimed`, `CoveredOutside` & Coalescing -/

theorem allPagesCovered_of_same_meta {pages pages' : List C0PageMeta}
    (hlen : pages'.length = pages.length)
    (hmeta : ∀ j, j < pages.length →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord ∧
      (pages'.getD j default).run_pages = (pages.getD j default).run_pages)
    (hcov : AllPagesCovered pages) : AllPagesCovered pages' := fun j hj => by
  rw [hlen] at hj
  obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
  have ⟨m1, m2, m3⟩ := hmeta i hilt
  refine Or.inr ⟨i, hile, by omega, by rw [m1]; exact hine, ?_⟩
  unfold blockSpan at hispan ⊢; rw [m1, m2, m3]; exact hispan

theorem noFreeBuddies_of_same_meta {pages pages' : List C0PageMeta}
    (hlen : pages'.length = pages.length)
    (hmeta : ∀ j, j < pages.length →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord)
    (hnob : NoFreeBuddies pages) : NoFreeBuddies pages' := by
  intro i hi hfr ord hord b hble hpair
  rw [hlen] at hi hble
  have ⟨m1, m2⟩ := hmeta i hi
  dsimp only [ord, b] at hord hble hpair
  rw [m1] at hfr; rw [m2] at hord hble hpair
  have hb_lt : i ^^^ (1 <<< (pages.getD i default).sc_or_ord.toNat) < pages.length := by
    have : 0 < 1 <<< (pages.getD i default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    omega
  have ⟨b1, b2⟩ := hmeta _ hb_lt
  rw [b1, b2] at hpair; exact hnob i hi hfr hord hble hpair

private theorem pagesBlockWf_other_of_unclaimed {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) {pidx span : Nat} (hunc : RangeUnclaimed pages pidx span)
    (pm : C0PageMeta) {i : Nat} (hi : i < pages.length) (hne : i ≠ pidx) :
    let p := (pages.set pidx pm).getD i default
    p.state.toNat ≤ 3 ∧
    (p.state = pageFree →
      p.sc_or_ord.toNat < numOrders ∧ i % (1 <<< p.sc_or_ord.toNat) = 0 ∧
      i + (1 <<< p.sc_or_ord.toNat) ≤ (pages.set pidx pm).length ∧
      ∀ j, i < j → j < i + (1 <<< p.sc_or_ord.toNat) →
        ((pages.set pidx pm).getD j default).state = pageInterior) ∧
    (p.state = pageLarge →
      1 ≤ p.run_pages.toNat ∧ i + p.run_pages.toNat ≤ (pages.set pidx pm).length ∧
      ∀ j, i < j → j < i + p.run_pages.toNat →
        ((pages.set pidx pm).getD j default).state = pageInterior) ∧
    (p.state = pageSlab → SlabPageWf p) := by
  dsimp only; simp only [List.length_set, getD_set_ne_pm pages hne pm]
  have hi_bw := hbw i hi
  refine ⟨hi_bw.1, fun hf => ?_, fun hlg => ?_, hi_bw.2.2.2⟩
  · have hf_bw := hi_bw.2.1 hf
    refine ⟨hf_bw.1, hf_bw.2.1, hf_bw.2.2.1, fun j h1 h2 => ?_⟩
    have hne_j : j ≠ pidx := fun hjp => by
      subst hjp; have hsp := hunc.2.2 i h1 (by rw [hf]; decide)
      unfold blockSpan at hsp; rw [ite_eq_left hf] at hsp; omega
    rw [getD_set_ne_pm pages hne_j pm]; exact hf_bw.2.2.2 j h1 h2
  · have hlg_bw := hi_bw.2.2.1 hlg
    refine ⟨hlg_bw.1, hlg_bw.2.1, fun j h1 h2 => ?_⟩
    have hne_j : j ≠ pidx := fun hjp => by
      subst hjp; have hsp := hunc.2.2 i h1 (by rw [hlg]; decide)
      unfold blockSpan at hsp
      rw [ite_eq_right (by rw [hlg]; decide), ite_eq_left hlg] at hsp; omega
    rw [getD_set_ne_pm pages hne_j pm]; exact hlg_bw.2.2 j h1 h2

theorem PagesBlockWf.set_free_of_unclaimed {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) {pidx ord : Nat} (hord : ord < numOrders)
    (halign : pidx % (1 <<< ord) = 0)
    (hunc : RangeUnclaimed pages pidx (1 <<< ord))
    (pm : C0PageMeta) (hs : pm.state = pageFree) (ho : pm.sc_or_ord.toNat = ord) :
    PagesBlockWf (pages.set pidx pm) := by
  have hp_pos : 0 < 1 <<< ord := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos ord
  have hlt : pidx < pages.length := by have := hunc.1; omega
  intro i hi; simp only [List.length_set] at hi
  by_cases heq : i = pidx
  · subst heq; simp only [List.length_set, getD_set_self_pm pages hlt pm]
    refine ⟨by rw [hs]; unfold pageFree; decide, fun _ => ?_, fun hlg => ?_, fun hsl => ?_⟩
    · refine ⟨by omega, by rwa [ho], by rw [ho]; exact hunc.1, fun j h1 h2 => ?_⟩
      rw [getD_set_ne_pm pages (by omega) pm]
      exact hunc.2.1 j (by omega) (by rw [ho] at h2; omega)
    · rw [hs] at hlg; nomatch hlg
    · rw [hs] at hsl; nomatch hsl
  · exact pagesBlockWf_other_of_unclaimed hbw hunc pm hi heq

theorem PagesBlockWf.set_large_of_unclaimed {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) {pidx span : Nat} (hpos : 1 ≤ span)
    (hunc : RangeUnclaimed pages pidx span)
    (pm : C0PageMeta) (hs : pm.state = pageLarge) (hr : pm.run_pages.toNat = span) :
    PagesBlockWf (pages.set pidx pm) := by
  have hlt : pidx < pages.length := by have := hunc.1; omega
  intro i hi; simp only [List.length_set] at hi
  by_cases heq : i = pidx
  · subst heq; simp only [List.length_set, getD_set_self_pm pages hlt pm]
    refine ⟨by rw [hs]; unfold pageLarge; decide, fun hf => ?_, fun _ => ?_, fun hsl => ?_⟩
    · rw [hs] at hf; nomatch hf
    · refine ⟨by omega, by rw [hr]; exact hunc.1, fun j h1 h2 => ?_⟩
      rw [getD_set_ne_pm pages (by omega) pm]
      exact hunc.2.1 j (by omega) (by rw [hr] at h2; omega)
    · rw [hs] at hsl; nomatch hsl
  · exact pagesBlockWf_other_of_unclaimed hbw hunc pm hi heq

theorem PagesBlockWf.set_same_meta {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) {idx : Nat} (pm : C0PageMeta)
    (hs : pm.state = (pages.getD idx default).state)
    (ho : pm.sc_or_ord = (pages.getD idx default).sc_or_ord)
    (hr : pm.run_pages = (pages.getD idx default).run_pages)
    (hf : pm.free_cnt = (pages.getD idx default).free_cnt)
    (hb : pm.bm = (pages.getD idx default).bm) :
    PagesBlockWf (pages.set idx pm) := by
  have hgd : ∀ k, ((pages.set idx pm).getD k default).state = (pages.getD k default).state ∧
      ((pages.set idx pm).getD k default).sc_or_ord = (pages.getD k default).sc_or_ord ∧
      ((pages.set idx pm).getD k default).run_pages = (pages.getD k default).run_pages ∧
      ((pages.set idx pm).getD k default).free_cnt = (pages.getD k default).free_cnt ∧
      ((pages.set idx pm).getD k default).bm = (pages.getD k default).bm := by
    intro k
    by_cases hki : k = idx
    · subst hki
      by_cases hk : k < pages.length
      · rw [getD_set_self_pm pages hk pm]; exact ⟨hs, ho, hr, hf, hb⟩
      · rw [List.set_eq_of_length_le (by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [getD_set_ne_pm pages hki pm]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  intro i hi
  simp only [List.length_set] at hi ⊢
  have ⟨s1, s2, s3, s4, s5⟩ := hgd i
  have hbwi := hbw i hi
  refine ⟨s1 ▸ hbwi.1, ?_, ?_, ?_⟩
  · intro hfr
    have hfr' := hbwi.2.1 (s1 ▸ hfr)
    refine ⟨s2 ▸ hfr'.1, s2 ▸ hfr'.2.1, s2 ▸ hfr'.2.2.1, fun j h1 h2 => ?_⟩
    rw [(hgd j).1]; exact hfr'.2.2.2 j h1 (s2 ▸ h2)
  · intro hlg
    have hlg' := hbwi.2.2.1 (s1 ▸ hlg)
    refine ⟨s3 ▸ hlg'.1, s3 ▸ hlg'.2.1, fun j h1 h2 => ?_⟩
    rw [(hgd j).1]; exact hlg'.2.2 j h1 (s3 ▸ h2)
  · intro hsl
    have hsl' := hbwi.2.2.2 (s1 ▸ hsl)
    unfold SlabPageWf at hsl' ⊢; rwa [s2, s4, s5]

theorem PagesBlockWf.clear_block {pages : List C0PageMeta}
    (hbw : PagesBlockWf pages) {pidx : Nat} (hp : pidx < pages.length)
    (pm : C0PageMeta) (hint : pm.state = pageInterior) :
    PagesBlockWf (pages.set pidx pm) ∧
    (∀ span,
      ((pages.getD pidx default).state = pageFree ∧
        span = 1 <<< (pages.getD pidx default).sc_or_ord.toNat) ∨
      ((pages.getD pidx default).state = pageLarge ∧
        span = (pages.getD pidx default).run_pages.toNat) →
      RangeUnclaimed (pages.set pidx pm) pidx span) := by
  have hbw' : PagesBlockWf (pages.set pidx pm) := by
    intro i hi
    simp only [List.length_set] at hi ⊢
    by_cases heq : i = pidx
    · subst heq
      rw [getD_set_self_pm pages hp pm]
      refine ⟨by rw [hint]; unfold pageInterior; decide,
        (fun h => by rw [hint] at h; nomatch h),
        (fun h => by rw [hint] at h; nomatch h),
        (fun h => by rw [hint] at h; nomatch h)⟩
    · rw [getD_set_ne_pm pages heq pm]
      have hbwi := hbw i hi
      refine ⟨hbwi.1, ?_, ?_, hbwi.2.2.2⟩
      · intro hfr
        have h := hbwi.2.1 hfr
        refine ⟨h.1, h.2.1, h.2.2.1, fun j h1 h2 => ?_⟩
        by_cases hjp : j = pidx
        · subst hjp; rw [getD_set_self_pm pages hp pm]; exact hint
        · rw [getD_set_ne_pm pages hjp pm]; exact h.2.2.2 j h1 h2
      · intro hlg
        have h := hbwi.2.2.1 hlg
        refine ⟨h.1, h.2.1, fun j h1 h2 => ?_⟩
        by_cases hjp : j = pidx
        · subst hjp; rw [getD_set_self_pm pages hp pm]; exact hint
        · rw [getD_set_ne_pm pages hjp pm]; exact h.2.2 j h1 h2
  refine ⟨hbw', fun span hcase => ?_⟩
  have hne_int : (pages.getD pidx default).state ≠ pageInterior := by
    rcases hcase with ⟨hf, _⟩ | ⟨hl, _⟩
    · rw [hf]; decide
    · rw [hl]; decide
  have hbound : pidx + span ≤ pages.length := by
    rcases hcase with ⟨hf, rfl⟩ | ⟨hl, rfl⟩
    · exact ((hbw pidx hp).2.1 hf).2.2.1
    · exact ((hbw pidx hp).2.2.1 hl).2.1
  refine ⟨by simp [hbound], ?_, ?_⟩
  · intro q hq1 hq2
    by_cases hqp : q = pidx
    · subst hqp; rw [getD_set_self_pm pages hp pm]; exact hint
    · rw [getD_set_ne_pm pages hqp pm]
      rcases hcase with ⟨hf, rfl⟩ | ⟨hl, rfl⟩
      · exact ((hbw pidx hp).2.1 hf).2.2.2 q (by omega) hq2
      · exact ((hbw pidx hp).2.2.1 hl).2.2 q (by omega) hq2
  · intro i hi_lt hne'
    rw [getD_set_ne_pm pages (by omega) pm] at hne' ⊢
    exact Classical.byContradiction fun hgt => by
      have hbw_i := hbw i (by omega)
      unfold blockSpan at hgt
      by_cases hf : (pages.getD i default).state = pageFree
      · rw [ite_eq_left hf] at hgt
        exact hne_int ((hbw_i.2.1 hf).2.2.2 pidx hi_lt (by omega))
      · by_cases hl : (pages.getD i default).state = pageLarge
        · rw [ite_eq_right hf, ite_eq_left hl] at hgt
          exact hne_int ((hbw_i.2.2.1 hl).2.2 pidx hi_lt (by omega))
        · by_cases hs : (pages.getD i default).state = pageSlab
          · rw [ite_eq_right hf, ite_eq_right hl, ite_eq_left hs] at hgt; omega
          · rw [ite_eq_right hf, ite_eq_right hl, ite_eq_right hs] at hgt; omega

theorem RangeUnclaimed.split_left {pages : List C0PageMeta} {lo n1 n2 : Nat}
    (h : RangeUnclaimed pages lo (n1 + n2)) : RangeUnclaimed pages lo n1 :=
  ⟨by have := h.1; omega, fun q h1 h2 => h.2.1 q h1 (by omega), h.2.2⟩

theorem RangeUnclaimed.split_right {pages : List C0PageMeta} {lo n1 n2 : Nat}
    (h : RangeUnclaimed pages lo (n1 + n2)) : RangeUnclaimed pages (lo + n1) n2 := by
  refine ⟨by have := h.1; omega, fun q h1 h2 => h.2.1 q (by omega) (by omega), ?_⟩
  intro i hi hne
  by_cases hlt : i < lo
  · have := h.2.2 i hlt hne; omega
  · exact absurd (h.2.1 i (by omega) (by omega)) hne

theorem RangeUnclaimed.merge_adjacent {pages : List C0PageMeta} {a n1 n2 : Nat}
    (h1 : RangeUnclaimed pages a n1) (h2 : RangeUnclaimed pages (a + n1) n2) :
    RangeUnclaimed pages a (n1 + n2) := by
  refine ⟨by have := h2.1; omega, fun q hq1 hq2 => ?_, h1.2.2⟩
  by_cases hlt : q < a + n1
  · exact h1.2.1 q hq1 hlt
  · exact h2.2.1 q (by omega) (by omega)

theorem RangeUnclaimed.congr {pages pages' : List C0PageMeta} {lo len : Nat}
    (hlen : pages'.length = pages.length)
    (h : RangeUnclaimed pages lo len)
    (hinside : ∀ q, lo ≤ q → q < lo + len → (pages'.getD q default).state = pageInterior)
    (hbefore : ∀ i, i < lo → (pages'.getD i default).state ≠ pageInterior →
      i + blockSpan (pages'.getD i default) ≤ lo) :
    RangeUnclaimed pages' lo len :=
  ⟨by rw [hlen]; exact h.1, hinside, hbefore⟩

/-- Single-block coalescing theorem: on a power-of-2 heap (`numPages = 2^m`, `m < 24`) with
`liveAt = AllocMap.empty`, maximal coalescing (`NoFreeBuddies`) guarantees all pages coalesce back
into ONE single free block `[0, 2^m)` of order `m`. -/
theorem coalesced_single_block_of_pow2 {st : HeapState} {h poolBase : BitVec 64} {poolCap m : Nat}
    (hwf : st.Wf h poolBase poolCap) (hempty : st.liveAt = AllocMap.empty)
    (hm : m < numOrders) (hnp : st.numPages = 1 <<< m) :
    st.hdr.free_pages.toNat = 1 <<< m ∧ st.buddyLists ⟨m, hm⟩ = [0] := by
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hbw := hbm.1
  have hcov := hwf.2.2.1
  have hnob := hwf.2.2.2.1
  have hfp := hwf.2.2.2.2
  have hplen : st.pages.length = 1 <<< m := by rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnp]
  have hnonlive := all_nonlive_of_liveAt_empty hwf hempty
  have hfp_eq : st.hdr.free_pages.toNat = 1 <<< m := by
    rw [hfp, freePagesCount_eq_length_of_all_free st.pages hbw hcov hnonlive, hplen]
  have hall_ord_m : ∀ i, i < st.pages.length → (st.pages.getD i default).state = pageFree →
      (st.pages.getD i default).sc_or_ord.toNat = m := by
    intro i hi hif
    have hle_m : (st.pages.getD i default).sc_or_ord.toNat ≤ m := by
      have hb := ((hbw i hi).2.1 hif).2.2.1
      rw [hplen, shiftLeft_one_eq_pow, shiftLeft_one_eq_pow] at hb
      exact Classical.byContradiction fun hgt => by
        have : 2 ^ m < 2 ^ (st.pages.getD i default).sc_or_ord.toNat :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        omega
    refine Nat.le_antisymm hle_m (Classical.byContradiction fun hlt_m => ?_)
    suffices hstep : ∀ k, k < m →
        (∀ k' < k, ∀ a < st.pages.length,
          (st.pages.getD a default).state = pageFree →
          (st.pages.getD a default).sc_or_ord.toNat ≠ k') →
        ∀ a < st.pages.length,
          (st.pages.getD a default).state = pageFree →
          (st.pages.getD a default).sc_or_ord.toNat = k → False by
      have hmin : ∀ n, (∃ k ≤ n, k < m ∧ ∃ a < st.pages.length,
          (st.pages.getD a default).state = pageFree ∧
          (st.pages.getD a default).sc_or_ord.toNat = k) → False := by
        intro n
        induction n with
        | zero =>
          rintro ⟨k, hk0, hkm, a, ha, haf, haord⟩
          have hk : k = 0 := by omega
          subst hk
          exact hstep 0 hkm (fun _ hlt => by omega) a ha haf haord
        | succ n ih =>
          rintro ⟨k, hkle, hkm, a, ha, haf, haord⟩
          by_cases hex_le : ∃ k' ≤ n, k' < m ∧ ∃ b < st.pages.length,
              (st.pages.getD b default).state = pageFree ∧
              (st.pages.getD b default).sc_or_ord.toNat = k'
          · exact ih hex_le
          · have hk_eq : k = n + 1 := Classical.byContradiction fun hne =>
              hex_le ⟨k, by omega, hkm, a, ha, haf, haord⟩
            subst hk_eq
            exact hstep (n + 1) hkm (fun k' hk' b hb hbf hbord =>
              hex_le ⟨k', by omega, by omega, b, hb, hbf, hbord⟩) a ha haf haord
      exact hmin _ ⟨_, Nat.le_refl _, by omega, i, hi, hif, rfl⟩
    intro k hkm hminimal a ha haf haord
    have ha_bw := (hbw a ha).2.1 haf
    have halign : a % (1 <<< k) = 0 := haord ▸ ha_bw.2.1
    have hlt32 : a < 2 ^ 32 := by
      have := hlay.2.2.2.2.2.2.2.2.2.1
      rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at ha
      unfold maxPages at this; omega
    obtain ⟨hb_al, _, hrest⟩ := dyadic_xor_buddy (ord := k) (by omega) halign
    obtain ⟨hr_al, hcases⟩ := hrest hlt32
    let buddy := a ^^^ (1 <<< k)
    have h2k : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
      rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow, Nat.pow_succ]; omega
    have hbuddy_bound : buddy + (1 <<< k) ≤ st.pages.length := by
      rw [hplen]
      have hdiv : (1 <<< (k + 1)) ∣ (1 <<< m) := by
        rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]; exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdiv
      have ha_lt : a < 1 <<< m := by rwa [← hplen]
      rcases hcases with ⟨har, hbr⟩ | ⟨hbr, har⟩
      · have h1 : a + (1 <<< (k + 1)) ≤ 1 <<< m := by
          have hamod : a % (1 <<< (k + 1)) = 0 := har ▸ hr_al
          have := Nat.div_add_mod' a (1 <<< (k + 1))
          have hqlt : a / (1 <<< (k + 1)) < c :=
            Classical.byContradiction fun hge => by
              have := Nat.mul_le_mul_left (1 <<< (k + 1)) (show c ≤ a / (1 <<< (k + 1)) by omega)
              rw [← hc, Nat.mul_comm] at this; omega
          have hle1 := Nat.mul_le_mul_right (1 <<< (k + 1))
            (show a / (1 <<< (k + 1)) + 1 ≤ c by omega)
          rw [Nat.succ_mul, Nat.mul_comm c, ← hc] at hle1; omega
        dsimp only [buddy]; omega
      · dsimp only [buddy]; omega
    have hbuddy_lt : buddy < st.pages.length := by
      have : 0 < 1 <<< k := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
      omega
    obtain ⟨c, hcle, hclt, _, hcbuddy⟩ := (hcov buddy hbuddy_lt).elim False.elim id
    have ⟨hcnl, hcns⟩ := hnonlive c hclt
    have hcf : (st.pages.getD c default).state = pageFree := by
      have hle := (hbw c hclt).1
      unfold pageInterior pageFree pageLarge pageSlab at *; bv_omega
    have hsp_c : blockSpan (st.pages.getD c default) =
        1 <<< (st.pages.getD c default).sc_or_ord.toNat := by
      unfold blockSpan; rw [ite_eq_left hcf]
    rw [hsp_c] at hcbuddy
    have hge_k : k ≤ (st.pages.getD c default).sc_or_ord.toNat :=
      Classical.byContradiction fun hlt => hminimal _ (by omega) c hclt hcf rfl
    by_cases hord_eq : (st.pages.getD c default).sc_or_ord.toNat = k
    · have hc_al : c % (1 <<< k) = 0 := hord_eq ▸ ((hbw c hclt).2.1 hcf).2.1
      have hc_eq_b : c = buddy := by
        have h1 := Nat.div_add_mod' c (1 <<< k)
        have h2 := Nat.div_add_mod' buddy (1 <<< k)
        rw [hc_al] at h1; rw [hb_al] at h2; rw [hord_eq] at hcbuddy
        have hq1 : c / (1 <<< k) ≤ buddy / (1 <<< k) := Nat.div_le_div_right hcle
        have hq2 : buddy / (1 <<< k) < c / (1 <<< k) + 1 :=
          Classical.byContradiction fun hge => by
            have := Nat.mul_le_mul_right (1 <<< k)
              (show c / (1 <<< k) + 1 ≤ buddy / (1 <<< k) by omega)
            rw [Nat.succ_mul] at this; omega
        have hq_eq : c / (1 <<< k) = buddy / (1 <<< k) := by omega
        rw [← h1, ← h2, Nat.add_zero, Nat.add_zero, hq_eq]
      subst hc_eq_b
      have hnb := hnob a ha haf (by omega)
      rw [haord] at hnb
      exact hnb hbuddy_bound ⟨hcf, hord_eq⟩
    · have hgt_k : k + 1 ≤ (st.pages.getD c default).sc_or_ord.toNat := by omega
      have hc_al : c % (1 <<< (st.pages.getD c default).sc_or_ord.toNat) = 0 :=
        ((hbw c hclt).2.1 hcf).2.1
      have hdvd : (1 <<< (k + 1)) ∣ (1 <<< (st.pages.getD c default).sc_or_ord.toNat) := by
        rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]; exact Nat.pow_dvd_pow 2 hgt_k
      obtain ⟨d, hd⟩ := hdvd
      have hc_al1 : c % (1 <<< (k + 1)) = 0 := by
        have hdm := Nat.div_add_mod' c (1 <<< (st.pages.getD c default).sc_or_ord.toNat)
        rw [hc_al, Nat.add_zero, hd] at hdm
        have hmul_eq : c = (c / (1 <<< (k + 1) * d) * d) * (1 <<< (k + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_comm d (1 <<< (k + 1))]; exact hdm.symm
        rw [hmul_eq]; exact Nat.mul_mod_left _ _
      have ha_in_c : c ≤ a ∧ a < c + (1 <<< (st.pages.getD c default).sc_or_ord.toNat) := by
        have hc_mul := Nat.div_add_mod' c (1 <<< (k + 1))
        have hr_mul := Nat.div_add_mod' (a &&& (2 ^ 32 - 1 - (1 <<< k))) (1 <<< (k + 1))
        rw [hc_al1, Nat.add_zero] at hc_mul; rw [hr_al, Nat.add_zero] at hr_mul
        have hposk : 0 < 1 <<< k := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos k
        have hq_le : c / (1 <<< (k + 1)) ≤
            (a &&& (2 ^ 32 - 1 - (1 <<< k))) / (1 <<< (k + 1)) :=
          Classical.byContradiction fun hgt => by
            have hstep := Nat.mul_le_mul_right (1 <<< (k + 1))
              (show (a &&& (2 ^ 32 - 1 - (1 <<< k))) / (1 <<< (k + 1)) + 1 ≤
                c / (1 <<< (k + 1)) by omega)
            rw [Nat.succ_mul, hc_mul, hr_mul] at hstep
            dsimp only [buddy] at hcle
            rcases hcases with ⟨_, hbr⟩ | ⟨hbr, _⟩ <;> omega
        have hq_lt : (a &&& (2 ^ 32 - 1 - (1 <<< k))) / (1 <<< (k + 1)) <
            c / (1 <<< (k + 1)) + d :=
          Classical.byContradiction fun hge => by
            have hstep := Nat.mul_le_mul_right (1 <<< (k + 1))
              (show c / (1 <<< (k + 1)) + d ≤
                (a &&& (2 ^ 32 - 1 - (1 <<< k))) / (1 <<< (k + 1)) by omega)
            rw [Nat.add_mul, hc_mul, hr_mul, Nat.mul_comm d, ← hd] at hstep
            dsimp only [buddy] at hcbuddy
            rcases hcases with ⟨_, hbr⟩ | ⟨hbr, _⟩ <;> omega
        have hcle_r : c ≤ a &&& (2 ^ 32 - 1 - (1 <<< k)) := by
          have hstep := Nat.mul_le_mul_right (1 <<< (k + 1)) hq_le
          rwa [hc_mul, hr_mul] at hstep
        have hr_end : (a &&& (2 ^ 32 - 1 - (1 <<< k))) + (1 <<< (k + 1)) ≤
            c + (1 <<< (st.pages.getD c default).sc_or_ord.toNat) := by
          have hstep := Nat.mul_le_mul_right (1 <<< (k + 1))
            (show (a &&& (2 ^ 32 - 1 - (1 <<< k))) / (1 <<< (k + 1)) + 1 ≤
              c / (1 <<< (k + 1)) + d by omega)
          rwa [Nat.succ_mul, Nat.add_mul, hc_mul, hr_mul, Nat.mul_comm d, ← hd] at hstep
        rcases hcases with ⟨har, _⟩ | ⟨_, har⟩ <;> omega
      have hne_ca : c ≠ a := fun hca => by subst hca; rw [haord] at hgt_k; omega
      have hint_a := ((hbw c hclt).2.1 hcf).2.2.2 a (by omega) ha_in_c.2
      rw [haf] at hint_a; nomatch hint_a
  have h0lt : 0 < st.pages.length := by
    rw [hplen, shiftLeft_one_eq_pow]; exact Nat.two_pow_pos m
  obtain ⟨c0, hc0le, hc0lt, hc0ne, _⟩ := (hcov 0 h0lt).elim False.elim id
  have hc0_eq : c0 = 0 := by omega
  subst hc0_eq
  have ⟨h0nl, h0ns⟩ := hnonlive 0 h0lt
  have h0f : (st.pages.getD 0 default).state = pageFree := by
    have hle := (hbw 0 h0lt).1
    unfold pageInterior pageFree pageLarge pageSlab at *; bv_omega
  have h0ord : (st.pages.getD 0 default).sc_or_ord.toNat = m := hall_ord_m 0 h0lt h0f
  have hmem_iff := (hbm.2.1 ⟨m, hm⟩).2.2.2
  have hnd := (hbm.2.1 ⟨m, hm⟩).2.1
  have h0_mem : 0 ∈ st.buddyLists ⟨m, hm⟩ := (hmem_iff 0).mpr ⟨h0lt, h0f, h0ord⟩
  have honly0 : ∀ x, x ∈ st.buddyLists ⟨m, hm⟩ → x = 0 := by
    intro x hx
    obtain ⟨hxlt, hxf, hxord⟩ := (hmem_iff x).mp hx
    dsimp only at hxord
    have hxb := ((hbw x hxlt).2.1 hxf).2.2.1
    rw [hxord, hplen] at hxb; omega
  refine ⟨hfp_eq, ?_⟩
  cases hl : st.buddyLists ⟨m, hm⟩ with
  | nil => rw [hl] at h0_mem; nomatch h0_mem
  | cons a rest =>
    rw [hl] at hnd honly0
    have ha0 : a = 0 := honly0 a List.mem_cons_self
    subst ha0
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hb0 : b = 0 := honly0 b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hb0
      exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1

theorem freePagesCount_set_same_state {pages : List C0PageMeta} {idx : Nat} (pm : C0PageMeta)
    (hs : pm.state = (pages.getD idx default).state)
    (ho : pm.sc_or_ord = (pages.getD idx default).sc_or_ord) :
    freePagesCount (pages.set idx pm) = freePagesCount pages := by
  by_cases hlt : idx < pages.length
  · have h := freePagesCount_set pages hlt pm; rw [hs, ho] at h; omega
  · rw [List.set_eq_of_length_le (by omega)]

theorem meta5_set_same {pages : List C0PageMeta} {idx : Nat} (pm : C0PageMeta)
    (hs : pm.state = (pages.getD idx default).state)
    (ho : pm.sc_or_ord = (pages.getD idx default).sc_or_ord)
    (hr : pm.run_pages = (pages.getD idx default).run_pages)
    (hf : pm.free_cnt = (pages.getD idx default).free_cnt)
    (hb : pm.bm = (pages.getD idx default).bm) (j : Nat) :
    ((pages.set idx pm).getD j default).state = (pages.getD j default).state ∧
    ((pages.set idx pm).getD j default).sc_or_ord = (pages.getD j default).sc_or_ord ∧
    ((pages.set idx pm).getD j default).run_pages = (pages.getD j default).run_pages ∧
    ((pages.set idx pm).getD j default).free_cnt = (pages.getD j default).free_cnt ∧
    ((pages.set idx pm).getD j default).bm = (pages.getD j default).bm := by
  by_cases hji : j = idx
  · rw [hji]
    by_cases hlt : idx < pages.length
    · rw [getD_set_self_pm pages hlt pm]; exact ⟨hs, ho, hr, hf, hb⟩
    · rw [List.set_eq_of_length_le (by omega)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [getD_set_ne_pm pages hji pm]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem buddyMem_preserved_of_meta {pages pages' : List C0PageMeta} {bl : List Nat} {k pidx : Nat}
    (hlen : pages'.length = pages.length) (hp_not : pidx ∉ bl)
    (hmeta : ∀ j, j < pages.length → j ≠ pidx →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord)
    (hp_ne : (pages'.getD pidx default).state = pageFree →
      (pages'.getD pidx default).sc_or_ord.toNat ≠ k)
    (hiff : ∀ i, i ∈ bl ↔
      i < pages.length ∧ (pages.getD i default).state = pageFree ∧
      (pages.getD i default).sc_or_ord.toNat = k) :
    ∀ i, i ∈ bl ↔
      i < pages'.length ∧ (pages'.getD i default).state = pageFree ∧
      (pages'.getD i default).sc_or_ord.toNat = k := fun i => by
  rw [hlen]; constructor
  · intro him
    have ⟨hlt, hfr, hko⟩ := (hiff i).mp him
    have ⟨m1, m2⟩ := hmeta i hlt (fun heq => hp_not (heq ▸ him))
    exact ⟨hlt, m1.trans hfr, by rw [m2]; exact hko⟩
  · rintro ⟨hlt, hfr, hko⟩
    have hne : i ≠ pidx := fun heq => by subst heq; exact hp_ne hfr hko
    have ⟨m1, m2⟩ := hmeta i hlt hne
    exact (hiff i).mpr ⟨hlt, m1 ▸ hfr, by rw [← m2]; exact hko⟩

theorem slabMem_preserved_of_meta {pages pages' : List C0PageMeta} {sl : List Nat} {c pidx : Nat}
    (hlen : pages'.length = pages.length) (hp_not : pidx ∉ sl)
    (hmeta : ∀ j, j < pages.length → j ≠ pidx →
      (pages'.getD j default).state = (pages.getD j default).state ∧
      (pages'.getD j default).sc_or_ord = (pages.getD j default).sc_or_ord ∧
      (pages'.getD j default).free_cnt = (pages.getD j default).free_cnt)
    (hp_ne : (pages'.getD pidx default).state = pageSlab →
      (pages'.getD pidx default).sc_or_ord.toNat = c →
      0 < (pages'.getD pidx default).free_cnt.toNat → False)
    (hiff : ∀ i, i ∈ sl ↔
      i < pages.length ∧ (pages.getD i default).state = pageSlab ∧
      (pages.getD i default).sc_or_ord.toNat = c ∧
      0 < (pages.getD i default).free_cnt.toNat) :
    ∀ i, i ∈ sl ↔
      i < pages'.length ∧ (pages'.getD i default).state = pageSlab ∧
      (pages'.getD i default).sc_or_ord.toNat = c ∧
      0 < (pages'.getD i default).free_cnt.toNat := fun i => by
  rw [hlen]; constructor
  · intro him
    have ⟨hlt, hsl, hsc, hfc⟩ := (hiff i).mp him
    have ⟨m1, m2, m4⟩ := hmeta i hlt (fun heq => hp_not (heq ▸ him))
    exact ⟨hlt, m1.trans hsl, by rw [m2]; exact hsc, by rw [m4]; exact hfc⟩
  · rintro ⟨hlt, hsl, hsc, hfc⟩
    have hne : i ≠ pidx := fun heq => by subst heq; exact hp_ne hsl hsc hfc
    have ⟨m1, m2, m4⟩ := hmeta i hlt hne
    exact (hiff i).mpr ⟨hlt, m1 ▸ hsl, by rw [← m2]; exact hsc, by rw [← m4]; exact hfc⟩

/-- Unified right-to-left sum bound: `freePagesCount pages + blockSpan (pages[pidx]) ≤ pages.length`
for any `pageLarge` or `pageSlab` descriptor `pidx`. -/
theorem free_plus_nonfree_le_length {pages : List C0PageMeta} (hbw : PagesBlockWf pages)
    {pidx : Nat} (hp : pidx < pages.length)
    (hkind : (pages.getD pidx default).state = pageLarge ∨
      (pages.getD pidx default).state = pageSlab) :
    freePagesCount pages + blockSpan (pages.getD pidx default) ≤ pages.length := by
  let w : C0PageMeta → Nat := fun pm => blockSpan pm
  have hw_int : ∀ pm : C0PageMeta, pm.state = pageInterior → w pm = 0 := fun pm hi => by
    dsimp only [w]; unfold blockSpan
    rw [ite_eq_right (by rw [hi]; decide), ite_eq_right (by rw [hi]; decide),
      ite_eq_right (by rw [hi]; decide)]
  have hdrop_skip : ∀ (i k : Nat), i < k → k ≤ pages.length →
      (∀ j, i < j → j < k → (pages.getD j default).state = pageInterior) →
      ∀ hi : i < pages.length,
      ((pages.drop i).map w).sum = w (pages.getD i default) + ((pages.drop k).map w).sum := by
    intro i k hik hkle hint hi
    have hstep : ∀ d, i + 1 + d ≤ k →
        ((pages.drop (i + 1)).map w).sum = ((pages.drop (i + 1 + d)).map w).sum := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt_j : i + 1 + d < pages.length := by omega
        have hdrop_eq := List.drop_eq_getElem_cons hlt_j
        have h_int : (pages[i + 1 + d]'hlt_j).state = pageInterior := by
          rw [← getD_eq_getElem_pm pages hlt_j]; exact hint (i + 1 + d) (by omega) (by omega)
        rw [ih (by omega), hdrop_eq, List.map_cons, List.sum_cons, hw_int _ h_int, Nat.zero_add]
        have : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
        rw [this]
    have hd_eq := hstep (k - (i + 1)) (by omega)
    have hidx : i + 1 + (k - (i + 1)) = k := by omega
    rw [hidx] at hd_eq
    rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
      ← getD_eq_getElem_pm pages hi, hd_eq]
  have hbound_drop : ∀ d, d ≤ pages.length →
      ((pages.drop (pages.length - d)).map w).sum ≤ d := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d ih hdle
    cases d with
    | zero => simp
    | succ d' =>
      let i := pages.length - (d' + 1)
      have hi : i < pages.length := by omega
      have hbw_i := hbw i hi
      by_cases hfr : (pages.getD i default).state = pageFree
      · have hfb := hbw_i.2.1 hfr
        have hsp_pos : 0 < 1 <<< (pages.getD i default).sc_or_ord.toNat := by
          rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
        let sp := 1 <<< (pages.getD i default).sc_or_ord.toNat
        have hskip := hdrop_skip i (i + sp) (by omega) hfb.2.2.1 hfb.2.2.2 hi
        have hwi : w (pages.getD i default) = sp := by
          dsimp only [w]; unfold blockSpan; rw [ite_eq_left hfr]
        have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
        have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
        rw [hidx] at hrec
        change ((pages.drop i).map w).sum ≤ d' + 1
        rw [hskip, hwi]; omega
      · by_cases hlg_i : (pages.getD i default).state = pageLarge
        · have hlb := hbw_i.2.2.1 hlg_i
          let sp := (pages.getD i default).run_pages.toNat
          have hskip := hdrop_skip i (i + sp) (by omega) hlb.2.1 hlb.2.2 hi
          have hwi : w (pages.getD i default) = sp := by
            dsimp only [w]; unfold blockSpan; rw [ite_eq_right hfr, ite_eq_left hlg_i]
          have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
          have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [hskip, hwi]; omega
        · have hwi : w (pages.getD i default) ≤ 1 := by
            dsimp only [w]; unfold blockSpan
            rw [ite_eq_right hfr, ite_eq_right hlg_i]; split <;> omega
          have hrec := ih d' (by omega) (by omega)
          have hidx : pages.length - d' = i + 1 := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
            ← getD_eq_getElem_pm pages hi]
          omega
  have htot := hbound_drop pages.length (Nat.le_refl _)
  rw [Nat.sub_self, List.drop_zero] at htot
  have hle_sum : ∀ (xs : List C0PageMeta),
      (xs.map fun pm => if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum ≤
        (xs.map w).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : (if x.state = pageFree then 1 <<< x.sc_or_ord.toNat else 0) ≤ w x := by
        dsimp only [w]; unfold blockSpan; split <;> omega
      omega
  have hsplit : pages = pages.take pidx ++ [pages[pidx]'hp] ++ pages.drop (pidx + 1) := by
    have h1 := List.take_append_drop pidx pages
    rw [List.drop_eq_getElem_cons hp] at h1
    rw [List.append_assoc]; exact h1.symm
  have hnf_p : (pages[pidx]'hp).state ≠ pageFree := by
    rw [← getD_eq_getElem_pm pages hp]
    rcases hkind with h | h <;> (rw [h]; decide)
  have hfc_eq : freePagesCount pages =
      ((pages.take pidx).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum +
      ((pages.drop (pidx + 1)).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum := by
    unfold freePagesCount
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ite_eq_right hnf_p, Nat.add_zero]
  have htot_eq : (pages.map w).sum =
      ((pages.take pidx).map w).sum + blockSpan (pages.getD pidx default) +
      ((pages.drop (pidx + 1)).map w).sum := by
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ← getD_eq_getElem_pm pages hp]
    rfl
  have h1 := hle_sum (pages.take pidx)
  have h2 := hle_sum (pages.drop (pidx + 1))
  omega

/-- Cast equivalence `(BitVec.setWidth 32 x = BitVec.ofNat 32 k) ↔ (x = BitVec.ofNat 8 k)`. -/
theorem bv8_sw32_eq_iff {x : BitVec 8} {k : Nat} (hk : k < 256) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 k ↔ x = BitVec.ofNat 8 k := by
  constructor <;> intro h
  · apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt (by omega)] at h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h1
  · rw [h]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Decode in-bounds pointer `p` into 32-bit `(page_idx, page_off)` and reconstruct `p`. -/
theorem heapState_decode_ptr {st : HeapState} {h poolBase p : BitVec 64} {poolCap : Nat}
    (hlay : st.LayoutWf h poolBase poolCap)
    (hin : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat) :
    let pidxBv := BitVec.setWidth 32 ((p - st.hdr.data_base) >>> (12 : Nat))
    let poBv := BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)
    pidxBv.toNat = (p.toNat - st.dataBase.toNat) >>> pageShift ∧
    poBv.toNat = (p.toNat - st.dataBase.toNat) &&& pageMask ∧
    pidxBv.toNat < st.numPages ∧
    poBv.toNat < Spec.pageSize ∧
    st.pageAddr pidxBv.toNat + BitVec.ofNat 64 poBv.toNat = p := by
  have hplen := layoutWf_pages_len hlay
  have hnp_max := layoutWf_numPages_le_max hlay
  have hde := layoutWf_dataEnd_toNat hlay
  have hoff_toNat : (p - st.hdr.data_base).toNat = p.toNat - st.dataBase.toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hin.1)
  have hoff_lt : p.toNat - st.dataBase.toNat < Spec.pageSize * st.numPages := by omega
  have hp_div : (p.toNat - st.dataBase.toNat) >>> pageShift < st.numPages := by
    rw [Nat.shiftRight_eq_div_pow]; unfold pageShift Spec.pageSize at *; omega
  have hpidx : (BitVec.setWidth 32 ((p - st.hdr.data_base) >>> 12)).toNat =
      (p.toNat - st.dataBase.toNat) >>> pageShift := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hoff_toNat]
    have hlt' : (p.toNat - st.dataBase.toNat) >>> 12 < 2 ^ 32 := by
      unfold pageShift at hp_div; unfold maxPages at hnp_max; omega
    rw [Nat.mod_eq_of_lt hlt']; rfl
  have hlt4096 : (p.toNat - st.dataBase.toNat) &&& 4095 < 4096 := by
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hpo : (BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)).toNat =
      (p.toNat - st.dataBase.toNat) &&& pageMask := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, hoff_toNat,
      show (4095#64 : BitVec 64).toNat = 4095 from rfl, Nat.mod_eq_of_lt (by omega)]; rfl
  refine ⟨hpidx, hpo, by rw [hpidx]; exact hp_div, by rw [hpo]; exact hlt4096, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hpa := layoutWf_pageAddr_toNat hlay
    (pidx := (BitVec.setWidth 32 ((p - st.hdr.data_base) >>> 12)).toNat)
    (by rw [hpidx]; exact Nat.le_of_lt hp_div)
  have hdiv : (BitVec.setWidth 32 ((p - st.hdr.data_base) >>> 12)).toNat =
      (p.toNat - st.dataBase.toNat) / 4096 := by
    rw [hpidx, Nat.shiftRight_eq_div_pow]; rfl
  have hmod : (BitVec.setWidth 32 ((p - st.hdr.data_base) &&& 4095#64)).toNat =
      (p.toNat - st.dataBase.toNat) % 4096 := by
    rw [hpo]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, hpa, BitVec.toNat_ofNat]
  unfold Spec.pageSize at *; have := p.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Split `(heapMem st ⋆ P) m` to expose `bytes h st.hdr.toBytes` at the front. -/
theorem heapMem_split_hdr {st : HeapState} {h : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr) (hm : (heapMem st ⋆ P) m) :
    (bytes h st.hdr.toBytes ⋆
     (region st.poolBase st.prefixPad ⋆ array (t := i32) (h + 80#64) st.buddyHeads ⋆
      array (t := i32) (h + 176#64) st.slabHeads ⋆ cell (t := i32) (h + 268#64) st.flags ⋆
      pageMetaArray st.metaAddr st.pages ⋆ dataPagesMem st.dataBase st.pages st.pages.length ⋆
      region st.dataEnd st.tailSlack ⋆ P)) m := by
  unfold heapMem at hm; rw [← hha] at hm; exact sep_cast hm (by ac_rfl)

/-- Split `(heapMem st ⋆ P) m` to focus `bytes h st.hdr.toBytes` and `meta[pidx]`. -/
theorem heapMem_split_pageMeta {st : HeapState} {h : BitVec 64} {pidx : BitVec 32}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hha : h = st.hdrAddr) (hp_lt : pidx.toNat < st.pages.length)
    (hm : (heapMem st ⋆ P) m) :
    (bytes h st.hdr.toBytes ⋆
     bytes (st.hdr.meta_ptr + BitVec.setWidth 64 pidx * 48#64)
       (st.pages[pidx.toNat]'hp_lt).toBytes ⋆
     (region st.poolBase st.prefixPad ⋆
      array (t := i32) (h + 80#64) st.buddyHeads ⋆
      array (t := i32) (h + 176#64) st.slabHeads ⋆
      cell (t := i32) (h + 268#64) st.flags ⋆
      pageMetaArray st.metaAddr (st.pages.take pidx.toNat) ⋆
      pageMetaArray (st.metaAddr + BitVec.ofNat 64 (48 * pidx.toNat + 48))
        (st.pages.drop (pidx.toNat + 1)) ⋆
      dataPagesMem st.dataBase st.pages st.pages.length ⋆
      region st.dataEnd st.tailSlack ⋆ P)) m := by
  unfold heapMem at hm
  rw [← hha, pageMetaArray_split_mul st.metaAddr st.pages pidx.toNat hp_lt] at hm
  rw [bv32_sw64_mul48 pidx]
  unfold pageMetaCell HeapState.metaAddr at hm
  unfold HeapState.metaAddr
  exact sep_cast hm (by ac_rfl)

end

end LeanQbe.T.Std.Alloc.Proofs.Lib
