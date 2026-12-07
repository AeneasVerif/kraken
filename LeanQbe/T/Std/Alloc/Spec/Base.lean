/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Std.Alloc.Src.Header

/-!
# `C0Alloc` Core Specification Model (`Std/Alloc/Spec/Base.lean`)

Unified out-of-band `PageMeta` specification shared by Phase 1a (`PageBuddy`) and Phase 1b (`Slab`):
- `C0PageMeta` (`48` B) and `C0HeapHdr` (`80` B) record-bytes views via `c0_header_record_bytes!`
- `AllocMap` abstract live-allocation map (`empty`, `insert`, `erase`, RAII `erase_insert_of_none`)
- All 23 single-page 16B-aligned slab size classes (`slabStride`, `slabCount`, `slabRecip`,
  and finite completeness theorem `slabRecip_exact : ... := by decide`) + `slabSlots`
- Concrete heap layout (`pageMetaArray`, `pageMem`, `dataPagesMem`, `heapMem`)
- Structural invariants (`PageDll`, `PagesBlockWf`, `RangeUnclaimed`, `CoveredOutside`,
  `AllPagesCovered`, `NoFreeBuddies`, `SlabMetaWf`, `BuddyMetaWf`, `HeapState.Wf`)
- Public opaque `HeapInv h poolBase poolCap live`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0

public section

/-! ## 1. Record-Bytes Views (`C0PageMeta` 48B & `C0HeapHdr` 80B) -/

c0_header_record_bytes! [C0PageMeta, C0HeapHdr] "c0_alloc_internal.h"

/-! ## 2. Allocator Constants & Layout Arithmetic -/

@[expose] def pageShift : Nat := 12
@[expose] def pageSize : Nat := 4096
@[expose] def pageMask : Nat := 4095
@[expose] def heapBytes : Nat := 272
@[expose] def metaBytes : Nat := 48
@[expose] def pageStride : Nat := 4144
@[expose] def numOrders : Nat := 24
@[expose] def numClasses : Nat := 23
@[expose] def nilPage : BitVec 32 := 0xFFFFFFFF#32
@[expose] def maxPages : Nat := 0x7FFFFFFF

@[expose] def pageInterior : BitVec 8 := 0#8
@[expose] def pageFree : BitVec 8 := 1#8
@[expose] def pageLarge : BitVec 8 := 2#8
@[expose] def pageSlab : BitVec 8 := 3#8

@[expose] def freeOk : BitVec 32 := 0#32
@[expose] def freeOob : BitVec 32 := 1#32
@[expose] def freeUnaligned : BitVec 32 := 2#32
@[expose] def freeDouble : BitVec 32 := 3#32

/-- Prefix alignment pad ensuring 16-byte alignment and `h ≠ 0` even when `poolBase = 0#64`. -/
@[expose] def initPad (poolBase : BitVec 64) : Nat :=
  if poolBase = 0#64 then 16 else (16 - (poolBase.toNat % 16)) % 16

/-- Exact managed page count computed by `c0_heap_init` (capped at `maxPages = 2^31 - 1`). -/
@[expose] def calcNumPages (poolBase : BitVec 64) (poolCap : Nat) : Nat :=
  min ((poolCap - initPad poolBase - heapBytes) / pageStride) maxPages

/-- Canonical freshly-zeroed `C0PageMeta` written by `c0_heap_init` before buddy decomposition. -/
@[expose] def initPageMeta : C0PageMeta :=
  { bm := ⟨[0#64, 0#64, 0#64, 0#64], rfl⟩
    next_page := nilPage
    prev_page := nilPage
    run_pages := 0#32
    free_cnt := 0#16
    state := pageInterior
    sc_or_ord := 0#8 }

/-! ## 3. Abstract Live-Allocation Map (`AllocMap`) -/

/-- Abstract live-allocation map: `live p = some cap` iff `p` is live with usable capacity `cap`. -/
abbrev AllocMap := BitVec 64 → Option Nat

@[expose] def AllocMap.empty : AllocMap := fun _ => none

@[expose] def AllocMap.insert (L : AllocMap) (p : BitVec 64) (cap : Nat) : AllocMap :=
  fun q => if q = p then some cap else L q

@[expose] def AllocMap.erase (L : AllocMap) (p : BitVec 64) : AllocMap :=
  fun q => if q = p then none else L q

@[simp, grind =] theorem AllocMap.insert_self (L : AllocMap) (p : BitVec 64) (cap : Nat) :
    (L.insert p cap) p = some cap := by
  simp [AllocMap.insert]

@[simp, grind =] theorem AllocMap.insert_ne (L : AllocMap) {p q : BitVec 64} (h : q ≠ p)
    (cap : Nat) : (L.insert p cap) q = L q := by
  simp [AllocMap.insert, h]

@[simp, grind =] theorem AllocMap.erase_self (L : AllocMap) (p : BitVec 64) :
    (L.erase p) p = none := by
  simp [AllocMap.erase]

@[simp, grind =] theorem AllocMap.erase_ne (L : AllocMap) {p q : BitVec 64} (h : q ≠ p) :
    (L.erase p) q = L q := by
  simp [AllocMap.erase, h]

/-- Key RAII zero-leak identity: allocating fresh `p` (`L p = none`) then freeing `p` restores `L`.
-/
theorem AllocMap.erase_insert_of_none {L : AllocMap} {p : BitVec 64} {cap : Nat}
    (h : L p = none) : (L.insert p cap).erase p = L := by
  funext q
  by_cases hq : q = p <;> simp [AllocMap.erase, AllocMap.insert, hq, h]

/-! ## 4. 23 Single-Page Slab Size Classes & `slabSlots` (Phase 1b Ready) -/

@[expose] def slabStride : Nat → Nat
  | 0  => 16   | 1  => 32   | 2  => 48   | 3  => 64
  | 4  => 80   | 5  => 96   | 6  => 112  | 7  => 128
  | 8  => 160  | 9  => 192  | 10 => 224  | 11 => 256
  | 12 => 288  | 13 => 336  | 14 => 400  | 15 => 448
  | 16 => 512  | 17 => 576  | 18 => 672  | 19 => 816
  | 20 => 1024 | 21 => 1360 | 22 => 2048 | _  => 16

@[expose] def slabCount : Nat → Nat
  | 0  => 256 | 1  => 128 | 2  => 85  | 3  => 64
  | 4  => 51  | 5  => 42  | 6  => 36  | 7  => 32
  | 8  => 25  | 9  => 21  | 10 => 18  | 11 => 16
  | 12 => 14  | 13 => 12  | 14 => 10  | 15 => 9
  | 16 => 8   | 17 => 7   | 18 => 6   | 19 => 5
  | 20 => 4   | 21 => 3   | 22 => 2   | _  => 0

@[expose] def slabRecip : Nat → Nat
  | 0  => 65536 | 1  => 32768 | 2  => 21846 | 3  => 16384
  | 4  => 13108 | 5  => 10923 | 6  => 9363  | 7  => 8192
  | 8  => 6554  | 9  => 5462  | 10 => 4682  | 11 => 4096
  | 12 => 3641  | 13 => 3121  | 14 => 2622  | 15 => 2341
  | 16 => 2048  | 17 => 1821  | 18 => 1561  | 19 => 1286
  | 20 => 1024  | 21 => 772   | 22 => 512   | _  => 0

private theorem slabRecip_bounds :
    ∀ sc : Fin 23,
      let k := slabStride sc.val / 16
      65536 ≤ k * slabRecip sc.val ∧
      k * slabRecip sc.val < 65536 + k ∧
      slabCount sc.val * k ≤ 256 := by
  decide

/-- Completeness proof for division-free reciprocal slot recovery across all 23 classes. -/
theorem slabRecip_exact (sc : Fin 23) (s : Nat) (hs : s < slabCount sc.val) :
    (((s * (slabStride sc.val / 16)) * slabRecip sc.val) >>> 16) = s := by
  have ⟨hlo, hhi, hcnt⟩ := slabRecip_bounds sc
  have hprod : s * (slabStride sc.val / 16) ≤ 256 := by
    calc s * (slabStride sc.val / 16) ≤ slabCount sc.val * (slabStride sc.val / 16) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hs)
      _ ≤ 256 := hcnt
  rw [Nat.shiftRight_eq_div_pow]
  have h16 : (2 : Nat) ^ 16 = 65536 := rfl
  rw [h16, Nat.mul_assoc]
  generalize hkeq : slabStride sc.val / 16 = k at hlo hhi hprod ⊢
  generalize hreq : slabRecip sc.val = r at hlo hhi ⊢
  have hrem : k * r - 65536 < k := by omega
  have hmul_lo : s * 65536 ≤ s * (k * r) := Nat.mul_le_mul_left s hlo
  have hmul_hi : s * (k * r) < s * 65536 + 65536 := by
    have hlt : s * (k * r - 65536) ≤ s * k := Nat.mul_le_mul_left s (Nat.le_of_lt hrem)
    have hsplit : s * (k * r) = s * 65536 + s * (k * r - 65536) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hlo]
    omega
  omega

/-- Pack `C0PageMeta.bm[0..3]` into a single 256-bit occupancy bitmap. -/
@[expose] def bmTo256 (bm : LeanQbe.T.FC.C0Arr (BitVec 64) 4) : BitVec 256 :=
  (bm.get 0).zeroExtend 256 |||
  ((bm.get 1).zeroExtend 256 <<< 64) |||
  ((bm.get 2).zeroExtend 256 <<< 128) |||
  ((bm.get 3).zeroExtend 256 <<< 192)

/-- Pure slot-occupancy query on a `C0PageMeta` descriptor (bit `slot = 1` iff free). -/
@[expose] def C0PageMeta.isSlotFree (pm : C0PageMeta) (slot : Nat) : Bool :=
  (bmTo256 pm.bm).getLsbD slot

/-- Free-slot ownership of one slab page: bit `i` of `bm` = 1 iff slot `i` is owned by the heap. -/
@[expose] def slabSlots (base : BitVec 64) (stride : Nat) (bm : BitVec 256) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | i + 1 =>
      slabSlots base stride bm i ⋆
        if bm.getLsbD i then region (base + BitVec.ofNat 64 (i * stride)) stride else emp

/-! ## 5. Out-of-Band Spatial Predicates (`pageMetaArray`, `dataPagesMem`, `heapMem`) -/

/-- Single 48-byte `C0PageMeta` record at address `a`. -/
@[expose] def pageMetaCell (a : BitVec 64) (pm : C0PageMeta) : Mem 64 → Prop :=
  bytes a pm.toBytes

/-- Flat contiguous array of `C0PageMeta` descriptors (`48` B stride). -/
@[expose] def pageMetaArray (a : BitVec 64) : List C0PageMeta → Mem 64 → Prop
  | [] => emp
  | pm :: pms => pageMetaCell a pm ⋆ pageMetaArray (a + 48#64) pms

/-- Payload ownership contributed by page descriptor `i` (`emp` for `INTERIOR` and live `LARGE`). -/
@[expose] def pageMem (dataBase : BitVec 64) (i : Nat) (pm : C0PageMeta) : Mem 64 → Prop :=
  if pm.state = pageFree then
    region (dataBase + BitVec.ofNat 64 (i * pageSize)) ((1 <<< pm.sc_or_ord.toNat) * pageSize)
  else if pm.state = pageSlab then
    let sc := pm.sc_or_ord.toNat
    let base := dataBase + BitVec.ofNat 64 (i * pageSize)
    let stride := slabStride sc
    let cnt := slabCount sc
    slabSlots base stride (bmTo256 pm.bm) cnt ⋆
      region (base + BitVec.ofNat 64 (cnt * stride)) (pageSize - cnt * stride)
  else
    emp

/-- Iterated separating conjunction of payload ownership across pages `[0..n)`. -/
@[expose] def dataPagesMem (dataBase : BitVec 64) (pages : List C0PageMeta) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => dataPagesMem dataBase pages n ⋆ pageMem dataBase n (pages.getD n default)

/-- Payload ownership across `[0..n) \ {excl}` (for `O(1)` single-page focus/update). -/
@[expose] def dataPagesExcl (dataBase : BitVec 64) (pages : List C0PageMeta) (excl : Nat) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
      dataPagesExcl dataBase pages excl n ⋆
        if n = excl then emp else pageMem dataBase n (pages.getD n default)

/-! ## 6. Pure Structural Invariants (`PageDll`, Dyadic Partition, `HeapState`, `HeapInv`) -/

/-- Page span owned/covered by a descriptor (`0` for interior pages). -/
@[expose] def blockSpan (pm : C0PageMeta) : Nat :=
  if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat
  else if pm.state = pageLarge then pm.run_pages.toNat
  else if pm.state = pageSlab then 1
  else 0

/-- Out-of-band `u32` page-index doubly-linked list inside `pages`. -/
@[expose] def PageDll (pages : List C0PageMeta) : BitVec 32 → BitVec 32 → List Nat → Prop
  | _, hd, [] => hd = nilPage
  | prev, hd, i :: rest =>
      ∃ hi : i < pages.length,
        hd = BitVec.ofNat 32 i ∧
        (pages[i]'hi).prev_page = prev ∧
        PageDll pages (BitVec.ofNat 32 i) (pages[i]'hi).next_page rest

/-- Structural well-formedness of one active `PAGE_SLAB` descriptor (Phase 1b ready). -/
@[expose] def SlabPageWf (pm : C0PageMeta) : Prop :=
  let sc := pm.sc_or_ord.toNat
  sc < numClasses ∧
  pm.free_cnt.toNat < slabCount sc ∧
  (∃ s, s < slabCount sc ∧ (bmTo256 pm.bm).getLsbD s = false) ∧
  (∀ s, slabCount sc ≤ s → s < 256 → (bmTo256 pm.bm).getLsbD s = false)

/-- Local block-span validity across all page descriptors (automatically implies disjointness!). -/
@[expose] def PagesBlockWf (pages : List C0PageMeta) : Prop :=
  ∀ i, i < pages.length →
    let pm := pages.getD i default
    pm.state.toNat ≤ 3 ∧
    (pm.state = pageFree →
      let ord := pm.sc_or_ord.toNat
      ord < numOrders ∧
      i % (1 <<< ord) = 0 ∧
      i + (1 <<< ord) ≤ pages.length ∧
      (∀ j, i < j → j < i + (1 <<< ord) → (pages.getD j default).state = pageInterior)) ∧
    (pm.state = pageLarge →
      1 ≤ pm.run_pages.toNat ∧
      i + pm.run_pages.toNat ≤ pages.length ∧
      (∀ j, i < j → j < i + pm.run_pages.toNat → (pages.getD j default).state = pageInterior)) ∧
    (pm.state = pageSlab → SlabPageWf pm)

/-- Pages `[lo, lo + len)` are all `pageInterior` and not covered by any earlier block. -/
@[expose] def RangeUnclaimed (pages : List C0PageMeta) (lo len : Nat) : Prop :=
  lo + len ≤ pages.length ∧
  (∀ q, lo ≤ q → q < lo + len → (pages.getD q default).state = pageInterior) ∧
  (∀ i, i < lo → (pages.getD i default).state ≠ pageInterior →
    i + blockSpan (pages.getD i default) ≤ lo)

/-- Page `j` lies within some non-interior block `[i, i + blockSpan)`. -/
@[expose] def PageCovered (pages : List C0PageMeta) (j : Nat) : Prop :=
  ∃ i, i ≤ j ∧ i < pages.length ∧
    (pages.getD i default).state ≠ pageInterior ∧
    j < i + blockSpan (pages.getD i default)

/-- Every page `j < pages.length` outside `ex` is covered by a non-interior block. -/
@[expose] def CoveredOutside (pages : List C0PageMeta) (ex : Nat → Prop) : Prop :=
  ∀ j, j < pages.length → ex j ∨ PageCovered pages j

/-- Every page `j < pages.length` is covered by a non-interior block. -/
@[expose] def AllPagesCovered (pages : List C0PageMeta) : Prop :=
  CoveredOutside pages (fun _ => False)

/-- Sum of `2^ord` across all `pageFree` head descriptors in `pages`. -/
@[expose] def freePagesCount (pages : List C0PageMeta) : Nat :=
  (pages.map fun pm => if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum

/-- Maximal buddy coalescing invariant: no two XOR-buddy blocks of the same order `< 23` are
simultaneously `pageFree`. -/
@[expose] def NoFreeBuddies (pages : List C0PageMeta) : Prop :=
  ∀ i, i < pages.length → (pages.getD i default).state = pageFree →
    let ord := (pages.getD i default).sc_or_ord.toNat
    ord + 1 < numOrders →
    let buddy := i ^^^ (1 <<< ord)
    buddy + (1 <<< ord) ≤ pages.length →
    ¬ ((pages.getD buddy default).state = pageFree ∧
       (pages.getD buddy default).sc_or_ord.toNat = ord)

/-- Complete concrete state of a `C0Heap` instance. -/
structure HeapState where
  poolBase   : BitVec 64
  poolCap    : Nat
  hdr        : C0HeapHdr
  buddyHeads : List (BitVec 32)
  slabHeads  : List (BitVec 32)
  flags      : BitVec 32
  pages      : List C0PageMeta
  buddyLists : Fin 24 → List Nat
  slabLists  : Fin 23 → List Nat

@[expose] def HeapState.prefixPad (st : HeapState) : Nat := initPad st.poolBase
@[expose] def HeapState.hdrAddr (st : HeapState) : BitVec 64 :=
  st.poolBase + BitVec.ofNat 64 st.prefixPad
@[expose] def HeapState.metaAddr (st : HeapState) : BitVec 64 := st.hdr.meta_ptr
@[expose] def HeapState.dataBase (st : HeapState) : BitVec 64 := st.hdr.data_base
@[expose] def HeapState.dataEnd (st : HeapState) : BitVec 64 := st.hdr.data_end
@[expose] def HeapState.numPages (st : HeapState) : Nat := st.hdr.num_pages.toNat
@[expose] def HeapState.tailSlack (st : HeapState) : Nat :=
  st.poolCap - (st.prefixPad + heapBytes + pageStride * st.numPages)

/-- Address of payload page `pidx` inside `st`. -/
@[expose] def HeapState.pageAddr (st : HeapState) (pidx : Nat) : BitVec 64 :=
  st.dataBase + BitVec.ofNat 64 (pidx * pageSize)

/-- Static heap geometry preserved across all buddy operations. -/
@[expose] def HeapState.SameLayout (st st' : HeapState) : Prop :=
  st'.poolBase = st.poolBase ∧
  st'.poolCap = st.poolCap ∧
  st'.hdr.pool_base = st.hdr.pool_base ∧
  st'.hdr.pool_cap = st.hdr.pool_cap ∧
  st'.hdr.meta_ptr = st.hdr.meta_ptr ∧
  st'.hdr.data_base = st.hdr.data_base ∧
  st'.hdr.data_end = st.hdr.data_end ∧
  st'.hdr.slab_nonempty = st.hdr.slab_nonempty ∧
  st'.hdr.live_allocs = st.hdr.live_allocs ∧
  st'.hdr.live_bytes = st.hdr.live_bytes ∧
  st'.hdr.num_pages = st.hdr.num_pages ∧
  st'.slabHeads = st.slabHeads ∧
  st'.slabLists = st.slabLists ∧
  st'.flags = st.flags

/-- Full concrete allocator memory: strictly disjoint out-of-band metadata `⋆` free payload. -/
@[expose] def heapMem (st : HeapState) : Mem 64 → Prop :=
  region st.poolBase st.prefixPad ⋆
  bytes st.hdrAddr st.hdr.toBytes ⋆
  array (t := i32) (st.hdrAddr + 80#64) st.buddyHeads ⋆
  array (t := i32) (st.hdrAddr + 176#64) st.slabHeads ⋆
  cell (t := i32) (st.hdrAddr + 268#64) st.flags ⋆
  pageMetaArray st.metaAddr st.pages ⋆
  dataPagesMem st.dataBase st.pages st.pages.length ⋆
  region st.dataEnd st.tailSlack

/-- Static buffer geometry and address-bounds well-formedness. -/
@[expose] def HeapState.LayoutWf (st : HeapState) (h poolBase : BitVec 64) (poolCap : Nat) :
    Prop :=
  st.poolBase = poolBase ∧
  st.poolCap = poolCap ∧
  poolBase.toNat + poolCap < 2 ^ 64 ∧
  initPad poolBase + heapBytes + pageStride ≤ poolCap ∧
  h = st.hdrAddr ∧
  st.hdr.pool_base = poolBase ∧
  st.hdr.pool_cap = BitVec.ofNat 64 poolCap ∧
  st.numPages = calcNumPages poolBase poolCap ∧
  1 ≤ st.numPages ∧
  st.numPages ≤ maxPages ∧
  st.hdr.meta_ptr = h + BitVec.ofNat 64 heapBytes ∧
  st.hdr.data_base = h + BitVec.ofNat 64 (heapBytes + metaBytes * st.numPages) ∧
  st.hdr.data_end = h + BitVec.ofNat 64 (heapBytes + pageStride * st.numPages) ∧
  st.pages.length = st.numPages ∧
  st.buddyHeads.length = numOrders ∧
  st.slabHeads.length = numClasses

/-- Slab freelist and `slab_nonempty` bitmask consistency (Phase 1b ready). -/
@[expose] def HeapState.SlabMetaWf (st : HeapState) : Prop :=
  (∀ sc : Fin 23,
    PageDll st.pages nilPage (st.slabHeads.getD sc.val nilPage) (st.slabLists sc) ∧
    (st.slabLists sc).Nodup ∧
    st.hdr.slab_nonempty.getLsbD sc.val = decide (st.slabLists sc ≠ []) ∧
    (∀ i, i ∈ st.slabLists sc ↔
      i < st.pages.length ∧ (st.pages.getD i default).state = pageSlab ∧
      (st.pages.getD i default).sc_or_ord.toNat = sc.val ∧
      0 < (st.pages.getD i default).free_cnt.toNat)) ∧
  (∀ k, numClasses ≤ k → k < 64 → st.hdr.slab_nonempty.getLsbD k = false)

/-- Buddy freelist, `buddy_nonempty`, block-span, and slab-meta structural consistency. -/
@[expose] def HeapState.BuddyMetaWf (st : HeapState) : Prop :=
  PagesBlockWf st.pages ∧
  (∀ k : Fin 24,
    PageDll st.pages nilPage (st.buddyHeads.getD k.val nilPage) (st.buddyLists k) ∧
    (st.buddyLists k).Nodup ∧
    st.hdr.buddy_nonempty.getLsbD k.val = decide (st.buddyLists k ≠ []) ∧
    (∀ i, i ∈ st.buddyLists k ↔
      i < st.pages.length ∧ (st.pages.getD i default).state = pageFree ∧
      (st.pages.getD i default).sc_or_ord.toNat = k.val)) ∧
  (∀ k, numOrders ≤ k → k < 64 → st.hdr.buddy_nonempty.getLsbD k = false) ∧
  st.SlabMetaWf

/-- Full at-rest heap invariant. -/
@[expose] def HeapState.Wf (st : HeapState) (h poolBase : BitVec 64) (poolCap : Nat) : Prop :=
  st.LayoutWf h poolBase poolCap ∧
  st.BuddyMetaWf ∧
  AllPagesCovered st.pages ∧
  NoFreeBuddies st.pages ∧
  st.hdr.free_pages.toNat = freePagesCount st.pages

/-- Pure computable view of live allocations determined solely by out-of-band `st.pages`. -/
@[expose] def HeapState.liveAt (st : HeapState) : AllocMap := fun p =>
  if st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat then
    let off := p.toNat - st.dataBase.toNat
    let pidx := off >>> pageShift
    let po := off &&& pageMask
    match st.pages[pidx]? with
    | some pm =>
      if pm.state = pageLarge ∧ po = 0 then some (pm.run_pages.toNat * pageSize)
      else if pm.state = pageSlab then
        let sc := pm.sc_or_ord.toNat
        let stride := slabStride sc
        if po % stride = 0 ∧ po / stride < slabCount sc ∧ !pm.isSlotFree (po / stride) then
          some stride
        else none
      else none
    | none => none
  else none

/-- Public opaque heap predicate: callers never unfold `HeapState`, `C0PageMeta`, or `slabSlots`. -/
@[expose] def HeapInv (h poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) :
    Mem 64 → Prop :=
  fun m => ∃ st : HeapState, st.Wf h poolBase poolCap ∧ st.liveAt = live ∧ heapMem st m

end

end LeanQbe.T.Std.Alloc.Spec
