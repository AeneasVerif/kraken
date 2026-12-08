/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Buddy

/-!
# Phase 1b Slab & Public `C0Alloc` Specifications (`Std/Alloc/Spec/Slab.lean`)

Extends Phase 1a `HeapState.Wf` / `HeapInv` cleanly (zero Phase 1a churn) with:
- `SlabFreeBitWf` (`0 < free_cnt ↔ bm ≠ 0#256` on every active `PAGE_SLAB`)
- `LargeDyadicWf` (every live `PAGE_LARGE` is an aligned dyadic block of order `< numOrders`)
- `HeapState.AllocWf` and opaque `AllocHeapInv h poolBase poolCap live`
- Pure `MayOom` necessary condition for non-vacuity OOM refutation
- Exit-insensitive (`Spec.XFree`, `XPost := fun _ _ _ _ => False`) specs for all 21 Phase 1b
  functions in topological order, plus canonical `slabSpecs` and full 27-fn `allocSpecs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Spec.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy

@[expose] public section

/-! ## 1. Extended Heap Invariants & Pure Helpers -/

/-- Every `PAGE_SLAB` descriptor has `0 < free_cnt` iff its 256-bit occupancy bitmap is nonzero. -/
def SlabFreeBitWf (pages : List C0PageMeta) : Prop :=
  ∀ i, i < pages.length → (pages.getD i default).state = pageSlab →
    (0 < (pages.getD i default).free_cnt.toNat ↔ bmTo256 (pages.getD i default).bm ≠ 0#256)

/-- Every live `PAGE_LARGE` descriptor is an aligned dyadic block of order `< numOrders`. -/
def LargeDyadicWf (pages : List C0PageMeta) : Prop :=
  ∀ i, i < pages.length → (pages.getD i default).state = pageLarge →
    ∃ ord : Nat,
      ord < numOrders ∧
      (pages.getD i default).run_pages.toNat = 1 <<< ord ∧
      i % (1 <<< ord) = 0

/-- Extended at-rest well-formedness for the complete `C0Alloc` slab + buddy allocator. -/
def AllocWf (st : HeapState) (h poolBase : BitVec 64) (poolCap : Nat) : Prop :=
  st.Wf h poolBase poolCap ∧ SlabFreeBitWf st.pages ∧ LargeDyadicWf st.pages

/-- Static heap geometry preserved by slab/public operations (excluding telemetry counters). -/
def SameGeom (st st' : HeapState) : Prop :=
  st'.poolBase = st.poolBase ∧
  st'.poolCap = st.poolCap ∧
  st'.hdr.pool_base = st.hdr.pool_base ∧
  st'.hdr.pool_cap = st.hdr.pool_cap ∧
  st'.hdr.meta_ptr = st.hdr.meta_ptr ∧
  st'.hdr.data_base = st.hdr.data_base ∧
  st'.hdr.data_end = st.hdr.data_end ∧
  st'.hdr.num_pages = st.hdr.num_pages ∧
  st'.flags = st.flags

/-- Public opaque heap predicate for the full `C0Alloc` allocator (`HeapInv` + slab/large Wf). -/
def AllocHeapInv (h poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) :
    Mem 64 → Prop :=
  fun m => ∃ st : HeapState, AllocWf st h poolBase poolCap ∧ st.liveAt = live ∧ heapMem st m

/-- Exact depth-4 size-to-class mapping matching `c0_size_to_class(u64 sz)` for `0 ≤ sz ≤ 2048`. -/
def slabSizeToClass (sz : Nat) : Nat :=
  if sz ≤ 16 then 0
  else if sz ≤ 128 then (sz - 1) >>> 4
  else if sz ≤ 448 then
    if sz ≤ 256 then
      if sz ≤ 192 then (if sz ≤ 160 then 8 else 9)
      else (if sz ≤ 224 then 10 else 11)
    else
      if sz ≤ 336 then (if sz ≤ 288 then 12 else 13)
      else (if sz ≤ 400 then 14 else 15)
  else if sz ≤ 816 then
    if sz ≤ 576 then (if sz ≤ 512 then 16 else 17)
    else (if sz ≤ 672 then 18 else 19)
  else if sz ≤ 1360 then
    if sz ≤ 1024 then 20 else 21
  else 22

/-- Exact `ceil(log2(pages))` computed by `c0_pages_to_order` for `1 ≤ pages ≤ maxPages`. -/
def natPagesToOrder (pages : Nat) : Nat :=
  if pages ≤ 1 then 0 else 32 - (BitVec.ofNat 32 (pages - 1)).clz.toNat

/-- Pure 64-bit low-mask slice computed by `c0_slab_init_word(cnt, base)`. -/
def slabInitWordVal (cnt base : Nat) : BitVec 64 :=
  if cnt ≤ base then 0#64
  else if 64 ≤ cnt - base then BitVec.allOnes 64
  else (1#64 <<< (cnt - base)) - 1#64

/-- Pure single-word bitmask computed by `c0_bm_bit_mask(slot, wordIdx)`. -/
def bmBitMaskVal (slot wordIdx : Nat) : BitVec 64 :=
  if slot / 64 = wordIdx then 1#64 <<< (slot % 64) else 0#64

/-- Pure necessary OOM condition for `c0_malloc(_, sz)` (opaque over `AllocHeapInv`, enabling
concrete non-vacuity proofs to refute spurious OOM). -/
def MayOom (h poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (sz : Nat) : Prop :=
  ∃ st : HeapState,
    AllocWf st h poolBase poolCap ∧
    st.liveAt = live ∧
    if sz ≤ 2048 then
      st.hdr.free_pages.toNat = 0
    else
      st.numPages * pageSize < sz ∨
      numOrders ≤ natPagesToOrder ((sz + 4095) / 4096) ∨
      ∀ k : Fin 24, natPagesToOrder ((sz + 4095) / 4096) ≤ k.val → st.buddyLists k = []

/-! ## 2. Pure Size-Class & Bitmap Helper Specifications -/

/-- `c0_size_to_class(sz)`: exact depth-4 decision tree matching `slabSizeToClass`. -/
def c0SizeToClassSpec : Spec [i64] [i32] :=
  fun (sz, ()) m Q _ =>
    ∀ sc : BitVec 32,
      sc.toNat = slabSizeToClass sz.toNat →
      sc.toNat < Spec.numClasses →
      Q (sc, ()) m

/-- `c0_slab_stride(sc)`: exact slot byte stride for class `sc`. -/
def c0SlabStrideSpec : Spec [i32] [i64] :=
  fun (sc, ()) m Q _ =>
    Q (BitVec.ofNat 64 (slabStride sc.toNat), ()) m

/-- `c0_slab_count(sc)`: exact slots-per-page count for class `sc`. -/
def c0SlabCountSpec : Spec [i32] [i32] :=
  fun (sc, ()) m Q _ =>
    Q (BitVec.ofNat 32 (slabCount sc.toNat), ()) m

/-- `c0_slab_recip(sc)`: exact 16-bit magic reciprocal for class `sc`. -/
def c0SlabRecipSpec : Spec [i32] [i32] :=
  fun (sc, ()) m Q _ =>
    Q (BitVec.ofNat 32 (slabRecip sc.toNat), ()) m

/-- `c0_slab_init_word(cnt, base)`: 64-bit word slice of initial free-slot bitmap `bmInitLow`. -/
def c0SlabInitWordSpec : Spec [i32, i32] [i64] :=
  fun (cnt, base, ()) m Q _ =>
    Q (slabInitWordVal cnt.toNat base.toNat, ()) m

/-- `c0_bm_first_bit(w0, w1, w2, w3)`: finds least set bit `< 256` when any word is nonzero. -/
def c0BmFirstBitSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (w0, w1, w2, w3, ()) m Q _ =>
    (w0 ≠ 0#64 ∨ w1 ≠ 0#64 ∨ w2 ≠ 0#64 ∨ w3 ≠ 0#64) ∧
    ∀ slot : BitVec 32,
      slot.toNat < 256 →
      (bmTo256 ⟨[w0, w1, w2, w3], rfl⟩).getLsbD slot.toNat = true →
      Q (slot, ()) m

/-- `c0_bm_bit_mask(slot, word_idx)`: 1-hot mask in word `slot / 64`, `0` in other words. -/
def c0BmBitMaskSpec : Spec [i32, i32] [i64] :=
  fun (slot, wordIdx, ()) m Q _ =>
    slot.toNat < 256 ∧
    Q (bmBitMaskVal slot.toNat wordIdx.toNat, ()) m

/-- `c0_pages_to_order(pages)`: smallest dyadic order `ord` with `pages ≤ 2^ord`. -/
def c0PagesToOrderSpec : Spec [i64] [i32] :=
  fun (pages, ()) m Q _ =>
    1 ≤ pages.toNat ∧
    pages.toNat ≤ maxPages ∧
    ∀ ord : BitVec 32,
      ord.toNat = natPagesToOrder pages.toNat →
      ord.toNat < 32 →
      pages.toNat ≤ 1 <<< ord.toNat →
      Q (ord, ()) m

/-! ## 3. Internal Slab Index-DLL & Slab Alloc/Free Specifications -/

/-- `c0_slab_push(h, pidx, sc, free_cnt)`: pushes a `free_cnt = 0` slab page onto `slab_head[sc]`
and sets its `free_cnt` to `free_cnt ∈ (0, slabCount sc)`. -/
def c0SlabPushSpec : Spec [i64, i32, i32, i32] [] :=
  fun (h, pidx, sc, freeCnt, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      sc.toNat < Spec.numClasses ∧
      pidx.toNat < st.pages.length ∧
      (st.pages.getD pidx.toNat default).state = pageSlab ∧
      (st.pages.getD pidx.toNat default).sc_or_ord.toNat = sc.toNat ∧
      (st.pages.getD pidx.toNat default).free_cnt = 0#16 ∧
      0 < freeCnt.toNat ∧
      freeCnt.toNat < slabCount sc.toNat ∧
      (heapMem st ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        SameGeom st st' →
        st'.hdr.free_pages = st.hdr.free_pages →
        st'.hdr.live_allocs = st.hdr.live_allocs →
        st'.hdr.live_bytes = st.hdr.live_bytes →
        st'.pages.length = st.pages.length →
        (∀ j, j < st.pages.length → j ≠ pidx.toNat →
          (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
          (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
          (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
          (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
          (st'.pages.getD j default).bm = (st.pages.getD j default).bm) →
        (st'.pages.getD pidx.toNat default).state = pageSlab →
        (st'.pages.getD pidx.toNat default).sc_or_ord =
          (st.pages.getD pidx.toNat default).sc_or_ord →
        (st'.pages.getD pidx.toNat default).run_pages =
          (st.pages.getD pidx.toNat default).run_pages →
        (st'.pages.getD pidx.toNat default).free_cnt = BitVec.ofNat 16 freeCnt.toNat →
        (st'.pages.getD pidx.toNat default).bm = (st.pages.getD pidx.toNat default).bm →
        freePagesCount st'.pages = freePagesCount st.pages →
        (AllPagesCovered st.pages → AllPagesCovered st'.pages) →
        (NoFreeBuddies st.pages → NoFreeBuddies st'.pages) →
        st'.liveAt = st.liveAt →
        (heapMem st' ⋆ R) m' →
        Q () m'

/-- `c0_slab_unlink(h, pidx, sc)`: unlinks a `0 < free_cnt` slab page from `slab_head[sc]` and
clears its `free_cnt` to `0`. -/
def c0SlabUnlinkSpec : Spec [i64, i32, i32] [] :=
  fun (h, pidx, sc, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      sc.toNat < Spec.numClasses ∧
      pidx.toNat < st.pages.length ∧
      (st.pages.getD pidx.toNat default).state = pageSlab ∧
      (st.pages.getD pidx.toNat default).sc_or_ord.toNat = sc.toNat ∧
      0 < (st.pages.getD pidx.toNat default).free_cnt.toNat ∧
      (heapMem st ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        SameGeom st st' →
        st'.hdr.free_pages = st.hdr.free_pages →
        st'.hdr.live_allocs = st.hdr.live_allocs →
        st'.hdr.live_bytes = st.hdr.live_bytes →
        st'.pages.length = st.pages.length →
        (∀ j, j < st.pages.length → j ≠ pidx.toNat →
          (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
          (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
          (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
          (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
          (st'.pages.getD j default).bm = (st.pages.getD j default).bm) →
        (st'.pages.getD pidx.toNat default).state = pageSlab →
        (st'.pages.getD pidx.toNat default).sc_or_ord =
          (st.pages.getD pidx.toNat default).sc_or_ord →
        (st'.pages.getD pidx.toNat default).run_pages =
          (st.pages.getD pidx.toNat default).run_pages →
        (st'.pages.getD pidx.toNat default).free_cnt = 0#16 →
        (st'.pages.getD pidx.toNat default).bm = (st.pages.getD pidx.toNat default).bm →
        freePagesCount st'.pages = freePagesCount st.pages →
        (AllPagesCovered st.pages → AllPagesCovered st'.pages) →
        (NoFreeBuddies st.pages → NoFreeBuddies st'.pages) →
        st'.liveAt = st.liveAt →
        (heapMem st' ⋆ R) m' →
        Q () m'

/-- `c0_slab_alloc(h, sc) -> p`: allocates one 16B-aligned slot of class `sc < 23`. -/
def c0SlabAllocSpec : Spec [i64, i32] [i64] :=
  fun (h, sc, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      sc.toNat < Spec.numClasses ∧
      (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          (∃ st : HeapState, AllocWf st h poolBase poolCap ∧ st.liveAt = live ∧
            st.hdr.free_pages.toNat = 0) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ R) m') ∨
         (p ≠ 0#64 ∧
          p.toNat % 16 = 0 ∧
          p.toNat + slabStride sc.toNat < 2 ^ 64 ∧
          live p = none ∧
          (AllocHeapInv h poolBase poolCap (live.insert p (slabStride sc.toNat)) ⋆
            region p (slabStride sc.toNat) ⋆ R) m')) →
        Q (p, ()) m'

/-- `c0_slab_free(h, pidx, po) -> rc`: total division-free slab deallocator for page `pidx`. -/
def c0SlabFreeSpec : Spec [i64, i32, i32] [i32] :=
  fun (h, pidx, po, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      AllocWf st h poolBase poolCap ∧
      pidx.toNat < st.numPages ∧
      po.toNat < Spec.pageSize ∧
      (st.pages.getD pidx.toNat default).state = pageSlab ∧
      let p := st.pageAddr pidx.toNat + BitVec.ofNat 64 po.toNat
      match st.liveAt p with
      | some cap =>
        (heapMem st ⋆ region p cap ⋆ R) m ∧
        ∀ m', (AllocHeapInv h poolBase poolCap (st.liveAt.erase p) ⋆ R) m' → Q (freeOk, ()) m'
      | none =>
        (heapMem st ⋆ R) m ∧
        ∀ err m', err ≠ freeOk →
          (AllocHeapInv h poolBase poolCap st.liveAt ⋆ R) m' → Q (err, ()) m'

/-! ## 4. Bulk Memory Helper Specifications (`c0_zero_words`, `c0_copy_bytes`) -/

/-- `c0_zero_words(dst, nbytes)`: zeroes `nbytes` bytes (`nbytes % 8 = 0`) via 8-byte words. -/
def c0ZeroWordsSpec : Spec [i64, i64] [] :=
  fun (dst, nbytes, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      nbytes.toNat % 8 = 0 ∧
      (region dst nbytes.toNat ⋆ R) m ∧
      ∀ m', (bytes dst (List.replicate nbytes.toNat 0) ⋆ R) m' → Q () m'

/-- `c0_copy_bytes(dst, src, nbytes)`: copies `nbytes` prefix bytes from `src` to disjoint `dst`. -/
def c0CopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, nbytes, ()) m Q _ =>
    ∃ (bsSrc : List UInt8) (capDst : Nat) (R : Mem 64 → Prop),
      nbytes.toNat ≤ bsSrc.length ∧
      nbytes.toNat ≤ capDst ∧
      bsSrc.length ≤ 2 ^ 64 ∧
      capDst ≤ 2 ^ 64 ∧
      (bytes src bsSrc ⋆ region dst capDst ⋆ R) m ∧
      ∀ bsDst : List UInt8, ∀ m',
        bsDst.length = capDst →
        bsDst.take nbytes.toNat = bsSrc.take nbytes.toNat →
        (bytes src bsSrc ⋆ bytes dst bsDst ⋆ R) m' →
        Q () m'

/-! ## 5. Public `C0Alloc` API Specifications (`XPost := fun _ _ _ _ => False`) -/

/-- Exact allocated capacity returned by `c0_malloc(h, sz)` / `c0_calloc` on success. -/
def allocCap (sz : Nat) : Nat :=
  if sz ≤ 2048 then slabStride (slabSizeToClass sz)
  else (1 <<< natPagesToOrder ((sz + 4095) / 4096)) * Spec.pageSize

/-- `c0_malloc(h, sz) -> p`: general-purpose 16B-aligned allocator (`<= 2048 B` slab,
`> 2048 B` buddy). OOM leaves `live` & `R` intact; success yields fresh disjoint `region p cap`. -/
def c0MallocSpec : Spec [i64, i64] [i64] :=
  fun (h, sz, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          MayOom h poolBase poolCap live sz.toNat ∧
          (AllocHeapInv h poolBase poolCap live ⋆ R) m') ∨
         (∃ cap : Nat,
            p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ sz.toNat ≤ cap ∧ cap = allocCap sz.toNat ∧
            16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
            (AllocHeapInv h poolBase poolCap (live.insert p cap) ⋆ region p cap ⋆ R) m')) →
        Q (p, ()) m'

/-- `c0_try_free(h, p) -> err`: total hardened free rejecting double/wild/interior/OOB frees in
`O(1)` without reading payload memory or mutating state. -/
def c0TryFreeSpec : Spec [i64, i64] [i32] :=
  fun (h, p, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      if p = 0#64 then
        (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
        ∀ m', (AllocHeapInv h poolBase poolCap live ⋆ R) m' → Q (freeOk, ()) m'
      else match live p with
      | some cap =>
        (AllocHeapInv h poolBase poolCap live ⋆ region p cap ⋆ R) m ∧
        ∀ m', (AllocHeapInv h poolBase poolCap (live.erase p) ⋆ R) m' → Q (freeOk, ()) m'
      | none =>
        (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
        ∀ err m', err ≠ freeOk →
          (AllocHeapInv h poolBase poolCap live ⋆ R) m' → Q (err, ()) m'

/-- `c0_free(h, p) -> ()`: standard C99 `free` (`p = 0` no-op; live `(p, cap)` reclaimed). -/
def c0FreeSpec : Spec [i64, i64] [] :=
  fun (h, p, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      if p = 0#64 then
        (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
        ∀ m', (AllocHeapInv h poolBase poolCap live ⋆ R) m' → Q () m'
      else
        ∃ cap : Nat, live p = some cap ∧
          (AllocHeapInv h poolBase poolCap live ⋆ region p cap ⋆ R) m ∧
          ∀ m', (AllocHeapInv h poolBase poolCap (live.erase p) ⋆ R) m' → Q () m'

/-- `c0_malloc_usable_size(h, p) -> cap`: pure read-only `O(1)` usable-capacity query. -/
def c0MallocUsableSizeSpec : Spec [i64, i64] [i64] :=
  fun (h, p, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
      ∀ cap : BitVec 64,
        cap.toNat = (if p = 0#64 then 0 else (live p).getD 0) →
        Q (cap, ()) m

/-- `c0_calloc(h, nmemb, esz) -> p`: overflow-checked (`c0_umul128`) zero-filled allocation. -/
def c0CallocSpec : Spec [i64, i64, i64] [i64] :=
  fun (h, nmemb, esz, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          (2 ^ 64 ≤ nmemb.toNat * esz.toNat ∨
            MayOom h poolBase poolCap live (nmemb.toNat * esz.toNat)) ∧
          (AllocHeapInv h poolBase poolCap live ⋆ R) m') ∨
         (∃ cap : Nat,
            nmemb.toNat * esz.toNat < 2 ^ 64 ∧
            p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ nmemb.toNat * esz.toNat ≤ cap ∧
            cap = allocCap (nmemb.toNat * esz.toNat) ∧
            16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
            (AllocHeapInv h poolBase poolCap (live.insert p cap) ⋆
              bytes p (List.replicate cap 0) ⋆ R) m')) →
        Q (p, ()) m'

/-- `c0_freezero(h, p) -> err`: zeroes live `[p, p + cap)` before releasing `(p, cap)`. -/
def c0FreezeroSpec : Spec [i64, i64] [i32] :=
  c0TryFreeSpec

/-- `c0_realloc(h, p, new_sz) -> p'`: preserves `min(oldCap, newSz)` prefix bytes verbatim; on
OOM (`p' = 0`), original `(p, bs)` remains intact! -/
def c0ReallocSpec : Spec [i64, i64, i64] [i64] :=
  fun (h, p, newSz, ()) m Q _ =>
    if p = 0#64 then
      c0MallocSpec (h, newSz, ()) m Q (fun _ _ _ _ => False)
    else
      ∃ (poolBase : BitVec 64) (poolCap : Nat) (live : AllocMap) (R : Mem 64 → Prop)
        (oldCap : Nat) (bs : List UInt8),
        live p = some oldCap ∧
        bs.length = oldCap ∧
        (AllocHeapInv h poolBase poolCap live ⋆ bytes p bs ⋆ R) m ∧
        if newSz = 0#64 then
          ∀ m', (AllocHeapInv h poolBase poolCap (live.erase p) ⋆ R) m' → Q (0#64, ()) m'
        else
          ∀ p' m',
            ((p' = 0#64 ∧
              MayOom h poolBase poolCap live newSz.toNat ∧
              (AllocHeapInv h poolBase poolCap live ⋆ bytes p bs ⋆ R) m') ∨
             (∃ (newCap : Nat) (bs' : List UInt8),
                p' ≠ 0#64 ∧ p'.toNat % 16 = 0 ∧ newSz.toNat ≤ newCap ∧
                newCap ≤ max oldCap (allocCap newSz.toNat) ∧
                16 ≤ newCap ∧ newCap % 16 = 0 ∧ p'.toNat + newCap < 2 ^ 64 ∧
                (live.erase p) p' = none ∧
                bs'.length = newCap ∧
                bs'.take (min oldCap newSz.toNat) = bs.take (min oldCap newSz.toNat) ∧
                (AllocHeapInv h poolBase poolCap ((live.erase p).insert p' newCap) ⋆
                  bytes p' bs' ⋆ R) m')) →
            Q (p', ()) m'

/-! ## 6. Canonical Specification Tables (`slabSpecs` & Full `allocSpecs`) -/

def e_c0_size_to_class : SpecEntry :=
  { name := "c0_size_to_class", as := [i64], rs := [i32], spec := c0SizeToClassSpec }

def e_c0_slab_stride : SpecEntry :=
  { name := "c0_slab_stride", as := [i32], rs := [i64], spec := c0SlabStrideSpec }

def e_c0_slab_count : SpecEntry :=
  { name := "c0_slab_count", as := [i32], rs := [i32], spec := c0SlabCountSpec }

def e_c0_slab_recip : SpecEntry :=
  { name := "c0_slab_recip", as := [i32], rs := [i32], spec := c0SlabRecipSpec }

def e_c0_slab_init_word : SpecEntry :=
  { name := "c0_slab_init_word", as := [i32, i32], rs := [i64], spec := c0SlabInitWordSpec }

def e_c0_bm_first_bit : SpecEntry :=
  { name := "c0_bm_first_bit", as := [i64, i64, i64, i64], rs := [i32], spec := c0BmFirstBitSpec }

def e_c0_bm_bit_mask : SpecEntry :=
  { name := "c0_bm_bit_mask", as := [i32, i32], rs := [i64], spec := c0BmBitMaskSpec }

def e_c0_pages_to_order : SpecEntry :=
  { name := "c0_pages_to_order", as := [i64], rs := [i32], spec := c0PagesToOrderSpec }

def e_c0_slab_push : SpecEntry :=
  { name := "c0_slab_push", as := [i64, i32, i32, i32], rs := [], spec := c0SlabPushSpec }

def e_c0_slab_unlink : SpecEntry :=
  { name := "c0_slab_unlink", as := [i64, i32, i32], rs := [], spec := c0SlabUnlinkSpec }

def e_c0_slab_alloc : SpecEntry :=
  { name := "c0_slab_alloc", as := [i64, i32], rs := [i64], spec := c0SlabAllocSpec }

def e_c0_slab_free : SpecEntry :=
  { name := "c0_slab_free", as := [i64, i32, i32], rs := [i32], spec := c0SlabFreeSpec }

def e_c0_malloc : SpecEntry :=
  { name := "c0_malloc", as := [i64, i64], rs := [i64], spec := c0MallocSpec }

def e_c0_try_free : SpecEntry :=
  { name := "c0_try_free", as := [i64, i64], rs := [i32], spec := c0TryFreeSpec }

def e_c0_free : SpecEntry :=
  { name := "c0_free", as := [i64, i64], rs := [], spec := c0FreeSpec }

def e_c0_malloc_usable_size : SpecEntry :=
  { name := "c0_malloc_usable_size", as := [i64, i64], rs := [i64], spec := c0MallocUsableSizeSpec }

def e_c0_zero_words : SpecEntry :=
  { name := "c0_zero_words", as := [i64, i64], rs := [], spec := c0ZeroWordsSpec }

def e_c0_copy_bytes : SpecEntry :=
  { name := "c0_copy_bytes", as := [i64, i64, i64], rs := [], spec := c0CopyBytesSpec }

def e_c0_calloc : SpecEntry :=
  { name := "c0_calloc", as := [i64, i64, i64], rs := [i64], spec := c0CallocSpec }

def e_c0_freezero : SpecEntry :=
  { name := "c0_freezero", as := [i64, i64], rs := [i32], spec := c0FreezeroSpec }

def e_c0_realloc : SpecEntry :=
  { name := "c0_realloc", as := [i64, i64, i64], rs := [i64], spec := c0ReallocSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_slab_fns` (`21` functions). -/
def slabSpecs : List SpecEntry :=
  [ e_c0_size_to_class
  , e_c0_slab_stride
  , e_c0_slab_count
  , e_c0_slab_recip
  , e_c0_slab_init_word
  , e_c0_bm_first_bit
  , e_c0_bm_bit_mask
  , e_c0_pages_to_order
  , e_c0_slab_push
  , e_c0_slab_unlink
  , e_c0_slab_alloc
  , e_c0_slab_free
  , e_c0_malloc
  , e_c0_try_free
  , e_c0_free
  , e_c0_malloc_usable_size
  , e_c0_zero_words
  , e_c0_copy_bytes
  , e_c0_calloc
  , e_c0_freezero
  , e_c0_realloc
  ]

/-- Full closed specification table aligned 1-to-1 with `c0AllocMod.fns` (`27` functions). -/
def allocSpecs : List SpecEntry :=
  Spec.Buddy.specs ++ slabSpecs

end

public section

theorem AllocHeapInv.toHeapInv {h poolBase : BitVec 64} {poolCap : Nat} {live : AllocMap}
    {m : Mem 64} (hm : AllocHeapInv h poolBase poolCap live m) :
    HeapInv h poolBase poolCap live m := by
  rcases hm with ⟨st, hwf, hlive, hmem⟩
  exact ⟨st, hwf.1, hlive, hmem⟩

theorem c0SizeToClassSpec_xfree : c0SizeToClassSpec.XFree := by xfree
theorem c0SlabStrideSpec_xfree : c0SlabStrideSpec.XFree := by xfree
theorem c0SlabCountSpec_xfree : c0SlabCountSpec.XFree := by xfree
theorem c0SlabRecipSpec_xfree : c0SlabRecipSpec.XFree := by xfree
theorem c0SlabInitWordSpec_xfree : c0SlabInitWordSpec.XFree := by xfree
theorem c0BmFirstBitSpec_xfree : c0BmFirstBitSpec.XFree := by xfree
theorem c0BmBitMaskSpec_xfree : c0BmBitMaskSpec.XFree := by xfree
theorem c0PagesToOrderSpec_xfree : c0PagesToOrderSpec.XFree := by xfree
theorem c0SlabPushSpec_xfree : c0SlabPushSpec.XFree := by xfree
theorem c0SlabUnlinkSpec_xfree : c0SlabUnlinkSpec.XFree := by xfree
theorem c0SlabAllocSpec_xfree : c0SlabAllocSpec.XFree := by xfree
theorem c0SlabFreeSpec_xfree : c0SlabFreeSpec.XFree := by xfree
theorem c0MallocSpec_xfree : c0MallocSpec.XFree := by xfree
theorem c0TryFreeSpec_xfree : c0TryFreeSpec.XFree := by xfree
theorem c0FreeSpec_xfree : c0FreeSpec.XFree := by xfree
theorem c0MallocUsableSizeSpec_xfree : c0MallocUsableSizeSpec.XFree := by xfree
theorem c0ZeroWordsSpec_xfree : c0ZeroWordsSpec.XFree := by xfree
theorem c0CopyBytesSpec_xfree : c0CopyBytesSpec.XFree := by xfree
theorem c0CallocSpec_xfree : c0CallocSpec.XFree := by xfree
theorem c0FreezeroSpec_xfree : c0FreezeroSpec.XFree := by xfree
theorem c0ReallocSpec_xfree : c0ReallocSpec.XFree := by xfree

theorem slabSpecs_sigs : slabSpecs.map SpecEntry.sig = c0_slab_fns.map Fn.sig := rfl

theorem allocSpecs_sigs : allocSpecs.map SpecEntry.sig = c0AllocMod.fns.map Fn.sig := rfl

theorem allocSpecs_nodup : (allocSpecs.map SpecEntry.name).Nodup := by decide

theorem has_c0_size_to_class {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_size_to_class" c0SizeToClassSpec :=
  h.has (e := e_c0_size_to_class) (by simp [slabSpecs]) c0SizeToClassSpec_xfree

theorem has_c0_slab_stride {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_stride" c0SlabStrideSpec :=
  h.has (e := e_c0_slab_stride) (by simp [slabSpecs]) c0SlabStrideSpec_xfree

theorem has_c0_slab_count {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_count" c0SlabCountSpec :=
  h.has (e := e_c0_slab_count) (by simp [slabSpecs]) c0SlabCountSpec_xfree

theorem has_c0_slab_recip {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_recip" c0SlabRecipSpec :=
  h.has (e := e_c0_slab_recip) (by simp [slabSpecs]) c0SlabRecipSpec_xfree

theorem has_c0_slab_init_word {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_init_word" c0SlabInitWordSpec :=
  h.has (e := e_c0_slab_init_word) (by simp [slabSpecs]) c0SlabInitWordSpec_xfree

theorem has_c0_bm_first_bit {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_bm_first_bit" c0BmFirstBitSpec :=
  h.has (e := e_c0_bm_first_bit) (by simp [slabSpecs]) c0BmFirstBitSpec_xfree

theorem has_c0_bm_bit_mask {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_bm_bit_mask" c0BmBitMaskSpec :=
  h.has (e := e_c0_bm_bit_mask) (by simp [slabSpecs]) c0BmBitMaskSpec_xfree

theorem has_c0_pages_to_order {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_pages_to_order" c0PagesToOrderSpec :=
  h.has (e := e_c0_pages_to_order) (by simp [slabSpecs]) c0PagesToOrderSpec_xfree

theorem has_c0_slab_push {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_push" c0SlabPushSpec :=
  h.has (e := e_c0_slab_push) (by simp [slabSpecs]) c0SlabPushSpec_xfree

theorem has_c0_slab_unlink {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_unlink" c0SlabUnlinkSpec :=
  h.has (e := e_c0_slab_unlink) (by simp [slabSpecs]) c0SlabUnlinkSpec_xfree

theorem has_c0_slab_alloc {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_alloc" c0SlabAllocSpec :=
  h.has (e := e_c0_slab_alloc) (by simp [slabSpecs]) c0SlabAllocSpec_xfree

theorem has_c0_slab_free {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_slab_free" c0SlabFreeSpec :=
  h.has (e := e_c0_slab_free) (by simp [slabSpecs]) c0SlabFreeSpec_xfree

theorem has_c0_malloc {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_malloc" c0MallocSpec :=
  h.has (e := e_c0_malloc) (by simp [slabSpecs]) c0MallocSpec_xfree

theorem has_c0_try_free {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_try_free" c0TryFreeSpec :=
  h.has (e := e_c0_try_free) (by simp [slabSpecs]) c0TryFreeSpec_xfree

theorem has_c0_free {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_free" c0FreeSpec :=
  h.has (e := e_c0_free) (by simp [slabSpecs]) c0FreeSpec_xfree

theorem has_c0_malloc_usable_size {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec :=
  h.has (e := e_c0_malloc_usable_size) (by simp [slabSpecs]) c0MallocUsableSizeSpec_xfree

theorem has_c0_zero_words {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_zero_words" c0ZeroWordsSpec :=
  h.has (e := e_c0_zero_words) (by simp [slabSpecs]) c0ZeroWordsSpec_xfree

theorem has_c0_copy_bytes {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_copy_bytes" c0CopyBytesSpec :=
  h.has (e := e_c0_copy_bytes) (by simp [slabSpecs]) c0CopyBytesSpec_xfree

theorem has_c0_calloc {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_calloc" c0CallocSpec :=
  h.has (e := e_c0_calloc) (by simp [slabSpecs]) c0CallocSpec_xfree

theorem has_c0_freezero {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_freezero" c0FreezeroSpec :=
  h.has (e := e_c0_freezero) (by simp [slabSpecs]) c0FreezeroSpec_xfree

theorem has_c0_realloc {Γ : Env} (h : Γ.Sat slabSpecs) :
    Γ.Has "c0_realloc" c0ReallocSpec :=
  h.has (e := e_c0_realloc) (by simp [slabSpecs]) c0ReallocSpec_xfree

end

end LeanQbe.T.Std.Alloc.Spec.Slab
