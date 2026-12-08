/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Base

/-!
# Phase 1a Page-Buddy Separation-Logic Specifications (`Std/Alloc/Spec/Buddy.lean`)

Exit-insensitive (`Spec.XFree`, `XPost := fun _ _ _ _ => False`) specifications for all 6 Phase 1a
functions in topological order:
1. `c0_buddy_push` (`c0BuddyPushSpec`)
2. `c0_buddy_unlink` (`c0BuddyUnlinkSpec`)
3. `c0_buddy_alloc` (`c0BuddyAllocSpec`)
4. `c0_buddy_free` (`c0BuddyFreeSpec`)
5. `c0_buddy_free_range` (`c0BuddyFreeRangeSpec`)
6. `c0_heap_init` (`c0HeapInitSpec`)

Plus canonical `specs : List SpecEntry` aligned 1-to-1 with `c0BuddyMod.fns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Spec.Buddy

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec

public section

/-! ## 1. `c0_buddy_push` & `c0_buddy_unlink` -/

/-- `c0_buddy_push(h, pidx, ord)`: absorbs an unclaimed aligned dyadic block `[pidx, pidx + 2^ord)`
and its payload `region` into buddy order `ord`. -/
@[expose] def c0BuddyPushSpec : Spec [i64, i32, i32] [] :=
  fun (h, pidx, ord, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      ord.toNat < numOrders ∧
      pidx.toNat % (1 <<< ord.toNat) = 0 ∧
      RangeUnclaimed st.pages pidx.toNat (1 <<< ord.toNat) ∧
      (heapMem st ⋆ region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        st'.SameLayout st →
        st'.hdr.free_pages = st.hdr.free_pages →
        freePagesCount st'.pages = freePagesCount st.pages + (1 <<< ord.toNat) →
        (∀ j, j < st.pages.length → j ≠ pidx.toNat →
          (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
          (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
          (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
          (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
          (st'.pages.getD j default).bm = (st.pages.getD j default).bm) →
        (st'.pages.getD pidx.toNat default).state = pageFree →
        (st'.pages.getD pidx.toNat default).sc_or_ord = BitVec.ofNat 8 ord.toNat →
        (st'.pages.getD pidx.toNat default).run_pages = BitVec.ofNat 32 (1 <<< ord.toNat) →
        st'.liveAt = st.liveAt →
        (heapMem st' ⋆ R) m' →
        Q () m'

/-- `c0_buddy_unlink(h, pidx, ord)`: removes a `pageFree` block `(pidx, ord)` from
`buddy_head[ord]`, marks it `pageInterior`, and returns its payload `region` to the caller. -/
@[expose] def c0BuddyUnlinkSpec : Spec [i64, i32, i32] [] :=
  fun (h, pidx, ord, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      ord.toNat < numOrders ∧
      pidx.toNat < st.pages.length ∧
      (st.pages.getD pidx.toNat default).state = pageFree ∧
      (st.pages.getD pidx.toNat default).sc_or_ord.toNat = ord.toNat ∧
      (heapMem st ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        st'.SameLayout st →
        st'.hdr.free_pages = st.hdr.free_pages →
        freePagesCount st'.pages + (1 <<< ord.toNat) = freePagesCount st.pages →
        RangeUnclaimed st'.pages pidx.toNat (1 <<< ord.toNat) →
        (∀ j, j < st.pages.length → j ≠ pidx.toNat →
          (st'.pages.getD j default).state = (st.pages.getD j default).state ∧
          (st'.pages.getD j default).sc_or_ord = (st.pages.getD j default).sc_or_ord ∧
          (st'.pages.getD j default).run_pages = (st.pages.getD j default).run_pages ∧
          (st'.pages.getD j default).free_cnt = (st.pages.getD j default).free_cnt ∧
          (st'.pages.getD j default).bm = (st.pages.getD j default).bm) →
        (st'.pages.getD pidx.toNat default).state = pageInterior →
        st'.liveAt = st.liveAt →
        (heapMem st' ⋆ region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m' →
        Q () m'

/-! ## 2. `c0_buddy_alloc` -/

/-- `c0_buddy_alloc(h, ord) -> pidx`: allocates a `2^ord`-page aligned `PAGE_LARGE` block, or
returns `nilPage` iff `ord ≥ 24` or no buddy order `k ≥ ord` is non-empty. -/
@[expose] def c0BuddyAllocSpec : Spec [i64, i32] [i32] :=
  fun (h, ord, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState) (R : Mem 64 → Prop),
      st.Wf h poolBase poolCap ∧
      (heapMem st ⋆ R) m ∧
      ∀ pidx m',
        ((pidx = nilPage ∧
          (numOrders ≤ ord.toNat ∨
            ∀ k : Fin 24, ord.toNat ≤ k.val → st.buddyLists k = []) ∧
          (heapMem st ⋆ R) m') ∨
         (∃ st' : HeapState,
            pidx ≠ nilPage ∧
            ord.toNat < numOrders ∧
            pidx.toNat < st.numPages ∧
            pidx.toNat % (1 <<< ord.toNat) = 0 ∧
            pidx.toNat + (1 <<< ord.toNat) ≤ st.numPages ∧
            st'.Wf h poolBase poolCap ∧
            st'.SameLayout st ∧
            st'.hdr.free_pages.toNat + (1 <<< ord.toNat) = st.hdr.free_pages.toNat ∧
            (st'.pages.getD pidx.toNat default).state = pageLarge ∧
            (st'.pages.getD pidx.toNat default).sc_or_ord = BitVec.ofNat 8 ord.toNat ∧
            (st'.pages.getD pidx.toNat default).run_pages = BitVec.ofNat 32 (1 <<< ord.toNat) ∧
            st.liveAt (st.pageAddr pidx.toNat) = none ∧
            st'.liveAt =
              st.liveAt.insert (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ∧
            (heapMem st' ⋆
              region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m')) →
        Q (pidx, ()) m'

/-! ## 3. `c0_buddy_free` & `c0_buddy_free_range` -/

/-- `c0_buddy_free(h, pidx, ord)`: releases an aligned `2^ord`-page block (either a live
`PAGE_LARGE` block or raw `PAGE_INTERIOR` pages during init/tail-trim) with maximal XOR buddy
coalescing. -/
@[expose] def c0BuddyFreeSpec : Spec [i64, i32, i32] [] :=
  fun (h, pidx, ord, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState)
      (ex : Nat → Prop) (R : Mem 64 → Prop),
      let pm0 := st.pages.getD pidx.toNat default
      let pages0 := st.pages.set pidx.toNat
        { pm0 with state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      NoFreeBuddies st.pages ∧
      st.hdr.free_pages.toNat = freePagesCount st.pages ∧
      ord.toNat < numOrders ∧
      pidx.toNat % (1 <<< ord.toNat) = 0 ∧
      pidx.toNat + (1 <<< ord.toNat) ≤ st.numPages ∧
      st.hdr.free_pages.toNat + (1 <<< ord.toNat) ≤ st.numPages ∧
      (pm0.state = pageInterior ∨
        (pm0.state = pageLarge ∧ pm0.run_pages.toNat = 1 <<< ord.toNat)) ∧
      RangeUnclaimed pages0 pidx.toNat (1 <<< ord.toNat) ∧
      CoveredOutside pages0
        (fun j => ex j ∨ (pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat))) ∧
      (heapMem st ⋆ region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        NoFreeBuddies st'.pages →
        st'.SameLayout st →
        st'.hdr.free_pages.toNat = st.hdr.free_pages.toNat + (1 <<< ord.toNat) →
        st'.hdr.free_pages.toNat = freePagesCount st'.pages →
        CoveredOutside st'.pages ex →
        (∀ lo len, 0 < len →
          (pidx.toNat + (1 <<< ord.toNat) ≤ lo ∨ lo + len ≤ pidx.toNat) →
          RangeUnclaimed pages0 lo len →
          RangeUnclaimed st'.pages lo len) →
        st'.liveAt = st.liveAt.erase (st.pageAddr pidx.toNat) →
        (heapMem st' ⋆ R) m' →
        Q () m'

/-- `c0_buddy_free_range(h, cur, rem)`: dyadically decomposes `[cur, cur + rem)` into aligned
power-of-2 buddy blocks and releases them with coalescing. -/
@[expose] def c0BuddyFreeRangeSpec : Spec [i64, i32, i32] [] :=
  fun (h, cur, rem, ()) m Q _ =>
    ∃ (poolBase : BitVec 64) (poolCap : Nat) (st : HeapState)
      (ex : Nat → Prop) (R : Mem 64 → Prop),
      st.LayoutWf h poolBase poolCap ∧
      st.BuddyMetaWf ∧
      NoFreeBuddies st.pages ∧
      st.hdr.free_pages.toNat = freePagesCount st.pages ∧
      cur.toNat + rem.toNat ≤ st.numPages ∧
      st.hdr.free_pages.toNat + rem.toNat ≤ st.numPages ∧
      RangeUnclaimed st.pages cur.toNat rem.toNat ∧
      CoveredOutside st.pages (fun j => ex j ∨ (cur.toNat ≤ j ∧ j < cur.toNat + rem.toNat)) ∧
      (heapMem st ⋆ region (st.pageAddr cur.toNat) (rem.toNat * pageSize) ⋆ R) m ∧
      ∀ st' : HeapState, ∀ m' : Mem 64,
        st'.LayoutWf h poolBase poolCap →
        st'.BuddyMetaWf →
        NoFreeBuddies st'.pages →
        st'.SameLayout st →
        st'.hdr.free_pages.toNat = st.hdr.free_pages.toNat + rem.toNat →
        st'.hdr.free_pages.toNat = freePagesCount st'.pages →
        CoveredOutside st'.pages ex →
        st'.liveAt = st.liveAt →
        (heapMem st' ⋆ R) m' →
        Q () m'

/-! ## 4. `c0_heap_init` -/

/-- `c0_heap_init(pool_base, pool_cap) -> h`: initializes an empty heap (`live = ∅`,
`free_pages = num_pages`) from a raw contiguous buffer, handling `pool_base = 0#64` via `pad = 16`.
Returns `0#64` iff wraparound or `pool_cap < initPad pool_base + 4416`. -/
@[expose] def c0HeapInitSpec : Spec [i64, i64] [i64] :=
  fun (poolBase, poolCap, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region poolBase poolCap.toNat ⋆ R) m ∧
      ∀ h m',
        ((h = 0#64 ∧
          (2 ^ 64 ≤ poolBase.toNat + poolCap.toNat ∨
            poolCap.toNat < initPad poolBase + heapBytes + pageStride) ∧
          (region poolBase poolCap.toNat ⋆ R) m') ∨
         (∃ st : HeapState,
            h ≠ 0#64 ∧
            h = poolBase + BitVec.ofNat 64 (initPad poolBase) ∧
            h.toNat % 16 = 0 ∧
            poolBase.toNat + poolCap.toNat < 2 ^ 64 ∧
            initPad poolBase + heapBytes + pageStride ≤ poolCap.toNat ∧
            st.Wf h poolBase poolCap.toNat ∧
            st.liveAt = AllocMap.empty ∧
            st.hdr.free_pages.toNat = st.numPages ∧
            (heapMem st ⋆ R) m')) →
        Q (h, ()) m'

/-! ## 5. Exit-Insensitivity (`XFree`) & Canonical Spec Table -/

theorem c0BuddyPushSpec_xfree : c0BuddyPushSpec.XFree := by xfree
theorem c0BuddyUnlinkSpec_xfree : c0BuddyUnlinkSpec.XFree := by xfree
theorem c0BuddyAllocSpec_xfree : c0BuddyAllocSpec.XFree := by xfree
theorem c0BuddyFreeSpec_xfree : c0BuddyFreeSpec.XFree := by xfree
theorem c0BuddyFreeRangeSpec_xfree : c0BuddyFreeRangeSpec.XFree := by xfree
theorem c0HeapInitSpec_xfree : c0HeapInitSpec.XFree := by xfree

@[expose] def e_c0_buddy_push : SpecEntry :=
  { name := "c0_buddy_push", as := [i64, i32, i32], rs := [], spec := c0BuddyPushSpec }

@[expose] def e_c0_buddy_unlink : SpecEntry :=
  { name := "c0_buddy_unlink", as := [i64, i32, i32], rs := [], spec := c0BuddyUnlinkSpec }

@[expose] def e_c0_buddy_alloc : SpecEntry :=
  { name := "c0_buddy_alloc", as := [i64, i32], rs := [i32], spec := c0BuddyAllocSpec }

@[expose] def e_c0_buddy_free : SpecEntry :=
  { name := "c0_buddy_free", as := [i64, i32, i32], rs := [], spec := c0BuddyFreeSpec }

@[expose] def e_c0_buddy_free_range : SpecEntry :=
  { name := "c0_buddy_free_range", as := [i64, i32, i32], rs := [], spec := c0BuddyFreeRangeSpec }

@[expose] def e_c0_heap_init : SpecEntry :=
  { name := "c0_heap_init", as := [i64, i64], rs := [i64], spec := c0HeapInitSpec }

/-- Canonical specification table aligned 1-to-1 with `c0BuddyMod.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ e_c0_buddy_push
  , e_c0_buddy_unlink
  , e_c0_buddy_alloc
  , e_c0_buddy_free
  , e_c0_buddy_free_range
  , e_c0_heap_init
  ]

theorem specs_sigs : specs.map SpecEntry.sig = c0BuddyMod.fns.map Fn.sig := rfl

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem has_c0_buddy_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_buddy_push" c0BuddyPushSpec :=
  h.has (e := e_c0_buddy_push) (by simp [specs]) c0BuddyPushSpec_xfree

theorem has_c0_buddy_unlink {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_buddy_unlink" c0BuddyUnlinkSpec :=
  h.has (e := e_c0_buddy_unlink) (by simp [specs]) c0BuddyUnlinkSpec_xfree

theorem has_c0_buddy_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_buddy_alloc" c0BuddyAllocSpec :=
  h.has (e := e_c0_buddy_alloc) (by simp [specs]) c0BuddyAllocSpec_xfree

theorem has_c0_buddy_free {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_buddy_free" c0BuddyFreeSpec :=
  h.has (e := e_c0_buddy_free) (by simp [specs]) c0BuddyFreeSpec_xfree

theorem has_c0_buddy_free_range {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_buddy_free_range" c0BuddyFreeRangeSpec :=
  h.has (e := e_c0_buddy_free_range) (by simp [specs]) c0BuddyFreeRangeSpec_xfree

theorem has_c0_heap_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "c0_heap_init" c0HeapInitSpec :=
  h.has (e := e_c0_heap_init) (by simp [specs]) c0HeapInitSpec_xfree

end

end LeanQbe.T.Std.Alloc.Spec.Buddy
