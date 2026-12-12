/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

/-!
# Growable Multi-Region Allocator Specification (`Std/Alloc/Growable/Spec/MultiHeap.lean`)

Separation-logic model and exit-insensitive (`Spec.XFree`) specifications for all `8` `C0MultiHeap`
functions composing `Std.Alloc` `AllocHeapInv` regions as an iterated separating conjunction:
- `RegionEntry`, `DisjointInterval`, `RegionsDisjoint`, `multiLive`
- `regionsMem`, `regionsMemExcl`, `MultiHeapState`, `MultiHeapState.Wf`, `MultiHeapInv`
- `c0MheapInitSpec`, `c0MheapAddRegionSpec`, `c0MheapFindRegionSpec`, `c0MheapMallocSpec`,
  `c0MheapTryFreeSpec`, `c0MheapFreeSpec`, `c0MheapUsableSizeSpec`, `c0MheapReallocSpec`
- Canonical `mheapSpecs` (`8` rows) and closed `multiHeapSpecs := allocSpecs ++ mheapSpecs` (`35`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

@[expose] public section

/-! ## 1. Multi-Region Constants, Region Descriptors & Spatial Predicates -/

def mheapMaxRegions : Nat := 64
def mheapBytes : Nat := 1552

/-- Logical descriptor of one registered `C0Heap` region inside a `C0MultiHeap`. -/
structure RegionEntry where
  h    : BitVec 64
  base : BitVec 64
  cap  : Nat
  live : AllocMap

/-- Two non-wrapping byte intervals `[b1, b1 + len1)` and `[b2, b2 + len2)` are disjoint. -/
def DisjointInterval (b1 : BitVec 64) (len1 : Nat) (b2 : BitVec 64) (len2 : Nat) : Prop :=
  b1.toNat + len1 ≤ b2.toNat ∨ b2.toNat + len2 ≤ b1.toNat

/-- Pointer `p` lies inside the byte interval `[r.base, r.base + r.cap)`. -/
def RegionEntry.contains (r : RegionEntry) (p : BitVec 64) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.cap

/-- Basic geometric validity of a registered region entry. -/
def RegionEntry.Wf (r : RegionEntry) : Prop :=
  r.h ≠ 0#64 ∧
  r.h = r.base + BitVec.ofNat 64 (initPad r.base) ∧
  r.h.toNat % 16 = 0 ∧
  r.base.toNat + r.cap < 2 ^ 64 ∧
  initPad r.base + heapBytes + pageStride ≤ r.cap ∧
  ∀ p c, r.live p = some c → r.contains p

/-- Pairwise disjointness across all registered regions. -/
def RegionsDisjoint (regs : List RegionEntry) : Prop :=
  ∀ i j (hi : i < regs.length) (hj : j < regs.length), i ≠ j →
    DisjointInterval (regs[i]'hi).base (regs[i]'hi).cap (regs[j]'hj).base (regs[j]'hj).cap

/-- Aggregate live-allocation map formed by taking the union across all registered regions. -/
def multiLive : List RegionEntry → AllocMap
  | [] => AllocMap.empty
  | r :: rs => fun p => match r.live p with | some c => some c | none => multiLive rs p

/-- Iterated separating conjunction of per-region `AllocHeapInv` footprints. -/
def regionsMem : List RegionEntry → Mem 64 → Prop
  | [] => emp
  | r :: rs => AllocHeapInv r.h r.base r.cap r.live ⋆ regionsMem rs

/-- Iterated separating conjunction of per-region `AllocHeapInv` footprints excluding index `excl`.
-/
def regionsMemExcl (excl : Nat) : Nat → List RegionEntry → Mem 64 → Prop
  | _, [] => emp
  | idx, r :: rs =>
      (if idx = excl then emp else AllocHeapInv r.h r.base r.cap r.live) ⋆
        regionsMemExcl excl (idx + 1) rs

/-- Raw uninitialized `C0MultiHeap` struct header (`1552` B = `2` scalar `u64` + `3 × 64` `u64`s).
-/
def mheapSlot (mh : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (nr act : BitVec 64) (hs bs es : List (BitVec 64)),
      hs.length = mheapMaxRegions ∧
      bs.length = mheapMaxRegions ∧
      es.length = mheapMaxRegions ∧
      (cell64 mh nr ⋆
       cell64 (mh + 8#64) act ⋆
       array64 (mh + 16#64) hs ⋆
       array64 (mh + 528#64) bs ⋆
       array64 (mh + 1040#64) es) m

/-- Complete concrete state of a `C0MultiHeap` (`header arrays + registered regions`). -/
structure MultiHeapState where
  active : Nat
  heaps  : List (BitVec 64)
  bases  : List (BitVec 64)
  ends   : List (BitVec 64)
  regs   : List RegionEntry

/-- Concrete spatial memory of a `C0MultiHeap` header plus all registered `C0Heap` regions. -/
def mheapMem (mh : BitVec 64) (st : MultiHeapState) : Mem 64 → Prop :=
  cell64 mh (BitVec.ofNat 64 st.regs.length) ⋆
  cell64 (mh + 8#64) (BitVec.ofNat 64 st.active) ⋆
  array64 (mh + 16#64) st.heaps ⋆
  array64 (mh + 528#64) st.bases ⋆
  array64 (mh + 1040#64) st.ends ⋆
  regionsMem st.regs

/-- Structural well-formedness of a `MultiHeapState`. -/
def MultiHeapState.Wf (st : MultiHeapState) : Prop :=
  st.regs.length ≤ mheapMaxRegions ∧
  st.heaps.length = mheapMaxRegions ∧
  st.bases.length = mheapMaxRegions ∧
  st.ends.length = mheapMaxRegions ∧
  (st.regs.length = 0 → st.active = 0) ∧
  (0 < st.regs.length → st.active < st.regs.length) ∧
  RegionsDisjoint st.regs ∧
  ∀ i (hi : i < st.regs.length),
    let r := st.regs[i]'hi
    r.Wf ∧
    st.heaps.getD i 0#64 = r.h ∧
    st.bases.getD i 0#64 = r.base ∧
    st.ends.getD i 0#64 = r.base + BitVec.ofNat 64 r.cap

/-- Public opaque multi-region allocator invariant parameterized by `mh`, region list `regs`,
and aggregate live map `live`. -/
def MultiHeapInv (mh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) :
    Mem 64 → Prop :=
  fun m =>
    ∃ st : MultiHeapState, st.Wf ∧ st.regs = regs ∧ multiLive regs = live ∧ mheapMem mh st m

/-- Necessary OOM condition across all registered regions for `c0_mheap_malloc`. -/
def MultiMayOom (regs : List RegionEntry) (sz : Nat) : Prop :=
  ∀ r ∈ regs, MayOom r.h r.base r.cap r.live sz

/-- Region-level geometry snapshot preserved across `malloc`/`free`/`realloc`. -/
def SameRegionsGeom (regs regs' : List RegionEntry) : Prop :=
  regs'.length = regs.length ∧
  ∀ i (hi : i < regs.length) (hi' : i < regs'.length),
    (regs'[i]'hi').h = (regs[i]'hi).h ∧
    (regs'[i]'hi').base = (regs[i]'hi).base ∧
    (regs'[i]'hi').cap = (regs[i]'hi).cap

/-! ## 2. Exit-Insensitive (`Spec.XFree`) Specifications for `C0MultiHeap` (`8` Functions) -/

/-- `c0_mheap_init(mh)`: initializes an empty `C0MultiHeap` (`regs = []`, `live = ∅`). -/
def c0MheapInitSpec : Spec [i64] [] :=
  fun (mh, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (mheapSlot mh ⋆ R) m ∧
      ∀ m', (MultiHeapInv mh [] AllocMap.empty ⋆ R) m' → Q () m'

/-- `c0_mheap_add_region(mh, base, len) -> 1 | 0`: validates capacity, non-overflow, and interval
disjointness, initializes a fresh `C0Heap` via `c0_heap_init` (preserving base-0 `pad = 16`!),
and appends it to `regs` (leaving `live` unchanged). On failure (`0`), leaves `mh` and raw
`region base len` untouched. -/
def c0MheapAddRegionSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, base, len, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv mh regs live ⋆ region base len.toNat ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (mheapMaxRegions ≤ regs.length ∨
            len = 0#64 ∨
            2 ^ 64 ≤ base.toNat + len.toNat ∨
            len.toNat < initPad base + heapBytes + pageStride ∨
            ∃ r ∈ regs, ¬ DisjointInterval base len.toNat r.base r.cap) ∧
          (MultiHeapInv mh regs live ⋆ region base len.toNat ⋆ R) m') ∨
         (ok = 1#64 ∧
          regs.length < mheapMaxRegions ∧
          base.toNat + len.toNat < 2 ^ 64 ∧
          initPad base + heapBytes + pageStride ≤ len.toNat ∧
          let h := base + BitVec.ofNat 64 (initPad base)
          let rNew : RegionEntry :=
            { h := h, base := base, cap := len.toNat, live := AllocMap.empty }
          h ≠ 0#64 ∧ h.toNat % 16 = 0 ∧
          (MultiHeapInv mh (regs ++ [rNew]) live ⋆ R) m')) →
        Q (ok, ()) m'

/-- `c0_mheap_find_region(mh, p) -> idx`: read-only region lookup returning unique
`i < regs.length` containing `p` (`p ≠ 0`), or `64` (`mheapMaxRegions`) if none contains `p`. -/
def c0MheapFindRegionSpec : Spec [i64, i64] [i64] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (st : MultiHeapState) (R : Mem 64 → Prop),
      st.Wf ∧
      (mheapMem mh st ⋆ R) m ∧
      ∀ idx : BitVec 64,
        ((idx.toNat < st.regs.length ∧
          p ≠ 0#64 ∧
          ∃ hi : idx.toNat < st.regs.length, (st.regs[idx.toNat]'hi).contains p) ∨
         (idx = BitVec.ofNat 64 mheapMaxRegions ∧
          (p = 0#64 ∨ ∀ r ∈ st.regs, ¬ r.contains p))) →
        Q (idx, ()) m

/-- `c0_mheap_malloc(mh, sz) -> p`: allocates a 16-byte-aligned block across registered regions
(`active` fast path + fallback scan). Preserves region geometry; returns `0` only on `MultiMayOom`.
-/
def c0MheapMallocSpec : Spec [i64, i64] [i64] :=
  fun (mh, sz, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv mh regs live ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          MultiMayOom regs sz.toNat ∧
          (MultiHeapInv mh regs live ⋆ R) m') ∨
         (∃ (regs' : List RegionEntry) (cap : Nat),
            SameRegionsGeom regs regs' ∧
            p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ sz.toNat ≤ cap ∧ cap = allocCap sz.toNat ∧
            16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
            (MultiHeapInv mh regs' (live.insert p cap) ⋆ region p cap ⋆ R) m')) →
        Q (p, ()) m'

/-- `c0_mheap_try_free(mh, p) -> err`: hardened total cross-region free rejecting OOB, wild,
unaligned, interior, and double frees without mutating state or reading user memory. -/
def c0MheapTryFreeSpec : Spec [i64, i64] [i32] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      if p = 0#64 then
        (MultiHeapInv mh regs live ⋆ R) m ∧
        ∀ m', (MultiHeapInv mh regs live ⋆ R) m' → Q (freeOk, ()) m'
      else match live p with
      | some cap =>
        (MultiHeapInv mh regs live ⋆ region p cap ⋆ R) m ∧
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv mh regs' (live.erase p) ⋆ R) m' → Q (freeOk, ()) m'
      | none =>
        (MultiHeapInv mh regs live ⋆ R) m ∧
        ∀ err m', err ≠ freeOk →
          (MultiHeapInv mh regs live ⋆ R) m' → Q (err, ()) m'

/-- `c0_mheap_free(mh, p) -> ()`: standard C99 cross-region free (`p = 0` no-op; live `(p, cap)`
reclaimed). -/
def c0MheapFreeSpec : Spec [i64, i64] [] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      if p = 0#64 then
        (MultiHeapInv mh regs live ⋆ R) m ∧
        ∀ m', (MultiHeapInv mh regs live ⋆ R) m' → Q () m'
      else
        ∃ cap : Nat, live p = some cap ∧
          (MultiHeapInv mh regs live ⋆ region p cap ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv mh regs' (live.erase p) ⋆ R) m' → Q () m'

/-- `c0_mheap_usable_size(mh, p) -> cap`: pure read-only cross-region usable capacity query. -/
def c0MheapUsableSizeSpec : Spec [i64, i64] [i64] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv mh regs live ⋆ R) m ∧
      ∀ cap : BitVec 64,
        cap.toNat = (if p = 0#64 then 0 else (live p).getD 0) →
        Q (cap, ()) m

/-- `c0_mheap_realloc(mh, p, new_sz) -> p'`: in-region fast path + cross-region growth preserving
`min(oldCap, newSz)` prefix bytes verbatim; on OOM (`p' = 0`), original `(p, bs)` remains intact! -/
def c0MheapReallocSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, p, newSz, ()) m Q _ =>
    if p = 0#64 then
      c0MheapMallocSpec (mh, newSz, ()) m Q (fun _ _ _ _ => False)
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop)
        (oldCap : Nat) (bs : List UInt8),
        live p = some oldCap ∧
        bs.length = oldCap ∧
        (MultiHeapInv mh regs live ⋆ bytes p bs ⋆ R) m ∧
        if newSz = 0#64 then
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv mh regs' (live.erase p) ⋆ R) m' → Q (0#64, ()) m'
        else
          ∀ p' m',
            ((p' = 0#64 ∧
              MultiMayOom regs newSz.toNat ∧
              (MultiHeapInv mh regs live ⋆ bytes p bs ⋆ R) m') ∨
             (∃ (regs' : List RegionEntry) (newCap : Nat) (bs' : List UInt8),
                SameRegionsGeom regs regs' ∧
                p' ≠ 0#64 ∧ p'.toNat % 16 = 0 ∧ newSz.toNat ≤ newCap ∧
                newCap ≤ max oldCap (allocCap newSz.toNat) ∧
                16 ≤ newCap ∧ newCap % 16 = 0 ∧ p'.toNat + newCap < 2 ^ 64 ∧
                (live.erase p) p' = none ∧
                bs'.length = newCap ∧
                bs'.take (min oldCap newSz.toNat) = bs.take (min oldCap newSz.toNat) ∧
                (MultiHeapInv mh regs' ((live.erase p).insert p' newCap) ⋆
                  bytes p' bs' ⋆ R) m')) →
            Q (p', ()) m'

/-! ## 3. Canonical Specification Tables (`mheapSpecs`, `multiHeapSpecs`) -/

def e_c0_mheap_init : SpecEntry :=
  { name := "c0_mheap_init", as := [i64], rs := [], spec := c0MheapInitSpec }

def e_c0_mheap_add_region : SpecEntry :=
  { name := "c0_mheap_add_region", as := [i64, i64, i64], rs := [i64],
    spec := c0MheapAddRegionSpec }

def e_c0_mheap_find_region : SpecEntry :=
  { name := "c0_mheap_find_region", as := [i64, i64], rs := [i64],
    spec := c0MheapFindRegionSpec }

def e_c0_mheap_malloc : SpecEntry :=
  { name := "c0_mheap_malloc", as := [i64, i64], rs := [i64], spec := c0MheapMallocSpec }

def e_c0_mheap_try_free : SpecEntry :=
  { name := "c0_mheap_try_free", as := [i64, i64], rs := [i32], spec := c0MheapTryFreeSpec }

def e_c0_mheap_free : SpecEntry :=
  { name := "c0_mheap_free", as := [i64, i64], rs := [], spec := c0MheapFreeSpec }

def e_c0_mheap_usable_size : SpecEntry :=
  { name := "c0_mheap_usable_size", as := [i64, i64], rs := [i64],
    spec := c0MheapUsableSizeSpec }

def e_c0_mheap_realloc : SpecEntry :=
  { name := "c0_mheap_realloc", as := [i64, i64, i64], rs := [i64], spec := c0MheapReallocSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_mheap_fns` (`8` functions). -/
def mheapSpecs : List SpecEntry :=
  [ e_c0_mheap_init
  , e_c0_mheap_add_region
  , e_c0_mheap_find_region
  , e_c0_mheap_malloc
  , e_c0_mheap_try_free
  , e_c0_mheap_free
  , e_c0_mheap_usable_size
  , e_c0_mheap_realloc
  ]

/-- Closed specification table aligned 1-to-1 with `c0MultiHeapMod.fns` (`35` functions). -/
def multiHeapSpecs : List SpecEntry :=
  Spec.Slab.allocSpecs ++ mheapSpecs

end

public section

theorem c0MheapInitSpec_xfree : c0MheapInitSpec.XFree := by xfree
theorem c0MheapAddRegionSpec_xfree : c0MheapAddRegionSpec.XFree := by xfree
theorem c0MheapFindRegionSpec_xfree : c0MheapFindRegionSpec.XFree := by xfree
theorem c0MheapMallocSpec_xfree : c0MheapMallocSpec.XFree := by xfree
theorem c0MheapTryFreeSpec_xfree : c0MheapTryFreeSpec.XFree := by xfree
theorem c0MheapFreeSpec_xfree : c0MheapFreeSpec.XFree := by xfree
theorem c0MheapUsableSizeSpec_xfree : c0MheapUsableSizeSpec.XFree := by xfree
theorem c0MheapReallocSpec_xfree : c0MheapReallocSpec.XFree := by xfree

theorem mheapSpecs_sigs : mheapSpecs.map SpecEntry.sig = c0_mheap_fns.map Fn.sig := rfl

theorem multiHeapSpecs_sigs :
    multiHeapSpecs.map SpecEntry.sig = c0MultiHeapMod.fns.map Fn.sig := rfl

theorem multiHeapSpecs_nodup : (multiHeapSpecs.map SpecEntry.name).Nodup := by decide

theorem has_c0_mheap_init {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_init" c0MheapInitSpec :=
  h.has (e := e_c0_mheap_init) (by simp [mheapSpecs]) c0MheapInitSpec_xfree

theorem has_c0_mheap_add_region {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_add_region" c0MheapAddRegionSpec :=
  h.has (e := e_c0_mheap_add_region) (by simp [mheapSpecs]) c0MheapAddRegionSpec_xfree

theorem has_c0_mheap_find_region {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_find_region" c0MheapFindRegionSpec :=
  h.has (e := e_c0_mheap_find_region) (by simp [mheapSpecs]) c0MheapFindRegionSpec_xfree

theorem has_c0_mheap_malloc {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
  h.has (e := e_c0_mheap_malloc) (by simp [mheapSpecs]) c0MheapMallocSpec_xfree

theorem has_c0_mheap_try_free {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_try_free" c0MheapTryFreeSpec :=
  h.has (e := e_c0_mheap_try_free) (by simp [mheapSpecs]) c0MheapTryFreeSpec_xfree

theorem has_c0_mheap_free {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
  h.has (e := e_c0_mheap_free) (by simp [mheapSpecs]) c0MheapFreeSpec_xfree

theorem has_c0_mheap_usable_size {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_usable_size" c0MheapUsableSizeSpec :=
  h.has (e := e_c0_mheap_usable_size) (by simp [mheapSpecs]) c0MheapUsableSizeSpec_xfree

theorem has_c0_mheap_realloc {Γ : Env} (h : Γ.Sat mheapSpecs) :
    Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
  h.has (e := e_c0_mheap_realloc) (by simp [mheapSpecs]) c0MheapReallocSpec_xfree

end

end LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
