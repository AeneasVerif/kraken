/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Src.RcObj

/-!
# Verified RC Object Header Specs & `RcOwned` Bridge (`Std/Alloc/Growable/Spec/RcObj.lean`)

Exit-insensitive (`Spec.XFree`) FrameCalc specifications for all `5` `c0_rc_*` primitives layered
over `C0MultiHeap`, plus the direct separation-logic bridge to `LeanQbe.T.Rep.RcOwned`:
- Raw object-level specs (`c0RcAllocCtorSpec`, `c0RcIncSpec`, `c0RcIsExclusiveSpec`,
  `c0RcFreeLeafSpec`, `c0RcDecSpec`) over `LeanObjHdr.bytesRep.atPtr p hdr` (`cell64 p hdr.toWord`)
- Concrete multi-region RC heap predicate `MultiRcHeapInv R mh H` connecting `MultiHeapInv` to
  `Rep.RcObjHeap β` and `Rep.RcObjCellAt R`, instantiating `multiRcOwnedRep R mh : RcOwnedRep`
- Canonical `rcSpecs` (`5` rows) and closed `growableSpecs := multiHeapSpecs ++ rcSpecs` (`40`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Spec.RcObj

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Src.RcObj

@[expose] public section

/-! ## 1. Pure Header Constructor & Concrete `MultiRcHeapInv` Bridge -/

/-- Exact `LeanObjHdr` initialized by `c0_rc_alloc_ctor(mh, tag, num_objs, scalar_sz)`. -/
def mkCtorHdr (tag numObjs scalarSz : BitVec 32) : LeanObjHdr :=
  let total := 8 + numObjs.toNat * 8 + scalarSz.toNat
  let cs := if total < 65536 then total else 0
  { rc := 1#32
    csSz := BitVec.ofNat 16 cs
    other := numObjs.setWidth 8
    tag := tag.setWidth 8 }

/-- Spatial footprint of one live leaf RC object of allocated capacity
`cap ≥ rcObjPayOff R + R.size`, pairing `RcObjCellAt R p e` with tail slack
`region (p + rcObjPayOff R + R.size) (cap - ...)`. -/
def RcLiveCell {β : Type} (R : BytesRep β) (p : BitVec 64) (cap : Nat) (e : RcObjEntry β) :
    Mem 64 → Prop :=
  let endOff := rcObjPayOff R + R.size
  RcObjCellAt R p e ⋆ region (p + BitVec.ofNat 64 endOff) (cap - endOff)

/-- Iterated separating conjunction of all live RC objects in `addrs` matching `H` and `live`. -/
def rcObjsMem {β : Type} (R : BytesRep β) (live : AllocMap) (H : RcObjHeap β) :
    List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps =>
      (match live p, H p with
       | some cap, some e => RcLiveCell R p cap e
       | _, _ => fun _ => False) ⋆
      rcObjsMem R live H ps

/-- Concrete multi-region RC heap invariant bridging `MultiHeapInv` directly to `Rep.RcObjHeap β`!
Every live pointer in `live` corresponds 1-to-1 to a mapped entry in `H` (`p ≠ 0`, `p % 16 = 0`,
`isTaggedScalar p = false`, `8 + R.size ≤ cap`), backed by `MultiHeapInv mh regs live`. -/
def MultiRcHeapInv {β : Type} (R : BytesRep β) (mh : BitVec 64) (H : RcObjHeap β) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64)),
      addrs.Nodup ∧
      (∀ p, (∃ e, H p = some e) ↔ p ∈ addrs) ∧
      (∀ p, (∃ c, live p = some c) ↔ p ∈ addrs) ∧
      (∀ p c, live p = some c →
        p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ rcObjPayOff R + R.size ≤ c ∧
        c ≤ 2 ^ 64 ∧ p.toNat + c < 2 ^ 64) ∧
      (MultiHeapInv mh regs live ⋆ rcObjsMem R live H addrs) m

/-- Concrete `Logic.Rep.RcOwnedRep (BitVec 64) (RcObjHeap β)` backed by `C0MultiHeap`! -/
def multiRcOwnedRep {β : Type} (R : BytesRep β) (mh : BitVec 64) :
    RcOwnedRep (BitVec 64) (RcObjHeap β) :=
  rcObjRefOwnedRep (MultiRcHeapInv R mh)

/-! ## 2. Exit-Insensitive (`Spec.XFree`) Specifications for `c0_rc_*` (`5` Functions) -/

/-- `c0_rc_alloc_ctor(mh, tag, num_objs, scalar_sz) -> p`: allocates a fresh exclusive (`rc = 1`)
Lean-object constructor in `mh`, storing `mkCtorHdr tag num_objs scalar_sz` at `p` and yielding
writable payload `region (p + 8) (cap - 8)`. -/
def c0RcAllocCtorSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (mh, tag, numObjs, scalarSz, ()) m Q _ =>
    let total := 8 + numObjs.toNat * 8 + scalarSz.toNat
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv mh regs live ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          MultiMayOom regs total ∧
          (MultiHeapInv mh regs live ⋆ R) m') ∨
         (∃ (regs' : List RegionEntry) (cap : Nat),
            SameRegionsGeom regs regs' ∧
            p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
            total ≤ cap ∧ cap = allocCap total ∧
            16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
            (MultiHeapInv mh regs' (live.insert p cap) ⋆
              LeanObjHdr.bytesRep.atPtr p (mkCtorHdr tag numObjs scalarSz) ⋆
              region (p + 8#64) (cap - 8) ⋆ R) m')) →
        Q (p, ()) m'

/-- `c0_rc_inc(p)`: increments `hdr.rc` via `LeanObjHdr.incRc` (no-op on `p = 0`, tagged scalar
`isTaggedScalar p = true`, or persistent `hdr.isPersistent = true`). -/
def c0RcIncSpec : Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    if p = 0#64 ∨ isTaggedScalar p = true then
      Q () m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        hdr.rc.toNat + 1 < 2 ^ 31 ∧
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr.incRc ⋆ R) m' → Q () m'

/-- `c0_rc_is_exclusive(p) -> 1 | 0`: pure read-only exclusivity test (`1#32` iff non-null,
non-scalar, and `hdr.isExcl = true`). -/
def c0RcIsExclusiveSpec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    if p = 0#64 ∨ isTaggedScalar p = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
        Q (if hdr.isExcl then 1#32 else 0#32, ()) m

/-- `c0_rc_free_leaf(mh, p)`: clears the 8-byte header at `p` and releases `(p, cap)` back to `mh`
(no-op on `p = 0` or tagged scalar). -/
def c0RcFreeLeafSpec : Spec [i64, i64] [] :=
  fun (mh, p, ()) m Q _ =>
    if p = 0#64 ∨ isTaggedScalar p = true then
      Q () m
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (cap : Nat) (hdr : LeanObjHdr)
        (R : Mem 64 → Prop),
        live p = some cap ∧
        8 ≤ cap ∧ cap ≤ 2 ^ 64 ∧
        (MultiHeapInv mh regs live ⋆
          LeanObjHdr.bytesRep.atPtr p hdr ⋆
          region (p + 8#64) (cap - 8) ⋆ R) m ∧
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv mh regs' (live.erase p) ⋆ R) m' → Q () m'

/-- `c0_rc_dec(mh, p) -> freed`: decrements `hdr.rc` or frees leaf object when `hdr.isExcl = true`
(returning `1#32` iff freed, `0#32` on null/scalar/persistent/shared). In persistent and shared
branches only the 8-byte header is touched, so any typed payload stays framed inside `R`. -/
def c0RcDecSpec : Spec [i64, i64] [i32] :=
  fun (mh, p, ()) m Q _ =>
    if p = 0#64 ∨ isTaggedScalar p = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        if hdr.isPersistent then
          (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ Q (0#32, ()) m
        else if hdr.isExcl then
          ∃ (regs : List RegionEntry) (live : AllocMap) (cap : Nat),
            live p = some cap ∧
            8 ≤ cap ∧ cap ≤ 2 ^ 64 ∧
            (MultiHeapInv mh regs live ⋆
              LeanObjHdr.bytesRep.atPtr p hdr ⋆
              region (p + 8#64) (cap - 8) ⋆ R) m ∧
            ∀ regs' m', SameRegionsGeom regs regs' →
              (MultiHeapInv mh regs' (live.erase p) ⋆ R) m' → Q (1#32, ()) m'
        else
          hdr.rc.toNat < 2 ^ 31 ∧
          (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
          ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr.decRc ⋆ R) m' → Q (0#32, ()) m'

/-! ## 3. Canonical Specification Tables (`rcSpecs`, `growableSpecs`) -/

def e_c0_rc_alloc_ctor : SpecEntry :=
  { name := "c0_rc_alloc_ctor", as := [i64, i32, i32, i32], rs := [i64],
    spec := c0RcAllocCtorSpec }

def e_c0_rc_inc : SpecEntry :=
  { name := "c0_rc_inc", as := [i64], rs := [], spec := c0RcIncSpec }

def e_c0_rc_is_exclusive : SpecEntry :=
  { name := "c0_rc_is_exclusive", as := [i64], rs := [i32], spec := c0RcIsExclusiveSpec }

def e_c0_rc_free_leaf : SpecEntry :=
  { name := "c0_rc_free_leaf", as := [i64, i64], rs := [], spec := c0RcFreeLeafSpec }

def e_c0_rc_dec : SpecEntry :=
  { name := "c0_rc_dec", as := [i64, i64], rs := [i32], spec := c0RcDecSpec }

/-- Canonical specification table aligned 1-to-1 with `c0_rc_fns` (`5` functions). -/
def rcSpecs : List SpecEntry :=
  [ e_c0_rc_alloc_ctor
  , e_c0_rc_inc
  , e_c0_rc_is_exclusive
  , e_c0_rc_free_leaf
  , e_c0_rc_dec
  ]

/-- Full closed specification table aligned 1-to-1 with `c0GrowableMod.fns` (`40` functions). -/
def growableSpecs : List SpecEntry :=
  multiHeapSpecs ++ rcSpecs

end

public section

theorem c0RcAllocCtorSpec_xfree : c0RcAllocCtorSpec.XFree := by xfree
theorem c0RcIncSpec_xfree : c0RcIncSpec.XFree := by xfree
theorem c0RcIsExclusiveSpec_xfree : c0RcIsExclusiveSpec.XFree := by xfree
theorem c0RcFreeLeafSpec_xfree : c0RcFreeLeafSpec.XFree := by xfree
theorem c0RcDecSpec_xfree : c0RcDecSpec.XFree := by xfree

theorem rcSpecs_sigs : rcSpecs.map SpecEntry.sig = c0_rc_fns.map Fn.sig := rfl

theorem growableSpecs_sigs :
    growableSpecs.map SpecEntry.sig = c0GrowableMod.fns.map Fn.sig := rfl

theorem growableSpecs_nodup : (growableSpecs.map SpecEntry.name).Nodup := by decide

theorem has_c0_rc_alloc_ctor {Γ : Env} (h : Γ.Sat rcSpecs) :
    Γ.Has "c0_rc_alloc_ctor" c0RcAllocCtorSpec :=
  h.has (e := e_c0_rc_alloc_ctor) (by simp [rcSpecs]) c0RcAllocCtorSpec_xfree

theorem has_c0_rc_inc {Γ : Env} (h : Γ.Sat rcSpecs) :
    Γ.Has "c0_rc_inc" c0RcIncSpec :=
  h.has (e := e_c0_rc_inc) (by simp [rcSpecs]) c0RcIncSpec_xfree

theorem has_c0_rc_is_exclusive {Γ : Env} (h : Γ.Sat rcSpecs) :
    Γ.Has "c0_rc_is_exclusive" c0RcIsExclusiveSpec :=
  h.has (e := e_c0_rc_is_exclusive) (by simp [rcSpecs]) c0RcIsExclusiveSpec_xfree

theorem has_c0_rc_free_leaf {Γ : Env} (h : Γ.Sat rcSpecs) :
    Γ.Has "c0_rc_free_leaf" c0RcFreeLeafSpec :=
  h.has (e := e_c0_rc_free_leaf) (by simp [rcSpecs]) c0RcFreeLeafSpec_xfree

theorem has_c0_rc_dec {Γ : Env} (h : Γ.Sat rcSpecs) :
    Γ.Has "c0_rc_dec" c0RcDecSpec :=
  h.has (e := e_c0_rc_dec) (by simp [rcSpecs]) c0RcDecSpec_xfree

end

end LeanQbe.T.Std.Alloc.Growable.Spec.RcObj
