/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Runtime Slab State, Heap Objects, and Cross-Layer Contracts (`Runtime.Spec.Core`)

Pure shared definitions imported across `Rt`, `BigNum`, `Containers`, `Strings`, `Ffi`,
`Lib.AllocCompat`, and `Lib.NatAllocCompat` (`0` theorems, `0` cross-subsystem `Spec` imports):

- Runtime constants, small/large freelists (`smallFreeNode`, `smallFreeList`, `smallPoolsAt`,
  `largeFreeNode`, `largeSeg`), slab state (`RtC0State`, `rtC0Inv`, `initRtC0State`), heap
  objects (`LcnfObj`, `LcnfObj.Wf`, `lcnfObjMem`, `lcnfHeap`, `RcSound`, `freeObjLayout`), and
  Perceus relational postconditions (`NonPersistReach`, `DecColdRel`, `MarkPersistRel`,
  `CloUnderIncRel`).
- Cross-layer R0 contracts referenced in downstream `externSpecs` (`lcnfAllocRemSpec`,
  `lcnfFreeObjSpec`, `lcnfDecRefColdSpec`, `lcnfMarkPersistentSpec`).
- Cross-layer R2 container constants, predicates, and extern-referenced contracts (`baMaxCap`,
  `arrMaxCap`, `panicCapCode`, `panicOobCode`, `baAllocBytes`, `arrAllocBytes`, `baHeaderWord`,
  `arrHeaderWord`, `mkBaObj`, `mkArrObj`, `BaCanon`, `ArrCanon`, `incRcVal`, `decNonExclRc`,
  `cmpByteSlices`, `HandlesRcSound`, `DecObjRel`, `r2IncObjSpec`, `r2DecObjSpec`,
  `r2MemCopyBytesSpec`, `r2CmpByteSlicesSpec`, `r2AllocSarraySpec`, `r2AllocArraySpec`).
- Cross-layer R2b helpers referenced by `Ffi` (`boxNat`, `MpzCanon`).

`RtC0State`, `LcnfObj`, `BaCanon`, and `ArrCanon` remain in `LeanQbe.T.LeanLCNF` so dot-notation
extensions across existing `LeanLCNF` modules resolve seamlessly.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Runtime Constants & Dynamic Object Tags -/

/-- Minimum object cell size (`16` bytes). -/
@[expose] def rtMinObjBytes : Nat := 16

/-- Exclusive upper bound (`2^28` bytes) on single heap object size. -/
@[expose] def rtMaxObjBytes : Nat := 268435456

/-- Number of small size classes in `free_list[64]`. -/
@[expose] def rtNumClasses : Nat := 64

/-- Dynamic LCNF heap object tags beyond `closureTag = 245` (`lcnf_rt.h`). -/
@[expose] def arrayTag : Nat := 246
@[expose] def sarrayTag : Nat := 248
@[expose] def stringTag : Nat := 249
@[expose] def mpzTag : Nat := 250

/-! ## 2. Small Size-Class Freelists and `large_free` Segments -/

/-- Head address of a small freelist (`0#64` if empty). -/
@[expose] def listHeadPtr : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | p :: _ => p

/-- A single free node of `bytes` (`16 ≤ bytes < 512`) in `free_list[cls]`. -/
@[expose] def smallFreeNode (bytes : Nat) (p nxt : BitVec 64) : Mem 64 → Prop :=
  (region p 8 ⋆ cell64 (p + 8#64) nxt) ⋆ region (p + 16#64) (bytes - 16)

/-- Singly-linked freelist for size class `bytes = 8 * cls` (`2 ≤ cls < 64`). -/
@[expose] def smallFreeList (bytes : Nat) : BitVec 64 → List (BitVec 64) → Mem 64 → Prop
  | hd, [], m => hd = 0#64 ∧ emp m
  | hd, p :: rest, m =>
    hd = p ∧ p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
    (smallFreeNode bytes p (listHeadPtr rest) ⋆
      smallFreeList bytes (listHeadPtr rest) rest) m

/-- Memory ownership of a single entry `n < 64` in `free_list`. -/
@[expose] def smallPoolSlot (n : Nat) (hd : BitVec 64) (nodes : List (BitVec 64)) :
    Mem 64 → Prop :=
  if 2 ≤ n then smallFreeList (8 * n) hd nodes
  else fun m => hd = 0#64 ∧ nodes = [] ∧ emp m

/-- Ownership of classes `[0..n)` of the 64 small size-class freelists. -/
@[expose] def smallPoolsAt (freeList : List (BitVec 64)) (pools : Nat → List (BitVec 64)) :
    Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    smallPoolsAt freeList pools n ⋆ smallPoolSlot n (freeList.getD n 0#64) (pools n)

/-- Ownership of classes `[0..n) \ {excl}` of the small freelists (used when focusing `excl`). -/
@[expose] def smallPoolsExcl (excl : Nat) (freeList : List (BitVec 64))
    (pools : Nat → List (BitVec 64)) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 =>
    smallPoolsExcl excl freeList pools n ⋆
      if n = excl then emp else smallPoolSlot n (freeList.getD n 0#64) (pools n)

/-- Next pointer following a `large_free` segment ending at `endPtr`. -/
@[expose] def largeSegNext (endPtr : BitVec 64) : List (BitVec 64 × Nat) → BitVec 64
  | [] => endPtr
  | (p, _) :: _ => p

/-- A single free large node (`bytes ≥ 512`): `[0..8)` cleared, `[8..16)` next, `[16..24)` size. -/
@[expose] def largeFreeNode (bytes : Nat) (p nxt : BitVec 64) : Mem 64 → Prop :=
  ((region p 8 ⋆ cell64 (p + 8#64) nxt) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 bytes)) ⋆
  region (p + 24#64) (bytes - 24)

/-- Linked segment of `large_free` blocks starting at `hd` and terminating at `endPtr`. -/
@[expose] def largeSeg (hd endPtr : BitVec 64) : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [], m => hd = endPtr ∧ emp m
  | (p, b) :: rest, m =>
    hd = p ∧ p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ 512 ≤ b ∧ b < rtMaxObjBytes ∧ b % 8 = 0 ∧
    (largeFreeNode b p (largeSegNext endPtr rest) ⋆
      largeSeg (largeSegNext endPtr rest) endPtr rest) m

/-- Full `large_free` list rooted at `hd` and ending at `0#64`. -/
abbrev largeFreeList (hd : BitVec 64) (nodes : List (BitVec 64 × Nat)) :
    Mem 64 → Prop :=
  largeSeg hd 0#64 nodes

end LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ## 3. Concrete `LcnfC0Rt` State (`RtC0State`) & Heap Object Descriptor (`LcnfObj`) -/

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Well-typed state of an initialized `LcnfC0Rt` slab. -/
structure RtC0State where
  extraArgs : List (BitVec 64)
  globals : List (BitVec 64)
  freeList : List (BitVec 64)
  hdr : LcnfC0Rt
  workBuf : List (BitVec 64)
  smallPools : Nat → List (BitVec 64)
  largeNodes : List (BitVec 64 × Nat)
  extraLen : extraArgs.length = rtExtraSlots
  globalsLen : globals.length = rtGlobalSlots
  freeListLen : freeList.length = rtNumClasses
  workLen : workBuf.length = hdr.s_work_cap.toNat
  curLeEnd : hdr.s_cur.toNat ≤ hdr.s_end.toNat
  arenaAlign : hdr.s_cur.toNat % 8 = 0
  curNz : hdr.s_cur ≠ 0#64

/-- Remaining bump-arena bytes `[cur, end)`. -/
@[expose] def RtC0State.rem (st : RtC0State) : Nat :=
  st.hdr.s_end.toNat - st.hdr.s_cur.toNat

/-- Pre-allocated DFS worklist capacity (in `u64` object pointers). -/
@[expose] def RtC0State.workCap (st : RtC0State) : Nat :=
  st.hdr.s_work_cap.toNat

/-- Optional 48-bit virtual-address-space bound for future upstream `lean.h` convergence. -/
@[expose] def RtC0State.Bounded48 (st : RtC0State) : Prop :=
  st.hdr.s_end.toNat < 2 ^ 48

/-- Whether `st` currently holds a reusable free cell of exact size `bytes`. -/
@[expose] def RtC0State.hasFree (st : RtC0State) (bytes : Nat) : Prop :=
  (bytes < 512 ∧ st.smallPools (bytes / 8) ≠ []) ∨
  (512 ≤ bytes ∧ ∃ x ∈ st.largeNodes, x.2 = bytes)

/-- Static/caller-owned metadata preserved across R0 runtime calls. -/
@[expose] def RtC0State.PreservesMeta (st st' : RtC0State) : Prop :=
  st'.extraArgs = st.extraArgs ∧
  st'.globals = st.globals ∧
  st'.hdr.s_ba_empty = st.hdr.s_ba_empty ∧
  st'.hdr.s_end = st.hdr.s_end ∧
  st'.hdr.s_work = st.hdr.s_work ∧
  st'.hdr.s_work_cap = st.hdr.s_work_cap ∧
  st'.hdr.s_chunks = st.hdr.s_chunks ∧
  st'.hdr.s_nchunks = st.hdr.s_nchunks ∧
  st'.hdr.s_chunks_cap = st.hdr.s_chunks_cap

/-- Descriptor of any R0-supported `lean_object`:
ctor (`≤ 244`), closure (`245`), `Array` (`246`), `SArray` (`248`), `String` (`249`),
`MPZ` (`250`). -/
structure LcnfObj where
  addr : BitVec 64
  rc : BitVec 32
  csSz : Nat
  other : Nat
  tag : Nat
  funId : BitVec 64 := 0#64
  arity : Nat := 0
  cap : Nat := 0
  arrSize : Nat := 0
  strLen : Nat := 0
  fields : List (BitVec 64) := []
  scalarData : List UInt8 := []
  limbs : List (BitVec 64) := []
  deriving Repr, BEq

/-- 64-bit object header word (`m_rc : i32 @0`, `m_cs_sz : u16 @4`, `m_other : u8 @6`,
`m_tag : u8 @7`). -/
@[expose] def LcnfObj.header (o : LcnfObj) : BitVec 64 :=
  BitVec.ofNat 64 o.rc.toNat |||
  (BitVec.ofNat 64 o.csSz <<< 32) |||
  (BitVec.ofNat 64 o.other <<< 48) |||
  (BitVec.ofNat 64 o.tag <<< 56)

/-- Packed closure metadata word (`arity : u16 @16`, `num_fixed : u16 @18`, `pad : u32 @20`). -/
@[expose] def cloMetaWord (arity numFixed : Nat) : BitVec 64 :=
  BitVec.ofNat 64 arity ||| (BitVec.ofNat 64 numFixed <<< 16)

/-- Packed closure metadata word of `o`. -/
@[expose] def LcnfObj.cloMeta (o : LcnfObj) : BitVec 64 :=
  cloMetaWord o.arity o.fields.length

/-- Packed MPZ capacity/size word (`m_cap : u32 @8`, `m_size : u32 @12`). -/
@[expose] def LcnfObj.mpzMeta (o : LcnfObj) : BitVec 64 :=
  BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32)

/-- Exact total cell size (in bytes) computed by `lcnf_rt.c` / `lcnf_free_obj`. -/
@[expose] def LcnfObj.totalBytes (o : LcnfObj) : Nat :=
  if o.tag = arrayTag then 24 + 8 * o.cap
  else if o.tag = sarrayTag then align8 (24 + (o.other % 128) * o.cap)
  else if o.tag = stringTag then align8 (32 + o.cap)
  else if o.tag = mpzTag then 16 + 8 * o.cap
  else o.csSz

/-- Structural validity of a heap `LcnfObj` across all 6 R0 object representations. -/
@[expose] def LcnfObj.Wf (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ 0 ≤ o.rc.toInt ∧
  o.csSz < 65536 ∧ o.other < 256 ∧ o.tag < 256 ∧
  rtMinObjBytes ≤ o.totalBytes ∧ o.totalBytes < rtMaxObjBytes ∧ o.totalBytes % 8 = 0 ∧
  if o.tag = closureTag then
    o.arity < 65536 ∧ o.fields.length < 65536 ∧ 24 + 8 * o.fields.length ≤ o.csSz ∧ o.csSz % 8 = 0
  else if o.tag = arrayTag then
    o.fields.length ≤ o.cap ∧ o.cap ≤ 33554428
  else if o.tag = sarrayTag then
    o.cap ≤ 268435455 ∧ o.arrSize < 2 ^ 64 ∧
    o.scalarData.length ≤ (o.other % 128) * o.cap
  else if o.tag = stringTag then
    o.cap ≤ 268435415 ∧ o.arrSize < 2 ^ 64 ∧ o.strLen < 2 ^ 64 ∧
    o.scalarData.length ≤ o.cap
  else if o.tag = mpzTag then
    o.limbs.length = o.cap ∧ o.cap ≤ 33554429 ∧ o.arrSize < 2 ^ 32
  else
    o.tag ≤ 244 ∧ o.fields.length = o.other ∧
    8 + 8 * o.fields.length + o.scalarData.length ≤ o.csSz ∧ o.csSz % 8 = 0

/-- Child `lean_object` fields traversed by `lcnf_dec_ref_cold` and `lcnf_mark_persistent`. -/
@[expose] def LcnfObj.childFields (o : LcnfObj) : List (BitVec 64) :=
  if o.tag ≤ 244 ∨ o.tag = closureTag ∨ o.tag = arrayTag then o.fields else []

/-- Update `m_rc` of an object while keeping all payload fields fixed. -/
@[expose] def LcnfObj.withRc (o : LcnfObj) (rc' : BitVec 32) : LcnfObj :=
  { o with rc := rc' }

end LeanQbe.T.LeanLCNF

/-! ## 4. Slab Invariant, Heap Footprints, and Perceus Relational Postconditions -/

namespace LeanQbe.T.LeanLCNF.Runtime.Spec

open Std Std.ExtHashMap
open LeanQbe.T

export LeanQbe.T.LeanLCNF (RtC0State LcnfObj cloMetaWord)

/-- Full separation-logic predicate for the `LcnfC0Rt` block, worklist, freelists, and bump arena.
-/
@[expose] def rtC0Inv (rt : BitVec 64) (st : RtC0State) : Mem 64 → Prop :=
  array64 rt st.extraArgs ⋆
  array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
  array64 (rt + 33024#64) st.freeList ⋆
  LcnfC0Rt.At rt st.hdr ⋆
  array64 st.hdr.s_work st.workBuf ⋆
  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
  region st.hdr.s_cur st.rem

/-- Concrete initial `RtC0State` packed into one contiguous slab
`[rt, rt + 33672 + 8*workCap + rem)`. -/
@[expose] def initRtC0State (rt : BitVec 64) (workCap rem : Nat)
    (hrt0 : rt.toNat + 33672 + 8 * workCap + rem < 2 ^ 64)
    (halign : rt.toNat % 8 = 0) : RtC0State where
  extraArgs := List.replicate rtExtraSlots 0#64
  globals := List.replicate rtGlobalSlots 0#64
  freeList := List.replicate rtNumClasses 0#64
  hdr :=
    { s_large_free := 0#64
      s_ba_empty := 0#64
      s_cur := rt + BitVec.ofNat 64 (33672 + 8 * workCap)
      s_end := rt + BitVec.ofNat 64 (33672 + 8 * workCap + rem)
      s_work := rt + 33672#64
      s_work_cap := BitVec.ofNat 64 workCap
      s_chunks := 0#64
      s_nchunks := 0#64
      s_chunks_cap := 0#64
      s_st_allocs := 0#64
      s_st_frees := 0#64
      s_st_live := 0#64
      s_st_peak_live := 0#64
      s_st_persistent := 0#64
      s_st_reused := 0#64
      s_st_cold_decs := 0#64
      s_st_bytes := 0#64 }
  workBuf := List.replicate workCap 0#64
  smallPools := fun _ => []
  largeNodes := []
  extraLen := List.length_replicate
  globalsLen := List.length_replicate
  freeListLen := List.length_replicate
  workLen := by
    have hwc : workCap < 2 ^ 64 := by omega
    rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwc]
  curLeEnd := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm1 : (33672 + 8 * workCap) % 2 ^ 64 = 33672 + 8 * workCap := Nat.mod_eq_of_lt (by omega)
    have hm2 : (33672 + 8 * workCap + rem) % 2 ^ 64 = 33672 + 8 * workCap + rem :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  arenaAlign := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm1 : (33672 + 8 * workCap) % 2 ^ 64 = 33672 + 8 * workCap := Nat.mod_eq_of_lt (by omega)
    have hm2 : (rt.toNat + (33672 + 8 * workCap)) % 2 ^ 64 = rt.toNat + (33672 + 8 * workCap) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
    omega
  curNz := by
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
    have hm1 : (33672 + 8 * workCap) % 2 ^ 64 = 33672 + 8 * workCap := Nat.mod_eq_of_lt (by omega)
    have hm2 : (rt.toNat + (33672 + 8 * workCap)) % 2 ^ 64 = rt.toNat + (33672 + 8 * workCap) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hto
    omega

/-- Separation-logic footprint of a single heap `LcnfObj`. -/
@[expose] def lcnfObjMem (o : LcnfObj) : Mem 64 → Prop :=
  if o.tag = closureTag then
    cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) o.funId ⋆
    cell64 (o.addr + 16#64) o.cloMeta ⋆
    array64 (o.addr + 24#64) o.fields ⋆
    region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
      (o.csSz - (24 + 8 * o.fields.length))
  else if o.tag = arrayTag then
    cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.fields.length) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    array64 (o.addr + 24#64) o.fields ⋆
    region (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length))
      (8 * (o.cap - o.fields.length))
  else if o.tag = sarrayTag then
    cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    bytes (o.addr + 24#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length))
      (o.totalBytes - (24 + o.scalarData.length))
  else if o.tag = stringTag then
    cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) (BitVec.ofNat 64 o.arrSize) ⋆
    cell64 (o.addr + 16#64) (BitVec.ofNat 64 o.cap) ⋆
    cell64 (o.addr + 24#64) (BitVec.ofNat 64 o.strLen) ⋆
    bytes (o.addr + 32#64) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length))
      (o.totalBytes - (32 + o.scalarData.length))
  else if o.tag = mpzTag then
    cell64 o.addr o.header ⋆
    cell64 (o.addr + 8#64) o.mpzMeta ⋆
    array64 (o.addr + 16#64) o.limbs
  else
    let soff := 8 + 8 * o.fields.length
    cell64 o.addr o.header ⋆
    array64 (o.addr + 8#64) o.fields ⋆
    bytes (o.addr + BitVec.ofNat 64 soff) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (soff + o.scalarData.length))
      (o.csSz - (soff + o.scalarData.length))

/-- Separating conjunction of a list of heap objects. -/
@[expose] def lcnfHeap : List LcnfObj → Mem 64 → Prop
  | [] => emp
  | o :: os => lcnfObjMem o ⋆ lcnfHeap os

/-- Every non-scalar child pointer in `objs` resolves to an object in `objs`. -/
@[expose] def lcnfHeapClosed (objs : List LcnfObj) : Prop :=
  ∀ o ∈ objs, ∀ f ∈ o.childFields, (f &&& 1#64) = 0#64 → ∃ o' ∈ objs, o'.addr = f

/-- Total references to `addr` held by non-persistent (`m_rc ≠ 0`) objects in `objs`. -/
@[expose] def nonPersistRefs (objs : List LcnfObj) (addr : BitVec 64) : Nat :=
  objs.foldl (fun acc p => if p.rc = 0#32 then acc else acc + p.childFields.count addr) 0

/-- Perceus RC soundness for dropping `root`:
1. Persistent objects (`m_rc = 0`) point only to persistent objects (`m_rc = 0`).
2. Every RC-managed object (`0 < m_rc`) has `nonPersistRefs objs o.addr + (root?) ≤ o.rc.toNat`. -/
@[expose] def RcSound (root : BitVec 64) (objs : List LcnfObj) : Prop :=
  (∀ p ∈ objs, p.rc = 0#32 → ∀ f ∈ p.childFields, (f &&& 1#64) = 0#64 →
    ∃ q ∈ objs, q.addr = f ∧ q.rc = 0#32) ∧
  (∀ y ∈ objs, 0 < y.rc.toInt →
    nonPersistRefs objs y.addr + (if y.addr = root then 1 else 0) ≤ y.rc.toNat)

/-- Raw shallow cell footprint expected by `lcnf_free_obj(rt, o)`. -/
@[expose] def freeObjLayout (o : BitVec 64) (bytes : Nat) (hdr : BitVec 64) : Mem 64 → Prop :=
  let tag := (hdr >>> 56).toNat
  if tag = arrayTag then
    fun m => ∃ w16 : BitVec 64,
      w16.toNat ≤ 33554428 ∧ bytes = 24 + 8 * w16.toNat ∧
      (((cell64 o hdr ⋆ region (o + 8#64) 8) ⋆ cell64 (o + 16#64) w16) ⋆
        region (o + 24#64) (bytes - 24)) m
  else if tag = sarrayTag then
    fun m => ∃ w16 : BitVec 64,
      w16.toNat ≤ 268435455 ∧
      bytes = align8 (24 + ((hdr >>> 48).toNat % 128) * w16.toNat) ∧
      (((cell64 o hdr ⋆ region (o + 8#64) 8) ⋆ cell64 (o + 16#64) w16) ⋆
        region (o + 24#64) (bytes - 24)) m
  else if tag = stringTag then
    fun m => ∃ w16 : BitVec 64,
      w16.toNat ≤ 268435415 ∧ bytes = align8 (32 + w16.toNat) ∧
      (((cell64 o hdr ⋆ region (o + 8#64) 8) ⋆ cell64 (o + 16#64) w16) ⋆
        region (o + 24#64) (bytes - 24)) m
  else if tag = mpzTag then
    fun m => ∃ w8 : BitVec 64,
      (w8 &&& 0xffffffff#64).toNat ≤ 33554429 ∧
      bytes = 16 + 8 * (w8 &&& 0xffffffff#64).toNat ∧
      ((cell64 o hdr ⋆ cell64 (o + 8#64) w8) ⋆ region (o + 16#64) (bytes - 16)) m
  else
    fun m => ((hdr >>> 32) &&& 0xffff#64).toNat = bytes ∧
      (cell64 o hdr ⋆ region (o + 8#64) (bytes - 8)) m

/-- Reachability from `root` in `objs` through initially non-persistent (`m_rc ≠ 0`) objects. -/
inductive NonPersistReach (objs : List LcnfObj) (root : BitVec 64) : BitVec 64 → Prop where
  | refl : (∃ o ∈ objs, o.addr = root ∧ o.rc ≠ 0#32) → NonPersistReach objs root root
  | step {u v : BitVec 64} :
      NonPersistReach objs root u →
      (∃ o ∈ objs, o.addr = u ∧ v ∈ o.childFields) →
      (v &&& 1#64) = 0#64 →
      (∃ o' ∈ objs, o'.addr = v ∧ o'.rc ≠ 0#32) →
      NonPersistReach objs root v

/-- Objects from `objs` freed (absent by address from `objs'`). -/
@[expose] def freedObjs (objs objs' : List LcnfObj) : List LcnfObj :=
  objs.filter (fun o => !(objs'.map LcnfObj.addr).contains o.addr)

/-- Relational post-state for `lcnf_dec_ref_cold(rt, o)`. -/
@[expose] def DecColdRel (root : BitVec 64) (objs objs' : List LcnfObj) : Prop :=
  (∃ obj ∈ objs, obj.addr = root ∧ obj.rc = 1#32) ∧
  (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧ lcnfHeapClosed objs' ∧
  (∀ o' ∈ objs', o'.Wf ∧ o'.addr ≠ root ∧
    ∃ o ∈ objs, o.addr = o'.addr ∧ o'.csSz = o.csSz ∧ o'.other = o.other ∧
      o'.tag = o.tag ∧ o'.funId = o.funId ∧ o'.arity = o.arity ∧
      o'.cap = o.cap ∧ o'.arrSize = o.arrSize ∧ o'.strLen = o.strLen ∧
      o'.fields = o.fields ∧ o'.scalarData = o.scalarData ∧ o'.limbs = o.limbs ∧
      ((o.rc = 0#32 ∧ o'.rc = 0#32) ∨
       (0 < o.rc.toInt ∧ 0 < o'.rc.toInt ∧ o'.rc.toInt ≤ o.rc.toInt))) ∧
  (∀ p ∈ objs', p.rc = 0#32 → ∀ f ∈ p.childFields, (f &&& 1#64) = 0#64 →
    ∃ q ∈ objs', q.addr = f ∧ q.rc = 0#32) ∧
  (∀ y ∈ objs', 0 < y.rc.toInt → nonPersistRefs objs' y.addr ≤ y.rc.toNat) ∧
  (∀ o ∈ objs, o.rc = 0#32 → ∃ o' ∈ objs', o'.addr = o.addr ∧ o'.rc = 0#32) ∧
  (∀ o ∈ objs, 0 < o.rc.toInt →
    let dropped := (if o.addr = root then 1 else 0) + nonPersistRefs (freedObjs objs objs') o.addr
    (∀ o' ∈ objs', o'.addr = o.addr → o'.rc.toNat + dropped = o.rc.toNat) ∧
    (o ∈ freedObjs objs objs' → o.rc.toNat = dropped ∧ NonPersistReach objs root o.addr))

/-- Relational post-state for `lcnf_mark_persistent(rt, o)`. -/
@[expose] def MarkPersistRel (root : BitVec 64) (objs objs' : List LcnfObj) : Prop :=
  objs'.length = objs.length ∧
  (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧ lcnfHeapClosed objs' ∧
  (∀ p ∈ objs.zip objs',
    p.2.Wf ∧ p.2.addr = p.1.addr ∧ p.2.csSz = p.1.csSz ∧ p.2.other = p.1.other ∧
    p.2.tag = p.1.tag ∧ p.2.funId = p.1.funId ∧ p.2.arity = p.1.arity ∧
    p.2.cap = p.1.cap ∧ p.2.arrSize = p.1.arrSize ∧ p.2.strLen = p.1.strLen ∧
    p.2.fields = p.1.fields ∧ p.2.scalarData = p.1.scalarData ∧ p.2.limbs = p.1.limbs ∧
    (p.1.addr = root → p.2.rc = 0#32) ∧
    (p.2.rc = p.1.rc ∨ p.2.rc = 0#32) ∧
    (p.1.rc ≠ 0#32 → (p.2.rc = 0#32 ↔ NonPersistReach objs root p.1.addr)))

/-- Post-relation for `objs'` in `lcnf_clo_under` when `fc.rc ≠ 1#32`. -/
@[expose] def CloUnderIncRel (fcFields : List (BitVec 64)) (objs objs' : List LcnfObj) : Prop :=
  objs'.length = objs.length ∧ lcnfHeapClosed objs' ∧
  ∀ p ∈ objs.zip objs',
    p.2.Wf ∧ p.2.addr = p.1.addr ∧ p.2.csSz = p.1.csSz ∧ p.2.other = p.1.other ∧
    p.2.tag = p.1.tag ∧ p.2.funId = p.1.funId ∧ p.2.arity = p.1.arity ∧
    p.2.cap = p.1.cap ∧ p.2.arrSize = p.1.arrSize ∧ p.2.strLen = p.1.strLen ∧
    p.2.fields = p.1.fields ∧ p.2.scalarData = p.1.scalarData ∧ p.2.limbs = p.1.limbs ∧
    ((p.1.rc = 0#32 ∧ p.2.rc = 0#32) ∨
     (0 < p.1.rc.toInt ∧ p.2.rc.toInt = p.1.rc.toInt + (fcFields.count p.1.addr : Int)))

end LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ## 5. Shared R0 Contracts Referenced Across Downstream `externSpecs` -/

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Canonical progress-aware `lcnf_alloc(rt, sz) -> p` contract: 8-byte aligned allocator via
freelist, `large_free`, or bump arena, with lower bound `st.rem - bytes ≤ st'.rem` on the
remaining bump capacity (for multi-allocation callers). -/
@[expose] def lcnfAllocRemSpec : Spec [i64, i64] [i64] := fun (rt, sz, ()) m Q _ =>
  let bytes := align8 sz.toNat
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      p ≠ 0#64 → p.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m'

/-- `lcnf_free_obj(rt, o) -> ()`: shallowly frees cell `o` (no-op on tagged scalars). -/
@[expose] def lcnfFreeObjSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (hdr : BitVec 64) (bytes : Nat) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ o.toNat % 8 = 0 ∧
      rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧ bytes % 8 = 0 ∧
      (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m ∧
      ∀ st' m', st'.PreservesMeta st → st'.rem = st.rem → st'.workBuf = st.workBuf →
        (rtC0Inv rt st' ⋆ R) m' → Q () m'

/-- `lcnf_dec_ref_cold(rt, o) -> ()`: iteratively frees exclusive `o` and cascades across
RC-sound closed heap `objs`. -/
@[expose] def lcnfDecRefColdSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  (o &&& 1#64) = 0#64 ∧
  ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
    objs.length ≤ st.workCap ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    (∃ obj ∈ objs, obj.addr = o ∧ obj.rc = 1#32) ∧
    (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧ RcSound o objs ∧
    ∀ st' objs' m',
      st'.PreservesMeta st → st'.rem = st.rem →
      DecColdRel o objs objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

/-- `lcnf_mark_persistent(rt, o) -> ()`: marks `o` and all reachable heap objects persistent. -/
@[expose] def lcnfMarkPersistentSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      objs.length ≤ st.workCap ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      (∃ obj ∈ objs, obj.addr = o) ∧
      (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
      ∀ st' objs' m',
        st'.PreservesMeta st → st'.rem = st.rem →
        MarkPersistRel o objs objs' →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-! ## 6. Shared R2 `Containers` Predicates & Extern-Referenced Contracts -/

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Maximum `ByteArray` byte capacity fitting R0 `lcnf_alloc` (`align8 (24 + cap) ≤ 268435440`). -/
@[expose] def baMaxCap : Nat := 268435416

/-- Maximum `Array` slot capacity fitting R0 `lcnf_alloc` (`24 + 8 * cap ≤ 268435448`). -/
@[expose] def arrMaxCap : Nat := 33554428

/-- Exit panic code for capacity overflow / size errors (`lcnf_alloc` convention). -/
@[expose] def panicCapCode : BitVec 64 := 2#64

/-- Exit panic code for unchecked/unboxed out-of-bounds access. -/
@[expose] def panicOobCode : BitVec 64 := 7#64

/-- Total byte allocation size for a `ByteArray` (`tag 248`) of capacity `cap`. -/
@[expose] def baAllocBytes (cap : Nat) : Nat := align8 (24 + cap)

/-- Total byte allocation size for an `Array` (`tag 246`) of capacity `cap`. -/
@[expose] def arrAllocBytes (cap : Nat) : Nat := 24 + 8 * cap

/-- Packed 64-bit object header for fresh `ByteArray` (`rc=1, csSz=0, other=1, tag=248`). -/
@[expose] def baHeaderWord : BitVec 64 := 0xf801000000000001#64

/-- Packed 64-bit object header for fresh `Array` (`rc=1, csSz=0, other=0, tag=246`). -/
@[expose] def arrHeaderWord : BitVec 64 := 0xf600000000000001#64

/-- Construct a canonical `ByteArray` (`tag 248`, `m_other = 1`) `LcnfObj`. -/
@[expose] def mkBaObj (addr : BitVec 64) (rc : BitVec 32) (cap : Nat)
    (data : List UInt8) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 0
    other := 1
    tag := sarrayTag
    cap := cap
    arrSize := data.length
    scalarData := data }

/-- Construct a canonical `Array` (`tag 246`) `LcnfObj`. -/
@[expose] def mkArrObj (addr : BitVec 64) (rc : BitVec 32) (cap : Nat)
    (elems : List (BitVec 64)) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 0
    other := 0
    tag := arrayTag
    cap := cap
    fields := elems }

/-- Reference-count increment performed by `r2_inc_obj` (`0` and `≥ 2^31 - 1` stay unchanged). -/
@[expose] def incRcVal (rc : BitVec 32) : BitVec 32 :=
  if 0 < rc.toInt ∧ rc.toInt < 2147483647 then rc + 1#32 else rc

/-- Reference-count decrement performed on non-exclusive objects (`1 < rc.toInt`). -/
@[expose] def decNonExclRc (rc : BitVec 32) : BitVec 32 :=
  if 1 < rc.toInt then rc - 1#32 else rc

/-- Pure lexicographical comparison of two byte lists: `0#64` = lt, `1#64` = eq, `2#64` = gt. -/
@[expose] def cmpByteSlices : List UInt8 → List UInt8 → BitVec 64
  | [], [] => 1#64
  | [], _ :: _ => 0#64
  | _ :: _, [] => 2#64
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then 0#64
    else if a.toNat > b.toNat then 2#64
    else cmpByteSlices as bs

/-- Multi-handle Perceus RC soundness for a heap object list `objs` and live caller handles:
1. Persistent objects (`m_rc = 0`) point only to persistent objects (`m_rc = 0`).
2. Every RC-managed object (`0 < y.rc.toInt`) has
   `nonPersistRefs objs y.addr + handles.count y.addr ≤ y.rc.toNat`. -/
@[expose] def HandlesRcSound (handles : List (BitVec 64)) (objs : List LcnfObj) : Prop :=
  (∀ p ∈ objs, p.rc = 0#32 → ∀ f ∈ p.childFields, (f &&& 1#64) = 0#64 →
    ∃ q ∈ objs, q.addr = f ∧ q.rc = 0#32) ∧
  (∀ y ∈ objs, 0 < y.rc.toInt →
    nonPersistRefs objs y.addr + handles.count y.addr ≤ y.rc.toNat)

/-- Relational post-state for `r2_dec_obj(rt, o)`. -/
@[expose] def DecObjRel (o : BitVec 64) (objs objs' : List LcnfObj) : Prop :=
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    objs' = objs
  else
    ∃ obj ∈ objs, obj.addr = o ∧
      if obj.rc = 1#32 then DecColdRel o objs objs'
      else objs' = objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y

/-- `r2_inc_obj(o) -> ()`: increments non-zero, unsaturated `m_rc`; no-op on 0 or scalar. -/
@[expose] def r2IncObjSpec : Spec [i64] [] := fun (o, ()) m Q _ =>
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    Q () m
  else
    ∃ (obj : LcnfObj) (R : Mem 64 → Prop),
      obj.addr = o ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R) m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R) m' → Q () m'

/-- `r2_dec_obj(rt, o) -> ()`: decrements or cascades cold free on `o` (no-op on 0 or scalar). -/
@[expose] def r2DecObjSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    Q () m
  else
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      (∃ obj ∈ objs, obj.addr = o ∧
        (obj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound o objs)) ∧
      (∀ obj ∈ objs, obj.Wf) ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      ∀ st' objs' m',
        st'.PreservesMeta st → st'.rem = st.rem →
        DecObjRel o objs objs' →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

/-- `r2_mem_copy_bytes(dst, src, len) -> ()`: copies `len` bytes from `src` into uninit `dst`. -/
@[expose] def r2MemCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
  ∃ (srcData : List UInt8) (remCap : Nat) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧ len.toNat ≤ remCap ∧ remCap ≤ 2 ^ 64 ∧
    (bytes src srcData ⋆ region dst remCap ⋆ R) m ∧
    ∀ m',
      (bytes src srcData ⋆ bytes dst srcData ⋆
        region (dst + len) (remCap - len.toNat) ⋆ R) m' →
      Q () m'

/-- `r2_cmp_byte_slices(ap, la, bp, lb) -> ord`: lexicographical compare (`0=lt, 1=eq, 2=gt`). -/
@[expose] def r2CmpByteSlicesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ap, la, bp, lb, ()) m Q _ =>
  ∃ (bsA bsB : List UInt8) (RA RB : Mem 64 → Prop),
    bsA.length = la.toNat ∧ bsB.length = lb.toNat ∧
    (bytes ap bsA ⋆ RA) m ∧ (bytes bp bsB ⋆ RB) m ∧
    Q (cmpByteSlices bsA bsB, ()) m

/-- `r2_alloc_sarray(rt, size, cap) -> p`: allocates `ByteArray` header + uninit payload region,
or exits cleanly via `lcnf_panic(rt, 2)` when `size > cap ∨ cap > baMaxCap`. -/
@[expose] def r2AllocSarraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, size, cap, ()) m Q X =>
  if size.toNat ≤ cap.toNat ∧ cap.toNat ≤ baMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      let bytes := baAllocBytes cap.toNat
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p baHeaderWord ⋆
          cell64 (p + 8#64) size ⋆ cell64 (p + 16#64) cap ⋆
          region (p + 24#64) (bytes - 24) ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

/-- `r2_alloc_array(rt, size, cap) -> p`: allocates `Array` header + uninit `8 * cap` payload,
or exits cleanly via `lcnf_panic(rt, 2)` when `size > cap ∨ cap > arrMaxCap`. -/
@[expose] def r2AllocArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, size, cap, ()) m Q X =>
  if size.toNat ≤ cap.toNat ∧ cap.toNat ≤ arrMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      let bytes := arrAllocBytes cap.toNat
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p arrHeaderWord ⋆
          cell64 (p + 8#64) size ⋆ cell64 (p + 16#64) cap ⋆
          region (p + 24#64) (8 * cap.toNat) ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-- Canonical `ByteArray` object invariant (`tag 248`, `other = 1`, length ≤ cap ≤ `baMaxCap`). -/
@[expose] def BaCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ 0 ≤ o.rc.toInt ∧
  o.csSz = 0 ∧ o.other = 1 ∧ o.tag = sarrayTag ∧
  o.arrSize = o.scalarData.length ∧ o.arrSize ≤ o.cap ∧ o.cap ≤ baMaxCap

/-- Canonical `Array` object invariant (`tag 246`, `fields.length ≤ cap ≤ arrMaxCap`). -/
@[expose] def ArrCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ 0 ≤ o.rc.toInt ∧
  o.csSz = 0 ∧ o.other = 0 ∧ o.tag = arrayTag ∧
  o.fields.length ≤ o.cap ∧ o.cap ≤ arrMaxCap

end LeanQbe.T.LeanLCNF

/-! ## 7. Shared R2b `Strings` Helpers Referenced by `Ffi` -/

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open LeanQbe.T.LeanLCNF.Runtime.Spec

@[expose] def boxNat (n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * n + 1)

@[expose] def MpzCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧
    o.addr.toNat % 8 = 0 ∧
      0 ≤ o.rc.toInt ∧
        o.csSz < 65536 ∧
          o.other = 0 ∧
            o.tag = mpzTag ∧
              o.limbs.length = o.cap ∧
                o.arrSize ≤ o.cap ∧
                  o.cap ≤ 33554429

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

end
