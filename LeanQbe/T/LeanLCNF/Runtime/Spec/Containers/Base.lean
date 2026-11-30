/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Shared Representation & Predicate Definitions for `Containers` (`Runtime.Spec.Containers.Base`)

Canonical `ByteArray` (`tag 248`) and `Array` (`tag 246`) object constructors (`mkBaObj`,
`mkArrObj`), validity predicates (`BaCanon`, `ArrCanon`), multi-handle Perceus RC soundness
(`HandlesRcSound`), pure byte-slice comparison (`cmpByteSlices`, `baCmpOpVal`, `baGetVal`),
and COW outcome relations shared across the `22` per-function `Runtime.Spec.Containers.<c_fn>`
leaves.

Zero `: Spec` definitions, zero `LcnfC0Containers` source imports, zero legacy `LcnfC0*Proof/Spec`
imports, zero `public section`.
`BaCanon`, `ArrCanon`, and `RtC0State.PreservesMetaExceptBaEmpty` stay in `LeanQbe.T.LeanLCNF`
so dot-notation extensions across existing `LeanLCNF` modules resolve seamlessly.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Maximum `ByteArray` byte capacity fitting R0 `lcnf_alloc` (`align8 (24 + cap) ≤ 268435440`). -/
@[expose] public def baMaxCap : Nat := 268435416

/-- Maximum `Array` slot capacity fitting R0 `lcnf_alloc` (`24 + 8 * cap ≤ 268435448`). -/
@[expose] public def arrMaxCap : Nat := 33554428

/-- Exit panic code for capacity overflow / size errors (`lcnf_alloc` convention). -/
@[expose] public def panicCapCode : BitVec 64 := 2#64

/-- Exit panic code for unchecked/unboxed out-of-bounds access. -/
@[expose] public def panicOobCode : BitVec 64 := 7#64

/-- Total byte allocation size for a `ByteArray` (`tag 248`) of capacity `cap`. -/
@[expose] public def baAllocBytes (cap : Nat) : Nat := align8 (24 + cap)

/-- Total byte allocation size for an `Array` (`tag 246`) of capacity `cap`. -/
@[expose] public def arrAllocBytes (cap : Nat) : Nat := 24 + 8 * cap

/-- New capacity chosen by `r2_ensure_excl_ba(rt, ba, expand)`. -/
@[expose] public def baEnsureCap (sz cap : Nat) (expand : BitVec 64) : Nat :=
  if expand = 0#64 then cap
  else if sz < cap then cap
  else if cap = 0 then 8
  else min baMaxCap (cap * 2)

/-- New capacity chosen by `r2_ensure_excl_array(rt, a, expand)`. -/
@[expose] public def arrEnsureCap (sz cap : Nat) (expand : BitVec 64) : Nat :=
  if expand = 0#64 then cap
  else if sz < cap then cap
  else if cap = 0 then 4
  else min arrMaxCap (cap * 2)

/-- Packed 64-bit object header for fresh `ByteArray` (`rc=1, csSz=0, other=1, tag=248`). -/
@[expose] public def baHeaderWord : BitVec 64 := 0xf801000000000001#64

/-- Packed 64-bit object header for fresh `Array` (`rc=1, csSz=0, other=0, tag=246`). -/
@[expose] public def arrHeaderWord : BitVec 64 := 0xf600000000000001#64

/-- Construct a canonical `ByteArray` (`tag 248`, `m_other = 1`) `LcnfObj`. -/
@[expose] public def mkBaObj (addr : BitVec 64) (rc : BitVec 32) (cap : Nat)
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
@[expose] public def mkArrObj (addr : BitVec 64) (rc : BitVec 32) (cap : Nat)
    (elems : List (BitVec 64)) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 0
    other := 0
    tag := arrayTag
    cap := cap
    fields := elems }

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-- Canonical `ByteArray` object invariant (`tag 248`, `other = 1`, length ≤ cap ≤ `baMaxCap`). -/
@[expose] public def BaCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ 0 ≤ o.rc.toInt ∧
  o.csSz = 0 ∧ o.other = 1 ∧ o.tag = sarrayTag ∧
  o.arrSize = o.scalarData.length ∧ o.arrSize ≤ o.cap ∧ o.cap ≤ baMaxCap

/-- Canonical `Array` object invariant (`tag 246`, `fields.length ≤ cap ≤ arrMaxCap`). -/
@[expose] public def ArrCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧ o.addr.toNat % 8 = 0 ∧ 0 ≤ o.rc.toInt ∧
  o.csSz = 0 ∧ o.other = 0 ∧ o.tag = arrayTag ∧
  o.fields.length ≤ o.cap ∧ o.cap ≤ arrMaxCap

/-- Static/caller-owned metadata preserved when `lcnf_ba_empty` lazily sets `s_ba_empty`. -/
@[expose] public def RtC0State.PreservesMetaExceptBaEmpty (st st' : RtC0State) : Prop :=
  st'.extraArgs = st.extraArgs ∧
  st'.globals = st.globals ∧
  st'.hdr.s_end = st.hdr.s_end ∧
  st'.hdr.s_work = st.hdr.s_work ∧
  st'.hdr.s_work_cap = st.hdr.s_work_cap ∧
  st'.hdr.s_chunks = st.hdr.s_chunks ∧
  st'.hdr.s_nchunks = st.hdr.s_nchunks ∧
  st'.hdr.s_chunks_cap = st.hdr.s_chunks_cap

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Reference-count increment performed by `r2_inc_obj` (`0` and `≥ 2^31 - 1` stay unchanged). -/
@[expose] public def incRcVal (rc : BitVec 32) : BitVec 32 :=
  if 0 < rc.toInt ∧ rc.toInt < 2147483647 then rc + 1#32 else rc

/-- Reference-count decrement performed on non-exclusive objects (`1 < rc.toInt`). -/
@[expose] public def decNonExclRc (rc : BitVec 32) : BitVec 32 :=
  if 1 < rc.toInt then rc - 1#32 else rc

/-- Pure lexicographical comparison of two byte lists: `0#64` = lt, `1#64` = eq, `2#64` = gt. -/
@[expose] public def cmpByteSlices : List UInt8 → List UInt8 → BitVec 64
  | [], [] => 1#64
  | [], _ :: _ => 0#64
  | _ :: _, [] => 2#64
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then 0#64
    else if a.toNat > b.toNat then 2#64
    else cmpByteSlices as bs

/-- Pure mathematical result of `lcnf_ba_cmp_op(rt, op, a, b)`. -/
@[expose] public def baCmpOpVal (op a b : BitVec 64) (bsA bsB : List UInt8) : BitVec 64 :=
  if a = b then
    if op = 0#64 then 1#64 else if op = 1#64 then 0#64 else 1#64
  else if op = 0#64 then
    if bsA.length = bsB.length ∧ cmpByteSlices bsA bsB = 1#64 then 1#64 else 0#64
  else if op = 1#64 then
    if cmpByteSlices bsA bsB = 0#64 then 1#64 else 0#64
  else
    cmpByteSlices bsA bsB

/-- Pure mathematical result of `lcnf_ba_get(rt, ba, idx, unboxed)`. -/
@[expose] public def baGetVal (data : List UInt8) (idx unboxed : BitVec 64) : BitVec 64 :=
  let i :=
    if unboxed ≠ 0#64 then idx.toNat
    else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
    else data.length
  if h : i < data.length then BitVec.ofNat 64 data[i].toNat else 0#64

/-- Multi-handle Perceus RC soundness for a heap object list `objs` and live caller handles:
1. Persistent objects (`m_rc = 0`) point only to persistent objects (`m_rc = 0`).
2. Every RC-managed object (`0 < y.rc.toInt`) has
   `nonPersistRefs objs y.addr + handles.count y.addr ≤ y.rc.toNat`. -/
@[expose] public def HandlesRcSound (handles : List (BitVec 64)) (objs : List LcnfObj) : Prop :=
  (∀ p ∈ objs, p.rc = 0#32 → ∀ f ∈ p.childFields, (f &&& 1#64) = 0#64 →
    ∃ q ∈ objs, q.addr = f ∧ q.rc = 0#32) ∧
  (∀ y ∈ objs, 0 < y.rc.toInt →
    nonPersistRefs objs y.addr + handles.count y.addr ≤ y.rc.toNat)

/-- Relational post-state for `r2_dec_obj(rt, o)`. -/
@[expose] public def DecObjRel (o : BitVec 64) (objs objs' : List LcnfObj) : Prop :=
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    objs' = objs
  else
    ∃ obj ∈ objs, obj.addr = o ∧
      if obj.rc = 1#32 then DecColdRel o objs objs'
      else objs' = objs.map fun y => if y.addr = o then y.withRc (decNonExclRc y.rc) else y

/-- Heap transform when copying elements of a shared/persistent `Array` (`rc ≠ 1#32`) into a new
exclusive copy: increments `rc` of each non-persistent child by its multiplicity in `fields`. -/
@[expose] public def incChildrenObjs (fields : List (BitVec 64)) (objs : List LcnfObj) :
    List LcnfObj :=
  objs.map fun y =>
    if 0 < y.rc.toInt then y.withRc (BitVec.ofNat 32 (y.rc.toNat + fields.count y.addr)) else y

/-- Heap transition performed by `r2_ensure_excl_array` on `(arrObj, childObjs)` where `arrObj`
is separated from `childObjs`. -/
@[expose] public def EnsureExclArrayOutcome (arrObj : LcnfObj) (expand : BitVec 64)
    (r : BitVec 64) (childObjs childObjs' : List LcnfObj) (rObj : LcnfObj)
    (oldKeep : Mem 64 → Prop) : Prop :=
  let newCap := arrEnsureCap arrObj.fields.length arrObj.cap expand
  rObj = mkArrObj r 1#32 newCap arrObj.fields ∧
  ArrCanon rObj ∧
  (expand ≠ 0#64 → arrObj.fields.length < newCap) ∧
  (arrObj.rc = 1#32 → (expand = 0#64 ∨ arrObj.fields.length < arrObj.cap) → r = arrObj.addr) ∧
  (arrObj.rc = 1#32 → childObjs' = childObjs ∧ oldKeep = emp) ∧
  (arrObj.rc ≠ 1#32 →
    childObjs' = incChildrenObjs arrObj.fields childObjs ∧
    oldKeep = lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc)))

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
