/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Containers` (`Runtime.Spec.Containers`)

Re-exports all `22` per-function R2 `Containers` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_noExit_false`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `4` R0 extern rows (`externSpecs`, `allSpecs`).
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

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-! ### `r2_inc_obj` -/

/-- `r2_inc_obj(o) -> ()`: increments non-zero, unsaturated `m_rc`; no-op on 0 or scalar. -/
@[expose] public def r2IncObjSpec : Spec [i64] [] := fun (o, ()) m Q _ =>
  if o = 0#64 ∨ (o &&& 1#64) ≠ 0#64 then
    Q () m
  else
    ∃ (obj : LcnfObj) (R : Mem 64 → Prop),
      obj.addr = o ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R) m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R) m' → Q () m'

public theorem r2IncObjSpec_xfree : Spec.XFree r2IncObjSpec := by xfree

/-! ### `r2_dec_obj` -/

/-- `r2_dec_obj(rt, o) -> ()`: decrements or cascades cold free on `o` (no-op on 0 or scalar). -/
@[expose] public def r2DecObjSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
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

public theorem r2DecObjSpec_xfree : Spec.XFree r2DecObjSpec := by xfree

/-! ### `r2_mem_copy_bytes` -/

/-- `r2_mem_copy_bytes(dst, src, len) -> ()`: copies `len` bytes from `src` into uninit `dst`. -/
@[expose] public def r2MemCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
  ∃ (srcData : List UInt8) (remCap : Nat) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧ len.toNat ≤ remCap ∧ remCap ≤ 2 ^ 64 ∧
    (bytes src srcData ⋆ region dst remCap ⋆ R) m ∧
    ∀ m',
      (bytes src srcData ⋆ bytes dst srcData ⋆
        region (dst + len) (remCap - len.toNat) ⋆ R) m' →
      Q () m'

public theorem r2MemCopyBytesSpec_xfree : Spec.XFree r2MemCopyBytesSpec := by xfree

/-! ### `r2_cmp_byte_slices` -/

/-- `r2_cmp_byte_slices(ap, la, bp, lb) -> ord`: lexicographical compare (`0=lt, 1=eq, 2=gt`). -/
@[expose] public def r2CmpByteSlicesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ap, la, bp, lb, ()) m Q _ =>
  ∃ (bsA bsB : List UInt8) (RA RB : Mem 64 → Prop),
    bsA.length = la.toNat ∧ bsB.length = lb.toNat ∧
    (bytes ap bsA ⋆ RA) m ∧ (bytes bp bsB ⋆ RB) m ∧
    Q (cmpByteSlices bsA bsB, ()) m

public theorem r2CmpByteSlicesSpec_xfree : Spec.XFree r2CmpByteSlicesSpec := by xfree

/-! ### `lcnf_oob` -/

/-- `lcnf_oob(rt, dv) -> dv`: increments default value `dv` and returns it. -/
@[expose] public def lcnfOobSpec : Spec [i64, i64] [i64] := fun (_rt, dv, ()) m Q _ =>
  if dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 then
    Q (dv, ()) m
  else
    ∃ (obj : LcnfObj) (R : Mem 64 → Prop),
      obj.addr = dv ∧ obj.Wf ∧ (lcnfObjMem obj ⋆ R) m ∧
      ∀ m', (lcnfObjMem (obj.withRc (incRcVal obj.rc)) ⋆ R) m' → Q (dv, ()) m'

public theorem lcnfOobSpec_xfree : Spec.XFree lcnfOobSpec := by xfree

/-! ### `r2_alloc_sarray` -/

/-- `r2_alloc_sarray(rt, size, cap) -> p`: allocates `ByteArray` header + uninit payload region,
or exits cleanly via `lcnf_panic(rt, 2)` when `size > cap ∨ cap > baMaxCap`. -/
@[expose] public def r2AllocSarraySpec : Spec [i64, i64, i64] [i64] :=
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

/-! ### `r2_ensure_excl_ba` -/

/-- `r2_ensure_excl_ba(rt, ba, expand) -> r`: COW exclusivity for `ByteArray` (`m_rc == 1` in-place
fast path vs fresh copy + free/dec old), with clean `lcnf_panic(rt, 2)` on max-cap overflow. -/
@[expose] public def r2EnsureExclBaSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, ba, expand, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    if expand ≠ 0#64 ∧ baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := baEnsureCap baObj.arrSize baObj.cap expand
      let needAlloc := baObj.rc ≠ 1#32 ∨ (expand ≠ 0#64 ∧ baObj.arrSize ≥ baObj.cap)
      let reqBytes := baAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (baObj.rc = 1#32 → (expand = 0#64 ∨ baObj.arrSize < baObj.cap) → r = ba ∧ st' = st) →
        (expand ≠ 0#64 → baObj.arrSize < newCap) →
        newCap ≤ baMaxCap →
        let rObj := mkBaObj r 1#32 newCap baObj.scalarData
        let oldKeep :=
          if baObj.rc = 1#32 then emp
          else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
        Q (r, ()) m'

/-! ### `lcnf_ba_empty` -/

/-- `lcnf_ba_empty(rt) -> p`: returns cached persistent empty `ByteArray` (`s.ba_empty`),
lazily allocating and marking persistent on first call. -/
@[expose] public def lcnfBaEmptySpec : Spec [i64] [i64] := fun (rt, ()) m Q _ =>
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    (rtC0Inv rt st ⋆ R) m ∧
    if st.hdr.s_ba_empty ≠ 0#64 then
      Q (st.hdr.s_ba_empty, ()) m
    else
      1 ≤ st.workCap ∧ (st.hasFree 24 ∨ 24 ≤ st.rem) ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMetaExceptBaEmpty st → st'.rem ≤ st.rem →
        st'.hdr.s_ba_empty = p →
        let emptyObj := mkBaObj p 0#32 0 []
        (rtC0Inv rt st' ⋆ lcnfObjMem emptyObj ⋆ R) m' →
        Q (p, ()) m'

public theorem lcnfBaEmptySpec_xfree : Spec.XFree lcnfBaEmptySpec := by xfree

/-! ### `lcnf_ba_mk_empty` -/

/-- `lcnf_ba_mk_empty(rt, cap) -> p`: allocates empty `ByteArray` with unboxed capacity `cap`. -/
@[expose] public def lcnfBaMkEmptySpec : Spec [i64, i64] [i64] := fun (rt, cap, ()) m Q X =>
  let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
  if c ≤ baMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree (baAllocBytes c) ∨ baAllocBytes c ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        let baObj := mkBaObj p 1#32 c []
        BaCanon baObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

/-! ### `lcnf_ba_mk` -/

/-- `lcnf_ba_mk(rt, arr) -> ba`: converts owned `Array UInt8` into `ByteArray` and decs `arr`. -/
@[expose] public def lcnfBaMkSpec : Spec [i64, i64] [i64] := fun (rt, arr, ()) m Q _ =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj ∈ objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧
    (∀ f ∈ arrObj.fields, (f &&& 1#64) = 1#64) ∧
    (∀ o ∈ objs, o.Wf) ∧
    (arrObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound arr objs) ∧
    (st.hasFree (baAllocBytes arrObj.fields.length) ∨
      baAllocBytes arrObj.fields.length ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ ba st' objs' m',
      ba ≠ 0#64 → ba.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      let data := arrObj.fields.map fun elem => UInt8.ofNat (elem >>> 1#64).toNat
      let baObj := mkBaObj ba 1#32 arrObj.fields.length data
      BaCanon baObj → DecObjRel arr objs objs' →
      (rtC0Inv rt st' ⋆ lcnfObjMem baObj ⋆ lcnfHeap objs' ⋆ R) m' →
      Q (ba, ()) m'

public theorem lcnfBaMkSpec_xfree : Spec.XFree lcnfBaMkSpec := by xfree

/-! ### `lcnf_ba_get` -/

/-- `lcnf_ba_get(rt, ba, idx, unboxed) -> b`: bounds-checked byte load (`0` if OOB). -/
@[expose] public def lcnfBaGetSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, ba, idx, unboxed, ()) m Q _ =>
  ∃ (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (lcnfObjMem baObj ⋆ R) m ∧
    Q (baGetVal baObj.scalarData idx unboxed, ()) m

public theorem lcnfBaGetSpec_xfree : Spec.XFree lcnfBaGetSpec := by xfree

/-! ### `lcnf_ba_set` -/

/-- `lcnf_ba_set(rt, ba, idx, b, unboxed) -> r`: COW byte update (in-place when `rc = 1`). -/
@[expose] public def lcnfBaSetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, ba, idx, b, unboxed, ()) m Q _ =>
    ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
      baObj.addr = ba ∧ BaCanon baObj ∧
      (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else baObj.arrSize
      if iNat ≥ baObj.arrSize then
        Q (ba, ()) m
      else
        (baObj.rc ≠ 1#32 →
          st.hasFree (baAllocBytes baObj.cap) ∨ baAllocBytes baObj.cap ≤ st.rem) ∧
        ∀ r st' m',
          r ≠ 0#64 → r.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem →
          (baObj.rc = 1#32 → r = ba ∧ st' = st) →
          let rObj := mkBaObj r 1#32 baObj.cap (baObj.scalarData.set iNat (UInt8.ofNat b.toNat))
          let oldKeep :=
            if baObj.rc = 1#32 then emp
            else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
          BaCanon rObj →
          (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
          Q (r, ()) m'

public theorem lcnfBaSetSpec_xfree : Spec.XFree lcnfBaSetSpec := by xfree

/-! ### `lcnf_ba_push` -/

/-- `lcnf_ba_push(rt, ba, b) -> r`: COW append byte (grows cap cleanly, panics on overflow). -/
@[expose] public def lcnfBaPushSpec : Spec [i64, i64, i64] [i64] := fun (rt, ba, b, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (R : Mem 64 → Prop),
    baObj.addr = ba ∧ BaCanon baObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
    if baObj.cap ≤ baObj.arrSize ∧ baMaxCap ≤ baObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := baEnsureCap baObj.arrSize baObj.cap 1#64
      let needAlloc := baObj.rc ≠ 1#32 ∨ baObj.arrSize ≥ baObj.cap
      let reqBytes := baAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (baObj.rc = 1#32 → baObj.arrSize < baObj.cap → r = ba ∧ st' = st) →
        let rObj := mkBaObj r 1#32 newCap (baObj.scalarData ++ [UInt8.ofNat b.toNat])
        let oldKeep :=
          if baObj.rc = 1#32 then emp
          else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
        BaCanon rObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' →
        Q (r, ()) m'

/-! ### `lcnf_ba_cmp_op` -/

/-- `lcnf_ba_cmp_op(rt, op, a, b) -> res`: byte-array equality / `<` / `Ordering` compare. -/
@[expose] public def lcnfBaCmpOpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_rt, op, a, b, ()) m Q _ =>
  ∃ (aObj bObj : LcnfObj) (RA RB : Mem 64 → Prop),
    aObj.addr = a ∧ bObj.addr = b ∧ BaCanon aObj ∧ BaCanon bObj ∧
    (lcnfObjMem aObj ⋆ RA) m ∧ (lcnfObjMem bObj ⋆ RB) m ∧
    Q (baCmpOpVal op a b aObj.scalarData bObj.scalarData, ()) m

public theorem lcnfBaCmpOpSpec_xfree : Spec.XFree lcnfBaCmpOpSpec := by xfree

/-! ### `r2_alloc_array` -/

/-- `r2_alloc_array(rt, size, cap) -> p`: allocates `Array` header + uninit `8 * cap` payload,
or exits cleanly via `lcnf_panic(rt, 2)` when `size > cap ∨ cap > arrMaxCap`. -/
@[expose] public def r2AllocArraySpec : Spec [i64, i64, i64] [i64] :=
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

/-! ### `r2_ensure_excl_array` -/

/-- `r2_ensure_excl_array(rt, a, expand) -> r`: COW exclusivity for `Array` (`m_rc == 1` in-place
fast path, `m_rc == 1` expand + shallow `lcnf_free_obj`, shared/persistent copy + `r2_inc_obj`). -/
@[expose] public def r2EnsureExclArraySpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, expand, ()) m Q X =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (childObjs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj.addr = a ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m ∧
    (arrObj.rc ≠ 1#32 →
      (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
      (∀ y ∈ childObjs, 0 < y.rc.toInt →
        y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
    if expand ≠ 0#64 ∧ arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := arrEnsureCap arrObj.fields.length arrObj.cap expand
      let needAlloc := arrObj.rc ≠ 1#32 ∨ (expand ≠ 0#64 ∧ arrObj.fields.length ≥ arrObj.cap)
      let reqBytes := arrAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' childObjs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (arrObj.rc = 1#32 → (expand = 0#64 ∨ arrObj.fields.length < arrObj.cap) → st' = st) →
        let rObj := mkArrObj r 1#32 newCap arrObj.fields
        let oldKeep :=
          if arrObj.rc = 1#32 then emp
          else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
        EnsureExclArrayOutcome arrObj expand r childObjs childObjs' rObj oldKeep →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) m' →
        Q (r, ()) m'

/-! ### `lcnf_array_mk_empty` -/

/-- `lcnf_array_mk_empty(rt, cap) -> p`: allocates empty `Array` with capacity `cap`. -/
@[expose] public def lcnfArrayMkEmptySpec : Spec [i64, i64] [i64] := fun (rt, cap, ()) m Q X =>
  let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
  if c ≤ arrMaxCap then
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree (arrAllocBytes c) ∨ arrAllocBytes c ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj p 1#32 c []
        ArrCanon arrObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

/-! ### `lcnf_array_get` -/

/-- `lcnf_array_get(rt, dv, arr, idx, flags) -> v`: reads element (or `dv` on boxed OOB), with
optional `r2_inc_obj` (`borrowed` = bit 0) and clean `lcnf_panic(rt, 7)` on unboxed OOB. -/
@[expose] public def lcnfArrayGetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, dv, arr, idx, flags, ()) m Q X =>
    let borrowed := (flags &&& 1#64) ≠ 0#64
    let unboxed := (flags &&& 2#64) ≠ 0#64
    ∃ (arrObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
      arrObj ∈ objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ objs, o.Wf) ∧
      (lcnfHeap objs ⋆ R) m ∧
      if unboxed ∧ arrObj.fields.length ≤ idx.toNat then
        X "lcnf_panic" [i64, i64] (rt, panicOobCode, ()) m
      else
        let ret :=
          if unboxed then
            if h : idx.toNat < arrObj.fields.length then arrObj.fields[idx.toNat] else dv
          else if (idx &&& 1#64) ≠ 0#64 then
            if h : (idx >>> 1).toNat < arrObj.fields.length then
              arrObj.fields[(idx >>> 1).toNat]
            else dv
          else dv
        ((¬borrowed ∧ ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ objs, o.addr = ret) ∧
        ∀ m',
          let objs' :=
            if borrowed ∨ ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then objs
            else objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
          (borrowed → m' = m) →
          (lcnfHeap objs' ⋆ R) m' →
          Q (ret, ()) m'

/-! ### `lcnf_array_set` -/

/-- `lcnf_array_set(rt, arr, idx, v, unboxed) -> r`: COW element replace; on OOB decs `v` and
returns `arr` unchanged; in bounds writes `v` before dec'ing old element. -/
@[expose] public def lcnfArraySetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, arr, idx, v, unboxed, ()) m Q _ =>
    ∃ (st : RtC0State) (objs : List LcnfObj) (k : Nat) (hk : k < objs.length) (R : Mem 64 → Prop),
      let arrObj := objs[k]'hk
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
      (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      let iNat :=
        if unboxed ≠ 0#64 then idx.toNat
        else if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
        else arrObj.fields.length
      if hlt : iNat < arrObj.fields.length then
        let old := arrObj.fields[iNat]'hlt
        (arrObj.rc ≠ 1#32 →
          (st.hasFree (arrAllocBytes arrObj.cap) ∨ arrAllocBytes arrObj.cap ≤ st.rem) ∧
          (∀ y ∈ objs.eraseIdx k, 0 < y.rc.toInt →
            y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
        (arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
          let mid2 :=
            mkArrObj arr 1#32 arrObj.cap (arrObj.fields.set iNat v) :: objs.eraseIdx k
          ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
            mid2.length ≤ st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
        (old ≠ 0#64 → (old &&& 1#64) = 0#64 → (v &&& 1#64) = 0#64 → ∃ vo ∈ objs, vo.addr = v) ∧
        ∀ r st' objs' m',
          r ≠ 0#64 → r.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem →
          (arrObj.rc = 1#32 → r = arr) →
          ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
            rObj = mkArrObj r 1#32 arrObj.cap (arrObj.fields.set iNat v) →
            (arrObj.rc = 1#32 → mid1 = objs.eraseIdx k) →
            (arrObj.rc ≠ 1#32 →
              mid1 = (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
                (arrObj.withRc (decNonExclRc arrObj.rc))) →
            mid2 = rObj :: mid1 →
            DecObjRel old mid2 objs' →
            (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' →
            Q (r, ()) m'
      else
        ((v ≠ 0#64 ∧ (v &&& 1#64) = 0#64) →
          ∃ vo ∈ objs, vo.addr = v ∧ (vo.rc = 1#32 → objs.length ≤ st.workCap ∧ RcSound v objs)) ∧
        ∀ st' objs' m',
          st'.PreservesMeta st → st'.rem = st.rem →
          DecObjRel v objs objs' →
          (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' →
          Q (arr, ()) m'

public theorem lcnfArraySetSpec_xfree : Spec.XFree lcnfArraySetSpec := by xfree

/-! ### `lcnf_array_push` -/

/-- `lcnf_array_push(rt, arr, v) -> r`: COW element append with doubling capacity growth. -/
@[expose] public def lcnfArrayPushSpec : Spec [i64, i64, i64] [i64] := fun (rt, arr, v, ()) m Q X =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (childObjs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m ∧
    (arrObj.rc ≠ 1#32 →
      (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
      (∀ y ∈ childObjs, 0 < y.rc.toInt →
        y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
    if arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
      let needAlloc := arrObj.rc ≠ 1#32 ∨ arrObj.fields.length ≥ arrObj.cap
      let reqBytes := arrAllocBytes newCap
      (needAlloc → st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' childObjs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 →
        st'.PreservesMeta st → st'.rem ≤ st.rem →
        (arrObj.rc = 1#32 → arrObj.fields.length < arrObj.cap → r = arr ∧ st' = st) →
        let rObj := mkArrObj r 1#32 newCap (arrObj.fields ++ [v])
        let oldKeep :=
          if arrObj.rc = 1#32 then emp
          else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
        ArrCanon rObj →
        (arrObj.rc = 1#32 → childObjs' = childObjs) →
        (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) m' →
        Q (r, ()) m'

/-! ### `lcnf_array_pop` -/

/-- `lcnf_array_pop(rt, arr) -> r`: COW pop of last element (dec'ing removed element if non-empty).
-/
@[expose] public def lcnfArrayPopSpec : Spec [i64, i64] [i64] := fun (rt, arr, ()) m Q _ =>
  ∃ (st : RtC0State) (objs : List LcnfObj) (k : Nat) (hk : k < objs.length) (R : Mem 64 → Prop),
    let arrObj := objs[k]'hk
    arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
    (∀ o ∈ objs, o.Wf) ∧ lcnfHeapClosed objs ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    (arrObj.rc ≠ 1#32 →
      (st.hasFree (arrAllocBytes arrObj.cap) ∨ arrAllocBytes arrObj.cap ≤ st.rem) ∧
      (∀ y ∈ objs.eraseIdx k, 0 < y.rc.toInt →
        y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
    (∀ hpos : 0 < arrObj.fields.length,
      let old := arrObj.fields[arrObj.fields.length - 1]
      arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
        let mid2 := mkArrObj arr 1#32 arrObj.cap arrObj.fields.dropLast :: objs.eraseIdx k
        ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
          mid2.length ≤ st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
    ∀ r st' objs' m',
      r ≠ 0#64 → r.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      (arrObj.rc = 1#32 → r = arr) →
      ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
        rObj = mkArrObj r 1#32 arrObj.cap arrObj.fields.dropLast →
        (arrObj.rc = 1#32 → mid1 = objs.eraseIdx k) →
        (arrObj.rc ≠ 1#32 →
          mid1 = (incChildrenObjs arrObj.fields (objs.eraseIdx k)).insertIdx k
            (arrObj.withRc (decNonExclRc arrObj.rc))) →
        mid2 = rObj :: mid1 →
        (if h : 0 < arrObj.fields.length then
          DecObjRel (arrObj.fields[arrObj.fields.length - 1]) mid2 objs'
        else objs' = mid2) →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' →
        Q (r, ()) m'

public theorem lcnfArrayPopSpec_xfree : Spec.XFree lcnfArrayPopSpec := by xfree

/-! ### `lcnf_array_swap` -/

/-- `lcnf_array_swap(rt, arr, i, j, check_bounds) -> r`: COW slot swap; returns `arr` unchanged on
checked OOB, or exits cleanly via `lcnf_panic(rt, 7)` on unchecked OOB / non-scalar index. -/
@[expose] public def lcnfArraySwapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, arr, i, j, check_bounds, ()) m Q X =>
    ∃ (st : RtC0State) (arrObj : LcnfObj) (childObjs : List LcnfObj) (R : Mem 64 → Prop),
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
      (rtC0Inv rt st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ R) m ∧
      let ui := (i >>> 1).toNat
      let uj := (j >>> 1).toNat
      if hi : (i &&& 1#64) ≠ 0#64 ∧ (j &&& 1#64) ≠ 0#64 ∧
          ui < arrObj.fields.length ∧ uj < arrObj.fields.length then
        (arrObj.rc ≠ 1#32 →
          (st.hasFree (arrAllocBytes arrObj.cap) ∨ arrAllocBytes arrObj.cap ≤ st.rem) ∧
          (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
          (∀ y ∈ childObjs, 0 < y.rc.toInt →
            y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
        ∀ r st' childObjs' m',
          r ≠ 0#64 → r.toNat % 8 = 0 →
          st'.PreservesMeta st → st'.rem ≤ st.rem →
          (arrObj.rc = 1#32 → r = arr ∧ st' = st) →
          let vi := arrObj.fields[ui]'hi.2.2.1
          let vj := arrObj.fields[uj]'hi.2.2.2
          let swapped := (arrObj.fields.set ui vj).set uj vi
          let rObj := mkArrObj r 1#32 arrObj.cap swapped
          let oldKeep :=
            if arrObj.rc = 1#32 then emp
            else lcnfObjMem (arrObj.withRc (decNonExclRc arrObj.rc))
          ArrCanon rObj →
          (arrObj.rc = 1#32 → childObjs' = childObjs) →
          (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
          (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ lcnfHeap childObjs' ⋆ R) m' →
          Q (r, ()) m'
      else if check_bounds ≠ 0#64 then
        Q (arr, ()) m
      else
        X "lcnf_panic" [i64, i64] (rt, panicOobCode, ()) m

/-! ### `Containers` Spec Table & Lemmas -/

/-- Canonical `22`-row `SpecEntry` table (`noExit = false`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩
  , ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩
  , ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩
  , ⟨"lcnf_oob", [i64, i64], [i64], lcnfOobSpec, false⟩
  , ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩
  , ⟨"r2_ensure_excl_ba", [i64, i64, i64], [i64], r2EnsureExclBaSpec, false⟩
  , ⟨"lcnf_ba_empty", [i64], [i64], lcnfBaEmptySpec, false⟩
  , ⟨"lcnf_ba_mk_empty", [i64, i64], [i64], lcnfBaMkEmptySpec, false⟩
  , ⟨"lcnf_ba_mk", [i64, i64], [i64], lcnfBaMkSpec, false⟩
  , ⟨"lcnf_ba_get", [i64, i64, i64, i64], [i64], lcnfBaGetSpec, false⟩
  , ⟨"lcnf_ba_set", [i64, i64, i64, i64, i64], [i64], lcnfBaSetSpec, false⟩
  , ⟨"lcnf_ba_push", [i64, i64, i64], [i64], lcnfBaPushSpec, false⟩
  , ⟨"lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64], lcnfBaCmpOpSpec, false⟩
  , ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩
  , ⟨"r2_ensure_excl_array", [i64, i64, i64], [i64], r2EnsureExclArraySpec, false⟩
  , ⟨"lcnf_array_mk_empty", [i64, i64], [i64], lcnfArrayMkEmptySpec, false⟩
  , ⟨"lcnf_array_get", [i64, i64, i64, i64, i64], [i64], lcnfArrayGetSpec, false⟩
  , ⟨"lcnf_array_set", [i64, i64, i64, i64, i64], [i64], lcnfArraySetSpec, false⟩
  , ⟨"lcnf_array_push", [i64, i64, i64], [i64], lcnfArrayPushSpec, false⟩
  , ⟨"lcnf_array_pop", [i64, i64], [i64], lcnfArrayPopSpec, false⟩
  , ⟨"lcnf_array_swap", [i64, i64, i64, i64, i64], [i64], lcnfArraySwapSpec, false⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

public theorem mem_r2_inc_obj :
    ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_r2_inc_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_inc_obj" r2IncObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_inc_obj rfl

public theorem mem_r2_dec_obj :
    ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_dec_obj rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

public theorem mem_r2_cmp_byte_slices :
    ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_r2_cmp_byte_slices {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_cmp_byte_slices rfl

public theorem mem_lcnf_oob :
    ⟨"lcnf_oob", [i64, i64], [i64], lcnfOobSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_lcnf_oob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_oob" lcnfOobSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_oob rfl

public theorem mem_r2_alloc_sarray :
    ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_sarray rfl

public theorem mem_r2_ensure_excl_ba :
    ⟨"r2_ensure_excl_ba", [i64, i64, i64], [i64], r2EnsureExclBaSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_r2_ensure_excl_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_ensure_excl_ba" r2EnsureExclBaSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_ensure_excl_ba rfl

public theorem mem_lcnf_ba_empty :
    ⟨"lcnf_ba_empty", [i64], [i64], lcnfBaEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_ba_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_empty" lcnfBaEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_empty rfl

public theorem mem_lcnf_ba_mk_empty :
    ⟨"lcnf_ba_mk_empty", [i64, i64], [i64], lcnfBaMkEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_ba_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk_empty" lcnfBaMkEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_mk_empty rfl

public theorem mem_lcnf_ba_mk :
    ⟨"lcnf_ba_mk", [i64, i64], [i64], lcnfBaMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_ba_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk" lcnfBaMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_mk rfl

public theorem mem_lcnf_ba_get :
    ⟨"lcnf_ba_get", [i64, i64, i64, i64], [i64], lcnfBaGetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_ba_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_get" lcnfBaGetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_get rfl

public theorem mem_lcnf_ba_set :
    ⟨"lcnf_ba_set", [i64, i64, i64, i64, i64], [i64], lcnfBaSetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_ba_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_set" lcnfBaSetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_set rfl

public theorem mem_lcnf_ba_push :
    ⟨"lcnf_ba_push", [i64, i64, i64], [i64], lcnfBaPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_ba_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_push" lcnfBaPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_push rfl

public theorem mem_lcnf_ba_cmp_op :
    ⟨"lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64], lcnfBaCmpOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_ba_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_cmp_op" lcnfBaCmpOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_cmp_op rfl

public theorem mem_r2_alloc_array :
    ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_r2_alloc_array {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_array" r2AllocArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_array rfl

public theorem mem_r2_ensure_excl_array :
    ⟨"r2_ensure_excl_array", [i64, i64, i64], [i64], r2EnsureExclArraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

public theorem has_r2_ensure_excl_array {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_ensure_excl_array rfl

public theorem mem_lcnf_array_mk_empty :
    ⟨"lcnf_array_mk_empty", [i64, i64], [i64], lcnfArrayMkEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

public theorem has_lcnf_array_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk_empty" lcnfArrayMkEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_mk_empty rfl

public theorem mem_lcnf_array_get :
    ⟨"lcnf_array_get", [i64, i64, i64, i64, i64], [i64], lcnfArrayGetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

public theorem has_lcnf_array_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_get" lcnfArrayGetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_get rfl

public theorem mem_lcnf_array_set :
    ⟨"lcnf_array_set", [i64, i64, i64, i64, i64], [i64], lcnfArraySetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

public theorem has_lcnf_array_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_set" lcnfArraySetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_set rfl

public theorem mem_lcnf_array_push :
    ⟨"lcnf_array_push", [i64, i64, i64], [i64], lcnfArrayPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 19) rfl

public theorem has_lcnf_array_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_push" lcnfArrayPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_push rfl

public theorem mem_lcnf_array_pop :
    ⟨"lcnf_array_pop", [i64, i64], [i64], lcnfArrayPopSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 20) rfl

public theorem has_lcnf_array_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_pop" lcnfArrayPopSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_pop rfl

public theorem mem_lcnf_array_swap :
    ⟨"lcnf_array_swap", [i64, i64, i64, i64, i64], [i64], lcnfArraySwapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 21) rfl

public theorem has_lcnf_array_swap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_swap" lcnfArraySwapSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_swap rfl

/-- The `4` extern rows required by `Containers` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

public theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

public theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

/-- Complete `26`-row `Containers` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
