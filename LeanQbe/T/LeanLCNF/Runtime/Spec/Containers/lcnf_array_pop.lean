/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_pop` (`Runtime.Spec.Containers.lcnf_array_pop`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
