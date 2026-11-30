/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_set` (`Runtime.Spec.Containers.lcnf_array_set`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
