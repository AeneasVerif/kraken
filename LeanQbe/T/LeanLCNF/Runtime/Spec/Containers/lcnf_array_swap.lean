/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_swap` (`Runtime.Spec.Containers.lcnf_array_swap`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
