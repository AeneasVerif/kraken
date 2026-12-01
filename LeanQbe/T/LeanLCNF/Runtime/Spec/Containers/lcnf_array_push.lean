/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_array_push` (`Runtime.Spec.Containers.lcnf_array_push`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
