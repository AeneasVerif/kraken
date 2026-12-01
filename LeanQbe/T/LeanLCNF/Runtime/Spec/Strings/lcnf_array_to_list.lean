/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_array_to_list` (`Runtime.Spec.Strings.lcnf_array_to_list`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfArrayToListSpec : Spec [i64, i64] [i64] := fun (rt, arr, ()) m Q _ =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj ∈ objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (∀ v ∈ arrObj.fields, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v) ∧
    let objs1 := incElemsList arrObj.fields.reverse objs
    (∃ o ∈ objs1, o.addr = arr ∧
      (o.rc = 1#32 → objs1.length ≤ st.workCap ∧ lcnfHeapClosed objs1 ∧ RcSound arr objs1)) ∧
    24 * arrObj.fields.length ≤ st.rem ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' resObjs objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      ExclListMem res arrObj.fields resObjs →
      DecObjRel arr objs1 objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'

public theorem lcnfArrayToListSpec_xfree : Spec.XFree lcnfArrayToListSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
