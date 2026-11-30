/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_array_mk` (`Runtime.Spec.Strings.lcnf_array_mk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfArrayMkSpec : Spec [i64, i64] [i64] := fun (rt, list, ()) m Q X =>
  ∃ (st : RtC0State) (elems : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    IsListInHeap objs list elems ∧
    (∀ o ∈ objs, o.Wf) ∧
    (∀ v ∈ elems, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    if arrMaxCap < elems.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let objs1 := incElemsList elems objs
      (list ≠ 1#64 →
        ∃ o ∈ objs1, o.addr = list ∧
          (o.rc = 1#32 → objs1.length ≤ st.workCap ∧ lcnfHeapClosed objs1 ∧ RcSound list objs1)) ∧
      let bytes := arrAllocBytes elems.length
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj arr 1#32 elems.length elems
        ArrCanon arrObj →
        DecObjRel list objs1 objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
