/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_ba_data` (`Runtime.Spec.Strings.lcnf_ba_data`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfBaDataSpec : Spec [i64, i64] [i64] := fun (rt, ba, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    baObj ∈ objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (baObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound ba objs) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let n := baObj.scalarData.length
    if arrMaxCap < n then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let bytes := arrAllocBytes n
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let elems := baObj.scalarData.map (fun b => boxNat b.toNat)
        let arrObj := mkArrObj arr 1#32 n elems
        ArrCanon arrObj →
        DecObjRel ba objs objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
