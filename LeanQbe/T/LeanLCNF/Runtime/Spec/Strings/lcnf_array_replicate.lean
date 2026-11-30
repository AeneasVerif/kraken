/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_array_replicate` (`Runtime.Spec.Strings.lcnf_array_replicate`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfArrayReplicateSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, v, ()) m Q X =>
  if (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let cnt := (n >>> 1).toNat
    let bytes := arrAllocBytes cnt
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (∀ o ∈ objs, o.Wf) ∧
      (cnt = 0 ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ objs, o.addr = v ∧
          (o.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound v objs)) ∧
      (1 < cnt ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ objs, o.addr = v ∧
          (o.rc ≠ 0#32 ∧ 2147483647 - o.rc.toNat < cnt - 1 →
            objs.length ≤ st.workCap ∧ lcnfHeapClosed objs)) ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj arr 1#32 cnt (List.replicate cnt v)
        ArrCanon arrObj →
        (cnt = 0 → DecObjRel v objs objs') →
        (cnt = 1 → objs' = objs) →
        (1 < cnt →
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then objs' = objs
          else ∃ o ∈ objs, o.addr = v ∧
            if o.rc = 0#32 ∨ o.rc.toNat + (cnt - 1) ≤ 2147483647 then
              objs' = addRcObjList v (cnt - 1) objs
            else MarkPersistRel v objs objs') →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
