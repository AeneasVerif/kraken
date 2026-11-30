/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `lcnf_ba_mk` (`Runtime.Spec.Containers.lcnf_ba_mk`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
