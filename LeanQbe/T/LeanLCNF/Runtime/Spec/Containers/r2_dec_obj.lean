/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_dec_obj` (`Runtime.Spec.Containers.r2_dec_obj`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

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

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
