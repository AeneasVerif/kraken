/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Specification of `lcnf_mark_persistent` (`Runtime.Spec.Rt.lcnf_mark_persistent`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_mark_persistent(rt, o) -> ()`: marks `o` and all reachable heap objects persistent. -/
@[expose] def lcnfMarkPersistentSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      objs.length ≤ st.workCap ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      (∃ obj ∈ objs, obj.addr = o) ∧
      (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
      ∀ st' objs' m',
        st'.PreservesMeta st → st'.rem = st.rem →
        MarkPersistRel o objs objs' →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

theorem lcnfMarkPersistentSpec_xfree : Spec.XFree lcnfMarkPersistentSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
