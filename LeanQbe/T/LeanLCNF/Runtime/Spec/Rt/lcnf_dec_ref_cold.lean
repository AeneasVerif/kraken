/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Specification of `lcnf_dec_ref_cold` (`Runtime.Spec.Rt.lcnf_dec_ref_cold`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_dec_ref_cold(rt, o) -> ()`: iteratively frees exclusive `o` and cascades across
RC-sound closed heap `objs`. -/
@[expose] def lcnfDecRefColdSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  (o &&& 1#64) = 0#64 ∧
  ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
    objs.length ≤ st.workCap ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    (∃ obj ∈ objs, obj.addr = o ∧ obj.rc = 1#32) ∧
    (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧ RcSound o objs ∧
    ∀ st' objs' m',
      st'.PreservesMeta st → st'.rem = st.rem →
      DecColdRel o objs objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

theorem lcnfDecRefColdSpec_xfree : Spec.XFree lcnfDecRefColdSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
