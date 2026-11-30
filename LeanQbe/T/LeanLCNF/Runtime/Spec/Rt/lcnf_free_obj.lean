/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Specification of `lcnf_free_obj` (`Runtime.Spec.Rt.lcnf_free_obj`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `lcnf_free_obj(rt, o) -> ()`: shallowly frees cell `o` (no-op on tagged scalars). -/
@[expose] def lcnfFreeObjSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (hdr : BitVec 64) (bytes : Nat) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ o.toNat % 8 = 0 ∧
      rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧ bytes % 8 = 0 ∧
      (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m ∧
      ∀ st' m', st'.PreservesMeta st → st'.rem = st.rem → st'.workBuf = st.workBuf →
        (rtC0Inv rt st' ⋆ R) m' → Q () m'

theorem lcnfFreeObjSpec_xfree : Spec.XFree lcnfFreeObjSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
