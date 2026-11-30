/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState

/-!
# Specification of `lcnf_alloc` (`Runtime.Spec.Rt.lcnf_alloc`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Canonical progress-aware `lcnf_alloc(rt, sz) -> p` contract: 8-byte aligned allocator via
freelist, `large_free`, or bump arena, with lower bound `st.rem - bytes ≤ st'.rem` on the
remaining bump capacity (for multi-allocation callers). -/
@[expose] def lcnfAllocRemSpec : Spec [i64, i64] [i64] := fun (rt, sz, ()) m Q _ =>
  let bytes := align8 sz.toNat
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      p ≠ 0#64 → p.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m'

theorem lcnfAllocRemSpec_xfree : Spec.XFree lcnfAllocRemSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
