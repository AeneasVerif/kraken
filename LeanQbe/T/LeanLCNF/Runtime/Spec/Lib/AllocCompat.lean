/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc

/-!
# Compatibility Weakening for `lcnf_alloc` (`Runtime.Spec.Lib.AllocCompat`)

Provides the non-progress-tracking `lcnfAllocSpec` used by R0/R1 callers and the weakening lemma
`lcnfAllocSpec_to_rem : lcnfAllocSpec.Le lcnfAllocRemSpec` to the canonical `lcnfAllocRemSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-- `lcnf_alloc(rt, sz) -> p`: 8-byte aligned allocator via freelist, `large_free`, or bump
(weaker caller contract without the `st.rem - bytes ≤ st'.rem` lower bound). -/
@[expose] def lcnfAllocSpec : Spec [i64, i64] [i64] := fun (rt, sz, ()) m Q _ =>
  let bytes := align8 sz.toNat
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      p ≠ 0#64 → p.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m'

theorem lcnfAllocSpec_xfree : Spec.XFree lcnfAllocSpec := by xfree

/-- Weakening from `lcnfAllocSpec` to the progress-aware `lcnfAllocRemSpec`. -/
theorem lcnfAllocSpec_to_rem {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfAllocSpec xs m Q X) : lcnfAllocRemSpec xs m Q X := by
  rcases xs with ⟨rt, sz, ⟨⟩⟩
  rcases h with ⟨st, R, h1, h2, h3, h4, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, h4, hm, fun p st' m' hp0 hp8 hpr hle _ hm' =>
    hk p st' m' hp0 hp8 hpr hle hm'⟩

theorem lcnfAllocSpec_le_rem : lcnfAllocSpec.Le lcnfAllocRemSpec :=
  fun _ _ _ _ h => lcnfAllocSpec_to_rem h

end LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

end
