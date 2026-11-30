/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base

/-!
# Specification of `kissat_reorder` (`Spec.Reorder.kissat_reorder`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `14`-array contract for `kissat_reorder(h, budget)`: no-op returning `0` when
`h.cur_level ≠ 0`, otherwise delegates to `kissat_reorder_impl(h)`. -/
@[expose] def reorderSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ReorderOk h vs ∧ (ReorderMem hp h vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ReorderHdrPres h h' → ReorderArrsPres vs vs' →
        (h.cur_level ≠ 0#64 → r = 0#64 ∧ h' = h ∧ vs' = vs) →
        (ReorderMem hp h' vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Reorder
