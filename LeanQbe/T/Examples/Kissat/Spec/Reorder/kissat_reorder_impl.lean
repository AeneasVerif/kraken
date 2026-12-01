/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base

/-!
# Specification of `kissat_reorder_impl` (`Spec.Reorder.kissat_reorder_impl`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `14`-array contract for `kissat_reorder_impl(h)`: refreshes variable scores
(stable mode) or rebuilds the VMTF queue (focused mode) while preserving all read-only core
arrays, all non-queue/non-`scinc` header fields, and all scratch array lengths. -/
@[expose] def reorderImplSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      ReorderOk h vs ∧ (ReorderMem hp h vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ReorderHdrPres h h' → ReorderArrsPres vs vs' →
        (ReorderMem hp h' vs' ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Reorder
