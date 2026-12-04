/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_break_value` (`Spec.Walk.kissat_walk_break_value`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Read-only `3`-array specification of `kissat_walk_break_value(h, not_lit, ncl)`. -/
@[expose] def walkBreakValueSpec : Spec [i64, i32, i64] [i32] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h walkBreakArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkBreakArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ ArrSet h walkBreakArrs vs ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
