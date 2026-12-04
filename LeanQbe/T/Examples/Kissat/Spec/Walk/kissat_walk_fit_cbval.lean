/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_fit_cbval` (`Spec.Walk.kissat_walk_fit_cbval`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `1`-array specification of `kissat_walk_fit_cbval(h, ncl, tot_lits)`:
populates `tbl[0..1082]` inside `scratch_buf`, preserves `h` and `scr.length`, and establishes
`WalkTblExpsOk scr'` whenever `r ≠ 0#64`. -/
@[expose] def walkFitCbvalSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h walkFitCbvalArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkFitCbvalArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        scr'.length = vs.scratch_buf.length →
        (r ≠ 0#64 → WalkTblExpsOk scr') →
        (Eq (h.At hp) ⋆ ArrSet h walkFitCbvalArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
