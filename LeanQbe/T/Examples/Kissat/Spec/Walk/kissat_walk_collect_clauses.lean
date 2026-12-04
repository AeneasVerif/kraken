/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_collect_clauses` (`Spec.Walk.kissat_walk_collect_clauses`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_walk_collect_clauses(h)`: collects
unsatisfied/active clauses into `scratch_buf[2200 ..)` while preserving `h` and array lengths. -/
@[expose] def walkCollectClausesSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkCollectArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkCollectArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        scr'.length = vs.scratch_buf.length →
        (Eq (h.At hp) ⋆ ArrSet h walkCollectArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
