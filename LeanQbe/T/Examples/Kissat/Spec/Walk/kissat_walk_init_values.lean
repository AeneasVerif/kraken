/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_init_values` (`Spec.Walk.kissat_walk_init_values`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `7`-array specification of `kissat_walk_init_values(h)`: initializes
`walk_vals`, `walk_best`, and `tarjan_reach` while preserving `h` and all array lengths. -/
@[expose] def walkInitValuesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h walkInitValsArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkInitValsArrs vs ⋆ R) m ∧
      ∀ (wvals' wbest' : List (BitVec 8)) (trc' : List (BitVec 32)) (m' : Mem 64),
        wvals'.length = vs.walk_vals.length →
        wbest'.length = vs.walk_best.length →
        trc'.length = vs.tarjan_reach.length →
        let vs' := ((vs.set .walk_vals wvals').set .walk_best wbest').set .tarjan_reach trc'
        (Eq (h.At hp) ⋆ ArrSet h walkInitValsArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
