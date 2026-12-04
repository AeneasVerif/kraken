/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_save_minimum` (`Spec.Walk.kissat_walk_save_minimum`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_walk_save_minimum(h, best_pos, trail_ok)`:
updates `walk_best` and `phases` while preserving `h` and all array lengths. -/
@[expose] def walkSaveMinSpec : Spec [i64, i64, .bool] [] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h walkSaveMinArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkSaveMinArrs vs ⋆ R) m ∧
      ∀ (ph' wbest' : List (BitVec 8)) (m' : Mem 64),
        ph'.length = vs.phases.length →
        wbest'.length = vs.walk_best.length →
        let vs' := (vs.set .phases ph').set .walk_best wbest'
        (Eq (h.At hp) ⋆ ArrSet h walkSaveMinArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
