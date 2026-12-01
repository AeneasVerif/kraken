/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base

/-!
# Specification of `kissat_next_random_decision_level`
(`Spec.Decide.kissat_next_random_decision_level`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-- Small-footprint contract for `kissat_next_random_decision_level(h, max_lvl)`: owns `FullHdr`
and `randecArrs` (`values`, `flags`, `glue_used`), mutating only `h.rng_state` and
`glue_used[36..63]` (`GuPrefixPres`), returning `-1` or an active unassigned variable. -/
@[expose] def randecVarLvlSpec : Spec [i64, i64] [i64] :=
  fun (hp, _max_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      RandecOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h randecArrs vs ⋆ R) m ∧
      ∀ (rng' : BitVec 64) (gu' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        gu'.length = 64 → GuPrefixPres vs.glue_used gu' →
        RandecVarOk h vs.flags vs.values r →
        let h' := h.set_rng_state rng'
        let vs' := { vs with glue_used := gu' }
        (Eq (h'.At hp) ⋆ ArrSet h' randecArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Decide
