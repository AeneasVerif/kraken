/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_backbone_backtrack` (`Spec.Backbone.kissat_backbone_backtrack`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array contract for `kissat_backbone_backtrack(h, saved, target_lvl)`:
unwinds `trail` back to `saved`, clearing `values` on popped literal pairs and setting
`trail_end := saved` and `cur_level := target_lvl`. -/
@[expose] def backboneBacktrackSpec : Spec [i64, i64, i64] [] :=
  fun (hp, saved, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (trl : List (BitVec 32)) (R : Mem 64 → Prop),
      BbUnwindOk h saved.toNat vals trl ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.trail trl ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        let h' := (h.set_trail_end saved).set_cur_level target_lvl
        BbUnwindValsEq saved.toNat h.trail_end.toNat trl vals vals' →
        (Eq (h'.At hp) ⋆ array (t := i8) h'.values vals' ⋆
          array (t := i32) h'.trail trl ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
