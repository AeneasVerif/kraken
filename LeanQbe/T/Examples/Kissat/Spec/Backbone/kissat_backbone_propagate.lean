/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base

/-!
# Specification of `kissat_backbone_propagate` (`Spec.Backbone.kissat_backbone_propagate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `6`-array binary propagation contract for
`kissat_backbone_propagate(h, prop_start, stop_early)`: preserves `BbTrailInv`, extends
`BackboneProbeSeg` when `cur_level > 0`, and records a sound entailed conflict on `false`. -/
@[expose] def backbonePropagateSpec : Spec [i64, i64, .bool] [.bool] :=
  fun (hp, prop_start, _stop_early, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (saved0 max_lvl : Nat) (vals0 : List (BitVec 8))
      (lvl0 rsns0 trl0 : List (BitVec 32)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      BbPropPre F_cur h vs prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h bbPropArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        BbPropPost F_cur h h' vs vs' prop_start.toNat saved0 max_lvl vals0 lvl0 rsns0 trl0 ok →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' bbPropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Backbone
