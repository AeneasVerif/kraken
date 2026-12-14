/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Specification of `kissat_dense_propagate_literal`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`10` arrays) specification of
`kissat_dense_propagate_literal(h, lit)`: level-0 dense unit propagation for one literal. -/
@[expose] def densePropagateLiteralSpec : Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h densePropArrs vs ∧
      Level0WitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' densePropArrs vs' →
        Level0WitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.propagated = h.propagated →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (ok = true → h'.inconsistent = h.inconsistent) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem densePropagateLiteralSpec_xfree : Spec.XFree densePropagateLiteralSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
