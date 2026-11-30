/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Specification of `kissat_dense_propagate_unit`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_dense_propagate_unit(h, lit)`: level-0 dense unit propagation marking satisfied large
clauses `PH_GARB` while framing all BVE, congruence, sweep, and forward scratch arrays. -/
@[expose] def densePropagateUnitSpec : Spec [i64, i32] [.bool] :=
  fun (hp, _lit, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h denseUnitArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DensePropFrame h h' vs vs' → DenseHdrBounds h' →
        ArrLensOk h' denseUnitArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.cur_level = 0#64 →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem densePropagateUnitSpec_xfree : Spec.XFree densePropagateUnitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
