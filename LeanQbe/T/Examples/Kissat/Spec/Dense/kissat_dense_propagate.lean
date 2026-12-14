/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base

/-!
# Specification of `kissat_dense_propagate` (`Spec.Dense.kissat_dense_propagate`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Dense

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `ArrSet` (`10` arrays) specification of `kissat_dense_propagate(h)`:
drains pending level-0 trail assignments in dense mode while framing all scratch buffers. -/
@[expose] def densePropagateSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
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
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        (ok = true ↔ h'.inconsistent = 0#64) →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem densePropagateSpec_xfree : Spec.XFree densePropagateSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Dense
