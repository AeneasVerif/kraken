/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_backbone_units`
(`Spec.Sweep.kissat_sweep_backbone_units`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`20` arrays) specification of
`kissat_sweep_backbone_units(h, nv, rbit_in, tick_lim)`: tests constant-signature cone variables
and installs level-0 unit clauses into the dense formula while preserving `SweepCoreInvW`. -/
@[expose] def sweepUnitsSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (hp, nv, rbit_in, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ SweepCoreInvW F0 F_cur h vs ∧ ArrLensOk h sweepUnitsArrs vs ∧
      SweepConeOk F_cur h vs nv.toNat ∧ rbit_in.toNat ≤ 64 ∧
      SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' → ArrLensOk h' sweepUnitsArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs a) →
        vs'.arena = vs.arena → vs'.work_stk1 = vs.work_stk1 →
        SweepConeOk F_cur h' vs' nv.toNat →
        SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
        (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 → r.toNat ≤ 64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepUnitsSpec_xfree : Spec.XFree sweepUnitsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
