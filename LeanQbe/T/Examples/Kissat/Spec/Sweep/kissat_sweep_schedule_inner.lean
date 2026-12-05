/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_schedule_inner` (`Spec.Sweep.kissat_sweep_schedule_inner`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays: `flags`, `tarjan_reach`, `glue_used`) specification of
`kissat_sweep_schedule_inner(h, v)`: moves active variable `v` to the tail (`SWP_GU_LAST`) of the
doubly-linked sweep schedule in `tarjan_reach`, preserving `SweepSchedOk`. -/
@[expose] def sweepScheduleInnerSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepScheduleArrs vs ∧
      SweepSchedOk h.cur_vars.toNat vs.glue_used vs.tarjan_reach ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs ⋆ R) m ∧
      ∀ (trc' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
        trc'.length = 2 * h.max_vars.toNat → gu'.length = 64 →
        (∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) →
        SweepSchedOk h.cur_vars.toNat gu' trc' →
        (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs' ⋆ R) m' →
        Q () m'

theorem sweepScheduleInnerSpec_xfree : Spec.XFree sweepScheduleInnerSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
