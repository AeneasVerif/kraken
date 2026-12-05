/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_next_scheduled` (`Spec.Sweep.kissat_sweep_next_scheduled`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays: `flags`, `tarjan_reach`, `glue_used`) specification of
`kissat_sweep_next_scheduled(h)`: pops and returns the tail variable (`SWP_GU_LAST`) from the
doubly-linked sweep schedule (`0xFFFFFFFF#32` if empty), preserving `SweepSchedOk`. -/
@[expose] def sweepNextScheduledSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (nodes : List Nat) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepScheduleArrs vs ∧
      SweepSchedList h.cur_vars.toNat vs.glue_used vs.tarjan_reach nodes ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (trc' gu' : List (BitVec 32)) (m' : Mem 64),
        let vs' := (vs.set .tarjan_reach trc').set .glue_used gu'
        trc'.length = 2 * h.max_vars.toNat → gu'.length = 64 →
        (∀ i < 64, i ≠ swpGuFirst → i ≠ swpGuLast → gu'[i]? = vs.glue_used[i]?) →
        ((r = 0xFFFFFFFF#32 ∧ nodes = [] ∧ SweepSchedList h.cur_vars.toNat gu' trc' []) ∨
          (r.toNat < h.cur_vars.toNat ∧ ∃ nodes', nodes = nodes' ++ [r.toNat] ∧
            SweepSchedList h.cur_vars.toNat gu' trc' nodes')) →
        (Eq (h.At hp) ⋆ ArrSet h sweepScheduleArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepNextScheduledSpec_xfree : Spec.XFree sweepNextScheduledSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
