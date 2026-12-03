/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_collect_candidates`
(`Spec.Sweep.kissat_sweep_collect_candidates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`7` arrays) specification of
`kissat_sweep_collect_candidates(h)`: collects active unassigned candidates bounded by
`WatchStackLayout` and heap-sorts them in `tarjan_reach`. -/
@[expose] def sweepCollectCandsSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepCollectCandsArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs ⋆ R) m ∧
      ∀ (nc : BitVec 32) (trc' ws2' : List (BitVec 32)) (m' : Mem 64),
        let vs' := { vs with tarjan_reach := trc', work_stk2 := ws2' }
        trc'.length = 2 * h.max_vars.toNat → ws2'.length = 2 * h.max_vars.toNat →
        nc.toNat ≤ h.cur_vars.toNat →
        (∀ i < nc.toNat, (trc'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs' ⋆ R) m' →
        Q (nc, ()) m'

theorem sweepCollectCandsSpec_xfree : Spec.XFree sweepCollectCandsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
