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

/-- Small-footprint `ArrSet` (`9` arrays) specification of
`kissat_sweep_collect_candidates(h)`: collects unscheduled active unassigned candidates into
`work_stk1` and merge-sorts them ascending by occurrence degree via `wsort`. -/
@[expose] def sweepCollectCandsSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ ArrLensOk h sweepCollectCandsArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs ⋆ R) m ∧
      ∀ (nc : BitVec 32) (fl' wsrt' ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
        let vs' :=
          (((vs.set .flags fl').set .wsort wsrt').set .work_stk1 ws1').set .work_stk2 ws2'
        fl'.length = h.max_vars.toNat → wsrt'.length = 2 * h.max_vars.toNat →
        ws1'.length = 2 * h.max_vars.toNat → ws2'.length = 2 * h.max_vars.toNat →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~swpFlSweep) = (vs.flags[v]?.getD 0#32 &&& ~~~swpFlSweep)) →
        nc.toNat ≤ h.cur_vars.toNat →
        (∀ i < nc.toNat, (ws1'[i]?.getD 0#32).toNat < h.cur_vars.toNat) →
        (∀ i < nc.toNat, ∀ j < nc.toNat, i ≠ j → ws1'[i]? ≠ ws1'[j]?) →
        (∀ i < nc.toNat,
          let v := (ws1'[i]?.getD 0#32).toNat
          vs.tarjan_reach[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          vs.tarjan_reach[h.cur_vars.toNat + v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
          vs.glue_used[swpGuFirst]?.getD 0xFFFFFFFF#32 ≠ BitVec.ofNat 32 v) →
        (Eq (h.At hp) ⋆ ArrSet h sweepCollectCandsArrs vs' ⋆ R) m' →
        Q (nc, ()) m'

theorem sweepCollectCandsSpec_xfree : Spec.XFree sweepCollectCandsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
