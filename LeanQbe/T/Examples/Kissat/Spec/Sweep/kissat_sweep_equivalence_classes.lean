/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_equivalence_classes`
(`Spec.Sweep.kissat_sweep_equivalence_classes`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint `ArrSet` (`12` arrays) specification of
`kissat_sweep_equivalence_classes(h, nv, rbit_in, tick_lim)`: refines signature classes to
proven literal equivalences in `work_stk2` and learns matching binary clauses in Kitten. -/
@[expose] def sweepClassesSpec : Spec [i64, i32, i32, i64] [i64] :=
  fun (hp, nv, rbit_in, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepKittenHdr h hp ∧ h.cur_level = 0#64 ∧ ArrLensOk h sweepClassesArrs vs ∧
      ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
      (h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      SweepValsSound F_cur h.cur_vars.toNat vs.values ∧
      SweepConeOk F_cur h vs nv.toNat ∧ rbit_in.toNat ≤ 64 ∧
      SweepHwmOk h vs.glue_used vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepClassesArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        let L := kittenLayoutOfCap h'.scratch_cap.toNat
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.wlen = h.wlen →
        h'.trail_end = h.trail_end → h'.propagated = h.propagated →
        h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrBounds h' → ArrLensOk h' sweepClassesArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → vs' a = vs a) →
        vs'.values = vs.values → vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec →
        vs'.watch_stk = vs.watch_stk → vs'.work_stk1 = vs.work_stk1 →
        KittenHwmClean L (vs'.glue_used[swpGuHwm]?.getD 0#32)
          (kittenStateOfScratch L vs'.scratch_buf) →
        (r = 1#64 ∨ r = 20#64) →
        (r = 1#64 → h'.inconsistent = 0#64 ∧
          SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2
            (kittenStateOfScratch L vs'.scratch_buf).neq.toNat) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepClassesArrs vs' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepClassesSpec_xfree : Spec.XFree sweepClassesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
