/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_variables` (`Spec.Sweep.kissat_sweep_variables`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`32` arrays + `swpSchedRegion`) specification of
`kissat_sweep_variables(h, budget, tick_lim)`: runs budgeted dense variable sweeping with
`SweepTmkZero` and persistent schedule saving into `swpSchedRegion`, preserving `SweepDenseInv`
and `SweepHdrGeom`. -/
@[expose] def sweepVarsSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, _budget, _tlim, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrGeom h hp ∧ SweepDenseInv F0 h vs ∧ ArrLensOk h sweepVarsArrs vs ∧
      SweepTmkZero h.cur_vars.toNat vs.tarjan_mark ∧
      (vs.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepVarsArrs vs ⋆ swpSchedRegion h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel.toNat ≤ h.fuel.toNat →
        SweepHdrGeom h' hp → SweepDenseInv F0 h' vs' → ArrLensOk h' sweepVarsArrs vs' →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        SweepTmkZero h'.cur_vars.toNat vs'.tarjan_mark →
        (vs'.glue_used[swpGuSchedLen]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 →
        (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepVarsArrs vs' ⋆ swpSchedRegion h' ⋆ R) m' →
        Q (r, ()) m'

theorem sweepVarsSpec_xfree : Spec.XFree sweepVarsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
