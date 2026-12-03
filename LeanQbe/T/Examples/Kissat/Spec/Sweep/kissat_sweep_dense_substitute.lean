/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_dense_substitute`
(`Spec.Sweep.kissat_sweep_dense_substitute`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`22` arrays) specification of
`kissat_sweep_dense_substitute(h, neq)`: incrementally folds proven equivalences from `work_stk2`
into `repr`, runs `substitute_literal` and `dense_propagate`, returning `false` only on `F0.Unsat`.
-/
@[expose] def sweepDenseElsSpec : Spec [i64, i32] [.bool] :=
  fun (hp, neq, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepDenseElsArrs vs ∧
      SweepEqBufOk F_cur h.cur_vars.toNat vs.work_stk2 neq.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) vs.repr ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepDenseElsArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' →
        ArrLensOk h' sweepDenseElsArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepDenseElsArrs → vs' a = vs a) →
        vs'.work_stk2 = vs.work_stk2 →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepDenseElsArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem sweepDenseElsSpec_xfree : Spec.XFree sweepDenseElsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
