/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_substitute_literal`
(`Spec.Sweep.kissat_sweep_substitute_literal`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`25` arrays) specification of
`kissat_sweep_substitute_literal(h, l, rl)`: eliminates occurrences of merged literal `l` in favor
of `rl` under `LitEquiv`, preserving `repr`, `lit_mark`, and `scratch_buf[1280 ..)`. -/
@[expose] def sweepElsLitSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, l, rl, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      SweepHdrBounds h ∧ SweepDenseInvW F0 F_cur h vs ∧ ArrLensOk h sweepElsArArrs vs ∧
      l.toNat < 2 * h.cur_vars.toNat ∧ rl.toNat < 2 * h.cur_vars.toNat ∧
      l.toNat / 2 ≠ rl.toNat / 2 ∧
      LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SweepDenseFrame h h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
        SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
        (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs a) →
        vs'.repr = vs.repr → vs'.lit_mark = vs.lit_mark →
        (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
        (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs.glue_used[i]?) →
        arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

theorem sweepElsLitSpec_xfree : Spec.XFree sweepElsLitSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
