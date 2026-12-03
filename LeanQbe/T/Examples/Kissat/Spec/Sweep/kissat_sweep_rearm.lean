/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_rearm` (`Spec.Sweep.kissat_sweep_rearm`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`4` arrays: `flags`, `watch_vec`, `arena`, `watch_stk`) spec of
`kissat_sweep_rearm(h, v)`: sets `FL_SWEEP` on active neighbors of `v`, modifying only `flags`. -/
@[expose] def sweepRearmSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h sweepRearmArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
        vs.arena vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepRearmArrs vs ⋆ R) m ∧
      ∀ (flags' : List (BitVec 32)) (m' : Mem 64),
        flags'.length = h.max_vars.toNat →
        (Eq (h.At hp) ⋆ ArrSet h sweepRearmArrs { vs with flags := flags' } ⋆ R) m' →
        Q () m'

theorem sweepRearmSpec_xfree : Spec.XFree sweepRearmSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
