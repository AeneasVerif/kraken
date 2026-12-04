/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_run` (`Spec.Walk.kissat_walk_run`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward

/-- Small-footprint `17`-array specification of `kissat_walk_run(h)`: performs dense binary
watch roundtrip, large-clause watch reconnection, and ProbSAT local search while preserving
`WalkHdrBounds`, `ArenaClausesInv`, `ModeWatchesInv`, `LitMarksClear`, `ArenaVarsNodup`,
`arenaLargeSrchOk`, `DenseWatchLargeOk`, and `ArenaPermEq` (`values`, `flags`, `level`,
`phases_target` read-only). -/
@[expose] def walkRunSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkRunArrs vs ∧
      h.dense_mode = 0#64 ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode vs.arena vs.watch_vec vs.watch_stk ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      DenseWatchLargeOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkRunArrs vs ⋆ R) m ∧
      ∀ (oom' wlen' wu' nb' fuel' wcnt' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkRunHdr h oom' wlen' wu' nb' fuel' wcnt'
        WalkHdrBounds h' →
        ArrLensOk h' walkRunArrs vs' →
        (∀ a, a ∉ walkRunArrs → vs' a = vs a) →
        vs'.values = vs.values →
        vs'.flags = vs.flags →
        vs'.level = vs.level →
        vs'.phases_target = vs.phases_target →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena →
        ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena →
        DenseWatchLargeOk h' vs' →
        (Eq (h'.At hp) ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
