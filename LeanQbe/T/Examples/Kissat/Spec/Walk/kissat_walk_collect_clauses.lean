/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base

/-!
# Specification of `kissat_walk_collect_clauses` (`Spec.Walk.kissat_walk_collect_clauses`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `5`-array specification of `kissat_walk_collect_clauses(h)`: collects
unsatisfied/active clauses into `scratch_buf[2200 ..)` and marks level-0 satisfied irredundant
clauses `PH_GARB`, preserving `arenaClauseRefs`, `ArenaPermEq`, `ArenaClausesInv`,
`WatchesInv`, `ArenaVarsNodup`, `arenaLargeSrchOk`, and array lengths. -/
@[expose] def walkCollectClausesSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkCollectArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkCollectArrs vs ⋆ R) m ∧
      ∀ (ag' ni' : BitVec 64) (ar' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        let h' := (h.set_arena_garbage ag').set_num_irred ni'
        let vs' := (vs.set .arena ar').set .scratch_buf scr'
        ar'.length = vs.arena.length →
        scr'.length = vs.scratch_buf.length →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena ar' →
        (∀ (F_cur : List (List Nat)),
          ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena →
          ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar') →
        (∀ (F_cur : List (List Nat)),
          WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            vs.arena vs.watch_vec vs.watch_stk →
          WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            ar' vs.watch_vec vs.watch_stk) →
        (ArenaVarsNodup h.arena_len.toNat vs.arena →
          ArenaVarsNodup h.arena_len.toNat ar') →
        (arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar') →
        (Eq (h'.At hp) ⋆ ArrSet h' walkCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Walk
