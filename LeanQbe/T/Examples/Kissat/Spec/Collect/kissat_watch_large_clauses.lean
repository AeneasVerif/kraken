/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_watch_large_clauses` (`Spec.Collect.kissat_watch_large_clauses`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `6`-array specification of `kissat_watch_large_clauses(h)`: ranks literals
of live large arena clauses and attaches sparse 2WL watches, modifying only `oom`, `wlen`,
`wusable`, and `(arena, watch_vec, watch_stk, wsort)` (`values` and `level` are read-only). -/
@[expose] def watchLargeClausesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (ar : List (BitVec 32)) (vals : List (BitVec 8))
      (lvl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      WatchLargeOk h ar vals lvl wvec wstk wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) = []) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32))
        (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        WatchLargeOk h' ar' vals lvl wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          arenaWatchLargePairsOk (arenaClauseRefs ar' h.arena_len.toNat) ar' oom'
            h.cur_vars.toNat l (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)))
              →
        ArenaPermEq h.arena_len.toNat ar ar' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

theorem watchLargeClausesSpec_xfree : Spec.XFree watchLargeClausesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
