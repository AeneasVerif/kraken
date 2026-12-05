/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_rewatch_clauses_range` (`Spec.Collect.kissat_rewatch_clauses_range`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `6`-array contract for `kissat_rewatch_clauses_range(h, start, dst)`. -/
@[expose] def rewatchClausesRangeSpec : Spec [i64, i64, i64] [.bool] :=
  fun (hp, start, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchArenaBounds h ∧
      ArrLensOk h collectRewatchArrs vs ∧
      start.toNat ≤ h.arena_len.toNat ∧
      (start.toNat < h.arena_len.toNat →
        start.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      dst.toNat = h.arena_len.toNat ∧
      h.dense_mode = 0#64 ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      DenseWatchLargeOk h vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        ∀ pr ∈ Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l),
          pr.2.toNat < start.toNat) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, start.toNat ≤ r →
        arenaClauseGarb vs.arena r = false ∧
        (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectRewatchArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
        (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
        let h' := collectRewatchHdr h wlen' wu' oom'
        let vs' :=
          (((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchArenaBounds h' →
        ArrLensOk h' collectRewatchArrs vs' →
        ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
        WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          arena' wvec' wstk' →
        ArenaPermEq h.arena_len.toNat vs.arena arena' →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          arenaHdr arena' r = arenaHdr vs.arena r ∧
          arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
        Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
        DenseWatchLargeOk h' vs' →
        (ok = false → oom' = 1#64) →
        (ok = true → oom' = h.oom) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectRewatchArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Collect
