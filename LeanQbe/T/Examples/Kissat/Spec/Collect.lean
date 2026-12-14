/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Collect` (`Spec.Collect`)

Coalesced specification module defining all `21` `Collect` function contracts and `specs` matching
`Src.Collect.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint `2`-array specification of `kissat_collect_lit_rank(vals, lvl, l)`. -/
@[expose] def collectLitRankSpec : Spec [i64, i64, i32] [i64] :=
  fun (vals_ptr, lvl_ptr, l, ()) m Q _ =>
    ∃ (vals : List (BitVec 8)) (lvl : List (BitVec 32)) (R : Mem 64 → Prop),
      l.toNat < vals.length ∧ l.toNat / 2 < lvl.length ∧
      (array (t := i8) vals_ptr vals ⋆ array (t := i32) lvl_ptr lvl ⋆ R) m ∧
      ∀ r : BitVec 64, Q (r, ()) m

/-- Small-footprint `6`-array contract for `kissat_flush_binary_watches_range(h, keep_before)`:
removes garbage/duplicate binary watches and large watches with `cref ≥ keep_before`. -/
@[expose] def flushBinaryWatchesRangeSpec : Spec [i64, i64] [] :=
  fun (hp, keep_before, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushArrs vs ∧
      (0 < keep_before.toNat → h.dense_mode = 0#64) ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (0 < keep_before.toNat → ∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h.oom h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs vs.watch_stk
            (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushArrs vs ⋆ R) m ∧
      ∀ (fl' wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' :=
          (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushArrs vs' →
        WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk' l
            (watchOff wvec' l) (watchSize wvec' l)) →
        (h'.dense_mode = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
          Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h'.oom h'.cur_vars.toNat l
            (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' →
        Q () m'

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

/-- Small-footprint `6`-array contract for `kissat_rewatch_arena_impl(h, dst)`. -/
@[expose] def rewatchArenaImplSpec : Spec [i64, i64] [.bool] :=
  fun (hp, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchArenaBounds h ∧
      ArrLensOk h collectRewatchArrs vs ∧
      dst.toNat = h.arena_len.toNat ∧
      h.dense_mode = 0#64 ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      DenseWatchLargeOk h vs ∧
      (∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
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

/-- Small-footprint `3`-array (`watchPushArrs`) specification of
`kissat_flush_large_connected(h)`: strips all large watches across `0 ..< 2 * h.cur_vars`, clears
zero-size watch offsets, preserves all binary watches, and optionally defragments `watch_stk`,
modifying only `h.wlen`, `h.wusable`, `watch_vec`, `watch_stk`, and `wsort`. -/
@[expose] def flushLargeConnectedSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h watchPushArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' watchPushArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ ArrSet h' watchPushArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array (`collectFlushLargeDedupArrs`) specification of
`kissat_flush_large_watches_dedup(h)`: strips large watches and deduplicates binary watches using
`lit_mark` (zeroed on exit), sets `FL_ELIM_C` on affected endpoints without altering
`FL_ACTIVE | FL_ELIM | FL_SUBST`, and updates `h.wlen`, `h.wusable`, and `h.num_binary`. -/
@[expose] def flushLargeWatchesDedupSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushLargeDedupArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushLargeDedupArrs vs ⋆ R) m ∧
      ∀ (fl' : List (BitVec 32)) (lm' : List (BitVec 8)) (wvec' wstk' wsort' : List (BitVec 32))
        (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' := ((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set .watch_stk
          wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushLargeDedupArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (∀ v < h.max_vars.toNat,
          (fl'[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs.flags[v]?.getD 0#32 &&& ~~~flElimCBit)) →
        (∀ l < 2 * h.cur_vars.toNat, lm'[l]?.getD 0#8 = 0#8) →
        (∀ l, 2 * h.cur_vars.toNat ≤ l → lm'[l]? = vs.lit_mark[l]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `3`-array (`collectFlushElimArrs`) specification of
`kissat_flush_elim_large_clauses(h)`: sets `PH_GARB` on live large arena clauses containing a
positive-value (`vals > 0`) or eliminated (`FL_ELIM`) literal, updating `arena_garbage`,
`num_redundant`, and `num_irred` while preserving `ArenaClausesInv` and `ArenaVarsNodup`. -/
@[expose] def flushElimLargeClausesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h collectFlushElimArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushElimArrs vs ⋆ R) m ∧
      ∀ (ag' nr' ni' : BitVec 64) (ar' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni'
        let vs' := vs.set .arena ar'
        ArrLensOk h' collectFlushElimArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat →
        arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
          arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
          (arenaClauseGarb ar' r = false → arenaClauseGarb vs.arena r = false) ∧
          (arenaClauseGarb ar' r = false →
            arenaClauseLits ar' r = arenaClauseLits vs.arena r)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushElimArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `6`-array contract for `kissat_flush_binary_watches_impl(h)`:
flushes all large watches and deduplicates binary watches, yielding `BinOnlyWatchesInv`. -/
@[expose] def flushBinaryWatchesImplSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32))
      (vs : ArrVals) (R : Mem 64 → Prop),
      WatchHdrBounds h ∧
      ArrLensOk h collectFlushArrs vs ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
        vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h collectFlushArrs vs ⋆ R) m ∧
      ∀ (fl' wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
        let h' := collectFlushHdr h wlen' wu' nb'
        let vs' :=
          (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        WatchHdrBounds h' →
        ArrLensOk h' collectFlushArrs vs' →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
        (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `5`-array contract for `kissat_flush_binary_watches(h)`. -/
abbrev flushBinaryWatchesSpec : Spec [i64] [] :=
  flushBinaryWatchesImplSpec

/-- Sweep-compatible core trail/value/level, compacted-arena prefix `[0 ..< dst)`, and
watch-slice `< dst` invariant (omits unswept arena reasons `>= src` while sweeping). -/
structure SweepClauseCoreInv (F0 : CNF Nat) (F_cur : List (List Nat)) (dst : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  ext_sound : ExtUnsatSound F0 h.cur_vars.toNat F_cur
  inconsistent_sound : h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat
  trail_inv : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  dec_earliest : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
    (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    (0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      vs.reason[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
    j ≤ i
  levels_inhabited : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    ∃ i < h.trail_end.toNat, (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  vals_level0_rsn_none : ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 1#8 → (vs.level[l / 2]?.getD 0#32).toNat = 0 →
    vs.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
  arena : ArenaClausesInv F_cur h.cur_vars.toNat dst vs.arena
  srch_ok : Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena dst) vs.arena
  watch_layout : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  watch_slices : ∀ l < 2 * h.cur_vars.toNat,
    WatchSliceLtOk dst F_cur h.cur_vars.toNat dst vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)

/-- Small-footprint `20`-array contract for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)` (`at_root` ignored in v2; sweeps
level-0 fixed/inactive literals, backtracks to level 0 on empty/unit collapse or OOM, and folds
binary reasons when `PH_RSN` shrinks to size `2`). -/
@[expose] def sparseSweepClauseSpec : Spec [i64, i64, i64, i32, .bool] [i64] :=
  fun (hp, src, dst, old_sz, _at_root, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      ArrLensOk h collectSweepClauseArrs vs ∧
      dst.toNat ≤ src.toNat ∧
      3 ≤ old_sz.toNat ∧
      src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat ∧
      h.dense_mode = 0#64 ∧
      (∀ j < old_sz.toNat,
        (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      SweepClauseCoreInv F0 F_cur dst.toNat h vs ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)) ∧
      (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        CollectSweepHdrFrame h h' →
        DenseHdrBounds h' →
        ArrLensOk h' collectSweepClauseArrs vs' →
        (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
        (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
          vs'.arena[i]? = vs.arena[i]?) →
        SweepClauseCoreInv F0 F_cur dst.toNat h' vs' →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (0 < h'.cur_level.toNat →
          h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
          vs'.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
          h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
          (r = 0xFFFFFFFF#64 →
            (vs'.reason = vs.reason ∧
              ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
                ∃ j < old_sz.toNat,
                  let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
                  lit.toNat / 2 < h.cur_vars.toNat ∧
                  (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                  vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
            (let l0 := vs'.arena[dst.toNat + 3]?.getD 0#32
             let l1 := vs'.arena[dst.toNat + 4]?.getD 0#32
             let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
             l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
             List.Sublist [l0.toNat, l1.toNat] lits0 ∧
             l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
             (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
               (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
                 vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
             (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
             vs'.reason =
               (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
                else if l0.toNat / 2 < h.cur_vars.toNat ∧
                    (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                  vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                else if l1.toNat / 2 < h.cur_vars.toNat ∧
                    (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                  vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
                else vs.reason)))) →
        (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) →
        (r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) →
        (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64) →
        (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) →
        (r = 1#64 →
          h'.cur_level = 0#64 ∧
          (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
        (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
          h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
          (∀ j < r.toNat,
            (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
            (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
          (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
            l ∈ ((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat ∨
            (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
              vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) →
        (∀ l < 2 * h'.cur_vars.toNat,
          Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
            (watchSize vs'.watch_vec l) =
          Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
            (watchSize vs.watch_vec l)) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectSweepClauseArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `6`-array contract for `kissat_rewatch_arena(h, dst)`. -/
abbrev rewatchArenaSpec : Spec [i64, i64] [.bool] :=
  rewatchArenaImplSpec

/-- Precondition bounds and clause-chain invariant for `kissat_move_redundant_pass2`. -/
@[expose] def MovePass2Pre (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32))
    (mid rlen dst : Nat) : Prop :=
  mid + rlen = dst ∧
  dst < 2 * dimacsBound ∧
  arIn.length = dst ∧
  rlen ≤ buf.length ∧
  buf.length < 2 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsnsIn.length ∧
  rsnsIn.length < 2 * dimacsBound ∧
  MoveRangeChain buf 0 rlen rlen

/-- Postcondition relation for `kissat_move_redundant_pass2`. -/
@[expose] def MovePass2Post (h : FullHdr) (arIn buf rsnsIn arOut rsnsOut : List (BitVec 32))
    (mid rlen dst : Nat) : Prop :=
  arOut.length = dst ∧
  rsnsOut.length = rsnsIn.length ∧
  (∀ i < mid, arOut[i]? = arIn[i]?) ∧
  MoveRangeChain arOut mid dst rlen ∧
  (∀ r, RefInChain arOut mid dst r →
    let sz := (arOut[r + 2]?.getD 0#32).toNat
    (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧ arOut[r + 1]? = some 2#32 ∧
    ∃ rp, RefInChain buf 0 rlen rp ∧ r = mid + rp ∧
      arOut[r]? = some (buf[rp]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      (buf[rp + 2]?.getD 0#32).toNat = sz ∧
      ∀ j < sz, arOut[r + 3 + j]? = buf[rp + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    ((∀ rp, RefInChain buf 0 rlen rp →
        (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp + 1]?.getD 0#32 ≠ BitVec.ofNat 32 v) →
      rsnsOut[v]? = rsnsIn[v]?) ∧
    (∀ rp, RefInChain buf 0 rlen rp →
      (buf[rp]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
      buf[rp + 1]?.getD 0#32 = BitVec.ofNat 32 v →
      (∀ rp2, RefInChain buf 0 rlen rp2 →
        (buf[rp2]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 →
        buf[rp2 + 1]?.getD 0#32 = BitVec.ofNat 32 v → rp2 = rp) →
      rsnsOut[v]? = some (BitVec.ofNat 32 (mid + rp))))

/-- Small-footprint contract for `kissat_move_redundant_pass2(h, mid, rlen, dst, buf)`. -/
@[expose] def movePass2Spec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (hp, mid, rlen, dst, bufPtr, ()) m Q _ =>
    ∃ (h : FullHdr) (arIn buf rsnsIn : List (BitVec 32)) (R : Mem 64 → Prop),
      MovePass2Pre h arIn buf rsnsIn mid.toNat rlen.toNat dst.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arIn ⋆ array (t := i32) h.reason rsnsIn ⋆
        array (t := i32) bufPtr buf ⋆ R) m ∧
      ∀ (arOut rsnsOut : List (BitVec 32)) m',
        let fred' := if mid.toNat < dst.toNat then mid else 0xFFFFFFFF#64
        MovePass2Post h arIn buf rsnsIn arOut rsnsOut mid.toNat rlen.toNat dst.toNat →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena arOut ⋆
          array (t := i32) h.reason rsnsOut ⋆ array (t := i32) bufPtr buf ⋆ R) m' →
        Q () m'

section
open Classical

/-- Precondition bounds, clause chain, and reason uniqueness for `kissat_move_redundant_buffered`.
-/
@[expose] def MoveBufPre (h : FullHdr) (arPre buf rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst redWords : Nat) : Prop :=
  fr ≤ dst ∧
  dst < 2 * dimacsBound ∧
  arPre.length = dst ∧
  redWords ≤ buf.length ∧
  buf.length < 2 * dimacsBound ∧
  h.cur_vars.toNat < 2 * dimacsBound ∧
  2 * h.cur_vars.toNat ≤ vals.length ∧
  vals.length < 4 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsns.length ∧
  rsns.length < 2 * dimacsBound ∧
  MoveRangeChain arPre fr dst redWords ∧
  (∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8) ∧
  MoveRedRsnUnique arPre vals rsns h.cur_vars.toNat fr dst

/-- Postcondition relation for `kissat_move_redundant_buffered`. -/
@[expose] def MoveBufPost (h : FullHdr) (arPre buf rsns arOut bufOut rsns' : List (BitVec 32))
    (vals : List (BitVec 8)) (fr mid dst : Nat) : Prop :=
  arOut.length = dst ∧
  bufOut.length = buf.length ∧
  rsns'.length = rsns.length ∧
  fr ≤ mid ∧
  mid ≤ dst ∧
  (∀ i < fr, arOut[i]? = arPre[i]?) ∧
  MoveRangeChain arOut fr mid 0 ∧
  MoveRangeChain arOut mid dst (dst - mid) ∧
  (∀ r, RefInChain arOut fr mid r ∨ RefInChain arOut mid dst r →
    let sz := (arOut[r + 2]?.getD 0#32).toNat
    (arOut[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
    ∃ src, RefInChain arPre fr dst src ∧
      (mid ≤ r → arOut[r + 1]? = some 2#32) ∧
      (r < mid → arOut[r + 1]? = arPre[src + 1]?) ∧
      (arPre[src + 2]?.getD 0#32).toNat = sz ∧
      ∀ j < sz, arOut[r + 3 + j]? = arPre[src + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    if MoveLiveRsn arPre vals rsns fr dst v then
      let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
      fr ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧
      (RefInChain arOut fr mid r' ∨ RefInChain arOut mid dst r') ∧
      (arOut[r' + 2]?.getD 0#32).toNat = (arPre[r0.toNat + 2]?.getD 0#32).toNat ∧
      ∀ j < (arPre[r0.toNat + 2]?.getD 0#32).toNat,
        arOut[r' + 3 + j]? = arPre[r0.toNat + 3 + j]?
    else rsns'[v]?.getD 0xFFFFFFFF#32 = r0)

/-- Small-footprint contract for `kissat_move_redundant_buffered(h, first_red, dst, buf)`. -/
@[expose] def moveBufSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, first_red, dst, bufPtr, ()) m Q _ =>
    ∃ (h : FullHdr) (arPre buf rsns : List (BitVec 32)) (vals : List (BitVec 8))
      (redWords : Nat) (R : Mem 64 → Prop),
      MoveBufPre h arPre buf rsns vals first_red.toNat dst.toNat redWords ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arPre ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) bufPtr buf ⋆ R) m ∧
      ∀ (arOut bufOut rsns' : List (BitVec 32)) (mid : Nat) m',
        let fred' := if mid < dst.toNat then BitVec.ofNat 64 mid else 0xFFFFFFFF#64
        MoveBufPost h arPre buf rsns arOut bufOut rsns' vals first_red.toNat mid dst.toNat →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena arOut ⋆
          array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns' ⋆
          array (t := i32) bufPtr bufOut ⋆ R) m' →
        Q () m'

end

section
open Classical

/-- Precondition bounds, clause chain, and reason uniqueness for
`kissat_move_redundant_clauses_to_end`. -/
@[expose] def MoveEndPre (h : FullHdr) (ar scr rsns : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst rw0 : Nat) : Prop :=
  fr < dst ∧
  dst ≤ h.arena_cap.toNat ∧
  h.arena_cap.toNat < 2 * dimacsBound ∧
  ar.length = h.arena_cap.toNat ∧
  h.scratch_cap.toNat < 2 * dimacsBound ∧
  scr.length = h.scratch_cap.toNat ∧
  h.cur_vars.toNat < 2 * dimacsBound ∧
  2 * h.cur_vars.toNat ≤ vals.length ∧
  vals.length < 4 * dimacsBound ∧
  h.cur_vars.toNat ≤ rsns.length ∧
  rsns.length < 2 * dimacsBound ∧
  0 < rw0 ∧
  MoveRangeChain ar fr dst rw0 ∧
  (∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8) ∧
  MoveRedRsnUnique ar vals rsns h.cur_vars.toNat fr dst

/-- Postcondition relation for `kissat_move_redundant_clauses_to_end`. -/
@[expose] def MoveEndPost (h : FullHdr) (ar ar' scr' rsns rsns' : List (BitVec 32))
    (vals : List (BitVec 8)) (fr dst rwOut : Nat) : Prop :=
  ar'.length = h.arena_cap.toNat ∧
  scr'.length = h.scratch_cap.toNat ∧
  rsns'.length = rsns.length ∧
  (∀ i < fr, ar'[i]? = ar[i]?) ∧
  MoveRangeChain ar' fr dst rwOut ∧
  (∀ r, RefInChain ar' fr dst r →
    (ar'[r]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∧
    ∃ src, RefInChain ar fr dst src ∧
      (ar'[r + 1]? = some 2#32 ∨ ar'[r + 1]? = ar[src + 1]?) ∧
      (ar'[r + 2]?.getD 0#32).toNat = (ar[src + 2]?.getD 0#32).toNat ∧
      ∀ j < (ar[src + 2]?.getD 0#32).toNat, ar'[r + 3 + j]? = ar[src + 3 + j]?) ∧
  (∀ v < h.cur_vars.toNat,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    if MoveLiveRsn ar vals rsns fr dst v then
      let r' := (rsns'[v]?.getD 0xFFFFFFFF#32).toNat
      fr ≤ r' ∧ r' < dst ∧ r' < 0x80000000 ∧
      RefInChain ar' fr dst r' ∧
      (ar'[r' + 2]?.getD 0#32).toNat = (ar[r0.toNat + 2]?.getD 0#32).toNat ∧
      ∀ j < (ar[r0.toNat + 2]?.getD 0#32).toNat,
        ar'[r' + 3 + j]? = ar[r0.toNat + 3 + j]?
    else rsns'[v]?.getD 0xFFFFFFFF#32 = r0)

/-- Small-footprint contract for `kissat_move_redundant_clauses_to_end(h, first_red, dst)`. -/
@[expose] def moveEndSpec : Spec [i64, i64, i64] [] :=
  fun (hp, first_red, dst, ()) m Q _ =>
    ∃ (h : FullHdr) (ar scr rsns : List (BitVec 32)) (vals : List (BitVec 8))
      (rw0 : Nat) (R : Mem 64 → Prop),
      MoveEndPre h ar scr rsns vals first_red.toNat dst.toNat rw0 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.scratch_buf scr ⋆
        array (t := i8) h.values vals ⋆ array (t := i32) h.reason rsns ⋆ R) m ∧
      ∀ (ar' scr' rsns' : List (BitVec 32)) (fred' : BitVec 64) (rwOut : Nat) m',
        MoveEndPost h ar ar' scr' rsns rsns' vals first_red.toNat dst.toNat rwOut →
        (fred' = 0xFFFFFFFF#64 ∨ RefInChain ar' first_red.toNat dst.toNat fred'.toNat) →
        (Eq ((h.set_first_reducible fred').At hp) ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.reason rsns' ⋆ R) m' →
        Q () m'

end

/-- Small-footprint `22`-array contract for `kissat_sparse_collect_impl(h, use_first_red)`:
sweeps/compacts arena and binary watches from `0` or validated `first_reducible`, preserves
`CoreWitnessInv`, `DenseWatchLargeOk`, `ArenaVarsNodup`, `LastLearnedWf`, and optionally
backtracks to level `0` if a clause collapses to a unit. -/
@[expose] def sparseCollectImplSpec : Spec [i64, .bool] [i64] :=
  fun (hp, use_first_red, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      DenseHdrBounds h ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h sparseCollectArrs vs ∧
      (∃ dm0 oom0 : BitVec 64, (0 < h.cur_level.toNat → dm0 = 0#64 ∧ oom0 = h.oom) ∧
        CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) ∧
      ((if use_first_red then True else 0 < h.cur_level.toNat) → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (0 < h.cur_level.toNat → CollectReasonsMarked h vs) ∧
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        SparseCollectHdrFrame h h' →
        DenseHdrBounds h' →
        ArrLensOk h' sparseCollectArrs vs' →
        (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        h'.arena_garbage.toNat ≤ h'.arena_len.toNat →
        (use_first_red = false → h.cur_level = 0#64 → h'.arena_garbage = 0#64) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
        (0 < h'.cur_level.toNat →
          r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h.cur_level ∧
          vs'.values = vs.values ∧ vs'.level = vs.level ∧
          vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
          h'.trail_end = h.trail_end ∧ h'.unflushed = h.unflushed) →
        (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
        (r = 1#64 →
          h'.cur_level = 0#64 ∧
          (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
        (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
        (r = 2#64 → F0.Unsat) →
        (r = 3#64 → h'.oom ≠ 0#64) →
        (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Precondition bounds for `kissat_mark_reason_clauses_impl` (vacuous when `cur_level = 0`). -/
@[expose] def MarkReasonsPre (h : FullHdr) (trl lvl rsns ftrl ar : List (BitVec 32)) : Prop :=
  h.cur_level ≠ 0#64 →
    1 < ftrl.length ∧ ftrl.length ≤ 2 * dimacsBound ∧
    (ftrl[1]?.getD 0#32).toNat ≤ h.trail_end.toNat ∧
    h.trail_end.toNat ≤ trl.length ∧ trl.length < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ lvl.length ∧ lvl.length < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ rsns.length ∧ rsns.length < 2 * dimacsBound ∧
    h.arena_len.toNat ≤ ar.length ∧ ar.length < 2 * dimacsBound

/-- Small-footprint contract for `kissat_mark_reason_clauses_impl(h, set_flag)`. -/
@[expose] def markReasonsSpec : Spec [i64, .bool] [] :=
  fun (hp, set_flag, ()) m Q _ =>
    ∃ (h : FullHdr) (trl lvl rsns ftrl ar : List (BitVec 32)) (R : Mem 64 → Prop),
      MarkReasonsPre h trl lvl rsns ftrl ar ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
        array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
        array (t := i32) h.arena ar ⋆ R) m ∧
      ∀ m',
        (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
          array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
          array (t := i32) h.arena (markReasonsEff set_flag h trl lvl rsns ftrl ar) ⋆ R) m' →
        Q () m'

/-- Canonical `20`-array contract for `kissat_sparse_collect_reduce(h, from_first_red)`. -/
abbrev sparseCollectReduceSpec : Spec [i64, .bool] [i64] :=
  sparseCollectImplSpec

/-- Canonical `22`-array contract for `kissat_sparse_collect(h)`. -/
@[expose] def sparseCollectSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q X => sparseCollectImplSpec (hp, false, ()) m Q X

/-- Small-footprint `2`-array (`collectDenseArrs`) specification of `kissat_dense_collect(h)`:
compacts non-garbage clauses (`sz ≥ 2` / `sz ≥ 3`) to the front of `arena`, clears `PH_SHRK`,
resets `last_learned` to `0xFFFFFFFF`, resets `arena_garbage := 0`, and preserves `ArenaClausesInv`,
`ArenaVarsNodup`, and `LastLearnedWf`. -/
@[expose] def denseCollectSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.arena_cap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.arena_len.toNat ≤ h.arena_cap.toNat ∧
      ArrLensOk h collectDenseArrs vs ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      (Eq (h.At hp) ⋆ ArrSet h collectDenseArrs vs ⋆ R) m ∧
      ∀ (alen' fred' ni' nr' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
          fred').set_num_irred ni').set_num_redundant nr'
        let vs' := (vs.set .arena ar').set .last_learned ll'
        alen'.toNat ≤ h.arena_cap.toNat →
        ArrLensOk h' collectDenseArrs vs' →
        ArenaClausesInv F_cur h.cur_vars.toNat alen'.toNat ar' →
        ArenaVarsNodup alen'.toNat ar' →
        LastLearnedWf alen'.toNat ar' ll' →
        FirstReducibleOk alen'.toNat fred' ar' →
        (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
          Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen'.toNat) ar') →
        (∀ r ∈ arenaClauseRefs ar' alen'.toNat,
          arenaClauseGarb ar' r = false ∧
          (arenaHdr ar' r &&& 0x00800000#32) = 0#32) →
        (Eq (h'.At hp) ⋆ ArrSet h' collectDenseArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `21`-function specification table for `Src.Collect.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_collect_lit_rank", [i64, i64, i32], [i64], collectLitRankSpec, true⟩
  , ⟨"kissat_flush_binary_watches_range", [i64, i64], [], flushBinaryWatchesRangeSpec, true⟩
  , ⟨"kissat_rewatch_clauses_range", [i64, i64, i64], [.bool], rewatchClausesRangeSpec, true⟩
  , ⟨"kissat_rewatch_arena_impl", [i64, i64], [.bool], rewatchArenaImplSpec, true⟩
  , ⟨"kissat_watch_large_clauses", [i64], [], watchLargeClausesSpec, true⟩
  , ⟨"kissat_flush_large_connected", [i64], [], flushLargeConnectedSpec, true⟩
  , ⟨"kissat_flush_large_watches_dedup", [i64], [], flushLargeWatchesDedupSpec, true⟩
  , ⟨"kissat_flush_elim_large_clauses", [i64], [], flushElimLargeClausesSpec, true⟩
  , ⟨"kissat_flush_binary_watches_impl", [i64], [], flushBinaryWatchesImplSpec, true⟩
  , ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩
  , ⟨"kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64],
      sparseSweepClauseSpec, true⟩
  , ⟨"kissat_rewatch_arena", [i64, i64], [.bool], rewatchArenaSpec, true⟩
  , ⟨"kissat_move_redundant_pass2", [i64, i64, i64, i64, i64], [], movePass2Spec, true⟩
  , ⟨"kissat_move_redundant_buffered", [i64, i64, i64, i64], [], moveBufSpec, true⟩
  , ⟨"kissat_move_redundant_clauses_to_end", [i64, i64, i64], [], moveEndSpec, true⟩
  , ⟨"kissat_sparse_collect_impl", [i64, .bool], [i64], sparseCollectImplSpec, true⟩
  , ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [], markReasonsSpec, true⟩
  , ⟨"kissat_sparse_collect_reduce", [i64, .bool], [i64], sparseCollectReduceSpec, true⟩
  , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩
  , ⟨"kissat_dense_collect", [i64], [], denseCollectSpec, true⟩
  , ⟨"kissat_mark_reason_clauses", [i64, .bool], [], markReasonsSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Collect
