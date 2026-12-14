/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Forward` (`Spec.Forward`)

Coalesced specification module defining `Forward` contracts and `specs` matching
`Src.Forward.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Forward

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint `ArrSet` (`17` arrays) specification of
`kissat_remove_duplicated_binaries(h)`: deduplicates binary watches in dense mode, returning
`false` only on level-0 unsatisfiability (`F0.Unsat`), while framing `arena`, `mark`,
`last_learned`, and `tarjan_mark`. -/
@[expose] def removeDuplicatedBinariesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h dedupBinsArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h dedupBinsArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → h'.wlen = h.wlen → vs'.arena = vs.arena →
        DenseHdrBounds h' → ArrLensOk h' dedupBinsArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        (ok = false → F0.Unsat) →
        (Eq (h'.At hp) ⋆ ArrSet h' dedupBinsArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `3`-array specification of `kissat_forward_flush_large(h)`: flushes all
large-clause watch entries in both sparse and dense modes while keeping binary watches intact,
modifying only `wlen`, `wusable`, and `(watch_vec, watch_stk, wsort)`. -/
@[expose] def forwardFlushLargeSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      FlushLargeOk h wvec wstk wsort ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (wlen' wusable' : BitVec 64) (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wusable'
        FlushLargeOk h' wvec' wstk' wsort' →
        WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat,
          Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
        (∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
          ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array specification of `kissat_forward_reconnect_irredundant(h)`: flushes
large occurrences, marks satisfied irredundant large clauses `PH_GARB`, and reconnects surviving
irredundant large clauses into dense watch lists, modifying only `oom`, `wlen`, `wusable`,
`arena_garbage`, and `(arena, watch_vec, watch_stk, wsort)` (`values` read-only). -/
@[expose] def forwardReconnectIrredundantSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      ReconnectIrredOk h vals fl ar wvec wstk wsort ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ (oom' wlen' wusable' ag' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (((((h.set_oom oom').set_wlen wlen').set_wusable wusable').set_arena_garbage
          ag').set_num_irred ni').set_num_redundant nr'
        ReconnectIrredOk h' vals fl' ar' wvec' wstk' wsort' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_vec wvec' ⋆
          array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

/-- Small-footprint `7`-array specification of `kissat_forward_scan_literal`: scans dense watch
occurrences of `scan_lit` against the marked candidate clause `cref` using the `O(1)` `work_stk2`
`occ_cnt` cache, eagerly marking satisfied non-`cref` clauses `PH_GARB`, compacting `watch_stk`
in-place, and charging `ant_sz`, modifying only `arena_garbage`, `wusable`, `ant_sz`, and
`(flags, arena, watch_vec, watch_stk, work_stk2)` (`values` and `lit_mark` read-only). -/
@[expose] def forwardScanLiteralSpec : Spec [i64, i32, i32, i32, .bool] [i32] :=
  fun (hp, cref, sz, scan_lit, check_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
      (fl ar wvec wstk occ : List (BitVec 32)) (R : Mem 64 → Prop),
      ScanLitOk h vals lm fl ar wvec wstk occ ∧
      Level0ValsSound F_cur h.cur_vars.toNat vals ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar cref.toNat = false ∧
      sz.toNat = arenaClauseSize ar cref.toNat ∧
      scan_lit.toNat < 2 * h.cur_vars.toNat ∧
      (check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar cref.toNat) ∧
      (∀ x < 2 * h.cur_vars.toNat,
        lm[x]?.getD 0#8 ≠ 0#8 → x ∈ arenaClauseLits ar cref.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.work_stk2 occ ⋆ R) m ∧
      ∀ (r : BitVec 32) (ag' wusable' ant_sz' ni' nr' : BitVec 64)
        (fl' ar' wvec' wstk' occ' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((((h.set_arena_garbage ag').set_wusable wusable').set_ant_sz
          ant_sz').set_num_irred ni').set_num_redundant nr'
        ScanLitOk h' vals lm fl' ar' wvec' wstk' occ' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec' wstk' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        arenaHdr ar' cref.toNat = arenaHdr ar cref.toNat →
        arenaClauseGarb ar' cref.toNat = false →
        arenaClauseSize ar' cref.toNat = arenaClauseSize ar cref.toNat →
        arenaClauseLits ar' cref.toNat = arenaClauseLits ar cref.toNat →
        (r = 0xFFFFFFFF#32 ∨ r = 0xFFFFFFFE#32 ∨
          (r.toNat ∈ arenaClauseLits ar cref.toNat ∧
            lm[r.toNat]?.getD 0#8 ≠ 0#8 ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((arenaClauseLits ar cref.toNat).filter (· != r.toNat))))) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
          array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.work_stk2 occ' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `ArrSet` (`20` arrays) specification of `kissat_forward_check_clause(h, cref)`:
tests candidate clause `cref` for forward subsumption or self-subsuming resolution strengthening
in dense mode, returning `false` only on `F0.Unsat`, while framing `red_refs`, `tarjan_mark`,
`last_learned`, `mark`, and `scratch_buf`. -/
@[expose] def forwardCheckClauseSpec : Spec [i64, i32] [.bool] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h checkClauseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h checkClauseArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' checkClauseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (ok = false → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' checkClauseArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint `6`-array specification of `kissat_forward_connect_subsumer(h, cref)`:
connects surviving candidate clause `cref` on its least-occurring active subsumption literal in
dense watches using `O(1)` `work_stk2` occurrence counts, modifying only `oom`, `wlen`, `wusable`,
and `(watch_vec, watch_stk, wsort, work_stk2)` (`flags` and `arena` read-only). -/
@[expose] def forwardConnectSubsumerSpec : Spec [i64, i32] [] :=
  fun (hp, cref, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (fl ar wvec wstk wsort occ : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConnectSubsumerOk h fl ar wvec wstk wsort occ ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
      cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 occ ⋆ R) m ∧
      ∀ (oom' wlen' wusable' : BitVec 64) (wvec' wstk' wsort' occ' : List (BitVec 32))
        (m' : Mem 64),
        let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
        ConnectSubsumerOk h' fl ar wvec' wstk' wsort' occ' →
        DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
          array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 occ' ⋆ R) m' →
        Q () m'

/-- Small-footprint `5`-array specification of `kissat_forward_collect_and_sort(h)`: sweeps
satisfied irredundant large clauses, collects candidate clause refs into `red_refs[0 ..< ncand)`
(`ncand ≤ red_cap / 2`), and bucket-sorts ascending by length, modifying only `arena_garbage` and
`(arena, red_refs, scratch_buf)` (`values` and `flags` read-only). -/
@[expose] def forwardCollectAndSortSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vals : List (BitVec 8))
      (fl ar rr scr : List (BitVec 32)) (R : Mem 64 → Prop),
      CollectSortOk h vals fl ar rr scr ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      ArenaVarsNodup h.arena_len.toNat ar ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
        array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ncand ag' ni' nr' : BitVec 64) (fl' ar' rr' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := ((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr'
        CollectSortOk h' vals fl' ar' rr' scr' →
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
        ArenaVarsNodup h.arena_len.toNat ar' →
        arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar h.arena_len.toNat →
        Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
        ncand.toNat ≤ h.red_cap.toNat / 2 →
        (∀ i < ncand.toNat,
          (rr'[i]?.getD 0#32).toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) →
        (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl' ⋆
          array (t := i32) h.arena ar' ⋆ array (t := i32) h.red_refs rr' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ncand, ()) m'

/-- Small-footprint `ArrSet` (`22` arrays) specification of
`kissat_forward_subsume_during_elimination(h, budget)`: bounded level-0 dense forward subsumption
and self-subsuming resolution pass returning `20#64` only on `F0.Unsat`, while framing
`tarjan_mark`, `last_learned`, `mark`, and all other non-`Forward` arrays. -/
@[expose] def forwardSubsumeDuringEliminationSpec : Spec [i64, i64] [i64] :=
  fun (hp, _budget, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ForwardCapBounds h ∧ ArrLensOk h forwardSubArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.cur_level = 0#64 ∧ h.dense_mode ≠ 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        ForwardDenseFrame h h' → DenseHdrBounds h' →
        ArrLensOk h' forwardSubArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        arenaClauseRefs vs'.arena h'.arena_len.toNat =
          arenaClauseRefs vs.arena h.arena_len.toNat →
        (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
        (r = 20#64 → F0.Unsat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `SpecEntry` table matching `Src.Forward.fns` 1-to-1 (`8` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_remove_duplicated_binaries", [i64], [.bool], removeDuplicatedBinariesSpec, true⟩
  , ⟨"kissat_forward_flush_large", [i64], [], forwardFlushLargeSpec, true⟩
  , ⟨"kissat_forward_reconnect_irredundant", [i64], [], forwardReconnectIrredundantSpec, true⟩
  , ⟨"kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32],
      forwardScanLiteralSpec, true⟩
  , ⟨"kissat_forward_check_clause", [i64, i32], [.bool], forwardCheckClauseSpec, true⟩
  , ⟨"kissat_forward_connect_subsumer", [i64, i32], [], forwardConnectSubsumerSpec, true⟩
  , ⟨"kissat_forward_collect_and_sort", [i64], [i64], forwardCollectAndSortSpec, true⟩
  , ⟨"kissat_forward_subsume_during_elimination", [i64, i64], [i64],
      forwardSubsumeDuringEliminationSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Forward
