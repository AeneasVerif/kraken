/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Forward.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Canonical Upward-Only Specification Module for `Walk` (`Spec.Walk`)

Coalesced specification module defining `Walk` contracts and `specs` matching `Src.Walk.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Arena

/-! ## 1. Exact Transitive `ArrSet` Footprints (`Spec.ArrSet`) -/

/-- Exact `1`-array footprint of `kissat_walk_fit_cbval`. -/
@[expose] def walkFitCbvalArrs : List ArrayFieldTag :=
  [.scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_init_values`. -/
@[expose] def walkInitValsArrs : List ArrayFieldTag :=
  [.values, .flags, .phases, .phases_target, .walk_vals, .walk_best, .tarjan_reach]

/-- Exact `5`-array footprint of `kissat_walk_collect_clauses`. -/
@[expose] def walkCollectArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .watch_stk, .arena, .scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_connect_occurrences`. -/
@[expose] def walkConnectArrs : List ArrayFieldTag :=
  [.values, .arena, .walk_vals, .wsort, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `3`-array read-only footprint of `kissat_walk_break_value`. -/
@[expose] def walkBreakArrs : List ArrayFieldTag :=
  [.tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `7`-array footprint of `kissat_walk_pick_literal`. -/
@[expose] def walkPickArrs : List ArrayFieldTag :=
  [.values, .arena, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `4`-array footprint of `kissat_walk_flip_literal`. -/
@[expose] def walkFlipArrs : List ArrayFieldTag :=
  [.walk_vals, .tarjan_mark, .tarjan_reach, .scratch_buf]

/-- Exact `5`-array footprint of `kissat_walk_save_minimum`. -/
@[expose] def walkSaveMinArrs : List ArrayFieldTag :=
  [.values, .flags, .phases, .walk_best, .wsort]

/-- Exact `8`-array transitive footprint of `kissat_walk_enter_dense`. -/
@[expose] def walkEnterDenseArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .level, .watch_vec, .watch_stk, .wsort, .scratch_buf, .flags]

/-- Exact `28`-array transitive footprint of `kissat_walk_run`. -/
@[expose] def walkRunArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .flags, .level, .reason, .trail, .trail_pos,
   .watch_vec, .arena, .watch_stk, .walk_vals, .phases, .phases_target, .walk_best,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .work_stk2,
   .tarjan_mark, .tarjan_reach, .score, .glue_used, .delayed, .scratch_buf]

/-- Exact `23`-array transitive footprint of `kissat_warmup`. -/
@[expose] def walkWarmupArrs : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail, .frame_dec,
   .watch_vec, .arena, .watch_stk, .phases, .phases_target, .phases_best,
   .heap, .pos, .score, .q_prev, .q_next, .q_stamp, .glue_used, .wsort, .delayed]

/-- Exact `31`-array transitive footprint of `kissat_walk` and `kissat_rephase`. -/
@[expose] def walkArrs : List ArrayFieldTag :=
  walkWarmupArrs ++
    [.lit_mark, .walk_vals, .walk_best, .work_stk1, .work_stk2,
     .tarjan_mark, .tarjan_reach, .scratch_buf]

/-! ## 2. Walk Exponential-Table Invariant, Scratch Prefix & Bounds -/

/-- Table-length invariant established by `kissat_walk_fit_cbval` (`tbl[1080] ≤ 1080`) and
required by `kissat_walk_pick_literal` so `tbl[b]` stays strictly inside `scratch_buf[0 ..< 2160)`.
-/
@[expose] def WalkTblExpsOk (scr : List (BitVec 32)) : Prop :=
  (((scr[2160]?.getD 0#32).setWidth 64) |||
    (((scr[2161]?.getD 0#32).setWidth 64) <<< 32)).toNat ≤ 1080

/-- Preservation of the `u64` exponential-table prefix `scratch_buf[0 ..< 2200)`. -/
@[expose] def WalkScrPrefixPres (scr scr' : List (BitVec 32)) : Prop :=
  ∀ j < 2200, scr'[j]? = scr[j]?

/-- Shared header bounds across `Walk` (`DenseHdrBounds` + `scratch_cap < dimacsBound`). -/
structure WalkHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound

/-! ## 3. Exact Option D `FullHdr` Updaters -/

/-- Exact `FullHdr` update performed by `kissat_walk_enter_dense` (`4` mutable fields). -/
@[expose] noncomputable def walkEnterDenseHdr (h : FullHdr)
    (wlen' wu' nb' oom' : BitVec 64) : FullHdr :=
  (((h.set_wlen wlen').set_wusable wu').set_num_binary nb').set_oom oom'

/-- Exact `FullHdr` update performed by `kissat_walk_run` (`23` mutable fields). -/
@[expose] noncomputable def walkRunHdr (h : FullHdr)
    (unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st' qsi' qss' qf' ql' hl'
      nb' ag' ni' inc' wcnt' : BitVec 64) : FullHdr :=
  let h1 := propSearchHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
    qsi' qss' qf' ql' hl'
  ((((h1.set_num_binary nb').set_arena_garbage ag').set_num_irred ni').set_inconsistent
    inc').set_walk_cnt_stat wcnt'

/-- Exact `FullHdr` update performed by `kissat_warmup` (`15` mutable fields; `cur_level` and
`probing` / `search_ticks` return restored to their entry values). -/
@[expose] noncomputable def warmupHdr (h : FullHdr)
    (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom' fuel' : BitVec 64) :
    FullHdr :=
  ((((((((((((((h.set_unassigned unass').set_trail_end te').set_propagated prop').set_unflushed
    unfl').set_wlen wlen').set_wusable wu').set_heap_len hl').set_q_search_idx
    qsi').set_q_search_stamp qss').set_q_first qf').set_q_last ql').set_target_assigned
    ta').set_best_assigned ba').set_oom oom').set_fuel fuel'

/-- Exact `FullHdr` update performed by `kissat_walk` (`25` mutable fields). -/
@[expose] noncomputable def walkHdr (h : FullHdr)
    (unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
      ctype' cref' c0' c1' st' ag' ni' inc' wcnt' : BitVec 64) : FullHdr :=
  let h1 := warmupHdr h unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
  let h2 := propSearchHdr h1 unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
    qsi' qss' qf' ql' hl'
  ((((h2.set_num_binary nb').set_arena_garbage ag').set_num_irred ni').set_inconsistent
    inc').set_walk_cnt_stat wcnt'

/-- Exact `FullHdr` update performed by `kissat_rephase` (`29` mutable fields). -/
@[expose] noncomputable def rephaseHdr (h : FullHdr)
    (unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
      ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim' : BitVec 64) : FullHdr :=
  ((((walkHdr h unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
    ctype' cref' c0' c1' st' ag' ni' inc' wcnt').set_cur_level cl').set_conflicts cfl').set_rephased
    rep').set_rephase_limit rlim'

/-- Walk clause-collection weakens `ArenaPermEq` slightly: previously-active
    level-0-satisfied irredundant clauses may also be marked `PH_GARB`, while
    all clause refs, sizes, literal permutations, and existing `PH_GARB` flags
    are preserved. -/
@[expose] def ArenaRefsGarbPerm (alen : Nat) (ar ar' : List (BitVec 32)) : Prop :=
  arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
  ∀ r ∈ arenaClauseRefs ar alen,
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
    (arenaClauseGarb ar r = true → arenaClauseGarb ar' r = true) ∧
    (arenaClauseLits ar' r).Perm (arenaClauseLits ar r)

/-- Small-footprint `7`-array specification of `kissat_walk_enter_dense(h)`: flushes large-clause
watches, extracts active/unassigned binary clauses into `scratch_buf`, and rebuilds binary-only
watch lists (`BinOnlyWatchesInv`) while preserving `values`, `level`, `LitMarksClear`, and
`WalkHdrBounds`. -/
@[expose] def walkEnterDenseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkEnterDenseArrs vs ∧
      h.dense_mode = 0#64 ∧
      ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode vs.arena vs.watch_vec vs.watch_stk ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m ∧
      ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
        WalkHdrBounds h' →
        ArrLensOk h' walkEnterDenseArrs vs' →
        (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
        vs'.values = vs.values →
        vs'.level = vs.level →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
        (Eq (h'.At hp) ⋆ ArrSet h' walkEnterDenseArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `1`-array specification of `kissat_walk_fit_cbval(h, ncl, tot_lits)`:
populates `tbl[0..1082]` inside `scratch_buf`, preserves `h` and `scr.length`, and establishes
`WalkTblExpsOk scr'` whenever `r ≠ 0#64`. -/
@[expose] def walkFitCbvalSpec : Spec [i64, i64, i64] [i64] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h walkFitCbvalArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkFitCbvalArrs vs ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        scr'.length = vs.scratch_buf.length →
        (r ≠ 0#64 → WalkTblExpsOk scr') →
        (Eq (h.At hp) ⋆ ArrSet h walkFitCbvalArrs (vs.set .scratch_buf scr') ⋆ R) m' →
        Q (r, ()) m'

/-- Read-only `0`-array (`+ M6HdrExt`) specification of `kissat_walk_effort(h, max_flips)`. -/
@[expose] def walkEffortSpec : Spec [i64, i64] [i64] :=
  fun (hp, _, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m ∧
      ∀ (r : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
        M6Geom hp ext' → M6ExtW2aRel ext ext' →
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `7`-array specification of `kissat_walk_init_values(h)`: initializes
`walk_vals`, `walk_best`, and `tarjan_reach` while preserving `h` and all array lengths. -/
@[expose] def walkInitValuesSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h walkInitValsArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkInitValsArrs vs ⋆ R) m ∧
      ∀ (wvals' wbest' : List (BitVec 8)) (trc' : List (BitVec 32)) (m' : Mem 64),
        wvals'.length = vs.walk_vals.length →
        wbest'.length = vs.walk_best.length →
        trc'.length = vs.tarjan_reach.length →
        let vs' := ((vs.set .walk_vals wvals').set .walk_best wbest').set .tarjan_reach trc'
        (Eq (h.At hp) ⋆ ArrSet h walkInitValsArrs vs' ⋆ R) m' →
        Q () m'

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

/-- Small-footprint `7`-array specification of `kissat_walk_connect_occurrences(h, ncl)`:
populates `sat`, `upos`, `unsat`, and occurrence lists inside `scratch_buf[2200 ..)` while
preserving `scratch_buf[0 ..< 2200)` (`WalkScrPrefixPres`) and returning `r.toNat ≤ ncl.toNat`. -/
@[expose] def walkConnectOccsSpec : Spec [i64, i64] [i64] :=
  fun (hp, ncl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkConnectArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs ⋆ R) m ∧
      ∀ (ws' tmk' trc' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        ws'.length = vs.wsort.length →
        tmk'.length = vs.tarjan_mark.length →
        trc'.length = vs.tarjan_reach.length →
        scr'.length = vs.scratch_buf.length →
        WalkScrPrefixPres vs.scratch_buf scr' →
        r.toNat ≤ ncl.toNat →
        let vs' := (((vs.set .wsort ws').set .tarjan_mark tmk').set .tarjan_reach trc').set
          .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkConnectArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Read-only `3`-array specification of `kissat_walk_break_value(h, not_lit, ncl)`. -/
@[expose] def walkBreakValueSpec : Spec [i64, i32, i64] [i32] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.scratch_cap.toNat < dimacsBound ∧
      ArrLensOk h walkBreakArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkBreakArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ ArrSet h walkBreakArrs vs ⋆ R) m' → Q (r, ()) m'

/-- Small-footprint `7`-array specification of `kissat_walk_pick_literal(h, cl_id, ncl)`:
requires and preserves `WalkTblExpsOk` while selecting a literal for WalkSAT flip. -/
@[expose] def walkPickLiteralSpec : Spec [i64, i32, i64] [i64] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkPickArrs vs ∧
      WalkTblExpsOk vs.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h walkPickArrs vs ⋆ R) m ∧
      ∀ (wk1' wk2' scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        wk1'.length = vs.work_stk1.length →
        wk2'.length = vs.work_stk2.length →
        scr'.length = vs.scratch_buf.length →
        WalkTblExpsOk scr' →
        let vs' := ((vs.set .work_stk1 wk1').set .work_stk2 wk2').set .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkPickArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `4`-array specification of `kissat_walk_flip_literal(h, flip_lit, ncl, ulen)`:
flips `flip_lit` in `walk_vals`, updates `sat`/`upos`/`unsat` inside `scratch_buf[2200 ..)`,
preserves `scratch_buf[0 ..< 2200)` (`WalkScrPrefixPres`), and bounds `(r &&& 0xFFFFFFFF#64) ≤ ncl`.
-/
@[expose] def walkFlipLiteralSpec : Spec [i64, i32, i64, i64] [i64] :=
  fun (hp, _, ncl, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WalkHdrBounds h ∧
      ArrLensOk h walkFlipArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs ⋆ R) m ∧
      ∀ (wvals' : List (BitVec 8)) (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
        wvals'.length = vs.walk_vals.length →
        scr'.length = vs.scratch_buf.length →
        WalkScrPrefixPres vs.scratch_buf scr' →
        (r &&& 0xFFFFFFFF#64).toNat ≤ ncl.toNat →
        let vs' := (vs.set .walk_vals wvals').set .scratch_buf scr'
        (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint `5`-array specification of `kissat_walk_save_minimum(h, best_pos, trail_ok)`:
updates `walk_best` and `phases` while preserving `h` and all array lengths. -/
@[expose] def walkSaveMinSpec : Spec [i64, i64, .bool] [] :=
  fun (hp, _, _, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h walkSaveMinArrs vs ∧
      (Eq (h.At hp) ⋆ ArrSet h walkSaveMinArrs vs ⋆ R) m ∧
      ∀ (ph' wbest' : List (BitVec 8)) (m' : Mem 64),
        ph'.length = vs.phases.length →
        wbest'.length = vs.walk_best.length →
        let vs' := (vs.set .phases ph').set .walk_best wbest'
        (Eq (h.At hp) ⋆ ArrSet h walkSaveMinArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `28`-array (`+ M6HdrExt`) specification of `kissat_walk_run(h)`: performs
`kissat_walk_enter_dense`, ProbSAT local search, large-clause watch reconnection, and root/current
`kissat_search_propagate` while preserving `CoreWitnessInv`, `DenseWatchLargeOk`,
`LitMarksClear`, `ArenaVarsNodup`, `ArenaPermEq`, `glue_used[23]`, and `WalkHdrBounds`. -/
@[expose] def walkRunSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkRunArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkRunArrs vs ⋆ R) m ∧
      ∀ (unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st' qsi' qss' qf'
          ql' hl' nb' ag' ni' inc' wcnt' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkRunHdr h unass' unfl' wlen' wu' fuel' ctype' cref' c0' c1' oom' te' prop' st'
          qsi' qss' qf' ql' hl' nb' ag' ni' inc' wcnt'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkRunArrs vs' →
        (∀ a, a ∉ walkRunArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkRunArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `21`-array (`+ M6HdrExt`) specification of `kissat_warmup(h)`: runs
probing-mode decision + conflict-ignoring propagation up to `cur_vars` steps, backtracks to
level `0`, and restores `probing` and `search_ticks` while preserving `CoreWitnessInv`,
`ArenaVarsNodup`, `ArenaPermEq`, and `cur_level`. -/
@[expose] def warmupSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkWarmupArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkWarmupArrs vs ⋆ R) m ∧
      ∀ (unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba' oom' fuel' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := warmupHdr h unass' te' prop' unfl' wlen' wu' hl' qsi' qss' qf' ql' ta' ba'
          oom' fuel'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkWarmupArrs vs' →
        (∀ a, a ∉ walkWarmupArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs.frame_dec) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkWarmupArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `31`-array (`+ M6HdrExt`) specification of `kissat_walk(h)`: composes
`kissat_warmup` followed by `kissat_walk_run` while preserving `CoreWitnessInv`, `LitMarksClear`,
`ArenaVarsNodup`, `ArenaPermEq`, `glue_used[23]`, `cur_vars`, `cur_level`, and `probing`. -/
@[expose] def walkSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      h.cur_level = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkArrs vs ⋆ R) m ∧
      ∀ (unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
          ctype' cref' c0' c1' st' ag' ni' inc' wcnt' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := walkHdr h unass' te' prop' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba'
          oom' fuel' ctype' cref' c0' c1' st' ag' ni' inc' wcnt'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkArrs vs' →
        (∀ a, a ∉ walkArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs.frame_dec) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkArrs vs' ⋆ R) m' →
        Q () m'

/-- Small-footprint `31`-array (`+ M6HdrExt`) specification of `kissat_rephase(h)`:
backtracks to level `0` when `stable ≠ 0`, cycles through best/walk/inverted/original rephasing,
copies `phases` into `phases_target`, and updates `rephase_limit` while preserving
`CoreWitnessInv`, `LitMarksClear`, `ArenaVarsNodup`, `ArenaPermEq`, and `glue_used[23]`. -/
@[expose] def rephaseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      WalkHdrBounds h ∧
      h.delayed_cap.toNat < dimacsBound ∧
      ArrLensOk h walkArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧
      DenseWatchLargeOk h vs ∧
      LitMarksClear h.max_vars.toNat vs.lit_mark ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h walkArrs vs ⋆ R) m ∧
      ∀ (unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql' ta' ba' oom' fuel'
          ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim' : BitVec 64)
        (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        let h' := rephaseHdr h unass' te' prop' cl' unfl' wlen' wu' nb' hl' qsi' qss' qf' ql'
          ta' ba' oom' fuel' ctype' cref' c0' c1' st' ag' ni' cfl' inc' wcnt' rep' rlim'
        M6Geom hp ext' →
        WalkHdrBounds h' →
        ArrLensOk h' walkArrs vs' →
        (∀ a, a ∉ walkArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchLargeOk h' vs' →
        LitMarksClear h'.max_vars.toNat vs'.lit_mark →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaRefsGarbPerm h.arena_len.toNat vs.arena vs'.arena →
        (h.stable ≠ 0#64 → cl' = 0#64) →
        cl'.toNat ≤ h.cur_level.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h'.cur_level ≠ 0#64 → vs'.frame_dec = vs.frame_dec) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' walkArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `14`-function specification table for `Src.Walk.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_walk_enter_dense",         [i64],                [],      walkEnterDenseSpec,    true⟩
  , ⟨"kissat_walk_fit_cbval",           [i64, i64, i64],      [i64],   walkFitCbvalSpec,      true⟩
  , ⟨"kissat_walk_effort",              [i64, i64],           [i64],   walkEffortSpec,        true⟩
  , ⟨"kissat_walk_init_values",         [i64],                [],      walkInitValuesSpec,    true⟩
  , ⟨"kissat_walk_collect_clauses",     [i64],                [i64],   walkCollectClausesSpec,true⟩
  , ⟨"kissat_walk_connect_occurrences", [i64, i64],           [i64],   walkConnectOccsSpec,   true⟩
  , ⟨"kissat_walk_break_value",         [i64, i32, i64],      [i32],   walkBreakValueSpec,    true⟩
  , ⟨"kissat_walk_pick_literal",        [i64, i32, i64],      [i64],   walkPickLiteralSpec,   true⟩
  , ⟨"kissat_walk_flip_literal",        [i64, i32, i64, i64], [i64],   walkFlipLiteralSpec,   true⟩
  , ⟨"kissat_walk_save_minimum",        [i64, i64, .bool],    [],      walkSaveMinSpec,       true⟩
  , ⟨"kissat_walk_run",                 [i64],                [],      walkRunSpec,           true⟩
  , ⟨"kissat_warmup",                   [i64],                [],      warmupSpec,            true⟩
  , ⟨"kissat_walk",                     [i64],                [],      walkSpec,              true⟩
  , ⟨"kissat_rephase",                  [i64],                [],      rephaseSpec,          true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Walk
