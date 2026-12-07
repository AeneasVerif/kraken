/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lib.ArrContract
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_elim_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_dense_collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrContractLemmas

/-!
# Widened `ArrContract` Definitions for `Kissat.Spec.Collect` (`Proofs.Collect.Contracts`)

Provides `ArrContract` representations, canonical `toSpec.Le` bridges, and widened
`onFootprint` theorems for all `17` `FullHdr`-only collection & rewatching specs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect

/-! ## 1. Footprint Witnesses & Raw-`array` / `ArrSet` Bridges -/

/-- Exact `5`-array footprint of `kissat_mark_reason_clauses*`. -/
@[expose] public def collectMarkReasonsArrs : List ArrayFieldTag :=
  [.trail, .level, .reason, .frame_trail, .arena]

public theorem collectFlushArrs_nodup : collectFlushArrs.Nodup := by decide
public theorem watchPushArrs_nodup : watchPushArrs.Nodup := by decide
public theorem collectFlushLargeDedupArrs_nodup :
    collectFlushLargeDedupArrs.Nodup := by decide
public theorem collectFlushElimArrs_nodup : collectFlushElimArrs.Nodup := by decide
public theorem collectRewatchArrs_nodup : collectRewatchArrs.Nodup := by decide
public theorem collectDenseArrs_nodup : collectDenseArrs.Nodup := by decide
public theorem collectMoveEndArrs_nodup : collectMoveEndArrs.Nodup := by decide
public theorem collectMarkReasonsArrs_nodup :
    collectMarkReasonsArrs.Nodup := by decide
public theorem collectSweepClauseArrs_nodup :
    collectSweepClauseArrs.Nodup := by decide
public theorem sparseCollectArrs_nodup : sparseCollectArrs.Nodup := by decide

private theorem collectRewatchArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h collectRewatchArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [collectRewatchArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem collectMarkReasonsArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h collectMarkReasonsArrs vs =
      (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.reason vs.reason ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.arena vs.arena) := by
  simp only [collectMarkReasonsArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp,
    sep_assoc]

private theorem collectMoveEndArrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h collectMoveEndArrs vs =
      (array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.reason vs.reason) := by
  simp only [collectMoveEndArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

/-! ## 2. Watch-Flushing & Rewatch Contracts -/

/-- Canonical `ArrContract` for `kissat_flush_binary_watches_range(h, keep_before)` (`5` arrays). -/
@[expose] public def flushBinaryWatchesRangeC :
    ArrContract [i64, i64] [] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, _, ()) => hp
  arrs := collectFlushArrs
  pre  := fun (_, keep_before, ()) (F_cur, alen, ar) h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h collectFlushArrs vs ∧
    (0 < keep_before.toNat → h.dense_mode = 0#64) ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
      vs.watch_vec vs.watch_stk ∧
    (0 < keep_before.toNat → ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs.watch_stk
          (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
  post := fun (_, keep_before, ()) (F_cur, alen, ar) h vs _ h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level ∧
    (∃ wlen' wu' nb', h' = collectFlushHdr h wlen' wu' nb') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' collectFlushArrs vs' ∧
    WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar
      vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat,
      WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar vs'.watch_stk l
        (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)) ∧
    (h'.dense_mode = 0#64 → ∀ l < 2 * h'.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar h'.oom h'.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l)))

public theorem flushBinaryWatchesRangeC_le :
    flushBinaryWatchesRangeC.toSpec.Le flushBinaryWatchesRangeSpec := by
  rintro ⟨hp, keep_before, ⟨⟩⟩ m Q X
    ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hwb, hlen, hdm, hmw, hlg⟩, hm, _, hPost⟩
  dsimp [flushBinaryWatchesRangeC] at hm hPost
  refine ⟨h, F_cur, alen, ar, vs, R, hwb, hlen, hdm, hmw, hlg, hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hwb' hlen' hsl' hmw' hlt' hlg' hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m'
    ⟨hcfg, rfl, rfl, ⟨wlen', wu', nb', rfl⟩, hwb', hlen', hsl', hmw', hlt', hlg'⟩ hm'

public theorem flushBinaryWatchesRangeC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectFlushArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushBinaryWatchesRangeC.onFootprint big F W).Le flushBinaryWatchesRangeSpec := by
  arr_widen flushBinaryWatchesRangeC using flushBinaryWatchesRangeC_le

/-- Canonical `ArrContract` for `kissat_flush_binary_watches_impl(h)` (`5` arrays). -/
@[expose] public def flushBinaryWatchesImplC :
    ArrContract [i64] [] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, ()) => hp
  arrs := collectFlushArrs
  pre  := fun _ (F_cur, alen, ar) h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h collectFlushArrs vs ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
      vs.watch_vec vs.watch_stk
  post := fun _ (F_cur, _, _) h vs _ h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level ∧
    (∃ wlen' wu' nb', h' = collectFlushHdr h wlen' wu' nb') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' collectFlushArrs vs' ∧
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk

public theorem flushBinaryWatchesImplC_le :
    flushBinaryWatchesImplC.toSpec.Le flushBinaryWatchesImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hwb, hlen, hmw⟩, hm, _, hPost⟩
  dsimp [flushBinaryWatchesImplC] at hm hPost
  refine ⟨h, F_cur, alen, ar, vs, R, hwb, hlen, hmw, hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hwb' hlen' hbin hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m' ⟨hcfg, rfl, rfl, ⟨wlen', wu', nb', rfl⟩, hwb', hlen', hbin⟩ hm'

public theorem flushBinaryWatchesImplC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectFlushArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushBinaryWatchesImplC.onFootprint big F W).Le flushBinaryWatchesImplSpec := by
  arr_widen flushBinaryWatchesImplC using flushBinaryWatchesImplC_le

/-- Canonical `ArrContract` for `kissat_flush_binary_watches(h)` (`5` arrays). -/
public abbrev flushBinaryWatchesC :
    ArrContract [i64] [] (List (List Nat) × Nat × List (BitVec 32)) :=
  flushBinaryWatchesImplC

public theorem flushBinaryWatchesC_le :
    flushBinaryWatchesC.toSpec.Le flushBinaryWatchesSpec :=
  flushBinaryWatchesImplC_le

public theorem flushBinaryWatchesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectFlushArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushBinaryWatchesC.onFootprint big F W).Le flushBinaryWatchesSpec :=
  flushBinaryWatchesImplC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_flush_large_connected(h)` (`3` arrays). -/
@[expose] public def flushLargeConnectedC :
    ArrContract [i64] [] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, ()) => hp
  arrs := watchPushArrs
  pre  := fun _ (F_cur, alen, ar) h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h watchPushArrs vs ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
      vs.watch_vec vs.watch_stk
  post := fun _ (F_cur, _, _) h _ _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu', h' = (h.set_wlen wlen').set_wusable wu') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' watchPushArrs vs' ∧
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk

public theorem flushLargeConnectedC_le :
    flushLargeConnectedC.toSpec.Le flushLargeConnectedSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hwb, hlen, hmw⟩, hm, _, hPost⟩
  dsimp [flushLargeConnectedC] at hm hPost
  refine ⟨h, F_cur, alen, ar, vs, R, hwb, hlen, hmw, hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' m' h' vs' hwb' hlen' hbin hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m' ⟨hcfg, ⟨wlen', wu', rfl⟩, hwb', hlen', hbin⟩ hm'

public theorem flushLargeConnectedC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : watchPushArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushLargeConnectedC.onFootprint big F W).Le flushLargeConnectedSpec := by
  arr_widen flushLargeConnectedC using flushLargeConnectedC_le

/-- Canonical `ArrContract` for `kissat_flush_large_watches_dedup(h)` (`5` arrays). -/
@[expose] public def flushLargeWatchesDedupC :
    ArrContract [i64] [] (List (List Nat) × Nat × List (BitVec 32)) where
  hp   := fun (hp, ()) => hp
  arrs := collectFlushLargeDedupArrs
  pre  := fun _ (F_cur, alen, ar) h vs =>
    WatchHdrBounds h ∧
    ArrLensOk h collectFlushLargeDedupArrs vs ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
      vs.watch_vec vs.watch_stk
  post := fun _ (F_cur, _, _) h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ wlen' wu' nb', h' = collectFlushHdr h wlen' wu' nb') ∧
    WatchHdrBounds h' ∧
    ArrLensOk h' collectFlushLargeDedupArrs vs' ∧
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk ∧
    (∀ v < h.max_vars.toNat,
      (vs'.flags[v]?.getD 0#32 &&& ~~~flElimCBit) =
        (vs.flags[v]?.getD 0#32 &&& ~~~flElimCBit)) ∧
    (∀ l < 2 * h.cur_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) ∧
    (∀ l, 2 * h.cur_vars.toNat ≤ l → vs'.lit_mark[l]? = vs.lit_mark[l]?)

public theorem flushLargeWatchesDedupC_le :
    flushLargeWatchesDedupC.toSpec.Le flushLargeWatchesDedupSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨⟨F_cur, alen, ar⟩, h, vs, R, ⟨hwb, hlen, hmw⟩, hm, _, hPost⟩
  dsimp [flushLargeWatchesDedupC] at hm hPost
  refine ⟨h, F_cur, alen, ar, vs, R, hwb, hlen, hmw, hm, ?_⟩
  intro fl' lm' wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hwb' hlen' hbin hfl hlm1 hlm2 hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m'
    ⟨hcfg, ⟨wlen', wu', nb', rfl⟩, hwb', hlen', hbin, hfl, hlm1, hlm2⟩ hm'

public theorem flushLargeWatchesDedupC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectFlushLargeDedupArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushLargeWatchesDedupC.onFootprint big F W).Le flushLargeWatchesDedupSpec := by
  arr_widen flushLargeWatchesDedupC using flushLargeWatchesDedupC_le

/-- Canonical `ArrContract` for `kissat_rewatch_clauses_range(h, start, dst)` (`6` arrays). -/
@[expose] public def rewatchClausesRangeC :
    ArrContract [i64, i64, i64] [.bool] (List (List Nat)) where
  hp   := fun (hp, _, _, ()) => hp
  arrs := collectRewatchArrs
  pre  := fun (_, start, dst, ()) F_cur h vs =>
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
      (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32)
  post := fun _ F_cur h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level ∧
    (∃ wlen' wu' oom', h' = collectRewatchHdr h wlen' wu' oom' ∧
      (ok = false → oom' = 1#64) ∧ (ok = true → oom' = h.oom)) ∧
    WatchArenaBounds h' ∧
    ArrLensOk h' collectRewatchArrs vs' ∧
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena ∧
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk ∧
    ArenaPermEq h.arena_len.toNat vs.arena vs'.arena ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaHdr vs'.arena r = arenaHdr vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r) ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena ∧
    DenseWatchLargeOk h' vs'

public theorem rewatchClausesRangeC_le :
    rewatchClausesRangeC.toSpec.Le rewatchClausesRangeSpec := by
  rintro ⟨hp, start, dst, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, ⟨hwa, hlen, hst1, hst2, hdst, hdm, hnd, hsrch, hdwl, hlt,
      haci, hwi, hlive⟩, hm, _, hPost⟩
  dsimp [rewatchClausesRangeC] at hm hPost
  refine ⟨h, F_cur, vs, R, hwa, hlen, hst1, hst2, hdst, hdm, hnd, hsrch, hdwl, hlt,
    haci, hwi, hlive, hm, ?_⟩
  intro ok arena' wvec' wstk' wsort' wlen' wu' oom' m' h' vs' hwa' hlen' haci' hwi' hperm
    hstay hsrch' hdwl' hoom0 hoom1 hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost (ok, ()) h' vs' m' ⟨hcfg, rfl, rfl, ⟨wlen', wu', oom', rfl, hoom0, hoom1⟩,
    hwa', hlen', haci', hwi', hperm, hstay, hsrch', hdwl'⟩ hm'

public theorem rewatchClausesRangeC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectRewatchArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (rewatchClausesRangeC.onFootprint big F W).Le rewatchClausesRangeSpec := by
  arr_widen rewatchClausesRangeC using rewatchClausesRangeC_le

/-- Canonical `ArrContract` for `kissat_rewatch_arena_impl(h, dst)` (`6` arrays). -/
@[expose] public def rewatchArenaImplC :
    ArrContract [i64, i64] [.bool] (List (List Nat)) where
  hp   := fun (hp, _, ()) => hp
  arrs := collectRewatchArrs
  pre  := fun (_, dst, ()) F_cur h vs =>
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
      (arenaHdr vs.arena r &&& 0x00800000#32) = 0#32)
  post := fun _ F_cur h vs (ok, ()) h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level ∧
    (∃ wlen' wu' oom', h' = collectRewatchHdr h wlen' wu' oom' ∧
      (ok = false → oom' = 1#64) ∧ (ok = true → oom' = h.oom)) ∧
    WatchArenaBounds h' ∧
    ArrLensOk h' collectRewatchArrs vs' ∧
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena ∧
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk ∧
    ArenaPermEq h.arena_len.toNat vs.arena vs'.arena ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaHdr vs'.arena r = arenaHdr vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r) ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena ∧
    DenseWatchLargeOk h' vs'

public theorem rewatchArenaImplC_le :
    rewatchArenaImplC.toSpec.Le rewatchArenaImplSpec := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, ⟨hwa, hlen, hdst, hdm, hnd, hsrch, hdwl, hnil,
      haci, hwi, hlive⟩, hm, _, hPost⟩
  dsimp [rewatchArenaImplC] at hm hPost
  refine ⟨h, F_cur, vs, R, hwa, hlen, hdst, hdm, hnd, hsrch, hdwl, hnil,
    haci, hwi, hlive, hm, ?_⟩
  intro ok arena' wvec' wstk' wsort' wlen' wu' oom' m' h' vs' hwa' hlen' haci' hwi' hperm
    hstay hsrch' hdwl' hoom0 hoom1 hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost (ok, ()) h' vs' m' ⟨hcfg, rfl, rfl, ⟨wlen', wu', oom', rfl, hoom0, hoom1⟩,
    hwa', hlen', haci', hwi', hperm, hstay, hsrch', hdwl'⟩ hm'

public theorem rewatchArenaImplC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectRewatchArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (rewatchArenaImplC.onFootprint big F W).Le rewatchArenaImplSpec := by
  arr_widen rewatchArenaImplC using rewatchArenaImplC_le

/-- Canonical `ArrContract` for `kissat_rewatch_arena(h, dst)` (`6` arrays). -/
public abbrev rewatchArenaC : ArrContract [i64, i64] [.bool] (List (List Nat)) :=
  rewatchArenaImplC

public theorem rewatchArenaC_le :
    rewatchArenaC.toSpec.Le rewatchArenaSpec :=
  rewatchArenaImplC_le

public theorem rewatchArenaC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectRewatchArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (rewatchArenaC.onFootprint big F W).Le rewatchArenaSpec :=
  rewatchArenaImplC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_watch_large_clauses(h)` (`6` arrays). -/
@[expose] public def watchLargeClausesC : ArrContract [i64] [] (List (List Nat)) where
  hp   := fun (hp, ()) => hp
  arrs := collectRewatchArrs
  pre  := fun _ F_cur h vs =>
    WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
    ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = [])
  post := fun _ F_cur h vs _ h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.level = vs.level ∧
    (∃ oom' wlen' wu', h' = ((h.set_oom oom').set_wlen wlen').set_wusable wu') ∧
    WatchLargeOk h' vs'.arena vs.values vs.level vs'.watch_vec vs'.watch_stk vs'.wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena ∧
    arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk ∧
    (h'.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena h'.oom
        h.cur_vars.toNat l
        (arenaWatchLargePairs vs'.watch_stk
          (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l))) ∧
    ArenaPermEq h.arena_len.toNat vs.arena vs'.arena

public theorem watchLargeClausesC_le :
    watchLargeClausesC.toSpec.Le watchLargeClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, ⟨hwl, haci, hnd, hsrch, hwi, hnil⟩, hm, _, hPost⟩
  dsimp [watchLargeClausesC] at hm hPost
  rw [collectRewatchArrSet_eq] at hm
  refine ⟨h, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort, R,
    hwl, haci, hnd, hsrch, hwi, hnil, sep_cast hm (by ac_rfl), ?_⟩
  intro oom' wlen' wu' ar' wvec' wstk' wsort' m' _h'_let hwl' haci' hsrch' hwi' hlg' hperm hm'
  let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wu'
  let vs' := (((vs.set .arena ar').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hcfg : h.CfgEq h' := rfl
  refine hPost () h' vs' m' ⟨hcfg, rfl, rfl, ⟨oom', wlen', wu', rfl⟩,
    hwl', haci', hsrch', hwi', hlg', hperm⟩ ?_
  rw [collectRewatchArrSet_eq]
  exact sep_cast hm' (by dsimp [h', vs', ArrVals.get, ArrVals.set]; ac_rfl)

public theorem watchLargeClausesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectRewatchArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (watchLargeClausesC.onFootprint big F W).Le watchLargeClausesSpec := by
  arr_widen watchLargeClausesC using watchLargeClausesC_le

/-! ## 3. Garbage Clause Elimination, Reason Marking & Dense/Move Compaction -/

/-- Canonical `ArrContract` for `kissat_flush_elim_large_clauses(h)` (`3` arrays). -/
@[expose] public def flushElimLargeClausesC :
    ArrContract [i64] [] (List (List Nat)) where
  hp   := fun (hp, ()) => hp
  arrs := collectFlushElimArrs
  pre  := fun _ F_cur h vs =>
    h.max_vars.toNat < 2 * dimacsBound ∧
    h.arena_cap.toNat < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ h.max_vars.toNat ∧
    h.arena_len.toNat ≤ h.arena_cap.toNat ∧
    ArrLensOk h collectFlushElimArrs vs ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
    ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
  post := fun _ F_cur h vs _ h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    vs'.flags = vs.flags ∧
    (∃ ag' nr' ni',
      h' = ((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni') ∧
    ArrLensOk h' collectFlushElimArrs vs' ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena ∧
    ArenaVarsNodup h.arena_len.toNat vs'.arena ∧
    arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaLargeSrchOk (arenaClauseRefs vs'.arena h.arena_len.toNat) vs'.arena ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      (arenaClauseGarb vs'.arena r = false → arenaClauseGarb vs.arena r = false) ∧
      (arenaClauseGarb vs'.arena r = false →
        arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r))

public theorem flushElimLargeClausesC_le :
    flushElimLargeClausesC.toSpec.Le flushElimLargeClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, ⟨hmv, hac, hcv, hal, hlen, haci, hnd, hsrch⟩, hm, _, hPost⟩
  dsimp [flushElimLargeClausesC] at hm hPost
  refine ⟨h, F_cur, vs, R, hmv, hac, hcv, hal, hlen, haci, hnd, hsrch, hm, ?_⟩
  intro ag' nr' ni' ar' m' h' vs' hlen' haci' hnd' hrefs hsrch' hkeep hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m'
    ⟨hcfg, rfl, rfl, ⟨ag', nr', ni', rfl⟩, hlen', haci', hnd', hrefs, hsrch', hkeep⟩ hm'

public theorem flushElimLargeClausesC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectFlushElimArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (flushElimLargeClausesC.onFootprint big F W).Le flushElimLargeClausesSpec := by
  arr_widen flushElimLargeClausesC using flushElimLargeClausesC_le

/-- Canonical `ArrContract` for `kissat_mark_reason_clauses_impl(h, set_flag)` (`5` arrays). -/
@[expose] public def markReasonsC : ArrContract [i64, .bool] [] Unit where
  hp   := fun (hp, _, ()) => hp
  arrs := collectMarkReasonsArrs
  pre  := fun _ _ h vs =>
    MarkReasonsPre h vs.trail vs.level vs.reason vs.frame_trail vs.arena
  post := fun (_, set_flag, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    h' = h ∧
    vs' = vs.set .arena
      (markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena)

public theorem markReasonsC_le : markReasonsC.toSpec.Le markReasonsSpec := by
  rintro ⟨hp, set_flag, ⟨⟩⟩ m Q X ⟨⟨⟩, h, vs, R, hpre, hm, _, hPost⟩
  dsimp [markReasonsC] at hm hPost
  rw [collectMarkReasonsArrSet_eq] at hm
  refine ⟨h, vs.trail, vs.level, vs.reason, vs.frame_trail, vs.arena, R, hpre,
    sep_cast hm (by ac_rfl), ?_⟩
  intro m' hm'
  let vs' := vs.set .arena
    (markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena)
  refine hPost () h vs' m' ⟨rfl, rfl, rfl⟩ ?_
  rw [collectMarkReasonsArrSet_eq]
  exact sep_cast hm' (by dsimp [vs', ArrVals.get, ArrVals.set]; ac_rfl)

public theorem markReasonsC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectMarkReasonsArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (markReasonsC.onFootprint big F W).Le markReasonsSpec := by
  arr_widen markReasonsC using markReasonsC_le

/-- Canonical `ArrContract` for `kissat_dense_collect(h)` (`2` arrays). -/
@[expose] public def denseCollectC : ArrContract [i64] [] (List (List Nat)) where
  hp   := fun (hp, ()) => hp
  arrs := collectDenseArrs
  pre  := fun _ F_cur h vs =>
    h.max_vars.toNat < 2 * dimacsBound ∧
    h.arena_cap.toNat < 2 * dimacsBound ∧
    h.cur_vars.toNat ≤ h.max_vars.toNat ∧
    h.arena_len.toNat ≤ h.arena_cap.toNat ∧
    ArrLensOk h collectDenseArrs vs ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
    ArenaVarsNodup h.arena_len.toNat vs.arena
  post := fun _ F_cur h vs _ h' vs' =>
    h.CfgEq h' ∧
    (∃ alen' fred' ni' nr',
      h' = ((((h.set_arena_len alen').set_arena_garbage 0#64).set_first_reducible
        fred').set_num_irred ni').set_num_redundant nr') ∧
    h'.arena_len.toNat ≤ h.arena_cap.toNat ∧
    ArrLensOk h' collectDenseArrs vs' ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h'.arena_len.toNat vs'.arena ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    (Arena.arenaLargeSrchOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena →
      Arena.arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena) ∧
    (∀ r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat,
      arenaClauseGarb vs'.arena r = false ∧
      (arenaHdr vs'.arena r &&& 0x00800000#32) = 0#32)

public theorem denseCollectC_le : denseCollectC.toSpec.Le denseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, ⟨hmv, hac, hcv, hal, hlen, haci, hnd⟩, hm, _, hPost⟩
  dsimp [denseCollectC] at hm hPost
  refine ⟨h, F_cur, vs, R, hmv, hac, hcv, hal, hlen, haci, hnd, hm, ?_⟩
  intro alen' fred' ni' nr' ar' ll' m' h' vs' hal' hlen' haci' hnd' hll hsrch hlive hm'
  have hcfg : h.CfgEq h' := rfl
  exact hPost () h' vs' m'
    ⟨hcfg, ⟨alen', fred', ni', nr', rfl⟩, hal', hlen', haci', hnd', hll, hsrch, hlive⟩ hm'

public theorem denseCollectC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectDenseArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (denseCollectC.onFootprint big F W).Le denseCollectSpec := by
  arr_widen denseCollectC using denseCollectC_le

/-- Canonical `ArrContract` for `kissat_move_redundant_clauses_to_end(h, first_red, dst)`
(`4` arrays). -/
@[expose] public def moveEndC : ArrContract [i64, i64, i64] [] Nat where
  hp   := fun (hp, _, _, ()) => hp
  arrs := collectMoveEndArrs
  pre  := fun (_, fr, dst, ()) rw0 h vs =>
    MoveEndPre h vs.arena vs.scratch_buf vs.reason vs.values fr.toNat dst.toNat rw0
  post := fun (_, fr, dst, ()) _ h vs _ h' vs' =>
    h.CfgEq h' ∧
    vs'.values = vs.values ∧
    (∃ fred', h' = h.set_first_reducible fred') ∧
    ∃ rwOut : Nat,
      MoveEndPost h vs.arena vs'.arena vs'.scratch_buf vs.reason vs'.reason vs.values
        fr.toNat dst.toNat rwOut

public theorem moveEndC_le : moveEndC.toSpec.Le moveEndSpec := by
  rintro ⟨hp, fr, dst, ⟨⟩⟩ m Q X ⟨rw0, h, vs, R, hpre, hm, _, hPost⟩
  dsimp [moveEndC] at hm hPost
  rw [collectMoveEndArrSet_eq] at hm
  refine ⟨h, vs.arena, vs.scratch_buf, vs.reason, vs.values, rw0, R, hpre,
    sep_cast hm (by ac_rfl), ?_⟩
  intro ar' scr' rsns' fred' rwOut m' hpost hm'
  let h' := h.set_first_reducible fred'
  let vs' := ((vs.set .arena ar').set .scratch_buf scr').set .reason rsns'
  have hcfg : h.CfgEq h' := rfl
  refine hPost () h' vs' m' ⟨hcfg, rfl, ⟨fred', rfl⟩, rwOut, hpost⟩ ?_
  rw [collectMoveEndArrSet_eq]
  exact sep_cast hm' (by dsimp [h', vs', ArrVals.get, ArrVals.set]; ac_rfl)

public theorem moveEndC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectMoveEndArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (moveEndC.onFootprint big F W).Le moveEndSpec := by
  arr_widen moveEndC using moveEndC_le

/-! ## 4. Sparse Sweep & Full Sparse Garbage Collection Contracts -/

/-- Pure postcondition summary of `kissat_sparse_sweep_clause`. -/
@[expose] public def sparseSweepPost (src dst : BitVec 64) (old_sz : BitVec 32)
    (F0 : CNF Nat) (F_cur : List (List Nat))
    (r : BitVec 64) (h : FullHdr) (vs : ArrVals) (h' : FullHdr) (vs' : ArrVals) : Prop :=
  h.CfgEq h' ∧
  CollectSweepHdrFrame h h' ∧
  DenseHdrBounds h' ∧
  ArrLensOk h' collectSweepClauseArrs vs' ∧
  (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) ∧
  (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i → vs'.arena[i]? = vs.arena[i]?) ∧
  SweepClauseCoreInv F0 F_cur dst.toNat h' vs' ∧
  h'.cur_level.toNat ≤ h.cur_level.toNat ∧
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
          else vs.reason)))) ∧
  (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) ∧
  (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
    (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
  (r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) ∧
  (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64) ∧
  (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) ∧
  (r = 1#64 →
    h'.cur_level = 0#64 ∧ (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) ∧
  (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) ∧
  (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
    vs'.values[l]?.getD 0#8 = 1#8 ∧ (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) ∧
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
      (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) ∧
  (∀ l < 2 * h'.cur_vars.toNat,
    Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
      (watchSize vs'.watch_vec l) =
    Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
      (watchSize vs.watch_vec l))

/-- Canonical `ArrContract` for
`kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root)` (`20` arrays). -/
@[expose] public def sparseSweepClauseC :
    ArrContract [i64, i64, i64, i32, .bool] [i64] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, _, _, _, ()) => hp
  arrs := collectSweepClauseArrs
  pre  := fun (_, src, dst, old_sz, _, ()) (F0, F_cur) h vs =>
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
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat))
  post := fun (_, src, dst, old_sz, _, ()) (F0, F_cur) h vs (r, ()) h' vs' =>
    sparseSweepPost src dst old_sz F0 F_cur r h vs h' vs'

public theorem sparseSweepClauseC_le :
    sparseSweepClauseC.toSpec.Le sparseSweepClauseSpec := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hdb, hlen, hds, hsz, hle, hdm, hlits, hcore, hent⟩, hm, _, hPost⟩
  dsimp [sparseSweepClauseC] at hm hPost
  refine ⟨h, F0, F_cur, vs, R, hdb, hlen, hds, hsz, hle, hdm, hlits, hcore, hent, hm, ?_⟩
  intro r h' vs' m' hfr hdb' hlen' hun har hcore' hcl hpos hcl0 hr hunsat hfd hnf h1 hval h1l
    hkeep hwlp hm'
  exact hPost (r, ()) h' vs' m'
    ⟨hfr.cfg, hfr, hdb', hlen', hun, har, hcore', hcl, hpos, hcl0, hr, hunsat, hfd, hnf,
      h1, hval, h1l, hkeep, hwlp⟩ hm'

public theorem sparseSweepClauseC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : collectSweepClauseArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (sparseSweepClauseC.onFootprint big F W).Le sparseSweepClauseSpec := by
  arr_widen sparseSweepClauseC using sparseSweepClauseC_le

/-- Pure postcondition summary of `kissat_sparse_collect_impl(h, use_first_red)`. -/
@[expose] public def sparseCollectPost (use_first_red : Bool)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (r : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (h' : FullHdr) (vs' : ArrVals) : Prop :=
  h.CfgEq h' ∧
  SparseCollectHdrFrame h h' ∧
  DenseHdrBounds h' ∧
  ArrLensOk h' sparseCollectArrs vs' ∧
  (∀ a, a ∉ sparseCollectArrs → vs' a = vs a) ∧
  (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) ∧
  LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
  CoreWitnessInv F0 F_cur h' vs' ∧
  DenseWatchLargeOk h' vs' ∧
  ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
  h'.arena_garbage.toNat ≤ h'.arena_len.toNat ∧
  (use_first_red = false → h.cur_level = 0#64 → h'.arena_garbage = 0#64) ∧
  h'.cur_level.toNat ≤ h.cur_level.toNat ∧
  (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) ∧
  (0 < h'.cur_level.toNat →
    r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h.cur_level ∧
    vs'.values = vs.values ∧ vs'.level = vs.level ∧
    vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
    h'.trail_end = h.trail_end ∧ h'.unflushed = h.unflushed) ∧
  (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) ∧
  (r = 1#64 →
    h'.cur_level = 0#64 ∧ (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) ∧
  (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) ∧
  (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
    vs'.values[l]?.getD 0#8 = 1#8 ∧ (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) ∧
  (r = 2#64 → F0.Unsat) ∧
  (r = 3#64 → h'.oom ≠ 0#64)

/-- Canonical `ArrContract` for `kissat_sparse_collect_impl(h, use_first_red)` (`22` arrays). -/
@[expose] public def sparseCollectImplC :
    ArrContract [i64, .bool] [i64] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, _, ()) => hp
  arrs := sparseCollectArrs
  pre  := fun (_, use_first_red, ()) (F0, F_cur) h vs =>
    DenseHdrBounds h ∧
    h.scratch_cap.toNat < dimacsBound ∧
    ArrLensOk h sparseCollectArrs vs ∧
    (∃ dm0 oom0 : BitVec 64, (0 < h.cur_level.toNat → dm0 = 0#64 ∧ oom0 = h.oom) ∧
      CoreWitnessInv F0 F_cur ((h.set_dense_mode dm0).set_oom oom0) vs) ∧
    ((if use_first_red then True else 0 < h.cur_level.toNat) → DenseWatchLargeOk h vs) ∧
    ArenaVarsNodup h.arena_len.toNat vs.arena ∧
    h.dense_mode = 0#64 ∧
    (0 < h.cur_level.toNat → CollectReasonsMarked h vs)
  post := fun (_, use_first_red, ()) (F0, F_cur) h vs (r, ()) h' vs' =>
    sparseCollectPost use_first_red F0 F_cur r h vs h' vs'

public theorem sparseCollectImplC_le :
    sparseCollectImplC.toSpec.Le sparseCollectImplSpec := by
  rintro ⟨hp, use_first_red, ⟨⟩⟩ m Q X
    ⟨⟨F0, F_cur⟩, h, vs, R, ⟨hdb, hsc, hlen, hcw, hdwl, hnd, hdm, hmk⟩, hm, _, hPost⟩
  dsimp [sparseCollectImplC] at hm hPost
  refine ⟨h, F0, F_cur, vs, R, hdb, hsc, hlen, hcw, hdwl, hnd, hdm, hmk, hm, ?_⟩
  intro r h' vs' m' hfr hdb' hlen' hun hr hll hcw' hdwl' hnd' hgarb hzg hcl hoom hpos hcl0
    h1 hval h1l hunsat hoom3 hm'
  exact hPost (r, ()) h' vs' m'
    ⟨hfr.cfg, hfr, hdb', hlen', hun, hr, hll, hcw', hdwl', hnd', hgarb, hzg, hcl, hoom, hpos,
      hcl0, h1, hval, h1l, hunsat, hoom3⟩ hm'

public theorem sparseCollectImplC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : sparseCollectArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (sparseCollectImplC.onFootprint big F W).Le sparseCollectImplSpec := by
  arr_widen sparseCollectImplC using sparseCollectImplC_le

/-- Canonical `ArrContract` for `kissat_sparse_collect_reduce(h, from_first_red)` (`22` arrays).
-/
public abbrev sparseCollectReduceC :
    ArrContract [i64, .bool] [i64] (CNF Nat × List (List Nat)) :=
  sparseCollectImplC

public theorem sparseCollectReduceC_le :
    sparseCollectReduceC.toSpec.Le sparseCollectReduceSpec :=
  sparseCollectImplC_le

public theorem sparseCollectReduceC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : sparseCollectArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (sparseCollectReduceC.onFootprint big F W).Le sparseCollectReduceSpec :=
  sparseCollectImplC_widen hsub hnd hF

/-- Canonical `ArrContract` for `kissat_sparse_collect(h)` (`22` arrays). -/
@[expose] public def sparseCollectC :
    ArrContract [i64] [i64] (CNF Nat × List (List Nat)) where
  hp   := fun (hp, ()) => hp
  arrs := sparseCollectArrs
  pre  := fun (hp, ()) g h vs => sparseCollectImplC.pre (hp, false, ()) g h vs
  post := fun (hp, ()) g h vs res h' vs' =>
    sparseCollectImplC.post (hp, false, ()) g h vs res h' vs'

public theorem sparseCollectC_le :
    sparseCollectC.toSpec.Le sparseCollectSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hpre
  exact sparseCollectImplC_le (hp, false, ()) m Q X hpre

public theorem sparseCollectC_widen {big : List ArrayFieldTag}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {W : FullHdr → ArrVals → Prop}
    (hsub : sparseCollectArrs ⊆ big) (hnd : big.Nodup) (hF : FrameCfgStable F) :
    (sparseCollectC.onFootprint big F W).Le sparseCollectSpec := by
  arr_widen sparseCollectC using sparseCollectC_le

end LeanQbe.T.Examples.Kissat.Proofs.Collect
