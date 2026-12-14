/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `PropSearch` (`Spec.PropSearch`)

Coalesced specification module defining `PropSearch` contracts and `specs` matching
`Src.PropSearch.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-- Small-footprint (`22`-array `flushTrailArrs` + `M6HdrExt`) specification of
`kissat_flush_trail(h)`. -/
@[expose] public def flushTrailSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h flushTrailArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (FlushTrailM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' →
        M6ExtStep h ext ext' →
        FlushTrailHdrPres h h' →
        PropSearchHdrBounds h' →
        ArrLensOk h' flushTrailArrs vs' →
        (∀ a, a ∉ flushTrailArrs → vs' a = vs a) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (r ≠ 20#64 → CoreWitnessInv F0 F_cur h' vs') →
        (r = 20#64 → CoreWitnessInv F0 F_cur h' vs') →
        ((DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') ∧
          (h'.oom = 0#64 → DenseWatchLargeOk h' vs')) →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        ArenaPermEq h.arena_len.toNat vs.arena vs'.arena →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_level.toNat ≤ h.cur_level.toNat →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (h.inconsistent = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
          (vs.level[l / 2]?.getD 0#32).toNat = 0 →
          vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
        (h.cur_level = 0#64 → h.inconsistent = 0#64 →
          (∀ l < 2 * h.cur_vars.toNat,
            vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) ∧
          (r ≠ 1#64 → PropTrailExt h h' vs vs' ∧ PropTrailRsnsPres h vs vs')) →
        (h.delayed_cap = 0#64 → vs'.delayed = vs.delayed) →
        (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64 ∧
          (h.inconsistent = 0#64 → h'.cur_level = 0#64) ∧
          (h.cur_level = 0#64 → h'.cur_level = 0#64)) →
        (r = 0#64 → h'.cur_level = 0#64 ∧ h'.inconsistent = 0#64 ∧
          (h'.oom ≠ 0#64 ∨ h'.fuel = 0#64)) →
        (r = 1#64 → h'.cur_level = 0#64 ∧ h'.trail_end = 0#64 ∧ h'.propagated = 0#64 ∧
          h'.oom = 0#64 ∧ h'.unflushed = 0#64 ∧ h'.inconsistent = 0#64 ∧
          h'.confl_type = 0#64 ∧ h'.confl_ref = 0xFFFFFFFF#64 ∧
          (h.cur_level = 0#64 → h.propagated.toNat < h.trail_end.toNat →
            h'.fuel.toNat < h.fuel.toNat)) →
        (FlushTrailM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`3`-array `watchPushArrs`) specification of
`kissat_propagate_watch_overflow(h, rw, w0, cref)` (`kissat_push_watch(h, rw, w0, cref, 2u)`). -/
@[expose] public def propagateWatchOverflowSpec : Spec [i64, i32, i32, i32] [.bool] :=
  fun (hp, rw, w0, cref, ()) m Q _ =>
    PushWatchBody hp rw w0 cref 2#32 m Q

/-- Small-footprint (`4`-array `delayedFlushArrs`) specification of
`kissat_flush_delayed_slow(h, j, di)`. -/
@[expose] public def flushDelayedSlowSpec : Spec [i64, i64, i64] [.bool] :=
  fun (hp, j, di, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (idx dlen skip_lit : Nat) (R : Mem 64 → Prop),
      PropSearchHdrBounds h ∧
      ArrLensOk h delayedFlushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      j.toNat = 3 * idx ∧
      di.toNat = 3 * dlen ∧
      idx < dlen ∧
      dlen ≤ h.delayed_cap.toNat ∧
      DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen skip_lit ∧
      (DelayedFlushMem hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wu' : BitVec 64)
        (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        FlushWatchesPost F_cur h h' vs vs' idx dlen skip_lit →
        (DelayedFlushMem hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint (`4`-array `delayedFlushArrs`) specification of
`kissat_flush_delayed_watches(h, di)`. -/
@[expose] public def flushDelayedWatchesSpec : Spec [i64, i64] [.bool] :=
  fun (hp, di, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
      (dlen skip_lit : Nat) (R : Mem 64 → Prop),
      PropSearchHdrBounds h ∧
      ArrLensOk h delayedFlushArrs vs ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      di.toNat = 3 * dlen ∧
      dlen ≤ h.delayed_cap.toNat ∧
      DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs.arena vs.delayed dlen skip_lit ∧
      (DelayedFlushMem hp h vs ⋆ R) m ∧
      ∀ (ok : Bool) (wlen' wu' : BitVec 64)
        (wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
        let h' := (h.set_wlen wlen').set_wusable wu'
        let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
        FlushWatchesPost F_cur h h' vs vs' 0 dlen skip_lit →
        (DelayedFlushMem hp h' vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint (`19`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_propagate_ignore_hot(h, ignore_ref)`. -/
@[expose] public def propagateIgnoreHotSpec : Spec [i64, i64] [i64] :=
  fun (hp, ignore_ref, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (PropSearchM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        SearchPropPost false false ignore_ref F0 F_cur hp h h' ext ext' vs vs' r →
        (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`12`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_propagate_ignore(h, ignore_ref)`. -/
@[expose] public def propagateIgnoreSpec : Spec [i64, i64] [i64] :=
  propagateIgnoreHotSpec

/-- Small-footprint (`19`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_search_propagate(h)`. -/
@[expose] public def searchPropagateSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (PropSearchM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        (DenseWatchLargeOk h vs →
          SearchPropPost true false 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r) →
        (h.oom ≠ 0#64 → SearchPropOomPost F0 F_cur hp h h' ext ext' vs vs' r) →
        (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Small-footprint (`19`-array `propSearchArrs` + `M6HdrExt`) specification of
`kissat_propagate_beyond_conflicts(h)`. -/
@[expose] public def propagateBeyondConflictsSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ PropSearchHdrBounds h ∧ ArrLensOk h propSearchArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧ h.dense_mode = 0#64 ∧
      (PropSearchM6Mem hp h ext vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
        (vs' : ArrVals) (m' : Mem 64),
        SearchPropPost false true 0xFFFFFFFF#64 F0 F_cur hp h h' ext ext' vs vs' r →
        (PropSearchM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical `8`-row `SpecEntry` table matching `Src.PropSearch.fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"kissat_propagate_watch_overflow", [i64, i32, i32, i32], [.bool],
      propagateWatchOverflowSpec, true⟩
  , ⟨"kissat_flush_delayed_slow", [i64, i64, i64], [.bool],
      flushDelayedSlowSpec, true⟩
  , ⟨"kissat_flush_delayed_watches", [i64, i64], [.bool],
      flushDelayedWatchesSpec, true⟩
  , ⟨"kissat_propagate_ignore_hot", [i64, i64], [i64],
      propagateIgnoreHotSpec, true⟩
  , ⟨"kissat_propagate_ignore", [i64, i64], [i64],
      propagateIgnoreSpec, true⟩
  , ⟨"kissat_search_propagate", [i64], [i64],
      searchPropagateSpec, true⟩
  , ⟨"kissat_flush_trail", [i64], [i64],
      flushTrailSpec, true⟩
  , ⟨"kissat_propagate_beyond_conflicts", [i64], [i64],
      propagateBeyondConflictsSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
