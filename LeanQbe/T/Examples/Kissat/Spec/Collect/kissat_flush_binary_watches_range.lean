/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base

/-!
# Specification of `kissat_flush_binary_watches_range`
(`Spec.Collect.kissat_flush_binary_watches_range`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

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

end LeanQbe.T.Examples.Kissat.Spec.Collect
