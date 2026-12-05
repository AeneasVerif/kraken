/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Small-Footprint Upstream Callee Specs for `Proofs.Learn` (`Proofs.Learn.Deps`)

Minimal small-footprint (`ArrSet` / `FullHdr`) callee contracts for the `6` Wave 2/3 upstream
callees of `Src.Learn` whose canonical `Spec/*` modules have not yet landed:
1. `kissat_backtrack_after_conflict` (`backtrackAfterConflictSpec`, `13` arrays).
2. `kissat_assign_at_level` (`assignAtLevelSpec`, `7` arrays).
3. `kissat_defrag_vectors` (`defragVectorsSpec`, `3` arrays).
4. `kissat_push_watch` (`pushWatchSpec`, `3` arrays).
5. `kissat_unwatch_large` (`unwatchLargeSpec`, `2` arrays).
6. `kissat_new_clause` (`newClauseSpec`, `6` arrays).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn

/-! ## 1. Exact Sub-Footprints (`⊆ oneLitArrays` / `⊆ learnClauseArrays`) -/

/-- Exact `13`-array transitive footprint of `kissat_backtrack_after_conflict`. -/
@[expose] public def backtrackArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .frame_trail,
   .phases_target, .phases_best, .heap, .pos, .q_stamp, .score]

/-- Exact `7`-array footprint of `kissat_assign_at_level`. -/
@[expose] public def assignLvlArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases]

/-- Exact `3`-array footprint of `kissat_defrag_vectors` and `kissat_push_watch`. -/
@[expose] public def watchSortArrays : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort]

/-- Exact `2`-array footprint of `kissat_unwatch_large`. -/
@[expose] public def unwatchLargeArrays : List ArrayFieldTag :=
  [.watch_vec, .watch_stk]

/-- Exact `6`-array footprint of `kissat_new_clause`. -/
@[expose] public def newClauseArrays : List ArrayFieldTag :=
  [.flags, .watch_vec, .arena, .watch_stk, .wsort, .tmp_lits]

/-- Exact `7`-array footprint of `kissat_eagerly_subsume_last_learned`. -/
@[expose] public def eagerSubArrays : List ArrayFieldTag :=
  [.lit_mark, .tmp_lits, .arena, .last_learned, .values, .level, .reason]

public theorem backtrackArrays_nodup : backtrackArrays.Nodup := by decide
public theorem assignLvlArrays_nodup : assignLvlArrays.Nodup := by decide
public theorem watchSortArrays_nodup : watchSortArrays.Nodup := by decide
public theorem unwatchLargeArrays_nodup : unwatchLargeArrays.Nodup := by decide
public theorem newClauseArrays_nodup : newClauseArrays.Nodup := by decide
public theorem eagerSubArrays_nodup : eagerSubArrays.Nodup := by decide

public theorem backtrackArrays_subset_oneLit : backtrackArrays ⊆ oneLitArrays := by decide
public theorem assignLvlArrays_subset_oneLit : assignLvlArrays ⊆ oneLitArrays := by decide
public theorem watchSortArrays_subset_oneLit : watchSortArrays ⊆ oneLitArrays := by decide
public theorem unwatchLargeArrays_subset_oneLit : unwatchLargeArrays ⊆ oneLitArrays := by decide

public theorem backtrackArrays_subset_learn : backtrackArrays ⊆ learnClauseArrays := by decide
public theorem assignLvlArrays_subset_learn : assignLvlArrays ⊆ learnClauseArrays := by decide
public theorem watchSortArrays_subset_learn : watchSortArrays ⊆ learnClauseArrays := by decide
public theorem newClauseArrays_subset_learn : newClauseArrays ⊆ learnClauseArrays := by decide
public theorem eagerSubArrays_subset_learn : eagerSubArrays ⊆ learnClauseArrays := by decide
public theorem reducePurgeArrays_subset_learn : reducePurgeArrays ⊆ learnClauseArrays := by decide

/-! ## 2. Exact `FullHdr` Updaters (Preserve `FullHdr.cfg` by `rfl`) -/

/-- Exact `FullHdr` update of `kissat_backtrack_after_conflict`. -/
@[expose] public noncomputable def backtrackHdr (h : FullHdr)
    (te prop cl unass ta ba hl qsi qss : BitVec 64) : FullHdr :=
  ((((((((h.set_trail_end te).set_propagated prop).set_cur_level cl).set_unassigned
    unass).set_target_assigned ta).set_best_assigned ba).set_heap_len hl).set_q_search_idx
    qsi).set_q_search_stamp qss

/-- Exact `FullHdr` update of `kissat_assign_at_level` on the non-noop path. -/
@[expose] public noncomputable def assignLvlHdr (h : FullHdr)
    (alvl : BitVec 32) (unass' : BitVec 64) : FullHdr :=
  ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    (if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed)

/-- Exact `FullHdr` update of `kissat_defrag_vectors`. -/
@[expose] public noncomputable def defragHdr (h : FullHdr) (wlen' : BitVec 64) : FullHdr :=
  (h.set_wlen wlen').set_wusable 0#64

/-- Exact `FullHdr` update of `kissat_push_watch`. -/
@[expose] public noncomputable def pushWatchHdr (h : FullHdr)
    (wlen' wu' : BitVec 64) : FullHdr :=
  (h.set_wlen wlen').set_wusable wu'

/-- Exact `FullHdr` update of `kissat_new_clause` for `len = 2`. -/
@[expose] public noncomputable def newClauseBinHdr (h : FullHdr)
    (wlen' wu' nb' : BitVec 64) : FullHdr :=
  ((h.set_wlen wlen').set_wusable wu').set_num_binary nb'

/-- Exact `FullHdr` update of `kissat_new_clause` for `len ≥ 3`. -/
@[expose] public noncomputable def newClauseLargeHdr (h : FullHdr)
    (alen' wlen' wu' fred' ni' nr' : BitVec 64) : FullHdr :=
  (((((h.set_arena_len alen').set_wlen wlen').set_wusable wu').set_first_reducible
    fred').set_num_irred ni').set_num_redundant nr'

/-! ## 3. Small-Footprint Watch-Stack Layout -/

/-- Structural watch-stack layout over `(h, wvec, wstk)` (matches legacy `WatchStackLayout`). -/
public structure WatchStackLayout (h : FullHdr) (wvec wstk : List (BitVec 32)) : Prop where
  bounds : ∀ l < 2 * h.cur_vars.toNat, watchOff wvec l + watchSize wvec l ≤ h.wlen.toNat
  pos_off : ∀ l < 2 * h.cur_vars.toNat, 0 < watchSize wvec l → 1 ≤ watchOff wvec l
  disjoint : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize wvec l1 → 0 < watchSize wvec l2 →
    watchOff wvec l1 + watchSize wvec l1 ≤ watchOff wvec l2 ∨
    watchOff wvec l2 + watchSize wvec l2 ≤ watchOff wvec l1
  no_sentinel : ∀ l < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvec l,
    wstk[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32

public theorem SparseWatchesInv.toLayout {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk : List (BitVec 32)} (hw : SparseWatchesInv F_cur h ar wvec wstk) :
    WatchStackLayout h wvec wstk :=
  ⟨hw.bounds, hw.pos_off, hw.disjoint, hw.no_sentinel⟩

/-! ## 4. `kissat_backtrack_after_conflict` (`13` Arrays) -/

/-- Capacity and array-length bounds for `backtrackArrays`. -/
public structure BacktrackLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat

/-- Postcondition package for `kissat_backtrack_after_conflict(h, target_lvl)`. -/
public structure BacktrackPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h' : FullHdr) (vs vs' : ArrVals) (target_lvl : BitVec 64) : Prop where
  lengths : BacktrackLengthsOk h' vs'
  unowned_eq : ∀ a, a ∉ backtrackArrays → vs' a = vs a
  trail_end_le : h'.trail_end.toNat ≤ h.trail_end.toNat
  cur_level_eq : h'.cur_level.toNat = min h.cur_level.toNat target_lvl.toNat
  vals_eq : ∀ l < 2 * h.cur_vars.toNat,
    vs'.values[l]?.getD 0#8 =
      if (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
        vs.values[l]?.getD 0#8 else 0#8
  lvl_eq : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    vs'.level[v]?.getD 0#32 =
      if (vs.level[v]?.getD 0#32).toNat ≤ target_lvl.toNat then
        vs.level[v]?.getD 0#32 else 0#32
  lvl_keep : ∀ v < h.cur_vars.toNat,
    (vs.level[v]?.getD 0#32).toNat ≤ target_lvl.toNat →
    vs'.level[v]?.getD 0#32 = vs.level[v]?.getD 0#32
  sparse_of_otfs : target_lvl.toNat < h.cur_level.toNat → LearnSparseCoreInvW F0 F_cur h' vs'
  sparse_of_sparse : LearnSparseCoreInvW F0 F_cur h vs → target_lvl.toNat ≤ h.cur_level.toNat →
    LearnSparseCoreInvW F0 F_cur h' vs'

/-- Small-footprint (`13`-array) specification of `kissat_backtrack_after_conflict`. -/
@[expose] public def backtrackAfterConflictSpec : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      BacktrackLengthsOk h vs ∧
      LearnOtfsCoreInvW F0 F_cur h vs ∧
      (target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h backtrackArrays vs ⋆ R) m ∧
      ∀ te' prop' cl' unass' ta' ba' hl' qsi' qss' (vs' : ArrVals) (m' : Mem 64),
        let h' := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
        BacktrackPost F0 F_cur h h' vs vs' target_lvl →
        (Eq (h'.At hp) ⋆ ArrSet h' backtrackArrays vs' ⋆ R) m' →
        Q () m'

public theorem backtrackAfterConflictSpec_xfree : Spec.XFree backtrackAfterConflictSpec := by xfree

/-! ## 5. `kissat_assign_at_level` (`7` Arrays) -/

/-- Capacity and array-length bounds for `assignLvlArrays`. -/
public structure AssignLvlLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  phases_len : vs.phases.length = h.max_vars.toNat

/-- Exact `ArrVals` update of `kissat_assign_at_level` on the non-noop path. -/
@[expose] public def assignLvlArrVals (h : FullHdr) (vs : ArrVals)
    (lit rsn alvl : BitVec 32) (flags' : List (BitVec 32)) (phases' : List (BitVec 8)) : ArrVals :=
  let v := lit.toNat / 2
  let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else rsn
  { vs with
    values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
    flags := flags'
    level := vs.level.set v alvl
    reason := vs.reason.set v rsn'
    trail := vs.trail.set h.trail_end.toNat lit
    trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
    phases := phases' }

/-- Small-footprint (`7`-array) specification of `kissat_assign_at_level`. -/
@[expose] public def assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AssignLvlLengthsOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h assignLvlArrays vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ (flags' : List (BitVec 32)) (unass' : BitVec 64) (phases' : List (BitVec 8))
          (m' : Mem 64),
          flags'.length = h.max_vars.toNat →
          phases'.length = h.max_vars.toNat →
          let h' := assignLvlHdr h alvl unass'
          let vs' := assignLvlArrVals h vs lit rsn alvl flags' phases'
          (Eq (h'.At hp) ⋆ ArrSet h' assignLvlArrays vs' ⋆ R) m' →
          Q () m'

public theorem assignAtLevelSpec_xfree : Spec.XFree assignAtLevelSpec := by xfree

/-! ## 6. `kissat_defrag_vectors`, `kissat_push_watch`, `kissat_unwatch_large` -/

/-- Capacity and array-length bounds for `watchSortArrays` (`3` arrays). -/
public structure WatchSortLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat

/-- Small-footprint (`3`-array) specification of `kissat_defrag_vectors`. -/
@[expose] public def defragVectorsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchSortLengthsOk h vs ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (Eq (h.At hp) ⋆ ArrSet h watchSortArrays vs ⋆ R) m ∧
      ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' : BitVec 64) (m' : Mem 64),
        let h' := defragHdr h wlen'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchSortLengthsOk h' vs' →
        WatchStackLayout h' wvec' wstk' →
        (1 ≤ h.wlen.toNat → 1 ≤ wlen'.toNat) →
        (∀ l < 2 * h.cur_vars.toNat,
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchSortArrays vs' ⋆ R) m' →
        Q () m'

public theorem defragVectorsSpec_xfree : Spec.XFree defragVectorsSpec := by xfree

/-- Small-footprint (`3`-array) specification of `kissat_push_watch`. -/
@[expose] public def pushWatchSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (hp, lit, w0, w1, cnt, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      WatchSortLengthsOk h vs ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      (cnt.toNat = 1 → w0 ≠ 0xFFFFFFFF#32) ∧
      (cnt.toNat = 2 → w0 ≠ 0xFFFFFFFF#32 ∧ w1 ≠ 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ ArrSet h watchSortArrays vs ⋆ R) m ∧
      ∀ (ok : Bool) (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
        let h' := pushWatchHdr h wlen' wu'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
        WatchSortLengthsOk h' vs' →
        WatchStackLayout h' wvec' wstk' →
        (∀ l < 2 * h.cur_vars.toNat, l ≠ lit.toNat →
          watchSize wvec' l = watchSize vs.watch_vec l ∧
          ∀ k < watchSize vs.watch_vec l,
            wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) →
        (ok = true →
          lit.toNat < 2 * h.cur_vars.toNat ∧ (cnt.toNat = 1 ∨ cnt.toNat = 2) ∧
          watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat + cnt.toNat ∧
          (∀ k < watchSize vs.watch_vec lit.toNat,
            wstk'[watchOff wvec' lit.toNat + k]? =
              vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?) ∧
          wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat]? = some w0 ∧
          (cnt.toNat = 2 →
            wstk'[watchOff wvec' lit.toNat + watchSize vs.watch_vec lit.toNat + 1]? = some w1)) →
        (ok = false →
          (lit.toNat < 2 * h.cur_vars.toNat →
            watchSize wvec' lit.toNat = watchSize vs.watch_vec lit.toNat ∧
            ∀ k < watchSize vs.watch_vec lit.toNat,
              wstk'[watchOff wvec' lit.toNat + k]? =
                vs.watch_stk[watchOff vs.watch_vec lit.toNat + k]?)) →
        (Eq (h'.At hp) ⋆ ArrSet h' watchSortArrays vs' ⋆ R) m' →
        Q (ok, ()) m'

public theorem pushWatchSpec_xfree : Spec.XFree pushWatchSpec := by xfree

/-- Small-footprint (`2`-array) specification of `kissat_unwatch_large`. -/
@[expose] public def unwatchLargeSpec : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.wcap.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      h.wlen.toNat ≤ h.wcap.toNat ∧
      vs.watch_vec.length = 4 * h.max_vars.toNat ∧
      vs.watch_stk.length = h.wcap.toNat ∧
      WatchStackLayout h vs.watch_vec vs.watch_stk ∧
      h.dense_mode = 0#64 ∧
      h.arena_len.toNat < 2 ^ 30 ∧
      (Eq (h.At hp) ⋆ ArrSet h unwatchLargeArrays vs ⋆ R) m ∧
      ∀ (wvec' wstk' : List (BitVec 32)) (wu' : BitVec 64) (m' : Mem 64),
        let h' := h.set_wusable wu'
        let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
        wvec'.length = 4 * h.max_vars.toNat →
        wstk'.length = h.wcap.toNat →
        WatchStackLayout h' wvec' wstk' →
        (∀ F_cur ar, SparseWatchSlicesInv F_cur h ar vs.watch_vec vs.watch_stk →
          SparseWatchSlicesInv F_cur h' ar wvec' wstk' ∧
          (∀ l < 2 * h.cur_vars.toNat,
            (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)).Sublist
              (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))) ∧
          (_lit.toNat < 2 * h.cur_vars.toNat → (_cref &&& 0xC0000000#32) = 0#32 →
            ((arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec _lit.toNat)
                (watchSize vs.watch_vec _lit.toNat)).map (·.2.toNat)).Nodup →
            ∀ pr ∈ arenaWatchLargePairs wstk' (watchOff wvec' _lit.toNat)
                (watchSize wvec' _lit.toNat), pr.2 ≠ _cref)) →
        (Eq (h'.At hp) ⋆ ArrSet h' unwatchLargeArrays vs' ⋆ R) m' →
        Q () m'

public theorem unwatchLargeSpec_xfree : Spec.XFree unwatchLargeSpec := by xfree

/-! ## 7. `kissat_new_clause` (`6` Arrays) -/

/-- Capacity and array-length bounds for `newClauseArrays` (`6` arrays). -/
public structure NewClauseLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat

/-- Small-footprint (`6`-array) specification of `kissat_new_clause`. -/
@[expose] public def newClauseSpec : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, len, _glue, _red, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      NewClauseLengthsOk h vs ∧
      h.dense_mode = 0#64 ∧
      ArenaClausesInv F_cur h vs.arena ∧
      ArenaVarsNodup h vs.arena ∧
      SparseWatchesInv F_cur h vs.arena vs.watch_vec vs.watch_stk ∧
      len.toNat ≤ h.max_vars.toNat ∧
      (2 ≤ len.toNat →
        (∀ l ∈ (vs.tmp_lits.take len.toNat).map BitVec.toNat, l < 2 * h.cur_vars.toNat) ∧
        ((vs.tmp_lits.take len.toNat).map fun x => x.toNat / 2).Nodup ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.tmp_lits.take len.toNat).map BitVec.toNat))) ∧
      (Eq (h.At hp) ⋆ ArrSet h newClauseArrays vs ⋆ R) m ∧
      if len.toNat < 2 then Q (0xFFFFFFFF#64, ()) m
      else if len.toNat = 2 then
        ∀ (r wlen' wu' nb' : BitVec 64) (flags' wvec' wstk' wsort' : List (BitVec 32))
          (m' : Mem 64),
          let h' := newClauseBinHdr h wlen' wu' nb'
          let vs' := { vs with
            flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
          (r = 0xFFFFFFFF#64 ∨ r = 0xFFFFFFFE#64) →
          NewClauseLengthsOk h' vs' →
          SparseWatchesInv F_cur h' vs.arena wvec' wstk' →
          (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrays vs' ⋆ R) m' →
          Q (r, ()) m'
      else
        ∀ (r alen' wlen' wu' fred' ni' nr' : BitVec 64)
          (ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
          let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
          let vs' := { vs with
            arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
          (r = 0xFFFFFFFF#64 ∨ r = h.arena_len) →
          NewClauseLengthsOk h' vs' →
          ArenaClausesInv F_cur h' ar' →
          ArenaVarsNodup h' ar' →
          SparseWatchesInv F_cur h' ar' wvec' wstk' →
          (∀ ref ∈ arenaClauseRefs h vs.arena,
            ref ∈ arenaClauseRefs h' ar' ∧
            arenaClauseGarb ar' ref = arenaClauseGarb vs.arena ref ∧
            arenaClauseLits ar' ref = arenaClauseLits vs.arena ref) →
          (r = h.arena_len →
            alen'.toNat = h.arena_len.toNat + 3 + len.toNat ∧
            h.arena_len.toNat ∈ arenaClauseRefs h' ar' ∧
            arenaClauseGarb ar' h.arena_len.toNat = false ∧
            arenaClauseLits ar' h.arena_len.toNat =
              (vs.tmp_lits.take len.toNat).map BitVec.toNat) →
          (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrays vs' ⋆ R) m' →
          Q (r, ()) m'

public theorem newClauseSpec_xfree : Spec.XFree newClauseSpec := by xfree

end LeanQbe.T.Examples.Kissat.Proofs.Learn
