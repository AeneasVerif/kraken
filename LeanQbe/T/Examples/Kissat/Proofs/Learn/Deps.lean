/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps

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

namespace LeanQbe.T.Examples.Kissat.Spec.Learn

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce

public theorem detNewLevel_zero (chronoLevels jump : BitVec 64) :
    detNewLevel 0#64 chronoLevels jump = 0#64 := rfl

public theorem detNewLevel_bounds {curLevel chronoLevels jump : BitVec 64}
    (hpos : 0 < curLevel.toNat) (hlt : jump.toNat < curLevel.toNat) :
    jump.toNat ≤ (detNewLevel curLevel chronoLevels jump).toNat ∧
    (detNewLevel curLevel chronoLevels jump).toNat < curLevel.toNat := by
  have hne : curLevel ≠ 0#64 := fun h => by subst h; simp at hpos
  have hback : (curLevel - 1#64).toNat = curLevel.toNat - 1 := by
    have := curLevel.isLt; bv_omega
  unfold detNewLevel
  simp only [hne, ↓reduceIte]
  split
  · exact ⟨Nat.le_refl _, hlt⟩
  · split
    · rw [hback]; omega
    · exact ⟨Nat.le_refl _, hlt⟩

public theorem ArenaClausesInv.toStruct {F_cur : List (List Nat)} {h : FullHdr}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur h ar) : ArenaStructInv h ar :=
  ⟨ha.len_ok, ha.refs_wf, ha.shrk_term, ha.lits_lt⟩

namespace EagerSubsumeArenaRel

public theorem refl (h : FullHdr) (vals : List (BitVec 8)) (lvl rsns ar : List (BitVec 32)) :
    EagerSubsumeArenaRel h vals lvl rsns ar ar :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ ht => ht, fun _ _ hg => hg, fun _ _ hg _ => hg⟩

public theorem trans {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns a1 a2 a3 : List (BitVec 32)}
    (h12 : EagerSubsumeArenaRel h vals lvl rsns a1 a2)
    (h23 : EagerSubsumeArenaRel h vals lvl rsns a2 a3) :
    EagerSubsumeArenaRel h vals lvl rsns a1 a3 where
  ar_len := h23.ar_len.trans h12.ar_len
  refs_eq := h23.refs_eq.trans h12.refs_eq
  shrk_eq r hr := (h23.shrk_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.shrk_eq r hr)
  next_eq r hr := (h23.next_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.next_eq r hr)
  srch_eq r hr := (h23.srch_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.srch_eq r hr)
  size_eq r hr := (h23.size_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.size_eq r hr)
  lits_eq r hr := (h23.lits_eq r (h12.refs_eq.symm ▸ hr)).trans (h12.lits_eq r hr)
  shrk_term_pres t ht hEq := h23.shrk_term_pres t ht (h12.shrk_term_pres t ht hEq)
  garb_mono r hr hg := h12.garb_mono r hr (h23.garb_mono r (h12.refs_eq.symm ▸ hr) hg)
  active_rsn_live r hr hg hex :=
    h23.active_rsn_live r (h12.refs_eq.symm ▸ hr) (h12.active_rsn_live r hr hg hex)
      (h12.lits_eq r hr ▸ hex)

public theorem preserve_arenaClausesInv {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns ar ar' : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h ar) (hr : EagerSubsumeArenaRel h vals lvl rsns ar ar') :
    ArenaClausesInv F_cur h ar' where
  len_ok := ha.len_ok
  refs_wf r hrm := by
    rw [hr.refs_eq] at hrm
    rw [hr.size_eq r hrm, hr.next_eq r hrm]
    exact ha.refs_wf r hrm
  shrk_term r hrm hsh := by
    rw [hr.refs_eq] at hrm
    rw [hr.shrk_eq r hrm] at hsh
    obtain ⟨t, ht1, ht2, ht3⟩ := ha.shrk_term r hrm hsh
    exact ⟨t, hr.size_eq r hrm ▸ ht1, ht2, hr.shrk_term_pres t ht2 ht3⟩
  lits_lt r hrm hng := by
    rw [hr.refs_eq] at hrm
    rw [hr.lits_eq r hrm]
    exact ha.lits_lt r hrm (hr.garb_mono r hrm hng)
  entails r hrm hng := by
    rw [hr.refs_eq] at hrm
    rw [hr.lits_eq r hrm]
    exact ha.entails r hrm (hr.garb_mono r hrm hng)

public theorem preserve_arenaVarsNodup {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar ar' : List (BitVec 32)}
    (hnd : ArenaVarsNodup h ar) (hr : EagerSubsumeArenaRel h vals lvl rsns ar ar') :
    ArenaVarsNodup h ar' := by
  intro r hrm hng
  rw [hr.refs_eq] at hrm
  rw [hr.lits_eq r hrm]
  exact hnd r hrm (hr.garb_mono r hrm hng)

end EagerSubsumeArenaRel

public theorem oneLitArrays_nodup : oneLitArrays.Nodup := by decide

public theorem learnClauseArrays_nodup : learnClauseArrays.Nodup := by decide

public theorem reduceArrays_subset_learnClause : reduceArrays ⊆ learnClauseArrays := by decide

public theorem LearnSparseCoreInvW.toReduce {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hc : LearnSparseCoreInvW F0 F_cur h vs) (hll : LastLearnedWf h vs.arena vs.last_learned) :
    ReduceSparseCoreInvW F0 F_cur h vs :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches, hll,
   hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff,
   hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
   hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
   hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt,
   hc.reason_inv, hc.reason_lit_mem⟩

public theorem ReduceSparseCoreInvW.toLearnSparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs) :
    LearnSparseCoreInvW F0 F_cur h vs :=
  { ext_sound := hc.ext_sound
    inconsistent_sound := hc.inconsistent_sound
    dense_zero := hc.dense_zero
    arena := hc.arena
    arena_nodup := hc.arena_nodup
    watches := hc.watches
    cur_level_le := hc.cur_level_le
    trail_lits_lt := hc.trail_lits_lt
    trail_vars_nodup := hc.trail_vars_nodup
    vals_domain := hc.vals_domain
    vals_neg_iff := hc.vals_neg_iff
    trail_vals_true := hc.trail_vals_true
    vals_pos_on_trail := hc.vals_pos_on_trail
    vals_lvl_le := hc.vals_lvl_le
    dec_earliest := hc.dec_earliest
    levels_inhabited := hc.levels_inhabited
    vals_level0_sound := hc.vals_level0_sound
    trail_pos_inv := hc.trail_pos_inv
    vals_level0_rsn_none := hc.vals_level0_rsn_none
    frame_trail_lt := hc.frame_trail_lt
    frame_trail_mono := hc.frame_trail_mono
    frame_trail_before_lt := hc.frame_trail_before_lt
    reason_inv_below := fun idx hi _ hne => hc.reason_inv idx hi hne
    reason_lit_mem_below := fun idx hi _ hne hlg => hc.reason_lit_mem idx hi hne hlg
    reason_inv := hc.reason_inv
    reason_lit_mem := hc.reason_lit_mem }

public theorem LearnClauseSparseInvW.toReduceInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) :
    ReduceInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toReduceLengthsOk, hi.core, hi.frame_dec_ok, hi.first_red_ok⟩

end LeanQbe.T.Examples.Kissat.Spec.Learn

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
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

/-- Exact `13`-array footprint of `kissat_assign_at_level`. -/
@[expose] public def assignLvlArrays : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

/-- Exact `3`-array footprint of `kissat_defrag_vectors` and `kissat_push_watch`. -/
@[expose] public def watchSortArrays : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort]

/-- Exact `2`-array footprint of `kissat_unwatch_large`. -/
@[expose] public def unwatchLargeArrays : List ArrayFieldTag :=
  [.watch_vec, .watch_stk]

/-- Exact `7`-array footprint of `kissat_new_clause`. -/
@[expose] public def newClauseArrays : List ArrayFieldTag :=
  [.flags, .watch_vec, .arena, .watch_stk, .wsort, .tmp_lits, .glue_used]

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

/-- Exact `FullHdr` update of `kissat_assign_at_level` (`InvHelpers` core view). -/
@[expose] public noncomputable def assignLvlHdr (h : FullHdr)
    (alvl : BitVec 32) (unass' : BitVec 64) : FullHdr :=
  ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    (if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed)

/-- Full `FullHdr` update of `kissat_assign_at_level` including VMTF/VSIDS deactivation scalars. -/
@[expose] public noncomputable def assignLvlDeactHdr (h : FullHdr)
    (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64) : FullHdr :=
  (((((((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed
    unfl').set_q_search_idx qsi').set_q_search_stamp qss').set_q_first qf').set_q_last
    ql').set_heap_len hl'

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

/-! ## 5. `kissat_assign_at_level` (`13` Arrays) -/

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
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat

/-- Exact `ArrVals` update of `kissat_assign_at_level` (`InvHelpers` core view). -/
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

/-- Full `ArrVals` update of `kissat_assign_at_level` including VMTF/VSIDS deactivation arrays. -/
@[expose] public def assignLvlDeactArrVals (h : FullHdr) (vs : ArrVals)
    (lit rsn alvl : BitVec 32) (flags' qp' qn' hp' ps' : List (BitVec 32))
    (phases' : List (BitVec 8)) : ArrVals :=
  { assignLvlArrVals h vs lit rsn alvl flags' phases' with
    q_prev := qp', q_next := qn', heap := hp', pos := ps' }

private theorem sparseWatchSliceOk_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p rem)
    (hcv : h'.cur_vars = h.cur_vars := by rfl)
    (hal : h'.arena_len = h.arena_len := by rfl) :
    SparseWatchSliceOk F_cur h' ar wstk lit p rem := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    simp only [arenaClauseRefs, hal]
  induction hs with
  | empty => exact .empty
  | bin hw0 hbit hne hlt hent _ ih =>
    exact .bin hw0 hbit hne (hcv ▸ hlt) hent ih
  | large hw0 hcref hbit hlt hmem _ ih =>
    exact .large hw0 hcref hbit hlt (hrefs ▸ hmem) ih

/-- Transfer `LearnSparseCoreInvW` from `assignLvlHdr`/`assignLvlArrVals` to
`assignLvlDeactHdr`/`assignLvlDeactArrVals`. -/
public theorem learnSparse_of_assignLvlDeact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lit rsn alvl : BitVec 32}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hw : LearnSparseCoreInvW F0 F_cur (assignLvlHdr h alvl unass')
      (assignLvlArrVals h vs lit rsn alvl flags' phases')) :
    LearnSparseCoreInvW F0 F_cur (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl')
      (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero
    arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
      hw.arena.lits_lt, hw.arena.entails⟩
    arena_nodup := hw.arena_nodup
    watches := ⟨hw.watches.bounds, hw.watches.pos_off, hw.watches.disjoint,
      hw.watches.no_sentinel,
      fun l hl => sparseWatchSliceOk_congr_hdr (hw.watches.slices l hl),
      hw.watches.srch_ok, hw.watches.large_pairs_ok⟩
    cur_level_le := hw.cur_level_le
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail
    vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt
    reason_inv_below := hw.reason_inv_below
    reason_lit_mem_below := hw.reason_lit_mem_below
    reason_inv := hw.reason_inv
    reason_lit_mem := hw.reason_lit_mem }

/-- Small-footprint (`13`-array) specification of `kissat_assign_at_level`. -/
@[expose] public def assignAtLevelSpec : Spec [i64, i32, i32, i32] [] :=
  fun (hp, lit, rsn, alvl, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      AssignLvlLengthsOk h vs ∧
      (Eq (h.At hp) ⋆ ArrSet h assignLvlArrays vs ⋆ R) m ∧
      if h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
          vs.values[lit.toNat]?.getD 0#8 ≠ 0#8 then
        Q () m
      else
        ∀ (unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64)
          (flags' qp' qn' hp' ps' : List (BitVec 32)) (phases' : List (BitVec 8))
          (m' : Mem 64),
          flags'.length = h.max_vars.toNat →
          phases'.length = h.max_vars.toNat →
          qp'.length = h.max_vars.toNat →
          qn'.length = h.max_vars.toNat →
          hp'.length = h.max_vars.toNat →
          ps'.length = h.max_vars.toNat →
          (alvl ≠ 0#32 →
            unfl' = h.unflushed ∧ qsi' = h.q_search_idx ∧ qss' = h.q_search_stamp ∧
            qf' = h.q_first ∧ ql' = h.q_last ∧ hl' = h.heap_len ∧
            qp' = vs.q_prev ∧ qn' = vs.q_next ∧ hp' = vs.heap ∧ ps' = vs.pos) →
          let h' := assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl'
          let vs' := assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases'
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

/-! ## 7. `kissat_new_clause` (`7` Arrays) -/

/-- Capacity and array-length bounds for `newClauseArrays` (`7` arrays). -/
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
  glue_used_len : vs.glue_used.length = 64

/-- Small-footprint (`7`-array) specification of `kissat_new_clause`. -/
@[expose] public def newClauseSpec : Spec [i64, i32, i32, .bool] [i64] :=
  fun (hp, len, _glue, red, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      NewClauseLengthsOk h vs ∧
      red = true ∧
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
        ∀ (r wlen' wu' nb' : BitVec 64)
          (flags' wvec' wstk' wsort' gu' : List (BitVec 32)) (m' : Mem 64),
          let h' := newClauseBinHdr h wlen' wu' nb'
          let vs' := { vs with
            flags := flags', watch_vec := wvec', watch_stk := wstk',
            wsort := wsort', glue_used := gu' }
          (r = 0xFFFFFFFF#64 ∨ r = 0xFFFFFFFE#64) →
          NewClauseLengthsOk h' vs' →
          SparseWatchesInv F_cur h' vs.arena wvec' wstk' →
          gu'[23]? = vs.glue_used[23]? →
          (Eq (h'.At hp) ⋆ ArrSet h' newClauseArrays vs' ⋆ R) m' →
          Q (r, ()) m'
      else
        ∀ (r alen' wlen' wu' fred' ni' nr' : BitVec 64)
          (flags' ar' wvec' wstk' wsort' gu' : List (BitVec 32)) (m' : Mem 64),
          let h' := newClauseLargeHdr h alen' wlen' wu' fred' ni' nr'
          let vs' := { vs with
            flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
            wsort := wsort', glue_used := gu' }
          (r = 0xFFFFFFFF#64 ∨ r = h.arena_len) →
          NewClauseLengthsOk h' vs' →
          flags' = vs.flags →
          gu' = vs.glue_used →
          ArenaClausesInv F_cur h' ar' →
          ArenaVarsNodup h' ar' →
          SparseWatchesInv F_cur h' ar' wvec' wstk' →
          (FirstReducibleOk h vs.arena → FirstReducibleOk h' ar') →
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
