/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.InvHelpers
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared State Packages & Callee Wrappers for `Proofs.Reduce` (`Proofs.Reduce.CallHelpers`)

Provides:
1. `ArrSet` carve/merge and `FullHdr.At` `switched`-cell split helpers.
2. `PurgeSt` (state package for `kissat_reduce_purge`) with callee wrappers for `kissat_backtrack`,
   `kissat_search_propagate`, `kissat_mark_reason_clauses`, `kissat_sparse_collect`, and
   `kissat_arena_next`.
3. `RedSt` & `RedEndSt` (state packages for `kissat_reduce`) with callee wrappers for all
   `kissat_reduce` callees (`backtrack`, `search_propagate`, `compacting`, `tier_limits`,
   `mark_reason_clauses`, `arena_next`, `sort_reducibles`, `sparse_collect`, `compact`,
   `set_watermark`, `classify`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Reduce

/-! ## 1. `FullHdr.switched` Cell Split & `ArrSet` Carve Helpers -/

private theorem sep_eq_mp {P Q : Mem 64 → Prop} {m : Mem 64} (h : P = Q) (hm : P m) : Q m :=
  h ▸ hm

private theorem core_set_red {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (rr : List (BitVec 32)) : ReduceSparseCoreInvW F0 F_cur h (vs.set .red_refs rr) :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches,
   hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
   hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
   hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
   hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
   hc.reason_lit_mem⟩

private theorem core_set_scratch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (sb : List (BitVec 32)) : ReduceSparseCoreInvW F0 F_cur h (vs.set .scratch_buf sb) :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches,
   hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
   hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
   hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
   hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
   hc.reason_lit_mem⟩

/-- Exact splitting of `Eq (h.At hp)` exposing `cell64 (hp + 560#64) h.switched` for
`Spec.Config.wmSetSpec` (`init = false`). -/
public theorem fullHdr_eq_switched_sep (hp : BitVec 64) (h : FullHdr) :
    Eq (h.At hp) =
      (cell64 (hp + 560#64) h.switched ⋆
        (bytes hp ((FullHdr.toBytes h).take 560) ⋆
         bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568))) := by
  change bytes hp (FullHdr.toBytes h) = _
  rw [bytes_slice hp (FullHdr.toBytes h) 560 8
    (by rw [FullHdr.toBytes_length]; decide)
    (by rw [FullHdr.toBytes_length]; decide), FullHdr.slice_switched]
  rfl

/-- Exact `5`-array footprint of `Spec.Collect.markReasonsSpec`. -/
@[expose] public def markReasonArrays : List ArrayFieldTag :=
  [.trail, .level, .reason, .frame_trail, .arena]

/-- Exact `3`-array footprint of `Spec.Reduce.sortReduciblesSpec`. -/
@[expose] public def sortRedArrays : List ArrayFieldTag :=
  [.arena, .red_refs, .scratch_buf]

public theorem markReasonArrays_nodup : markReasonArrays.Nodup := by decide
public theorem sortRedArrays_nodup : sortRedArrays.Nodup := by decide
public theorem markReasonArrays_subset_purge : markReasonArrays ⊆ reducePurgeArrays := by decide
public theorem markReasonArrays_subset_reduce : markReasonArrays ⊆ reduceArrays := by decide
public theorem sortRedArrays_subset_reduce : sortRedArrays ⊆ reduceArrays := by decide
public theorem compactArrs_subset_reduce : compactArrs ⊆ reduceArrays := by decide

/-- Carve a `Nodup` sub-footprint `sub ⊆ as` out of `ArrSet h as vs` and restore it after a call
that preserves `h.CfgEq h'` and leaves arrays outside `sub` unchanged. -/
public theorem arrSet_carve_mem {h : FullHdr} {as sub : List ArrayFieldTag} {vs : ArrVals}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hm : (P ⋆ ArrSet h as vs ⋆ R) m) :
    (P ⋆ ArrSet h sub vs ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub] at hm
  simp only [sep_assoc] at hm ⊢
  exact hm

public theorem arrSet_merge_mem {h h' : FullHdr} {as sub : List ArrayFieldTag} {vs vs' : ArrVals}
    {P R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hcfg : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : (P ⋆ ArrSet h' sub vs' ⋆ (ArrSet h (as.filter (· ∉ sub)) vs ⋆ R)) m') :
    (P ⋆ ArrSet h' as vs' ⋆ R) m' := by
  have hrem : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact (ArrSet.congr_vals fun a ha => hun a (by simp at ha; exact ha.2)).symm
  rw [hrem] at hm'
  rw [ArrSet.carve sub hsub hnd_as hnd_sub]
  simp only [sep_assoc] at hm' ⊢
  exact hm'

private theorem purgeMem_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ reducePurgeArrays) (hnd : sub.Nodup)
    (hm : (ReducePurgeMem hp h ext vs ⋆ R) m) :
    ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (reducePurgeArrays.filter (· ∉ sub)) vs ⋆ R)) m := by
  unfold ReducePurgeMem at hm
  exact arrSet_carve_mem hsub reducePurgeArrays_nodup hnd (sep_eq_mp (by ac_rfl) hm)

private theorem purgeMem_merge {hp : BitVec 64} {h h' : FullHdr} {ext' : List (BitVec 64)}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ reducePurgeArrays) (hnd : sub.Nodup)
    (hcfg : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext') ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (reducePurgeArrays.filter (· ∉ sub)) vs ⋆ R)) m') :
    (ReducePurgeMem hp h' ext' vs' ⋆ R) m' := by
  have h1 := arrSet_merge_mem hsub reducePurgeArrays_nodup hnd hcfg hun hm'
  unfold ReducePurgeMem; exact sep_eq_mp (by ac_rfl) h1

private theorem reduceMem_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ reduceArrays) (hnd : sub.Nodup)
    (hm : (RedWorkMem hp h ext vs ⋆ R) m) :
    ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (reduceArrays.filter (· ∉ sub)) vs ⋆ R)) m := by
  unfold RedWorkMem at hm
  exact arrSet_carve_mem hsub reduceArrays_nodup hnd (sep_eq_mp (by ac_rfl) hm)

private theorem reduceMem_merge {hp : BitVec 64} {h h' : FullHdr} {ext' : List (BitVec 64)}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (sub : List ArrayFieldTag) (hsub : sub ⊆ reduceArrays) (hnd : sub.Nodup)
    (hcfg : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext') ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (reduceArrays.filter (· ∉ sub)) vs ⋆ R)) m') :
    (RedWorkMem hp h' ext' vs' ⋆ R) m' := by
  have h1 := arrSet_merge_mem hsub reduceArrays_nodup hnd hcfg hun hm'
  unfold RedWorkMem; exact sep_eq_mp (by ac_rfl) h1

public theorem reducePurgeMem_extract_arena {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ReducePurgeMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (reducePurgeArrays.erase .arena) vs ⋆ R)) m := by
  unfold ReducePurgeMem at hm
  rw [ArrSet.extract (a := .arena) (by decide)] at hm
  change ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    (array (t := i32) h.arena vs.arena ⋆
      ArrSet h (reducePurgeArrays.erase .arena) vs)) ⋆ R) m at hm
  exact sep_eq_mp (by ac_rfl) hm

public theorem reducePurgeMem_insert_arena {hp : BitVec 64} {h h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {ar' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (reducePurgeArrays.erase .arena) vs ⋆ R)) m') :
    (ReducePurgeMem hp h' ext (vs.set .arena ar') ⋆ R) m' := by
  have har_ptr : h'.arena = h.arena := congrArg FullHdrCfg.arena hcfg
  have hrem : ArrSet h (reducePurgeArrays.erase .arena) vs =
      ArrSet h' (reducePurgeArrays.erase .arena) (vs.set .arena ar') := by
    rw [ArrSet.congr_hdr hcfg]
    exact (ArrSet.set_of_not_mem (a := .arena) (by decide) ar').symm
  rw [← har_ptr, hrem] at hm'
  unfold ReducePurgeMem
  rw [ArrSet.extract (a := .arena) (by decide)]
  change ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    (array (t := i32) h'.arena ar' ⋆
      ArrSet h' (reducePurgeArrays.erase .arena) (vs.set .arena ar'))) ⋆ R) m'
  exact sep_eq_mp (by ac_rfl) hm'

public theorem reduceMem_extract_arena_red {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RedWorkMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (reduceArrays.filter (· ∉ [.arena, .red_refs])) vs ⋆ R)) m := by
  unfold RedWorkMem at hm
  rw [ArrSet.carve [.arena, .red_refs] (by decide) reduceArrays_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm
  exact sep_eq_mp (by ac_rfl) hm

public theorem reduceMem_insert_arena_red {hp : BitVec 64} {h h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {ar' rr' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} (hcfg : h.CfgEq h')
    (hm' : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.red_refs rr' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (reduceArrays.filter (· ∉ [.arena, .red_refs])) vs ⋆ R)) m') :
    (RedWorkMem hp h' ext ((vs.set .arena ar').set .red_refs rr') ⋆ R) m' := by
  have har_ptr : h'.arena = h.arena := congrArg FullHdrCfg.arena hcfg
  have hrr_ptr : h'.red_refs = h.red_refs := congrArg FullHdrCfg.red_refs hcfg
  let vs' := (vs.set .arena ar').set .red_refs rr'
  have hrem : ArrSet h (reduceArrays.filter (· ∉ [.arena, .red_refs])) vs =
      ArrSet h' (reduceArrays.filter (· ∉ [.arena, .red_refs])) vs' := by
    rw [ArrSet.congr_hdr hcfg]
    exact (ArrSet.congr_vals fun a ha => by
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, not_or,
        decide_eq_true_eq] at ha
      dsimp only [vs']
      cases a <;> first | exact absurd rfl ha.2.1 | exact absurd rfl ha.2.2 | rfl).symm
  rw [← har_ptr, ← hrr_ptr, hrem] at hm'
  unfold RedWorkMem
  rw [ArrSet.carve [.arena, .red_refs] (by decide) reduceArrays_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp]
  exact sep_eq_mp (by ac_rfl) hm'

/-! ## 2. Length Projections & Rebuilds for Upstream Callees -/

public theorem backtrackLengths_of_purge {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) : BacktrackLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt, cur_vars_le := hl.cur_vars_le
    trail_end_le := hl.trail_end_le, propagated_le := hl.propagated_le
    values_len := hl.values_len, flags_len := hl.flags_len, level_len := hl.level_len
    reason_len := hl.reason_len, trail_len := hl.trail_len, trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len, phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len, heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len, q_stamp_len := hl.q_stamp_len, score_len := hl.score_len }

public theorem propSearchLengths_of_purge {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) : PropSearchLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt, arena_cap_lt := hl.arena_cap_lt, wcap_lt := hl.wcap_lt
    delayed_cap_lt := hl.delayed_cap_lt, cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le, wlen_le := hl.wlen_le
    trail_end_le := hl.trail_end_le, propagated_le := hl.propagated_le
    values_len := hl.values_len, flags_len := hl.flags_len, level_len := hl.level_len
    reason_len := hl.reason_len, trail_len := hl.trail_len, trail_pos_len := hl.trail_pos_len
    watch_vec_len := hl.watch_vec_len, arena_len_arr := hl.arena_len_arr
    watch_stk_len := hl.watch_stk_len, phases_len := hl.phases_len
    q_prev_len := hl.q_prev_len, q_next_len := hl.q_next_len, q_stamp_len := hl.q_stamp_len
    heap_len_arr := hl.heap_len_arr, pos_len := hl.pos_len, score_len := hl.score_len
    wsort_len := hl.wsort_len, delayed_len_arr := hl.delayed_len_arr
    glue_used_len := hl.glue_used_len }

public theorem sparseCollectLengths_of_purge {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) : SparseCollectLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt, arena_cap_lt := hl.arena_cap_lt, wcap_lt := hl.wcap_lt
    delayed_cap_lt := hl.delayed_cap_lt, scratch_cap_lt := hl.scratch_cap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le, wlen_le := hl.wlen_le
    trail_end_le := hl.trail_end_le, propagated_le := hl.propagated_le
    values_len := hl.values_len, flags_len := hl.flags_len, level_len := hl.level_len
    reason_len := hl.reason_len, trail_len := hl.trail_len, trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len
    watch_vec_len := hl.watch_vec_len, arena_len_arr := hl.arena_len_arr
    watch_stk_len := hl.watch_stk_len, phases_len := hl.phases_len
    phases_target_len := hl.phases_target_len, phases_best_len := hl.phases_best_len
    q_prev_len := hl.q_prev_len, q_next_len := hl.q_next_len, q_stamp_len := hl.q_stamp_len
    heap_len_arr := hl.heap_len_arr, pos_len := hl.pos_len, score_len := hl.score_len
    wsort_len := hl.wsort_len, last_learned_len := hl.last_learned_len
    scratch_buf_len := hl.scratch_buf_len }

public theorem purgeLengths_of_backtrack {h h' : FullHdr} {vs vs' : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hcfg : h.CfgEq h')
    (hbl : BacktrackLengthsOk h' vs') (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hun : ∀ a, a ∉ backtrackArrays → vs' a = vs a) :
    ReducePurgeLengthsOk h' vs' := by
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  exact
    { max_vars_lt := hbl.max_vars_lt, arena_cap_lt := hac ▸ hl.arena_cap_lt
      wcap_lt := hwc ▸ hl.wcap_lt, delayed_cap_lt := hdc ▸ hl.delayed_cap_lt
      scratch_cap_lt := hsc ▸ hl.scratch_cap_lt, cur_vars_le := hbl.cur_vars_le
      arena_len_le := hal ▸ hac ▸ hl.arena_len_le, wlen_le := hwl ▸ hwc ▸ hl.wlen_le
      trail_end_le := hbl.trail_end_le, propagated_le := hbl.propagated_le
      values_len := hbl.values_len, flags_len := hbl.flags_len, level_len := hbl.level_len
      reason_len := hbl.reason_len, trail_len := hbl.trail_len
      trail_pos_len := hbl.trail_pos_len, frame_trail_len := hbl.frame_trail_len
      watch_vec_len := by
        rw [show vs'.watch_vec = vs.watch_vec from hun .watch_vec (by decide), hmx]
        exact hl.watch_vec_len
      arena_len_arr := by
        rw [show vs'.arena = vs.arena from hun .arena (by decide), hac]
        exact hl.arena_len_arr
      watch_stk_len := by
        rw [show vs'.watch_stk = vs.watch_stk from hun .watch_stk (by decide), hwc]
        exact hl.watch_stk_len
      phases_len := by
        rw [show vs'.phases = vs.phases from hun .phases (by decide), hmx]
        exact hl.phases_len
      phases_target_len := hbl.phases_target_len, phases_best_len := hbl.phases_best_len
      heap_len_arr := hbl.heap_len_arr, pos_len := hbl.pos_len
      q_prev_len := by
        rw [show vs'.q_prev = vs.q_prev from hun .q_prev (by decide), hmx]
        exact hl.q_prev_len
      q_next_len := by
        rw [show vs'.q_next = vs.q_next from hun .q_next (by decide), hmx]
        exact hl.q_next_len
      q_stamp_len := hbl.q_stamp_len
      wsort_len := by
        rw [show vs'.wsort = vs.wsort from hun .wsort (by decide), hmx]
        exact hl.wsort_len
      score_len := hbl.score_len
      glue_used_len := by
        rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
        exact hl.glue_used_len
      last_learned_len := by
        rw [show vs'.last_learned = vs.last_learned from hun .last_learned (by decide)]
        exact hl.last_learned_len
      delayed_len_arr := by
        rw [show vs'.delayed = vs.delayed from hun .delayed (by decide), hdc]
        exact hl.delayed_len_arr
      scratch_buf_len := by
        rw [show vs'.scratch_buf = vs.scratch_buf from hun .scratch_buf (by decide), hsc]
        exact hl.scratch_buf_len }

public theorem purgeLengths_of_propSearch {h h' : FullHdr} {vs vs' : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hcfg : h.CfgEq h')
    (hpl : PropSearchLengthsOk h' vs') (hun : ∀ a, a ∉ propSearchArrays → vs' a = vs a) :
    ReducePurgeLengthsOk h' vs' := by
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  exact
    { max_vars_lt := hpl.max_vars_lt, arena_cap_lt := hpl.arena_cap_lt
      wcap_lt := hpl.wcap_lt, delayed_cap_lt := hpl.delayed_cap_lt
      scratch_cap_lt := hsc ▸ hl.scratch_cap_lt, cur_vars_le := hpl.cur_vars_le
      arena_len_le := hpl.arena_len_le, wlen_le := hpl.wlen_le
      trail_end_le := hpl.trail_end_le, propagated_le := hpl.propagated_le
      values_len := hpl.values_len, flags_len := hpl.flags_len, level_len := hpl.level_len
      reason_len := hpl.reason_len, trail_len := hpl.trail_len
      trail_pos_len := hpl.trail_pos_len
      frame_trail_len := by
        rw [show vs'.frame_trail = vs.frame_trail from hun .frame_trail (by decide), hmx]
        exact hl.frame_trail_len
      watch_vec_len := hpl.watch_vec_len, arena_len_arr := hpl.arena_len_arr
      watch_stk_len := hpl.watch_stk_len, phases_len := hpl.phases_len
      phases_target_len := by
        rw [show vs'.phases_target = vs.phases_target from hun .phases_target (by decide), hmx]
        exact hl.phases_target_len
      phases_best_len := by
        rw [show vs'.phases_best = vs.phases_best from hun .phases_best (by decide), hmx]
        exact hl.phases_best_len
      heap_len_arr := hpl.heap_len_arr, pos_len := hpl.pos_len
      q_prev_len := hpl.q_prev_len, q_next_len := hpl.q_next_len
      q_stamp_len := hpl.q_stamp_len, wsort_len := hpl.wsort_len, score_len := hpl.score_len
      glue_used_len := hpl.glue_used_len
      last_learned_len := by
        rw [show vs'.last_learned = vs.last_learned from hun .last_learned (by decide)]
        exact hl.last_learned_len
      delayed_len_arr := hpl.delayed_len_arr
      scratch_buf_len := by
        rw [show vs'.scratch_buf = vs.scratch_buf from hun .scratch_buf (by decide), hsc]
        exact hl.scratch_buf_len }

public theorem purgeLengths_of_sparseCollect {h h' : FullHdr} {vs vs' : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hcfg : h.CfgEq h')
    (hsl : SparseCollectLengthsOk h' vs') (hun : ∀ a, a ∉ sparseCollectArrays → vs' a = vs a) :
    ReducePurgeLengthsOk h' vs' := by
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  exact
    { max_vars_lt := hsl.max_vars_lt, arena_cap_lt := hsl.arena_cap_lt
      wcap_lt := hsl.wcap_lt, delayed_cap_lt := hdc ▸ hl.delayed_cap_lt
      scratch_cap_lt := hsl.scratch_cap_lt, cur_vars_le := hsl.cur_vars_le
      arena_len_le := hsl.arena_len_le, wlen_le := hsl.wlen_le
      trail_end_le := hsl.trail_end_le, propagated_le := hsl.propagated_le
      values_len := hsl.values_len, flags_len := hsl.flags_len, level_len := hsl.level_len
      reason_len := hsl.reason_len, trail_len := hsl.trail_len
      trail_pos_len := hsl.trail_pos_len, frame_trail_len := hsl.frame_trail_len
      watch_vec_len := hsl.watch_vec_len, arena_len_arr := hsl.arena_len_arr
      watch_stk_len := hsl.watch_stk_len, phases_len := hsl.phases_len
      phases_target_len := hsl.phases_target_len, phases_best_len := hsl.phases_best_len
      heap_len_arr := hsl.heap_len_arr, pos_len := hsl.pos_len
      q_prev_len := hsl.q_prev_len, q_next_len := hsl.q_next_len
      q_stamp_len := hsl.q_stamp_len, wsort_len := hsl.wsort_len, score_len := hsl.score_len
      glue_used_len := by
        rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]
        exact hl.glue_used_len
      last_learned_len := hsl.last_learned_len
      delayed_len_arr := by
        rw [show vs'.delayed = vs.delayed from hun .delayed (by decide), hdc]
        exact hl.delayed_len_arr
      scratch_buf_len := hsl.scratch_buf_len }

public theorem reduceLengths_of_purge_sub {h h' : FullHdr} {vs vs' : ArrVals}
    (hl : ReduceLengthsOk h vs) (hcfg : h.CfgEq h')
    (hpl' : ReducePurgeLengthsOk h' vs') (hel : h'.extend_len = h.extend_len)
    (hun : ∀ a, a ∉ reducePurgeArrays → vs' a = vs a) :
    ReduceLengthsOk h' vs' := by
  have hmx : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbv : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  exact
    { toReducePurgeLengthsOk := hpl'
      red_cap_lt := hrc ▸ hl.red_cap_lt
      extend_cap_lt := hec ▸ hl.extend_cap_lt
      extend_len_le := hel ▸ hec ▸ hl.extend_len_le
      mv_le_max := hmv ▸ hmx ▸ hl.mv_le_max
      bva_cap_eq := hbv ▸ hmx ▸ hmv ▸ hl.bva_cap_eq
      frame_dec_len := by
        rw [show vs'.frame_dec = vs.frame_dec from hun .frame_dec (by decide), hmx]
        exact hl.frame_dec_len
      walk_best_len := by
        rw [show vs'.walk_best = vs.walk_best from hun .walk_best (by decide), hmx]
        exact hl.walk_best_len
      work_stk1_len := by
        rw [show vs'.work_stk1 = vs.work_stk1 from hun .work_stk1 (by decide), hmx]
        exact hl.work_stk1_len
      work_stk2_len := by
        rw [show vs'.work_stk2 = vs.work_stk2 from hun .work_stk2 (by decide), hmx]
        exact hl.work_stk2_len
      red_refs_len := by
        rw [show vs'.red_refs = vs.red_refs from hun .red_refs (by decide), hrc]
        exact hl.red_refs_len
      extend_stk_len := by
        rw [show vs'.extend_stk = vs.extend_stk from hun .extend_stk (by decide), hec]
        exact hl.extend_stk_len }

public theorem markReasonsPre_of_purge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) (hc : ReduceSparseCoreInvW F0 F_cur h vs) :
    MarkReasonsPre h vs.trail vs.level vs.reason vs.frame_trail vs.arena := by
  intro hne
  have hcl_pos : 0 < h.cur_level.toNat :=
    Nat.zero_lt_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hmv_pos : 0 < h.max_vars.toNat := by
    have := hc.cur_level_le; have := hl.trail_end_le; have := hl.cur_vars_le; omega
  have hft1 : (vs.frame_trail[1]?.getD 0#32).toNat ≤ h.trail_end.toNat :=
    hc.frame_trail_lt 1 (by omega)
  exact ⟨by rw [hl.frame_trail_len]; omega,
    by rw [hl.frame_trail_len]; have := hl.max_vars_lt; omega, hft1,
    by rw [hl.trail_len]; exact Nat.le_trans hl.trail_end_le hl.cur_vars_le,
    by rw [hl.trail_len]; exact hl.max_vars_lt,
    by rw [hl.level_len]; exact hl.cur_vars_le,
    by rw [hl.level_len]; exact hl.max_vars_lt,
    by rw [hl.reason_len]; exact hl.cur_vars_le,
    by rw [hl.reason_len]; exact hl.max_vars_lt,
    by rw [hl.arena_len_arr]; exact hl.arena_len_le,
    by rw [hl.arena_len_arr]; exact hl.arena_cap_lt⟩

public theorem arenaOk_of_purge {h : FullHdr} {vs : ArrVals}
    (hl : ReducePurgeLengthsOk h vs) : ArenaOk h vs.arena :=
  { len_le := hl.arena_len_le
    cap := hl.arena_len_arr
    cap_lt := by have := hl.arena_cap_lt; unfold dimacsBound at this; omega }

/-! ## 3. `PurgeSt` State Package & Callee Wrappers (`kissat_reduce_purge`) -/

/-- Threaded invariant package across all phases of `kissat_reduce_purge`. -/
public structure PurgeSt (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m : Mem 64) : Prop where
  cfg_eq : h0.CfgEq h
  invW : ReducePurgeInvW F0 F_cur hp h ext vs
  cur_level_le : h.cur_level.toNat ≤ h0.cur_level.toNat
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  cur_vars_eq : h.cur_vars = h0.cur_vars
  tmp_len_eq : h.tmp_len = h0.tmp_len
  probing_eq : h.probing = h0.probing
  min_clr_len_eq : h.min_clr_len = h0.min_clr_len
  extend_len_eq : h.extend_len = h0.extend_len
  trail_pres : ReduceTrailPres h0 h vs0 vs
  glue_used23_eq : vs.glue_used[23]? = vs0.glue_used[23]?
  first_red_pres : FirstReducibleOk h0 vs0.arena → FirstReducibleOk h vs.arena
  mem : (ReducePurgeMem hp h ext vs ⋆ R) m

public theorem purgeSt_refl {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : ReducePurgeInvW F0 F_cur hp h0 ext0 vs0) (hm : (ReducePurgeMem hp h0 ext0 vs0 ⋆ R) m) :
    PurgeSt F0 F_cur hp h0 vs0 R h0 ext0 vs0 m :=
  ⟨rfl, hinv, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl,
   fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, id, hm⟩

public theorem purgeSt_toPost {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {r : BitVec 64}
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hr : r = 0#64 ∨ r = 1#64 ∨ r = 20#64) (hu : r = 20#64 → F0.Unsat)
    (hoom : r = 1#64 → h0.oom = 0#64 → h.oom = 0#64) :
    ReducePurgePost F0 F_cur hp h0 h ext vs0 vs r :=
  ⟨hst.cfg_eq, hst.invW, hr, hu, hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq,
   hst.tmp_len_eq, hst.probing_eq, hst.min_clr_len_eq, hst.extend_len_eq, hoom, hst.trail_pres,
   hst.glue_used23_eq, hst.first_red_pres⟩

public theorem purgeSt_with_unflushed {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m) (u' : BitVec 64)
    (hm' : (ReducePurgeMem hp (h.set_unflushed u') ext vs ⋆ R) m') :
    PurgeSt F0 F_cur hp h0 vs0 R (h.set_unflushed u') ext vs m' := by
  have hcfg : h.CfgEq (h.set_unflushed u') := by cases h; rfl
  refine
    ⟨hst.cfg_eq.trans hcfg,
     ⟨hst.invW.m6,
      reducePurgeLengthsOk_with_hdr hst.invW.lengths hcfg rfl rfl rfl rfl rfl,
      reduceSparseCoreInvW_with_hdr hst.invW.core rfl rfl rfl rfl rfl rfl rfl rfl⟩,
     hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq,
     hst.probing_eq, hst.min_clr_len_eq, hst.extend_len_eq,
     fun hpos => by
       dsimp only [ReduceTrailPres, FullHdr.set_unflushed] at hpos ⊢
       exact hst.trail_pres hpos,
     hst.glue_used23_eq, hst.first_red_pres, hm'⟩

public theorem purgeSt_mark_garb {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : ReasonsMarked h vs) {cref : Nat} (href : cref ∈ arenaClauseRefs h vs.arena)
    (hnr : (arenaHdr vs.arena cref &&& 0x00200000#32) = 0#32) (ag' : BitVec 64)
    (hm' : (ReducePurgeMem hp (h.set_arena_garbage ag') ext
      (vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32))) ⋆ R) m') :
    let h' := h.set_arena_garbage ag'
    let vs' := vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32))
    PurgeSt F0 F_cur hp h0 vs0 R h' ext vs' m' ∧
    ReasonsMarked h' vs' ∧ arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena := by
  intro h' vs'
  obtain ⟨hrefs, hc1, hmrk1⟩ := markGarb_preserves_core hst.invW.lengths.arena_len_le
    hst.invW.lengths.arena_len_arr hst.invW.core hmrk href hnr
  have hl1 : ReducePurgeLengthsOk h vs' :=
    reducePurgeLengthsOk_set_arena hst.invW.lengths (by simp only [List.length_set])
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hrefs_eq : arenaClauseRefs h' vs'.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; exact hrefs
  refine
    ⟨⟨hst.cfg_eq.trans hcfg,
      ⟨hst.invW.m6,
       reducePurgeLengthsOk_with_hdr hl1 hcfg rfl rfl rfl rfl rfl,
       reduceSparseCoreInvW_with_hdr hc1 rfl rfl rfl rfl rfl rfl rfl rfl⟩,
      hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq,
      hst.probing_eq, hst.min_clr_len_eq, hst.extend_len_eq,
      fun hpos => by
        dsimp only [ReduceTrailPres, h', vs', FullHdr.set_arena_garbage, ArrVals.set] at hpos ⊢
        exact hst.trail_pres hpos,
      hst.glue_used23_eq,
      fun hf0 => by
        unfold FirstReducibleOk
        rw [show h'.first_reducible = h.first_reducible from rfl, hrefs_eq]
        exact hst.first_red_pres hf0,
      hm'⟩,
     fun idx hidx => hmrk1 idx hidx,
     hrefs_eq⟩

public theorem purge_call_backtrack0 {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs}
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ h' vs' m',
      PurgeSt F0 F_cur hp h0 vs0 R h' ext vs' m' →
      h'.cur_level = 0#64 → h'.oom = h.oom → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.imm 0, ()) k) m := by
  refine wp_call_of_spec _ _ (hBt _ _ _ _ ?_)
  have hmv_pos : (0#64 : BitVec 64).toNat < h.cur_level.toNat →
      (0#64 : BitVec 64).toNat < h.max_vars.toNat := by
    intro hlt; have := hst.invW.core.cur_level_le; have := hst.invW.lengths.trail_end_le
    have := hst.invW.lengths.cur_vars_le; simp at hlt ⊢; omega
  have hm_carve := purgeMem_carve backtrackArrays backtrackArrays_subset_purge
    backtrackArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, vs,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reducePurgeArrays.filter (· ∉ backtrackArrays)) vs ⋆ R,
    backtrackLengths_of_purge hst.invW.lengths, hst.invW.core,
    Nat.zero_le _, hmv_pos, sep_eq_mp (by ac_rfl) hm_carve, fun h' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (ReducePurgeMem hp h' ext vs' ⋆ R) m' :=
    purgeMem_merge backtrackArrays backtrackArrays_subset_purge backtrackArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hpst.cur_level_eq)
  have hst' : PurgeSt F0 F_cur hp h0 vs0 R h' ext vs' m' :=
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hst.invW.m6,
      purgeLengths_of_backtrack hst.invW.lengths hpst.cfg_eq hpst.lengths hpst.arena_len_eq
        hpst.wlen_eq hpst.unowned_eq,
      hpst.core⟩,
     by rw [hcl0]; exact Nat.zero_le _,
     hpst.fuel_eq ▸ hst.fuel_le, hpst.cur_vars_eq.trans hst.cur_vars_eq,
     hpst.tmp_len_eq.trans hst.tmp_len_eq, hpst.probing_eq.trans hst.probing_eq,
     hpst.min_clr_len_eq.trans hst.min_clr_len_eq, hpst.extend_len_eq.trans hst.extend_len_eq,
     fun hpos => by rw [hcl0] at hpos; simp at hpos,
     (congrArg (·[23]?) (hpst.unowned_eq .glue_used (by decide))).trans hst.glue_used23_eq,
     fun hf0 => by
       have har : vs'.arena = vs.arena := hpst.unowned_eq .arena (by decide)
       unfold FirstReducibleOk arenaClauseRefs
       rw [hpst.first_reducible_eq, hpst.arena_len_eq, har]
       exact hst.first_red_pres hf0,
     hm_back⟩
  exact hcont h' vs' m' hst' hcl0 hpst.oom_eq

public theorem purge_call_propagate0 {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m) (hcl0 : h.cur_level = 0#64)
    (hcont : ∀ r h' ext' vs' m',
      PurgeSt F0 F_cur hp h0 vs0 R h' ext' vs' m' →
      h'.cur_level = 0#64 →
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 0#64 → h.oom = 0#64 → h'.oom = 0#64) →
      (r = 1#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hProp _ _ _ _ ?_)
  have hm_carve := purgeMem_carve propSearchArrays propSearchArrays_subset_purge
    propSearchArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (reducePurgeArrays.filter (· ∉ propSearchArrays)) vs ⋆ R,
    hst.invW.m6, propSearchLengths_of_purge hst.invW.lengths, hst.invW.core,
    sep_eq_mp (by ac_rfl) hm_carve, fun r h' ext' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (ReducePurgeMem hp h' ext' vs' ⋆ R) m' :=
    purgeMem_merge propSearchArrays propSearchArrays_subset_purge propSearchArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have hcl0' : h'.cur_level = 0#64 := hpst.cur_level_eq.trans hcl0
  have hst' : PurgeSt F0 F_cur hp h0 vs0 R h' ext' vs' m' :=
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hpst.m6,
      purgeLengths_of_propSearch hst.invW.lengths hpst.cfg_eq hpst.lengths hpst.unowned_eq,
      hpst.core⟩,
     by rw [hcl0']; exact Nat.zero_le _,
     Nat.le_trans hpst.fuel_le hst.fuel_le, hpst.cur_vars_eq.trans hst.cur_vars_eq,
     hpst.tmp_len_eq.trans hst.tmp_len_eq, hpst.probing_eq.trans hst.probing_eq,
     hpst.min_clr_len_eq.trans hst.min_clr_len_eq, hpst.extend_len_eq.trans hst.extend_len_eq,
     fun hpos => by rw [hcl0'] at hpos; simp at hpos,
     hpst.glue_used23_eq.trans hst.glue_used23_eq,
     fun hf0 => by
       unfold FirstReducibleOk
       rw [hpst.first_reducible_eq, hpst.arena_refs_eq]
       exact hst.first_red_pres hf0,
     hm_back⟩
  exact hcont r h' ext' vs' m' hst' hcl0' hpst.values_pres hpst.ret_cases
    (fun hr0 => (hpst.on_0 hr0).2) (fun hr1 => hpst.on_1_root hr1 hcl0)

public theorem purge_call_mark_reasons {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {set_flag : Bool} {k : Tup Val [] → Expr Val Cont rs}
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ vs' m',
      PurgeSt F0 F_cur hp h0 vs0 R h ext vs' m' →
      (set_flag = true → ReasonsMarked h vs') → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, .bool]) (bs := []) "kissat_mark_reason_clauses"
      (Arg.var hp, Arg.imm set_flag, ()) k) m := by
  refine wp_call_of_spec _ _ (hMark _ _ _ _ ?_)
  have hm_carve := purgeMem_carve markReasonArrays markReasonArrays_subset_purge
    markReasonArrays_nodup hst.mem
  simp only [markReasonArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm_carve
  refine ⟨h, vs.trail, vs.level, vs.reason, vs.frame_trail, vs.arena,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reducePurgeArrays.filter (· ∉ markReasonArrays)) vs ⋆ R,
    markReasonsPre_of_purge hst.invW.lengths hst.invW.core,
    sep_eq_mp (by ac_rfl) hm_carve, fun m' hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  let ar' := markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena
  let vs' := vs.set .arena ar'
  obtain ⟨hlen', hrefs_m, hc', hmrk'⟩ :=
    markReasonsEff_preserves_core set_flag hst.invW.lengths hst.invW.core
  have hm_back : (ReducePurgeMem hp h ext vs' ⋆ R) m' := by
    have hun : ∀ a, a ∉ markReasonArrays → vs' a = vs a := fun a ha => by
      dsimp only [vs']; cases a <;> first | exact absurd (by decide) ha | rfl
    have hsub_m : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
        ArrSet h markReasonArrays vs' ⋆
        (ArrSet h (reducePurgeArrays.filter (· ∉ markReasonArrays)) vs ⋆ R)) m' := by
      simp only [markReasonArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp]
      exact sep_eq_mp (by ac_rfl) hm'
    exact purgeMem_merge markReasonArrays markReasonArrays_subset_purge
      markReasonArrays_nodup rfl hun hsub_m
  have hst' : PurgeSt F0 F_cur hp h0 vs0 R h ext vs' m' :=
    ⟨hst.cfg_eq,
     ⟨hst.invW.m6, reducePurgeLengthsOk_set_arena hst.invW.lengths hlen', hc'⟩,
     hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
     hst.min_clr_len_eq, hst.extend_len_eq, hst.trail_pres, hst.glue_used23_eq,
     fun hf0 =>
       (hst.first_red_pres hf0).imp id (fun hf2 => by
         change h.first_reducible.toNat ∈ arenaClauseRefs h ar'
         rwa [hrefs_m]),
     hm_back⟩
  exact hcont vs' m' hst' hmrk'

public theorem purge_call_dec_clause_count {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {hdr32 : BitVec 32} {rs : List Ty} {Q : Post rs}
    {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m) (hmrk : ReasonsMarked h vs)
    (hcont : ∀ h' m',
      PurgeSt F0 F_cur hp h0 vs0 R h' ext vs m' → ReasonsMarked h' vs →
      arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena →
      h'.arena = h.arena → h'.arena_len = h.arena_len → h'.tier1 = h.tier1 →
      h'.arena_garbage = h.arena_garbage → h'.oom = h.oom → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdr32, ()) k) m := by
  refine wp_call_of_spec _ _ (hDec _ _ _ _ ?_)
  have hm_carve := hst.mem
  unfold ReducePurgeMem at hm_carve
  refine ⟨h, array64 (hp - 2304#64) ext ⋆ ArrSet h reducePurgeArrays vs ⋆ R,
    sep_eq_mp (by ac_rfl) hm_carve,
    fun h' m' hcfg hcv hte hpr hcl hal hwl hfu hoom htl hpb hmcl hel hdm hinc _ ht1 _
        hag hfr _ hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have har_ptr : h'.arena = h.arena := congrArg FullHdrCfg.arena hcfg
  have hm_back : (ReducePurgeMem hp h' ext vs ⋆ R) m' := by
    unfold ReducePurgeMem
    rw [← ArrSet.congr_hdr hcfg]
    exact sep_eq_mp (by ac_rfl) hm'
  have hst' : PurgeSt F0 F_cur hp h0 vs0 R h' ext vs m' :=
    ⟨hst.cfg_eq.trans hcfg,
     ⟨hst.invW.m6,
      reducePurgeLengthsOk_with_hdr hst.invW.lengths hcfg hcv hal hwl hte hpr,
      reduceSparseCoreInvW_with_hdr hst.invW.core hcv hal hwl hte hcl hinc hdm hoom⟩,
     hcl ▸ hst.cur_level_le, hfu ▸ hst.fuel_le, hcv.trans hst.cur_vars_eq,
     htl.trans hst.tmp_len_eq, hpb.trans hst.probing_eq, hmcl.trans hst.min_clr_len_eq,
     hel.trans hst.extend_len_eq,
     fun hpos => by
       rw [hcl, hte]; exact hst.trail_pres (hcl ▸ hpos),
     hst.glue_used23_eq,
     fun hf0 => by
       unfold FirstReducibleOk arenaClauseRefs
       rw [hfr, hal]
       exact hst.first_red_pres hf0,
     hm_back⟩
  have hmrk' : ReasonsMarked h' vs := by
    intro idx hidx; rw [hte] at hidx; exact hmrk idx hidx
  have hrefs' : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact hcont h' m' hst' hmrk' hrefs' har_ptr hal ht1 hag hoom

public theorem purge_call_sparse_collect {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSweep : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hst : PurgeSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : 0 < h.cur_level.toNat → ReasonsMarked h vs)
    (hcont : ∀ r h' vs' m',
      PurgeSt F0 F_cur hp h0 vs0 R h' ext vs' m' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hSweep _ _ _ _ ?_)
  have hm_carve := purgeMem_carve sparseCollectArrays sparseCollectArrays_subset_purge
    sparseCollectArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, vs,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reducePurgeArrays.filter (· ∉ sparseCollectArrays)) vs ⋆ R,
    sparseCollectLengths_of_purge hst.invW.lengths, hst.invW.core, hmrk,
    sep_eq_mp (by ac_rfl) hm_carve, fun r h' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (ReducePurgeMem hp h' ext vs' ⋆ R) m' :=
    purgeMem_merge sparseCollectArrays sparseCollectArrays_subset_purge sparseCollectArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have htr' : ReduceTrailPres h0 h' vs0 vs' := by
    intro hpos
    obtain ⟨hc1, _, _, hv, hl, ht, htp, hte⟩ := hpst.pos_level hpos
    have hpos0 : 0 < h.cur_level.toNat := hc1 ▸ hpos
    obtain ⟨hc0, hv0, hl0, ht0, htp0, hte0⟩ := hst.trail_pres hpos0
    exact ⟨hc1.trans hc0, hv.trans hv0, hl.trans hl0, ht.trans ht0,
      htp.trans htp0, hte.trans hte0⟩
  have hst' : PurgeSt F0 F_cur hp h0 vs0 R h' ext vs' m' :=
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hst.invW.m6,
      purgeLengths_of_sparseCollect hst.invW.lengths hpst.cfg_eq hpst.lengths hpst.unowned_eq,
      hpst.core⟩,
     Nat.le_trans hpst.cur_level_eq hst.cur_level_le, hpst.fuel_eq ▸ hst.fuel_le,
     hpst.cur_vars_eq.trans hst.cur_vars_eq, hpst.tmp_len_eq.trans hst.tmp_len_eq,
     hpst.probing_eq.trans hst.probing_eq, hpst.min_clr_len_eq.trans hst.min_clr_len_eq,
     hpst.extend_len_eq.trans hst.extend_len_eq, htr',
     (congrArg (·[23]?) (hpst.unowned_eq .glue_used (by decide))).trans hst.glue_used23_eq,
     fun _ => hpst.first_red_ok,
     hm_back⟩
  exact hcont r h' vs' m' hst' hpst.ret_cases hpst.oom_zero hpst.values_pres hpst.on_1 hpst.on_2

/-! ## 4. `RedSt` & `RedEndSt` State Packages & Callee Wrappers (`kissat_reduce`) -/

/-- Threaded non-compacting invariant package for `kissat_reduce`. -/
public structure RedSt (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m : Mem 64) : Prop where
  cfg_eq : h0.CfgEq h
  invW : ReduceInvW F0 F_cur hp h ext vs
  cur_level_le : h.cur_level.toNat ≤ h0.cur_level.toNat
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  cur_vars_eq : h.cur_vars = h0.cur_vars
  tmp_len_eq : h.tmp_len = h0.tmp_len
  probing_eq : h.probing = h0.probing
  min_clr_len_eq : h.min_clr_len = h0.min_clr_len
  extend_len_eq : h.extend_len = h0.extend_len
  work_stk1_eq : vs.work_stk1 = vs0.work_stk1
  work_stk2_eq : vs.work_stk2 = vs0.work_stk2
  frame_dec_eq : vs.frame_dec = vs0.frame_dec
  extend_stk_eq : vs.extend_stk = vs0.extend_stk
  trail_pres : ReduceTrailPres h0 h vs0 vs
  glue_used23_eq : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (RedWorkMem hp h ext vs ⋆ R) m

public theorem redSt_refl {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : ReduceInvW F0 F_cur hp h0 ext0 vs0) (hm : (RedWorkMem hp h0 ext0 vs0 ⋆ R) m) :
    RedSt F0 F_cur hp h0 vs0 R h0 ext0 vs0 m :=
  ⟨rfl, hinv, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hm⟩

public theorem redSt_toForcePost {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {r : BitVec 64}
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hoom : r = 1#64 → h0.oom = 0#64 → h.oom = 0#64) :
    ReduceForcePost F0 F_cur hp h0 h ext vs0 vs r :=
  ⟨hst.cfg_eq, hst.invW, hst.cur_level_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
   hst.min_clr_len_eq, hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq,
   hst.extend_stk_eq, hoom, hst.trail_pres, hst.glue_used23_eq⟩

/-- Generic header-scalar setter transport for `RedSt`. -/
public theorem redSt_with_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h h' : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hpr : h'.propagated = h.propagated) (hcl : h'.cur_level = h.cur_level)
    (hinc : h'.inconsistent = h.inconsistent) (hdm : h'.dense_mode = h.dense_mode)
    (hfu : h'.fuel = h.fuel) (htl : h'.tmp_len = h.tmp_len) (hpb : h'.probing = h.probing)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hel : h'.extend_len = h.extend_len)
    (hoom : h'.oom = h.oom := by rfl)
    (hm' : (RedWorkMem hp h' ext vs ⋆ R) m')
    (hfr : h'.first_reducible = h.first_reducible := by rfl) :
    RedSt F0 F_cur hp h0 vs0 R h' ext vs m' :=
  ⟨hst.cfg_eq.trans hcfg,
   ⟨hst.invW.m6,
    reduceLengthsOk_with_hdr hst.invW.lengths hcfg hcv hal hwl hte hpr hel,
    reduceSparseCoreInvW_with_hdr hst.invW.core hcv hal hwl hte hcl hinc hdm hoom,
    fun L h1 h2 => hcv ▸ hst.invW.frame_dec_ok L h1 (hcl ▸ h2),
    hst.invW.first_red_ok.imp (fun h0 => hfr.trans h0)
      (fun hm => by unfold arenaClauseRefs at hm ⊢; rwa [hfr, hal])⟩,
   hcl ▸ hst.cur_level_le, hfu ▸ hst.fuel_le, hcv.trans hst.cur_vars_eq,
   htl.trans hst.tmp_len_eq, hpb.trans hst.probing_eq, hmcl.trans hst.min_clr_len_eq,
   hel.trans hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq,
   hst.extend_stk_eq, fun hpos => by rw [hcl, hte]; exact hst.trail_pres (hcl ▸ hpos),
   hst.glue_used23_eq, hm'⟩

public theorem redSt_set_first_reducible {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m) (fr_v : BitVec 64)
    (hfrok : FirstReducibleOk (h.set_first_reducible fr_v) vs.arena)
    (hm' : (RedWorkMem hp (h.set_first_reducible fr_v) ext vs ⋆ R) m') :
    RedSt F0 F_cur hp h0 vs0 R (h.set_first_reducible fr_v) ext vs m' := by
  let h' := h.set_first_reducible fr_v
  have hcfg : h.CfgEq h' := by cases h; rfl
  exact
    ⟨hst.cfg_eq.trans hcfg,
     ⟨hst.invW.m6,
      reduceLengthsOk_with_hdr hst.invW.lengths hcfg
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl),
      reduceSparseCoreInvW_with_hdr hst.invW.core
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
        (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl),
      fun L h1 h2 => (by cases h; rfl : h'.cur_vars = h.cur_vars) ▸
        hst.invW.frame_dec_ok L h1 ((by cases h; rfl : h'.cur_level = h.cur_level) ▸ h2),
      hfrok⟩,
     (by cases h; rfl : h'.cur_level = h.cur_level) ▸ hst.cur_level_le,
     (by cases h; rfl : h'.fuel = h.fuel) ▸ hst.fuel_le,
     (by cases h; rfl : h'.cur_vars = h.cur_vars).trans hst.cur_vars_eq,
     (by cases h; rfl : h'.tmp_len = h.tmp_len).trans hst.tmp_len_eq,
     (by cases h; rfl : h'.probing = h.probing).trans hst.probing_eq,
     (by cases h; rfl : h'.min_clr_len = h.min_clr_len).trans hst.min_clr_len_eq,
     (by cases h; rfl : h'.extend_len = h.extend_len).trans hst.extend_len_eq,
     hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq, hst.extend_stk_eq,
     fun hpos => by
       have hcl : h'.cur_level = h.cur_level := by cases h; rfl
       have hte : h'.trail_end = h.trail_end := by cases h; rfl
       rw [hcl, hte]; exact hst.trail_pres (hcl ▸ hpos),
     hst.glue_used23_eq, hm'⟩

public theorem redSt_usage_dec {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : ReasonsMarked h vs) {rc cref : Nat} (hrr : RedRefsOk h vs rc)
    (href : cref ∈ arenaClauseRefs h vs.arena) (y : BitVec 32)
    (hm' : (RedWorkMem hp h ext
      (vs.set .arena (vs.arena.set cref
        ((arenaHdr vs.arena cref &&& 0x07FFFFFF#32) ||| (y <<< (27 : Nat))))) ⋆ R) m') :
    let w' := (arenaHdr vs.arena cref &&& 0x07FFFFFF#32) ||| (y <<< (27 : Nat))
    let vs' := vs.set .arena (vs.arena.set cref w')
    RedSt F0 F_cur hp h0 vs0 R h ext vs' m' ∧
    ReasonsMarked h vs' ∧ RedRefsOk h vs' rc ∧
    arenaClauseRefs h vs'.arena = arenaClauseRefs h vs.arena := by
  intro w' vs'
  have hbits := bv32_usage_dec_pres (arenaHdr vs.arena cref) y
  obtain ⟨hrefs, _, hc1⟩ := setHdrKeep_preserves_core hst.invW.lengths.arena_len_le
    hst.invW.lengths.arena_len_arr hst.invW.core href w' hbits.1 hbits.2.1
  have hmrk' : ReasonsMarked h vs' := by
    intro idx hidx v hpos rsn hne hlg
    have hmk := hmrk idx hidx hpos hne hlg
    change (arenaHdr (vs.arena.set cref w') rsn.toNat &&& 0x00200000#32) ≠ 0#32
    by_cases hrc : rsn.toNat = cref
    · unfold arenaHdr
      have hlt : cref < vs.arena.length := by
        have := (hst.invW.core.arena.refs_wf cref href).1
        have := hst.invW.lengths.arena_len_le; have := hst.invW.lengths.arena_len_arr; omega
      rw [hrc, List.getElem?_set_self hlt, Option.getD_some, hbits.2.2]
      exact hrc ▸ hmk
    · unfold arenaHdr; rw [List.getElem?_set_ne (Ne.symm hrc)]; exact hmk
  have hrr' := redRefsOk_set_arena hrr hrefs hbits.2.2
  exact ⟨⟨hst.cfg_eq,
    ⟨hst.invW.m6, reduceLengthsOk_set_arena hst.invW.lengths (by simp), hc1,
     hst.invW.frame_dec_ok,
     hst.invW.first_red_ok.imp id (fun hm => by rw [hrefs]; exact hm)⟩,
    hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
    hst.min_clr_len_eq, hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq,
    hst.extend_stk_eq, hst.trail_pres, hst.glue_used23_eq, hm'⟩, hmrk', hrr', hrefs⟩

public theorem redSt_push_red_ref {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : ReasonsMarked h vs) {rc p : Nat} (hrr : RedRefsOk h vs rc)
    (hrc_lt : rc < h.red_cap.toNat) (hp_lt32 : p < 2 ^ 32)
    (hp_mem : p ∈ arenaClauseRefs h vs.arena)
    (hp_nr : (arenaHdr vs.arena p &&& 0x00200000#32) = 0#32)
    (hm' : (RedWorkMem hp h ext
      (vs.set .red_refs (vs.red_refs.set rc (BitVec.ofNat 32 p))) ⋆ R) m') :
    let vs' := vs.set .red_refs (vs.red_refs.set rc (BitVec.ofNat 32 p))
    RedSt F0 F_cur hp h0 vs0 R h ext vs' m' ∧
    ReasonsMarked h vs' ∧ RedRefsOk h vs' (rc + 1) := by
  intro vs'
  have hl' : ReduceLengthsOk h vs' :=
    { hst.invW.lengths with
      red_refs_len := by
        simp only [vs', arrset_simp, List.length_set]
        exact hst.invW.lengths.red_refs_len }
  have hc' : ReduceSparseCoreInvW F0 F_cur h vs' := core_set_red hst.invW.core _
  exact ⟨⟨hst.cfg_eq, ⟨hst.invW.m6, hl', hc', hst.invW.frame_dec_ok, hst.invW.first_red_ok⟩,
    hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
    hst.min_clr_len_eq, hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq,
    hst.extend_stk_eq, hst.trail_pres, hst.glue_used23_eq, hm'⟩, hmrk,
    redRefsOk_push hst.invW.lengths.red_refs_len hrc_lt hp_lt32 hp_mem hp_nr hrr⟩

public theorem redSt_mark_garb {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : ReasonsMarked h vs) {rc cref : Nat} (hrr : RedRefsOk h vs rc)
    (href : cref ∈ arenaClauseRefs h vs.arena)
    (hnr : (arenaHdr vs.arena cref &&& 0x00200000#32) = 0#32) (ag' : BitVec 64)
    (hm' : (RedWorkMem hp (h.set_arena_garbage ag') ext
      (vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32))) ⋆ R) m') :
    let h' := h.set_arena_garbage ag'
    let vs' := vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32))
    RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' ∧
    ReasonsMarked h' vs' ∧ RedRefsOk h' vs' rc := by
  intro h' vs'
  obtain ⟨hrefs, hc1, hmrk1⟩ := markGarb_preserves_core hst.invW.lengths.arena_len_le
    hst.invW.lengths.arena_len_arr hst.invW.core hmrk href hnr
  have hrr1 := redRefsOk_set_arena hrr hrefs (bv32_bit19_or_pres _).1
  have hl1 : ReduceLengthsOk h vs' :=
    reduceLengthsOk_set_arena hst.invW.lengths (by simp only [List.length_set])
  have hcfg : h.CfgEq h' := by cases h; rfl
  refine
    ⟨⟨hst.cfg_eq.trans hcfg,
      ⟨hst.invW.m6,
       reduceLengthsOk_with_hdr hl1 hcfg rfl rfl rfl rfl rfl rfl,
       reduceSparseCoreInvW_with_hdr hc1 rfl rfl rfl rfl rfl rfl rfl rfl,
       fun L hL1 hL2 => hst.invW.frame_dec_ok L hL1 hL2,
       hst.invW.first_red_ok.imp id (fun hm => by
         change h.first_reducible.toNat ∈ arenaClauseRefs h vs'.arena
         rwa [hrefs])⟩,
      hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq,
      hst.probing_eq, hst.min_clr_len_eq, hst.extend_len_eq,
      hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq, hst.extend_stk_eq,
      fun hpos => by
        dsimp only [ReduceTrailPres, h', vs', FullHdr.set_arena_garbage, ArrVals.set] at hpos ⊢
        exact hst.trail_pres hpos,
      hst.glue_used23_eq, hm'⟩,
     fun idx hidx => hmrk1 idx hidx,
     fun j hj => by unfold arenaClauseRefs; exact hrr1 j hj⟩

public theorem red_call_backtrack0 {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs}
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ h' vs' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' →
      h'.cur_level = 0#64 → h'.oom = h.oom → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.imm 0, ()) k) m := by
  refine wp_call_of_spec _ _ (hBt _ _ _ _ ?_)
  have hmv_pos : (0#64 : BitVec 64).toNat < h.cur_level.toNat →
      (0#64 : BitVec 64).toNat < h.max_vars.toNat := by
    intro hlt; have := hst.invW.core.cur_level_le; have := hst.invW.lengths.trail_end_le
    have := hst.invW.lengths.cur_vars_le; simp at hlt ⊢; omega
  have hm_carve := reduceMem_carve backtrackArrays backtrackArrays_subset_reduce
    backtrackArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, vs,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (reduceArrays.filter (· ∉ backtrackArrays)) vs ⋆ R,
    backtrackLengths_of_purge hst.invW.lengths.toReducePurgeLengthsOk, hst.invW.core,
    Nat.zero_le _, hmv_pos, sep_eq_mp (by ac_rfl) hm_carve, fun h' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (RedWorkMem hp h' ext vs' ⋆ R) m' :=
    reduceMem_merge backtrackArrays backtrackArrays_subset_reduce backtrackArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have hcl0 : h'.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hpst.cur_level_eq)
  have hpl' := purgeLengths_of_backtrack hst.invW.lengths.toReducePurgeLengthsOk hpst.cfg_eq
    hpst.lengths hpst.arena_len_eq hpst.wlen_eq hpst.unowned_eq
  have hl' := reduceLengths_of_purge_sub hst.invW.lengths hpst.cfg_eq hpl' hpst.extend_len_eq
    fun a ha => hpst.unowned_eq a (fun hb => ha (backtrackArrays_subset_purge hb))
  have hst' : RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' :=
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hst.invW.m6, hl', hpst.core, fun L h1 h2 => by rw [hcl0] at h2; simp at h2; omega,
      hst.invW.first_red_ok.imp (fun h0 => hpst.first_reducible_eq.trans h0)
        (fun hm => by
          have har : vs'.arena = vs.arena := hpst.unowned_eq .arena (by decide)
          unfold arenaClauseRefs at hm ⊢
          rw [hpst.first_reducible_eq, hpst.arena_len_eq, har]
          exact hm)⟩,
     by rw [hcl0]; exact Nat.zero_le _, hpst.fuel_eq ▸ hst.fuel_le,
     hpst.cur_vars_eq.trans hst.cur_vars_eq, hpst.tmp_len_eq.trans hst.tmp_len_eq,
     hpst.probing_eq.trans hst.probing_eq, hpst.min_clr_len_eq.trans hst.min_clr_len_eq,
     hpst.extend_len_eq.trans hst.extend_len_eq,
     (hpst.unowned_eq .work_stk1 (by decide)).trans hst.work_stk1_eq,
     (hpst.unowned_eq .work_stk2 (by decide)).trans hst.work_stk2_eq,
     (hpst.unowned_eq .frame_dec (by decide)).trans hst.frame_dec_eq,
     (hpst.unowned_eq .extend_stk (by decide)).trans hst.extend_stk_eq,
     fun hpos => by rw [hcl0] at hpos; simp at hpos,
     (congrArg (·[23]?) (hpst.unowned_eq .glue_used (by decide))).trans hst.glue_used23_eq,
     hm_back⟩
  exact hcont h' vs' m' hst' hcl0 hpst.oom_eq

public theorem red_call_propagate0 {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m) (hcl0 : h.cur_level = 0#64)
    (hcont : ∀ r h' ext' vs' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext' vs' m' →
      h'.cur_level = 0#64 →
      (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 0#64 → h.oom = 0#64 → h'.oom = 0#64) →
      (r = 1#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hProp _ _ _ _ ?_)
  have hm_carve := reduceMem_carve propSearchArrays propSearchArrays_subset_reduce
    propSearchArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (reduceArrays.filter (· ∉ propSearchArrays)) vs ⋆ R,
    hst.invW.m6, propSearchLengths_of_purge hst.invW.lengths.toReducePurgeLengthsOk,
    hst.invW.core, sep_eq_mp (by ac_rfl) hm_carve, fun r h' ext' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (RedWorkMem hp h' ext' vs' ⋆ R) m' :=
    reduceMem_merge propSearchArrays propSearchArrays_subset_reduce propSearchArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have hcl0' : h'.cur_level = 0#64 := hpst.cur_level_eq.trans hcl0
  have hpl' := purgeLengths_of_propSearch hst.invW.lengths.toReducePurgeLengthsOk hpst.cfg_eq
    hpst.lengths hpst.unowned_eq
  have hl' := reduceLengths_of_purge_sub hst.invW.lengths hpst.cfg_eq hpl' hpst.extend_len_eq
    fun a ha => hpst.unowned_eq a (fun hb => ha (propSearchArrays_subset_purge hb))
  have hst' : RedSt F0 F_cur hp h0 vs0 R h' ext' vs' m' :=
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hpst.m6, hl', hpst.core, fun L h1 h2 => by rw [hcl0'] at h2; simp at h2; omega,
      hst.invW.first_red_ok.imp (fun h0 => hpst.first_reducible_eq.trans h0)
        (fun hm => by rw [hpst.first_reducible_eq, hpst.arena_refs_eq]; exact hm)⟩,
     by rw [hcl0']; exact Nat.zero_le _, Nat.le_trans hpst.fuel_le hst.fuel_le,
     hpst.cur_vars_eq.trans hst.cur_vars_eq, hpst.tmp_len_eq.trans hst.tmp_len_eq,
     hpst.probing_eq.trans hst.probing_eq, hpst.min_clr_len_eq.trans hst.min_clr_len_eq,
     hpst.extend_len_eq.trans hst.extend_len_eq,
     (hpst.unowned_eq .work_stk1 (by decide)).trans hst.work_stk1_eq,
     (hpst.unowned_eq .work_stk2 (by decide)).trans hst.work_stk2_eq,
     (hpst.unowned_eq .frame_dec (by decide)).trans hst.frame_dec_eq,
     (hpst.unowned_eq .extend_stk (by decide)).trans hst.extend_stk_eq,
     fun hpos => by rw [hcl0'] at hpos; simp at hpos,
     hpst.glue_used23_eq.trans hst.glue_used23_eq, hm_back⟩
  exact hcont r h' ext' vs' m' hst' hcl0' hpst.values_pres hpst.ret_cases
    (fun hr0 => (hpst.on_0 hr0).2) (fun hr1 => hpst.on_1_root hr1 hcl0)

public theorem red_call_tier_limits {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs}
    (hTier : Γ.Has "kissat_compute_and_set_tier_limits" tierLimitsSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ h' ext' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext' vs m' →
      h'.oom = h.oom → h'.cur_level = h.cur_level → h'.unflushed = h.unflushed →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_compute_and_set_tier_limits"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hTier _ _ _ _ ?_)
  refine ⟨h, ext, ArrSet h reduceArrays vs ⋆ R, hst.invW.m6,
    by have hm := hst.mem; unfold RedWorkMem at hm; exact sep_eq_mp (by ac_rfl) hm,
    fun t1' t2' ext' m' hm6' hm' => ?_⟩
  let h' := (h.set_tier1 t1').set_tier2 t2'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hm_back : (RedWorkMem hp h' ext' vs ⋆ R) m' := by
    unfold RedWorkMem
    rw [← ArrSet.congr_hdr hcfg]
    exact sep_eq_mp (by ac_rfl) hm'
  have hst' : RedSt F0 F_cur hp h0 vs0 R h' ext' vs m' :=
    ⟨hst.cfg_eq.trans hcfg,
     ⟨hm6',
      reduceLengthsOk_with_hdr hst.invW.lengths hcfg rfl rfl rfl rfl rfl rfl,
      reduceSparseCoreInvW_with_hdr hst.invW.core rfl rfl rfl rfl rfl rfl rfl rfl,
      fun L h1 h2 => hst.invW.frame_dec_ok L h1 h2,
      by
        dsimp only [FirstReducibleOk, arenaClauseRefs, h', FullHdr.set_tier1, FullHdr.set_tier2]
        exact hst.invW.first_red_ok⟩,
     hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq,
     hst.probing_eq, hst.min_clr_len_eq, hst.extend_len_eq,
     hst.work_stk1_eq, hst.work_stk2_eq, hst.frame_dec_eq, hst.extend_stk_eq,
     fun hpos => by
       dsimp only [ReduceTrailPres, h', FullHdr.set_tier1, FullHdr.set_tier2] at hpos ⊢
       exact hst.trail_pres hpos,
     hst.glue_used23_eq, hm_back⟩
  exact hcont h' ext' m' hst' rfl rfl rfl

public theorem red_call_mark_reasons {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {set_flag : Bool} {k : Tup Val [] → Expr Val Cont rs}
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ vs' m',
      RedSt F0 F_cur hp h0 vs0 R h ext vs' m' →
      (set_flag = true → ReasonsMarked h vs') → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, .bool]) (bs := []) "kissat_mark_reason_clauses"
      (Arg.var hp, Arg.imm set_flag, ()) k) m := by
  refine wp_call_of_spec _ _ (hMark _ _ _ _ ?_)
  have hm_carve := reduceMem_carve markReasonArrays markReasonArrays_subset_reduce
    markReasonArrays_nodup hst.mem
  simp only [markReasonArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm_carve
  refine ⟨h, vs.trail, vs.level, vs.reason, vs.frame_trail, vs.arena,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reduceArrays.filter (· ∉ markReasonArrays)) vs ⋆ R,
    markReasonsPre_of_purge hst.invW.lengths.toReducePurgeLengthsOk hst.invW.core,
    sep_eq_mp (by ac_rfl) hm_carve, fun m' hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  let ar' := markReasonsEff set_flag h vs.trail vs.level vs.reason vs.frame_trail vs.arena
  let vs' := vs.set .arena ar'
  obtain ⟨hlen', hrefs', hc', hmrk'⟩ :=
    markReasonsEff_preserves_core set_flag hst.invW.lengths.toReducePurgeLengthsOk hst.invW.core
  have hm_back : (RedWorkMem hp h ext vs' ⋆ R) m' := by
    have hun : ∀ a, a ∉ markReasonArrays → vs' a = vs a := fun a ha => by
      dsimp only [vs']; cases a <;> first | exact absurd (by decide) ha | rfl
    have hsub_m : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
        ArrSet h markReasonArrays vs' ⋆
        (ArrSet h (reduceArrays.filter (· ∉ markReasonArrays)) vs ⋆ R)) m' := by
      simp only [markReasonArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp]
      exact sep_eq_mp (by ac_rfl) hm'
    exact reduceMem_merge markReasonArrays markReasonArrays_subset_reduce
      markReasonArrays_nodup rfl hun hsub_m
  have hst' : RedSt F0 F_cur hp h0 vs0 R h ext vs' m' :=
    ⟨hst.cfg_eq,
     ⟨hst.invW.m6, reduceLengthsOk_set_arena hst.invW.lengths hlen', hc',
      hst.invW.frame_dec_ok,
      hst.invW.first_red_ok.imp id (fun hm => by
        change h.first_reducible.toNat ∈ arenaClauseRefs h ar'
        rwa [hrefs'])⟩,
     hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
     hst.min_clr_len_eq, hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq,
     hst.frame_dec_eq, hst.extend_stk_eq, hst.trail_pres, hst.glue_used23_eq, hm_back⟩
  exact hcont vs' m' hst' hmrk'

public theorem red_call_sort_reducibles {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rc : BitVec 64} {k : Tup Val [] → Expr Val Cont rs}
    (hSort : Γ.Has "kissat_sort_reducibles" sortReduciblesSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m) (hmrk : ReasonsMarked h vs)
    (hrc_le : rc.toNat ≤ h.red_cap.toNat) (hrr : RedRefsOk h vs rc.toNat)
    (hcont : ∀ vs' m',
      RedSt F0 F_cur hp h0 vs0 R h ext vs' m' →
      ReasonsMarked h vs' → RedRefsOk h vs' rc.toNat → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_sort_reducibles"
      (Arg.var hp, Arg.var rc, ()) k) m := by
  refine wp_call_of_spec _ _ (hSort _ _ _ _ ?_)
  have hred_lt := hst.invW.lengths.red_cap_lt
  have hscr_lt := hst.invW.lengths.scratch_cap_lt
  unfold dimacsBound at hred_lt hscr_lt
  have hok : SortRedsOk h vs.arena vs.red_refs vs.scratch_buf rc :=
    { n_le := by rw [hst.invW.lengths.red_refs_len]; exact hrc_le
      n_lt := by omega
      sb_len := hst.invW.lengths.scratch_buf_len
      sb_lt := by omega
      refs_ok := redRefsBounded_of_redRefsOk hst.invW.lengths.toReducePurgeLengthsOk
        hst.invW.core.arena hrr }
  have hm_carve := reduceMem_carve sortRedArrays sortRedArrays_subset_reduce
    sortRedArrays_nodup hst.mem
  simp only [sortRedArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm_carve
  refine ⟨h, vs.arena, vs.red_refs, vs.scratch_buf,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reduceArrays.filter (· ∉ sortRedArrays)) vs ⋆ R,
    hok, by unfold SortRedsMem; exact sep_eq_mp (by ac_rfl) hm_carve,
    fun rr' sb' m' hrr_len hsb_len hsub hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  let vs' := (vs.set .red_refs rr').set .scratch_buf sb'
  have hm_back : (RedWorkMem hp h ext vs' ⋆ R) m' := by
    have hun : ∀ a, a ∉ sortRedArrays → vs' a = vs a := fun a ha => by
      dsimp only [vs']; cases a <;> first | exact absurd (by decide) ha | rfl
    have hsub_m : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
        ArrSet h sortRedArrays vs' ⋆
        (ArrSet h (reduceArrays.filter (· ∉ sortRedArrays)) vs ⋆ R)) m' := by
      simp only [sortRedArrays, ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp]
      unfold SortRedsMem at hm'
      exact sep_eq_mp (by ac_rfl) hm'
    exact reduceMem_merge sortRedArrays sortRedArrays_subset_reduce
      sortRedArrays_nodup rfl hun hsub_m
  have hst' : RedSt F0 F_cur hp h0 vs0 R h ext vs' m' :=
    ⟨hst.cfg_eq,
     ⟨hst.invW.m6, reduceLengthsOk_set_red_scratch hst.invW.lengths hrr_len hsb_len,
      core_set_scratch (core_set_red hst.invW.core rr') sb', hst.invW.frame_dec_ok,
      hst.invW.first_red_ok⟩,
     hst.cur_level_le, hst.fuel_le, hst.cur_vars_eq, hst.tmp_len_eq, hst.probing_eq,
     hst.min_clr_len_eq, hst.extend_len_eq, hst.work_stk1_eq, hst.work_stk2_eq,
     hst.frame_dec_eq, hst.extend_stk_eq, hst.trail_pres, hst.glue_used23_eq, hm_back⟩
  exact hcont vs' m' hst' hmrk (redRefsOk_of_subset hrr hsub)

private theorem redSt_of_sparseCollect {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r : BitVec 64} {h0 h h' : FullHdr} {ext : List (BitVec 64)} {vs0 vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64}
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hpst : SparseCollectPost F0 F_cur h h' vs vs' r)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrays vs' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (reduceArrays.filter (· ∉ sparseCollectArrays)) vs ⋆ R)) m') :
    RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' := by
  have hm_back : (RedWorkMem hp h' ext vs' ⋆ R) m' :=
    reduceMem_merge sparseCollectArrays sparseCollectArrays_subset_reduce sparseCollectArrays_nodup
      hpst.cfg_eq hpst.unowned_eq (sep_eq_mp (by ac_rfl) hm')
  have htr' : ReduceTrailPres h0 h' vs0 vs' := by
    intro hpos
    obtain ⟨hc1, _, _, hv, hl, ht, htp, hte⟩ := hpst.pos_level hpos
    have hpos0 : 0 < h.cur_level.toNat := hc1 ▸ hpos
    obtain ⟨hc0, hv0, hl0, ht0, htp0, hte0⟩ := hst.trail_pres hpos0
    exact ⟨hc1.trans hc0, hv.trans hv0, hl.trans hl0, ht.trans ht0,
      htp.trans htp0, hte.trans hte0⟩
  have hpl' := purgeLengths_of_sparseCollect hst.invW.lengths.toReducePurgeLengthsOk hpst.cfg_eq
    hpst.lengths hpst.unowned_eq
  have hl' := reduceLengths_of_purge_sub hst.invW.lengths hpst.cfg_eq hpl' hpst.extend_len_eq
    fun a ha => hpst.unowned_eq a (fun hb => ha (sparseCollectArrays_subset_purge hb))
  have hfd_eq : vs'.frame_dec = vs.frame_dec := hpst.unowned_eq .frame_dec (by decide)
  exact
    ⟨hst.cfg_eq.trans hpst.cfg_eq,
     ⟨hst.invW.m6, hl', hpst.core,
      fun L h1 h2 => hfd_eq ▸ hpst.cur_vars_eq ▸
        hst.invW.frame_dec_ok L h1 (Nat.le_trans h2 hpst.cur_level_eq),
      hpst.first_red_ok⟩,
     Nat.le_trans hpst.cur_level_eq hst.cur_level_le, hpst.fuel_eq ▸ hst.fuel_le,
     hpst.cur_vars_eq.trans hst.cur_vars_eq, hpst.tmp_len_eq.trans hst.tmp_len_eq,
     hpst.probing_eq.trans hst.probing_eq, hpst.min_clr_len_eq.trans hst.min_clr_len_eq,
     hpst.extend_len_eq.trans hst.extend_len_eq,
     (hpst.unowned_eq .work_stk1 (by decide)).trans hst.work_stk1_eq,
     (hpst.unowned_eq .work_stk2 (by decide)).trans hst.work_stk2_eq,
     hfd_eq.trans hst.frame_dec_eq,
     (hpst.unowned_eq .extend_stk (by decide)).trans hst.extend_stk_eq, htr',
     (congrArg (·[23]?) (hpst.unowned_eq .glue_used (by decide))).trans hst.glue_used23_eq,
     hm_back⟩

public theorem red_call_sparse_collect {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSweep : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : 0 < h.cur_level.toNat → ReasonsMarked h vs)
    (hcont : ∀ r h' vs' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hSweep _ _ _ _ ?_)
  have hm_carve := reduceMem_carve sparseCollectArrays sparseCollectArrays_subset_reduce
    sparseCollectArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, vs,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reduceArrays.filter (· ∉ sparseCollectArrays)) vs ⋆ R,
    sparseCollectLengths_of_purge hst.invW.lengths.toReducePurgeLengthsOk, hst.invW.core, hmrk,
    sep_eq_mp (by ac_rfl) hm_carve, fun r h' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  exact hcont r h' vs' m' (redSt_of_sparseCollect hst hpst (sep_eq_mp (by ac_rfl) hm'))
    hpst.ret_cases hpst.oom_zero hpst.values_pres hpst.on_1 hpst.on_2

public theorem red_call_sparse_collect_reduce {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {use_fr : Bool} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSweep : Γ.Has "kissat_sparse_collect_reduce" sparseCollectReduceSpec)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hmrk : 0 < h.cur_level.toNat → ReasonsMarked h vs)
    (hcont : ∀ r h' vs' m',
      RedSt F0 F_cur hp h0 vs0 R h' ext vs' m' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) →
      (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        ∃ l < 2 * h'.cur_vars.toNat,
          vs'.values[l]?.getD 0#8 = 1#8 ∧
          (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (r = 2#64 → F0.Unsat) → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, .bool]) (bs := [i64]) "kissat_sparse_collect_reduce"
      (Arg.var hp, Arg.var use_fr, ()) k) m := by
  refine wp_call_of_spec _ _ (hSweep _ _ _ _ ?_)
  have hm_carve := reduceMem_carve sparseCollectArrays sparseCollectArrays_subset_reduce
    sparseCollectArrays_nodup hst.mem
  refine ⟨F0, F_cur, h, vs,
    array64 (hp - 2304#64) ext ⋆
      ArrSet h (reduceArrays.filter (· ∉ sparseCollectArrays)) vs ⋆ R,
    sparseCollectLengths_of_purge hst.invW.lengths.toReducePurgeLengthsOk, hst.invW.core, hmrk,
    sep_eq_mp (by ac_rfl) hm_carve, fun r h' vs' m' hpst hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  exact hcont r h' vs' m' (redSt_of_sparseCollect hst hpst (sep_eq_mp (by ac_rfl) hm'))
    hpst.ret_cases hpst.oom_zero hpst.values_pres hpst.on_1 hpst.on_2

/-- Post-state package for `kissat_reduce` matching `reduceSpec` (supports both non-compacting
`RedSt` and root-level `kissat_compact`). -/
public structure RedEndSt (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (force : Bool) (r : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (m : Mem 64) : Prop where
  compat : ReduceCfgCompat h0 h
  inv : ReduceInv F0 hp h ext vs
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  cur_vars_le : h.cur_vars.toNat ≤ h0.cur_vars.toNat
  fuel_le : h.fuel.toNat ≤ h0.fuel.toNat
  tmp_len_eq : h.tmp_len = h0.tmp_len
  min_clr_len_eq : h.min_clr_len = h0.min_clr_len
  unsat_of_20 : r = 20#64 → F0.Unsat
  cur_level_of_1 : r = 1#64 → h.cur_level.toNat ≤ h0.cur_level.toNat
  force_post : force = true → ReduceForcePost F0 F_cur hp h0 h ext vs0 vs r
  glue_used23_le : (vs0.glue_used[23]?.getD 0#32).toNat ≤ h0.max_vars.toNat + 1 →
    (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1
  mem : (RedWorkMem hp h ext vs ⋆ R) m

public theorem redEndSt_of_redSt {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {force : Bool} {r : BitVec 64}
    (hbva0 : h0.bva_cap.toNat = h0.max_vars.toNat - h0.d.mv.toNat)
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hr : r = 0#64 ∨ r = 1#64 ∨ r = 20#64) (hu : r = 20#64 → F0.Unsat)
    (hoom : r = 1#64 → h0.oom = 0#64 → h.oom = 0#64) :
    RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m :=
  ⟨ReduceCfgCompat.of_cfgEq hst.cfg_eq hbva0,
   hst.invW.toInv, hr, Nat.le_of_eq (congrArg BitVec.toNat hst.cur_vars_eq), hst.fuel_le,
   hst.tmp_len_eq, hst.min_clr_len_eq, hu, fun _ => hst.cur_level_le,
   fun _ => redSt_toForcePost hst hoom,
   fun hle => by
     have hmx : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hst.cfg_eq
     rw [hst.glue_used23_eq, hmx]; exact hle,
   hst.mem⟩

public theorem redEndSt_with_ext {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {ext ext' : List (BitVec 64)} {vs0 vs : ArrVals} {R : Mem 64 → Prop}
    {m m' : Mem 64} {force : Bool} {r : BitVec 64}
    (hst : RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m)
    (hm6' : M6Geom hp ext') (hm' : (RedWorkMem hp h ext' vs ⋆ R) m') :
    RedEndSt F0 F_cur hp h0 vs0 R force r h ext' vs m' := by
  obtain ⟨F_c, hinv⟩ := hst.inv
  exact
    ⟨hst.compat, ⟨F_c, { hinv with m6 := hm6' }⟩, hst.ret_cases, hst.cur_vars_le, hst.fuel_le,
     hst.tmp_len_eq, hst.min_clr_len_eq, hst.unsat_of_20, hst.cur_level_of_1,
     fun hf => let fp := hst.force_post hf; { fp with invW := { fp.invW with m6 := hm6' } },
     hst.glue_used23_le, hm'⟩

public theorem red_call_compact {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R0 R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {force : Bool} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCmp : Γ.Has "kissat_compact" compactSpec)
    (hbva0 : h0.bva_cap.toNat = h0.max_vars.toNat - h0.d.mv.toNat)
    (hf : force = false) (hdel0 : h0.delayed_cap.toNat < dimacsBound)
    (hR : R = (swpSchedRegion h0 ⋆ R0))
    (hst : RedSt F0 F_cur hp h0 vs0 R h ext vs m)
    (hcont : ∀ cr h' ext' vs' m',
      RedEndSt F0 F_cur hp h0 vs0 R force
        (if cr = 20#64 then 20#64 else if cr ≠ 1#64 then 0#64 else 1#64) h' ext' vs' m' →
      wp Γ Q X (k (cr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_compact"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hCmp _ _ _ _ ?_)
  have hdel_eq : h.delayed_cap = h0.delayed_cap := congrArg FullHdrCfg.delayed_cap hst.cfg_eq
  have hdel_h : h.delayed_cap.toNat < dimacsBound := hdel_eq ▸ hdel0
  have hswp0 : swpSchedRegion h = swpSchedRegion h0 :=
    swpSchedRegion_congr (congrArg FullHdrCfg.arena hst.cfg_eq)
      (congrArg FullHdrCfg.max_vars hst.cfg_eq)
  obtain ⟨hcoreD, hwatD, hndD, hllD⟩ := reduceCore_to_denseCore hst.invW.core
  have hm_carve := reduceMem_carve compactArrs compactArrs_subset_reduce compactArrs_nodup hst.mem
  have hm_pre : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h compactArrs vs ⋆
      swpSchedRegion h ⋆ (ArrSet h (reduceArrays.filter (· ∉ compactArrs)) vs ⋆ R0)) m := by
    rw [hR, ← hswp0] at hm_carve
    exact sep_eq_mp (by ac_rfl) hm_carve
  refine ⟨h, F0, ext, vs,
    ArrSet h (reduceArrays.filter (· ∉ compactArrs)) vs ⋆ R0,
    hst.invW.m6, compactHdrBounds_of_reduceLengths hst.invW.lengths hdel_h,
    compactArrLens_of_reduceLengths hst.invW.lengths, ⟨F_cur, hcoreD⟩, hwatD, hndD, hllD,
    reduceFirstRed_to_dense hst.invW.first_red_ok,
    hst.invW.frame_dec_ok, hst.invW.core.dense_zero, hm_pre,
    fun cr h' ext' vs' m' hm6' _ hfr hb' hal' hcw' hwat' hnd' hll' hfrok' hfd' hdm' hcl_le hcr
        hcv_le hfu_le h20 hgu' hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  let vs_m : ArrVals := (vs'.set .red_refs vs.red_refs).set .scratch_buf vs.scratch_buf
  have hcompat := reduceCfgCompat_of_compact hst.cfg_eq hbva0 hfr hb'
  have hrem_eq : ArrSet h (reduceArrays.filter (· ∉ compactArrs)) vs =
      ArrSet h' (reduceArrays.filter (· ∉ compactArrs)) vs_m := by
    have hfilt : reduceArrays.filter (· ∉ compactArrs) = [.red_refs, .scratch_buf] := by decide
    rw [hfilt]
    have hptr : ∀ a, ArrayFieldTag.ptr h' a = ArrayFieldTag.ptr h a := hfr.compat.ptr_eq
    unfold ArrSet
    simp only [List.map_cons, List.map_nil, ArrSet.sepL, arrAtom_eq_array, hptr]
    rfl
  have hsub_eq : ArrSet h' compactArrs vs' = ArrSet h' compactArrs vs_m :=
    ArrSet.congr_vals fun a ha => by
      dsimp only [vs_m]; cases a <;> first | (exfalso; revert ha; decide) | rfl
  have hswp' : swpSchedRegion h' = swpSchedRegion h0 := hfr.compat.swpSchedRegion_eq.trans hswp0
  have hm_back : (RedWorkMem hp h' ext' vs_m ⋆ R) m' := by
    unfold RedWorkMem
    rw [ArrSet.carve compactArrs compactArrs_subset_reduce reduceArrays_nodup compactArrs_nodup]
    rw [← hsub_eq, ← hrem_eq, hR, ← hswp']
    exact sep_eq_mp (by ac_rfl) hm'
  have hvs_m_compact : ∀ a ∈ compactArrs, vs_m a = vs' a := fun a ha => by
    dsimp only [vs_m]; cases a <;> first | (exfalso; revert ha; decide) | rfl
  have hal_m : Spec.Dense.ArrLensOk h' compactArrs vs_m := fun a ha => by
    rw [hvs_m_compact a ha]; exact hal' a ha
  have hl' := reduceLengthsOk_of_compact hst.invW.lengths hfr hb' hal_m rfl rfl
  obtain ⟨F_c', hcw_c'⟩ := hcw'
  have hcore_m : ReduceSparseCoreInvW F0 F_c' h' vs_m :=
    core_set_scratch
      (core_set_red (denseCore_to_reduceCore hcw_c' hwat' hnd' hll' hdm') vs.red_refs)
      vs.scratch_buf
  have hfd_m : Spec.Reduce.FrameDecOk h' vs_m.frame_dec := hfd'
  let r' : BitVec 64 := if cr = 20#64 then 20#64 else if cr ≠ 1#64 then 0#64 else 1#64
  have hret' : r' = 0#64 ∨ r' = 1#64 ∨ r' = 20#64 := by
    dsimp only [r']; split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have h20' : r' = 20#64 → F0.Unsat := by
    intro hr20; dsimp only [r'] at hr20; split at hr20
    · exact h20 ‹_›
    · split at hr20 <;> cases hr20
  have h1' : r' = 1#64 → h'.cur_level.toNat ≤ h0.cur_level.toNat := fun _ =>
    Nat.le_trans hcl_le hst.cur_level_le
  have hgu_le : (vs0.glue_used[23]?.getD 0#32).toNat ≤ h0.max_vars.toNat + 1 →
      (vs_m.glue_used[23]?.getD 0#32).toNat ≤ h'.max_vars.toNat + 1 := by
    intro hle
    have hmx0 : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hst.cfg_eq
    have h1 : (vs.glue_used[23]?.getD 0#32).toNat ≤ h.max_vars.toNat + 1 := by
      rw [hst.glue_used23_eq, hmx0]; exact hle
    exact hgu' h1
  have hend : RedEndSt F0 F_cur hp h0 vs0 R force r' h' ext' vs_m m' :=
    ⟨hcompat, ⟨F_c', ⟨hm6', hl', hcore_m, hfd_m, denseFirstRed_to_reduce hfrok'⟩⟩, hret',
     Nat.le_trans hcv_le (Nat.le_of_eq (congrArg BitVec.toNat hst.cur_vars_eq)),
     Nat.le_trans hfu_le hst.fuel_le, hfr.tmp_len.trans hst.tmp_len_eq,
     hfr.min_clr_len.trans hst.min_clr_len_eq, h20', h1',
     (fun hft => by rw [hf] at hft; cases hft), hgu_le, hm_back⟩
  exact hcont cr h' ext' vs_m m' hend

public theorem red_call_set_watermark {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {force : Bool} {r kind val : BitVec 64} {k : Tup Val [] → Expr Val Cont rs}
    (hSetWm : Γ.Has "kissat_set_watermark" wmSetSpec)
    (hkind : kind.toNat < 8)
    (hst : RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m)
    (hcont : ∀ ext' m',
      RedEndSt F0 F_cur hp h0 vs0 R force r h ext' vs m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_set_watermark"
      (Arg.var hp, Arg.imm kind, Arg.var val, ()) k) m := by
  refine wp_call_of_spec _ _ (hSetWm _ _ _ _ ?_)
  obtain ⟨_, hinv⟩ := hst.inv
  have hm_split := hst.mem
  unfold RedWorkMem at hm_split
  rw [fullHdr_eq_switched_sep hp h] at hm_split
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
      ArrSet h reduceArrays vs ⋆ R,
    hkind, hinv.m6.len, (fun hfalse => by cases hfalse),
    (by dsimp only [Arg.val]; unfold wmMem m6ExtBytes m6SwitchedOff
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sep_eq_mp (by ac_rfl) hm_split),
    fun ext' m' hinit' _ _ hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  unfold wmMem m6ExtBytes m6SwitchedOff at hm'
  simp only [Bool.false_eq_true, ↓reduceIte] at hm'
  have hm_back : (RedWorkMem hp h ext' vs ⋆ R) m' := by
    unfold RedWorkMem
    rw [fullHdr_eq_switched_sep hp h]
    exact sep_eq_mp (by ac_rfl) hm'
  exact hcont ext' m' (redEndSt_with_ext hst ⟨hinv.m6.cfg, hinit'.1⟩ hm_back)

public theorem red_call_classify {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {ext : List (BitVec 64)} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {force : Bool} {r : BitVec 64} {k : Tup Val [] → Expr Val Cont rs}
    (hCls : Γ.Has "kissat_classify" classifySpec)
    (hst : RedEndSt F0 F_cur hp h0 vs0 R force r h ext vs m)
    (hcont : ∀ ext' m',
      RedEndSt F0 F_cur hp h0 vs0 R force r h ext' vs m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_classify"
      (Arg.var hp, ()) k) m := by
  refine wp_call_of_spec _ _ (hCls _ _ _ _ ?_)
  obtain ⟨_, hinv⟩ := hst.inv
  refine ⟨h, ext, ArrSet h reduceArrays vs ⋆ R, hinv.m6,
    by have hm := hst.mem; unfold RedWorkMem at hm; exact sep_eq_mp (by ac_rfl) hm,
    fun ext' m' hm6' hm' => ?_⟩
  dsimp only [Arg.val] at hm'
  have hm_back : (RedWorkMem hp h ext' vs ⋆ R) m' := by
    unfold RedWorkMem; exact sep_eq_mp (by ac_rfl) hm'
  exact hcont ext' m' (redEndSt_with_ext hst hm6' hm_back)

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
