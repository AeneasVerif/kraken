/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.Base
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_learn_clause
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce_purge
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.InvHelpers
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Helpers for `kissat_learn_clause` (`Proofs.Learn.LearnClauseHelpers`)

Provides length projections/preservation, `LearnClauseSparseInvW` / `LearnClauseOtfsInvW`
preservation across all `8` callees, `LearnClauseMem` spatial carve/merge/extract/repack lemmas,
pure insertion-sort permutation/level ordering lemmas, and `LcAddClPre` / `LcNrSpec` state
packages.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `LearnClauseLengthsOk` Projections & Preservation -/

private theorem len_eq_of {α : Type _} {xs ys : List α} {n : Nat}
    (h : xs = ys) (hn : ys.length = n) : xs.length = n :=
  h ▸ hn

public theorem LearnClauseLengthsOk.toBacktrack {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) : BacktrackLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    cur_vars_le := hl.cur_vars_le
    trail_end_le := hl.trail_end_le
    propagated_le := hl.propagated_le
    values_len := hl.values_len
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    trail_len := hl.trail_len
    trail_pos_len := hl.trail_pos_len
    frame_trail_len := hl.frame_trail_len
    phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    q_stamp_len := hl.q_stamp_len
    score_len := hl.score_len }

public theorem LearnClauseLengthsOk.toAssignLvl {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) : AssignLvlLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    cur_vars_le := hl.cur_vars_le
    trail_end_le := hl.trail_end_le
    values_len := hl.values_len
    flags_len := hl.flags_len
    level_len := hl.level_len
    reason_len := hl.reason_len
    trail_len := hl.trail_len
    trail_pos_len := hl.trail_pos_len
    phases_len := hl.phases_len
    q_prev_len := hl.q_prev_len
    q_next_len := hl.q_next_len
    q_stamp_len := hl.q_stamp_len
    heap_len_arr := hl.heap_len_arr
    pos_len := hl.pos_len
    score_len := hl.score_len }

public theorem LearnClauseLengthsOk.toWatchSort {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) : WatchSortLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    wcap_lt := hl.wcap_lt
    cur_vars_le := hl.cur_vars_le
    wlen_le := hl.wlen_le
    watch_vec_len := hl.watch_vec_len
    watch_stk_len := hl.watch_stk_len
    wsort_len := hl.wsort_len }

public theorem LearnClauseLengthsOk.toNewClause {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) : NewClauseLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    wcap_lt := hl.wcap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    wlen_le := hl.wlen_le
    flags_len := hl.flags_len
    watch_vec_len := hl.watch_vec_len
    arena_len_arr := hl.arena_len_arr
    watch_stk_len := hl.watch_stk_len
    wsort_len := hl.wsort_len
    tmp_lits_len := hl.tmp_lits_len
    glue_used_len := hl.glue_used_len }

public theorem LearnClauseSparseInvW.toReducePurgeInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) :
    ReducePurgeInvW F0 F_cur hp h ext vs :=
  ⟨hi.m6, hi.lengths.toReducePurgeLengthsOk, hi.core⟩

public theorem LearnClauseSparseInvW.toEagerPre {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp new_ref : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (htmp_lt : ∀ k < h.tmp_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hnr : new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h vs.arena) :
    EagerSubsumePre h new_ref vs.lit_mark vs.values vs.tmp_lits vs.arena vs.last_learned
      vs.level vs.reason :=
  { max_vars_lt := hi.lengths.max_vars_lt
    arena_cap_lt := hi.lengths.arena_cap_lt
    cur_vars_le := hi.lengths.cur_vars_le
    arena_len_le := hi.lengths.arena_len_le
    tmp_len_le := hi.lengths.tmp_len_le
    lm_len := hi.lengths.lit_mark_len
    tmp_len_arr := hi.lengths.tmp_lits_len
    ar_len := hi.lengths.arena_len_arr
    ll_len := hi.lengths.last_learned_len
    vals_len := hi.lengths.values_len
    lvl_len := hi.lengths.level_len
    rsns_len := hi.lengths.reason_len
    lm_zero := hi.lit_mark_zero
    tmp_lits_lt := htmp_lt
    arena_struct := ArenaClausesInv.toStruct hi.core.arena
    last_learned_wf := hi.core.last_learned
    new_ref_ok := hnr }

public theorem lcLengths_of_set_tmp {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {tmp' : List (BitVec 32)}
    (ht : tmp'.length = h.max_vars.toNat) :
    LearnClauseLengthsOk h (vs.set .tmp_lits tmp') :=
  { hl with tmp_lits_len := ht }

public theorem lcLengths_of_set_iterating {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) (v : BitVec 64) :
    LearnClauseLengthsOk (h.set_iterating v) vs :=
  { hl with }

public theorem lcLengths_of_set_oom {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) (v : BitVec 64) :
    LearnClauseLengthsOk (h.set_oom v) vs :=
  { hl with }

public theorem lcLengths_of_set_arena {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {ar' : List (BitVec 32)}
    (har : ar'.length = h.arena_cap.toNat) :
    LearnClauseLengthsOk h (vs.set .arena ar') :=
  { hl with arena_len_arr := har }

public theorem lcLengths_of_backtrack {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} {te' prop' cl' unass' ta' ba' hl' qsi' qss' tgt : BitVec 64}
    (hl : LearnClauseLengthsOk h vs)
    (hp : BacktrackPost F0 F_cur h
      (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs vs' tgt) :
    LearnClauseLengthsOk (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs' := by
  have hb := hp.lengths
  have hun := hp.unowned_eq
  exact
    { max_vars_lt := hb.max_vars_lt
      arena_cap_lt := hl.arena_cap_lt
      wcap_lt := hl.wcap_lt
      delayed_cap_lt := hl.delayed_cap_lt
      scratch_cap_lt := hl.scratch_cap_lt
      cur_vars_le := hb.cur_vars_le
      arena_len_le := hl.arena_len_le
      wlen_le := hl.wlen_le
      trail_end_le := hb.trail_end_le
      propagated_le := hb.propagated_le
      values_len := hb.values_len
      flags_len := hb.flags_len
      level_len := hb.level_len
      reason_len := hb.reason_len
      trail_len := hb.trail_len
      trail_pos_len := hb.trail_pos_len
      frame_trail_len := hb.frame_trail_len
      watch_vec_len := len_eq_of (hun .watch_vec (by decide)) hl.watch_vec_len
      arena_len_arr := len_eq_of (hun .arena (by decide)) hl.arena_len_arr
      watch_stk_len := len_eq_of (hun .watch_stk (by decide)) hl.watch_stk_len
      phases_len := len_eq_of (hun .phases (by decide)) hl.phases_len
      phases_target_len := hb.phases_target_len
      phases_best_len := hb.phases_best_len
      heap_len_arr := hb.heap_len_arr
      pos_len := hb.pos_len
      q_stamp_len := hb.q_stamp_len
      wsort_len := len_eq_of (hun .wsort (by decide)) hl.wsort_len
      score_len := hb.score_len
      glue_used_len := len_eq_of (hun .glue_used (by decide)) hl.glue_used_len
      last_learned_len := len_eq_of (hun .last_learned (by decide)) hl.last_learned_len
      delayed_len_arr := len_eq_of (hun .delayed (by decide)) hl.delayed_len_arr
      scratch_buf_len := len_eq_of (hun .scratch_buf (by decide)) hl.scratch_buf_len
      red_cap_lt := hl.red_cap_lt
      extend_cap_lt := hl.extend_cap_lt
      extend_len_le := hl.extend_len_le
      mv_le_max := hl.mv_le_max
      bva_cap_eq := hl.bva_cap_eq
      frame_dec_len := len_eq_of (hun .frame_dec (by decide)) hl.frame_dec_len
      walk_best_len := len_eq_of (hun .walk_best (by decide)) hl.walk_best_len
      q_prev_len := len_eq_of (hun .q_prev (by decide)) hl.q_prev_len
      q_next_len := len_eq_of (hun .q_next (by decide)) hl.q_next_len
      work_stk1_len := len_eq_of (hun .work_stk1 (by decide)) hl.work_stk1_len
      work_stk2_len := len_eq_of (hun .work_stk2 (by decide)) hl.work_stk2_len
      red_refs_len := len_eq_of (hun .red_refs (by decide)) hl.red_refs_len
      extend_stk_len := len_eq_of (hun .extend_stk (by decide)) hl.extend_stk_len
      tmp_len_le := hl.tmp_len_le
      lit_mark_len := len_eq_of (hun .lit_mark (by decide)) hl.lit_mark_len
      tmp_lits_len := len_eq_of (hun .tmp_lits (by decide)) hl.tmp_lits_len }

public theorem lcLengths_of_assignLvl {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {lit rsn alvl : BitVec 32}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hte : h.trail_end.toNat < h.cur_vars.toNat)
    (hfl : flags'.length = h.max_vars.toNat) (hph : phases'.length = h.max_vars.toNat)
    (hqp : qp'.length = h.max_vars.toNat) (hqn : qn'.length = h.max_vars.toNat)
    (hhp : hp'.length = h.max_vars.toNat) (hps : ps'.length = h.max_vars.toNat) :
    LearnClauseLengthsOk (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl')
      (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') := by
  have hmv := hl.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hl.cur_vars_le
  have hte1 : (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl').trail_end.toNat =
      h.trail_end.toNat + 1 := bv64_add1_toNat (by omega)
  have hte_le' : (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl').trail_end.toNat ≤
      (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl').cur_vars.toNat := by
    rw [hte1]; change h.trail_end.toNat + 1 ≤ h.cur_vars.toNat; omega
  have hpr_le' : (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl').propagated.toNat ≤
      (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl').trail_end.toNat := by
    rw [hte1]; change h.propagated.toNat ≤ h.trail_end.toNat + 1
    have := hl.propagated_le; omega
  refine
    { hl with
      trail_end_le := hte_le'
      propagated_le := hpr_le'
      values_len := by
        change ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8).length =
          2 * h.max_vars.toNat
        simp [hl.values_len]
      flags_len := hfl
      level_len := by
        change (vs.level.set (lit.toNat / 2) alvl).length = h.max_vars.toNat
        simp [hl.level_len]
      reason_len := by
        change (vs.reason.set (lit.toNat / 2) _).length = h.max_vars.toNat
        simp [hl.reason_len]
      trail_len := by
        change (vs.trail.set h.trail_end.toNat lit).length = h.max_vars.toNat
        simp [hl.trail_len]
      trail_pos_len := by
        change (vs.trail_pos.set (lit.toNat / 2) _).length = h.max_vars.toNat
        simp [hl.trail_pos_len]
      phases_len := hph
      q_prev_len := hqp
      q_next_len := hqn
      heap_len_arr := hhp
      pos_len := hps }

public theorem lcLengths_of_defrag {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hw : WatchSortLengthsOk (defragHdr h wlen')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }) :
    LearnClauseLengthsOk (defragHdr h wlen')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  { hl with
    wlen_le := hw.wlen_le
    watch_vec_len := hw.watch_vec_len
    watch_stk_len := hw.watch_stk_len
    wsort_len := hw.wsort_len }

public theorem lcLengths_of_newClauseBin {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {wlen' wu' nb' : BitVec 64}
    {flags' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hn : NewClauseLengthsOk (newClauseBinHdr h wlen' wu' nb')
      { vs with
        flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
        glue_used := gu' }) :
    LearnClauseLengthsOk (newClauseBinHdr h wlen' wu' nb')
      { vs with
        flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
        glue_used := gu' } :=
  { hl with
    wlen_le := hn.wlen_le
    flags_len := hn.flags_len
    watch_vec_len := hn.watch_vec_len
    watch_stk_len := hn.watch_stk_len
    wsort_len := hn.wsort_len
    glue_used_len := hn.glue_used_len }

public theorem lcLengths_of_newClauseLarge {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {alen' wlen' wu' fred' ni' nr' : BitVec 64}
    {flags' ar' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hn : NewClauseLengthsOk (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr')
      { vs with
        flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
        wsort := wsort', glue_used := gu' }) :
    LearnClauseLengthsOk (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr')
      { vs with
        flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
        wsort := wsort', glue_used := gu' } :=
  { hl with
    arena_len_le := hn.arena_len_le
    wlen_le := hn.wlen_le
    flags_len := hn.flags_len
    arena_len_arr := hn.arena_len_arr
    watch_vec_len := hn.watch_vec_len
    watch_stk_len := hn.watch_stk_len
    wsort_len := hn.wsort_len
    glue_used_len := hn.glue_used_len }

public theorem lcLengths_of_eagerSubsume {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) {ag' nr' es' : BitVec 64} {ar' ll' : List (BitVec 32)}
    (har : ar'.length = vs.arena.length) (hll : ll'.length = 16) :
    LearnClauseLengthsOk (eagerSubsumeHdr h ag' nr' es')
      { vs with arena := ar', last_learned := ll' } :=
  { hl with
    arena_len_arr := har.trans hl.arena_len_arr
    last_learned_len := hll }

public theorem lcLengths_of_reduce {h h' : FullHdr} {vs vs_r : ArrVals}
    (hl : LearnClauseLengthsOk h vs) (hcfg : h.CfgEq h') (htl : h'.tmp_len = h.tmp_len)
    (hr : ReduceLengthsOk h' vs_r) :
    LearnClauseLengthsOk h' (patchArrs vs reduceArrays vs_r) := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  exact
    { hr with
      values_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .values) (by decide))
        hr.values_len
      flags_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .flags) (by decide))
        hr.flags_len
      level_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .level) (by decide))
        hr.level_len
      reason_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .reason) (by decide))
        hr.reason_len
      trail_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .trail) (by decide))
        hr.trail_len
      trail_pos_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .trail_pos) (by decide))
        hr.trail_pos_len
      frame_trail_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .frame_trail) (by decide)) hr.frame_trail_len
      watch_vec_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .watch_vec) (by decide))
        hr.watch_vec_len
      arena_len_arr := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .arena) (by decide))
        hr.arena_len_arr
      watch_stk_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .watch_stk) (by decide))
        hr.watch_stk_len
      phases_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .phases) (by decide))
        hr.phases_len
      phases_target_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .phases_target) (by decide)) hr.phases_target_len
      phases_best_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .phases_best) (by decide)) hr.phases_best_len
      heap_len_arr := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .heap) (by decide))
        hr.heap_len_arr
      pos_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .pos) (by decide)) hr.pos_len
      q_stamp_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .q_stamp) (by decide))
        hr.q_stamp_len
      wsort_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .wsort) (by decide))
        hr.wsort_len
      score_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .score) (by decide))
        hr.score_len
      last_learned_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .last_learned) (by decide)) hr.last_learned_len
      delayed_len_arr := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .delayed) (by decide))
        hr.delayed_len_arr
      scratch_buf_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .scratch_buf) (by decide)) hr.scratch_buf_len
      frame_dec_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .frame_dec) (by decide))
        hr.frame_dec_len
      walk_best_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .walk_best) (by decide))
        hr.walk_best_len
      q_prev_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .q_prev) (by decide))
        hr.q_prev_len
      q_next_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .q_next) (by decide))
        hr.q_next_len
      work_stk1_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .work_stk1) (by decide))
        hr.work_stk1_len
      work_stk2_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .work_stk2) (by decide))
        hr.work_stk2_len
      red_refs_len := len_eq_of (patchArrs_mem vs reduceArrays vs_r (a := .red_refs) (by decide))
        hr.red_refs_len
      extend_stk_len := len_eq_of
        (patchArrs_mem vs reduceArrays vs_r (a := .extend_stk) (by decide)) hr.extend_stk_len
      tmp_len_le := by rw [htl, hmv]; exact hl.tmp_len_le
      lit_mark_len := len_eq_of
        (patchArrs_not_mem vs reduceArrays vs_r (a := .lit_mark) (by decide))
        (hmv ▸ hl.lit_mark_len)
      tmp_lits_len := len_eq_of
        (patchArrs_not_mem vs reduceArrays vs_r (a := .tmp_lits) (by decide))
        (hmv ▸ hl.tmp_lits_len) }

public theorem lcLengths_of_reducePurge {h h' : FullHdr} {vs vs_r : ArrVals}
    (hl : LearnClauseLengthsOk h vs) (hcfg : h.CfgEq h') (htl : h'.tmp_len = h.tmp_len)
    (hext : h'.extend_len = h.extend_len) (hr : ReducePurgeLengthsOk h' vs_r) :
    LearnClauseLengthsOk h' (patchArrs vs reducePurgeArrays vs_r) := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hdmv : h'.d.mv = h.d.mv := congrArg FullHdrCfg.mv hcfg
  have hbva : h'.bva_cap = h.bva_cap := congrArg FullHdrCfg.bva_cap hcfg
  exact
    { hr with
      values_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .values) (by decide)) hr.values_len
      flags_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .flags) (by decide)) hr.flags_len
      level_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .level) (by decide)) hr.level_len
      reason_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .reason) (by decide)) hr.reason_len
      trail_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .trail) (by decide)) hr.trail_len
      trail_pos_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .trail_pos) (by decide)) hr.trail_pos_len
      frame_trail_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .frame_trail) (by decide))
        hr.frame_trail_len
      watch_vec_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .watch_vec) (by decide)) hr.watch_vec_len
      arena_len_arr := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .arena) (by decide)) hr.arena_len_arr
      watch_stk_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .watch_stk) (by decide)) hr.watch_stk_len
      phases_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .phases) (by decide)) hr.phases_len
      phases_target_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .phases_target) (by decide))
        hr.phases_target_len
      phases_best_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .phases_best) (by decide)) hr.phases_best_len
      heap_len_arr := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .heap) (by decide)) hr.heap_len_arr
      pos_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .pos) (by decide)) hr.pos_len
      q_stamp_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .q_stamp) (by decide)) hr.q_stamp_len
      wsort_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .wsort) (by decide)) hr.wsort_len
      score_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .score) (by decide)) hr.score_len
      last_learned_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .last_learned) (by decide))
        hr.last_learned_len
      delayed_len_arr := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .delayed) (by decide)) hr.delayed_len_arr
      scratch_buf_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .scratch_buf) (by decide)) hr.scratch_buf_len
      red_cap_lt := by rw [hrc]; exact hl.red_cap_lt
      extend_cap_lt := by rw [hec]; exact hl.extend_cap_lt
      extend_len_le := by rw [hext, hec]; exact hl.extend_len_le
      mv_le_max := by rw [hdmv, hmv]; exact hl.mv_le_max
      bva_cap_eq := by rw [hbva, hmv, hdmv]; exact hl.bva_cap_eq
      frame_dec_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .frame_dec) (by decide))
        (hmv ▸ hl.frame_dec_len)
      walk_best_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .walk_best) (by decide))
        (hmv ▸ hl.walk_best_len)
      q_prev_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .q_prev) (by decide)) hr.q_prev_len
      q_next_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .q_next) (by decide)) hr.q_next_len
      glue_used_len := len_eq_of
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .glue_used) (by decide)) hr.glue_used_len
      work_stk1_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .work_stk1) (by decide))
        (hmv ▸ hl.work_stk1_len)
      work_stk2_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .work_stk2) (by decide))
        (hmv ▸ hl.work_stk2_len)
      red_refs_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .red_refs) (by decide))
        (hrc ▸ hl.red_refs_len)
      extend_stk_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .extend_stk) (by decide))
        (hec ▸ hl.extend_stk_len)
      tmp_len_le := by rw [htl, hmv]; exact hl.tmp_len_le
      lit_mark_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .lit_mark) (by decide))
        (hmv ▸ hl.lit_mark_len)
      tmp_lits_len := len_eq_of
        (patchArrs_not_mem vs reducePurgeArrays vs_r (a := .tmp_lits) (by decide))
        (hmv ▸ hl.tmp_lits_len) }

/-! ## 2. Invariant Preservation Across All `8` Callees -/

private theorem arenaClausesInv_congr_hdr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur h ar)
    (hal : h'.arena_len = h.arena_len) (hcv : h'.cur_vars = h.cur_vars) :
    ArenaClausesInv F_cur h' ar := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  exact
    { len_ok := hal.symm ▸ ha.len_ok
      refs_wf := fun r hr => by rw [hrefs] at hr; rw [hal]; exact ha.refs_wf r hr
      shrk_term := fun r hr => by rw [hrefs] at hr; rw [hal]; exact ha.shrk_term r hr
      lits_lt := fun r hr => by rw [hrefs] at hr; rw [hcv]; exact ha.lits_lt r hr
      entails := fun r hr => by rw [hrefs] at hr; exact ha.entails r hr }

private theorem arenaVarsNodup_congr_hdr {h h' : FullHdr} {ar : List (BitVec 32)}
    (hnd : ArenaVarsNodup h ar) (hal : h'.arena_len = h.arena_len) :
    ArenaVarsNodup h' ar := by
  have hrefs : arenaClauseRefs h' ar = arenaClauseRefs h ar := by
    unfold arenaClauseRefs; rw [hal]
  intro r hr hng; rw [hrefs] at hr; exact hnd r hr hng

public theorem reduceSparseCore_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 vs2 : ArrVals}
    (hc : ReduceSparseCoreInvW F0 F_cur h vs1)
    (h1 : vs2.arena = vs1.arena) (h2 : vs2.watch_vec = vs1.watch_vec)
    (h3 : vs2.watch_stk = vs1.watch_stk) (h4 : vs2.last_learned = vs1.last_learned)
    (h5 : vs2.trail = vs1.trail) (h6 : vs2.values = vs1.values)
    (h7 : vs2.level = vs1.level) (h8 : vs2.reason = vs1.reason)
    (h9 : vs2.trail_pos = vs1.trail_pos) (h10 : vs2.frame_trail = vs1.frame_trail) :
    ReduceSparseCoreInvW F0 F_cur h vs2 :=
  { ext_sound := hc.ext_sound
    inconsistent_sound := hc.inconsistent_sound
    dense_zero := hc.dense_zero
    arena := h1 ▸ hc.arena
    arena_nodup := h1 ▸ hc.arena_nodup
    watches := h1 ▸ h2 ▸ h3 ▸ hc.watches
    last_learned := h1 ▸ h4 ▸ hc.last_learned
    cur_level_le := hc.cur_level_le
    trail_lits_lt := h5 ▸ hc.trail_lits_lt
    trail_vars_nodup := h5 ▸ hc.trail_vars_nodup
    vals_domain := h6 ▸ hc.vals_domain
    vals_neg_iff := h6 ▸ hc.vals_neg_iff
    trail_vals_true := h5 ▸ h6 ▸ hc.trail_vals_true
    vals_pos_on_trail := h5 ▸ h6 ▸ h7 ▸ hc.vals_pos_on_trail
    vals_lvl_le := h6 ▸ h7 ▸ hc.vals_lvl_le
    dec_earliest := h5 ▸ h7 ▸ h8 ▸ hc.dec_earliest
    levels_inhabited := h5 ▸ h7 ▸ hc.levels_inhabited
    vals_level0_sound := h6 ▸ h7 ▸ hc.vals_level0_sound
    trail_pos_inv := h5 ▸ h9 ▸ hc.trail_pos_inv
    vals_level0_rsn_none := h6 ▸ h7 ▸ h8 ▸ hc.vals_level0_rsn_none
    frame_trail_lt := h10 ▸ hc.frame_trail_lt
    frame_trail_mono := h10 ▸ hc.frame_trail_mono
    frame_trail_before_lt := h5 ▸ h7 ▸ h10 ▸ hc.frame_trail_before_lt
    reason_inv := h1 ▸ h5 ▸ h6 ▸ h7 ▸ h8 ▸ hc.reason_inv
    reason_lit_mem := h1 ▸ h5 ▸ h8 ▸ hc.reason_lit_mem }

public theorem learnOtfs_with_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseOtfsInvW F0 F_cur hp h ext vs) {tmp' : List (BitVec 32)}
    (ht : tmp'.length = h.max_vars.toNat) :
    LearnClauseOtfsInvW F0 F_cur hp h ext (vs.set .tmp_lits tmp') :=
  { m6 := hi.m6
    lengths := lcLengths_of_set_tmp hi.lengths ht
    core := { hi.core with }
    last_learned := hi.last_learned
    first_red_ok := hi.first_red_ok
    frame_dec_ok := hi.frame_dec_ok
    lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_backtrack {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs vs' : ArrVals}
    {te' prop' cl' unass' ta' ba' hl' qsi' qss' tgt : BitVec 64}
    (hi : LearnClauseOtfsInvW F0 F_cur hp h ext vs)
    (hpst : BacktrackPost F0 F_cur h
      (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') vs vs' tgt)
    (hlt : tgt.toNat < h.cur_level.toNat) :
    LearnClauseSparseInvW F0 F_cur hp
      (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss') ext vs' := by
  have hun := hpst.unowned_eq
  have hcl_le : (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss').cur_level.toNat ≤
      h.cur_level.toNat := by
    rw [hpst.cur_level_eq]; exact Nat.min_le_left _ _
  have har_eq : vs'.arena = vs.arena := hun .arena (by decide)
  have hll_eq : vs'.last_learned = vs.last_learned := hun .last_learned (by decide)
  have hfd_eq : vs'.frame_dec = vs.frame_dec := hun .frame_dec (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
  have hll' : LastLearnedWf (backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss')
      vs'.arena vs'.last_learned := by
    rw [har_eq, hll_eq]; exact hi.last_learned
  refine
    { m6 := hi.m6
      lengths := lcLengths_of_backtrack hi.lengths hpst
      core := (hpst.sparse_of_otfs hlt).toReduce hll'
      first_red_ok := by rw [har_eq]; exact hi.first_red_ok
      frame_dec_ok := fun L hL1 hL2 => by
        rw [hfd_eq]; exact hi.frame_dec_ok L hL1 (Nat.le_trans hL2 hcl_le)
      lit_mark_zero := by rw [hlm_eq]; exact hi.lit_mark_zero }

public theorem learnSparse_of_assignLvl {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) {lit rsn alvl : BitVec 32}
    {flags' qp' qn' hp' ps' : List (BitVec 32)} {phases' : List (BitVec 8)}
    {unass' unfl' qsi' qss' qf' ql' hl' : BitVec 64}
    (hfl : flags'.length = h.max_vars.toNat) (hph : phases'.length = h.max_vars.toNat)
    (hqp : qp'.length = h.max_vars.toNat) (hqn : qn'.length = h.max_vars.toNat)
    (hhp : hp'.length = h.max_vars.toNat) (hps : ps'.length = h.max_vars.toNat)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat) (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (halvl_le : alvl.toNat ≤ h.cur_level.toNat) (hpos_rsn : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32)
    (hl0 : alvl = 0#32 → (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hrsn : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ot]) ∧
        (((vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs.level[ot / 2]?.getD 0#32).toNat ≤ alvl.toNat)
      else
        rsn.toNat ∈ arenaClauseRefs h vs.arena ∧ arenaClauseGarb vs.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
          q = lit.toNat ∨
          ((vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ m < h.trail_end.toNat, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs.level[q / 2]?.getD 0#32).toNat ≤ alvl.toNat)
    (hrsn_mem : 0 < alvl.toNat → rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      lit.toNat ∈ arenaClauseLits vs.arena rsn.toNat) :
    LearnClauseSparseInvW F0 F_cur hp (assignLvlDeactHdr h unass' unfl' qsi' qss' qf' ql' hl')
      ext (assignLvlDeactArrVals h vs lit rsn alvl flags' qp' qn' hp' ps' phases') := by
  have hls := ReduceSparseCoreInvW.toLearnSparse hi.core
  have hte := learnOtfs_trail_end_lt_of_unassigned hls.toLearnOtfsCoreInvW hlit hun
  have hcore' := learnSparse_of_assignLvlDeact
    (unfl' := unfl') (qsi' := qsi') (qss' := qss') (qf' := qf') (ql' := ql') (hl' := hl')
    (qp' := qp') (qn' := qn') (hp' := hp') (ps' := ps')
    (chronoAssign_preserves_learnSparse hls (LearnClauseLengthsOk.toAssignLvl hi.lengths)
      (flags' := flags') (phases' := phases') (unass' := unass')
      hlit hun halvl_le hpos_rsn hl0 hrsn hrsn_mem)
  refine
    { m6 := hi.m6
      lengths := lcLengths_of_assignLvl hi.lengths hte hfl hph hqp hqn hhp hps
      core := hcore'.toReduce hi.core.last_learned
      first_red_ok := hi.first_red_ok
      frame_dec_ok := hi.frame_dec_ok
      lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_set_iterating {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) (v : BitVec 64) :
    LearnClauseSparseInvW F0 F_cur hp (h.set_iterating v) ext vs :=
  { m6 := hi.m6
    lengths := lcLengths_of_set_iterating hi.lengths v
    core :=
      { hi.core with
        arena := arenaClausesInv_congr_hdr hi.core.arena rfl rfl
        arena_nodup := arenaVarsNodup_congr_hdr hi.core.arena_nodup rfl
        watches := sparseWatches_of_refs_subset (h' := h.set_iterating v) hi.core.watches rfl rfl
          (fun _ hr => hr) hi.core.watches.srch_ok (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩) }
    first_red_ok := hi.first_red_ok
    frame_dec_ok := hi.frame_dec_ok
    lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_set_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) (v : BitVec 64)
    (hv : v ≠ 0#64 := by decide) :
    LearnClauseSparseInvW F0 F_cur hp (h.set_oom v) ext vs :=
  { m6 := hi.m6
    lengths := lcLengths_of_set_oom hi.lengths v
    core :=
      { hi.core with
        arena := arenaClausesInv_congr_hdr hi.core.arena rfl rfl
        arena_nodup := arenaVarsNodup_congr_hdr hi.core.arena_nodup rfl
        watches := sparseWatches_of_refs_subset (h' := h.set_oom v) hi.core.watches rfl rfl
          (fun _ hr => hr) hi.core.watches.srch_ok (fun _ _ h0 => absurd h0 hv) }
    first_red_ok := hi.first_red_ok
    frame_dec_ok := hi.frame_dec_ok
    lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_defrag {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    (hwl : WatchSortLengthsOk (defragHdr h wlen')
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' })
    (hlay : WatchStackLayout (defragHdr h wlen') wvec' wstk')
    (hsame : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    LearnClauseSparseInvW F0 F_cur hp (defragHdr h wlen') ext
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } :=
  { m6 := hi.m6
    lengths := lcLengths_of_defrag hi.lengths hwl
    core :=
      { hi.core with
        arena := arenaClausesInv_congr_hdr hi.core.arena rfl rfl
        arena_nodup := arenaVarsNodup_congr_hdr hi.core.arena_nodup rfl
        watches := sparseWatches_of_same_slices (h' := defragHdr h wlen') hi.core.watches rfl
          hlay (fun _ hr => hr) hsame hi.core.watches.srch_ok
          (fun _ _ h0 hng => ⟨h0, hng, rfl, rfl⟩) }
    first_red_ok := hi.first_red_ok
    frame_dec_ok := hi.frame_dec_ok
    lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_reduce {F0 : CNF Nat} {F_cur : List (List Nat)} {hp r : BitVec 64}
    {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs vs_r : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (hf : ReduceForcePost F0 F_cur hp h h' ext' vs vs_r r) :
    LearnClauseSparseInvW F0 F_cur hp h' ext' (patchArrs vs reduceArrays vs_r) := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hf.cfg_eq
  have hfd_eq : (patchArrs vs reduceArrays vs_r).frame_dec = vs_r.frame_dec :=
    patchArrs_mem vs reduceArrays vs_r (a := .frame_dec) (by decide)
  have hlm_eq : (patchArrs vs reduceArrays vs_r).lit_mark = vs.lit_mark :=
    patchArrs_not_mem vs reduceArrays vs_r (a := .lit_mark) (by decide)
  refine
    { m6 := hf.invW.m6
      lengths := lcLengths_of_reduce hi.lengths hf.cfg_eq hf.tmp_len_eq hf.invW.lengths
      core := reduceSparseCore_congr_vals hf.invW.core
        (patchArrs_mem vs reduceArrays vs_r (a := .arena) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .watch_vec) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .watch_stk) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .last_learned) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .trail) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .values) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .level) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .reason) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .trail_pos) (by decide))
        (patchArrs_mem vs reduceArrays vs_r (a := .frame_trail) (by decide))
      first_red_ok := by
        have har_eq : (patchArrs vs reduceArrays vs_r).arena = vs_r.arena :=
          patchArrs_mem vs reduceArrays vs_r (a := .arena) (by decide)
        rw [har_eq]
        exact hf.invW.first_red_ok
      frame_dec_ok := fun L h1 h2 => by rw [hfd_eq]; exact hf.invW.frame_dec_ok L h1 h2
      lit_mark_zero := fun l hl => by rw [hlm_eq]; exact hi.lit_mark_zero l (hmv ▸ hl) }

public theorem learnSparse_of_reducePurge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp r : BitVec 64} {h h' : FullHdr} {ext ext' : List (BitVec 64)} {vs vs_r : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (hpst : ReducePurgePost F0 F_cur hp h h' ext' vs vs_r r) :
    LearnClauseSparseInvW F0 F_cur hp h' ext' (patchArrs vs reducePurgeArrays vs_r) := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hfd_eq : (patchArrs vs reducePurgeArrays vs_r).frame_dec = vs.frame_dec :=
    patchArrs_not_mem vs reducePurgeArrays vs_r (a := .frame_dec) (by decide)
  have hlm_eq : (patchArrs vs reducePurgeArrays vs_r).lit_mark = vs.lit_mark :=
    patchArrs_not_mem vs reducePurgeArrays vs_r (a := .lit_mark) (by decide)
  refine
    { m6 := hpst.invW.m6
      lengths := lcLengths_of_reducePurge hi.lengths hpst.cfg_eq hpst.tmp_len_eq hpst.extend_len_eq
        hpst.invW.lengths
      core := reduceSparseCore_congr_vals hpst.invW.core
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .arena) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .watch_vec) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .watch_stk) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .last_learned) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .trail) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .values) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .level) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .reason) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .trail_pos) (by decide))
        (patchArrs_mem vs reducePurgeArrays vs_r (a := .frame_trail) (by decide))
      first_red_ok := by
        have har_eq : (patchArrs vs reducePurgeArrays vs_r).arena = vs_r.arena :=
          patchArrs_mem vs reducePurgeArrays vs_r (a := .arena) (by decide)
        rw [har_eq]
        exact hpst.first_red_pres hi.first_red_ok
      frame_dec_ok := fun L h1 h2 => by
        rw [hfd_eq, hpst.cur_vars_eq]
        exact hi.frame_dec_ok L h1 (Nat.le_trans h2 hpst.cur_level_le)
      lit_mark_zero := fun l hl => by rw [hlm_eq]; exact hi.lit_mark_zero l (hmv ▸ hl) }

public theorem learnSparse_of_newClauseBin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp wlen' wu' nb' : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {flags' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (hn : NewClauseLengthsOk (newClauseBinHdr h wlen' wu' nb')
      { vs with
        flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
        glue_used := gu' })
    (hw : SparseWatchesInv F_cur (newClauseBinHdr h wlen' wu' nb') vs.arena wvec' wstk') :
    LearnClauseSparseInvW F0 F_cur hp (newClauseBinHdr h wlen' wu' nb') ext
      { vs with
        flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort',
        glue_used := gu' } :=
  { m6 := hi.m6
    lengths := lcLengths_of_newClauseBin hi.lengths hn
    core :=
      { hi.core with
        arena := arenaClausesInv_congr_hdr hi.core.arena rfl rfl
        arena_nodup := arenaVarsNodup_congr_hdr hi.core.arena_nodup rfl
        watches := hw }
    first_red_ok := hi.first_red_ok
    frame_dec_ok := hi.frame_dec_ok
    lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_newClauseLarge {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp alen' wlen' wu' fred' ni' nr' : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {flags' ar' wvec' wstk' wsort' gu' : List (BitVec 32)}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (hn : NewClauseLengthsOk (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr')
      { vs with
        flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
        wsort := wsort', glue_used := gu' })
    (ha' : ArenaClausesInv F_cur (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ar')
    (hnd' : ArenaVarsNodup (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ar')
    (hw' : SparseWatchesInv F_cur (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ar'
      wvec' wstk')
    (hfrok : FirstReducibleOk h vs.arena →
      FirstReducibleOk (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ar')
    (hpres : ∀ ref ∈ arenaClauseRefs h vs.arena,
      ref ∈ arenaClauseRefs (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ar' ∧
      arenaClauseGarb ar' ref = arenaClauseGarb vs.arena ref ∧
      arenaClauseLits ar' ref = arenaClauseLits vs.arena ref) :
    LearnClauseSparseInvW F0 F_cur hp (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ext
      { vs with
        flags := flags', arena := ar', watch_vec := wvec', watch_stk := wstk',
        wsort := wsort', glue_used := gu' } := by
  refine
    { m6 := hi.m6
      lengths := lcLengths_of_newClauseLarge hi.lengths hn
      core :=
        { hi.core with
          arena := ha'
          arena_nodup := hnd'
          watches := hw'
          last_learned := lastLearnedWf_of_refs_subset hi.core.last_learned
            (fun r hr => (hpres r hr).1)
          reason_inv := fun idx hidx hne => by
            have hrs := hi.core.reason_inv idx hidx hne
            dsimp only at hrs ⊢
            split
            · rename_i hbin; rw [ite_eq_left hbin] at hrs; exact hrs
            · rename_i hlg; rw [ite_eq_right hlg] at hrs
              obtain ⟨hrr, hng, hall⟩ := hrs
              obtain ⟨hrr', hng', hlits'⟩ := hpres _ hrr
              exact ⟨hrr', hng'.trans hng, fun q hq => hall q (hlits' ▸ hq)⟩
          reason_lit_mem := fun idx hidx hne hlg => by
            have hrs := hi.core.reason_inv idx hidx hne
            dsimp only at hrs
            rw [ite_eq_right (fun hc => hc hlg)] at hrs
            dsimp only
            rw [(hpres _ hrs.1).2.2]
            exact hi.core.reason_lit_mem idx hidx hne hlg }
      first_red_ok := hfrok hi.first_red_ok
      frame_dec_ok := hi.frame_dec_ok
      lit_mark_zero := hi.lit_mark_zero }

public theorem learnSparse_of_orUsed31 {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs) {cref : Nat}
    (hcref : cref ∈ arenaClauseRefs h vs.arena) (hng : arenaClauseGarb vs.arena cref = false) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| (31#32 <<< 27))
    let vs' := vs.set .arena ar'
    LearnClauseSparseInvW F0 F_cur hp h ext vs' ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r) := by
  intro ar' vs'
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    rw [hi.lengths.arena_len_arr]; exact hi.lengths.arena_len_le
  obtain ⟨hc', hrefs, hprops⟩ := orUsed31_preserves_reduceSparse hal hi.core hcref hng
  refine ⟨{ m6 := hi.m6
            lengths := lcLengths_of_set_arena hi.lengths (by simp [ar', hi.lengths.arena_len_arr])
            core := hc'
            first_red_ok :=
              firstReducibleOk_of_refs_subset hi.first_red_ok rfl (fun r hr => hrefs.symm ▸ hr)
            frame_dec_ok := hi.frame_dec_ok
            lit_mark_zero := hi.lit_mark_zero }, hrefs, hprops⟩

public theorem learnSparse_of_eagerSubsume {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp ag' nr' es' : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {ar' ll' : List (BitVec 32)}
    (hi : LearnClauseSparseInvW F0 F_cur hp h ext vs)
    (hrel : EagerSubsumeArenaRel h vs.values vs.level vs.reason vs.arena ar')
    (hll_len : ll'.length = 16)
    (hll_wf : LastLearnedWf (eagerSubsumeHdr h ag' nr' es') ar' ll') :
    LearnClauseSparseInvW F0 F_cur hp (eagerSubsumeHdr h ag' nr' es') ext
      { vs with arena := ar', last_learned := ll' } := by
  let h' := eagerSubsumeHdr h ag' nr' es'
  have hrefs : arenaClauseRefs h' ar' = arenaClauseRefs h vs.arena := hrel.refs_eq
  have ha' : ArenaClausesInv F_cur h' ar' :=
    arenaClausesInv_congr_hdr (hrel.preserve_arenaClausesInv hi.core.arena) rfl rfl
  have hnd' : ArenaVarsNodup h' ar' :=
    arenaVarsNodup_congr_hdr (hrel.preserve_arenaVarsNodup hi.core.arena_nodup) rfl
  refine
    { m6 := hi.m6
      lengths := lcLengths_of_eagerSubsume hi.lengths hrel.ar_len hll_len
      core :=
        { hi.core with
          arena := ha'
          arena_nodup := hnd'
          watches := sparseWatches_of_refs_subset (h' := h') hi.core.watches rfl rfl
            (fun r hr => hrefs ▸ hr)
            (fun r hr hng => by
              rw [hrefs] at hr
              have hng0 := hrel.garb_mono r hr (by simpa [arenaClauseGarb, arenaHdr] using hng)
              have hs := hi.core.watches.srch_ok r hr hng0
              have hsz := hrel.size_eq r hr
              unfold arenaClauseSize at hsz
              dsimp only
              rw [hrel.srch_eq r hr, hsz]
              exact hs)
            (fun r hr hoom hng => by
              have hng0 := hrel.garb_mono r hr (by simpa [arenaClauseGarb, arenaHdr] using hng)
              have hwf0 := hi.core.arena.refs_wf r hr
              have hsz3 : 3 ≤ arenaClauseSize vs.arena r := hwf0.2.1
              have hsz3' : 3 ≤ arenaClauseSize ar' r := (hrel.size_eq r hr).symm ▸ hsz3
              have hal : h.arena_len.toNat ≤ vs.arena.length := by
                rw [hi.lengths.arena_len_arr]; exact hi.lengths.arena_len_le
              have hbd0 : r + 3 + arenaClauseSize vs.arena r ≤ vs.arena.length := by
                have := hwf0.2.2.1; have := hwf0.2.2.2.1; omega
              have hbd' : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
                rw [hrel.size_eq r hr, hrel.ar_len]; exact hbd0
              have hle := hrel.lits_eq r hr
              have hl3 : ar'[r + 3]? = vs.arena[r + 3]? := by
                have h3 : (arenaClauseLits ar' r)[0]? = (arenaClauseLits vs.arena r)[0]? := by
                  rw [hle]
                unfold arenaClauseLits at h3
                rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                  List.getElem?_drop, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                  List.getElem?_drop, List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega)] at h3
                simp only [Option.map_some, Option.some.injEq] at h3
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
                exact congrArg some (BitVec.eq_of_toNat_eq h3)
              have hl4 : ar'[r + 4]? = vs.arena[r + 4]? := by
                have h4 : (arenaClauseLits ar' r)[1]? = (arenaClauseLits vs.arena r)[1]? := by
                  rw [hle]
                unfold arenaClauseLits at h4
                rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                  List.getElem?_drop, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                  List.getElem?_drop, List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega)] at h4
                simp only [Option.map_some, Option.some.injEq] at h4
                rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
                exact congrArg some (BitVec.eq_of_toNat_eq h4)
              exact ⟨hoom, by simpa [arenaClauseGarb, arenaHdr] using hng0, hl3, hl4⟩)
          last_learned := hll_wf
          reason_inv := fun idx hidx hne => by
            have hrs := hi.core.reason_inv idx hidx hne
            dsimp only at hrs ⊢
            split
            · rename_i hbin; rw [ite_eq_left hbin] at hrs; exact hrs
            · rename_i hlg; rw [ite_eq_right hlg] at hrs
              have hlg0 : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                  0x80000000#32) = 0#32 := Decidable.byContradiction hlg
              obtain ⟨hrr, hng, hall⟩ := hrs
              have hp_lt := hi.core.trail_lits_lt idx hidx
              have hval1 := hi.core.trail_vals_true idx hidx
              have hlv_pos : 0 <
                  (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
                rcases Nat.eq_zero_or_pos
                  (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat with hz | hp
                · exact absurd (hi.core.level0_rsn_none idx hidx hz) hne
                · exact hp
              have hmem := hi.core.reason_lit_mem idx hidx hne hlg0
              have hng' := hrel.active_rsn_live _ hrr hng
                ⟨_, hmem, hp_lt, hval1, hlv_pos, rfl⟩
              exact ⟨hrefs ▸ hrr, hng', fun q hq => hall q (hrel.lits_eq _ hrr ▸ hq)⟩
          reason_lit_mem := fun idx hidx hne hlg => by
            have hrs := hi.core.reason_inv idx hidx hne
            dsimp only at hrs
            rw [ite_eq_right (fun hc => hc hlg)] at hrs
            dsimp only
            rw [hrel.lits_eq _ hrs.1]
            exact hi.core.reason_lit_mem idx hidx hne hlg }
      first_red_ok :=
        firstReducibleOk_of_refs_subset hi.first_red_ok rfl (fun r hr => hrefs.symm ▸ hr)
      frame_dec_ok := hi.frame_dec_ok
      lit_mark_zero := hi.lit_mark_zero }

/-! ## 3. `LearnClauseMem` Spatial Carve / Merge / Extract / Repack Helpers -/

private theorem sep_swap_mid {P A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (A ⋆ (B ⋆ R))) m) : (P ⋆ (B ⋆ (A ⋆ R))) m := by
  have heq : (A ⋆ (B ⋆ R)) = (B ⋆ (A ⋆ R)) := by
    rw [← sep_assoc, sep_comm A B, sep_assoc]
  rwa [heq] at h

public theorem learnMem_focus_hdr {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h learnClauseArrays vs ⋆ R)) m := by
  dsimp only [LearnClauseMem] at hm; simp only [sep_assoc] at hm ⊢; exact hm

public theorem learnMem_unfocus_hdr {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h learnClauseArrays vs ⋆ R)) m) :
    (LearnClauseMem hp h ext vs ⋆ R) m := by
  dsimp only [LearnClauseMem]; simp only [sep_assoc] at hm ⊢; exact hm

public theorem learnMem_focus_arrs {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h learnClauseArrays vs ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
  dsimp only [LearnClauseMem] at hm
  simp only [sep_assoc] at hm ⊢
  exact sep_swap_mid hm

public theorem learnMem_unfocus_arrs {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h learnClauseArrays vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m) :
    (LearnClauseMem hp h ext vs ⋆ R) m := by
  dsimp only [LearnClauseMem]; simp only [sep_assoc] at hm ⊢
  exact sep_swap_mid hm

public theorem learnMem_carve_sub {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {sub : List ArrayFieldTag} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ learnClauseArrays) (hnd : sub.Nodup)
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ sub)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m :=
  arrSet_carve_mem hsub learnClauseArrays_nodup hnd (learnMem_focus_arrs hm)

public theorem learnMem_merge_sub {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs vs' : ArrVals} {sub : List ArrayFieldTag} {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ learnClauseArrays) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hun : ∀ a, a ∉ sub → vs' a = vs a)
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ sub)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m') :
    (LearnClauseMem hp h' ext vs' ⋆ R) m' :=
  learnMem_unfocus_arrs (arrSet_merge_mem hsub learnClauseArrays_nodup hnd hcfg hun hm')

public theorem learnMem_carve_ext_sub {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {sub : List ArrayFieldTag} {R : Mem 64 → Prop} {m : Mem 64}
    (hsub : sub ⊆ learnClauseArrays) (hnd : sub.Nodup)
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs) ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ sub)) vs ⋆ R)) m := by
  dsimp only [LearnClauseMem] at hm
  have h1 : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) ⋆
      ArrSet h learnClauseArrays vs ⋆ R) m := by
    simpa only [sep_assoc] using hm
  have h2 := arrSet_carve_mem hsub learnClauseArrays_nodup hnd h1
  simpa only [sep_assoc] using h2

public theorem learnMem_merge_patch_ext_sub {hp : BitVec 64} {h h' : FullHdr}
    {ext' : List (BitVec 64)} {vs vs' : ArrVals} {sub : List ArrayFieldTag}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hsub : sub ⊆ learnClauseArrays) (hnd : sub.Nodup) (hcfg : h.CfgEq h')
    (hm' : ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs') ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ sub)) vs ⋆ R)) m') :
    (LearnClauseMem hp h' ext' (patchArrs vs sub vs') ⋆ R) m' := by
  have h1 : ((Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext') ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ sub)) vs ⋆ R)) m' := by
    simpa only [sep_assoc] using hm'
  have h2 := arrSet_merge_patch_mem hsub learnClauseArrays_nodup hnd hcfg h1
  dsimp only [LearnClauseMem]; simpa only [sep_assoc] using h2

private theorem arrSet_eagerSub_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h eagerSubArrays vs =
      (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.last_learned vs.last_learned ⋆
       array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
       array (t := i32) h.reason vs.reason) := by
  simp only [eagerSubArrays, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, sep_emp, sep_assoc]
  rfl

public theorem learnMem_open_eagerSub {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (EagerSubsumeMem hp h vs.lit_mark vs.values vs.tmp_lits vs.arena vs.last_learned
      vs.level vs.reason ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ eagerSubArrays)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m := by
  have h1 := learnMem_carve_sub eagerSubArrays_subset_learn eagerSubArrays_nodup hm
  rw [arrSet_eagerSub_eq] at h1
  dsimp only [EagerSubsumeMem]; simp only [sep_assoc] at h1 ⊢; exact h1

public theorem learnMem_close_eagerSub {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {ar' ll' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcfg : h.CfgEq h')
    (hm' : (EagerSubsumeMem hp h' vs.lit_mark vs.values vs.tmp_lits ar' ll'
      vs.level vs.reason ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ eagerSubArrays)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m') :
    (LearnClauseMem hp h' ext { vs with arena := ar', last_learned := ll' } ⋆ R) m' := by
  let vs' : ArrVals := { vs with arena := ar', last_learned := ll' }
  have h1 : (Eq (h'.At hp) ⋆ ArrSet h' eagerSubArrays vs' ⋆
      (ArrSet h (learnClauseArrays.filter (· ∉ eagerSubArrays)) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m' := by
    rw [arrSet_eagerSub_eq]
    dsimp only [EagerSubsumeMem] at hm'
    simp only [sep_assoc, vs'] at hm' ⊢; exact hm'
  exact learnMem_merge_sub eagerSubArrays_subset_learn eagerSubArrays_nodup hcfg
    (fun a ha => by cases a <;> first | (exfalso; exact ha (by decide)) | rfl) h1

public theorem learnMem_extract_values {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      (ArrSet h (learnClauseArrays.erase .values) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m :=
  arrSet_extract_mem (by decide : ArrayFieldTag.values ∈ learnClauseArrays) (learnMem_focus_arrs hm)

public theorem learnMem_repack_values {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      (ArrSet h (learnClauseArrays.erase .values) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m) :
    (LearnClauseMem hp h ext vs ⋆ R) m := by
  refine learnMem_unfocus_arrs ?_
  rw [ArrSet.extract (by decide : ArrayFieldTag.values ∈ learnClauseArrays)]
  simp only [sep_assoc] at hm ⊢; exact hm

public theorem learnMem_extract_arena {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (ArrSet h (learnClauseArrays.erase .arena) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m :=
  arrSet_extract_mem (by decide : ArrayFieldTag.arena ∈ learnClauseArrays) (learnMem_focus_arrs hm)

public theorem learnMem_repack_arena {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      (ArrSet h (learnClauseArrays.erase .arena) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m) :
    (LearnClauseMem hp h ext (vs.set .arena ar') ⋆ R) m := by
  have h1 : (Eq (h.At hp) ⋆ arrAtom h .arena (vs.set .arena ar') ⋆
      (ArrSet h (learnClauseArrays.erase .arena) vs ⋆ (array64 (hp - 2304#64) ext ⋆ R))) m := hm
  exact learnMem_unfocus_arrs
    (arrSet_insert_mem (by decide : ArrayFieldTag.arena ∈ learnClauseArrays)
      learnClauseArrays_nodup rfl h1)

public theorem learnMem_extract_tmp_level {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m := by
  have h1 := arrSet_extract_mem (by decide : ArrayFieldTag.tmp_lits ∈ learnClauseArrays)
    (learnMem_focus_arrs hm)
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits vs) ⋆
      ArrSet h (learnClauseArrays.erase .tmp_lits) vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by simpa only [sep_assoc] using h1
  have h3 := arrSet_extract_mem
    (by decide : ArrayFieldTag.level ∈ learnClauseArrays.erase .tmp_lits) h2
  simp only [sep_assoc] at h3 ⊢; exact h3

public theorem learnMem_repack_tmp_level {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i32) h.level vs.level ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m) :
    (LearnClauseMem hp h ext (vs.set .tmp_lits tmp') ⋆ R) m := by
  have hnin : ArrayFieldTag.tmp_lits ∉ (learnClauseArrays.erase .tmp_lits).erase .level := by
    decide
  have hrem : ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) vs =
      ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) (vs.set .tmp_lits tmp') :=
    (ArrSet.set_of_not_mem hnin tmp').symm
  rw [hrem] at hm
  have h1 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits (vs.set .tmp_lits tmp')) ⋆
      arrAtom h .level (vs.set .tmp_lits tmp') ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) (vs.set .tmp_lits tmp') ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m := by
    simp only [sep_assoc] at hm ⊢; exact hm
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits (vs.set .tmp_lits tmp')) ⋆
      ArrSet h (learnClauseArrays.erase .tmp_lits) (vs.set .tmp_lits tmp') ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by
    rw [ArrSet.extract (by decide : ArrayFieldTag.level ∈ learnClauseArrays.erase .tmp_lits)]
    simp only [sep_assoc] at h1 ⊢; exact h1
  refine learnMem_unfocus_arrs ?_
  rw [ArrSet.extract (by decide : ArrayFieldTag.tmp_lits ∈ learnClauseArrays)]
  simp only [sep_assoc] at h2 ⊢; exact h2

public theorem learnMem_extract_tmp_reason {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LearnClauseMem hp h ext vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.reason vs.reason ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .reason) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m := by
  have h1 := arrSet_extract_mem (by decide : ArrayFieldTag.tmp_lits ∈ learnClauseArrays)
    (learnMem_focus_arrs hm)
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits vs) ⋆
      ArrSet h (learnClauseArrays.erase .tmp_lits) vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by simpa only [sep_assoc] using h1
  have h3 := arrSet_extract_mem
    (by decide : ArrayFieldTag.reason ∈ learnClauseArrays.erase .tmp_lits) h2
  simp only [sep_assoc] at h3 ⊢; exact h3

public theorem learnMem_repack_tmp_reason {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.reason vs.reason ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .reason) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m) :
    (LearnClauseMem hp h ext vs ⋆ R) m := by
  have h1 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits vs) ⋆ arrAtom h .reason vs ⋆
      (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .reason) vs ⋆
        (array64 (hp - 2304#64) ext ⋆ R))) m := by
    simp only [sep_assoc] at hm ⊢; exact hm
  have h2 : ((Eq (h.At hp) ⋆ arrAtom h .tmp_lits vs) ⋆
      ArrSet h (learnClauseArrays.erase .tmp_lits) vs ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by
    rw [ArrSet.extract (by decide : ArrayFieldTag.reason ∈ learnClauseArrays.erase .tmp_lits)]
    simp only [sep_assoc] at h1 ⊢; exact h1
  refine learnMem_unfocus_arrs ?_
  rw [ArrSet.extract (by decide : ArrayFieldTag.tmp_lits ∈ learnClauseArrays)]
  simp only [sep_assoc] at h2 ⊢; exact h2

/-! ## 4. Pure Insertion-Sort Permutation & Level-Ordering Lemmas -/

@[expose] public def LcTpi (t0 t : List (BitVec 32)) (n : Nat) : Prop :=
  t.length = t0.length ∧ t[0]? = t0[0]? ∧ (t.take n).Perm (t0.take n)

@[expose] public def lcLv (lvl : List (BitVec 32)) (x : BitVec 32) : Nat :=
  (lvl[x.toNat / 2]?.getD 0#32).toNat

public theorem lcTpi_refl (t0 : List (BitVec 32)) (n : Nat) : LcTpi t0 t0 n :=
  ⟨rfl, rfl, .refl _⟩

private theorem lc_tmp_shift_hole {xs orig : List (BitVec 32)} {sz j : Nat}
    {x prev : BitVec 32} (hlen : xs.length = orig.length) (hsz : sz ≤ orig.length)
    (hj0 : 0 < j) (hjsz : j < sz) (hprev : xs[j - 1]? = some prev)
    (hperm : ((xs.set j x).take sz).Perm (orig.take sz)) :
    (((xs.set j prev).set (j - 1) x).take sz).Perm (orig.take sz) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  rw [Nat.succ_sub_one] at hprev ⊢
  let A := (xs.set (m + 1) x).take sz
  let B := ((xs.set (m + 1) prev).set m x).take sz
  have hAl : A.length = sz := by simp [A, List.length_take, hlen]; omega
  let head := A.take m
  let tail := A.drop (m + 2)
  have htk : head.length = m := by simp [head, List.length_take, hAl]; omega
  have hsp : ∀ (C : List (BitVec 32)) (a b : BitVec 32), C.length = sz →
      (∀ k < m, C[k]? = A[k]?) → C[m]? = some a → C[m + 1]? = some b →
      (∀ k, m + 2 ≤ k → C[k]? = A[k]?) → C = head ++ a :: b :: tail := by
    intro C a b hCl hk_lt hk_m hk_j hk_gt
    refine List.ext_getElem? fun k => ?_
    by_cases hkm : k < m
    · rw [List.getElem?_append_left (by omega), List.getElem?_take]; simp [hkm, hk_lt k hkm]
    · rw [List.getElem?_append_right (by omega), htk]
      by_cases hk0 : k = m
      · subst hk0; simp [hk_m]
      · by_cases hk1 : k = m + 1
        · subst hk1; simp [hk_j]
        · rw [show k - m = (k - (m + 2)) + 2 by omega]
          simp only [List.getElem?_cons_succ, tail, List.getElem?_drop]
          rw [show m + 2 + (k - (m + 2)) = k by omega]; exact hk_gt k (by omega)
  have hA := hsp A prev x hAl (fun _ _ => rfl)
    (by simp only [A, List.getElem?_take, show m < sz by omega, ↓reduceIte,
          List.getElem?_set_ne (by omega : m + 1 ≠ m)]; exact hprev)
    (by simp only [A, List.getElem?_take, hjsz, ↓reduceIte]
        exact List.getElem?_set_self (by omega))
    fun _ _ => rfl
  have hB := hsp B x prev (by simp [B, List.length_take, hlen]; omega)
    (fun k hk => by
      simp only [A, B, List.getElem?_take, List.getElem?_set_ne (by omega : m ≠ k),
        List.getElem?_set_ne (by omega : m + 1 ≠ k)])
    (by simp only [B, List.getElem?_take, show m < sz by omega, ↓reduceIte]
        exact List.getElem?_set_self (by simp; omega))
    (by simp only [B, List.getElem?_take, hjsz, ↓reduceIte,
          List.getElem?_set_ne (by omega : m ≠ m + 1)]
        exact List.getElem?_set_self (by omega))
    fun k hk => by
      simp only [A, B, List.getElem?_take, List.getElem?_set_ne (by omega : m ≠ k),
        List.getElem?_set_ne (by omega : m + 1 ≠ k)]
  have hswap : B.Perm A := by
    rw [hA, hB]; exact List.Perm.append_left head (List.Perm.swap prev x tail)
  exact hswap.trans hperm

public theorem lc_shift' {xs orig : List (BitVec 32)} {sz j j' : Nat} {x prev : BitVec 32}
    (hjj : j' + 1 = j) (hlen : xs.length = orig.length) (hsz : sz ≤ orig.length) (hjsz : j < sz)
    (hprev : xs[j']? = some prev) (hperm : ((xs.set j x).take sz).Perm (orig.take sz)) :
    (((xs.set j prev).set j' x).take sz).Perm (orig.take sz) := by
  subst hjj
  simpa using lc_tmp_shift_hole (j := j' + 1) hlen hsz (Nat.succ_pos _) hjsz
    (by simpa using hprev) hperm

public theorem lcTpi_lt {t0 t : List (BitVec 32)} {n B : Nat} (h : LcTpi t0 t n)
    (hn : n ≤ t0.length) (hlt : ∀ k < n, (t0[k]?.getD 0#32).toNat < B) :
    ∀ k < n, (t[k]?.getD 0#32).toNat < B := fun k hk => by
  obtain ⟨hl, _, hperm⟩ := h
  have hm : t[k]'(by omega) ∈ t0.take n := hperm.mem_iff.mp (by
    rw [List.mem_iff_getElem]
    exact ⟨k, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hm
  have hidx_n : idx < n := by rw [List.length_take] at hidx; omega
  have hget := hlt idx hidx_n
  rw [List.getElem_take] at heq
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← heq]
  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hget

private theorem lc_perm_pos {A B : List (BitVec 32)} {n j : Nat}
    (hp : (A.take n).Perm (B.take n)) (h0 : A[0]? = B[0]?)
    (hnd : ((B.take n).map fun x => x.toNat / 2).Nodup) (hj1 : 1 ≤ j) (hjn : j < n)
    (hnB : n ≤ B.length) : ∃ k, 1 ≤ k ∧ k < n ∧ A[k]? = B[j]? := by
  have hjB : j < B.length := by omega
  have hmem : B[j] ∈ A.take n := hp.mem_iff.mpr (List.mem_iff_getElem.mpr
    ⟨j, by simp; omega, by simp [List.getElem_take]⟩)
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
  simp only [List.length_take] at hk
  rw [List.getElem_take] at hkeq
  refine ⟨k, ?_, by omega, by
    rw [List.getElem?_eq_getElem (by omega), hkeq, List.getElem?_eq_getElem hjB]⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exfalso
    have hB0 : 0 < B.length := by omega
    have hA0 : 0 < A.length := by omega
    have hbeq : B[0] = B[j] := by
      rw [List.getElem?_eq_getElem hA0, List.getElem?_eq_getElem hB0] at h0
      exact (Option.some.inj h0).symm.trans hkeq
    have hlen : ((B.take n).map fun x => x.toNat / 2).length = n := by simp; omega
    have := (List.Nodup.getElem_inj hnd (i := 0) (j := j) (hi := by omega)
      (hj := by omega)).mp (by simp [List.getElem_take, hbeq])
    omega
  · exact hk0

public theorem lc_final_props {t0 t lvl : List (BitVec 32)} {n : Nat} {uip : BitVec 32}
    (h : LcTpi t0 t n) (h2 : 2 ≤ n) (hn : n ≤ t0.length) (h0 : t0[0]? = some uip)
    (hnd : ((t0.take n).map fun x => x.toNat / 2).Nodup)
    (hmax : ∀ k, 1 ≤ k → k < n →
      lcLv lvl (t[k]?.getD 0#32) ≤ lcLv lvl (t[1]?.getD 0#32)) :
    (∀ l, l ∈ (t.take n).map BitVec.toNat ↔ l ∈ (t0.take n).map BitVec.toNat) ∧
    (∀ l ∈ (t.take n).map BitVec.toNat,
      l = uip.toNat ∨ ∃ j, 1 ≤ j ∧ j < n ∧ (t0[j]?.getD 0#32).toNat = l) ∧
    ((t.take n).map fun x => x.toNat / 2).Nodup ∧ t[0]? = some uip ∧
    (∃ j, 1 ≤ j ∧ j < n ∧ t0[j]?.getD 0#32 = t[1]?.getD 0#32) ∧
    (∀ j, 1 ≤ j → j < n →
      lcLv lvl (t0[j]?.getD 0#32) ≤ lcLv lvl (t[1]?.getD 0#32)) := by
  obtain ⟨hl, ht0, hp⟩ := h
  have hiff : ∀ l, l ∈ (t.take n).map BitVec.toNat ↔ l ∈ (t0.take n).map BitVec.toNat := by
    intro l; simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hp.mem_iff.mp hx, he⟩,
      fun ⟨x, hx, he⟩ => ⟨x, hp.mem_iff.mpr hx, he⟩⟩
  have hnd' : ((t.take n).map fun x => x.toNat / 2).Nodup := (hp.map _).nodup_iff.mpr hnd
  refine ⟨hiff, ?_, hnd', ht0.trans h0, ?_, ?_⟩
  · intro l hl'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hiff l).mp hl')
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hidx
    rw [List.getElem_take] at heq
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · left; rw [List.getElem?_eq_getElem (by omega)] at h0; rw [← heq, Option.some.inj h0]
    · right; exact ⟨idx, hpos, by omega, by rw [List.getElem?_eq_getElem (by omega), ← heq]; rfl⟩
  · obtain ⟨k, hk1, hkn, hkeq⟩ :=
      lc_perm_pos hp.symm ht0.symm hnd' (j := 1) (Nat.le_refl _) (by omega) (by omega)
    exact ⟨k, hk1, hkn, by rw [hkeq]⟩
  · intro j hj1 hjn
    obtain ⟨k, hk1, hkn, hkeq⟩ := lc_perm_pos hp ht0 hnd hj1 hjn (by omega)
    rw [← hkeq]; exact hmax k hk1 hkn

public theorem lc_ins_step {lvl t3 : List (BitVec 32)} {x : BitVec 32} {i j j' M : Nat}
    (hjj : j' + 1 = j) (hj1 : 1 < j) (hji : j ≤ i) (hil : i < t3.length)
    (hA : ∀ k, 1 ≤ k → k ≤ i → k ≠ j → lcLv lvl (t3[k]?.getD 0#32) ≤ M)
    (hB : 1 < j → lcLv lvl (t3[1]?.getD 0#32) = M)
    (hcond : lcLv lvl (t3[j']?.getD 0#32) < lcLv lvl x) (v : BitVec 32)
    (hv : t3[j']? = some v) :
    (∀ k, 1 ≤ k → k ≤ i → k ≠ j' → lcLv lvl ((t3.set j v)[k]?.getD 0#32) ≤ M) ∧
    (1 < j' → lcLv lvl ((t3.set j v)[1]?.getD 0#32) = M) ∧
    (j' = 1 → M < lcLv lvl x) := by
  subst hjj
  refine ⟨fun k hk1 hki hkj => ?_, fun hj2 => ?_, fun hj2 => ?_⟩
  · by_cases hkj' : k = j' + 1
    · subst hkj'; rw [List.getElem?_set_self (by omega)]
      have := hA j' (by omega) (by omega) (by omega); rwa [hv] at this
    · rw [List.getElem?_set_ne (Ne.symm hkj')]; exact hA k hk1 hki hkj'
  · rw [List.getElem?_set_ne (by omega)]; exact hB hj1
  · subst hj2; rw [← hB hj1]; exact hcond

public theorem lc_ins_exit {lvl t3 : List (BitVec 32)} {x : BitVec 32} {i j j' M : Nat}
    (hjj : j' + 1 = j) (hji : j ≤ i) (hil : i < t3.length)
    (hA : ∀ k, 1 ≤ k → k ≤ i → k ≠ j → lcLv lvl (t3[k]?.getD 0#32) ≤ M)
    (hB : 1 < j → lcLv lvl (t3[1]?.getD 0#32) = M)
    (hC : j = 1 → M < lcLv lvl x)
    (hexit : j = 1 ∨ lcLv lvl x ≤ lcLv lvl (t3[j']?.getD 0#32)) :
    ∀ k, 1 ≤ k → k < i + 1 →
      lcLv lvl ((t3.set j x)[k]?.getD 0#32) ≤ lcLv lvl ((t3.set j x)[1]?.getD 0#32) := by
  subst hjj; intro k hk1 hki
  rcases Nat.lt_or_ge 1 (j' + 1) with hj | hj
  · rw [List.getElem?_set_ne (show j' + 1 ≠ 1 by omega), hB hj]
    by_cases hkj : k = j' + 1
    · subst hkj; rw [List.getElem?_set_self (by omega), Option.getD_some]
      rcases hexit with h | h
      · omega
      · exact Nat.le_trans h (hA j' (by omega) (by omega) (by omega))
    · rw [List.getElem?_set_ne (Ne.symm hkj)]; exact hA k hk1 (by omega) hkj
  · have hj1' : j' = 0 := by omega
    subst hj1'
    have hset1 : (t3.set (0 + 1) x)[1]?.getD 0#32 = x := by
      rw [show (0 + 1 : Nat) = 1 from rfl, List.getElem?_set_self (by omega), Option.getD_some]
    unfold lcLv at hC ⊢; rw [hset1]
    by_cases hk : k = 1
    · subst hk; rw [hset1]; exact Nat.le_refl _
    · rw [show (0 + 1 : Nat) = 1 from rfl, List.getElem?_set_ne (Ne.symm hk)]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hA k hk1 (by omega) hk) (hC rfl))

public theorem lc_nat_lt31_bv32_msb0 {n : BitVec 64} (hn : n.toNat < 2 ^ 31 - 1) :
    let v := n.setWidth 32
    v.toNat = n.toNat ∧ v ≠ 0xFFFFFFFF#32 ∧ (v &&& 0x80000000#32) = 0#32 := by
  have hto : (n.setWidth 32).toNat = n.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hto, bv32_lit_neq_ff (by omega), (bv32_lit_lo31_msb0 (by omega)).2.2⟩

/-! ## 5. Shared Post-BT State Packages (`LcAddClPre`, `LcNrSpec`) -/

/-- State invariant carried through pre-add GC, `kissat_new_clause`, and the 3-step retry loop. -/
public structure LcAddClPre (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (nlvl : BitVec 64)
    (tmp_sw : List (BitVec 32)) (vals_bt : List (BitVec 8))
    (lvl_bt trl_bt : List (BitVec 32)) (te_bt : BitVec 64)
    (h_c : FullHdr) (ext_c : List (BitVec 64)) (vs_c : ArrVals) : Prop where
  cfg_eq : h.CfgEq h_c
  sparse : LearnClauseSparseInvW F0 F_cur hp h_c ext_c vs_c
  cur_level_eq : h_c.cur_level = nlvl
  cur_vars_eq : h_c.cur_vars = h.cur_vars
  fuel_le : h_c.fuel.toNat ≤ h.fuel.toNat
  tmp_eq : vs_c.tmp_lits = tmp_sw
  tmp_len_eq : h_c.tmp_len = h.tmp_len
  vals_eq : vs_c.values = vals_bt
  lvl_eq : vs_c.level = lvl_bt
  trl_eq : vs_c.trail = trl_bt
  te_eq : h_c.trail_end = te_bt
  probing_eq : h_c.probing = h.probing
  min_clr_len_eq : h_c.min_clr_len = h.min_clr_len
  work_stk1_eq : vs_c.work_stk1 = vs.work_stk1
  work_stk2_eq : vs_c.work_stk2 = vs.work_stk2
  glue_used23_eq : vs_c.glue_used[23]? = vs.glue_used[23]?

/-- Clause-reference specification returned by `kissat_new_clause` in `kissat_learn_clause`. -/
@[expose] public def LcNrSpec (F_cur : List (List Nat)) (h : FullHdr) (uip wm : BitVec 32)
    (tmp_sw : List (BitVec 32)) (h_ac : FullHdr) (vs_ac : ArrVals) (r_ac : BitVec 64) : Prop :=
  r_ac = 0xFFFFFFFF#64 ∨
  (r_ac ≠ 0xFFFFFFFF#64 ∧
    if r_ac = 0xFFFFFFFE#64 then
      (cnfOfClauses F_cur).EntailsClause (cnfClause [uip.toNat, wm.toNat])
    else
      r_ac.toNat < 2 ^ 31 - 1 ∧
      r_ac.toNat ∈ arenaClauseRefs h_ac vs_ac.arena ∧
      arenaClauseGarb vs_ac.arena r_ac.toNat = false ∧
      (∀ q ∈ arenaClauseLits vs_ac.arena r_ac.toNat,
        q ∈ (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat) ∧
      uip.toNat ∈ arenaClauseLits vs_ac.arena r_ac.toNat)

public theorem lc_bin_resolve_entails {F_cur : List (List Nat)} {uip wm ot : Nat}
    (h1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [wm ^^^ 1, ot]))
    (h2 : (cnfOfClauses F_cur).EntailsClause (cnfClause [uip, wm])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [uip, ot]) :=
  bin_resolve h1 (entails_of_mem_or_false h2 fun l hl => Or.inl (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl <;> simp))

public theorem lc_entails_of_iff {F_cur : List (List Nat)} {xs ys : List Nat}
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause xs))
    (hiff : ∀ l, l ∈ ys ↔ l ∈ xs) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ys) :=
  entails_of_mem_or_false hent fun l hl => Or.inl ((hiff l).mpr hl)

end LeanQbe.T.Examples.Kissat.Proofs.Learn
