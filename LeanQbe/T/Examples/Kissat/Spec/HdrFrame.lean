/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord

/-!
# Kissat Header Frame Relations & M6 Geometry (`Spec.HdrFrame`)

Defines:
1. `FullHdr.CfgEq` (agreement on the `52` immutable configuration and array-pointer words of
   `FullHdr`), `.refl`, `.symm`, `.trans`, and `@[simp]` preservation under all `92` non-cfg
   word setters.
2. `M6Geom` and `m6Magic` for the `2,304`-byte `M6HdrExt` prefix (`array64 (hp - 2304#64) ext`).

Zero `Proof.*` imports, zero `Src.*` imports, zero `Spec` function contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. `FullHdr.CfgEq` (`52` Immutable Configuration & Pointer Words) -/

/-- Agreement on all `52` immutable configuration and array-pointer words of `FullHdr`
(the image of legacy `FullCfg`). Every small-footprint header frame relation extends `CfgEq`. -/
public structure FullHdr.CfgEq (h h' : FullHdr) : Prop where
  mv : h'.d.mv = h.d.mv
  nc : h'.d.nc = h.d.nc
  arena_cap : h'.arena_cap = h.arena_cap
  wcap : h'.wcap = h.wcap
  values : h'.values = h.values
  mark : h'.mark = h.mark
  level : h'.level = h.level
  reason : h'.reason = h.reason
  trail : h'.trail = h.trail
  watch_vec : h'.watch_vec = h.watch_vec
  arena : h'.arena = h.arena
  watch_stk : h'.watch_stk = h.watch_stk
  delayed : h'.delayed = h.delayed
  tmp_lits : h'.tmp_lits = h.tmp_lits
  heap : h'.heap = h.heap
  pos : h'.pos = h.pos
  score : h'.score = h.score
  phases : h'.phases = h.phases
  min_stk : h'.min_stk = h.min_stk
  min_clr : h'.min_clr = h.min_clr
  min_depth : h'.min_depth = h.min_depth
  trail_pos : h'.trail_pos = h.trail_pos
  q_prev : h'.q_prev = h.q_prev
  q_next : h'.q_next = h.q_next
  q_stamp : h'.q_stamp = h.q_stamp
  phases_target : h'.phases_target = h.phases_target
  phases_best : h'.phases_best = h.phases_best
  wsort : h'.wsort = h.wsort
  shrink_stk : h'.shrink_stk = h.shrink_stk
  red_refs : h'.red_refs = h.red_refs
  glue_used : h'.glue_used = h.glue_used
  red_cap : h'.red_cap = h.red_cap
  delayed_cap : h'.delayed_cap = h.delayed_cap
  max_vars : h'.max_vars = h.max_vars
  bva_cap : h'.bva_cap = h.bva_cap
  flags : h'.flags = h.flags
  lit_mark : h'.lit_mark = h.lit_mark
  repr : h'.repr = h.repr
  sim_sig : h'.sim_sig = h.sim_sig
  frame_trail : h'.frame_trail = h.frame_trail
  frame_dec : h'.frame_dec = h.frame_dec
  work_stk1 : h'.work_stk1 = h.work_stk1
  work_stk2 : h'.work_stk2 = h.work_stk2
  tarjan_mark : h'.tarjan_mark = h.tarjan_mark
  tarjan_reach : h'.tarjan_reach = h.tarjan_reach
  walk_vals : h'.walk_vals = h.walk_vals
  walk_best : h'.walk_best = h.walk_best
  extend_stk : h'.extend_stk = h.extend_stk
  extend_cap : h'.extend_cap = h.extend_cap
  scratch_buf : h'.scratch_buf = h.scratch_buf
  scratch_cap : h'.scratch_cap = h.scratch_cap
  last_learned : h'.last_learned = h.last_learned

namespace FullHdr.CfgEq

public theorem refl (h : FullHdr) : h.CfgEq h := by
  constructor <;> rfl

public theorem symm {h₁ h₂ : FullHdr} (h : h₁.CfgEq h₂) : h₂.CfgEq h₁ :=
  ⟨h.mv.symm, h.nc.symm, h.arena_cap.symm, h.wcap.symm, h.values.symm, h.mark.symm,
   h.level.symm, h.reason.symm, h.trail.symm, h.watch_vec.symm, h.arena.symm, h.watch_stk.symm,
   h.delayed.symm, h.tmp_lits.symm, h.heap.symm, h.pos.symm, h.score.symm, h.phases.symm,
   h.min_stk.symm, h.min_clr.symm, h.min_depth.symm, h.trail_pos.symm, h.q_prev.symm,
   h.q_next.symm, h.q_stamp.symm, h.phases_target.symm, h.phases_best.symm, h.wsort.symm,
   h.shrink_stk.symm, h.red_refs.symm, h.glue_used.symm, h.red_cap.symm, h.delayed_cap.symm,
   h.max_vars.symm, h.bva_cap.symm, h.flags.symm, h.lit_mark.symm, h.repr.symm, h.sim_sig.symm,
   h.frame_trail.symm, h.frame_dec.symm, h.work_stk1.symm, h.work_stk2.symm,
   h.tarjan_mark.symm, h.tarjan_reach.symm, h.walk_vals.symm, h.walk_best.symm,
   h.extend_stk.symm, h.extend_cap.symm, h.scratch_buf.symm, h.scratch_cap.symm,
   h.last_learned.symm⟩

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : h₁.CfgEq h₂) (h₂₃ : h₂.CfgEq h₃) : h₁.CfgEq h₃ :=
  ⟨h₂₃.mv.trans h₁₂.mv, h₂₃.nc.trans h₁₂.nc, h₂₃.arena_cap.trans h₁₂.arena_cap,
   h₂₃.wcap.trans h₁₂.wcap, h₂₃.values.trans h₁₂.values, h₂₃.mark.trans h₁₂.mark,
   h₂₃.level.trans h₁₂.level, h₂₃.reason.trans h₁₂.reason, h₂₃.trail.trans h₁₂.trail,
   h₂₃.watch_vec.trans h₁₂.watch_vec, h₂₃.arena.trans h₁₂.arena,
   h₂₃.watch_stk.trans h₁₂.watch_stk, h₂₃.delayed.trans h₁₂.delayed,
   h₂₃.tmp_lits.trans h₁₂.tmp_lits, h₂₃.heap.trans h₁₂.heap, h₂₃.pos.trans h₁₂.pos,
   h₂₃.score.trans h₁₂.score, h₂₃.phases.trans h₁₂.phases, h₂₃.min_stk.trans h₁₂.min_stk,
   h₂₃.min_clr.trans h₁₂.min_clr, h₂₃.min_depth.trans h₁₂.min_depth,
   h₂₃.trail_pos.trans h₁₂.trail_pos, h₂₃.q_prev.trans h₁₂.q_prev,
   h₂₃.q_next.trans h₁₂.q_next, h₂₃.q_stamp.trans h₁₂.q_stamp,
   h₂₃.phases_target.trans h₁₂.phases_target, h₂₃.phases_best.trans h₁₂.phases_best,
   h₂₃.wsort.trans h₁₂.wsort, h₂₃.shrink_stk.trans h₁₂.shrink_stk,
   h₂₃.red_refs.trans h₁₂.red_refs, h₂₃.glue_used.trans h₁₂.glue_used,
   h₂₃.red_cap.trans h₁₂.red_cap, h₂₃.delayed_cap.trans h₁₂.delayed_cap,
   h₂₃.max_vars.trans h₁₂.max_vars, h₂₃.bva_cap.trans h₁₂.bva_cap,
   h₂₃.flags.trans h₁₂.flags, h₂₃.lit_mark.trans h₁₂.lit_mark, h₂₃.repr.trans h₁₂.repr,
   h₂₃.sim_sig.trans h₁₂.sim_sig, h₂₃.frame_trail.trans h₁₂.frame_trail,
   h₂₃.frame_dec.trans h₁₂.frame_dec, h₂₃.work_stk1.trans h₁₂.work_stk1,
   h₂₃.work_stk2.trans h₁₂.work_stk2, h₂₃.tarjan_mark.trans h₁₂.tarjan_mark,
   h₂₃.tarjan_reach.trans h₁₂.tarjan_reach, h₂₃.walk_vals.trans h₁₂.walk_vals,
   h₂₃.walk_best.trans h₁₂.walk_best, h₂₃.extend_stk.trans h₁₂.extend_stk,
   h₂₃.extend_cap.trans h₁₂.extend_cap, h₂₃.scratch_buf.trans h₁₂.scratch_buf,
   h₂₃.scratch_cap.trans h₁₂.scratch_cap, h₂₃.last_learned.trans h₁₂.last_learned⟩

@[simp] public theorem set_d_cur (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_d_cur v) := by constructor <;> rfl
@[simp] public theorem set_d_val (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_d_val v) := by constructor <;> rfl
@[simp] public theorem set_arena_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_arena_len v) := by constructor <;> rfl
@[simp] public theorem set_wlen (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_wlen v) := by constructor <;> rfl
@[simp] public theorem set_trail_end (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_trail_end v) := by constructor <;> rfl
@[simp] public theorem set_propagated (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_propagated v) := by constructor <;> rfl
@[simp] public theorem set_cur_level (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_cur_level v) := by constructor <;> rfl
@[simp] public theorem set_fuel (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_fuel v) := by constructor <;> rfl
@[simp] public theorem set_confl_ref (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_confl_ref v) := by constructor <;> rfl
@[simp] public theorem set_tmp_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_tmp_cnt v) := by constructor <;> rfl
@[simp] public theorem set_tmp_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_tmp_len v) := by constructor <;> rfl
@[simp] public theorem set_heap_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_heap_len v) := by constructor <;> rfl
@[simp] public theorem set_scinc (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_scinc v) := by constructor <;> rfl
@[simp] public theorem set_min_clr_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_min_clr_len v) := by constructor <;> rfl
@[simp] public theorem set_min_clr_full (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_min_clr_full v) := by constructor <;> rfl
@[simp] public theorem set_rel_period (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_period v) := by constructor <;> rfl
@[simp] public theorem set_rel_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_limit v) := by constructor <;> rfl
@[simp] public theorem set_rel_wait (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_wait v) := by constructor <;> rfl
@[simp] public theorem set_rel_u (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_u v) := by constructor <;> rfl
@[simp] public theorem set_rel_v (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_v v) := by constructor <;> rfl
@[simp] public theorem set_rel_trigger (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rel_trigger v) := by constructor <;> rfl
@[simp] public theorem set_conflicts (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_conflicts v) := by constructor <;> rfl
@[simp] public theorem set_learned_lits (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_learned_lits v) := by constructor <;> rfl
@[simp] public theorem set_min_removed (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_min_removed v) := by constructor <;> rfl
@[simp] public theorem set_delayed_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_delayed_len v) := by constructor <;> rfl
@[simp] public theorem set_wusable (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_wusable v) := by constructor <;> rfl
@[simp] public theorem set_arena_garbage (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_arena_garbage v) := by constructor <;> rfl
@[simp] public theorem set_first_reducible (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_first_reducible v) := by constructor <;> rfl
@[simp] public theorem set_num_irred (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_num_irred v) := by constructor <;> rfl
@[simp] public theorem set_num_redundant (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_num_redundant v) := by constructor <;> rfl
@[simp] public theorem set_num_binary (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_num_binary v) := by constructor <;> rfl
@[simp] public theorem set_unflushed (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_unflushed v) := by constructor <;> rfl
@[simp] public theorem set_probing (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_probing v) := by constructor <;> rfl
@[simp] public theorem set_confl_type (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_confl_type v) := by constructor <;> rfl
@[simp] public theorem set_confl_lit0 (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_confl_lit0 v) := by constructor <;> rfl
@[simp] public theorem set_confl_lit1 (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_confl_lit1 v) := by constructor <;> rfl
@[simp] public theorem set_stable (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_stable v) := by constructor <;> rfl
@[simp] public theorem set_switched (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_switched v) := by constructor <;> rfl
@[simp] public theorem set_mode_count (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_mode_count v) := by constructor <;> rfl
@[simp] public theorem set_mode_confl_lim (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_mode_confl_lim v) := by constructor <;> rfl
@[simp] public theorem set_mode_tick_lim (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_mode_tick_lim v) := by constructor <;> rfl
@[simp] public theorem set_mode_saved_ticks (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_mode_saved_ticks v) := by constructor <;> rfl
@[simp] public theorem set_search_ticks (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_search_ticks v) := by constructor <;> rfl
@[simp] public theorem set_q_first (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_q_first v) := by constructor <;> rfl
@[simp] public theorem set_q_last (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_q_last v) := by constructor <;> rfl
@[simp] public theorem set_q_search_idx (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_q_search_idx v) := by constructor <;> rfl
@[simp] public theorem set_q_search_stamp (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_q_search_stamp v) := by constructor <;> rfl
@[simp] public theorem set_q_cur_stamp (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_q_cur_stamp v) := by constructor <;> rfl
@[simp] public theorem set_target_assigned (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_target_assigned v) := by constructor <;> rfl
@[simp] public theorem set_best_assigned (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_best_assigned v) := by constructor <;> rfl
@[simp] public theorem set_rephase_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rephase_limit v) := by constructor <;> rfl
@[simp] public theorem set_rephased (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rephased v) := by constructor <;> rfl
@[simp] public theorem set_reduce_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_reduce_limit v) := by constructor <;> rfl
@[simp] public theorem set_reductions (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_reductions v) := by constructor <;> rfl
@[simp] public theorem set_tier1 (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_tier1 v) := by constructor <;> rfl
@[simp] public theorem set_tier2 (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_tier2 v) := by constructor <;> rfl
@[simp] public theorem set_restarts (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_restarts v) := by constructor <;> rfl
@[simp] public theorem set_restart_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_restart_limit v) := by constructor <;> rfl
@[simp] public theorem set_ema_fast_biased (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_ema_fast_biased v) := by constructor <;> rfl
@[simp] public theorem set_ema_fast_exp (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_ema_fast_exp v) := by constructor <;> rfl
@[simp] public theorem set_ema_slow_biased (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_ema_slow_biased v) := by constructor <;> rfl
@[simp] public theorem set_ema_slow_exp (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_ema_slow_exp v) := by constructor <;> rfl
@[simp] public theorem set_oom (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_oom v) := by constructor <;> rfl
@[simp] public theorem set_cur_vars (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_cur_vars v) := by constructor <;> rfl
@[simp] public theorem set_unassigned (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_unassigned v) := by constructor <;> rfl
@[simp] public theorem set_extend_len (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_extend_len v) := by constructor <;> rfl
@[simp] public theorem set_rng_state (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_rng_state v) := by constructor <;> rfl
@[simp] public theorem set_chrono_levels (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_chrono_levels v) := by constructor <;> rfl
@[simp] public theorem set_otfs_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_otfs_cnt v) := by constructor <;> rfl
@[simp] public theorem set_eager_sub_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_eager_sub_cnt v) := by constructor <;> rfl
@[simp] public theorem set_probe_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_probe_limit v) := by constructor <;> rfl
@[simp] public theorem set_probings (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_probings v) := by constructor <;> rfl
@[simp] public theorem set_elim_limit (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_elim_limit v) := by constructor <;> rfl
@[simp] public theorem set_eliminations (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_eliminations v) := by constructor <;> rfl
@[simp] public theorem set_elim_bound (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_elim_bound v) := by constructor <;> rfl
@[simp] public theorem set_dense_mode (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_dense_mode v) := by constructor <;> rfl
@[simp] public theorem set_inconsistent (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_inconsistent v) := by constructor <;> rfl
@[simp] public theorem set_iterating (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_iterating v) := by constructor <;> rfl
@[simp] public theorem set_hbr_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_hbr_cnt v) := by constructor <;> rfl
@[simp] public theorem set_trans_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_trans_cnt v) := by constructor <;> rfl
@[simp] public theorem set_viv_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_viv_cnt v) := by constructor <;> rfl
@[simp] public theorem set_subst_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_subst_cnt v) := by constructor <;> rfl
@[simp] public theorem set_cong_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_cong_cnt v) := by constructor <;> rfl
@[simp] public theorem set_sweep_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_sweep_cnt v) := by constructor <;> rfl
@[simp] public theorem set_bve_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_bve_cnt v) := by constructor <;> rfl
@[simp] public theorem set_bce_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_bce_cnt v) := by constructor <;> rfl
@[simp] public theorem set_bva_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_bva_cnt v) := by constructor <;> rfl
@[simp] public theorem set_walk_cnt_stat (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_walk_cnt_stat v) := by constructor <;> rfl
@[simp] public theorem set_fwd_sub_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_fwd_sub_cnt v) := by constructor <;> rfl
@[simp] public theorem set_fwd_str_cnt (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_fwd_str_cnt v) := by constructor <;> rfl
@[simp] public theorem set_ant_sz (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_ant_sz v) := by constructor <;> rfl
@[simp] public theorem set_res_sz (h : FullHdr) (v : BitVec 64) :
    h.CfgEq (h.set_res_sz v) := by constructor <;> rfl

end FullHdr.CfgEq

/-! ## 2. `M6Geom` & `m6Magic` (`2,304`-Byte `M6HdrExt` Prefix) -/

/-- M6 extension geometry (`2,304 ≤ hp.toNat` so `hp - 2304#64` does not underflow, and
`ext.length = 288`). Equivalent to legacy `FullM6HdrCfgOk ∧ M6HdrExtOk`. -/
public structure M6Geom (hp : BitVec 64) (ext : List (BitVec 64)) : Prop where
  cfg : 2304 ≤ hp.toNat
  len : ext.length = 288

/-- Initialization magic stored at `M6HdrExt` word `0` (`"M6HDREX1"`). -/
@[expose] public def m6Magic : BitVec 64 := 0x4D36484452455831#64

public theorem M6Geom.set {hp : BitVec 64} {ext : List (BitVec 64)}
    (h : M6Geom hp ext) (k : Nat) (v : BitVec 64) : M6Geom hp (ext.set k v) :=
  ⟨h.cfg, by rw [List.length_set]; exact h.len⟩

end LeanQbe.T.Examples.Kissat.Spec
