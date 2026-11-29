/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena

/-!
# Canonical `FullState` Framing Algebra (`Proof.Spec.Modifies`)

Pure specification-level framing predicates (`0` theorems, `0` tactics, `0` `meta import`, `0`
`C0Step` import) shared below `Contracts`, `Header`, and `Core`:
1. `CorePres`: full core-state equality (`s'.core = s.core`).
2. `ScratchField` (`87` `FullScratch` fields) & `ScratchModifies` with canonical named
   subsets `none`, `extPres`, `probePres`, and `hdrPres`.
3. `GuPrefixPres`: preservation of the first `36` `glue_used` words.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Spec

/-- Shorthand for core-preserving heuristic/tier/walk/config functions. -/
@[expose] def CorePres (s s' : FullState) : Prop := s'.core = s.core

/-- Named descriptor for every mutable `FullScratch` field (`87` fields total). -/
inductive ScratchField where
  | heap_len | scinc
  | rel_period | rel_limit | rel_wait | rel_u | rel_v | rel_trigger
  | conflicts | learned_lits | min_removed | delayed_len
  | stable | switched | mode_count | mode_confl_lim | mode_tick_lim | mode_saved_ticks
  | search_ticks
  | q_first | q_last | q_search_idx | q_search_stamp | q_cur_stamp
  | target_assigned | best_assigned | rephase_limit | rephased
  | reduce_limit | reductions | tier1 | tier2 | restarts | restart_limit
  | ema_fast_biased | ema_fast_exp | ema_slow_biased | ema_slow_exp
  | extend_len | rng_state | chrono_levels | otfs_cnt | eager_sub_cnt
  | probe_limit | probings | elim_limit | eliminations | elim_bound | iterating
  | hbr_cnt | trans_cnt | viv_cnt | subst_cnt | cong_cnt | sweep_cnt
  | bve_cnt | bce_cnt | bva_cnt | walk_cnt_stat | fwd_sub_cnt | fwd_str_cnt
  | ant_sz | res_sz
  | walk_vals | phases | phases_target | phases_best | walk_best
  | heap | pos | shrink_stk | q_prev | q_next | q_stamp
  | wsort | work_stk1 | work_stk2 | tarjan_mark | tarjan_reach
  | score | sim_sig | glue_used | last_learned | delayed | red_refs | extend_stk | scratch_buf
  deriving DecidableEq

/-- Lean value type of each `ScratchField`. -/
@[expose] def ScratchField.ty : ScratchField → Type
  | .heap_len | .delayed_len | .extend_len => Nat
  | .walk_vals | .phases | .phases_target | .phases_best | .walk_best => List (BitVec 8)
  | .score | .sim_sig => List (BitVec 64)
  | .heap | .pos | .shrink_stk | .q_prev | .q_next | .q_stamp | .wsort | .work_stk1
  | .work_stk2 | .tarjan_mark | .tarjan_reach | .glue_used | .last_learned | .delayed
  | .red_refs | .extend_stk | .scratch_buf => List (BitVec 32)
  | _ => BitVec 64

/-- Field-indexed accessor on `FullScratch`. -/
@[expose] def FullScratch.getField (sc : FullScratch) : (f : ScratchField) → f.ty
  | .heap_len => sc.heap_len
  | .scinc => sc.scinc
  | .rel_period => sc.rel_period
  | .rel_limit => sc.rel_limit
  | .rel_wait => sc.rel_wait
  | .rel_u => sc.rel_u
  | .rel_v => sc.rel_v
  | .rel_trigger => sc.rel_trigger
  | .conflicts => sc.conflicts
  | .learned_lits => sc.learned_lits
  | .min_removed => sc.min_removed
  | .delayed_len => sc.delayed_len
  | .stable => sc.stable
  | .switched => sc.switched
  | .mode_count => sc.mode_count
  | .mode_confl_lim => sc.mode_confl_lim
  | .mode_tick_lim => sc.mode_tick_lim
  | .mode_saved_ticks => sc.mode_saved_ticks
  | .search_ticks => sc.search_ticks
  | .q_first => sc.q_first
  | .q_last => sc.q_last
  | .q_search_idx => sc.q_search_idx
  | .q_search_stamp => sc.q_search_stamp
  | .q_cur_stamp => sc.q_cur_stamp
  | .target_assigned => sc.target_assigned
  | .best_assigned => sc.best_assigned
  | .rephase_limit => sc.rephase_limit
  | .rephased => sc.rephased
  | .reduce_limit => sc.reduce_limit
  | .reductions => sc.reductions
  | .tier1 => sc.tier1
  | .tier2 => sc.tier2
  | .restarts => sc.restarts
  | .restart_limit => sc.restart_limit
  | .ema_fast_biased => sc.ema_fast_biased
  | .ema_fast_exp => sc.ema_fast_exp
  | .ema_slow_biased => sc.ema_slow_biased
  | .ema_slow_exp => sc.ema_slow_exp
  | .extend_len => sc.extend_len
  | .rng_state => sc.rng_state
  | .chrono_levels => sc.chrono_levels
  | .otfs_cnt => sc.otfs_cnt
  | .eager_sub_cnt => sc.eager_sub_cnt
  | .probe_limit => sc.probe_limit
  | .probings => sc.probings
  | .elim_limit => sc.elim_limit
  | .eliminations => sc.eliminations
  | .elim_bound => sc.elim_bound
  | .iterating => sc.iterating
  | .hbr_cnt => sc.hbr_cnt
  | .trans_cnt => sc.trans_cnt
  | .viv_cnt => sc.viv_cnt
  | .subst_cnt => sc.subst_cnt
  | .cong_cnt => sc.cong_cnt
  | .sweep_cnt => sc.sweep_cnt
  | .bve_cnt => sc.bve_cnt
  | .bce_cnt => sc.bce_cnt
  | .bva_cnt => sc.bva_cnt
  | .walk_cnt_stat => sc.walk_cnt_stat
  | .fwd_sub_cnt => sc.fwd_sub_cnt
  | .fwd_str_cnt => sc.fwd_str_cnt
  | .ant_sz => sc.ant_sz
  | .res_sz => sc.res_sz
  | .walk_vals => sc.walk_vals
  | .phases => sc.phases
  | .phases_target => sc.phases_target
  | .phases_best => sc.phases_best
  | .walk_best => sc.walk_best
  | .heap => sc.heap
  | .pos => sc.pos
  | .shrink_stk => sc.shrink_stk
  | .q_prev => sc.q_prev
  | .q_next => sc.q_next
  | .q_stamp => sc.q_stamp
  | .wsort => sc.wsort
  | .work_stk1 => sc.work_stk1
  | .work_stk2 => sc.work_stk2
  | .tarjan_mark => sc.tarjan_mark
  | .tarjan_reach => sc.tarjan_reach
  | .score => sc.score
  | .sim_sig => sc.sim_sig
  | .glue_used => sc.glue_used
  | .last_learned => sc.last_learned
  | .delayed => sc.delayed
  | .red_refs => sc.red_refs
  | .extend_stk => sc.extend_stk
  | .scratch_buf => sc.scratch_buf

/-- `s'.scratch` agrees with `s.scratch` on every field not listed in `mod`. -/
@[expose] def ScratchModifies (mod : List ScratchField) (s s' : FullState) : Prop :=
  ∀ f : ScratchField, f ∉ mod → s'.scratch.getField f = s.scratch.getField f

@[expose] def ScratchModifies.none (s s' : FullState) : Prop :=
  s'.scratch = s.scratch

@[expose] def ScratchModifies.extPres (s s' : FullState) : Prop :=
  s'.scratch.last_learned = s.scratch.last_learned ∧
  s'.scratch.extend_len = s.scratch.extend_len

@[expose] def ScratchModifies.probePres (s s' : FullState) : Prop :=
  ScratchModifies.extPres s s' ∧
  s'.scratch.work_stk1 = s.scratch.work_stk1 ∧
  s'.scratch.work_stk2 = s.scratch.work_stk2 ∧
  s'.scratch.tarjan_mark = s.scratch.tarjan_mark ∧
  s'.scratch.scratch_buf = s.scratch.scratch_buf ∧
  s'.scratch.ant_sz = s.scratch.ant_sz ∧
  s'.scratch.res_sz = s.scratch.res_sz ∧
  s'.scratch.sim_sig = s.scratch.sim_sig

@[expose] def ScratchModifies.hdrPres (s s' : FullState) : Prop :=
  ScratchModifies.probePres s s' ∧
  s'.scratch.delayed = s.scratch.delayed ∧
  s'.scratch.delayed_len = s.scratch.delayed_len

/-- Preservation of the first `36` `glue_used` words (M7 search/EMA metadata lives at `36..63`). -/
@[expose] def GuPrefixPres (s s' : FullState) : Prop :=
  ∀ j < 36, s'.scratch.glue_used[j]? = s.scratch.glue_used[j]?

end LeanQbe.T.Examples.Kissat.Proof.Spec
