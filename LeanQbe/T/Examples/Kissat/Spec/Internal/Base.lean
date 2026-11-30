/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs

/-!
# Shared Sizing, Layout & Pure State Updates for `Spec.Internal` (`Spec.Internal.Base`)

Pure layout sizing, pointer-table initialization (`initPtrsUpd`), arena partitioning
(`initArenasUpd`), and scalar header initialization (`initHeaderUpd`) for `FullHdr`
(`0` `Src.*` imports, `0` `Proof.*` imports, `0` `Spec` function contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Alignment & Fixed/Dynamic Sizing -/

/-- Rounded 8-byte-aligned byte size for literal-indexed `i8`/`u8` tables (`2 * mx`). -/
@[expose] def valsBytes (mx : Nat) : Nat := ((2 * mx + 7) / 8) * 8

/-- Rounded 8-byte-aligned byte size for variable-indexed `i8`/`u8` tables (`mx`). -/
@[expose] def markBytes (mx : Nat) : Nat := ((mx + 7) / 8) * 8

/-- Rounded 8-byte-aligned byte size for `u32[mx + 1]` / `u32[mx]` tables. -/
@[expose] def u32FullBytes (mx : Nat) : Nat := ((4 * (mx + 1) + 7) / 8) * 8

/-- Minimization depth (`min (mx + 1) 1000`). -/
@[expose] def fullMinDepthOf (mx : Nat) : Nat :=
  if mx + 1 < 1000 then mx + 1 else 1000

/-- Fixed byte footprint required by `kissat_init_state` (`sizeof(FullHdr) = 1152` + tables). -/
@[expose] def fullFixedBytes (mx : Nat) : Nat :=
  1472 + 3 * valsBytes mx + 5 * markBytes mx + 15 * u32FullBytes mx +
    80 * mx + 8 * fullMinDepthOf mx

/-- Arena `u64`-pair capacity (`ap`) from `avail_dyn` bytes. -/
@[expose] def fullInitAp (avail_dyn : Nat) : Nat :=
  min ((avail_dyn / 8 * 3) / 5) 134217727

/-- Redundant-reference `u64`-pair capacity (`rp`) from `avail_dyn` bytes. -/
@[expose] def fullInitRp (avail_dyn : Nat) : Nat :=
  (fullInitAp avail_dyn + 5) / 6

/-- Watch-stack `u64`-pair capacity (`wp`) from `avail_dyn` bytes. -/
@[expose] def fullInitWp (avail_dyn : Nat) : Nat :=
  min (avail_dyn / 8 - fullInitAp avail_dyn - fullInitRp avail_dyn) 134217727

/-! ## 2. Pure `FullHdr` Initialization Updates -/

/-- Pure effect of `kissat_init_ptrs(h, hdr_addr, max_v)` on `hd : FullHdr`. -/
@[expose] def initPtrsUpd (hd : FullHdr) (hdr_addr : BitVec 64) (mx : Nat) : FullHdr :=
  let vb := BitVec.ofNat 64 (valsBytes mx); let mb := BitVec.ofNat 64 (markBytes mx)
  let ub := BitVec.ofNat 64 (u32FullBytes mx); let u64b := BitVec.ofNat 64 (8 * mx)
  let mdepth := fullMinDepthOf mx
  let p_values := hdr_addr + 1152#64; let p_walk_vals := p_values + vb
  let p_lit_mark := p_walk_vals + vb; let p_mark := p_lit_mark + vb
  let p_phases := p_mark + mb; let p_phases_target := p_phases + mb
  let p_phases_best := p_phases_target + mb; let p_walk_best := p_phases_best + mb
  let p_flags := p_walk_best + mb; let p_level := p_flags + ub
  let p_reason := p_level + ub; let p_trail := p_reason + ub
  let p_trail_pos := p_trail + ub; let p_tmp_lits := p_trail_pos + ub
  let p_heap := p_tmp_lits + ub; let p_pos := p_heap + ub
  let p_min_clr := p_pos + ub; let p_shrink_stk := p_min_clr + ub
  let p_q_prev := p_shrink_stk + ub; let p_q_next := p_q_prev + ub
  let p_q_stamp := p_q_next + ub; let p_frame_trail := p_q_stamp + ub
  let p_frame_dec := p_frame_trail + ub; let p_watch_vec := p_frame_dec + ub
  let p_repr := p_watch_vec + BitVec.ofNat 64 (16 * mx); let p_wsort := p_repr + u64b
  let p_work_stk1 := p_wsort + u64b; let p_work_stk2 := p_work_stk1 + u64b
  let p_tarjan_mark := p_work_stk2 + u64b; let p_tarjan_reach := p_tarjan_mark + u64b
  let p_score := p_tarjan_reach + u64b; let p_sim_sig := p_score + u64b
  let p_min_stk := p_sim_sig + u64b; let p_glue_used := p_min_stk + BitVec.ofNat 64 (8 * mdepth)
  let p_last_learned := p_glue_used + 256#64; let p_arena := p_last_learned + 64#64
  { hd with
    values := p_values, walk_vals := p_walk_vals, lit_mark := p_lit_mark, mark := p_mark,
    phases := p_phases, phases_target := p_phases_target, phases_best := p_phases_best,
    walk_best := p_walk_best, flags := p_flags, level := p_level, reason := p_reason,
    trail := p_trail, trail_pos := p_trail_pos, tmp_lits := p_tmp_lits, heap := p_heap,
    pos := p_pos, min_clr := p_min_clr, shrink_stk := p_shrink_stk, q_prev := p_q_prev,
    q_next := p_q_next, q_stamp := p_q_stamp, frame_trail := p_frame_trail,
    frame_dec := p_frame_dec, watch_vec := p_watch_vec, repr := p_repr, wsort := p_wsort,
    work_stk1 := p_work_stk1, work_stk2 := p_work_stk2, tarjan_mark := p_tarjan_mark,
    tarjan_reach := p_tarjan_reach, score := p_score, sim_sig := p_sim_sig, min_stk := p_min_stk,
    glue_used := p_glue_used, last_learned := p_last_learned, arena := p_arena,
    min_depth := BitVec.ofNat 64 mdepth }

/-- Pure effect of `kissat_init_arenas(h, hdr_addr, max_v, avail_dyn)` on `hd : FullHdr`. -/
@[expose] def initArenasUpd (hd : FullHdr) (hdr_addr : BitVec 64) (mx avail_dyn : Nat) :
    FullHdr :=
  let ap := fullInitAp avail_dyn; let rp := fullInitRp avail_dyn; let wp := fullInitWp avail_dyn
  let hd1 := initPtrsUpd hd hdr_addr mx
  let p_wstk := hd1.arena + BitVec.ofNat 64 (8 * ap)
  let p_del := p_wstk + BitVec.ofNat 64 (8 * wp)
  let p_red := p_del + hd.delayed_cap * 12#64
  let p_ext := p_red + BitVec.ofNat 64 (8 * rp)
  let p_scr := p_ext + (hd.extend_cap <<< (2 : Nat))
  { hd1 with
    watch_stk := p_wstk, delayed := p_del, red_refs := p_red, extend_stk := p_ext,
    scratch_buf := p_scr, arena_cap := BitVec.ofNat 64 (2 * ap),
    wcap := BitVec.ofNat 64 (2 * wp), red_cap := BitVec.ofNat 64 (2 * rp) }

/-- Pure effect of `kissat_init_header(h, mv, max_v, fuel)` on `hd : FullHdr`. -/
@[expose] def initHeaderUpd (hd : FullHdr) (mv max_v fuel : BitVec 64) : FullHdr :=
  { hd with
    max_vars := max_v, cur_vars := mv, bva_cap := max_v - mv, unassigned := 0#64,
    delayed_len := 0#64, arena_len := 0#64, wlen := 1#64, wusable := 0#64, arena_garbage := 0#64,
    first_reducible := 0xFFFFFFFF#64, num_irred := 0#64, num_redundant := 0#64, num_binary := 0#64,
    unflushed := 0#64, probing := 0#64, trail_end := 0#64, propagated := 0#64, cur_level := 0#64,
    fuel := fuel, confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, confl_lit0 := 0#64,
    confl_lit1 := 0#64, tmp_cnt := 0#64, tmp_len := 0#64, heap_len := 0#64,
    scinc := 0x3FF0000000000000#64, min_clr_len := 0#64, min_clr_full := 0#64,
    rel_period := 1024#64, rel_limit := 1048576#64, rel_wait := 1024#64, rel_u := 1#64,
    rel_v := 1#64, rel_trigger := 0#64, conflicts := 0#64, learned_lits := 0#64,
    min_removed := 0#64, stable := 0#64, switched := 0#64, mode_count := 0#64,
    mode_confl_lim := 1000#64, mode_tick_lim := 0#64, mode_saved_ticks := 0#64,
    search_ticks := 0#64, q_first := 0xFFFFFFFF#64, q_last := 0xFFFFFFFF#64,
    q_search_idx := 0xFFFFFFFF#64, q_search_stamp := 0#64,
    q_cur_stamp := 0#64, target_assigned := 0#64, best_assigned := 0#64,
    rephase_limit := 1000#64, rephased := 0#64, reduce_limit := 1000#64, reductions := 0#64,
    tier1 := 2#64, tier2 := 6#64, restarts := 0#64, restart_limit := 1#64,
    ema_fast_biased := 0#64, ema_fast_exp := 0x3FF0000000000000#64, ema_slow_biased := 0#64,
    ema_slow_exp := 0x3FF0000000000000#64, oom := 0#64, extend_len := 0#64,
    rng_state := 0x9E3779B97F4A7C15#64 ^^^ (mv + 1#64), chrono_levels := 100#64, otfs_cnt := 0#64,
    eager_sub_cnt := 0#64, probe_limit := 2000#64, probings := 0#64, elim_limit := 5000#64,
    eliminations := 0#64, elim_bound := 0#64, dense_mode := 0#64, inconsistent := 0#64,
    iterating := 0#64, hbr_cnt := 0#64, trans_cnt := 0#64, viv_cnt := 0#64, subst_cnt := 0#64,
    cong_cnt := 0#64, sweep_cnt := 0#64, bve_cnt := 0#64, bce_cnt := 0#64, bva_cnt := 0#64,
    walk_cnt_stat := 0#64, fwd_sub_cnt := 0#64, fwd_str_cnt := 0#64, ant_sz := 0#64,
    res_sz := 0#64 }

end LeanQbe.T.Examples.Kissat.Spec.Internal
