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
  1472 + 3 * valsBytes mx + 5 * markBytes mx + 16 * u32FullBytes mx +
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

/-- Upper bound on dynamic-table bytes (`delayed + extend + min(scratch, 8M)`) checked before
rejecting a zero-scratch workspace (`rem ≥ 8192`) in `kissat_init_state_impl`. -/
@[expose] def initMaxDynBytes (rem : Nat) : Nat :=
  (if 524288 ≤ rem then 49152 else 96) + min (rem / 8) 16777216 + min (rem / 4) 33554432

/-- Workspace size `avail` is rejected by `kissat_init_state_impl` for `(mv, nc)`:
either too small for fixed tables + minimal arena/watch slack, or `rem ≥ 8192` with
insufficient headroom for `delayed + extend + min(scratch, 8M)` without dropping scratch. -/
@[expose] def initAvailInsufficient (avail mv nc : Nat) : Prop :=
  avail < fullFixedBytes mv + nc * 40 + 136 ∨
  ∃ max_v, mv ≤ max_v ∧ fullFixedBytes max_v + nc * 40 + 136 ≤ avail ∧
    let rem := avail - fullFixedBytes max_v
    8192 ≤ rem ∧ rem < initMaxDynBytes rem + nc * 40 + 136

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
  let p_last_learned := p_glue_used + 256#64; let p_arena := p_last_learned + 64#64 + ub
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

/-! ## 3. `kissat_init_state` Workspace Arrays & Header Postcondition -/

/-- Dynamic and uninitialized arrays owned by an initialized Kissat workspace. -/
structure InitDynArrs (mx ac wc dc rc ec sc : Nat) where
  (trl tpos tmp mclr shrk wsort ws1 ws2 arena wstk del red ext sbuf : List (BitVec 32))
  ok : trl.length = mx ∧ tpos.length = mx ∧ tmp.length = mx ∧ mclr.length = mx ∧
    shrk.length = mx ∧ wsort.length = 2 * mx ∧ ws1.length = 2 * mx ∧ ws2.length = 2 * mx ∧
    arena.length = ac ∧ wstk.length = wc ∧ del.length = 3 * dc ∧ red.length = rc ∧
    ext.length = ec ∧ sbuf.length = sc

/-- Alignment padding after the `8` byte-indexed arrays (`values .. walk_best`). -/
@[expose] def initPadBytes (hd : FullHdr) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  region (hd.values + BitVec.ofNat 64 (2 * mx)) (valsBytes mx - 2 * mx) ⋆
  region (hd.walk_vals + BitVec.ofNat 64 (2 * mx)) (valsBytes mx - 2 * mx) ⋆
  region (hd.lit_mark + BitVec.ofNat 64 (2 * mx)) (valsBytes mx - 2 * mx) ⋆
  region (hd.mark + BitVec.ofNat 64 mx) (markBytes mx - mx) ⋆
  region (hd.phases + BitVec.ofNat 64 mx) (markBytes mx - mx) ⋆
  region (hd.phases_target + BitVec.ofNat 64 mx) (markBytes mx - mx) ⋆
  region (hd.phases_best + BitVec.ofNat 64 mx) (markBytes mx - mx) ⋆
  region (hd.walk_best + BitVec.ofNat 64 mx) (markBytes mx - mx)

/-- Alignment padding after `flags .. trail_pos`. -/
@[expose] def initPadU32A (hd : FullHdr) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  region (hd.flags + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.level + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.reason + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.trail + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.trail_pos + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx)

/-- Alignment padding after `tmp_lits .. shrink_stk`. -/
@[expose] def initPadU32B (hd : FullHdr) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  region (hd.tmp_lits + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.heap + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.pos + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.min_clr + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.shrink_stk + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx)

/-- Alignment padding after `q_prev .. frame_dec`. -/
@[expose] def initPadU32C (hd : FullHdr) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  region (hd.q_prev + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.q_next + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.q_stamp + BitVec.ofNat 64 (4 * mx)) (u32FullBytes mx - 4 * mx) ⋆
  region (hd.frame_trail + BitVec.ofNat 64 (4 * (mx + 1))) (u32FullBytes mx - 4 * (mx + 1)) ⋆
  region (hd.frame_dec + BitVec.ofNat 64 (4 * (mx + 1))) (u32FullBytes mx - 4 * (mx + 1))

/-- Combined alignment padding and trailing slack of `hd`'s workspace in `avail` bytes. -/
@[expose] def initPad (hd : FullHdr) (avail : Nat) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  let used := fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
    12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat +
    4 * hd.scratch_cap.toNat
  initPadBytes hd ⋆ initPadU32A hd ⋆ initPadU32B hd ⋆ initPadU32C hd ⋆
    region (hd.last_learned + 64#64) (u32FullBytes mx) ⋆
    region (hd.scratch_buf + BitVec.ofNat 64 (4 * hd.scratch_cap.toNat)) (avail - used)

/-- The `11` tables initialized by `kissat_zero_tables_part1`. -/
@[expose] def initZeroedPart1Arrs (hd : FullHdr) (wstk : List (BitVec 32)) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  let md := fullMinDepthOf mx
  array (t := i8) hd.values (List.replicate (2 * mx) 0#8) ⋆
  array (t := i8) hd.walk_vals (List.replicate (2 * mx) 0#8) ⋆
  array (t := i8) hd.lit_mark (List.replicate (2 * mx) 0#8) ⋆
  array (t := i32) hd.watch_vec (List.replicate (4 * mx) 0#32) ⋆
  array (t := i32) hd.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
  array (t := i32) hd.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
  array (t := i32) hd.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆
  array (t := i32) hd.watch_stk wstk ⋆
  array (t := i32) hd.min_stk (List.replicate (2 * md) 0#32) ⋆
  array (t := i32) hd.glue_used (List.replicate 64 0#32) ⋆
  array (t := i32) hd.last_learned (List.replicate 16 0xFFFFFFFF#32)

/-- The `17` tables initialized by `kissat_zero_tables_part2`. -/
@[expose] def initZeroedPart2Arrs (hd : FullHdr) : Mem 64 → Prop :=
  let mx := hd.max_vars.toNat
  array (t := i8) hd.mark (List.replicate mx 0#8) ⋆
  array (t := i8) hd.phases (List.replicate mx 0#8) ⋆
  array (t := i8) hd.phases_target (List.replicate mx 0#8) ⋆
  array (t := i8) hd.phases_best (List.replicate mx 0#8) ⋆
  array (t := i8) hd.walk_best (List.replicate mx 1#8) ⋆
  array (t := i32) hd.flags (List.replicate mx 0#32) ⋆
  array (t := i32) hd.level (List.replicate mx 0#32) ⋆
  array (t := i32) hd.reason (List.replicate mx 0xFFFFFFFF#32) ⋆
  array (t := i32) hd.heap (List.replicate mx 0#32) ⋆
  array (t := i32) hd.pos (List.replicate mx 0xFFFFFFFF#32) ⋆
  array (t := i32) hd.q_prev (List.replicate mx 0xFFFFFFFF#32) ⋆
  array (t := i32) hd.q_next (List.replicate mx 0xFFFFFFFF#32) ⋆
  array (t := i32) hd.q_stamp (List.replicate mx 0#32) ⋆
  array (t := i32) hd.frame_trail (List.replicate (mx + 1) 0#32) ⋆
  array (t := i32) hd.frame_dec (List.replicate (mx + 1) 0xFFFFFFFF#32) ⋆
  array64 hd.score (List.replicate mx 0#64) ⋆
  array64 hd.sim_sig (List.replicate mx 0#64)

/-- The `13` dynamic / uninitialized arrays of `InitDynArrs`. -/
@[expose] def initDynArrsMem (hd : FullHdr)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat) :
    Mem 64 → Prop :=
  array (t := i32) hd.trail a.trl ⋆
  array (t := i32) hd.trail_pos a.tpos ⋆
  array (t := i32) hd.tmp_lits a.tmp ⋆
  array (t := i32) hd.min_clr a.mclr ⋆
  array (t := i32) hd.shrink_stk a.shrk ⋆
  array (t := i32) hd.wsort a.wsort ⋆
  array (t := i32) hd.work_stk1 a.ws1 ⋆
  array (t := i32) hd.work_stk2 a.ws2 ⋆
  array (t := i32) hd.arena a.arena ⋆
  array (t := i32) hd.delayed a.del ⋆
  array (t := i32) hd.red_refs a.red ⋆
  array (t := i32) hd.extend_stk a.ext ⋆
  array (t := i32) hd.scratch_buf a.sbuf

/-- Complete spatial footprint of all `41` workspace arrays and alignment/slack padding after
`kissat_init_state` (`region (hp + 1152#64) (avail - 1152)`). -/
@[expose] def initStateArrsMem (hd : FullHdr) (avail : Nat)
    (a : InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
      hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat) :
    Mem 64 → Prop :=
  initZeroedPart1Arrs hd a.wstk ⋆ initZeroedPart2Arrs hd ⋆ initDynArrsMem hd a ⋆
    initPad hd avail

/-- Geometry, pointer-chain, cursor, and initialized header invariants established on a
successful return from `kissat_init_state` / `kissat_init_state_impl`. -/
structure InitStateHdrOk (hd : FullHdr) (hp : BitVec 64) (avail : Nat)
    (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (j : Nat) (rest : List UInt8)
    (fuel : BitVec 64) : Prop where
  mv_lt : hd.d.mv.toNat < Ref.dimacsBound
  max_vars_eq : hd.max_vars.toNat = hd.d.mv.toNat + hd.bva_cap.toNat
  max_vars_lt : hd.max_vars.toNat < 2 * Ref.dimacsBound
  nc_lt : hd.d.nc.toNat < Ref.dimacsBound
  arena_cap_lt : hd.arena_cap.toNat < 2 * Ref.dimacsBound
  wcap_pos : 1 ≤ hd.wcap.toNat
  wcap_lt : hd.wcap.toNat < 2 * Ref.dimacsBound
  delayed_cap_lt : hd.delayed_cap.toNat < Ref.dimacsBound
  red_cap_lt : hd.red_cap.toNat < 2 * Ref.dimacsBound
  extend_cap_lt : hd.extend_cap.toNat < Ref.dimacsBound
  scratch_cap_lt : hd.scratch_cap.toNat < Ref.dimacsBound
  avail_ge : 1152 ≤ avail
  hp_fit : hp.toNat + avail < 2 ^ 64
  hsize :
    fullFixedBytes hd.max_vars.toNat + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat +
      4 * hd.extend_cap.toNat + 4 * hd.scratch_cap.toNat ≤ avail
  ptrs_eq : initPtrsUpd hd hp hd.max_vars.toNat = hd
  watch_stk_eq : hd.watch_stk = hd.arena + BitVec.ofNat 64 (4 * hd.arena_cap.toNat)
  delayed_eq : hd.delayed = hd.watch_stk + BitVec.ofNat 64 (4 * hd.wcap.toNat)
  red_refs_eq : hd.red_refs = hd.delayed + BitVec.ofNat 64 (12 * hd.delayed_cap.toNat)
  extend_stk_eq : hd.extend_stk = hd.red_refs + BitVec.ofNat 64 (4 * hd.red_cap.toNat)
  scratch_buf_eq : hd.scratch_buf = hd.extend_stk + BitVec.ofNat 64 (4 * hd.extend_cap.toNat)
  header_eq : initHeaderUpd hd hd.d.mv hd.max_vars fuel = hd
  parse_ok : Ref.parseHeader cnfBytes = some (hd.d.mv.toNat, hd.d.nc.toNat, rest)
  j_le : j ≤ cnfBytes.length
  drop_eq : cnfBytes.drop j = rest
  d_cur_eq : hd.d.cur = cnf_ptr + BitVec.ofNat 64 j
  d_val_eq : hd.d.val = hd.d.nc

end LeanQbe.T.Examples.Kissat.Spec.Internal
