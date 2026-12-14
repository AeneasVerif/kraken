/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.Base
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps

/-!
# Shared Pure Helpers, Invariants & Callee Contracts for `Proofs.Lucky` (`Proofs.Lucky.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
Provides:
1. Pure BitVec arithmetic and indexing lemmas.
2. Small-footprint `LuckySparseInvW` / `LuckyOtfsInvW` / `LuckyLengthsOk` lemmas
   (`set_fuel`, `set_inconsistent`, `inconsistent_unsat`, `level0_unsat_of_conflict_ok`,
   `vals_zero_iff`, `trail_end_lt_of_unassigned`, `lucky_decide_preserves_sparseInvW`,
   `scan_backtrack_unassigned`).
3. `ArrSet` carving/merging helpers for `LuckyMem`.
4. Frame-parameterized callee contracts (`luckyAssignSpecWith`, `luckyBacktrackSpecWith`,
   `luckyPropagateSpecWith`, `luckyAnalyzeSpecWith`, `luckyOrderCallSpecWith`,
   `luckyPolarCallSpecWith`, `luckyScanCallSpecWith`, `luckyCallSpecWith`) specializing at
   `luckyEmpFrame` to pure `Spec.Lucky` / `Spec.Analyze` small-footprint contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.Lucky

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Reduce

public theorem LuckyPolarOk.toArenaOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk : List (BitVec 32)}
    (hok : LuckyPolarOk h vals fl ar wvec wstk) : ArenaOk h ar :=
  { len_le := hok.arena_len_le
    cap := hok.ar_len
    cap_lt := by have := hok.arena_cap_lt; unfold dimacsBound at this; omega }

public theorem luckyArrays_nodup : luckyArrays.Nodup := by decide

public theorem LuckyLengthsOk.toLuckyOrderOk {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) :
    LuckyOrderOk h vs.tarjan_reach vs.tarjan_mark vs.extend_stk := by
  have hmv := hl.max_vars_lt
  have hec := hl.extend_cap_lt
  unfold dimacsBound at hmv hec
  have hord := hl.tarjan_reach_len
  have htmk := hl.tarjan_mark_len
  have hext := hl.extend_stk_len
  exact
    { max_vars_lt := hl.max_vars_lt
      extend_cap_lt := hl.extend_cap_lt
      cur_vars_le := hl.cur_vars_le
      ord_len := by omega
      ord_lt := by omega
      tmk_len := by omega
      tmk_lt := by omega
      ext_len := by omega
      ext_lt := by omega }

public theorem LuckyLengthsOk.toLuckyPolarOk {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) :
    LuckyPolarOk h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk :=
  { max_vars_lt := hl.max_vars_lt
    arena_cap_lt := hl.arena_cap_lt
    wcap_lt := hl.wcap_lt
    cur_vars_le := hl.cur_vars_le
    arena_len_le := hl.arena_len_le
    wlen_le := hl.wlen_le
    vals_len := hl.values_len
    fl_len := hl.flags_len
    ar_len := hl.arena_len_arr
    wvec_len := hl.watch_vec_len
    wstk_len := hl.watch_stk_len }

public theorem LuckyLengthsOk.set_probing {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (v : BitVec 64) :
    LuckyLengthsOk (h.set_probing v) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
      hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
      hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
     hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

public theorem LuckySparseInvW.toInv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    LuckySparseInv F0 hp h ext vs :=
  ⟨F_cur, hinv⟩

public theorem LuckySparseInvW.toReduceInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    ReduceInvW F0 F_cur hp h ext vs :=
  ⟨hinv.m6, hinv.lengths.toLearnClauseLengthsOk.toReduceLengthsOk, hinv.core, hinv.frame_dec_ok,
   hinv.first_red_ok⟩

public theorem LuckySparseInvW.set_probing {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (v : BitVec 64) :
    LuckySparseInvW F0 F_cur hp (h.set_probing v) ext vs := by
  have hslice : ∀ {lit p rem},
      SparseWatchSliceOk F_cur h vs.arena vs.watch_stk lit p rem →
      SparseWatchSliceOk F_cur (h.set_probing v) vs.arena vs.watch_stk lit p rem := by
    intro lit p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
    | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 h5 ih
  have hc := hinv.core
  exact ⟨hinv.m6, hinv.lengths.set_probing v,
    ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero,
     ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term, hc.arena.lits_lt, hc.arena.entails⟩,
     hc.arena_nodup,
     ⟨hc.watches.bounds, hc.watches.pos_off, hc.watches.disjoint, hc.watches.no_sentinel,
      fun l hl => hslice (hc.watches.slices l hl), hc.watches.srch_ok,
      hc.watches.large_pairs_ok⟩,
     hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
     hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
     hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
     hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
     hc.reason_lit_mem⟩,
    hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

public theorem LuckySparseInv.set_probing {F0 : CNF Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInv F0 hp h ext vs) (v : BitVec 64) :
    LuckySparseInv F0 hp (h.set_probing v) ext vs :=
  let ⟨F_cur, hw⟩ := hinv
  ⟨F_cur, hw.set_probing v⟩

end LeanQbe.T.Examples.Kissat.Spec.Lucky

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-- `framecalc` definitional equation for `LuckyOrderMem`. -/
@[framecalc] public theorem luckyOrderMem_eq (hp : BitVec 64) (h : FullHdr)
    (ord tmk ext : List (BitVec 32)) :
    LuckyOrderMem hp h ord tmk ext =
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach ord ⋆
        array (t := i32) h.tarjan_mark tmk ⋆ array (t := i32) h.extend_stk ext) :=
  rfl

/-- `framecalc` definitional equation for `LuckyMem`. -/
@[framecalc] public theorem luckyMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h luckyArrays vs) :=
  rfl

/-! ## 1. Pure BitVec & Literal Arithmetic Helpers -/

public theorem polar_widx_0 {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 (v <<< (1 : Nat)))) <<< (1 : Nat)).toNat =
      4 * v.toNat := by
  grind

public theorem polar_widx_1 {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 ((v <<< (1 : Nat)) ||| 1#64))) <<< (1 : Nat)).toNat =
      4 * v.toNat + 2 := by
  grind [bv64_shl1_or1_toNat]

/-! ## 2. Small-Footprint Invariant & Length Lemmas -/

/-- Witnessed OTFS invariant over `luckyArrays` + `M6HdrExt`. -/
public structure LuckyOtfsInvW (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  lengths : LuckyLengthsOk h vs
  core : LearnOtfsCoreInvW F0 F_cur h vs
  last_learned : LastLearnedWf h vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h vs.arena
  frame_dec_ok : FrameDecOk h vs.frame_dec
  mark_zero : MarkZero h vs.mark
  lit_mark_zero : LitMarkZero h vs.lit_mark

public theorem luckySparseInvW_toOtfs {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    LuckyOtfsInvW F0 F_cur hp h ext vs :=
  ⟨hinv.m6, hinv.lengths, (ReduceSparseCoreInvW.toLearnSparse hinv.core).toLearnOtfsCoreInvW,
    hinv.core.last_learned, hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero,
    hinv.lit_mark_zero⟩

public theorem luckyOtfsInvW_toSparse_of_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckyOtfsInvW F0 F_cur hp h ext vs) (hl0 : h.cur_level = 0#64) :
    LuckySparseInvW F0 F_cur hp h ext vs := by
  have hc := hinv.core
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hnone : ∀ idx < h.trail_end.toNat,
      vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    intro idx hidx
    have hlt := hc.trail_lits_lt idx hidx
    have ht := hc.trail_vals_true idx hidx
    have hlv := hc.vals_lvl_le _ hlt ht
    exact hc.vals_level0_rsn_none _ hlt ht (by omega)
  exact ⟨hinv.m6, hinv.lengths,
    ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches,
     hinv.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
     hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
     hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
     hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt,
     fun idx hidx hne => absurd (hnone idx hidx) hne,
     fun idx hidx hne _ => absurd (hnone idx hidx) hne⟩,
    hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

public theorem luckyLengthsOk_toAnalyze {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) : AnalyzeLengthsOk h vs :=
  ⟨hl.toLearnClauseLengthsOk, hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr,
    hl.repr_len, hl.shrink_stk_len⟩

public theorem luckySparseInvW_toAnalyze {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) :
    AnalyzeSparseInvW F0 F_cur hp h ext vs :=
  ⟨hinv.m6, luckyLengthsOk_toAnalyze hinv.lengths, hinv.core, hinv.first_red_ok,
    hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

public theorem luckyLengthsOk_set_fuel {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (f : BitVec 64) :
    LuckyLengthsOk (h.set_fuel f) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
      hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
      hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
     hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

public theorem luckyLengthsOk_set_inconsistent {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (v : BitVec 64) :
    LuckyLengthsOk (h.set_inconsistent v) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
      hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
      hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
     hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

public theorem luckyLengthsOk_set_cur_level {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (v : BitVec 64) :
    LuckyLengthsOk (h.set_cur_level v) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
      hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
      hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
     hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

public theorem luckySparseInvW_set_fuel {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (f : BitVec 64) :
    LuckySparseInvW F0 F_cur hp (h.set_fuel f) ext vs := by
  have hslice : ∀ {lit p rem},
      SparseWatchSliceOk F_cur h vs.arena vs.watch_stk lit p rem →
      SparseWatchSliceOk F_cur (h.set_fuel f) vs.arena vs.watch_stk lit p rem := by
    intro lit p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
    | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 h5 ih
  have hc := hinv.core
  exact ⟨hinv.m6, luckyLengthsOk_set_fuel hinv.lengths f,
    ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero,
     ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term, hc.arena.lits_lt, hc.arena.entails⟩,
     hc.arena_nodup,
     ⟨hc.watches.bounds, hc.watches.pos_off, hc.watches.disjoint, hc.watches.no_sentinel,
      fun l hl => hslice (hc.watches.slices l hl), hc.watches.srch_ok,
      hc.watches.large_pairs_ok⟩,
     hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
     hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
     hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
     hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
     hc.reason_lit_mem⟩,
    hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

public theorem luckySparseInv_set_fuel {F0 : CNF Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInv F0 hp h ext vs) (f : BitVec 64) :
    LuckySparseInv F0 hp (h.set_fuel f) ext vs :=
  let ⟨F_cur, hw⟩ := hinv
  ⟨F_cur, luckySparseInvW_set_fuel hw f⟩

public theorem luckySparseInvW_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs) (hinc : h.inconsistent ≠ 0#64) :
    F0.Unsat :=
  hinv.core.ext_sound.2 (hinv.core.inconsistent_sound hinc)

public theorem luckySparseInv_inconsistent_unsat {F0 : CNF Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInv F0 hp h ext vs) (hinc : h.inconsistent ≠ 0#64) :
    F0.Unsat :=
  let ⟨_, hw⟩ := hinv
  luckySparseInvW_inconsistent_unsat hw hinc

public theorem reduceSparse_val_zero_not_on_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hvar
  rcases (litVar_eq_iff _ l).mp hvar with h1 | h2
  · have ht := hc.trail_vals_true i hi; rw [h1, hz] at ht; cases ht
  · have ht := hc.trail_vals_true i hi
    dsimp only [litNeg] at h2
    have hf := (hc.vals_neg_iff l hl).mpr (by rwa [← h2])
    rw [hz] at hf; cases hf

public theorem reduceSparse_vals_other_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    {l v : Nat} (hl : l < 2 * h.cur_vars.toNat) (hlv : l / 2 = v)
    (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8) :
    vs.values[l]?.getD 0#8 = 0#8 := by
  have h2v : 2 * v < 2 * h.cur_vars.toNat := by omega
  rcases (litVar_eq_iff (2 * v) l).mp (by dsimp [litVar]; omega) with h1 | h2
  · rwa [h1] at hval0
  · dsimp only [litNeg] at h2
    rcases hc.vals_domain l hl with hz | ht | hf
    · exact hz
    · have := (hc.vals_neg_iff (2 * v) h2v).mpr (by rw [h2, nat_xor1_xor1]; exact ht)
      rw [hval0] at this; cases this
    · have := (hc.vals_neg_iff l hl).mp hf
      rw [← h2, hval0] at this; cases this

public theorem reduceSparse_trail_end_lt_of_unassigned {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    {v : Nat} (hv : v < h.cur_vars.toNat) (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hc.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hc.trail_lits_lt i hi; omega) hv
    (by
      have h2v : 2 * v < 2 * h.cur_vars.toNat := by omega
      simpa [show (2 * v) / 2 = v by omega] using
        reduceSparse_val_zero_not_on_trail hc h2v hval0)

public theorem reduceSparse_level0_unsat_of_conflict_ok {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hc : ReduceSparseCoreInvW F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    (hcf : LearnConflictOkW F_cur h vs) : F0.Unsat := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  rcases hcf with ⟨_, h0lt, h1lt, hf0, hf1, hent⟩ | ⟨_, href, hng, hfals⟩
  · refine hc.ext_sound.2 (unsat_of_entails_nil (entails_of_mem_or_false hent fun l hl => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    right; rcases hl with rfl | rfl
    · have ht := (hc.vals_neg_iff _ h0lt).mp hf0
      have hn : h.confl_lit0.toNat ^^^ 1 < 2 * h.cur_vars.toNat := by
        have := nat_xor1_div2 h.confl_lit0.toNat; omega
      have hlv := hc.vals_lvl_le _ hn ht; dsimp only [litNeg]
      exact hc.vals_level0_sound _ hn ht (by rw [nat_xor1_div2] at hlv ⊢; omega)
    · have ht := (hc.vals_neg_iff _ h1lt).mp hf1
      have hn : h.confl_lit1.toNat ^^^ 1 < 2 * h.cur_vars.toNat := by
        have := nat_xor1_div2 h.confl_lit1.toNat; omega
      have hlv := hc.vals_lvl_le _ hn ht; dsimp only [litNeg]
      exact hc.vals_level0_sound _ hn ht (by rw [nat_xor1_div2] at hlv ⊢; omega)
  · refine hc.ext_sound.2
      (unsat_of_entails_nil (entails_of_mem_or_false (hc.arena.entails _ href hng) fun l hl => ?_))
    right
    have hlt := hc.arena.lits_lt _ href hng l hl
    have ht := (hc.vals_neg_iff l hlt).mp (hfals l hl)
    have hn : (l ^^^ 1) < 2 * h.cur_vars.toNat := by have := nat_xor1_div2 l; omega
    have hlv := hc.vals_lvl_le _ hn ht; dsimp only [litNeg]
    exact hc.vals_level0_sound _ hn ht (by rw [nat_xor1_div2] at hlv ⊢; omega)

private theorem lucky_decide_lengthsOk {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (hte_lt : h.trail_end.toNat < h.cur_vars.toNat)
    {lit : BitVec 32} {v : Nat}
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)} {unass' unfl' : BitVec 64}
    (hfl_len : flags'.length = h.max_vars.toNat) (hph_len : phases'.length = h.max_vars.toNat) :
    let nlvl_bv : BitVec 64 := h.cur_level + 1#64
    let h' : FullHdr :=
      { h with
        cur_level := nlvl_bv, trail_end := h.trail_end + 1#64
        unassigned := unass', unflushed := unfl' }
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs.level.set v (nlvl_bv.setWidth 32)
        reason := vs.reason.set v 0xFFFFFFFF#32, trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
        frame_trail := vs.frame_trail.set nlvl_bv.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl_bv.toNat lit, phases := phases' }
    LuckyLengthsOk h' vs' := by
  intro nlvl_bv h' vs'
  have hmv := hl.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hl.cur_vars_le
  have hte1 : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by bv_omega
  exact
    ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
        hl.cur_vars_le, hl.arena_len_le, hl.wlen_le,
        by change (h.trail_end + 1#64).toNat ≤ h.cur_vars.toNat; rw [hte1]; omega,
        by change h.propagated.toNat ≤ (h.trail_end + 1#64).toNat
           rw [hte1]; have := hl.propagated_le; omega,
        by dsimp only [vs', h']; simp [hl.values_len], hfl_len,
        by dsimp only [vs', h']; simp [hl.level_len],
        by dsimp only [vs', h']; simp [hl.reason_len],
        by dsimp only [vs', h']; simp [hl.trail_len],
        by dsimp only [vs', h']; simp [hl.trail_pos_len],
        by dsimp only [vs', h']; simp [hl.frame_trail_len],
        hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hph_len,
        hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
        hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
        hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
       hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
       by dsimp only [vs', h']; simp [hl.frame_dec_len], hl.walk_best_len, hl.work_stk1_len,
       hl.work_stk2_len, hl.red_refs_len, hl.extend_stk_len⟩,
      hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
     hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
     hl.tarjan_mark_len, hl.tarjan_reach_len⟩

public theorem lucky_decide_preserves_sparseInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {lit : BitVec 32} {v : Nat}
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs)
    (hv_lt : v < h.cur_vars.toNat) (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8)
    (hlit_v : lit.toNat / 2 = v)
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)} {unass' unfl' : BitVec 64}
    (hfl_len : flags'.length = h.max_vars.toNat) (hph_len : phases'.length = h.max_vars.toNat) :
    let nlvl_bv : BitVec 64 := h.cur_level + 1#64
    let h' : FullHdr :=
      { h with
        cur_level := nlvl_bv, trail_end := h.trail_end + 1#64
        unassigned := unass', unflushed := unfl' }
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags', level := vs.level.set v (nlvl_bv.setWidth 32)
        reason := vs.reason.set v 0xFFFFFFFF#32, trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
        frame_trail := vs.frame_trail.set nlvl_bv.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl_bv.toNat lit, phases := phases' }
    LuckySparseInvW F0 F_cur hp h' ext vs' := by
  intro nlvl_bv h' vs'
  have hl := hinv.lengths; have hc := hinv.core
  have hmv := hl.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hl.cur_vars_le
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    reduceSparse_trail_end_lt_of_unassigned hc hv_lt hval0
  have hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat := hc.cur_level_le
  have hnlvl_toNat : nlvl_bv.toNat = h.cur_level.toNat + 1 := by dsimp only [nlvl_bv]; bv_omega
  have hte1_toNat : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by bv_omega
  have hnlvl_32 : (nlvl_bv.setWidth 32).toNat = h.cur_level.toNat + 1 := by
    rw [bv64_setWidth32_toNat (by omega), hnlvl_toNat]
  have hte_32 : (h.trail_end.setWidth 32).toNat = h.trail_end.toNat :=
    bv64_setWidth32_toNat (by omega)
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by omega
  have hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8 :=
    reduceSparse_vals_other_zero hc hlit_lt hlit_v hval0
  have hnot_v : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v :=
    hlit_v ▸ reduceSparse_val_zero_not_on_trail hc hlit_lt hval_lit
  have hne_lit : lit.toNat ^^^ 1 ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hte_max : h.trail_end.toNat < h.max_vars.toNat := by omega
  have hv_max : v < h.max_vars.toNat := by omega
  have hnlvl_ft : nlvl_bv.toNat < vs.frame_trail.length := by
    rw [hnlvl_toNat, hl.frame_trail_len]; omega
  have hnlvl_fd : nlvl_bv.toNat < vs.frame_dec.length := by
    rw [hnlvl_toNat, hl.frame_dec_len]; omega
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      (vs'.trail[i]?.getD 0#32).toNat =
        if i = h.trail_end.toNat then lit.toNat else (vs.trail[i]?.getD 0#32).toNat := fun i _ => by
    by_cases he : i = h.trail_end.toNat
    · subst he; simp [vs', List.getElem?_set_self (by rw [hl.trail_len]; exact hte_max)]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hlvl_get : ∀ w < h.cur_vars.toNat,
      (vs'.level[w]?.getD 0#32).toNat =
        if w = v then h.cur_level.toNat + 1 else (vs.level[w]?.getD 0#32).toNat := fun w _ => by
    by_cases he : w = v
    · subst he; simp [vs', List.getElem?_set_self (by rw [hl.level_len]; exact hv_max), hnlvl_32]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat ^^^ 1 then 0xFF#8 else if l = lit.toNat then 1#8
        else vs.values[l]?.getD 0#8 := fun l hl_lt => by
    by_cases h1 : l = lit.toNat ^^^ 1
    · subst h1; dsimp only [vs']; simp only [↓reduceIte]
      rw [List.getElem?_set_self (by simp [hl.values_len]; omega)]; rfl
    · dsimp only [vs']; simp only [h1, ↓reduceIte]; rw [List.getElem?_set_ne (Ne.symm h1)]
      by_cases h2 : l = lit.toNat
      · subst h2; simp only [↓reduceIte]
        rw [List.getElem?_set_self (by rw [hl.values_len]; omega)]; rfl
      · simp only [h2, ↓reduceIte]; rw [List.getElem?_set_ne (Ne.symm h2)]
  have hrsn_get : ∀ w < h.cur_vars.toNat,
      vs'.reason[w]?.getD 0xFFFFFFFF#32 =
        if w = v then 0xFFFFFFFF#32 else vs.reason[w]?.getD 0xFFFFFFFF#32 := fun w _ => by
    by_cases he : w = v
    · subst he; simp [vs', List.getElem?_set_self (by rw [hl.reason_len]; exact hv_max)]
    · simp [vs', he, List.getElem?_set_ne (Ne.symm he)]
  have hslice : ∀ {l p rem},
      SparseWatchSliceOk F_cur h vs.arena vs.watch_stk l p rem →
      SparseWatchSliceOk F_cur h' vs.arena vs.watch_stk l p rem := by
    intro l p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
    | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 h5 ih
  refine ⟨hinv.m6, lucky_decide_lengthsOk hl hte_lt hfl_len hph_len, ?_, hinv.first_red_ok, ?_,
    hinv.mark_zero, hinv.lit_mark_zero⟩
  · refine
      { ext_sound := hc.ext_sound, inconsistent_sound := hc.inconsistent_sound
        dense_zero := hc.dense_zero
        arena := ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term,
          hc.arena.lits_lt, hc.arena.entails⟩
        arena_nodup := hc.arena_nodup
        watches := ⟨hc.watches.bounds, hc.watches.pos_off, hc.watches.disjoint,
          hc.watches.no_sentinel, fun l hl => hslice (hc.watches.slices l hl),
          hc.watches.srch_ok, hc.watches.large_pairs_ok⟩
        last_learned := hc.last_learned
        cur_level_le := by change nlvl_bv.toNat ≤ (h.trail_end + 1#64).toNat; omega
        trail_lits_lt := fun i hi => by
          change i < (h.trail_end + 1#64).toNat at hi; rw [hte1_toNat] at hi
          rw [htrl_get i hi]; split
          · exact hlit_lt
          · exact hc.trail_lits_lt i (by omega)
        trail_vars_nodup := fun i j hi hj hveq => by
          change i < (h.trail_end + 1#64).toNat at hi
          change j < (h.trail_end + 1#64).toNat at hj
          rw [hte1_toNat] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hveq
          split at hveq <;> split at hveq
          · omega
          · exact absurd (hlit_v ▸ hveq.symm) (hnot_v j (by omega))
          · exact absurd (hlit_v ▸ hveq) (hnot_v i (by omega))
          · exact hc.trail_vars_nodup i j (by omega) (by omega) hveq
        vals_domain := fun l hl_lt => by
          rw [hvals_get l hl_lt]; split
          · exact Or.inr (Or.inr rfl)
          · split
            · exact Or.inr (Or.inl rfl)
            · exact hc.vals_domain l hl_lt
        vals_neg_iff := fun l hl_lt => by
          change l < 2 * h.cur_vars.toNat at hl_lt
          have hl1_lt : l ^^^ 1 < 2 * h.cur_vars.toNat := by
            have := nat_xor1_div2 l; omega
          rw [hvals_get l hl_lt, hvals_get (l ^^^ 1) hl1_lt]
          by_cases h1 : l = lit.toNat ^^^ 1
          · rw [h1, nat_xor1_xor1]; simp [hne_lit.symm]
          · by_cases h2 : l = lit.toNat
            · rw [h2]; simp [hne_lit.symm]
            · have h1' : l ^^^ 1 ≠ lit.toNat := fun he => h1 (by rw [← he, nat_xor1_xor1])
              have h2' : l ^^^ 1 ≠ lit.toNat ^^^ 1 := fun he =>
                h2 (by have := congrArg (· ^^^ 1) he; rwa [nat_xor1_xor1, nat_xor1_xor1] at this)
              simp only [h1, h2, h1', h2', ↓reduceIte]
              exact hc.vals_neg_iff l hl_lt
        trail_vals_true := fun i hi => by
          change i < (h.trail_end + 1#64).toNat at hi; rw [hte1_toNat] at hi
          have hlt_i : (vs'.trail[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
            rw [htrl_get i hi]; split
            · exact hlit_lt
            · exact hc.trail_lits_lt i (by omega)
          rw [hvals_get _ hlt_i, htrl_get i hi]
          by_cases hie : i = h.trail_end.toNat
          · simp [hie, hne_lit.symm]
          · have hi_lt : i < h.trail_end.toNat := by omega
            have hne1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun he =>
              hnot_v i hi_lt (by rw [he, nat_xor1_div2, hlit_v])
            have hne2 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun he =>
              hnot_v i hi_lt (by rw [he, hlit_v])
            simp only [hie, hne1, hne2, ↓reduceIte]
            exact hc.trail_vals_true i hi_lt
        vals_pos_on_trail := fun l hl_lt hval hpos => by
          change l < 2 * h.cur_vars.toNat at hl_lt
          rw [hvals_get l hl_lt] at hval
          by_cases h1 : l = lit.toNat ^^^ 1
          · simp only [h1, ↓reduceIte] at hval; cases hval
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2 : l = lit.toNat
            · refine ⟨h.trail_end.toNat, by change _ < (h.trail_end + 1#64).toNat; omega, ?_⟩
              rw [htrl_get h.trail_end.toNat (by omega)]; simp [h2]
            · simp only [h2, ↓reduceIte] at hval
              have hlv_ne : l / 2 ≠ v := fun heq => by
                rcases (litVar_eq_iff l lit.toNat).mp (by dsimp [litVar]; omega) with ha | ha
                · exact h2 ha
                · dsimp only [litNeg] at ha; exact h1 ha
              rw [hlvl_get _ (by omega)] at hpos; simp only [hlv_ne, ↓reduceIte] at hpos
              obtain ⟨i, hi, heq⟩ := hc.vals_pos_on_trail l hl_lt hval hpos
              exact ⟨i, by change _ < (h.trail_end + 1#64).toNat; omega,
                by rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]⟩
        vals_lvl_le := fun l hl_lt hval => by
          change l < 2 * h.cur_vars.toNat at hl_lt
          change _ ≤ nlvl_bv.toNat; rw [hvals_get l hl_lt] at hval; rw [hnlvl_toNat]
          rw [hlvl_get _ (by omega)]
          by_cases h1 : l = lit.toNat ^^^ 1
          · simp only [h1, ↓reduceIte] at hval; cases hval
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2 : l = lit.toNat
            · subst h2; simp [hlit_v]
            · simp only [h2, ↓reduceIte] at hval
              have hlv_ne : l / 2 ≠ v := fun heq => by
                rcases (litVar_eq_iff l lit.toNat).mp (by dsimp [litVar]; omega) with ha | ha
                · exact h2 ha
                · dsimp only [litNeg] at ha; exact h1 ha
              simp only [hlv_ne, ↓reduceIte]
              have := hc.vals_lvl_le l hl_lt hval; omega
        dec_earliest := fun i j hi hj hlv hdec => by
          change i < (h.trail_end + 1#64).toNat at hi
          change j < (h.trail_end + 1#64).toNat at hj
          rw [hte1_toNat] at hi hj
          rw [htrl_get i hi, htrl_get j hj] at hlv
          rw [htrl_get j hj] at hdec
          by_cases hje : j = h.trail_end.toNat
          · subst hje
            by_cases hie : i = h.trail_end.toNat
            · omega
            · exfalso
              have hi_lt : i < h.trail_end.toNat := by omega
              have hwi : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                have := hc.trail_lits_lt i hi_lt; omega
              simp only [hie, ↓reduceIte, hlit_v] at hlv
              rw [hlvl_get _ hwi, hlvl_get v hv_lt] at hlv
              simp only [hnot_v i hi_lt, ↓reduceIte] at hlv
              have := hc.vals_lvl_le _ (hc.trail_lits_lt i hi_lt) (hc.trail_vals_true i hi_lt)
              omega
          · have hj_lt : j < h.trail_end.toNat := by omega
            by_cases hie : i = h.trail_end.toNat
            · omega
            · have hi_lt : i < h.trail_end.toNat := by omega
              have hwi : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                have := hc.trail_lits_lt i hi_lt; omega
              have hwj : (vs.trail[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
                have := hc.trail_lits_lt j hj_lt; omega
              simp only [hie, hje, ↓reduceIte] at hlv hdec
              rw [hlvl_get _ hwi, hlvl_get _ hwj] at hlv
              simp only [hnot_v i hi_lt, hnot_v j hj_lt, ↓reduceIte] at hlv
              rw [hlvl_get _ hwj, hrsn_get _ hwj] at hdec
              simp only [hnot_v j hj_lt, ↓reduceIte] at hdec
              exact hc.dec_earliest i j hi_lt hj_lt hlv hdec
        levels_inhabited := fun L h1 hL => by
          change L ≤ nlvl_bv.toNat at hL; rw [hnlvl_toNat] at hL
          by_cases hLn : L = h.cur_level.toNat + 1
          · refine ⟨h.trail_end.toNat, by change _ < (h.trail_end + 1#64).toNat; omega, ?_⟩
            rw [htrl_get h.trail_end.toNat (by omega)]
            simp only [↓reduceIte, hlit_v]
            rw [hlvl_get v hv_lt]; simp only [↓reduceIte, hLn]
          · obtain ⟨i, hi, heq⟩ := hc.levels_inhabited L h1 (by omega)
            refine ⟨i, by change _ < (h.trail_end + 1#64).toNat; omega, ?_⟩
            have hwi : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
              have := hc.trail_lits_lt i hi; omega
            rw [htrl_get i (by omega)]
            simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
            rw [hlvl_get _ hwi]; simp only [hnot_v i hi, ↓reduceIte, heq]
        vals_level0_sound := fun l hl_lt hval h0 => by
          change l < 2 * h.cur_vars.toNat at hl_lt
          rw [hvals_get l hl_lt] at hval; rw [hlvl_get _ (by omega)] at h0
          by_cases h1 : l = lit.toNat ^^^ 1
          · simp only [h1, ↓reduceIte] at hval; cases hval
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2 : l = lit.toNat
            · subst h2; simp [hlit_v] at h0
            · simp only [h2, ↓reduceIte] at hval
              have hlv_ne : l / 2 ≠ v := fun heq => by
                rcases (litVar_eq_iff l lit.toNat).mp (by dsimp [litVar]; omega) with ha | ha
                · exact h2 ha
                · dsimp only [litNeg] at ha; exact h1 ha
              simp only [hlv_ne, ↓reduceIte] at h0
              exact hc.vals_level0_sound l hl_lt hval h0
        trail_pos_inv := fun i hi => by
          change i < (h.trail_end + 1#64).toNat at hi; rw [hte1_toNat] at hi
          rw [htrl_get i hi]
          by_cases hie : i = h.trail_end.toNat
          · subst hie; simp only [↓reduceIte, hlit_v, vs']
            rw [List.getElem?_set_self (by rw [hl.trail_pos_len]; exact hv_max), Option.getD_some,
              hte_32]
          · have hi_lt : i < h.trail_end.toNat := by omega
            simp only [hie, ↓reduceIte, vs']
            rw [List.getElem?_set_ne (Ne.symm (hnot_v i hi_lt))]
            exact hc.trail_pos_inv i hi_lt
        vals_level0_rsn_none := fun l hl_lt hval h0 => by
          change l < 2 * h.cur_vars.toNat at hl_lt
          rw [hvals_get l hl_lt] at hval
          rw [hlvl_get _ (by omega)] at h0; rw [hrsn_get _ (by omega)]
          by_cases h1 : l = lit.toNat ^^^ 1
          · simp only [h1, ↓reduceIte] at hval; cases hval
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2 : l = lit.toNat
            · subst h2; simp [hlit_v] at h0
            · simp only [h2, ↓reduceIte] at hval
              have hlv_ne : l / 2 ≠ v := fun heq => by
                rcases (litVar_eq_iff l lit.toNat).mp (by dsimp [litVar]; omega) with ha | ha
                · exact h2 ha
                · dsimp only [litNeg] at ha; exact h1 ha
              simp only [hlv_ne, ↓reduceIte] at h0 ⊢
              exact hc.vals_level0_rsn_none l hl_lt hval h0
        frame_trail_lt := fun L hL => by
          change L ≤ nlvl_bv.toNat at hL
          change _ ≤ (h.trail_end + 1#64).toNat; rw [hte1_toNat]
          by_cases hL0 : L = 0
          · simp [hL0]
          · simp only [hL0, ↓reduceIte]
            by_cases hLn : L = nlvl_bv.toNat
            · subst hLn; dsimp only [vs']
              rw [List.getElem?_set_self hnlvl_ft, Option.getD_some, hte_32]; omega
            · dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hLn)]
              have := hc.frame_trail_lt L (by omega); simp only [hL0, ↓reduceIte] at this; omega
        frame_trail_mono := fun L1 L2 h12 h2 => by
          change L2 ≤ nlvl_bv.toNat at h2
          by_cases h10 : L1 = 0
          · simp [h10]
          · have h20 : L2 ≠ 0 := by omega
            simp only [h10, h20, ↓reduceIte]
            by_cases h2n : L2 = nlvl_bv.toNat
            · subst h2n; dsimp only [vs']
              rw [List.getElem?_set_self hnlvl_ft, Option.getD_some, hte_32]
              by_cases h1n : L1 = nlvl_bv.toNat
              · subst h1n; rw [List.getElem?_set_self hnlvl_ft, Option.getD_some, hte_32]
                exact Nat.le_refl _
              · rw [List.getElem?_set_ne (Ne.symm h1n)]
                have := hc.frame_trail_lt L1 (by omega); simp only [h10, ↓reduceIte] at this
                exact this
            · have h1n : L1 ≠ nlvl_bv.toNat := by omega
              dsimp only [vs']
              rw [List.getElem?_set_ne (Ne.symm h1n), List.getElem?_set_ne (Ne.symm h2n)]
              have := hc.frame_trail_mono L1 L2 h12 (by omega)
              simpa only [h10, h20, ↓reduceIte] using this
        frame_trail_before_lt := fun L h1 hL i hi => by
          change L ≤ nlvl_bv.toNat at hL
          have hL0 : L ≠ 0 := by omega
          by_cases hLn : L = nlvl_bv.toNat
          · subst hLn; dsimp only [vs'] at hi
            rw [List.getElem?_set_self hnlvl_ft, Option.getD_some, hte_32] at hi
            have hwi : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
              have := hc.trail_lits_lt i hi; omega
            rw [htrl_get i (by omega)]
            simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
            rw [hlvl_get _ hwi]; simp only [hnot_v i hi, ↓reduceIte, hnlvl_toNat]
            have := hc.vals_lvl_le _ (hc.trail_lits_lt i hi) (hc.trail_vals_true i hi); omega
          · dsimp only [vs'] at hi; rw [List.getElem?_set_ne (Ne.symm hLn)] at hi
            have hft := hc.frame_trail_lt L (by omega)
            simp only [hL0, ↓reduceIte] at hft
            have hi_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le hi hft
            have hwi : (vs.trail[i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
              have := hc.trail_lits_lt i hi_te; omega
            rw [htrl_get i (by omega)]
            simp only [show i ≠ h.trail_end.toNat by omega, ↓reduceIte]
            rw [hlvl_get _ hwi]; simp only [hnot_v i hi_te, ↓reduceIte]
            exact hc.frame_trail_before_lt L h1 (by omega) i hi
        reason_inv := fun idx hi hne => by
          change idx < (h.trail_end + 1#64).toNat at hi; rw [hte1_toNat] at hi
          dsimp only at hne ⊢
          rw [htrl_get idx hi] at hne ⊢
          by_cases hie : idx = h.trail_end.toNat
          · simp only [hie, ↓reduceIte, hlit_v] at hne
            rw [hrsn_get v hv_lt] at hne; simp only [↓reduceIte] at hne; exact absurd rfl hne
          · have hi_lt : idx < h.trail_end.toNat := by omega
            have hwi : (vs.trail[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
              have := hc.trail_lits_lt idx hi_lt; omega
            simp only [hie, ↓reduceIte] at hne ⊢
            rw [hrsn_get _ hwi] at hne ⊢; simp only [hnot_v idx hi_lt, ↓reduceIte] at hne ⊢
            have hr0 := hc.reason_inv idx hi_lt hne
            dsimp only at hr0
            by_cases hbit :
                (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                  0x80000000#32) ≠ 0#32
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hbit)] at hr0 ⊢
              obtain ⟨hot, hent, hcase⟩ := hr0
              refine ⟨hot, hent, ?_⟩
              rcases hcase with ⟨hot0, hotv⟩ | ⟨m, hm, htm, hml⟩
              · left
                have hne1 :
                    (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                      0x7FFFFFFF#32).toNat ≠ lit.toNat ^^^ 1 := fun he => by
                  rw [he, reduceSparse_vals_other_zero hc (by omega)
                    (by rw [nat_xor1_div2, hlit_v]) hval0] at hotv
                  cases hotv
                have hne2 :
                    (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                      0x7FFFFFFF#32).toNat ≠ lit.toNat := fun he => by
                  rw [he, hval_lit] at hotv; cases hotv
                have hnot_v_ot :
                    (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                      0x7FFFFFFF#32).toNat / 2 ≠ v := fun heq => by
                  rcases (litVar_eq_iff
                      (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                        0x7FFFFFFF#32).toNat
                      lit.toNat).mp (by unfold litVar; rw [heq, hlit_v]) with ha | ha
                  · exact hne2 ha
                  · dsimp only [litNeg] at ha; exact hne1 ha
                rw [hlvl_get _ (by omega), hvals_get _ hot]
                simp only [hnot_v_ot, hne1, hne2, ↓reduceIte]
                exact ⟨hot0, hotv⟩
              · right
                refine ⟨m, hm, ?_, ?_⟩
                · rw [htrl_get m (by omega)]
                  simp only [show m ≠ h.trail_end.toNat by omega, ↓reduceIte, htm]
                · have hwm : (vs.trail[m]?.getD 0#32).toNat / 2 =
                      (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                        0x7FFFFFFF#32).toNat / 2 := by
                    rw [htm]; exact nat_xor1_div2 _
                  have hne_ot :
                      (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                        0x7FFFFFFF#32).toNat / 2 ≠ v := hwm ▸ hnot_v m (by omega)
                  rw [hlvl_get _ (by omega), hlvl_get _ hwi]
                  simp only [hne_ot, hnot_v idx hi_lt, ↓reduceIte]
                  exact hml
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hbit)] at hr0 ⊢
              obtain ⟨href, hng, hqs⟩ := hr0
              refine ⟨href, hng, fun q hq => ?_⟩
              rcases hqs q hq with rfl | ⟨hq0, hqv⟩ | ⟨m, hm, htm, hml⟩
              · exact Or.inl rfl
              · right; left
                have hq_lt : q / 2 < h.cur_vars.toNat := by
                  have := hc.arena.lits_lt _ href hng q hq; omega
                have hne1 : q ≠ lit.toNat ^^^ 1 := fun he => by
                  rw [he, reduceSparse_vals_other_zero hc (by omega)
                    (by rw [nat_xor1_div2, hlit_v]) hval0] at hqv
                  cases hqv
                have hne2 : q ≠ lit.toNat := fun he => by
                  rw [he, hval_lit] at hqv; cases hqv
                have hnot_v_q : q / 2 ≠ v := fun heq => by
                  rcases (litVar_eq_iff q lit.toNat).mp (by dsimp [litVar]; omega) with ha | ha
                  · exact hne2 ha
                  · dsimp only [litNeg] at ha; exact hne1 ha
                rw [hlvl_get _ hq_lt, hvals_get q (hc.arena.lits_lt _ href hng q hq)]
                simp only [hnot_v_q, hne1, hne2, ↓reduceIte]
                exact ⟨hq0, hqv⟩
              · right; right
                refine ⟨m, hm, ?_, ?_⟩
                · rw [htrl_get m (by omega)]
                  simp only [show m ≠ h.trail_end.toNat by omega, ↓reduceIte, htm]
                · have hwm : (vs.trail[m]?.getD 0#32).toNat / 2 = q / 2 := by
                    rw [htm]; exact nat_xor1_div2 q
                  have hne_q : q / 2 ≠ v := hwm ▸ hnot_v m (by omega)
                  have hq_lt : q / 2 < h.cur_vars.toNat := by
                    have := hc.arena.lits_lt _ href hng q hq; omega
                  rw [hlvl_get _ hq_lt, hlvl_get _ hwi]
                  simp only [hne_q, hnot_v idx hi_lt, ↓reduceIte]
                  exact hml
        reason_lit_mem := fun idx hi hne hlg => by
          change idx < (h.trail_end + 1#64).toNat at hi; rw [hte1_toNat] at hi
          rw [htrl_get idx hi] at hne hlg ⊢
          by_cases hie : idx = h.trail_end.toNat
          · simp only [hie, ↓reduceIte, hlit_v] at hne
            rw [hrsn_get v hv_lt] at hne; simp only [↓reduceIte] at hne; exact absurd rfl hne
          · have hi_lt : idx < h.trail_end.toNat := by omega
            have hwi : (vs.trail[idx]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by
              have := hc.trail_lits_lt idx hi_lt; omega
            simp only [hie, ↓reduceIte] at hne hlg ⊢
            rw [hrsn_get _ hwi] at hne hlg ⊢; simp only [hnot_v idx hi_lt, ↓reduceIte] at hne hlg ⊢
            exact hc.reason_lit_mem idx hi_lt hne hlg }
  · intro L h1 hL
    change L ≤ nlvl_bv.toNat at hL
    by_cases hLn : L = nlvl_bv.toNat
    · subst hLn; dsimp only [vs']
      rw [List.getElem?_set_self hnlvl_fd, Option.getD_some]; exact hlit_lt
    · dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hLn)]
      exact hinv.frame_dec_ok L h1 (by omega)

/-- Trail-prefix extension relation between `(h1, vs1)` and `(h2, vs2)` across BCP. -/
@[expose] public def LuckyTrailExt (h1 h2 : FullHdr) (vs1 vs2 : ArrVals) : Prop :=
  h1.trail_end.toNat ≤ h2.trail_end.toNat ∧
  (∀ i < h1.trail_end.toNat, vs2.trail[i]? = vs1.trail[i]?) ∧
  (∀ i < h1.trail_end.toNat,
    vs2.level[(vs1.trail[i]?.getD 0#32).toNat / 2]? =
      vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?)

public theorem scan_backtrack_unassigned {v cl0 te0 : Nat} {lit : BitVec 32}
    {h_asn h_prop : FullHdr} {vs_asn vs_prop vs_bt : ArrVals}
    (hlit_v : lit.toNat / 2 = v) (hte_lt : te0 < h_asn.trail_end.toNat)
    (htrl : vs_asn.trail[te0]? = some lit)
    (hlvl_v : vs_asn.level[v]?.getD 0#32 = BitVec.ofNat 32 (cl0 + 1))
    (hcl_lt : cl0 + 1 < 2 ^ 32) (htr : LuckyTrailExt h_asn h_prop vs_asn vs_prop)
    (h2v_lt : 2 * v < 2 * h_prop.cur_vars.toNat)
    (hbt_vals : ∀ l < 2 * h_prop.cur_vars.toNat, vs_bt.values[l]?.getD 0#8 =
      if (vs_prop.level[l / 2]?.getD 0#32).toNat ≤ cl0 then
        vs_prop.values[l]?.getD 0#8 else 0#8) :
    vs_bt.values[2 * v]?.getD 0#8 = 0#8 := by
  have := hbt_vals (2 * v) h2v_lt
  have := htr.2.2 te0 hte_lt
  grind

/-! ## 3. Base Lengths & Relaxed Scan Postcondition (for Legacy Stage-2a Shell) -/

/-- `LuckyLengthsOk` without `extend_len_le` (needed when `r = 20#64` returns through legacy
`Proof.Lucky.Spec.luckyScanSpec` inside `kissat_lucky`). -/
public structure LuckyBaseLengthsOk (h : FullHdr) (vs : ArrVals) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mv_le_max : h.d.mv.toNat ≤ h.max_vars.toNat
  bva_cap_eq : h.bva_cap.toNat = h.max_vars.toNat - h.d.mv.toNat
  values_len : vs.values.length = 2 * h.max_vars.toNat
  lit_mark_len : vs.lit_mark.length = 2 * h.max_vars.toNat
  mark_len : vs.mark.length = h.max_vars.toNat
  flags_len : vs.flags.length = h.max_vars.toNat
  level_len : vs.level.length = h.max_vars.toNat
  reason_len : vs.reason.length = h.max_vars.toNat
  trail_len : vs.trail.length = h.max_vars.toNat
  trail_pos_len : vs.trail_pos.length = h.max_vars.toNat
  tmp_lits_len : vs.tmp_lits.length = h.max_vars.toNat
  min_clr_len_arr : vs.min_clr.length = h.max_vars.toNat
  frame_trail_len : vs.frame_trail.length = h.max_vars.toNat + 1
  frame_dec_len : vs.frame_dec.length = h.max_vars.toNat + 1
  watch_vec_len : vs.watch_vec.length = 4 * h.max_vars.toNat
  repr_len : vs.repr.length = 2 * h.max_vars.toNat
  arena_len_arr : vs.arena.length = h.arena_cap.toNat
  watch_stk_len : vs.watch_stk.length = h.wcap.toNat
  phases_len : vs.phases.length = h.max_vars.toNat
  phases_target_len : vs.phases_target.length = h.max_vars.toNat
  phases_best_len : vs.phases_best.length = h.max_vars.toNat
  walk_best_len : vs.walk_best.length = h.max_vars.toNat
  heap_len_arr : vs.heap.length = h.max_vars.toNat
  pos_len : vs.pos.length = h.max_vars.toNat
  shrink_stk_len : vs.shrink_stk.length = h.max_vars.toNat
  q_prev_len : vs.q_prev.length = h.max_vars.toNat
  q_next_len : vs.q_next.length = h.max_vars.toNat
  q_stamp_len : vs.q_stamp.length = h.max_vars.toNat
  wsort_len : vs.wsort.length = 2 * h.max_vars.toNat
  work_stk1_len : vs.work_stk1.length = 2 * h.max_vars.toNat
  work_stk2_len : vs.work_stk2.length = 2 * h.max_vars.toNat
  tarjan_mark_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat
  tarjan_reach_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat
  score_len : vs.score.length = h.max_vars.toNat
  glue_used_len : vs.glue_used.length = 64
  last_learned_len : vs.last_learned.length = 16
  delayed_len_arr : vs.delayed.length = 3 * h.delayed_cap.toNat
  red_refs_len : vs.red_refs.length = h.red_cap.toNat
  extend_stk_len : vs.extend_stk.length = h.extend_cap.toNat
  scratch_buf_len : vs.scratch_buf.length = h.scratch_cap.toNat

public theorem luckyLengthsOk_toBase {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) : LuckyBaseLengthsOk h vs :=
  { max_vars_lt := hl.max_vars_lt, arena_cap_lt := hl.arena_cap_lt, wcap_lt := hl.wcap_lt
    delayed_cap_lt := hl.delayed_cap_lt, scratch_cap_lt := hl.scratch_cap_lt
    red_cap_lt := hl.red_cap_lt, extend_cap_lt := hl.extend_cap_lt
    cur_vars_le := hl.cur_vars_le, arena_len_le := hl.arena_len_le, wlen_le := hl.wlen_le
    trail_end_le := hl.trail_end_le, propagated_le := hl.propagated_le
    tmp_len_le := hl.tmp_len_le, min_clr_len_le := hl.min_clr_len_le
    mv_le_max := hl.mv_le_max, bva_cap_eq := hl.bva_cap_eq
    values_len := hl.values_len, lit_mark_len := hl.lit_mark_len, mark_len := hl.mark_len
    flags_len := hl.flags_len, level_len := hl.level_len, reason_len := hl.reason_len
    trail_len := hl.trail_len, trail_pos_len := hl.trail_pos_len, tmp_lits_len := hl.tmp_lits_len
    min_clr_len_arr := hl.min_clr_len_arr, frame_trail_len := hl.frame_trail_len
    frame_dec_len := hl.frame_dec_len, watch_vec_len := hl.watch_vec_len, repr_len := hl.repr_len
    arena_len_arr := hl.arena_len_arr, watch_stk_len := hl.watch_stk_len
    phases_len := hl.phases_len, phases_target_len := hl.phases_target_len
    phases_best_len := hl.phases_best_len, walk_best_len := hl.walk_best_len
    heap_len_arr := hl.heap_len_arr, pos_len := hl.pos_len, shrink_stk_len := hl.shrink_stk_len
    q_prev_len := hl.q_prev_len, q_next_len := hl.q_next_len, q_stamp_len := hl.q_stamp_len
    wsort_len := hl.wsort_len, work_stk1_len := hl.work_stk1_len, work_stk2_len := hl.work_stk2_len
    tarjan_mark_len := hl.tarjan_mark_len, tarjan_reach_len := hl.tarjan_reach_len
    score_len := hl.score_len, glue_used_len := hl.glue_used_len
    last_learned_len := hl.last_learned_len
    delayed_len_arr := hl.delayed_len_arr, red_refs_len := hl.red_refs_len
    extend_stk_len := hl.extend_stk_len, scratch_buf_len := hl.scratch_buf_len }

public theorem LuckyBaseLengthsOk.toLucky {h : FullHdr} {vs : ArrVals}
    (hb : LuckyBaseLengthsOk h vs) (hext : h.extend_len.toNat ≤ h.extend_cap.toNat) :
    LuckyLengthsOk h vs :=
  ⟨⟨⟨⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.delayed_cap_lt, hb.scratch_cap_lt,
      hb.cur_vars_le, hb.arena_len_le, hb.wlen_le, hb.trail_end_le, hb.propagated_le,
      hb.values_len, hb.flags_len, hb.level_len, hb.reason_len, hb.trail_len, hb.trail_pos_len,
      hb.frame_trail_len, hb.watch_vec_len, hb.arena_len_arr, hb.watch_stk_len, hb.phases_len,
      hb.phases_target_len, hb.phases_best_len, hb.heap_len_arr, hb.pos_len, hb.q_prev_len,
      hb.q_next_len, hb.q_stamp_len, hb.wsort_len, hb.score_len, hb.glue_used_len,
      hb.last_learned_len, hb.delayed_len_arr, hb.scratch_buf_len⟩,
     hb.red_cap_lt, hb.extend_cap_lt, hext, hb.mv_le_max, hb.bva_cap_eq,
     hb.frame_dec_len, hb.walk_best_len, hb.work_stk1_len, hb.work_stk2_len, hb.red_refs_len,
     hb.extend_stk_len⟩,
    hb.tmp_len_le, hb.lit_mark_len, hb.tmp_lits_len⟩,
   hb.min_clr_len_le, hb.mark_len, hb.min_clr_len_arr, hb.repr_len, hb.shrink_stk_len,
   hb.tarjan_mark_len, hb.tarjan_reach_len⟩

public theorem LuckyBaseLengthsOk.set_probing {h : FullHdr} {vs : ArrVals}
    (hb : LuckyBaseLengthsOk h vs) (v : BitVec 64) :
    LuckyBaseLengthsOk (h.set_probing v) vs :=
  { hb with max_vars_lt := hb.max_vars_lt }

/-- Parameterized scan postcondition: `strong = true` matches `Spec.Lucky.LuckyScanPost` exactly;
`strong = false` matches legacy `Proof.Lucky.Spec.luckyScanSpec`. -/
public structure LuckyScanRes (strong : Bool) (F0 : CNF Nat) (hp : BitVec 64)
    (h h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (r : BitVec 64) : Prop where
  cfg_eq : h.CfgEq h'
  m6 : M6Geom hp ext'
  base_lengths : LuckyBaseLengthsOk h' vs'
  ret_cases : r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64
  fuel_le : h'.fuel.toNat ≤ h.fuel.toNat
  unsat_of_20 : r = 20#64 → F0.Unsat
  on_02 : r = 0#64 ∨ r = 2#64 → LuckySparseInv F0 hp h' ext' vs' ∧ h'.cur_level = 0#64
  on_10 : r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat
  strong_extra : strong = true →
    h'.cur_vars = h.cur_vars ∧ h'.extend_len.toNat ≤ h'.extend_cap.toNat

public theorem LuckyScanRes.ofScanPost {strong : Bool} {F0 : CNF Nat} {hp : BitVec 64}
    {h h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals} {r : BitVec 64}
    (hpst : LuckyScanPost F0 hp h h' ext' vs' r) :
    LuckyScanRes strong F0 hp h h' ext' vs' r :=
  { cfg_eq := hpst.cfg_eq, m6 := hpst.m6, base_lengths := luckyLengthsOk_toBase hpst.lengths
    ret_cases := hpst.ret_cases, fuel_le := hpst.fuel_le, unsat_of_20 := hpst.unsat_of_20
    on_02 := hpst.on_02, on_10 := fun _ => hpst.lengths.extend_len_le
    strong_extra := fun _ => ⟨hpst.cur_vars_eq, hpst.lengths.extend_len_le⟩ }

public theorem LuckyScanRes.toLuckyPost {F0 : CNF Nat} {hp : BitVec 64}
    {h h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals} {r : BitVec 64}
    (hr : LuckyScanRes true F0 hp h h' ext' vs' r) (hpr : h'.probing = 0#64) :
    LuckyPost F0 hp h h' ext' vs' r :=
  let ⟨hcv, hext⟩ := hr.strong_extra rfl
  { cfg_eq := hr.cfg_eq, m6 := hr.m6, lengths := hr.base_lengths.toLucky hext
    ret_cases := hr.ret_cases, cur_vars_eq := hcv, fuel_le := hr.fuel_le
    unsat_of_20 := hr.unsat_of_20, on_02 := hr.on_02, probing_zero := hpr }

/-! ## 4. `ArrSet` Carving & Merging Helpers for `LuckyMem` -/

@[expose] public def luckyScanFocusTags : List ArrayFieldTag :=
  [.values, .flags, .frame_trail, .frame_dec, .tarjan_reach]

@[expose] public def luckyScanRestTags : List ArrayFieldTag :=
  luckyArrays.filter (· ∉ luckyScanFocusTags)

@[expose] public def luckyTopFocusTags : List ArrayFieldTag :=
  [.values, .flags, .frame_trail, .frame_dec]

@[expose] public def luckyTopRestTags : List ArrayFieldTag :=
  luckyArrays.filter (· ∉ luckyTopFocusTags)

@[expose] public def luckyOrderTags : List ArrayFieldTag :=
  [.tarjan_reach, .tarjan_mark, .extend_stk]

@[expose] public def luckyOrderRestTags : List ArrayFieldTag :=
  luckyArrays.filter (· ∉ luckyOrderTags)

@[expose] public def luckyPolarTags : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk]

@[expose] public def luckyPolarRestTags : List ArrayFieldTag :=
  luckyArrays.filter (· ∉ luckyPolarTags)

private theorem sep_swap_23 (A B C D : Mem 64 → Prop) :
    ((A ⋆ B) ⋆ (C ⋆ D)) = ((A ⋆ C) ⋆ (B ⋆ D)) := by
  rw [sep_assoc A B, ← sep_assoc B C, sep_comm B C, sep_assoc C B, ← sep_assoc A C]

public theorem luckyMem_carve_scan (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.frame_dec vs.frame_dec ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        ArrSet h luckyScanRestTags vs) := by
  have hcarve := ArrSet.carve (h := h) (as := luckyArrays) (vs := vs) luckyScanFocusTags
    (by decide) luckyArrays_nodup (by decide)
  dsimp only [LuckyMem]
  rw [hcarve]
  simp only [luckyScanFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    luckyScanRestTags, sep_assoc]

public theorem luckyMem_carve_top (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.frame_trail vs.frame_trail ⋆
        array (t := i32) h.frame_dec vs.frame_dec ⋆
        ArrSet h luckyTopRestTags vs) := by
  have hcarve := ArrSet.carve (h := h) (as := luckyArrays) (vs := vs) luckyTopFocusTags
    (by decide) luckyArrays_nodup (by decide)
  dsimp only [LuckyMem]
  rw [hcarve]
  simp only [luckyTopFocusTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
    luckyTopRestTags, sep_assoc]

public theorem luckyMem_carve_order (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (LuckyOrderMem hp h vs.tarjan_reach vs.tarjan_mark vs.extend_stk ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h luckyOrderRestTags vs)) := by
  have hcarve := ArrSet.carve (h := h) (as := luckyArrays) (vs := vs) luckyOrderTags
    (by decide) luckyArrays_nodup (by decide)
  dsimp only [LuckyMem, LuckyOrderMem]
  rw [hcarve]
  simp only [luckyOrderTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, luckyOrderRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

public theorem luckyMem_carve_polar (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (LuckyPolarMem hp h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h luckyPolarRestTags vs)) := by
  have hcarve := ArrSet.carve (h := h) (as := luckyArrays) (vs := vs) luckyPolarTags
    (by decide) luckyArrays_nodup (by decide)
  dsimp only [LuckyMem, LuckyPolarMem]
  rw [hcarve]
  simp only [luckyPolarTags, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, luckyPolarRestTags]
  rw [sep_swap_23 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)]
  simp only [sep_assoc]

public theorem luckyMem_carve_analyze (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (AnalyzeMem hp h ext vs ⋆ ArrSet h [.tarjan_mark, .tarjan_reach] vs) := by
  have heq : luckyArrays = analyzeArrays ++ [.tarjan_mark, .tarjan_reach] := by decide
  dsimp only [LuckyMem, AnalyzeMem]
  rw [heq, ArrSet.append]
  simp only [sep_assoc]

/-! ## 5. Frame-Parameterized Callee Contracts (`F : BitVec 64 → FullHdr → Mem 64 → Prop`) -/

@[expose] public def luckyEmpFrame : BitVec 64 → FullHdr → Mem 64 → Prop :=
  fun _ _ => emp

@[expose] public def luckyOrderCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (n : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        h'.cur_vars = h.cur_vars →
        h'.fuel = h.fuel →
        h'.cur_level = h.cur_level →
        n.toNat ≤ h.cur_vars.toNat →
        LuckySparseInv F0 hp h' ext vs' →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
        Q (n, ()) m'

@[expose] public def luckyPolarCallSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def luckyScanCallSpecWith (strong : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool, .bool] [i64] :=
  fun (hp, _pos_mode, _fwd, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      h.cur_level = 0#64 ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyScanRes strong F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def luckyCallSpecWith (strong : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
      (R : Mem 64 → Prop),
      LuckySparseInv F0 hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        LuckyScanRes strong F0 hp h h' ext' vs' r →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        h'.probing = 0#64 →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def luckyAssignSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧
      LuckyLengthsOk h vs ∧
      h.cur_level.toNat < 2 ^ 32 ∧
      h.cur_level ≠ 0#64 ∧
      lit.toNat / 2 < h.cur_vars.toNat ∧
      h.trail_end.toNat < h.max_vars.toNat ∧
      vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (flags' : List (BitVec 32)) (phases' : List (BitVec 8)) (unass' : BitVec 64)
        (m' : Mem 64),
        flags'.length = h.max_vars.toNat →
        phases'.length = h.max_vars.toNat →
        let v := lit.toNat / 2
        let h' : FullHdr :=
          { h with trail_end := h.trail_end + 1#64, unassigned := unass' }
        let vs' : ArrVals :=
          { vs with
            values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags'
            level := vs.level.set v (h.cur_level.setWidth 32)
            reason := vs.reason.set v rsn
            trail := vs.trail.set h.trail_end.toNat lit
            trail_pos := vs.trail_pos.set v (h.trail_end.setWidth 32)
            phases := phases' }
        (LuckyMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

@[expose] public def luckyBacktrackSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, i64] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LuckyOtfsInvW F0 F_cur hp h ext vs ∧
      target_lvl.toNat ≤ h.cur_level.toNat ∧
      (target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat < h.max_vars.toNat) ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        h'.cur_vars = h.cur_vars →
        h'.fuel = h.fuel →
        h'.probing = h.probing →
        h'.cur_level = target_lvl →
        LuckyLengthsOk h' vs' →
        (∀ l < 2 * h.cur_vars.toNat, vs'.values[l]?.getD 0#8 =
          if (vs.level[l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat then
            vs.values[l]?.getD 0#8 else 0#8) →
        (LuckySparseInvW F0 F_cur hp h ext vs → LuckySparseInvW F0 F_cur hp h' ext vs') →
        (target_lvl.toNat < h.cur_level.toNat → LuckySparseInvW F0 F_cur hp h' ext vs') →
        (target_lvl = 0#64 → LuckySparseInvW F0 F_cur hp h' ext vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

@[expose] public def luckyPropagateSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LuckySparseInvW F0 F_cur hp h ext vs ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        h'.cur_vars = h.cur_vars →
        h'.cur_level = h.cur_level →
        h'.probing = h.probing →
        h'.fuel.toNat ≤ h.fuel.toNat →
        LuckySparseInvW F0 F_cur hp h' ext' vs' →
        ((h.cur_level ≠ 0#64 ∨ h.probing ≠ 0#64) → LuckyTrailExt h h' vs vs') →
        (r = 1#64 → h'.oom = 0#64 ∧ LearnConflictOkW F_cur h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def luckyAnalyzeSpecWith
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      LuckySparseInvW F0 F_cur hp h ext vs ∧
      h.oom = 0#64 ∧ LearnConflictOkW F_cur h vs ∧
      (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        h.CfgEq h' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
        h'.cur_vars = h.cur_vars →
        h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat ∧ LuckyOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 0#64 → LuckyOtfsInvW F0 F_cur hp h' ext' vs') →
        (r = 1#64 → LuckySparseInvW F0 F_cur hp h' ext' vs' ∧
          h'.cur_level.toNat < h.cur_level.toNat) →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
        Q (r, ()) m'

public abbrev luckyAssignSpec : Spec [i64, i32, i32] [] :=
  luckyAssignSpecWith luckyEmpFrame

public abbrev luckyBacktrackSpec : Spec [i64, i64] [] :=
  luckyBacktrackSpecWith luckyEmpFrame

public abbrev luckyPropagateSpec : Spec [i64] [i64] :=
  luckyPropagateSpecWith luckyEmpFrame

public theorem luckyAssignSpec_xfree : Spec.XFree luckyAssignSpec := by xfree
public theorem luckyBacktrackSpec_xfree : Spec.XFree luckyBacktrackSpec := by xfree
public theorem luckyPropagateSpec_xfree : Spec.XFree luckyPropagateSpec := by xfree

/-! ## 6. Refinement Bridges from Pure `Spec.Lucky` / `Spec.Analyze` to `*With F` -/

private theorem learnClauseLengthsOk_upd_tarjan {h : FullHdr} {vs : ArrVals}
    (hl : LearnClauseLengthsOk h vs) (ord' tmk' : List (BitVec 32)) :
    LearnClauseLengthsOk h { vs with tarjan_reach := ord', tarjan_mark := tmk' } :=
  ⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
     hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
     hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
     hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
     hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_prev_len,
     hl.q_next_len, hl.q_stamp_len, hl.wsort_len, hl.score_len, hl.glue_used_len,
     hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
    hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
    hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len, hl.red_refs_len,
    hl.extend_stk_len⟩,
   hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩

private theorem reduceSparseCoreInvW_upd_tarjan {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (ord' tmk' : List (BitVec 32)) :
    ReduceSparseCoreInvW F0 F_cur h { vs with tarjan_reach := ord', tarjan_mark := tmk' } :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches,
   hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
   hc.vals_neg_iff, hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest,
   hc.levels_inhabited, hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none,
   hc.frame_trail_lt, hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv,
   hc.reason_lit_mem⟩

private theorem learnOtfsCoreInvW_upd_tarjan {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : LearnOtfsCoreInvW F0 F_cur h vs)
    (ord' tmk' : List (BitVec 32)) :
    LearnOtfsCoreInvW F0 F_cur h { vs with tarjan_reach := ord', tarjan_mark := tmk' } :=
  ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero, hc.arena, hc.arena_nodup, hc.watches,
   hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain, hc.vals_neg_iff,
   hc.trail_vals_true, hc.vals_pos_on_trail, hc.vals_lvl_le, hc.dec_earliest, hc.levels_inhabited,
   hc.vals_level0_sound, hc.trail_pos_inv, hc.vals_level0_rsn_none, hc.frame_trail_lt,
   hc.frame_trail_mono, hc.frame_trail_before_lt, hc.reason_inv_below, hc.reason_lit_mem_below⟩

public theorem luckyOrderCallSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (luckyOrderCallSpecWith F).Le luckyOrderSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ⟨F_cur, hinv⟩, hm, hQ⟩
  rw [luckyMem_carve_order] at hm
  refine ⟨h, vs.tarjan_reach, vs.tarjan_mark, vs.extend_stk,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h luckyOrderRestTags vs) ⋆ F hp h ⋆ R,
    hinv.lengths.toLuckyOrderOk, by simpa only [sep_assoc] using hm, ?_⟩
  intro n ord' tmk' m' hord' htmk' hn_le hm'
  let vs' : ArrVals := { vs with tarjan_reach := ord', tarjan_mark := tmk' }
  have hl' : LuckyLengthsOk h vs' :=
    ⟨learnClauseLengthsOk_upd_tarjan hinv.lengths.toLearnClauseLengthsOk ord' tmk',
     hinv.lengths.min_clr_len_le, hinv.lengths.mark_len, hinv.lengths.min_clr_len_arr,
     hinv.lengths.repr_len, hinv.lengths.shrink_stk_len,
     htmk'.trans hinv.lengths.tarjan_mark_len, hord'.trans hinv.lengths.tarjan_reach_len⟩
  have hinv' : LuckySparseInv F0 hp h ext vs' :=
    ⟨F_cur, ⟨hinv.m6, hl', reduceSparseCoreInvW_upd_tarjan hinv.core ord' tmk',
      hinv.first_red_ok, hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩⟩
  have hrest : ArrSet h luckyOrderRestTags vs' = ArrSet h luckyOrderRestTags vs :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  refine hQ n h vs' m' rfl rfl rfl rfl hn_le hinv' rfl ?_
  rw [luckyMem_carve_order, hrest]
  simpa only [vs', sep_assoc] using hm'

public theorem luckyPolarCallSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop} :
    (luckyPolarCallSpecWith F).Le luckyPolarSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ⟨_, hinv⟩, hm, hQ⟩
  have hm0 := hm
  rw [luckyMem_carve_polar] at hm
  exact ⟨h, vs.values, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h luckyPolarRestTags vs) ⋆ F hp h ⋆ R,
    hinv.lengths.toLuckyPolarOk, by simpa only [sep_assoc] using hm, fun r hr => hQ r m hr hm0⟩

public theorem luckyScanCallSpecWith_of_spec :
    (luckyScanCallSpecWith true luckyEmpFrame).Le luckyScanSpec := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hinv, hcl0, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hinv, hcl0, by simpa only [luckyEmpFrame, sep_emp] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hgu23 hm'
  exact hQ r h' ext' vs' m' (LuckyScanRes.ofScanPost hpst) hgu23
    (by simpa only [luckyEmpFrame, sep_emp] using hm')

public theorem luckyScanSpec_le_luckyScanCallSpecWith :
    luckyScanSpec.Le (luckyScanCallSpecWith true luckyEmpFrame) := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hinv, hcl0, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hinv, hcl0, by simpa only [luckyEmpFrame, sep_emp] using hm, ?_⟩
  intro r h' ext' vs' m' hres hgu23 hm'
  obtain ⟨hcv, hext⟩ := hres.strong_extra rfl
  exact hQ r h' ext' vs' m'
    ⟨hres.cfg_eq, hres.m6, hres.base_lengths.toLucky hext, hres.ret_cases, hcv, hres.fuel_le,
      hres.unsat_of_20, hres.on_02⟩
    hgu23 (by simpa only [luckyEmpFrame, sep_emp] using hm')

public theorem luckySpec_le_luckyCallSpecWith :
    luckySpec.Le (luckyCallSpecWith true luckyEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hinv, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hinv, by simpa only [luckyEmpFrame, sep_emp] using hm, ?_⟩
  intro r h' ext' vs' m' hres hgu23 hpr hm'
  exact hQ r h' ext' vs' m' (hres.toLuckyPost hpr) hgu23
    (by simpa only [luckyEmpFrame, sep_emp] using hm')

public theorem luckyAnalyzeSpecWith_of_spec {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h') :
    (luckyAnalyzeSpecWith F).Le Spec.Analyze.analyzeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, hoom, hcf, hm, hQ⟩
  rw [luckyMem_carve_analyze] at hm
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h [.tarjan_mark, .tarjan_reach] vs ⋆ F hp h ⋆ R,
    ⟨hoom, luckySparseInvW_toAnalyze hinv, hcf⟩, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let vs'' : ArrVals := { vs' with tarjan_reach := vs.tarjan_reach, tarjan_mark := vs.tarjan_mark }
  have hmv_eq : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have htm' : vs''.tarjan_mark.length = 2 * h'.max_vars.toNat := by
    change vs.tarjan_mark.length = _; rw [hmv_eq]; exact hinv.lengths.tarjan_mark_len
  have htr' : vs''.tarjan_reach.length = 2 * h'.max_vars.toNat := by
    change vs.tarjan_reach.length = _; rw [hmv_eq]; exact hinv.lengths.tarjan_reach_len
  have hana_eq : ArrSet h' analyzeArrays vs'' = ArrSet h' analyzeArrays vs' :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  have htail_eq :
      ArrSet h' [.tarjan_mark, .tarjan_reach] vs'' = ArrSet h [.tarjan_mark, .tarjan_reach] vs := by
    rw [ArrSet.congr_hdr hpst.cfg_eq.symm]
    exact ArrSet.congr_vals fun a ha => by
      cases a <;> first | rfl | exact absurd ha (by decide)
  have hm'' : (LuckyMem hp h' ext' vs'' ⋆ F hp h' ⋆ R) m' := by
    rw [luckyMem_carve_analyze, ← hF hp h h' hpst.cfg_eq hpst.cur_vars_eq]
    dsimp only [AnalyzeMem] at hm' ⊢
    rw [hana_eq, htail_eq]
    simpa only [sep_assoc] using hm'
  have mkOtfs : ∀ (ho : AnalyzeOtfsInvW F0 F_cur hp h' ext' vs'),
      LuckyOtfsInvW F0 F_cur hp h' ext' vs'' := fun ho =>
    ⟨ho.m6,
     ⟨learnClauseLengthsOk_upd_tarjan ho.lengths.toLearnClauseLengthsOk vs.tarjan_reach
        vs.tarjan_mark, ho.lengths.min_clr_len_le, ho.lengths.mark_len,
      ho.lengths.min_clr_len_arr, ho.lengths.repr_len, ho.lengths.shrink_stk_len, htm', htr'⟩,
     learnOtfsCoreInvW_upd_tarjan ho.core vs.tarjan_reach vs.tarjan_mark,
     ho.last_learned, ho.first_red_ok, ho.frame_dec_ok, ho.mrk_zero, ho.lit_mark_zero⟩
  have mkSparse : ∀ (hs : AnalyzeSparseInvW F0 F_cur hp h' ext' vs'),
      LuckySparseInvW F0 F_cur hp h' ext' vs'' := fun hs =>
    ⟨hs.m6,
     ⟨learnClauseLengthsOk_upd_tarjan hs.lengths.toLearnClauseLengthsOk vs.tarjan_reach
        vs.tarjan_mark, hs.lengths.min_clr_len_le, hs.lengths.mark_len,
      hs.lengths.min_clr_len_arr, hs.lengths.repr_len, hs.lengths.shrink_stk_len, htm', htr'⟩,
     reduceSparseCoreInvW_upd_tarjan hs.core vs.tarjan_reach vs.tarjan_mark,
     hs.first_red_ok, hs.frame_dec_ok, hs.mrk_zero, hs.lit_mark_zero⟩
  exact hQ r h' ext' vs'' m' hpst.cfg_eq hpst.ret_cases hpst.cur_vars_eq hpst.fuel_le
    (fun h20 => let ⟨hu, ho, _, _⟩ := hpst.on_20 h20; ⟨hu, mkOtfs ho⟩)
    (fun h0 => mkOtfs (hpst.on_0 h0))
    (fun h1 => let ⟨hs, hcl⟩ := hpst.on_1 h1; ⟨mkSparse hs, hcl⟩)
    hpst.glue_used23_eq hm''

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
