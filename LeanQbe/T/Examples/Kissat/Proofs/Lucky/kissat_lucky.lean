/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_polar
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_scan
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_lucky` (`Proofs.Lucky.kissat_lucky`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Src.Lucky

private theorem luckyLengthsOk_set_probing {h : FullHdr} {vs : ArrVals}
    (hl : LuckyLengthsOk h vs) (v : BitVec 64) : LuckyLengthsOk (h.set_probing v) vs :=
  ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
      hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
      hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len, hl.trail_pos_len,
      hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr, hl.watch_stk_len, hl.phases_len,
      hl.phases_target_len, hl.phases_best_len, hl.heap_len_arr, hl.pos_len, hl.q_stamp_len,
      hl.wsort_len, hl.score_len, hl.last_learned_len, hl.delayed_len_arr, hl.scratch_buf_len⟩,
     hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
     hl.frame_dec_len, hl.walk_best_len, hl.q_prev_len, hl.q_next_len, hl.work_stk1_len,
     hl.work_stk2_len, hl.red_refs_len, hl.extend_stk_len⟩,
    hl.tmp_len_le, hl.lit_mark_len, hl.tmp_lits_len⟩,
   hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len,
   hl.tarjan_mark_len, hl.tarjan_reach_len⟩

private theorem luckySparseInvW_set_probing {F0 : CNF Nat} {F_cur : List (List Nat)}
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
  exact ⟨hinv.m6, luckyLengthsOk_set_probing hinv.lengths v,
    ⟨hc.ext_sound, hc.inconsistent_sound, hc.dense_zero,
     ⟨hc.arena.len_ok, hc.arena.refs_wf, hc.arena.shrk_term, hc.arena.lits_lt, hc.arena.entails⟩,
     hc.arena_nodup,
     ⟨hc.watches.bounds, hc.watches.pos_off, hc.watches.disjoint, hc.watches.no_sentinel,
      fun l hl => hslice (hc.watches.slices l hl), hc.watches.srch_ok, hc.watches.large_pairs_ok⟩,
     hc.last_learned, hc.cur_level_le, hc.trail_lits_lt, hc.trail_vars_nodup, hc.vals_domain,
     hc.vals_true_iff, hc.vals_false_iff, hc.lvl_le, hc.dec_earliest, hc.levels_inhabited,
     hc.level0_sound, hc.trail_pos_inv, hc.level0_rsn_none, hc.frame_trail_lt, hc.frame_trail_mono,
     hc.frame_trail_before_lt, hc.reason_inv, hc.reason_lit_mem⟩,
    hinv.frame_dec_ok, hinv.mark_zero, hinv.lit_mark_zero⟩

private theorem luckySparseInv_set_probing {F0 : CNF Nat} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hinv : LuckySparseInv F0 hp h ext vs) (v : BitVec 64) :
    LuckySparseInv F0 hp (h.set_probing v) ext vs :=
  let ⟨F_cur, hw⟩ := hinv
  ⟨F_cur, luckySparseInvW_set_probing hw v⟩

private theorem luckyBaseLengthsOk_set_inconsistent {h : FullHdr} {vs : ArrVals}
    (hb : LuckyBaseLengthsOk h vs) (v : BitVec 64) :
    LuckyBaseLengthsOk (h.set_inconsistent v) vs :=
  { hb with max_vars_lt := hb.max_vars_lt }

private theorem luckyScanRes_trans_entry {strong : Bool} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h_a h_b : FullHdr} {ext_b : List (BitVec 64)} {vs_b : ArrVals} {r : BitVec 64}
    (hcfg : h0.CfgEq h_a) (hcv : h_a.cur_vars = h0.cur_vars)
    (hfl : h_a.fuel.toNat ≤ h0.fuel.toNat)
    (hb : LuckyScanRes strong F0 hp h_a h_b ext_b vs_b r) :
    LuckyScanRes strong F0 hp h0 h_b ext_b vs_b r :=
  { cfg_eq := FullHdr.CfgEq.trans hcfg hb.cfg_eq
    m6 := hb.m6
    base_lengths := hb.base_lengths
    ret_cases := hb.ret_cases
    fuel_le := Nat.le_trans hb.fuel_le hfl
    unsat_of_20 := hb.unsat_of_20
    on_02 := hb.on_02
    on_10 := hb.on_10
    strong_extra := fun hs =>
      let ⟨hcv_b, hext_b⟩ := hb.strong_extra hs
      ⟨hcv_b.trans hcv, hext_b⟩ }

private theorem luckyScanRes_chain {strong : Bool} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h_a h_b : FullHdr} {ext_a ext_b : List (BitVec 64)} {vs_a vs_b : ArrVals}
    {r_a r_b : BitVec 64}
    (ha : LuckyScanRes strong F0 hp h0 h_a ext_a vs_a r_a)
    (hb : LuckyScanRes strong F0 hp h_a h_b ext_b vs_b r_b) :
    LuckyScanRes strong F0 hp h0 h_b ext_b vs_b r_b :=
  { cfg_eq := FullHdr.CfgEq.trans ha.cfg_eq hb.cfg_eq
    m6 := hb.m6
    base_lengths := hb.base_lengths
    ret_cases := hb.ret_cases
    fuel_le := Nat.le_trans hb.fuel_le ha.fuel_le
    unsat_of_20 := hb.unsat_of_20
    on_02 := hb.on_02
    on_10 := hb.on_10
    strong_extra := fun hs =>
      let ⟨hcv_a, _⟩ := ha.strong_extra hs
      let ⟨hcv_b, hext_b⟩ := hb.strong_extra hs
      ⟨hcv_b.trans hcv_a, hext_b⟩ }

private theorem luckyScanRes_set_probing {strong : Bool} {F0 : CNF Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {r : BitVec 64}
    (hr : LuckyScanRes strong F0 hp h0 h ext vs r) (v : BitVec 64) :
    LuckyScanRes strong F0 hp h0 (h.set_probing v) ext vs r :=
  { cfg_eq := hr.cfg_eq
    m6 := hr.m6
    base_lengths := hr.base_lengths.set_probing v
    ret_cases := hr.ret_cases
    fuel_le := hr.fuel_le
    unsat_of_20 := hr.unsat_of_20
    on_02 := fun h02 =>
      let ⟨hi, hcl⟩ := hr.on_02 h02
      ⟨luckySparseInv_set_probing hi v, hcl⟩
    on_10 := hr.on_10
    strong_extra := hr.strong_extra }

private theorem luckyMem_carve_top_cfg {hp : BitVec 64} {h0 h : FullHdr}
    (hcfg : h0.CfgEq h) (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
        array (t := i32) h0.frame_trail vs.frame_trail ⋆
        array (t := i32) h0.frame_dec vs.frame_dec ⋆
        ArrSet h luckyTopRestTags vs) := by
  have hv : h.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hfl : h.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hft : h.frame_trail = h0.frame_trail := congrArg FullHdrCfg.frame_trail hcfg
  have hfd : h.frame_dec = h0.frame_dec := congrArg FullHdrCfg.frame_dec hcfg
  rw [luckyMem_carve_top, hv, hfl, hft, hfd]

private theorem arrSet_topRest_upd_frames (h : FullHdr) (vs : ArrVals)
    (ft fd : List (BitVec 32)) :
    ArrSet h luckyTopRestTags { vs with frame_trail := ft, frame_dec := fd } =
      ArrSet h luckyTopRestTags vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private theorem top_frame_dec_mem {hp : BitVec 64} {h1 h_arr h_f : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {ft fd : List (BitVec 32)}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {nlvl : BitVec 64} {idx : Nat} {lit : BitVec 32}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hcfg : h1.CfgEq h_f)
    (hcfg_arr : h_arr.CfgEq h_f)
    (hcv_arr : h_f.cur_vars = h_arr.cur_vars)
    (hidx : idx = nlvl.toNat)
    (hm : (Eq ((h_f.set_cur_level nlvl).At hp) ⋆ (array64 (hp - 2304#64) ext ⋆
      (array (t := i8) h1.values vs.values ⋆ (array (t := i32) h1.flags vs.flags ⋆
        (array (t := i32) h1.frame_trail ft ⋆ (array (t := i32) h1.frame_dec fd ⋆
          (ArrSet h_arr luckyTopRestTags vs ⋆ (F hp h_arr ⋆ R)))))))) m)
    (hft : ft = vs.frame_trail.set idx (h_f.trail_end.setWidth 32))
    (hfd : fd = vs.frame_dec.set idx lit) :
    (LuckyMem hp (h_f.set_cur_level nlvl) ext
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h_f.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat lit } ⋆
      F hp (h_f.set_cur_level nlvl) ⋆ R) m := by
  subst hidx; subst hft; subst hfd
  have hcfg_a2 : h_arr.CfgEq (h_f.set_cur_level nlvl) := hcfg_arr
  rw [luckyMem_carve_top_cfg (h0 := h1) (h := h_f.set_cur_level nlvl) hcfg,
    arrSet_topRest_upd_frames, ← ArrSet.congr_hdr (h := h_arr) (h' := h_f.set_cur_level nlvl)
      hcfg_a2,
    ← hF hp h_arr (h_f.set_cur_level nlvl) hcfg_a2 hcv_arr]
  framecalc

private theorem top_bt0_probing0_ret_wp {Γ : Env} {strong : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {r : BitVec 64}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hr : r = 0#64 ∨ r = 2#64)
    (hcfg : h0.CfgEq h) (hcv : h.cur_vars = h0.cur_vars)
    (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hQ : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes strong F0 hp h0 h' ext' vs' r' → h'.probing = 0#64 →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.imm 0#64, ()) fun _ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 520#64, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p.1) (Expr.ret (Arg.imm r, ()))) m := by
  have hcl_le := hinv.core.cur_level_le
  have hte_le := hinv.lengths.trail_end_le
  have hcv_le := hinv.lengths.cur_vars_le
  refine wp_call_of_spec _ _ (hBt _ m _ X ?_)
  dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h, ext, vs, R, luckySparseInvW_toOtfs hinv, Nat.zero_le _,
    fun hpos => by omega, hm, ?_⟩
  intro h' vs' m' hcfg' hcv' hfl' _ hcl' hl' _ _ _ hsp0 hm'
  dsimp only [LuckyMem] at hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      let h'' := h'.set_probing 0#64
      refine hQ r h'' ext vs' _
        { cfg_eq := FullHdr.CfgEq.trans hcfg hcfg'
          m6 := hinv.m6
          base_lengths := (luckyLengthsOk_toBase hl').set_probing 0#64
          ret_cases := by rcases hr with rfl | rfl <;> simp
          fuel_le := by change h'.fuel.toNat ≤ _; rw [hfl']; exact hfl
          unsat_of_20 := fun h20 => by rcases hr with rfl | rfl <;> cases h20
          on_02 := fun _ => ⟨⟨F_cur, luckySparseInvW_set_probing (hsp0 rfl) 0#64⟩, hcl'⟩
          on_10 := fun _ => hl'.extend_len_le
          strong_extra := fun _ => ⟨hcv'.trans hcv, hl'.extend_len_le⟩ }
        rfl (by
          dsimp only [LuckyMem, h'']
          rw [← ArrSet.congr_hdr (h := h') (h' := h'.set_probing 0#64) rfl,
            ← hF hp h' (h'.set_probing 0#64) rfl rfl]
          framecalc)

private theorem top_decide_prop_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {lit : BitVec 32} {v : Nat} {k_prop : Tup Val [i64] → Expr Val Cont [i64]}
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hinv : LuckySparseInvW F0 F_cur hp h ext vs)
    (hv_lt : v < h.cur_vars.toNat) (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8)
    (hlit_v : lit.toNat / 2 = v)
    (hm :
      let nlvl : BitVec 64 := h.cur_level + 1#64
      let h_dec : FullHdr := h.set_cur_level nlvl
      let vs_dec : ArrVals :=
        { vs with
          frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
          frame_dec := vs.frame_dec.set nlvl.toNat lit }
      (LuckyMem hp h_dec ext vs_dec ⋆ F hp h_dec ⋆ R) m)
    (hK : ∀ (r : BitVec 64) (h_p : FullHdr) (ext_p : List (BitVec 64))
      (vs_p : ArrVals) (mp : Mem 64),
      h.CfgEq h_p →
      h_p.cur_vars = h.cur_vars →
      h_p.fuel.toNat ≤ h.fuel.toNat →
      LuckySparseInvW F0 F_cur hp h_p ext_p vs_p →
      (LuckyMem hp h_p ext_p vs_p ⋆ F hp h_p ⋆ R) mp →
      wp Γ Q X (k_prop (r, ())) mp) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_assign"
      (Arg.var hp, Arg.var lit, Arg.imm 4294967295#32, ()) fun _ =>
      Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
        (Arg.var hp, ()) k_prop) m := by
  have hmv := hinv.lengths.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hinv.lengths.cur_vars_le
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat :=
    reduceSparse_trail_end_lt_of_unassigned hinv.core hv_lt hval0
  have hcl_le := hinv.core.cur_level_le
  let nlvl : BitVec 64 := h.cur_level + 1#64
  have hnlvl_toNat : nlvl.toNat = h.cur_level.toNat + 1 := by dsimp only [nlvl]; bv_omega
  have hnlvl_ne0 : nlvl ≠ 0#64 := by
    intro heq
    have : nlvl.toNat = 0 := by rw [heq]; rfl
    omega
  let h_dec : FullHdr := h.set_cur_level nlvl
  let vs_dec : ArrVals :=
    { vs with
      frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
      frame_dec := vs.frame_dec.set nlvl.toNat lit }
  have hl_dec : LuckyLengthsOk h_dec vs_dec := by
    have hl0 := luckyLengthsOk_set_cur_level hinv.lengths nlvl
    exact
      ⟨⟨⟨⟨hl0.max_vars_lt, hl0.arena_cap_lt, hl0.wcap_lt, hl0.delayed_cap_lt, hl0.scratch_cap_lt,
          hl0.cur_vars_le, hl0.arena_len_le, hl0.wlen_le, hl0.trail_end_le, hl0.propagated_le,
          hl0.values_len, hl0.flags_len, hl0.level_len, hl0.reason_len, hl0.trail_len,
          hl0.trail_pos_len, by dsimp only [vs_dec, h_dec]; simp [hl0.frame_trail_len],
          hl0.watch_vec_len, hl0.arena_len_arr, hl0.watch_stk_len, hl0.phases_len,
          hl0.phases_target_len, hl0.phases_best_len, hl0.heap_len_arr, hl0.pos_len,
          hl0.q_stamp_len, hl0.wsort_len, hl0.score_len, hl0.last_learned_len,
          hl0.delayed_len_arr, hl0.scratch_buf_len⟩,
         hl0.red_cap_lt, hl0.extend_cap_lt, hl0.extend_len_le, hl0.mv_le_max, hl0.bva_cap_eq,
         by dsimp only [vs_dec, h_dec]; simp [hl0.frame_dec_len], hl0.walk_best_len,
         hl0.q_prev_len, hl0.q_next_len, hl0.work_stk1_len, hl0.work_stk2_len,
         hl0.red_refs_len, hl0.extend_stk_len⟩,
        hl0.tmp_len_le, hl0.lit_mark_len, hl0.tmp_lits_len⟩,
       hl0.min_clr_len_le, hl0.mark_len, hl0.min_clr_len_arr, hl0.repr_len, hl0.shrink_stk_len,
       hl0.tarjan_mark_len, hl0.tarjan_reach_len⟩
  have hval_lit : vs.values[lit.toNat]?.getD 0#8 = 0#8 :=
    reduceSparse_vals_other_zero hinv.core (by omega) hlit_v hval0
  refine wp_call_of_spec _ _ (hAssign _ m _ X ?_)
  dsimp only [luckyAssignSpecWith, vals, Arg.val]
  refine ⟨h_dec, ext, vs_dec, R, hinv.m6, hl_dec, by change nlvl.toNat < 2 ^ 32; omega,
    hnlvl_ne0, by rw [hlit_v]; exact hv_lt, by change h.trail_end.toNat < h.max_vars.toNat; omega,
    hval_lit, hm, ?_⟩
  intro flags' phases' unass' ma hfl_len hph_len hma
  let h_asn : FullHdr := { h_dec with trail_end := h_dec.trail_end + 1#64, unassigned := unass' }
  let vs_asn : ArrVals :=
    { vs_dec with
      values := (vs_dec.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags'
      level := vs_dec.level.set (lit.toNat / 2) (h_dec.cur_level.setWidth 32)
      reason := vs_dec.reason.set (lit.toNat / 2) 4294967295#32
      trail := vs_dec.trail.set h_dec.trail_end.toNat lit
      trail_pos := vs_dec.trail_pos.set (lit.toNat / 2) (h_dec.trail_end.setWidth 32)
      phases := phases' }
  have hinv_asn : LuckySparseInvW F0 F_cur hp h_asn ext vs_asn := by
    have hpr := lucky_decide_preserves_sparseInvW hinv hv_lt hval0 hlit_v
      (unass' := unass') (unfl' := h.unflushed) hfl_len hph_len
    simpa only [h_asn, h_dec, vs_asn, vs_dec, hlit_v, FullHdr.set_cur_level] using hpr
  refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
  dsimp only [luckyPropagateSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h_asn, ext, vs_asn, R, hinv_asn, hma, ?_⟩
  intro r h_p ext_p vs_p mp hcfg_p _ hcv_p _ _ hfl_p hinv_p _ _ hmp
  exact hK r h_p ext_p vs_p mp hcfg_p hcv_p hfl_p hinv_p hmp

private theorem top_scan_step_wp {Γ : Env} {strong : Bool}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h_a : FullHdr}
    {ext_a : List (BitVec 64)} {vs_a : ArrVals} {R : Mem 64 → Prop} {m_a : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {r_a : BitVec 64} {b1 b2 : Bool}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hScan : Γ.Has "kissat_lucky_scan" (luckyScanCallSpecWith strong F))
    (ha : LuckyScanRes strong F0 hp h0 h_a ext_a vs_a r_a)
    (hma : (LuckyMem hp h_a ext_a vs_a ⋆ F hp h_a ⋆ R) m_a)
    (hK : ∀ (r_b : BitVec 64) (h_b : FullHdr) (ext_b : List (BitVec 64)) (vs_b : ArrVals)
      (m_b : Mem 64), LuckyScanRes strong F0 hp h0 h_b ext_b vs_b r_b →
        (LuckyMem hp h_b ext_b vs_b ⋆ F hp h_b ⋆ R) m_b → wp Γ Q X (k (r_b, ())) m_b) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons k Blocks.nil)
      (fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                    args := (Arg.var r_a, Arg.imm 0#64, ()) } fun c =>
          Expr.jnz (Arg.var c.1)
            (Expr.call (as := [i64, .bool, .bool]) (bs := [i64]) "kissat_lucky_scan"
              (Arg.var hp, Arg.imm b1, Arg.imm b2, ()) fun r' =>
                Expr.jump Js.1 (Arg.var r'.1, ()))
            (Expr.jump Js.1 (Arg.var r_a, ())))) m_a := by
  refine wp_join_group (ts := [i64])
    (fun (r_b, ()) m_b =>
      ∃ (h_b : FullHdr) (ext_b : List (BitVec 64)) (vs_b : ArrVals),
        LuckyScanRes strong F0 hp h0 h_b ext_b vs_b r_b ∧
        (LuckyMem hp h_b ext_b vs_b ⋆ F hp h_b ⋆ R) m_b) ?_ ?_
  · rintro _ ⟨r_b, ⟨⟩⟩ m_b ⟨h_b, ext_b, vs_b, hb, hmb⟩
    rw [Blocks.get_here]
    exact hK r_b h_b ext_b vs_b m_b hb hmb
  · intro _ hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hr0 : r_a = 0#64 := by assumption
          obtain ⟨hinv_a, hcl_a⟩ := ha.on_02 (Or.inl hr0)
          refine wp_call_of_spec _ _ (hScan _ m_a _ X ?_)
          dsimp only [luckyScanCallSpecWith, vals, Arg.val]
          refine ⟨F0, h_a, ext_a, vs_a, R, hinv_a, hcl_a, hma, ?_⟩
          intro r_b h_b ext_b vs_b m_b hb hmb
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨h_b, ext_b, vs_b, luckyScanRes_chain ha hb, hmb⟩
      · ftactic => exact ⟨h_a, ext_a, vs_a, ha, hma⟩

public theorem kissat_lucky_wp_framed (Γ : Env) (strong : Bool)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hPolar : Γ.Has "kissat_lucky_polar" (luckyPolarCallSpecWith F))
    (hScan : Γ.Has "kissat_lucky_scan" (luckyScanCallSpecWith strong F))
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F)) :
    ∀ a m Q X, luckyCallSpecWith strong F a m Q X →
      Func.wp Γ kissat_lucky_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hinv0, hm0, hQ⟩
  unfold Func.wp kissat_lucky_body
  dsimp only [LuckyMem] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hinc : h0.inconsistent ≠ 0#64 := by assumption
        have hunsat : F0.Unsat := luckySparseInv_inconsistent_unsat hinv0 hinc
        obtain ⟨_, hw0⟩ := hinv0
        let h0' := h0.set_probing 0#64
        exact hQ 20#64 h0' ext0 vs0 _
          { cfg_eq := rfl
            m6 := hw0.m6
            base_lengths := (luckyLengthsOk_toBase hw0.lengths).set_probing 0#64
            ret_cases := Or.inr (Or.inr (Or.inr rfl))
            fuel_le := Nat.le_refl _
            unsat_of_20 := fun _ => hunsat
            on_02 := fun h02 => by rcases h02 with h02 | h02 <;> cases h02
            on_10 := fun h10 => by cases h10
            strong_extra := fun _ => ⟨rfl, hw0.lengths.extend_len_le⟩ }
          rfl (by
            dsimp only [LuckyMem, h0']
            rw [← ArrSet.congr_hdr (h := h0) (h' := h0.set_probing 0#64) rfl,
              ← hF hp h0 (h0.set_probing 0#64) rfl rfl]
            framecalc)
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun _ m1 =>
            ∃ (h1 : FullHdr) (vs1 : ArrVals),
              h0.CfgEq h1 ∧ h1.cur_vars = h0.cur_vars ∧ h1.fuel.toNat ≤ h0.fuel.toNat ∧
              h1.cur_level = 0#64 ∧ LuckySparseInv F0 hp h1 ext0 vs1 ∧
              (LuckyMem hp h1 ext0 vs1 ⋆ F hp h1 ⋆ R) m1) ?_ ?_
        · rintro _ ⟨⟩ m1 ⟨h1, vs1, hcfg1, hcv1, hfl1, hcl1, hinv1, hm1⟩
          rw [Blocks.get_here]
          refine wp_join_group (ts := [])
            (fun _ m2 =>
              ∃ (h2 : FullHdr) (ext2 : List (BitVec 64)) (vs2 : ArrVals),
                h0.CfgEq h2 ∧ h2.cur_vars = h0.cur_vars ∧ h2.fuel.toNat ≤ h0.fuel.toNat ∧
                h2.cur_level = 0#64 ∧ LuckySparseInv F0 hp h2 ext2 vs2 ∧
                (LuckyMem hp h2 ext2 vs2 ⋆ F hp h2 ⋆ R) m2) ?_ ?_
          · rintro _ ⟨⟩ m2 ⟨h2, ext2, vs2, hcfg2, hcv2, hfl2, hcl2, hinv2, hm2⟩
            rw [Blocks.get_here]
            dsimp only [LuckyMem] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                let h3 := h2.set_probing 1#64
                have hinv3 : LuckySparseInv F0 hp h3 ext2 vs2 :=
                  luckySparseInv_set_probing hinv2 1#64
                have mk_hm3 : ∀ m3,
                    (Eq ((h2.set_probing 1#64).At hp) ⋆ (array64 (hp - 2304#64) ext2 ⋆
                      (ArrSet h2 luckyArrays vs2 ⋆ (F hp h2 ⋆ R)))) m3 →
                    (LuckyMem hp h3 ext2 vs2 ⋆ F hp h3 ⋆ R) m3 := fun m3 hm3_in => by
                  dsimp only [LuckyMem, h3]
                  rw [← ArrSet.congr_hdr (h := h2) (h' := h2.set_probing 1#64) rfl,
                    ← hF hp h2 (h2.set_probing 1#64) rfl rfl]
                  framecalc
                refine wp_call_of_spec _ _ (hPolar _ _ _ X ?_)
                dsimp only [luckyPolarCallSpecWith, vals, Arg.val]
                refine ⟨F0, h3, ext2, vs2, R, hinv3, mk_hm3 _ (by assumption), ?_⟩
                intro pol m3' _ hm3'
                dsimp only [LuckyMem, h3] at hm3'
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (v, ()) ml =>
                          ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals),
                            v.toNat ≤ h0.cur_vars.toNat ∧ h0.CfgEq h ∧
                            h.cur_vars = h0.cur_vars ∧ h.fuel.toNat ≤ h0.fuel.toNat ∧
                            LuckySparseInv F0 hp h ext vs ∧
                            (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) ml)
                        (fun (v, ()) _ => h0.cur_vars.toNat - v.toNat) ?_ ?_
                      · intro _ hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨h3, ext2, vs2, Nat.zero_le _, hcfg2, hcv2, hfl2, hinv3, hm3'⟩
                      · rintro _ ⟨v, ⟨⟩⟩ ml ⟨h, ext, vs, hv_le, hcfg, hcv, hfl,
                          ⟨F_cur, hinv⟩, hml⟩ hJ
                        rw [Blocks.get_here]; dsimp only
                        rw [luckyMem_carve_top_cfg hcfg] at hml
                        have hmv := hinv.lengths.max_vars_lt; unfold dimacsBound at hmv
                        have hcv_le := hinv.lengths.cur_vars_le
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                              have hv_lt0 : v.toNat < h0.cur_vars.toNat := by
                                rw [← hcv]; exact hv_lt
                              have hv1 : (v + 1).toNat = v.toNat + 1 := by
                                change (v + 1#64).toNat = v.toNat + 1; bv_omega
                              have hv_fl : v.toNat < vs.flags.length := by
                                rw [hinv.lengths.flags_len]; omega
                              have hv_vl : (v <<< 1#64).toNat < vs.values.length := by
                                rw [hinv.lengths.values_len, bv64_shl1_toNat (by omega)]
                                omega
                              refine wp_join_group (ts := [])
                                (fun _ mn =>
                                  ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
                                    h0.CfgEq h' ∧ h'.cur_vars = h0.cur_vars ∧
                                    h'.fuel.toNat ≤ h0.fuel.toNat ∧
                                    LuckySparseInv F0 hp h' ext' vs' ∧
                                    (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) mn) ?_ ?_
                              · rintro _ ⟨⟩ mn ⟨h', ext', vs', hcfg', hcv', hfl', hinv', hmn⟩
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hv1]; omega
                                  · ftactic =>
                                      exact ⟨h', ext', vs', by rw [hv1]; omega, hcfg', hcv',
                                        hfl', hinv', hmn⟩
                              · intro _ hNext
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      rw [← luckyMem_carve_top_cfg hcfg] at hml
                                      exact top_bt0_probing0_ret_wp hF hBt (Or.inr rfl) hcfg
                                        hcv hfl hinv hml hQ
                                  · ftactic =>
                                      have hv2_eq : (v <<< 1#64).toNat = 2 * v.toNat :=
                                        bv64_shl1_toNat (by omega)
                                      have hval0 :
                                          vs.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
                                        have h_eq : BitVec.signExtend 32
                                            (vs.values[(v <<< 1#64).toNat / 1]'(by
                                              rw [Nat.div_one]; exact hv_vl)) = 0#32 :=
                                          by assumption
                                        simp only [Nat.div_one, hv2_eq] at h_eq
                                        rw [bv8_sext32_eq0_iff] at h_eq
                                        have h2v_lt : 2 * v.toNat < vs.values.length := by
                                          rw [← hv2_eq]; exact hv_vl
                                        rw [List.getElem?_eq_getElem h2v_lt, Option.getD_some,
                                          h_eq]
                                      have hfl_ne : h.fuel ≠ 0#64 := by assumption
                                      have hfl_sub :
                                          (h.fuel - 1#64).toNat = h.fuel.toNat - 1 :=
                                        bv64_sub1_toNat hfl_ne
                                      let h_f := h.set_fuel (h.fuel - 1#64)
                                      have hinv_f : LuckySparseInvW F0 F_cur hp h_f ext vs :=
                                        luckySparseInvW_set_fuel hinv (h.fuel - 1#64)
                                      have hfl_f : h_f.fuel.toNat ≤ h0.fuel.toNat := by
                                        change (h.fuel - 1#64).toNat ≤ _; omega
                                      refine wp_join_group (ts := [i32])
                                        (fun (lit, ()) mlit =>
                                          lit.toNat / 2 = v.toNat ∧
                                          (Eq (h_f.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                                            array (t := i8) h0.values vs.values ⋆
                                            array (t := i32) h0.flags vs.flags ⋆
                                            array (t := i32) h0.frame_trail vs.frame_trail ⋆
                                            array (t := i32) h0.frame_dec vs.frame_dec ⋆
                                            ArrSet h_f luckyTopRestTags vs ⋆
                                            F hp h_f ⋆ R) mlit) ?_ ?_
                                      · rintro _ ⟨lit, ⟨⟩⟩ mlit ⟨hlit_v, hmlit⟩
                                        rw [Blocks.get_here]; dsimp only
                                        have hte_lt : h_f.trail_end.toNat <
                                            h_f.cur_vars.toNat :=
                                          reduceSparse_trail_end_lt_of_unassigned hinv_f.core
                                            hv_lt hval0
                                        have hmv_f := hinv_f.lengths.max_vars_lt
                                        unfold dimacsBound at hmv_f
                                        have hcl_le := hinv_f.core.cur_level_le
                                        have hnlvl_le : (h_f.cur_level + 1#64).toNat ≤
                                            h_f.max_vars.toNat := by
                                          have := hinv_f.lengths.cur_vars_le; bv_omega
                                        have hnlvl_ft : (h_f.cur_level + 1#64).toNat <
                                            vs.frame_trail.length := by
                                          rw [hinv_f.lengths.frame_trail_len]; omega
                                        have hnlvl_fd : (h_f.cur_level + 1#64).toNat <
                                            vs.frame_dec.length := by
                                          rw [hinv_f.lengths.frame_dec_len]; omega
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hidx_nl :
                                                ((h_f.cur_level + 1#64) * 4#64).toNat / 4 =
                                                  (h_f.cur_level + 1#64).toNat := by
                                              rw [BitVec.toNat_mul]
                                              simp only [BitVec.toNat_ofNat]; omega
                                            have hm_dec :=
                                              top_frame_dec_mem (h1 := h0) (h_arr := h_f)
                                                (h_f := h_f) (ext := ext) (vs := vs)
                                                (nlvl := h_f.cur_level + 1#64) (lit := lit)
                                                hF hcfg rfl rfl hidx_nl (by assumption)
                                                (by assumption) (by assumption)
                                            refine top_decide_prop_wp hAssign hProp hinv_f
                                              hv_lt hval0 hlit_v hm_dec ?_
                                            intro r_p h_p ext_p vs_p mp hcfg_p hcv_p hfl_p
                                              hinv_p hmp
                                            have hcfg0_p : h0.CfgEq h_p :=
                                              FullHdr.CfgEq.trans hcfg hcfg_p
                                            have hcv0_p : h_p.cur_vars = h0.cur_vars :=
                                              hcv_p.trans hcv
                                            have hfl0_p : h_p.fuel.toNat ≤ h0.fuel.toNat :=
                                              Nat.le_trans hfl_p hfl_f
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact top_bt0_probing0_ret_wp hF hBt
                                                    (Or.inr rfl) hcfg0_p hcv0_p hfl0_p hinv_p
                                                    hmp hQ
                                              · ftactic =>
                                                  exact top_bt0_probing0_ret_wp hF hBt
                                                    (Or.inl rfl) hcfg0_p hcv0_p hfl0_p hinv_p
                                                    hmp hQ
                                              · ftactic =>
                                                  exact ⟨h_p, ext_p, vs_p, hcfg0_p, hcv0_p,
                                                    hfl0_p, ⟨F_cur, hinv_p⟩, hmp⟩
                                      · intro _ hLit
                                        have hv30 : v.toNat < 2 ^ 30 := by omega
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine ⟨?_, ?_⟩
                                              · change (BitVec.setWidth 32
                                                    (v <<< 1#64)).toNat / 2 = v.toNat
                                                rw [bv32_lit_even hv30]; omega
                                              · rw [← ArrSet.congr_hdr (h := h) (h' := h_f)
                                                    rfl,
                                                  ← hF hp h h_f rfl rfl]
                                                framecalc
                                          · ftactic =>
                                              refine ⟨?_, ?_⟩
                                              · change ((BitVec.setWidth 32 (v <<< 1#64)) |||
                                                    1#32).toNat / 2 = v.toNat
                                                rw [bv32_lit_odd hv30]; omega
                                              · rw [← ArrSet.congr_hdr (h := h) (h' := h_f)
                                                    rfl,
                                                  ← hF hp h h_f rfl rfl]
                                                framecalc
                                  all_goals ftactic =>
                                    rw [← luckyMem_carve_top_cfg hcfg] at hml
                                    exact ⟨h, ext, vs, hcfg, hcv, hfl, ⟨F_cur, hinv⟩, hml⟩
                          · ftactic =>
                              let h' := h.set_probing 0#64
                              exact hQ 10#64 h' ext vs _
                                { cfg_eq := hcfg
                                  m6 := hinv.m6
                                  base_lengths :=
                                    (luckyLengthsOk_toBase hinv.lengths).set_probing 0#64
                                  ret_cases := Or.inr (Or.inr (Or.inl rfl))
                                  fuel_le := hfl
                                  unsat_of_20 := fun h20 => by cases h20
                                  on_02 := fun h02 => by
                                    rcases h02 with h02 | h02 <;> cases h02
                                  on_10 := fun _ => hinv.lengths.extend_len_le
                                  strong_extra := fun _ =>
                                    ⟨hcv, hinv.lengths.extend_len_le⟩ }
                                rfl (by
                                  change (LuckyMem hp h' ext vs ⋆ F hp h' ⋆ R) _
                                  rw [luckyMem_carve_top_cfg (h := h') hcfg,
                                    ← ArrSet.congr_hdr (h := h) (h' := h') rfl,
                                    ← hF hp h h' rfl rfl]
                                  framecalc)
                  · ftactic =>
                      refine wp_call_of_spec _ _ (hScan _ _ _ X ?_)
                      dsimp only [luckyScanCallSpecWith, vals, Arg.val]
                      refine ⟨F0, h3, ext2, vs2, R, hinv3, hcl2, hm3', ?_⟩
                      intro r1 h_s1 ext_s1 vs_s1 m_s1 hs1 hm_s1
                      have hr1 := luckyScanRes_trans_entry (h_a := h3) hcfg2 hcv2 hfl2 hs1
                      refine top_scan_step_wp hScan hr1 hm_s1 fun r2 h_s2 ext_s2 vs_s2 m_s2 hr2
                        hm_s2 => ?_
                      refine top_scan_step_wp hScan hr2 hm_s2 fun r3 h_s3 ext_s3 vs_s3 m_s3 hr3
                        hm_s3 => ?_
                      refine top_scan_step_wp hScan hr3 hm_s3 fun r4 h_s4 ext_s4 vs_s4 m_s4 hr4
                        hm_s4 => ?_
                      dsimp only [LuckyMem] at hm_s4
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let h_f := h_s4.set_probing 0#64
                          exact hQ r4 h_f ext_s4 vs_s4 _ (luckyScanRes_set_probing hr4 0#64) rfl
                            (by
                              dsimp only [LuckyMem, h_f]
                              rw [← ArrSet.congr_hdr (h := h_s4) (h' := h_f) rfl,
                                ← hF hp h_s4 h_f rfl rfl]
                              framecalc)
          · intro _ hJ2
            dsimp only [LuckyMem] at hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  obtain ⟨F_cur1, hw1⟩ := hinv1
                  refine wp_call_of_spec _ _ (hProp _ m1 _ X ?_)
                  dsimp only [luckyPropagateSpecWith, vals, Arg.val]
                  refine ⟨F0, F_cur1, h1, ext0, vs1, R, hw1,
                    by dsimp only [LuckyMem]; exact hm1, ?_⟩
                  intro pr0 h_p ext_p vs_p m_p hcfg_p _ hcv_p hcl_p _ hfl_p hinv_p _ hcf_p hm_p
                  have hcfg0_p : h0.CfgEq h_p := FullHdr.CfgEq.trans hcfg1 hcfg_p
                  have hcv0_p : h_p.cur_vars = h0.cur_vars := hcv_p.trans hcv1
                  have hfl0_p : h_p.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfl_p hfl1
                  have hcl0_p : h_p.cur_level = 0#64 := hcl_p.trans hcl1
                  dsimp only [LuckyMem] at hm_p
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpr1 : pr0 = 1#64 := by assumption
                        have hunsat : F0.Unsat :=
                          reduceSparse_level0_unsat_of_conflict_ok hinv_p.core hcl0_p (hcf_p hpr1).2
                        let h' := (h_p.set_inconsistent 1#64).set_probing 0#64
                        exact hQ 20#64 h' ext_p vs_p _
                          { cfg_eq := hcfg0_p
                            m6 := hinv_p.m6
                            base_lengths :=
                              (luckyBaseLengthsOk_set_inconsistent
                                (luckyLengthsOk_toBase hinv_p.lengths) 1#64).set_probing 0#64
                            ret_cases := Or.inr (Or.inr (Or.inr rfl))
                            fuel_le := hfl0_p
                            unsat_of_20 := fun _ => hunsat
                            on_02 := fun h02 => by rcases h02 with h02 | h02 <;> cases h02
                            on_10 := fun h10 => by cases h10
                            strong_extra := fun _ => ⟨hcv0_p, hinv_p.lengths.extend_len_le⟩ }
                          rfl (by
                            dsimp only [LuckyMem, h']
                            rw [← ArrSet.congr_hdr (h := h_p) (h' := h') rfl,
                              ← hF hp h_p h' rfl rfl]
                            framecalc)
                    · ftactic =>
                        let h' := h_p.set_probing 0#64
                        exact hQ 2#64 h' ext_p vs_p _
                          { cfg_eq := hcfg0_p
                            m6 := hinv_p.m6
                            base_lengths := (luckyLengthsOk_toBase hinv_p.lengths).set_probing 0#64
                            ret_cases := Or.inr (Or.inl rfl)
                            fuel_le := hfl0_p
                            unsat_of_20 := fun h20 => by cases h20
                            on_02 := fun _ =>
                              ⟨⟨F_cur1, luckySparseInvW_set_probing hinv_p 0#64⟩, hcl0_p⟩
                            on_10 := fun _ => hinv_p.lengths.extend_len_le
                            strong_extra := fun _ => ⟨hcv0_p, hinv_p.lengths.extend_len_le⟩ }
                          rfl (by
                            dsimp only [LuckyMem, h']
                            rw [← ArrSet.congr_hdr (h := h_p) (h' := h') rfl,
                              ← hF hp h_p h' rfl rfl]
                            framecalc)
                    · ftactic =>
                        exact ⟨h_p, ext_p, vs_p, hcfg0_p, hcv0_p, hfl0_p, hcl0_p,
                          ⟨F_cur1, hinv_p⟩, hm_p⟩
              · ftactic =>
                  exact ⟨h1, ext0, vs1, hcfg1, hcv1, hfl1, hcl1, hinv1, hm1⟩
        · intro _ hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                obtain ⟨F_cur0, hw0⟩ := hinv0
                have hcl_le := hw0.core.cur_level_le
                have hte_le := hw0.lengths.trail_end_le
                have hcv_le := hw0.lengths.cur_vars_le
                refine wp_call_of_spec _ _ (hBt _ m _ X ?_)
                dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
                refine ⟨F0, F_cur0, h0, ext0, vs0, R, luckySparseInvW_toOtfs hw0, Nat.zero_le _,
                  fun hpos => by omega, by dsimp only [LuckyMem]; exact hm0, ?_⟩
                intro h1 vs1 m1 hcfg1 hcv1 hfl1 _ hcl1 _ _ _ _ hsp0 hm1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h1, vs1, hcfg1, hcv1, by rw [hfl1]; exact Nat.le_refl _, hcl1,
                      ⟨F_cur0, hsp0 rfl⟩, hm1⟩
            · ftactic =>
                have hcl0 : h0.cur_level = 0#64 := by
                  have hnot : ¬ 0 < h0.cur_level.toNat := by assumption
                  apply BitVec.eq_of_toNat_eq
                  change h0.cur_level.toNat = 0
                  omega
                exact ⟨h0, vs0, rfl, rfl, Nat.le_refl _, hcl0, hinv0, hm0⟩

public theorem kissat_lucky_wp (Γ : Env)
    (hPolar : Γ.Has "kissat_lucky_polar" luckyPolarSpec)
    (hScan : Γ.Has "kissat_lucky_scan" luckyScanSpec)
    (hAssign : Γ.Has "kissat_assign" luckyAssignSpec)
    (hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec) :
    ∀ a m Q X, luckySpec a m Q X →
      Func.wp Γ kissat_lucky_body a m Q X :=
  fun a m Q X hs =>
    kissat_lucky_wp_framed Γ true luckyEmpFrame (fun _ _ _ _ _ => rfl)
      (fun a' m' Q' X' h' => hPolar a' m' Q' X' (luckyPolarCallSpecWith_of_spec a' m' Q' X' h'))
      (fun a' m' Q' X' h' => hScan a' m' Q' X' (luckyScanCallSpecWith_of_spec a' m' Q' X' h'))
      hAssign hBt hProp a m Q X (luckySpec_le_luckyCallSpecWith a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
