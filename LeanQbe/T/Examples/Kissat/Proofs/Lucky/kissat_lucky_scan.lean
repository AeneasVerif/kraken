/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_order
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky_scan
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_lucky_scan` (`Proofs.Lucky.kissat_lucky_scan`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Src.Lucky
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem luckyMem_carve_scan_cfg {hp : BitVec 64} {h0 h : FullHdr}
    (hcfg : h0.CfgEq h) (ext : List (BitVec 64)) (vs : ArrVals) :
    LuckyMem hp h ext vs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h0.values vs.values ⋆ array (t := i32) h0.flags vs.flags ⋆
        array (t := i32) h0.frame_trail vs.frame_trail ⋆
        array (t := i32) h0.frame_dec vs.frame_dec ⋆
        array (t := i32) h0.tarjan_reach vs.tarjan_reach ⋆
        ArrSet h luckyScanRestTags vs) := by
  have hv : h.values = h0.values := congrArg FullHdrCfg.values hcfg
  have hfl : h.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hft : h.frame_trail = h0.frame_trail := congrArg FullHdrCfg.frame_trail hcfg
  have hfd : h.frame_dec = h0.frame_dec := congrArg FullHdrCfg.frame_dec hcfg
  have htr : h.tarjan_reach = h0.tarjan_reach := congrArg FullHdrCfg.tarjan_reach hcfg
  rw [luckyMem_carve_scan, hv, hfl, hft, hfd, htr]

private theorem arrSet_scanRest_upd_frames (h : FullHdr) (vs : ArrVals)
    (ft fd : List (BitVec 32)) :
    ArrSet h luckyScanRestTags { vs with frame_trail := ft, frame_dec := fd } =
      ArrSet h luckyScanRestTags vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private theorem scan_frame_dec_mem {hp : BitVec 64} {h1 h_arr h_f : FullHdr}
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
          (array (t := i32) h1.tarjan_reach vs.tarjan_reach ⋆
            (ArrSet h_arr luckyScanRestTags vs ⋆ (F hp h_arr ⋆ R))))))))) m)
    (hft : ft = vs.frame_trail.set idx (h_f.trail_end.setWidth 32))
    (hfd : fd = vs.frame_dec.set idx lit) :
    (LuckyMem hp (h_f.set_cur_level nlvl) ext
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h_f.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat lit } ⋆
      F hp (h_f.set_cur_level nlvl) ⋆ R) m := by
  subst hidx; subst hft; subst hfd
  have hcfg_a2 : h_arr.CfgEq (h_f.set_cur_level nlvl) := hcfg_arr
  rw [luckyMem_carve_scan_cfg (h0 := h1) (h := h_f.set_cur_level nlvl) hcfg,
    arrSet_scanRest_upd_frames, ← ArrSet.congr_hdr (h := h_arr) (h' := h_f.set_cur_level nlvl)
      hcfg_a2,
    ← hF hp h_arr (h_f.set_cur_level nlvl) hcfg_a2 hcv_arr]
  framecalc

private theorem scan_bt0_ret_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {r : BitVec 64}
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hr : r = 0#64 ∨ r = 2#64)
    (hcfg : h0.CfgEq h) (hcv : h.cur_vars = h0.cur_vars)
    (hfl : h.fuel.toNat ≤ h0.fuel.toNat)
    (hotfs : LuckyOtfsInvW F0 F_cur hp h ext vs)
    (hm : (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hQ : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes true F0 hp h0 h' ext' vs' r' →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
      (Arg.var hp, Arg.imm 0#64, ()) fun _ => Expr.ret (Arg.imm r, ())) m := by
  have hcl_le := hotfs.core.cur_level_le
  have hte_le := hotfs.lengths.trail_end_le
  have hcv_le := hotfs.lengths.cur_vars_le
  refine wp_call_of_spec _ _ (hBt _ m _ X ?_)
  dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h, ext, vs, R, hotfs, Nat.zero_le _, fun hpos => by omega, hm, ?_⟩
  intro h' vs' m' hcfg' hcv' hfl' _ hcl' hl' _ _ _ hsp0 hgu23 hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine hQ r h' ext vs' m'
        { cfg_eq := hcfg'.trans hcfg
          m6 := hotfs.m6
          base_lengths := luckyLengthsOk_toBase hl'
          ret_cases := by rcases hr with rfl | rfl <;> simp
          fuel_le := by rw [hfl']; exact hfl
          unsat_of_20 := fun h20 => by rcases hr with rfl | rfl <;> cases h20
          on_02 := fun _ => ⟨⟨F_cur, hsp0 rfl⟩, hcl'⟩
          on_10 := fun _ => hl'.extend_len_le
          strong_extra := fun _ => ⟨hcv'.trans hcv, hl'.extend_len_le⟩ }
        hgu23 hm'

private theorem scan_decide_prop_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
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
    (hK : ∀ (r : BitVec 64) (h_asn h_p : FullHdr) (ext_p : List (BitVec 64))
      (vs_asn vs_p : ArrVals) (mp : Mem 64),
      h.CfgEq h_p →
      (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      h_p.cur_vars = h.cur_vars →
      h_p.cur_level = h.cur_level + 1#64 →
      h_p.fuel.toNat ≤ h.fuel.toNat →
      LuckySparseInvW F0 F_cur hp h_p ext_p vs_p →
      LuckyTrailExt h_asn h_p vs_asn vs_p →
      h.trail_end.toNat < h_asn.trail_end.toNat →
      vs_asn.trail[h.trail_end.toNat]? = some lit →
      vs_asn.level[v]?.getD 0#32 = BitVec.ofNat 32 (h.cur_level.toNat + 1) →
      (r = 1#64 → h_p.oom = 0#64 ∧ LearnConflictOkW F_cur h_p vs_p) →
      vs_p.glue_used[23]? = vs.glue_used[23]? →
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
          hl0.q_prev_len, hl0.q_next_len, hl0.q_stamp_len, hl0.wsort_len, hl0.score_len,
          hl0.glue_used_len, hl0.last_learned_len, hl0.delayed_len_arr, hl0.scratch_buf_len⟩,
         hl0.red_cap_lt, hl0.extend_cap_lt, hl0.extend_len_le, hl0.mv_le_max, hl0.bva_cap_eq,
         by dsimp only [vs_dec, h_dec]; simp [hl0.frame_dec_len], hl0.walk_best_len,
         hl0.work_stk1_len, hl0.work_stk2_len, hl0.red_refs_len, hl0.extend_stk_len⟩,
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
    simpa only [h_asn, vs_asn, h_dec, vs_dec, nlvl, FullHdr.set_cur_level, hlit_v] using hpr
  refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
  dsimp only [luckyPropagateSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h_asn, ext, vs_asn, R, hinv_asn, hma, ?_⟩
  intro r h_p ext_p vs_p mp hcfg_p hr hcv_p hcl_p _ hfl_p hinv_p htr_p hcf_p hgu23_p hmp
  have hte_asn : h.trail_end.toNat < h_asn.trail_end.toNat := by
    change h.trail_end.toNat < (h.trail_end + 1#64).toNat; bv_omega
  have htrl_asn : vs_asn.trail[h.trail_end.toNat]? = some lit := by
    change (vs.trail.set h.trail_end.toNat lit)[h.trail_end.toNat]? = some lit
    rw [List.getElem?_set_self]; have := hinv.lengths.trail_len; omega
  have hlvl_asn : vs_asn.level[v]?.getD 0#32 = BitVec.ofNat 32 (h.cur_level.toNat + 1) := by
    change (vs.level.set (lit.toNat / 2) (nlvl.setWidth 32))[v]?.getD 0#32 = _
    rw [hlit_v, List.getElem?_set_self (by have := hinv.lengths.level_len; omega), Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    rw [bv64_setWidth32_toNat (by omega), hnlvl_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hcl_asn_nz : h_asn.cur_level ≠ 0#64 := by
    intro h0
    have h0' := congrArg BitVec.toNat h0
    change nlvl.toNat = (0#64).toNat at h0'
    rw [hnlvl_toNat] at h0'; simp at h0'
  exact hK r h_asn h_p ext_p vs_asn vs_p mp hcfg_p hr hcv_p hcl_p hfl_p hinv_p
    (htr_p (Or.inl hcl_asn_nz)) hte_asn htrl_asn hlvl_asn hcf_p hgu23_p hmp

private theorem scan_ana_branch_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h1 : FullHdr}
    {ext1 : List (BitVec 64)} {vs1 : ArrVals} {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {Jbt : Cont [i64]} {karg : Val i64}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hAna : Γ.Has "kissat_analyze" (luckyAnalyzeSpecWith F))
    (hcfg1 : h0.CfgEq h1) (hcv1 : h1.cur_vars = h0.cur_vars)
    (hfl1 : h1.fuel.toNat ≤ h0.fuel.toNat) (hcl1 : h1.cur_level = 1#64)
    (hinv1 : LuckySparseInvW F0 F_cur hp h1 ext1 vs1)
    (hcf1 : h1.oom = 0#64 ∧ LearnConflictOkW F_cur h1 vs1)
    (hmp1 : (LuckyMem hp h1 ext1 vs1 ⋆ F hp h1 ⋆ R) mp1)
    (hQ : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes true F0 hp h0 h' ext' vs' r' →
        vs'.glue_used[23]? = vs1.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m')
    (hJbt : ∀ (h_o : FullHdr) (ext_o : List (BitVec 64)) (vs_o : ArrVals) (mo : Mem 64),
      h0.CfgEq h_o → h_o.cur_vars = h0.cur_vars → h_o.fuel.toNat ≤ h0.fuel.toNat →
      LuckySparseInv F0 hp h_o ext_o vs_o → vs_o.glue_used[23]? = vs1.glue_used[23]? →
      (LuckyMem hp h_o ext_o vs_o ⋆ F hp h_o ⋆ R) mo → Jbt (karg, ()) mo) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_analyze"
      (Arg.var hp, ()) fun p_43 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                  args := (Arg.var p_43.fst, Arg.imm 20, ()) } fun p_44 =>
        Expr.jnz (Arg.var p_44.fst) (Expr.ret (Arg.imm 20, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                       args := (Arg.var p_43.fst, Arg.imm 1, ()) } fun p_45 =>
            Expr.jnz (Arg.var p_45.fst)
              (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ()))
              (Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                (Arg.var hp, ()) fun p_46 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                            args := (Arg.var p_46.fst, Arg.imm 1, ()) } fun p_47 =>
                  Expr.jnz (Arg.var p_47.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var hp, Arg.imm 1024, ()) } fun p_inc =>
                      Expr.store (t := i64) (Arg.imm 1) (Arg.var p_inc.fst)
                        (Expr.ret (Arg.imm 20, ())))
                    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                 args := (Arg.var p_46.fst, Arg.imm 2, ()) } fun p_48 =>
                      Expr.jnz (Arg.var p_48.fst)
                        (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                          (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ()))
                        (Expr.jump Jbt (Arg.var karg, ())))))) mp1 := by
  refine wp_call_of_spec _ _ (hAna _ mp1 _ X ?_)
  dsimp only [luckyAnalyzeSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h1, ext1, vs1, R, hinv1, hcf1.1, hcf1.2, hmp1, ?_⟩
  intro ra h_a ext_a vs_a ma hcfg_a hra hcv_a hfl_a h20_a h0_a h1_a hgu23_a hma
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hra20 : ra = 20#64 := by assumption
        obtain ⟨huns, hotfs⟩ := h20_a hra20
        exact hQ 20#64 h_a ext_a vs_a ma
          { cfg_eq := hcfg_a.trans hcfg1
            m6 := hotfs.m6
            base_lengths := luckyLengthsOk_toBase hotfs.lengths
            ret_cases := Or.inr (Or.inr (Or.inr rfl))
            fuel_le := Nat.le_trans hfl_a hfl1
            unsat_of_20 := fun _ => huns
            on_02 := fun h => by rcases h with h | h <;> cases h
            on_10 := fun h => by cases h
            strong_extra := fun _ => ⟨hcv_a.trans hcv1, hotfs.lengths.extend_len_le⟩ }
          hgu23_a hma
    · ftactic =>
        have hra0 : ra = 0#64 := by
          rcases hra with rfl | rfl | rfl <;> first | rfl | contradiction
        exact scan_bt0_ret_wp hBt (Or.inr rfl) (hcfg_a.trans hcfg1) (hcv_a.trans hcv1)
          (Nat.le_trans hfl_a hfl1) (h0_a hra0) hma
          (fun r' h' ext' vs' m' hres hgu' hm' =>
            hQ r' h' ext' vs' m' hres (hgu'.trans hgu23_a) hm')
    · ftactic =>
        have hra1 : ra = 1#64 := by
          rcases hra with rfl | rfl | rfl <;> first | rfl | contradiction
        obtain ⟨hinv_a, hcl_lt⟩ := h1_a hra1
        have hcl0_a : h_a.cur_level = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          have h1n : h1.cur_level.toNat = 1 := by rw [hcl1]; rfl
          change h_a.cur_level.toNat = 0; omega
        refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
        dsimp only [luckyPropagateSpecWith, vals, Arg.val]
        refine ⟨F0, F_cur, h_a, ext_a, vs_a, R, hinv_a, hma, ?_⟩
        intro r3 h3 ext3 vs3 m3 hcfg3 hr3 hcv3 hcl3 _ hfl3 hinv3 _ hcf3 hgu23_3 hm3
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hr3_1 : r3 = 1#64 := by assumption
              have hcl0_3 : h3.cur_level = 0#64 := hcl3.trans hcl0_a
              have huns : F0.Unsat :=
                reduceSparse_level0_unsat_of_conflict_ok hinv3.core hcl0_3 (hcf3 hr3_1).2
              sym =>
                fsteps_nogrp
                ftactic =>
                  let h3' : FullHdr := h3.set_inconsistent 1#64
                  refine hQ 20#64 h3' ext3 vs3 _
                    { cfg_eq := hcfg3.trans (hcfg_a.trans hcfg1)
                      m6 := hinv3.m6
                      base_lengths := luckyLengthsOk_toBase
                        (luckyLengthsOk_set_inconsistent hinv3.lengths 1#64)
                      ret_cases := Or.inr (Or.inr (Or.inr rfl))
                      fuel_le := Nat.le_trans hfl3 (Nat.le_trans hfl_a hfl1)
                      unsat_of_20 := fun _ => huns
                      on_02 := fun h => by rcases h with h | h <;> cases h
                      on_10 := fun h => by cases h
                      strong_extra := fun _ =>
                        ⟨(hcv3.trans hcv_a).trans hcv1, hinv3.lengths.extend_len_le⟩ }
                    (hgu23_3.trans hgu23_a) ?_
                  dsimp only [LuckyMem, h3']
                  rw [← ArrSet.congr_hdr (h := h3) (h' := h3.set_inconsistent 1#64) rfl,
                    ← hF hp h3 (h3.set_inconsistent 1#64) rfl rfl]
                  framecalc
          · ftactic =>
              exact scan_bt0_ret_wp hBt (Or.inr rfl) (hcfg3.trans (hcfg_a.trans hcfg1))
                ((hcv3.trans hcv_a).trans hcv1) (Nat.le_trans hfl3 (Nat.le_trans hfl_a hfl1))
                (luckySparseInvW_toOtfs hinv3) hm3
                (fun r' h' ext' vs' m' hres hgu' hm' =>
                  hQ r' h' ext' vs' m' hres (hgu'.trans (hgu23_3.trans hgu23_a)) hm')
          · ftactic =>
              exact hJbt h3 ext3 vs3 m3 (hcfg3.trans (hcfg_a.trans hcfg1))
                ((hcv3.trans hcv_a).trans hcv1) (Nat.le_trans hfl3 (Nat.le_trans hfl_a hfl1))
                ⟨F_cur, hinv3⟩ (hgu23_3.trans hgu23_a) hm3

private theorem scan_flip_branch_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h1 h_f h_asn1 h_p1 : FullHdr}
    {ext1 : List (BitVec 64)} {vs_asn1 vs_p1 : ArrVals} {R : Mem 64 → Prop} {mp1 : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {Jbt : Cont [i64]} {lit : BitVec 32} {v : Nat}
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hcfg1_p1 : h1.CfgEq h_p1) (hcv1_p1 : h_p1.cur_vars = h1.cur_vars)
    (hfl1_p1 : h_p1.fuel.toNat ≤ h1.fuel.toNat)
    (hcl_p1 : h_p1.cur_level = h_f.cur_level + 1#64) (hcl_gt1 : 1 < h_p1.cur_level.toNat)
    (hinv_p1 : LuckySparseInvW F0 F_cur hp h_p1 ext1 vs_p1)
    (hv_lt : v < h_f.cur_vars.toNat) (hcv_p1 : h_p1.cur_vars = h_f.cur_vars)
    (hlit_v : lit.toNat / 2 = v) (htr1 : LuckyTrailExt h_asn1 h_p1 vs_asn1 vs_p1)
    (hte1 : h_f.trail_end.toNat < h_asn1.trail_end.toNat)
    (htrl1 : vs_asn1.trail[h_f.trail_end.toNat]? = some lit)
    (hlvl1 : vs_asn1.level[v]?.getD 0#32 = BitVec.ofNat 32 (h_f.cur_level.toNat + 1))
    (hcl_lt32 : h_f.cur_level.toNat + 1 < 2 ^ 32)
    (hmp1 : (LuckyMem hp h_p1 ext1 vs_p1 ⋆ F hp h_p1 ⋆ R) mp1)
    (hQ1 : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64), LuckyScanRes true F0 hp h1 h' ext' vs' r' →
        vs'.glue_used[23]? = vs_p1.glue_used[23]? →
        (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m')
    (hJbt : ∀ (x : Tup Val [i64]) (m_a : Mem 64),
      (∃ (h_a : FullHdr) (ext_a : List (BitVec 64)) (vs_a : ArrVals),
        h1.CfgEq h_a ∧ h_a.cur_vars = h1.cur_vars ∧ h_a.fuel.toNat ≤ h1.fuel.toNat ∧
        LuckySparseInv F0 hp h_a ext_a vs_a ∧ vs_a.glue_used[23]? = vs_p1.glue_used[23]? ∧
        (LuckyMem hp h_a ext_a vs_a ⋆ F hp h_a ⋆ R) m_a) → Jbt x m_a) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
        (Arg.var hp, Arg.var (h_p1.cur_level - 1#64), ()) fun _ =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 168, ()) } fun p =>
        Expr.load i64 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
            (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hp, Arg.imm 168, ()) } fun p_2 =>
           Expr.load i64 (Arg.var p_2.fst) fun ld_1 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var ld_1, Arg.imm 1, ()) } fun p_3 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hp, Arg.imm 168, ()) } fun p_4 =>
           Expr.store (Arg.var p_3.fst) (Arg.var p_4.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 160, ()) } fun p_5 =>
              Expr.load i64 (Arg.var p_5.fst) fun ld_2 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var ld_2, Arg.imm 1, ()) } fun p_6 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var hp, Arg.imm 768, ()) } fun p_7 =>
              Expr.load i64 (Arg.var p_7.fst) fun ld_3 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl,
                          args := (Arg.var p_6.fst, Arg.var ld_3, ()) } fun p_8 =>
              Expr.jnz (Arg.var p_8.fst)
                (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                  (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 0, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p_6.fst, Arg.imm 4, ()) } fun p_9 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var h1.frame_trail, Arg.var p_9.fst, ()) } fun p_10 =>
                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var hp, Arg.imm 144, ()) } fun p_11 =>
                 Expr.load i64 (Arg.var p_11.fst) fun ld_4 =>
                 Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                             args := (Arg.var ld_4, ()) } fun p_12 =>
                 Expr.store (Arg.var p_12.fst) (Arg.var p_10.fst)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_6.fst, Arg.imm 4, ()) } fun p_13 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h1.frame_dec, Arg.var p_13.fst, ()) } fun p_14 =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                                args := (Arg.var lit, Arg.imm 1, ()) } fun p_15 =>
                    Expr.store (Arg.var p_15.fst) (Arg.var p_14.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var hp, Arg.imm 160, ()) } fun p_16 =>
                       Expr.store (Arg.var p_6.fst) (Arg.var p_16.fst)
                         (Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                                      args := (Arg.var lit, Arg.imm 1, ()) } fun p_17 =>
                          Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_assign"
                            (Arg.var hp, Arg.var p_17.fst, Arg.imm 4294967295, ()) fun _ =>
                          Expr.call (as := [i64]) (bs := [i64]) "kissat_search_propagate"
                            (Arg.var hp, ()) fun p_18 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                      args := (Arg.var p_18.fst, Arg.imm 2, ()) } fun p_19 =>
                          Expr.jnz (Arg.var p_19.fst)
                            (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                              (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 2, ()))
                            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                         args := (Arg.var p_18.fst, Arg.imm 1, ()) } fun p_20 =>
                             Expr.jnz (Arg.var p_20.fst)
                               (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
                                 (Arg.var hp, Arg.imm 0, ()) fun _ => Expr.ret (Arg.imm 0, ()))
                               (Expr.jump Jbt (Arg.var p_6.fst, ())))))))))) mp1 := by
  have hcl_sub : (h_p1.cur_level - 1#64).toNat = h_f.cur_level.toNat := by rw [hcl_p1]; bv_omega
  refine wp_call_of_spec _ _ (hBt _ mp1 _ X ?_)
  dsimp only [luckyBacktrackSpecWith, vals, Arg.val]
  refine ⟨F0, F_cur, h_p1, ext1, vs_p1, R, luckySparseInvW_toOtfs hinv_p1,
    by rw [hcl_sub, hcl_p1]; bv_omega,
    fun _ => by
      have := hinv_p1.lengths.cur_vars_le
      have := hinv_p1.lengths.trail_end_le
      have := hinv_p1.core.cur_level_le
      rw [hcl_sub]; omega,
    hmp1, ?_⟩
  intro h_b vs_b mb hcfg_b hcv_b hfl_b _ hcl_b _ hbv_b hsp_b _ _ hgu23_b hmb
  have hinv_b : LuckySparseInvW F0 F_cur hp h_b ext1 vs_b := hsp_b hinv_p1
  have hcfg1_b : h1.CfgEq h_b := FullHdr.CfgEq.trans hcfg1_p1 hcfg_b
  have hcv1_b : h_b.cur_vars = h1.cur_vars := hcv_b.trans hcv1_p1
  have hfl1_b : h_b.fuel.toNat ≤ h1.fuel.toNat := by rw [hfl_b]; exact hfl1_p1
  have hv_lt_b : v < h_b.cur_vars.toNat := by rw [hcv_b, hcv_p1]; exact hv_lt
  have hval0_b : vs_b.values[2 * v]?.getD 0#8 = 0#8 := by
    refine scan_backtrack_unassigned hlit_v hte1 htrl1 hlvl1 hcl_lt32 htr1
      (by rw [hcv_p1]; omega) ?_
    intro l hl
    have := hbv_b l hl
    rwa [hcl_sub] at this
  have hmv_b := hinv_b.lengths.max_vars_lt; unfold dimacsBound at hmv_b
  have hte_lt_b : h_b.trail_end.toNat < h_b.cur_vars.toNat :=
    reduceSparse_trail_end_lt_of_unassigned hinv_b.core hv_lt_b hval0_b
  have hcl_le_b := hinv_b.core.cur_level_le
  have hnlvl_le_b : (h_b.cur_level + 1#64).toNat ≤ h_b.max_vars.toNat := by
    have := hinv_b.lengths.cur_vars_le; bv_omega
  have hnlvl_ft_b : (h_b.cur_level + 1#64).toNat < vs_b.frame_trail.length := by
    rw [hinv_b.lengths.frame_trail_len]; omega
  have hnlvl_fd_b : (h_b.cur_level + 1#64).toNat < vs_b.frame_dec.length := by
    rw [hinv_b.lengths.frame_dec_len]; omega
  rw [luckyMem_carve_scan_cfg hcfg1_b] at hmb
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [← luckyMem_carve_scan_cfg hcfg1_b] at hmb
        exact scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_b hcv1_b hfl1_b
          (luckySparseInvW_toOtfs hinv_b) hmb
          (fun r' h' ext' vs' m' hres hgu' hm' =>
            hQ1 r' h' ext' vs' m' hres (hgu'.trans hgu23_b) hm')
    · ftactic =>
        have hfl_ne_b : h_b.fuel ≠ 0#64 := by assumption
        have hfl_sub_b : (h_b.fuel - 1#64).toNat = h_b.fuel.toNat - 1 := bv64_sub1_toNat hfl_ne_b
        let h_b1 := h_b.set_fuel (h_b.fuel - 1#64)
        have hinv_b1 : LuckySparseInvW F0 F_cur hp h_b1 ext1 vs_b :=
          luckySparseInvW_set_fuel hinv_b (h_b.fuel - 1#64)
        have hfl1_b1 : h_b1.fuel.toNat ≤ h1.fuel.toNat := by
          change (h_b.fuel - 1#64).toNat ≤ _; omega
        have hidx_nl_b :
            ((h_b1.cur_level + 1#64) * 4#64).toNat / 4 = (h_b1.cur_level + 1#64).toNat := by
          change ((h_b.cur_level + 1#64) * 4#64).toNat / 4 = (h_b.cur_level + 1#64).toNat
          rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
        have hm_dec_b :=
          scan_frame_dec_mem (h1 := h1) (h_arr := h_b) (h_f := h_b1) (ext := ext1)
            (vs := vs_b) (nlvl := h_b1.cur_level + 1#64) (lit := lit ^^^ 1#32)
            hF hcfg1_b rfl rfl hidx_nl_b (by assumption) (by assumption) (by assumption)
        refine scan_decide_prop_wp hAssign hProp hinv_b1 hv_lt_b hval0_b
          ((bv32_xor1_div2 lit).trans hlit_v) hm_dec_b ?_
        intro r2 _ h_p2 ext2 _ vs_p2 mp2 hcfg_p2 _ hcv_p2 _ hfl_p2 hinv_p2 _ _ _ _ _
          hgu23_p2 hmp2
        have hcfg1_p2 : h1.CfgEq h_p2 := FullHdr.CfgEq.trans hcfg1_b hcfg_p2
        have hcv1_p2 := hcv_p2.trans hcv1_b
        have hfl1_p2 := Nat.le_trans hfl_p2 hfl1_b1
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_p2 hcv1_p2 hfl1_p2
                (luckySparseInvW_toOtfs hinv_p2) hmp2
                (fun r' h' ext' vs' m' hres hgu' hm' =>
                  hQ1 r' h' ext' vs' m' hres (hgu'.trans (hgu23_p2.trans hgu23_b)) hm')
          · ftactic =>
              exact scan_bt0_ret_wp hBt (Or.inl rfl) hcfg1_p2 hcv1_p2 hfl1_p2
                (luckySparseInvW_toOtfs hinv_p2) hmp2
                (fun r' h' ext' vs' m' hres hgu' hm' =>
                  hQ1 r' h' ext' vs' m' hres (hgu'.trans (hgu23_p2.trans hgu23_b)) hm')
          · ftactic =>
              exact ⟨h_p2, ext2, vs_p2, hcfg1_p2, hcv1_p2, hfl1_p2,
                ⟨F_cur, hinv_p2⟩, hgu23_p2.trans hgu23_b, hmp2⟩

public theorem kissat_lucky_scan_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hOrd : Γ.Has "kissat_lucky_order" (luckyOrderCallSpecWith F))
    (hAssign : Γ.Has "kissat_assign" (luckyAssignSpecWith F))
    (hBt : Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith F))
    (hProp : Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith F))
    (hAna : Γ.Has "kissat_analyze" (luckyAnalyzeSpecWith F)) :
    ∀ a m Q X, luckyScanCallSpecWith true F a m Q X →
      Func.wp Γ kissat_lucky_scan_body a m Q X := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hinv0, _, hm0, hQ⟩
  unfold Func.wp kissat_lucky_scan_body
  dsimp only [LuckyMem] at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hOrd _ m _ X ?_)
      dsimp only [luckyOrderCallSpecWith, vals, Arg.val]
      refine ⟨F0, h0, ext0, vs0, R, hinv0, by dsimp only [LuckyMem]; exact hm0, ?_⟩
      intro n h1 vs1 m1 hcfg1 hcv1 hfl1 _ hn_le hinv1 hgu1 hm1
      have hcv01 : h0.cur_vars.toNat = h1.cur_vars.toNat := by rw [← hcv1]
      have hmv := hinv1.choose_spec.lengths.max_vars_lt; unfold dimacsBound at hmv
      have hcv_le0 := hinv1.choose_spec.lengths.cur_vars_le
      rw [luckyMem_carve_scan] at hm1
      sym =>
        fsteps_nogrp
        ftactic =>
          let LoopInv : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
            ∃ (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals),
              idx.toNat ≤ n.toNat ∧ h1.CfgEq h ∧ h.cur_vars = h1.cur_vars ∧
              h.fuel.toNat ≤ h1.fuel.toNat ∧ LuckySparseInv F0 hp h ext vs ∧
              vs.glue_used[23]? = vs1.glue_used[23]? ∧
              (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) ml
          have hQ1 : ∀ (r' : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
              (m' : Mem 64), LuckyScanRes true F0 hp h1 h' ext' vs' r' →
                vs'.glue_used[23]? = vs1.glue_used[23]? →
                (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r', ()) m' := by
            intro r' h' ext' vs' m' hres hgu' hm'
            exact hQ r' h' ext' vs' m'
              { hres with
                cfg_eq := FullHdr.CfgEq.trans hcfg1 hres.cfg_eq
                fuel_le := by rw [← hfl1]; exact hres.fuel_le
                strong_extra := fun hs =>
                  let ⟨hcv', hext'⟩ := hres.strong_extra hs
                  ⟨hcv'.trans hcv1, hext'⟩ }
              (hgu'.trans hgu1) hm'
          refine wp_loop_inv (ts := [i64]) LoopInv (fun (idx, ()) _ => n.toNat - idx.toNat) ?_ ?_
          · intro _ hLoop
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨h1, ext0, vs1, Nat.zero_le _, rfl, rfl, Nat.le_refl _, hinv1, rfl, ?_⟩
                change (LuckyMem hp h1 ext0 vs1 ⋆ F hp h1 ⋆ R) m1
                rw [luckyMem_carve_scan]; exact hm1
          · rintro _ ⟨idx, ⟨⟩⟩ ml
              ⟨h, ext, vs, hidx_le, hcfg, hcv, hfl, ⟨F_cur, hinv⟩, hgu, hml⟩ hLoop
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hidx_lt : idx.toNat < n.toNat := by assumption
                  have hidx1 : (idx + 1#64).toNat = idx.toNat + 1 := by bv_omega
                  refine wp_join_group (ts := [i64])
                    (fun (j, ()) mj => mj = ml ∧ j.toNat < n.toNat) ?_ ?_
                  · rintro _ ⟨j, ⟨⟩⟩ mj ⟨rfl, hj_lt⟩
                    rw [Blocks.get_here]; dsimp only
                    have hmv_eq : h.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hcfg
                    have hj_tr : j.toNat < vs.tarjan_reach.length := by
                      rw [hinv.lengths.tarjan_reach_len, hmv_eq]
                      have : h1.cur_vars.toNat = h0.cur_vars.toNat := by rw [hcv1]
                      omega
                    change (LuckyMem hp h ext vs ⋆ F hp h ⋆ R) mj at hml
                    rw [luckyMem_carve_scan_cfg hcfg] at hml
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ mn =>
                            ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
                              h1.CfgEq h' ∧ h'.cur_vars = h1.cur_vars ∧
                              h'.fuel.toNat ≤ h1.fuel.toNat ∧ LuckySparseInv F0 hp h' ext' vs' ∧
                              vs'.glue_used[23]? = vs1.glue_used[23]? ∧
                              (LuckyMem hp h' ext' vs' ⋆ F hp h' ⋆ R) mn) ?_ ?_
                        · rintro _ ⟨⟩ mn ⟨h', ext', vs', hcfg', hcv', hfl', hinv', hgu', hmn⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic =>
                                exact ⟨h', ext', vs', by bv_omega, hcfg', hcv', hfl', hinv',
                                  hgu', hmn⟩
                        · intro _ hNext
                          have hfl_len : vs.flags.length = h1.max_vars.toNat := by
                            rw [hinv.lengths.flags_len, hmv_eq]
                          have hvl_len : vs.values.length = 2 * h1.max_vars.toNat := by
                            rw [hinv.lengths.values_len, hmv_eq]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [← luckyMem_carve_scan_cfg hcfg] at hml
                                exact scan_bt0_ret_wp hBt (Or.inr rfl) hcfg hcv hfl
                                  (luckySparseInvW_toOtfs hinv) hml
                                  (fun r' h' ext' vs' m' hres hgu' hm' =>
                                    hQ1 r' h' ext' vs' m' hres (hgu'.trans hgu) hm')
                            · ftactic =>
                                have hj_idx_nat :
                                    j.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = j.toNat := by omega
                                have h1_v :
                                    (vs.tarjan_reach[j.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                      rw [hj_idx_nat]; exact hj_tr)).toNat % 2 ^ 64 <
                                      h0.cur_vars.toNat := by assumption
                                simp only [hj_idx_nat] at h1_v
                                let v : BitVec 64 := (vs.tarjan_reach[j.toNat]'hj_tr).setWidth 64
                                have hv_eq : v.toNat = (vs.tarjan_reach[j.toNat]'hj_tr).toNat := by
                                  dsimp only [v]; exact bv32_setWidth64_toNat _
                                have hv_lt : v.toNat < h.cur_vars.toNat := by
                                  have hlt := (vs.tarjan_reach[j.toNat]'hj_tr).isLt
                                  rw [hv_eq, hcv]; omega
                                have hval0 : vs.values[2 * v.toNat]?.getD 0#8 = 0#8 := by
                                  have h_eq : BitVec.signExtend 32
                                      (vs.values[2 * (vs.tarjan_reach[j.toNat * (4 % 2 ^ 64) %
                                        2 ^ 64 / 4]'(by rw [hj_idx_nat]; exact hj_tr)).toNat /
                                        1]'(by simp only [hj_idx_nat]; rw [← hv_eq]; omega)) =
                                      BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0) :=
                                    by assumption
                                  simp only [hj_idx_nat, Nat.div_one, ← hv_eq] at h_eq
                                  have h_eq0 : BitVec.signExtend 32
                                      (vs.values[2 * v.toNat]'(by omega)) = 0#32 := h_eq
                                  rw [bv8_sext32_eq0_iff_all] at h_eq0
                                  have h2v_lt : 2 * v.toNat < vs.values.length := by omega
                                  rw [List.getElem?_eq_getElem h2v_lt, Option.getD_some, h_eq0]
                                have hfl_ne : h.fuel ≠ 0#64 := by assumption
                                have hfl_sub : (h.fuel - 1#64).toNat = h.fuel.toNat - 1 :=
                                  bv64_sub1_toNat hfl_ne
                                let h_f : FullHdr := h.set_fuel (h.fuel - 1#64)
                                have hinv_f : LuckySparseInvW F0 F_cur hp h_f ext vs :=
                                  luckySparseInvW_set_fuel hinv (h.fuel - 1#64)
                                have hfl_f : h_f.fuel.toNat ≤ h1.fuel.toNat := by
                                  change (h.fuel - 1#64).toNat ≤ h1.fuel.toNat; omega
                                refine wp_join_group (ts := [i32])
                                  (fun (lit, ()) mlit =>
                                    lit.toNat / 2 = v.toNat ∧
                                    (Eq (h_f.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                                      array (t := i8) h1.values vs.values ⋆
                                      array (t := i32) h1.flags vs.flags ⋆
                                      array (t := i32) h1.frame_trail vs.frame_trail ⋆
                                      array (t := i32) h1.frame_dec vs.frame_dec ⋆
                                      array (t := i32) h1.tarjan_reach vs.tarjan_reach ⋆
                                      ArrSet h_f luckyScanRestTags vs ⋆ F hp h_f ⋆ R) mlit) ?_ ?_
                                · rintro _ ⟨lit, ⟨⟩⟩ mlit ⟨hlit_v, hmlit⟩
                                  rw [Blocks.get_here]; dsimp only
                                  have hmv_f := hinv_f.lengths.max_vars_lt
                                  unfold dimacsBound at hmv_f
                                  have hte_lt : h_f.trail_end.toNat < h_f.cur_vars.toNat :=
                                    reduceSparse_trail_end_lt_of_unassigned hinv_f.core hv_lt hval0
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
                                        scan_frame_dec_mem (h1 := h1) (h_arr := h_f) (h_f := h_f)
                                          (ext := ext) (vs := vs) (nlvl := h_f.cur_level + 1#64)
                                          (lit := lit) hF hcfg rfl rfl hidx_nl (by assumption)
                                          (by assumption) (by assumption)
                                      refine scan_decide_prop_wp hAssign hProp hinv_f hv_lt hval0
                                        hlit_v hm_dec ?_
                                      intro r1 h_asn1 h_p1 ext1 vs_asn1 vs_p1 mp1 hcfg_p1 hr1
                                        hcv_p1 hcl_p1 hfl_p1 hinv_p1 htr1 hte1 htrl1 hlvl1
                                        hcf_p1 hgu_p1 hmp1
                                      have hcfg1_p1 : h1.CfgEq h_p1 :=
                                        FullHdr.CfgEq.trans hcfg hcfg_p1
                                      have hcv1_p1 : h_p1.cur_vars = h1.cur_vars := hcv_p1.trans hcv
                                      have hfl1_p1 : h_p1.fuel.toNat ≤ h1.fuel.toNat :=
                                        Nat.le_trans hfl_p1 hfl_f
                                      have hgu1' : vs_p1.glue_used[23]? = vs1.glue_used[23]? :=
                                        hgu_p1.trans hgu
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact scan_bt0_ret_wp hBt (Or.inr rfl) hcfg1_p1
                                              hcv1_p1 hfl1_p1 (luckySparseInvW_toOtfs hinv_p1)
                                              hmp1 (fun r' h' ext' vs' m' hres hgu' hm' =>
                                                hQ1 r' h' ext' vs' m' hres (hgu'.trans hgu1') hm')
                                        · ftactic =>
                                            refine wp_join_group (ts := [i64])
                                              (fun _ m_a =>
                                                ∃ (h_a : FullHdr) (ext_a : List (BitVec 64))
                                                  (vs_a : ArrVals),
                                                  h1.CfgEq h_a ∧ h_a.cur_vars = h1.cur_vars ∧
                                                  h_a.fuel.toNat ≤ h1.fuel.toNat ∧
                                                  LuckySparseInv F0 hp h_a ext_a vs_a ∧
                                                  vs_a.glue_used[23]? = vs1.glue_used[23]? ∧
                                                  (LuckyMem hp h_a ext_a vs_a ⋆ F hp h_a ⋆ R) m_a)
                                              ?_ ?_
                                            · rintro _ ⟨_, ⟨⟩⟩ m_a hres
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic => exact hres
                                            · intro _ hAfter1
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hr1_eq : r1 = 1#64 := by assumption
                                                    refine wp_join_group (ts := [i64])
                                                      (fun _ m_a =>
                                                        ∃ (h_a : FullHdr) (ext_a : List (BitVec 64))
                                                          (vs_a : ArrVals),
                                                          h1.CfgEq h_a ∧
                                                          h_a.cur_vars = h1.cur_vars ∧
                                                          h_a.fuel.toNat ≤ h1.fuel.toNat ∧
                                                          LuckySparseInv F0 hp h_a ext_a vs_a ∧
                                                          vs_a.glue_used[23]? = vs1.glue_used[23]? ∧
                                                          (LuckyMem hp h_a ext_a vs_a ⋆
                                                            F hp h_a ⋆ R) m_a) ?_ ?_
                                                    · rintro _ ⟨_, ⟨⟩⟩ m_a hres
                                                      rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic => exact hres
                                                    · intro _ hJbt
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hcl_gt1 :
                                                                1 < h_p1.cur_level.toNat := by
                                                              assumption
                                                            exact scan_flip_branch_wp hF hAssign
                                                              hBt hProp hcfg1_p1 hcv1_p1 hfl1_p1
                                                              hcl_p1 hcl_gt1 hinv_p1 hv_lt hcv_p1
                                                              hlit_v htr1 hte1 htrl1 hlvl1
                                                              (by have := hinv_f.lengths.cur_vars_le
                                                                  omega) hmp1
                                                              (fun r' h' ext' vs' m' hr hgu' hm' =>
                                                                hQ1 r' h' ext' vs' m' hr
                                                                  (hgu'.trans hgu1') hm')
                                                              (fun x ma ⟨ha, ea, va, hca, hcva,
                                                                  hfla, hia, hgua, hma⟩ =>
                                                                hJbt x ma ⟨ha, ea, va, hca, hcva,
                                                                  hfla, hia, hgua.trans hgu1', hma⟩)
                                                        · ftactic =>
                                                            have hcl_le1 :
                                                                h_p1.cur_level.toNat ≤ 1 := by
                                                              have : ¬ 1 < h_p1.cur_level.toNat :=
                                                                by assumption
                                                              omega
                                                            have hcl_eq1 :
                                                                h_p1.cur_level = 1#64 := by
                                                              apply BitVec.eq_of_toNat_eq
                                                              have : h_p1.cur_level.toNat =
                                                                  h_f.cur_level.toNat + 1 := by
                                                                rw [hcl_p1]; bv_omega
                                                              change h_p1.cur_level.toNat = 1
                                                              omega
                                                            exact scan_ana_branch_wp hF hBt hProp
                                                              hAna hcfg1_p1 hcv1_p1 hfl1_p1
                                                              hcl_eq1 hinv_p1 (hcf_p1 hr1_eq)
                                                              hmp1
                                                              (fun r' h' ext' vs' m' hr hgu' hm' =>
                                                                hQ1 r' h' ext' vs' m' hr
                                                                  (hgu'.trans hgu1') hm')
                                                              (fun ho exto vso mo hco hcvo hflo
                                                                hio hguo hmo =>
                                                                hJbt _ mo ⟨ho, exto, vso, hco,
                                                                  hcvo, hflo, hio, hguo.trans hgu1',
                                                                  hmo⟩)
                                                · ftactic =>
                                                    exact ⟨h_p1, ext1, vs_p1, hcfg1_p1, hcv1_p1,
                                                      hfl1_p1, ⟨F_cur, hinv_p1⟩, hgu1', hmp1⟩
                                · intro _ hLit
                                  have hv30 : v.toNat < 2 ^ 30 := by
                                    have hmv_h := hinv.lengths.max_vars_lt
                                    unfold dimacsBound at hmv_h
                                    have := hinv.lengths.cur_vars_le; omega
                                  have hj_idx_bv : (j * 4#64).toNat / 4 = j.toNat := by
                                    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine ⟨?_, ?_⟩
                                        · have he := bv32_lit_bv_even hv30
                                          simp only [hj_idx_bv]
                                          change (BitVec.setWidth 32 (v <<< 1#64)).toNat / 2 =
                                            v.toNat
                                          rw [he]; omega
                                        · rw [← ArrSet.congr_hdr (h := h) (h' := h_f) rfl,
                                            ← hF hp h h_f rfl rfl]
                                          framecalc
                                    · ftactic =>
                                        refine ⟨?_, ?_⟩
                                        · have ho := bv32_lit_bv_odd hv30
                                          simp only [hj_idx_bv]
                                          change ((BitVec.setWidth 32 (v <<< 1#64)) |||
                                            1#32).toNat / 2 = v.toNat
                                          rw [ho]; omega
                                        · rw [← ArrSet.congr_hdr (h := h) (h' := h_f) rfl,
                                            ← hF hp h h_f rfl rfl]
                                          framecalc
                            all_goals ftactic =>
                              rw [← luckyMem_carve_scan_cfg hcfg] at hml
                              exact ⟨h, ext, vs, hcfg, hcv, hfl, ⟨F_cur, hinv⟩, hgu, hml⟩
                  · intro _ hJ
                    refine wp_jnz_bool fwd rfl ?_ ?_
                    · intro _; exact hJ (idx, ()) ml ⟨rfl, hidx_lt⟩
                    · intro _; rw [wp_let_sub_eq, wp_let_sub_eq]
                      exact hJ ((n - 1#64) - idx, ()) ml ⟨rfl, by bv_omega⟩
              · ftactic =>
                  exact hQ1 10#64 h ext vs ml
                    { cfg_eq := hcfg
                      m6 := hinv.m6
                      base_lengths := luckyLengthsOk_toBase hinv.lengths
                      ret_cases := Or.inr (Or.inr (Or.inl rfl))
                      fuel_le := hfl
                      unsat_of_20 := fun h20 => by cases h20
                      on_02 := fun h02 => by rcases h02 with h02 | h02 <;> cases h02
                      on_10 := fun _ => hinv.lengths.extend_len_le
                      strong_extra := fun _ => ⟨hcv, hinv.lengths.extend_len_le⟩ }
                    hgu hml

public theorem kissat_lucky_scan_wp (Γ : Env)
    (hOrd : Γ.Has "kissat_lucky_order" luckyOrderSpec)
    (hAssign : Γ.Has "kissat_assign" luckyAssignSpec)
    (hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec)
    (hAna : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec) :
    ∀ a m Q X, luckyScanSpec a m Q X →
      Func.wp Γ kissat_lucky_scan_body a m Q X :=
  fun a m Q X hs =>
    kissat_lucky_scan_wp_framed Γ luckyEmpFrame (fun _ _ _ _ _ => rfl)
      (fun a' m' Q' X' h' => hOrd a' m' Q' X' (luckyOrderCallSpecWith_of_spec a' m' Q' X' h'))
      hAssign hBt hProp
      (fun a' m' Q' X' h' =>
        hAna a' m' Q' X' (luckyAnalyzeSpecWith_of_spec (fun _ _ _ _ _ => rfl) a' m' Q' X' h'))
      a m Q X (luckyScanSpec_le_luckyScanCallSpecWith a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Lucky
