/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.RoundHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_backbone_round`
(`Proofs.Backbone.kissat_backbone_round`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

private theorem bb_round_nat_idx4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  change n * 4 % 2 ^ 64 / 4 = n
  rw [Nat.mul_comm, Nat.mod_eq_of_lt hn]
  exact Nat.mul_div_right _ (by decide : 0 < 4)

private theorem bb_int8_eq_zero_of_not_pos_neg {v : BitVec 8}
    (h1 : (0#32).slt (BitVec.signExtend 32 v) = false)
    (h2 : (BitVec.signExtend 32 v).slt 0#32 = false) : v = 0#8 := by
  revert v h1 h2; decide

private theorem arrSet_carve_bbRound_bt (h : FullHdr) (vs : ArrVals) :
    ArrSet h bbRoundArrs vs =
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.trail vs.trail ⋆
        (array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.mark vs.mark ⋆
          array (t := i32) h.level vs.level ⋆ array (t := i32) h.reason vs.reason ⋆
          array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs.work_stk2) := by
  rw [arrSet_bbRound]
  simp only [Std.ExtHashMap.sep_assoc]
  congr 1
  rw [← Std.ExtHashMap.sep_assoc (array (t := i32) h.reason vs.reason)
      (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_comm (array (t := i32) h.reason vs.reason)
      (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_assoc]
  rw [← Std.ExtHashMap.sep_assoc (array (t := i32) h.level vs.level)
      (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_comm (array (t := i32) h.level vs.level) (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_assoc]
  rw [← Std.ExtHashMap.sep_assoc (array (t := i8) h.mark vs.mark)
      (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_comm (array (t := i8) h.mark vs.mark) (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_assoc]
  rw [← Std.ExtHashMap.sep_assoc (array (t := i32) h.flags vs.flags)
      (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_comm (array (t := i32) h.flags vs.flags) (array (t := i32) h.trail vs.trail),
    Std.ExtHashMap.sep_assoc]

private theorem kissat_backbone_round_probe_step
    {Γ : Env} (F : BackboneExtraFrame) {RCtx : BbRoundCtx}
    {ABnd : FullHdr → FullHdr → Prop} {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    (hAnalyze : Γ.Has "kissat_backbone_analyze" (bbAnalyzeRoundSpecWith F RCtx ABnd))
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hABnd : ∀ {h0 h_a : FullHdr}, h_a.res_sz = h0.trail_end → ABnd h0 h_a)
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl)
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J_loop : Cont [i64, i64, i64]}
    {F_cur : List (List Nat)} {h0 h_cur : FullHdr} {vs0 vs_cur : ArrVals}
    {R : Mem 64 → Prop} {ucnt keep ci : BitVec 64} {probe : BitVec 32}
    {m1 m_pre : Mem 64} {e_uip : Tup Val [i32] → Expr Val Cont [i64]}
    (hctx : RCtx F_cur h0 vs0)
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hinv_copy : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (ucnt, keep, ci, h_cur, vs_cur) m1)
    (hci_lt : ci.toNat < cand_n.toNat)
    (hpr_nat : probe.toNat < 2 * h0.cur_vars.toNat)
    (hpr_val : vs_cur.values[probe.toNat]?.getD 0#8 = 0#8)
    (hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat)
    (hm_pre :
      let nlvl := h_cur.cur_level + 1#64
      let saved := h_cur.trail_end
      let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
      let vs_p : ArrVals :=
        { vs_cur with
          values := (vs_cur.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 255#8
          level := vs_cur.level.set (probe.toNat / 2) (BitVec.truncate 32 nlvl)
          reason := vs_cur.reason.set (probe.toNat / 2) 4294967295#32
          trail := vs_cur.trail.set saved.toNat probe }
      (Eq (h_pre.toBytes.At hp) ⋆ ArrSet h_pre bbRoundArrs vs_p ⋆ (F hp h0 ⋆ R)) m_pre)
    (hLoop : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      cand_n.toNat - st'.2.2.1.toNat < cand_n.toNat - ci.toNat →
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R) st' m'' →
      J_loop (st'.1, st'.2.1, st'.2.2.1, ()) m'')
    (he_uip : ∀ {uip : BitVec 32} {h_a h_u : FullHdr} {mrk_a : List (BitVec 8)}
      {vs_u : ArrVals} {m_u' : Mem 64},
      uip ≠ 4294967295#32 →
      h_cur.trail_end.toNat < h0.cur_vars.toNat →
      BbRoundLoopHdrRel h0 h_a →
      BbAnalyzePost F_cur h_a uip mrk_a →
      BbRoundLoopHdrRel h0 h_u →
      BbRoundHdrOk h_u vs_u →
      h_u.cur_level.toNat ≤ h0.max_vars.toNat →
      BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
        vs0.values vs0.level vs0.reason vs0.trail
        h_u.trail_end.toNat h_u.cur_level.toNat
        vs_u.values vs_u.level vs_u.reason vs_u.trail →
      (∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8) →
      vs_u.watch_vec = vs_cur.watch_vec →
      vs_u.watch_stk = vs_cur.watch_stk →
      vs_u.work_stk1 = vs_cur.work_stk1 →
      vs_u.work_stk2 = vs_cur.work_stk2 →
      h_u.cur_level = h_cur.cur_level →
      (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs vs_u ⋆ F hp h_u ⋆ R) m_u' →
      wp Γ Q X (e_uip (uip, ())) m_u') :
    wp Γ Q X
      (Expr.call "kissat_backbone_propagate" (as := [i64, i64, .bool]) (bs := [.bool])
        (Arg.var hp, Arg.var h_cur.trail_end, Arg.var stop_early, ()) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
              args := (Arg.var keep, Arg.imm 4, ()) } fun p =>
        Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var h0.work_stk1, Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var probe) (Arg.var p.fst)
          (Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                args := (Arg.var keep, Arg.imm 1, ()) } fun p =>
          Expr.jump J_loop (Arg.var ucnt, Arg.var p.fst,
            Arg.var (ci + 1#64, ()).fst, ())))
        (Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 536, ()) } fun p =>
        Expr.load (Ty.bits 64) (Arg.var p.fst) fun ld =>
        Expr.let_
            { sig := [Ty.bits 64], code := OpCode.trunc 64 32,
              args := (Arg.var ld, ()) } fun p =>
        Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 544, ()) } fun p_1 =>
        Expr.load (Ty.bits 64) (Arg.var p_1.fst) fun ld =>
        Expr.let_
            { sig := [Ty.bits 64], code := OpCode.trunc 64 32,
              args := (Arg.var ld, ()) } fun p_2 =>
        Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 1144, ()) } fun p_3 =>
        Expr.store (t := i64) (Arg.var h0.trail_end) (Arg.var p_3.fst)
          (Expr.call "kissat_backbone_analyze" (as := [i64, i32, i32, i64]) (bs := [i32])
            (Arg.var hp, Arg.var p.fst, Arg.var p_2.fst, Arg.var h_cur.trail_end, ()) fun p =>
          Expr.call "kissat_backbone_backtrack" (as := [i64, i64, i64]) (bs := [])
            (Arg.var hp, Arg.var h_cur.trail_end, Arg.var h_cur.cur_level, ()) fun _ =>
          Expr.let_
              { sig := [Ty.bits 32, Ty.bits 32],
                code := OpCode.cmp CmpOp.eq (Ty.bits 32) Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 4294967295, ()) } fun p_5 =>
          Expr.jnz (Arg.var p_5.fst)
            (Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                  args := (Arg.var keep, Arg.imm 4, ()) } fun p =>
            Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                  args := (Arg.var h0.work_stk1, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i32) (Arg.var probe) (Arg.var p.fst)
              (Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var keep, Arg.imm 1, ()) } fun p =>
              Expr.jump J_loop (Arg.var ucnt, Arg.var p.fst,
                Arg.var (ci + 1#64, ()).fst, ())))
            (e_uip p)))) m_pre := by
  have hinv_c := hinv_copy
  rcases hinv_c with ⟨hrel, hok_copy, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le,
    huc_le, hkp_lt, hrem_lt, huc_ok, _⟩
  have hws1_eq : h_cur.work_stk1 = h0.work_stk1 := by
    rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have hpa := bb_round_probe_assign_ok hpre0 hrel hok_copy hcl_le hbt
    hwv_eq hws_eq hpr_nat hpr_val hnlvl_le
  rcases hpa with ⟨hsav_cv, hsav1, hnl1, hsav_trl, hrel_pre, hok_pre, hpre_p,
    hseg, hrsn_sav, hpref⟩
  have hcv_eq : h_cur.cur_vars = h0.cur_vars := by
    rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have hmv_eq : h_cur.max_vars = h0.max_vars := by
    rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have hmv_bnd0 : h0.max_vars.toNat < 2 * 2 ^ 28 := by
    have := hok_copy.max_vars_lt; dsimp only [Ref.dimacsBound] at this; rw [← hmv_eq]; exact this
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    have := hok_copy.cur_vars_le; rw [← hcv_eq, ← hmv_eq]; exact this
  have hcand_le := hpre0.cand_le
  have hkp_mul : (keep * 4#64).toNat / 4 = keep.toNat :=
    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
  have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
    Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
  let nlvl := h_cur.cur_level + 1#64
  let saved := h_cur.trail_end
  let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
  let vals_p := (vs_cur.values.set probe.toNat 1#8).set (probe.toNat ^^^ 1) 255#8
  let lvl_p := vs_cur.level.set (probe.toNat / 2) (BitVec.truncate 32 nlvl)
  let rsns_p := vs_cur.reason.set (probe.toNat / 2) 4294967295#32
  let trl_p := vs_cur.trail.set saved.toNat probe
  let vs_p : ArrVals :=
    { vs_cur with values := vals_p, level := lvl_p, reason := rsns_p, trail := trl_p }
  have hm_pre' : (Eq (h_pre.At hp) ⋆ ArrSet h_pre bbRoundArrs vs_p ⋆ F hp h_pre ⋆ R) m_pre := by
    rw [← hF hrel_pre.to_hdrFrame]
    dsimp only [FullHdr.At, Arg.val, h_pre, vs_p, vals_p, lvl_p, rsns_p, trl_p, nlvl, saved]
      at hm_pre ⊢
    simpa only [← Std.ExtHashMap.sep_assoc] using hm_pre
  apply wp_call_of_spec
  apply hProp
  refine ⟨F_cur, h0, h_pre, vs0, vs_p, h0.trail_end.toNat, nlvl.toNat,
    vs0.values, vs0.level, vs0.reason, vs0.trail, R, hpre_p, hok_pre.arrs_ok,
    ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_pre,
      (by have hmv_p : h_pre.max_vars = h0.max_vars :=
            congrArg FullHdrCfg.max_vars hrel_pre.to_cfgEq
          rw [hmv_p]; exact hmrk),
      hwv_eq, hws_eq⟩,
    rfl, rfl, rfl, rfl, rfl, hm_pre', ?_⟩
  intro ok h_p vs_p' m_p' hpost_p hm_p'
  have hpp_hdr := hpost_p.hdr_eq
  rcases hpp_hdr with ⟨te', c0', c1', asz', st', hhp_eq⟩
  have hrel_p : BbRoundLoopHdrRel h0 h_p := hrel_pre.of_prop hpost_p.hdr_eq
  dsimp only [Arg.val] at hm_p'
  cases ok
  · apply wp_jnz_false rfl
    have ha_pa := bb_round_pre_analyze hrel_pre hok_pre rfl hmrk
      (by dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level]; rw [hsav1]; exact hseg)
      hrsn_sav hbt.saved0_le
      (by dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level]; rw [hsav1]; omega)
      (by dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level]; rw [hnl1]; omega)
      hpost_p
    rcases ha_pa with ⟨hrel_a, ha_pre⟩
    let h_a := h_p.set_res_sz h0.trail_end
    have hcfg_pa : h_p.CfgEq h_a := by dsimp only [h_a]; cases h_p; rfl
    have hfr_pa : BbHdrFrame h_p h_a := by
      dsimp only [h_a]; cases h_p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmv_pa : h_p.max_vars = h_a.max_vars := congrArg FullHdrCfg.max_vars hcfg_pa
    have hwc_pa : h_p.wcap = h_a.wcap := congrArg FullHdrCfg.wcap hcfg_pa
    have hmv_pp : h_p.max_vars = h_pre.max_vars := by rw [hhp_eq]; cases h_pre; rfl
    have hmv_a_eq : h_a.max_vars.toNat = h_pre.max_vars.toNat := by rw [← hmv_pa, hmv_pp]
    have hlen_a : ArrLensOk h_a bbRoundArrs vs_p' := fun t ht => by
      rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩
      have hop : ∀ a ∈ bbPropArrs,
          (vs_p'.get a).length = expectedArrLen h_p a := hpost_p.hdr_ok.arrs_ok
      have hopre : ∀ a ∈ bbRoundArrs,
          (vs_p.get a).length = expectedArrLen h_pre a := hok_pre.arrs_ok
      dsimp only [ArrVals.get, expectedArrLen] at hop hopre ⊢
      simp only [bbRoundArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [← hmv_pa] using hop .values (by decide)
      · change vs_p'.flags.length = h_a.max_vars.toNat
        rw [hvp, hmv_a_eq]; exact hopre .flags (by decide)
      · change vs_p'.mark.length = h_a.max_vars.toNat
        rw [hvp, hmv_a_eq]; exact hopre .mark (by decide)
      · simpa only [← hmv_pa] using hop .level (by decide)
      · simpa only [← hmv_pa] using hop .reason (by decide)
      · simpa only [← hmv_pa] using hop .trail (by decide)
      · simpa only [← hmv_pa] using hop .watch_vec (by decide)
      · simpa only [← hwc_pa] using hop .watch_stk (by decide)
      · change vs_p'.work_stk1.length = 2 * h_a.max_vars.toNat
        rw [hvp, hmv_a_eq]; exact hopre .work_stk1 (by decide)
      · change vs_p'.work_stk2.length = 2 * h_a.max_vars.toNat
        rw [hvp, hmv_a_eq]; exact hopre .work_stk2 (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m_res hm_res
        have ha_cv : h_a.cur_vars = h0.cur_vars := hrel_a.cur_vars
        have ha_mv : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
        have hbt_a : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat nlvl.toNat
            vs0.values vs0.level vs0.reason vs0.trail
            h_a.trail_end.toNat h_a.cur_level.toNat
            vs_p'.values vs_p'.level vs_p'.reason vs_p'.trail := by
          have ha_cl : h_a.cur_level = h_pre.cur_level := by
            rw [show h_a = h_p.set_res_sz h0.trail_end from rfl, hhp_eq]; cases h_pre; rfl
          have ha_te : h_a.trail_end = h_p.trail_end := rfl
          rw [ha_cl, ha_te, ← hrel_pre.cur_vars]; exact hpost_p.trail_inv
        have hmrk_p' : ∀ v < h_a.max_vars.toNat, vs_p'.mark[v]?.getD 0#8 = 0#8 := by
          rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩
          rw [ha_mv, hvp]; exact hmrk
        have hwv_p' : vs_p'.watch_vec = vs0.watch_vec := by
          rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [hvp]; exact hwv_eq
        have hws_p' : vs_p'.watch_stk = vs0.watch_stk := by
          rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩; rw [hvp]; exact hws_eq
        apply wp_call_of_spec
        apply hAnalyze
        refine ⟨F_cur, h0, h_a, vs0, vs_p', nlvl.toNat, R, ha_pre, hlen_a,
          ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_a,
            hmrk_p', hwv_p', hws_p'⟩, hABnd rfl, hbt_a, ?_, ?_⟩
        · have hfa : F hp h_a = F hp h_p := (hF hfr_pa).symm
          have ha_as : ArrSet h_a bbRoundArrs vs_p' = ArrSet h_p bbRoundArrs vs_p' := rfl
          dsimp only [Arg.var, Arg.val]
          rw [ha_as, hfa]
          change (Eq ((h_p.set_res_sz h0.trail_end).toBytes.At hp) ⋆ ArrSet h_p bbRoundArrs vs_p' ⋆
            F hp h_p ⋆ R) m_res
          simpa only [Std.ExtHashMap.sep_assoc] using hm_res
        · intro uip mrk_a m_a' hpost_a hm_a'
          let vs_a := { vs_p' with mark := mrk_a }
          have hmv_a0 : h_a.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrel_a.to_cfgEq
          have hmv_0p : h0.max_vars = h_p.max_vars := by
            rw [← hmv_a0]; exact hmv_pa.symm
          have hlen_ua : ArrLensOk h_a bbRoundArrs vs_a := fun t ht => by
            by_cases hm_eq : t = .mark
            · subst hm_eq
              dsimp only [ArrVals.get, expectedArrLen, vs_a]
              exact hpost_a.mrk_len
            · simp only [bbRoundArrs, List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hlen_a .values (by decide)
              · exact hlen_a .flags (by decide)
              · exact absurd rfl hm_eq
              · exact hlen_a .level (by decide)
              · exact hlen_a .reason (by decide)
              · exact hlen_a .trail (by decide)
              · exact hlen_a .watch_vec (by decide)
              · exact hlen_a .watch_stk (by decide)
              · exact hlen_a .work_stk1 (by decide)
              · exact hlen_a .work_stk2 (by decide)
          dsimp only [Arg.val] at hm_a'
          apply wp_call_of_spec
          apply hUnwind
          refine ⟨F_cur, h0, h_a, vs0, vs_a, nlvl.toNat, R, ?_, hlen_ua,
            ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_a,
              hpost_a.mrk_zero, hwv_p', hws_p'⟩,
            hbt_a, hbt.saved0_le, (by dsimp only [nlvl, Arg.val]; rw [hnl1]; omega),
            hUBnd (by
              rw [hmv_a0]; have h1 := hnlvl_le; dsimp only [Arg.val]; rw [hnl1] at h1; omega),
            fun i hi => by
              dsimp only [Arg.val] at hi
              have hlt_pre : i < h_pre.trail_end.toNat := by
                rw [show h_pre.trail_end = h_cur.trail_end + 1#64 from rfl, hsav1]; omega
              have hti : vs_a.trail[i]? = vs_cur.trail[i]? := by
                change vs_p'.trail[i]? = vs_cur.trail[i]?
                rw [hpost_p.trl_prefix i hlt_pre, (hpref i hi).1]
              have hli : vs_a.level[(vs_a.trail[i]?.getD 0#32).toNat / 2]? =
                  vs_cur.level[(vs_cur.trail[i]?.getD 0#32).toNat / 2]? := by
                rw [hti]; change vs_p'.level[(vs_cur.trail[i]?.getD 0#32).toNat / 2]? = _
                have hl_p := (hpost_p.lvl_rsn_prefix i hlt_pre).1
                rw [(hpref i hi).1] at hl_p
                exact hl_p.trans (hpref i hi).2
              rw [hli]; exact hbt.lvl_le_max i hi,
            ?_, ?_⟩
          · have hpok := hpost_p.hdr_ok
            have hptrl := hpost_p.trail_inv
            have hpmv_bnd : h_p.max_vars.toNat < 2 * 2 ^ 28 := hpok.max_vars_lt
            have hpcv_le : h_p.cur_vars.toNat ≤ h_p.max_vars.toNat := hpok.cur_vars_le
            have hpte_le : h_p.trail_end.toNat ≤ h_p.max_vars.toNat := hpok.trail_end_le
            have htrl_len' : vs_p'.trail.length = h_p.max_vars.toNat := by
              have := hpok.arrs_ok .trail (by decide)
              dsimp only [ArrVals.get, Dense.expectedArrLen] at this
              exact this
            have hvals_len' : vs_p'.values.length = 2 * h_p.max_vars.toNat := by
              have := hpok.arrs_ok .values (by decide)
              dsimp only [ArrVals.get, Dense.expectedArrLen] at this
              exact this
            have hte_mono' := hpost_p.te_mono
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [show h_a.trail_end = h_p.trail_end from rfl]
              rw [show h_pre.trail_end = h_cur.trail_end + 1#64 from rfl, hsav1] at hte_mono'
              dsimp only [Arg.val]
              omega
            · rw [show h_a.trail_end = h_p.trail_end from rfl]
              change h_p.trail_end.toNat ≤ vs_p'.trail.length
              rw [htrl_len']; exact hpte_le
            · change vs_p'.trail.length < 2 ^ 62; rw [htrl_len']; omega
            · change vs_p'.values.length < 2 ^ 62; rw [hvals_len']; omega
            · intro i _ hi
              have hlt := hptrl.trl_lits_lt i hi
              dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level,
                h_pre, nlvl, saved] at hlt
              have hcv_p : h_cur.cur_vars = h_p.cur_vars := by rw [hhp_eq]; rfl
              let l := (vs_a.trail[i]?.getD 0#32).toNat
              have hl_lt : l < 2 * h_p.cur_vars.toNat := by
                dsimp only [l, vs_a]; rw [← hcv_p]; exact hlt
              have hxor_lt : l ^^^ 1 < 2 * h_p.cur_vars.toNat := by
                have hdiv : (l ^^^ 1) / 2 = l / 2 := by
                  rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
                    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
                  simp
                omega
              change l < vs_a.values.length ∧ l ^^^ 1 < vs_a.values.length
              rw [show vs_a.values.length = 2 * h_p.max_vars.toNat from hvals_len']
              omega
          · dsimp only [Arg.var, FullHdr.At]; exact hm_a'
          · intro vals_u m_u' _ huv hm_u'
            let h_u := (h_a.set_trail_end saved).set_cur_level h_cur.cur_level
            let vs_u : ArrVals := { vs_a with values := vals_u }
            have hm_u'' : (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs vs_u ⋆ F hp h_u ⋆
                R) m_u' := by
              dsimp only [Arg.val, FullHdr.At, h_u, vs_u, saved] at hm_u' ⊢
              exact hm_u'
            clear hm_u'
            have huw_res := bb_round_after_analyze_unwind hpre0 hrel_a hrel hok_copy hcl_le
              hok_pre hbt hpref
              (by dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level]
                  rw [hsav1]; omega)
              hnl1 hcv_eq rfl rfl rfl rfl rfl hpost_p hpost_a rfl huv
            rcases huw_res with ⟨hrel_u, hok_u, hcl_u, hbt_u, hmrk_u,
              hwv_u, hws_u, hfl_u, hws1_u, hws2_u⟩
            have huws1 : h_u.work_stk1 = h0.work_stk1 := by
              rcases hrel_u with ⟨_, _, _, _, _, _, _, heq⟩; dsimp only [h_u]; rw [heq]; rfl
            by_cases huip : uip = 4294967295#32
            · subst huip
              have hm_u_arr := hm_u''
              rw [arrSet_bbRound, huws1] at hm_u_arr
              simp only [Std.ExtHashMap.sep_assoc] at hm_u_arr
              clear hm_u''
              have hkp_w : (keep * 4#64).toNat / 4 < vs_u.work_stk1.length := by
                have hwl := hok_u.arrs_ok .work_stk1 (by decide)
                dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
                change vs_u.work_stk1.length = 2 * h_u.max_vars.toNat at hwl
                have humv : h_u.max_vars = h0.max_vars := by
                  rcases hrel_u with ⟨_, _, _, _, _, _, _, heq⟩; dsimp only [h_u]; rw [heq]; rfl
                rw [hkp_mul, hwl, humv]
                omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hm_u_arr
                    rename_i m_ff pk_ff hpk_eq _ hm_ff_raw
                    rw [hpk_eq] at hm_ff_raw
                    let ws1_ff := vs_u.work_stk1.set keep.toNat probe
                    have hm_ff : (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs
                        { vs_u with work_stk1 := ws1_ff } ⋆ (F hp h0 ⋆ R)) m_ff := by
                      rw [hF hrel_u.to_hdrFrame, arrSet_bbRound, huws1]
                      simp only [Std.ExtHashMap.sep_assoc, ws1_ff, ← hkp_mul]
                      exact hm_ff_raw
                    have hinv_ff := bb_round_uip_ff_inv hpre0 hrel_u hok_u hcl_u hbt_u hmrk_u
                      (hwv_u.trans hwv_eq) (hws_u.trans hws_eq) hkp_le hci_lt huc_le
                      (fun i hi => by rw [hws1_u]; exact hkp_lt i hi)
                      (fun i hi1 hi2 => by rw [hws1_u]; exact hrem_lt i hi1 hi2)
                      (fun i hi => by rw [hws2_u]; exact huc_ok i hi) hpr_nat hm_ff
                    exact hLoop (ucnt, keep + 1#64, ci + 1#64, h_u,
                      { vs_u with work_stk1 := ws1_ff }) m_ff
                      (by dsimp only; rw [hci1]; omega) hinv_ff
            · rw [wp_let]
              apply wp_jnz_false (by
                dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool, Arg.val]
                exact decide_eq_false huip)
              exact he_uip huip hsav_cv hrel_a hpost_a hrel_u hok_u hcl_u hbt_u hmrk_u
                hwv_u hws_u hws1_u hws2_u rfl hm_u''
  · apply wp_jnz_true rfl
    have hm_p'' : (Eq (h_p.At hp) ⋆ ArrSet h_p bbRoundArrs vs_p' ⋆ (F hp h0 ⋆ R)) m_p' := by
      rw [hF hrel_p.to_hdrFrame]; simpa only [Std.ExtHashMap.sep_assoc] using hm_p'
    have hinv_p' := bb_round_prop_true_inv (hp := hp) (R := F hp h0 ⋆ R) hpre0 hinv_copy
      hci_lt hrel_pre hok_pre hnl1 hnlvl_le rfl rfl rfl rfl rfl rfl hpost_p hm_p''
    have hp_ws1 : h_p.work_stk1 = h0.work_stk1 := by
      rcases hrel_p with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
    have hp_mv : h_p.max_vars = h0.max_vars := by
      rcases hrel_p with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
    have hkp_w : (keep * 4#64).toNat / 4 < vs_p'.work_stk1.length := by
      have hwl := hinv_p'.2.1.arrs_ok .work_stk1 (by decide)
      dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
      change vs_p'.work_stk1.length = 2 * h_p.max_vars.toNat at hwl
      rw [hkp_mul, hwl, hp_mv]; omega
    rw [arrSet_bbRound, hp_ws1] at hm_p''
    simp only [Std.ExtHashMap.sep_assoc] at hm_p''
    sym =>
      fsteps_nogrp
      ftactic =>
        clear hm_p''
        rename_i m_pk _ hpk_eq _ hm_pk_raw
        rw [hpk_eq] at hm_pk_raw
        let ws1_pk := vs_p'.work_stk1.set keep.toNat probe
        have hm_pk : (Eq (h_p.toBytes.At hp) ⋆ ArrSet h_p bbRoundArrs
            { vs_p' with work_stk1 := ws1_pk } ⋆ (F hp h0 ⋆ R)) m_pk := by
          rw [arrSet_bbRound, hp_ws1]
          simp only [Std.ExtHashMap.sep_assoc, ws1_pk, ← hkp_mul]
          exact hm_pk_raw
        rcases hinv_p' with ⟨_, hok_p, hcl_p, hbt_p, hmrk_p, hwv_p, hws_p, _, _, huc_le_p,
          hkp_lt_p, _, huc_ok_p, _⟩
        have hws1_len_p : vs_p'.work_stk1.length = 2 * h_p.max_vars.toNat :=
          hok_p.arrs_ok .work_stk1 (by decide)
        have hkp_ws1_p : keep.toNat < vs_p'.work_stk1.length := by rw [hws1_len_p, hp_mv]; omega
        obtain ⟨hk1, hk2⟩ := bb_round_ws1_keep hkp_ws1_p hkp_le hpr_nat hkp_lt_p
          (fun i hi1 hi2 => by
            rcases hpost_p.arrs_eq with ⟨_, _, _, _, hvp⟩
            rw [hvp]; exact hrem_lt i hi1 hi2)
        have hkp1 : (keep + 1#64).toNat = keep.toNat + 1 :=
          Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
        have hinv_pk : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
            (ucnt, keep + 1#64, ci + 1#64, h_p, { vs_p' with work_stk1 := ws1_pk }) m_pk :=
          ⟨hrel_p, bb_round_arr_set_ws1 ws1_pk (by simp [ws1_pk, hws1_len_p]) hok_p,
           hcl_p, hbt_p, hmrk_p, hwv_p, hws_p, by rw [hkp1, hci1]; omega,
           by rw [hci1]; omega, huc_le_p, by simpa only [hkp1] using hk1,
           by simpa only [hci1] using hk2, huc_ok_p, hm_pk⟩
        exact hLoop (ucnt, keep + 1#64, ci + 1#64, h_p,
          { vs_p' with work_stk1 := ws1_pk }) m_pk (by dsimp only; rw [hci1]; omega) hinv_pk

private theorem kissat_backbone_round_uip_bnds
    {F_cur : List (List Nat)} {h0 h_u : FullHdr} {vs0 vs_u : ArrVals}
    {cand_n : BitVec 64} {uip : BitVec 32} {ws2' : List (BitVec 32)}
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (h0_cv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (h0_mv_lt : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hok_u : BbRoundHdrOk h_u vs_u)
    (hok_u2 : BbRoundHdrOk h_u { vs_u with work_stk2 := ws2' })
    (hcl_u : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail h_u.trail_end.toNat h_u.cur_level.toNat
      vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hwv_u : vs_u.watch_vec = vs0.watch_vec)
    (hws_u : vs_u.watch_stk = vs0.watch_stk)
    (huip_lt0 : uip.toNat < 2 * h0.cur_vars.toNat)
    (hnu_lt : (uip ^^^ 1#32).toNat < 2 * h0.cur_vars.toNat)
    (hnu_val : vs_u.values[(uip ^^^ 1#32).toNat]?.getD 0#8 = 0#8)
    (hnu_ent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause [(uip ^^^ 1#32).toNat])) :
    let not_uip := uip ^^^ 1#32
    let h_pre2 := h_u.set_trail_end (h_u.trail_end + 1#64)
    let vs_p2 : ArrVals :=
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set not_uip.toNat 1#8).set (not_uip.toNat ^^^ 1) 255#8
        level := vs_u.level.set (not_uip.toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set (not_uip.toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat not_uip }
    h_u.trail_end.toNat < h0.cur_vars.toNat ∧
    h_u.trail_end.toNat < h_u.max_vars.toNat ∧
    (h_u.trail_end + 1#64).toNat = h_u.trail_end.toNat + 1 ∧
    h_u.trail_end.toNat < vs_u.trail.length ∧
    BbRoundLoopHdrRel h0 h_pre2 ∧
    BbRoundHdrOk h_pre2 vs_p2 ∧
    BbPropPre F_cur h_pre2 vs_p2 h_u.trail_end.toNat h0.trail_end.toNat
      h_u.cur_level.toNat vs0.values vs0.level vs0.reason vs0.trail ∧
    (BitVec.setWidth 64 uip).toNat / 1 < vs_u.values.length ∧
    (not_uip >>> 1#32).toNat = not_uip.toNat / 2 ∧
    (BitVec.setWidth 64 ((uip ^^^ 1#32) >>> 1#32) * 4#64).toNat / 4 <
      vs_u.level.length ∧
    (BitVec.setWidth 64 ((uip ^^^ 1#32) >>> 1#32) * 4#64).toNat / 4 <
      vs_u.reason.length ∧
    (h_u.trail_end * 4#64).toNat / 4 = h_u.trail_end.toNat ∧
    (h_u.trail_end * 4#64).toNat / 4 < vs_u.trail.length := by
  have humv : h_u.max_vars = h0.max_vars := by
    rcases hrel_u with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have hass := bb_round_uip_assign_ok hpre0 hrel_u hok_u2 hcl_u hbt_u
    hwv_u hws_u hnu_lt hnu_val hnu_ent
  rcases hass with ⟨hte_cv, hte_mv, hte1, hte_trl, hrel_p2, hok_p2, hprop_pre⟩
  have huip_len2 : (BitVec.setWidth 64 uip).toNat / 1 < vs_u.values.length := by
    rw [Nat.div_one, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := uip.isLt; omega)]
    have hwl := hok_u.arrs_ok .values (by decide)
    dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
    rw [humv] at hwl
    change vs_u.values.length = 2 * h0.max_vars.toNat at hwl
    omega
  have hshr : ((uip ^^^ 1#32) >>> 1#32).toNat = (uip ^^^ 1#32).toNat / 2 :=
    Lib.BvIndex.bv32_lshr1_toNat _
  have hdiv_lt : ((uip ^^^ 1#32) >>> 1#32).toNat < h0.max_vars.toNat := by
    rw [hshr]; omega
  have hmul_div :
      (BitVec.setWidth 64 ((uip ^^^ 1#32) >>> 1#32) * 4#64).toNat / 4 =
      (uip ^^^ 1#32).toNat / 2 := by
    rw [Lib.BvIndex.bv64_mul4_div4 (by rw [Lib.BvIndex.bv32_zext64_toNat]; pruned_omega),
      Lib.BvIndex.bv32_zext64_toNat, hshr]
  have hlvl_len :
      (BitVec.setWidth 64 ((uip ^^^ 1#32) >>> 1#32) * 4#64).toNat / 4 <
      vs_u.level.length := by
    have hwl := hok_u.arrs_ok .level (by decide)
    dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
    rw [humv] at hwl
    change vs_u.level.length = h0.max_vars.toNat at hwl
    rw [hmul_div, hwl]; rw [hshr] at hdiv_lt; exact hdiv_lt
  have hrsn_len :
      (BitVec.setWidth 64 ((uip ^^^ 1#32) >>> 1#32) * 4#64).toNat / 4 <
      vs_u.reason.length := by
    have hwl := hok_u.arrs_ok .reason (by decide)
    dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
    rw [humv] at hwl
    change vs_u.reason.length = h0.max_vars.toNat at hwl
    rw [hmul_div, hwl]; rw [hshr] at hdiv_lt; exact hdiv_lt
  have hte_mul : (h_u.trail_end * 4#64).toNat / 4 = h_u.trail_end.toNat :=
    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
  have htrl_len : (h_u.trail_end * 4#64).toNat / 4 < vs_u.trail.length := by
    rw [hte_mul]; exact hte_trl
  exact ⟨hte_cv, hte_mv, hte1, hte_trl, hrel_p2, hok_p2, hprop_pre, huip_len2, hshr,
    hlvl_len, hrsn_len, hte_mul, htrl_len⟩

private theorem kissat_backbone_round_uip_prop_step {Γ : Env} (F : BackboneExtraFrame)
    {RCtx : BbRoundCtx}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64, i64, Ty.bool]} {J_in : Cont [Ty.bool]}
    {F_cur : List (List Nat)} {h0 h_cur h_u : FullHdr} {vs0 vs_u : ArrVals}
    {R : Mem 64 → Prop} {ucnt' keep ci : BitVec 64} {uip : BitVec 32}
    {ws2' pk2 pk1 pkt : List (BitVec 32)} {pk4b pk3b : List (BitVec 8)}
    {m_p' : Mem 64}
    (hctx : RCtx F_cur h0 vs0)
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hcl_u : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv_eq : vs_u.watch_vec = vs0.watch_vec)
    (hws_eq : vs_u.watch_stk = vs0.watch_stk)
    (hkp_le : keep.toNat ≤ ci.toNat)
    (hci_lt : ci.toNat < cand_n.toNat)
    (huc'_le : ucnt'.toNat ≤ 2 * h0.cur_vars.toNat)
    (hkp_lt : ∀ i, i < keep.toNat → (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hrem_lt : ∀ i, ci.toNat ≤ i → i < cand_n.toNat →
      (vs_u.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (huc'_ok : ∀ i, i < ucnt'.toNat →
      (ws2'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [(ws2'[i]?.getD 0#32).toNat]))
    (hrel_p2 : BbRoundLoopHdrRel h0 (h_u.set_trail_end (h_u.trail_end + 1#64)))
    (hok_p2 : BbRoundHdrOk (h_u.set_trail_end (h_u.trail_end + 1#64))
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set (uip ^^^ 1#32).toNat 1#8).set
          ((uip ^^^ 1#32).toNat ^^^ 1) 255#8
        level := vs_u.level.set ((uip ^^^ 1#32).toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set ((uip ^^^ 1#32).toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat (uip ^^^ 1#32) })
    (hprop_pre : BbPropPre F_cur (h_u.set_trail_end (h_u.trail_end + 1#64))
      { vs_u with
        work_stk2 := ws2'
        values := (vs_u.values.set (uip ^^^ 1#32).toNat 1#8).set
          ((uip ^^^ 1#32).toNat ^^^ 1) 255#8
        level := vs_u.level.set ((uip ^^^ 1#32).toNat / 2) (BitVec.truncate 32 h_u.cur_level)
        reason := vs_u.reason.set ((uip ^^^ 1#32).toNat / 2) 4294967295#32
        trail := vs_u.trail.set h_u.trail_end.toNat (uip ^^^ 1#32) }
      h_u.trail_end.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail)
    (hcl_eq : h_u.cur_level = h_cur.cur_level)
    (hshr : ((uip ^^^ 1#32) >>> 1).toNat = (uip ^^^ 1#32).toNat / 2)
    (hte_mul : (h_u.trail_end * 4#64).toNat / 4 = h_u.trail_end.toNat)
    (hpk4 : pk4b = vs_u.values.set (uip ^^^ 1#32).toNat 1#8)
    (hpk3 : pk3b = pk4b.set uip.toNat 255#8)
    (hpk2 : pk2 = vs_u.level.set ((uip ^^^ 1#32) >>> 1).toNat
      (BitVec.setWidth 32 h_cur.cur_level))
    (hpk1 : pk1 = vs_u.reason.set ((uip ^^^ 1#32) >>> 1).toNat 4294967295#32)
    (hpkt : pkt = vs_u.trail.set ((h_u.trail_end * 4#64).toNat / 4) (uip ^^^ 1#32))
    (hm_p' : (Eq ((h_u.set_trail_end (h_u.trail_end + 1#64)).toBytes.At hp) ⋆
      array (t := i8) h0.values pk3b ⋆ array (t := i32) h_u.flags vs_u.flags ⋆
      array (t := i8) h_u.mark vs_u.mark ⋆ array (t := i32) h0.level pk2 ⋆
      array (t := i32) h0.reason pk1 ⋆ array (t := i32) h0.trail pkt ⋆
      array (t := i32) h_u.watch_vec vs_u.watch_vec ⋆
      array (t := i32) h_u.watch_stk vs_u.watch_stk ⋆
      array (t := i32) h_u.work_stk1 vs_u.work_stk1 ⋆
      array (t := i32) h_u.work_stk2 ws2' ⋆ (F hp h_u ⋆ R)) m_p')
    (hJ : ∀ (st : BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m' →
      J (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m')
    (hJ_in : ∀ (st : Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (ucnt', keep, ci + 1#64, st.2.1, st.2.2) m' →
      J_in (st.1, ()) m') :
    wp Γ Q X
      (Expr.call "kissat_backbone_propagate" (as := [i64, i64, .bool]) (bs := [.bool])
        (Arg.var hp, Arg.var h_u.trail_end, Arg.var stop_early, ()) fun p_36 =>
      Expr.jnz (Arg.var p_36.fst)
        (Expr.jump J_in (Arg.imm false, ()))
        (Expr.jump J (Arg.var ucnt', Arg.var keep, Arg.var (ci + 1#64, ()).fst,
          Arg.imm true, ()))) m_p' := by
  have hrel_u_f : h_u.values = h0.values ∧ h_u.level = h0.level ∧ h_u.reason = h0.reason ∧
      h_u.trail = h0.trail := by
    rcases hrel_u with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hrel_u_f with ⟨hu_vals, hu_lvl, hu_rsn, hu_trl⟩
  let not_uip := uip ^^^ 1#32
  let vs_u2 : ArrVals := { vs_u with work_stk2 := ws2' }
  let h_pre2 := h_u.set_trail_end (h_u.trail_end + 1#64)
  let vs_p2 : ArrVals :=
    { vs_u2 with
      values := (vs_u.values.set not_uip.toNat 1#8).set (not_uip.toNat ^^^ 1) 255#8
      level := vs_u.level.set (not_uip.toNat / 2) (BitVec.truncate 32 h_u.cur_level)
      reason := vs_u.reason.set (not_uip.toNat / 2) 4294967295#32
      trail := vs_u.trail.set h_u.trail_end.toNat not_uip }
  have hnxor1 : not_uip.toNat ^^^ 1 = uip.toNat := by
    show (uip ^^^ 1#32).toNat ^^^ (1#32).toNat = uip.toNat
    rw [← BitVec.toNat_xor]; simp [BitVec.xor_assoc]
  have hpk3_eq : pk3b = (vs_u.values.set not_uip.toNat 1#8).set
      (not_uip.toNat ^^^ 1) 255#8 := by
    rw [hpk3, hpk4, hnxor1]
  have hpk2_eq : pk2 = vs_u.level.set (not_uip.toNat / 2)
      (BitVec.truncate 32 h_u.cur_level) := by
    rw [hpk2, hshr, hcl_eq]
  have hpk1_eq : pk1 = vs_u.reason.set (not_uip.toNat / 2) 4294967295#32 := by
    rw [hpk1, hshr]
  have hpkt_eq : pkt = vs_u.trail.set h_u.trail_end.toNat not_uip := by
    rw [hpkt, hte_mul]
  have hfr_up2 : BbHdrFrame h_u h_pre2 := by
    dsimp only [h_pre2]; cases h_u; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm_prop : (Eq (h_pre2.At hp) ⋆ ArrSet h_pre2 bbRoundArrs vs_p2 ⋆ F hp h_pre2 ⋆ R) m_p' := by
    rw [arrSet_bbRound, ← hF hfr_up2]
    dsimp only [FullHdr.At, h_pre2]
    rw [show (h_u.set_trail_end (h_u.trail_end + 1#64)).values = h0.values from hu_vals,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).level = h0.level from hu_lvl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).reason = h0.reason from hu_rsn,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).trail = h0.trail from hu_trl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).flags = h_u.flags from rfl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).mark = h_u.mark from rfl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).watch_vec = h_u.watch_vec from rfl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).watch_stk = h_u.watch_stk from rfl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).work_stk1 = h_u.work_stk1 from rfl,
      show (h_u.set_trail_end (h_u.trail_end + 1#64)).work_stk2 = h_u.work_stk2 from rfl]
    dsimp only [vs_p2, vs_u2]
    simpa only [← hpk3_eq, ← hpk2_eq, ← hpk1_eq, ← hpkt_eq, Std.ExtHashMap.sep_assoc] using hm_p'
  apply wp_call_of_spec
  apply hProp
  refine ⟨F_cur, h0, h_pre2, vs0, vs_p2, h0.trail_end.toNat, h_u.cur_level.toNat,
    vs0.values, vs0.level, vs0.reason, vs0.trail, R, hprop_pre, hok_p2.arrs_ok,
    ⟨hctx, hpre0.hdr_ok, hpre0.cur_level_zero, hpre0.mrk_zero, hrel_p2,
      (by have hmv_p2 : h_pre2.max_vars = h0.max_vars :=
            congrArg FullHdrCfg.max_vars hrel_p2.to_cfgEq
          rw [hmv_p2]; exact hmrk_u),
      hwv_eq, hws_eq⟩,
    rfl, rfl, rfl, rfl, rfl, hm_prop, ?_⟩
  intro ok h_p2 vs_p2' m_p2' hpost_p2 hm_p2'
  have hrel_p2_end : BbRoundLoopHdrRel h0 h_p2 := hrel_p2.of_prop hpost_p2.hdr_eq
  have hpost_t : BbPropPost F_cur h_pre2 h_p2 vs_p2 vs_p2' h_u.trail_end.toNat
      h0.trail_end.toNat h_u.cur_level.toNat vs0.values vs0.level vs0.reason
      vs0.trail true :=
    ⟨hpost_p2.hdr_eq, hpost_p2.arrs_eq, hpost_p2.hdr_ok, hpost_p2.trail_inv,
      hpost_p2.te_mono, hpost_p2.trl_prefix, hpost_p2.lvl_rsn_prefix,
      hpost_p2.probe_seg_pres, fun h => by cases h⟩
  have hm_p2'' : (Eq (h_p2.At hp) ⋆ ArrSet h_p2 bbRoundArrs vs_p2' ⋆ (F hp h0 ⋆ R)) m_p2' := by
    rw [hF hrel_p2_end.to_hdrFrame]
    dsimp only [Arg.val] at hm_p2' ⊢
    simpa only [Std.ExtHashMap.sep_assoc] using hm_p2'
  have hinv_p2 := bb_round_uip_prop_true_inv (hp := hp) (vs_u := vs_u2) (R := F hp h0 ⋆ R)
    hpre0 hrel_p2 hok_p2 hcl_u (rfl : h_pre2.cur_level = h_u.cur_level) hmrk_u hwv_eq hws_eq
    hkp_le hci_lt huc'_le hkp_lt hrem_lt huc'_ok rfl rfl rfl rfl (by rfl) rfl hpost_t hm_p2''
  cases ok
  · apply wp_jnz_false rfl
    refine hJ (ucnt', keep, ci + 1#64, true, h_p2, vs_p2') m_p2' ?_
    dsimp only; exact hinv_p2
  · apply wp_jnz_true rfl
    exact hJ_in (false, h_p2, vs_p2') m_p2' hinv_p2

private theorem kissat_backbone_round_uip_step
    {Γ : Env} (F : BackboneExtraFrame) {RCtx : BbRoundCtx}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    {hp cand_n : BitVec 64} {stop_early : Bool} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64, i64, i64, Ty.bool]} {J_loop : Cont [i64, i64, i64]}
    {F_cur : List (List Nat)} {h0 h_cur h_a h_u : FullHdr}
    {vs0 vs_cur vs_u : ArrVals} {mrk_a : List (BitVec 8)}
    {R : Mem 64 → Prop} {ucnt keep ci : BitVec 64} {uip : BitVec 32} {m1 m_u' : Mem 64}
    (hctx : RCtx F_cur h0 vs0)
    (hpre0 : BbRoundPre F_cur h0 vs0 cand_n.toNat)
    (hinv_copy : BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (ucnt, keep, ci, h_cur, vs_cur) m1)
    (hci_lt : ci.toNat < cand_n.toNat)
    (huip : uip ≠ 4294967295#32)
    (hsav_cv : h_cur.trail_end.toNat < h0.cur_vars.toNat)
    (hrel_a : BbRoundLoopHdrRel h0 h_a)
    (hpost_a : BbAnalyzePost F_cur h_a uip mrk_a)
    (hrel_u : BbRoundLoopHdrRel h0 h_u)
    (hok_u : BbRoundHdrOk h_u vs_u)
    (hcl_u : h_u.cur_level.toNat ≤ h0.max_vars.toNat)
    (hbt_u : BbTrailInv F_cur h0.cur_vars.toNat h0.trail_end.toNat h_u.cur_level.toNat
      vs0.values vs0.level vs0.reason vs0.trail h_u.trail_end.toNat h_u.cur_level.toNat
      vs_u.values vs_u.level vs_u.reason vs_u.trail)
    (hmrk_u : ∀ v < h0.max_vars.toNat, vs_u.mark[v]?.getD 0#8 = 0#8)
    (hwv_u : vs_u.watch_vec = vs_cur.watch_vec)
    (hws_u : vs_u.watch_stk = vs_cur.watch_stk)
    (hws1_u : vs_u.work_stk1 = vs_cur.work_stk1)
    (hws2_u : vs_u.work_stk2 = vs_cur.work_stk2)
    (hcl_eq : h_u.cur_level = h_cur.cur_level)
    (hm_u'' : (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs vs_u ⋆ F hp h_u ⋆ R) m_u')
    (hJ : ∀ (st : BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals) (m' : Mem 64),
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
        (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m' →
      J (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()) m')
    (hLoop : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      cand_n.toNat - st'.2.2.1.toNat < cand_n.toNat - ci.toNat →
      BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R) st' m'' →
      J_loop (st'.1, st'.2.1, st'.2.2.1, ()) m'') :
    wp Γ Q X
      (Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.xor (Ty.bits 32),
            args := (Arg.var uip, Arg.imm 1, ()) } fun p =>
      Expr.group
        (fun _Js =>
          Blocks.cons
            (fun (p_1 : Tup Val [i64]) =>
              Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                    args := (Arg.var p.fst, ()) } fun p_2 =>
              Expr.let_
                  { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                    args := (Arg.var h0.values, Arg.var p_2.fst, ()) } fun p_3 =>
              Expr.load (Ty.bits 8) (Arg.var p_3.fst) fun ld =>
              Expr.let_
                  { sig := [Ty.bits 32], code := OpCode.trunc 32 8,
                    args := (Arg.imm 0, ()) } fun p_4 =>
              Expr.let_
                  { sig := [Ty.bits 8], code := OpCode.sext 8 32,
                    args := (Arg.var ld, ()) } fun p_5 =>
              Expr.let_
                  { sig := [Ty.bits 8], code := OpCode.sext 8 32,
                    args := (Arg.var p_4.fst, ()) } fun p_6 =>
              Expr.let_
                  { sig := [Ty.bits 32, Ty.bits 32],
                    code := OpCode.cmp CmpOp.slt (Ty.bits 32) Ty.bool rfl,
                    args := (Arg.var p_5.fst, Arg.var p_6.fst, ()) } fun p_7 =>
              Expr.jnz (Arg.var p_7.fst)
                (Expr.jump J (Arg.var p_1.fst, Arg.var keep,
                  Arg.var (ci + 1#64, ()).fst, Arg.imm true, ()))
                (Expr.group
                  (fun _Js => Blocks.cons (fun (_ : Tup Val [.bool]) =>
                    Expr.jump J_loop (Arg.var p_1.fst,
                      Arg.var keep, Arg.var (ci + 1#64, ()).fst, ())) Blocks.nil)
                  fun Js =>
                  Expr.let_
                      { sig := [Ty.bits 32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 0, ()) } fun p_8 =>
                  Expr.let_
                      { sig := [Ty.bits 8], code := OpCode.sext 8 32,
                        args := (Arg.var ld, ()) } fun p_9 =>
                  Expr.let_
                      { sig := [Ty.bits 8], code := OpCode.sext 8 32,
                        args := (Arg.var p_8.fst, ()) } fun p_10 =>
                  Expr.let_
                      { sig := [Ty.bits 32, Ty.bits 32],
                        code := OpCode.cmp CmpOp.eq (Ty.bits 32) Ty.bool rfl,
                        args := (Arg.var p_9.fst, Arg.var p_10.fst, ()) } fun p_11 =>
                  Expr.jnz (Arg.var p_11.fst)
                    (Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.var hp, Arg.imm 144, ()) } fun p_12 =>
                    Expr.load (Ty.bits 64) (Arg.var p_12.fst) fun ld =>
                    Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.var hp, Arg.imm 768, ()) } fun p_13 =>
                    Expr.load (Ty.bits 64) (Arg.var p_13.fst) fun ld_1 =>
                    Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64],
                          code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
                          args := (Arg.var ld, Arg.var ld_1, ()) } fun p_14 =>
                    Expr.jnz (Arg.var p_14.fst)
                      (Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var hp, Arg.imm 144, ()) } fun p_15 =>
                      Expr.load (Ty.bits 64) (Arg.var p_15.fst) fun ld =>
                      Expr.let_
                          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, ()) } fun p_16 =>
                      Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var h0.values, Arg.var p_16.fst, ()) } fun p_17 =>
                      Expr.let_
                          { sig := [Ty.bits 32], code := OpCode.trunc 32 8,
                            args := (Arg.imm 1, ()) } fun p_18 =>
                      Expr.store (t := i8) (Arg.var p_18.fst) (Arg.var p_17.fst)
                        (Expr.let_
                            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                              args := (Arg.var uip, ()) } fun p_19 =>
                        Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                              args := (Arg.var h0.values, Arg.var p_19.fst, ()) } fun p_20 =>
                        Expr.let_
                            { sig := [Ty.bits 32], code := OpCode.neg (Ty.bits 32),
                              args := (Arg.imm 1, ()) } fun p_21 =>
                        Expr.let_
                            { sig := [Ty.bits 32], code := OpCode.trunc 32 8,
                              args := (Arg.var p_21.fst, ()) } fun p_22 =>
                        Expr.store (t := i8) (Arg.var p_22.fst) (Arg.var p_20.fst)
                          (Expr.let_
                              { sig := [Ty.bits 32, Ty.bits 32],
                                code := OpCode.lshr (Ty.bits 32),
                                args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_23 =>
                          Expr.let_
                              { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                args := (Arg.var p_23.fst, ()) } fun p_24 =>
                          Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                args := (Arg.var p_24.fst, Arg.imm 4, ()) } fun p_25 =>
                          Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var h0.level, Arg.var p_25.fst, ()) } fun p_26 =>
                          Expr.let_
                              { sig := [Ty.bits 64], code := OpCode.trunc 64 32,
                                args := (Arg.var h_cur.cur_level, ()) } fun p_27 =>
                          Expr.store (t := i32) (Arg.var p_27.fst) (Arg.var p_26.fst)
                            (Expr.let_
                                { sig := [Ty.bits 32, Ty.bits 32],
                                  code := OpCode.lshr (Ty.bits 32),
                                  args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_28 =>
                            Expr.let_
                                { sig := [Ty.bits 32], code := OpCode.zext 32 64,
                                  args := (Arg.var p_28.fst, ()) } fun p_29 =>
                            Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                  args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
                            Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var h0.reason, Arg.var p_30.fst, ()) } fun p_31 =>
                            Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_31.fst)
                              (Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.mul (Ty.bits 64),
                                    args := (Arg.var ld, Arg.imm 4, ()) } fun p_32 =>
                              Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.add (Ty.bits 64),
                                    args := (Arg.var h0.trail, Arg.var p_32.fst, ()) } fun p_33 =>
                              Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_33.fst)
                                (Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.add (Ty.bits 64),
                                      args := (Arg.var ld, Arg.imm 1, ()) } fun p_34 =>
                                Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.add (Ty.bits 64),
                                      args := (Arg.var hp, Arg.imm 144, ()) } fun p_35 =>
                                Expr.store (t := i64) (Arg.var p_34.fst) (Arg.var p_35.fst)
                                  (Expr.call "kissat_backbone_propagate"
                                    (as := [i64, i64, .bool]) (bs := [.bool])
                                    (Arg.var hp, Arg.var ld, Arg.var stop_early, ()) fun p_36 =>
                                  Expr.jnz (Arg.var p_36.fst)
                                    (Expr.jump Js.fst (Arg.imm false, ()))
                                    (Expr.jump J (Arg.var p_1.fst, Arg.var keep,
                                      Arg.var (ci + 1#64, ()).fst, Arg.imm true, ())))))))))
                      (Expr.jump Js.fst (Arg.imm false, ())))
                    (Expr.jump Js.fst (Arg.imm false, ()))))
            Blocks.nil)
        fun Js =>
        Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64],
              code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
              args := (Arg.var ucnt, Arg.var (h0.cur_vars <<< 1#64), ()) } fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                args := (Arg.var ucnt, Arg.imm 4, ()) } fun p_2 =>
          Expr.let_
              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                args := (Arg.var h0.work_stk2, Arg.var p_2.fst, ()) } fun p_3 =>
          Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_3.fst)
            (Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                  args := (Arg.var ucnt, Arg.imm 1, ()) } fun p_4 =>
            Expr.jump Js.fst (Arg.var p_4.fst, ())))
          (Expr.jump Js.fst (Arg.var ucnt, ()))) m_u' := by
  have _ := hsav_cv
  have hinv_c := hinv_copy
  rcases hinv_c with ⟨hrel, hok_copy, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le,
    huc_le, hkp_lt, hrem_lt, huc_ok, _⟩
  have hcv_eq : h_cur.cur_vars = h0.cur_vars := by
    rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have hmv_eq : h_cur.max_vars = h0.max_vars := by
    rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have h0_mv_lt : h0.max_vars.toNat < 2 * 2 ^ 28 := by
    have := hok_copy.max_vars_lt; dsimp only [Ref.dimacsBound] at this; rw [← hmv_eq]; exact this
  have h0_cv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := by
    have := hok_copy.cur_vars_le; rw [← hcv_eq, ← hmv_eq]; exact this
  have hcand_le := hpre0.cand_le
  have hrel_u_f : h_u.max_vars = h0.max_vars ∧ h_u.cur_vars = h0.cur_vars ∧
      h_u.work_stk1 = h0.work_stk1 ∧ h_u.work_stk2 = h0.work_stk2 ∧
      h_u.values = h0.values ∧ h_u.level = h0.level ∧ h_u.reason = h0.reason ∧
      h_u.trail = h0.trail := by
    rcases hrel_u with ⟨_, _, _, _, _, _, _, heq⟩
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hrel_u_f with ⟨humv, hucv, huws1, huws2, hu_vals, hu_lvl, hu_rsn, hu_trl⟩
  rw [wp_let]
  let not_uip := uip ^^^ 1#32
  have hcv_a : h_a.cur_vars = h0.cur_vars := by
    rcases hrel_a with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
  have ⟨huip_lt, huip_ent⟩ := hpost_a.uip_sound huip
  have huip_lt0 : uip.toNat < 2 * h0.cur_vars.toNat := by
    rw [← hcv_a]; exact huip_lt
  have hnu_lt : not_uip.toNat < 2 * h0.cur_vars.toNat := by
    dsimp only [not_uip]
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
    have hdiv : (uip.toNat ^^^ 1) / 2 = uip.toNat / 2 := by
      rw [show (2 : Nat) = 2 ^ 1 from rfl,
        ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_xor_distrib]
      simp
    omega
  have hnu_ent : (Ref.cnfOfClauses F_cur).EntailsClause
      (Ref.cnfClause [not_uip.toNat]) := by
    simpa only [not_uip, BitVec.toNat_xor,
      show (1#32 : BitVec 32).toNat = 1 from rfl] using huip_ent
  let InvU : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun st m_j =>
    st.1.toNat ≤ 2 * h0.cur_vars.toNat ∧
    BbRoundHdrOk h_u { vs_u with work_stk2 := st.2 } ∧
    (∀ i, i < st.1.toNat →
      (st.2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      (Ref.cnfOfClauses F_cur).EntailsClause
        (Ref.cnfClause [(st.2[i]?.getD 0#32).toNat])) ∧
    (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs
      { vs_u with work_stk2 := st.2 } ⋆ (F hp h_u ⋆ R)) m_j
  apply wp_join_state
    (fun st : BitVec 64 × List (BitVec 32) => (st.1, PUnit.unit)) InvU
  · rintro J_cont ⟨ucnt', ws2'⟩ m_j ⟨huc'_le, hok_u2, huc'_ok, hm_j⟩
    rw [Blocks.get_here]
    let vs_u2 : ArrVals := { vs_u with work_stk2 := ws2' }
    have huip_len : not_uip.toNat < vs_u.values.length := by
      have hwl := hok_u.arrs_ok .values (by decide)
      dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
      rw [humv] at hwl
      rw [show vs_u.values.length = 2 * h0.max_vars.toNat from hwl]
      omega
    have huip_len' : (BitVec.setWidth 64 (uip ^^^ 1#32)).toNat / 1 < vs_u.values.length := by
      rw [Nat.div_one, Lib.BvIndex.bv32_zext64_toNat]; exact huip_len
    have hm_j' := hm_j
    rw [arrSet_bbRound, hu_vals, hu_lvl, hu_rsn, hu_trl] at hm_j'
    simp only [Std.ExtHashMap.sep_assoc] at hm_j'
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
      Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
    dsimp only [lift2, Arg.val]
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine hJ (ucnt', keep, ci + 1#64, true, h_u, vs_u2) m_j ?_
          dsimp only
          exact ⟨hrel_u, hok_u2, hcl_u, hbt_u, hmrk_u,
            hwv_u.trans hwv_eq, hws_u.trans hws_eq,
            by rw [hci1]; omega, by rw [hci1]; omega, huc'_le,
            (fun i hi => by rw [hws1_u]; exact hkp_lt i hi),
            (fun i hi1 hi2 => by rw [hws1_u]; exact hrem_lt i (by rw [hci1] at hi1; omega) hi2),
            huc'_ok, by
              dsimp only [FullHdr.At, vs_u2] at hm_j ⊢
              rw [hF hrel_u.to_hdrFrame]; exact hm_j⟩
      · ftactic =>
          apply wp_join_state
            (fun (st : Bool × FullHdr × ArrVals) => (st.1, ()))
            (fun st m_in => BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
              (ucnt', keep, ci + 1#64, st.2.1, st.2.2) m_in)
          · rintro _ ⟨b_in, h_in, vs_in⟩ m_in hinv_in
            rw [Blocks.get_here]
            exact hLoop (ucnt', keep, ci + 1#64, h_in, vs_in) m_in
              (by dsimp only; rw [hci1]; omega) hinv_in
          · intro J_in hJ_in
            let v_nu := vs_u.values[not_uip.toNat]'huip_len
            by_cases hzero : v_nu = 0#8
            · have hnu_val : vs_u.values[not_uip.toNat]?.getD 0#8 = 0#8 := by
                rw [List.getElem?_eq_getElem huip_len, Option.getD_some]; exact hzero
              have hb := kissat_backbone_round_uip_bnds hpre0 h0_cv_le h0_mv_lt hrel_u hok_u
                hok_u2 hcl_u hbt_u (hwv_u.trans hwv_eq) (hws_u.trans hws_eq) huip_lt0 hnu_lt
                hnu_val hnu_ent
              rcases hb with ⟨hte_cv, hte_mv, hte1, hte_trl, hrel_p2, hok_p2, hprop_pre,
                huip_len2, hshr, hlvl_len, hrsn_len, hte_mul, htrl_len⟩
              clear hm_j
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ pk4 hpk4 _ _ _ pk3 hpk3 _ _ _ pk2 hpk2 _ _ _ pk1 hpk1 _ _
                      _ pkt hpkt _ _ m_p' hm_p'
                    exact kissat_backbone_round_uip_prop_step F hF (R := R) (ws2' := ws2')
                      hProp hctx hpre0 hrel_u hcl_u hmrk_u
                      (hwv_u.trans hwv_eq) (hws_u.trans hws_eq) hkp_le hci_lt huc'_le
                      (fun i hi => by rw [hws1_u]; exact hkp_lt i hi)
                      (fun i hi1 hi2 => by rw [hws1_u]; exact hrem_lt i hi1 hi2)
                      huc'_ok hrel_p2 hok_p2 hprop_pre hcl_eq (by simpa [not_uip] using hshr)
                      hte_mul hpk4 hpk3 hpk2 hpk1 hpkt
                      (by simpa only [Std.ExtHashMap.sep_assoc] using hm_p') hJ hJ_in
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    exfalso
                    have htr : ∀ x : BitVec 8,
                        (BitVec.signExtend 32 x).truncate 8 = x := by decide
                    apply hzero
                    have heq : (BitVec.signExtend 32 v_nu).truncate 8 =
                        (0#32).truncate 8 :=
                      congrArg (BitVec.truncate 8)
                        (by assumption : BitVec.signExtend 32 v_nu = 0#32)
                    rw [htr] at heq
                    exact heq.trans (by decide)
                · ftactic =>
                    exact hJ_in (false, h_u, vs_u2) m_j
                      ⟨hrel_u, hok_u2, hcl_u, hbt_u, hmrk_u,
                        hwv_u.trans hwv_eq, hws_u.trans hws_eq,
                        by rw [hci1]; omega, by rw [hci1]; omega, huc'_le,
                        (fun i hi => by rw [hws1_u]; exact hkp_lt i hi),
                        (fun i hi1 hi2 => by
                          rw [hws1_u]; exact hrem_lt i (by rw [hci1] at hi1; omega) hi2),
                        huc'_ok, by
                          dsimp only [FullHdr.At, vs_u2] at hm_j ⊢
                          rw [hF hrel_u.to_hdrFrame]; exact hm_j⟩
  · intro J_u hJ_u
    by_cases huc : ucnt.toNat < 2 * h0.cur_vars.toNat
    · have huc_len : ucnt.toNat < vs_u.work_stk2.length := by
        have hwl := hok_u.arrs_ok .work_stk2 (by decide)
        dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl
        change vs_u.work_stk2.length = 2 * h_u.max_vars.toNat at hwl
        rw [hwl, humv]; omega
      have hm_pu := hm_u''
      rw [arrSet_bbRound, huws2] at hm_pu
      simp only [Std.ExtHashMap.sep_assoc] at hm_pu
      clear hm_u''
      have h2cv_bv : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
        Lib.BvIndex.bv64_shl1_nat_toNat (by pruned_omega)
      have hcond : CmpOp.ult.evalBits ucnt (h0.cur_vars <<< (1 : Nat)) = true := by
        dsimp only [CmpOp.evalBits]; rw [BitVec.ult, h2cv_bv]
        exact decide_eq_true huc
      have huc_mul : (ucnt * 4#64).toNat / 4 = ucnt.toNat :=
        Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
      have huc_len4 : (ucnt * 4#64).toNat / 4 < vs_u.work_stk2.length := by
        rw [huc_mul]; exact huc_len
      rw [wp_let]
      apply wp_jnz_true (by dsimp only [liftCmp, CmpOp.evalBool]; exact hcond)
      sym =>
        fsteps_nogrp
        · ftactic =>
            clear hm_pu
            rename_i m_j' pk_j hpk_eq _ hm_j_raw
            dsimp only [lift2, Arg.val] at hpk_eq m_j' hm_j_raw
            rw [hpk_eq] at hm_j_raw
            let ws2' := vs_u.work_stk2.set ucnt.toNat not_uip
            have hm_j : (Eq (h_u.toBytes.At hp) ⋆ ArrSet h_u bbRoundArrs
                { vs_u with work_stk2 := ws2' } ⋆ (F hp h_u ⋆ R)) m_j' := by
              rw [arrSet_bbRound, huws2]
              simp only [Std.ExtHashMap.sep_assoc, ws2', ← huc_mul]
              dsimp only [not_uip]
              exact hm_j_raw
            have hok_u2 : BbRoundHdrOk h_u { vs_u with work_stk2 := ws2' } := by
              refine ⟨hok_u.1, hok_u.2, hok_u.3, hok_u.4, hok_u.5, fun t ht => ?_⟩
              cases t <;> try exact hok_u.arrs_ok _ ht
              have hwl := hok_u.arrs_ok .work_stk2 ht
              dsimp only [ArrVals.get, Dense.expectedArrLen] at hwl ⊢
              change vs_u.work_stk2.length = 2 * h_u.max_vars.toNat at hwl
              change ws2'.length = 2 * h_u.max_vars.toNat
              simp only [ws2', List.length_set]
              exact hwl
            have huc1 : (ucnt + 1#64).toNat = ucnt.toNat + 1 :=
              Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
            have huc_ok' : ∀ i, i < (ucnt + 1#64).toNat →
                (ws2'[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
                (Ref.cnfOfClauses F_cur).EntailsClause
                  (Ref.cnfClause [(ws2'[i]?.getD 0#32).toNat]) := by
              intro i hi
              rw [huc1] at hi
              simp only [ws2']
              by_cases hie : i = ucnt.toNat
              · subst hie; rw [List.getElem?_set_self huc_len]; exact ⟨hnu_lt, hnu_ent⟩
              · rw [List.getElem?_set_ne (Ne.symm hie), hws2_u]; exact huc_ok i (by pruned_omega)
            exact hJ_u (ucnt + 1#64, ws2') m_j'
              ⟨by rw [huc1]; exact Nat.succ_le_of_lt huc, hok_u2, huc_ok', hm_j⟩
    · have h2cv_bv : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
        Lib.BvIndex.bv64_shl1_nat_toNat (by pruned_omega)
      have hcond : CmpOp.ult.evalBits ucnt (h0.cur_vars <<< (1 : Nat)) = false := by
        dsimp only [CmpOp.evalBits]; rw [BitVec.ult, h2cv_bv]
        exact decide_eq_false huc
      rw [wp_let]
      apply wp_jnz_false (by dsimp only [liftCmp, CmpOp.evalBool]; exact hcond)
      exact hJ_u (ucnt, vs_u.work_stk2) m_u'
        ⟨huc_le, hok_u, by simpa only [← hws2_u] using huc_ok,
          by simpa only [Std.ExtHashMap.sep_assoc] using hm_u''⟩

/-- Frame-parameterized FrameCalc WP soundness proof for `kissat_backbone_round`. -/
public theorem kissat_backbone_round_wp_framed (Γ : Env) (F : BackboneExtraFrame)
    {RCtx : BbRoundCtx} {ABnd : FullHdr → FullHdr → Prop}
    {UBnd : FullHdr → BitVec 64 → Prop}
    (hF : ∀ {hp h1 h2}, BbHdrFrame h1 h2 → F hp h1 = F hp h2)
    (hProp : Γ.Has "kissat_backbone_propagate" (bbPropRoundSpecWith F RCtx))
    (hAnalyze : Γ.Has "kissat_backbone_analyze" (bbAnalyzeRoundSpecWith F RCtx ABnd))
    (hUnwind : Γ.Has "kissat_backbone_backtrack" (bbUnwindRoundSpecWith F RCtx UBnd))
    (hABnd : ∀ {h0 h_a : FullHdr}, h_a.res_sz = h0.trail_end → ABnd h0 h_a)
    (hUBnd : ∀ {h : FullHdr} {tl : BitVec 64}, tl.toNat ≤ h.max_vars.toNat → UBnd h tl) :
    ∀ a m Q X, backboneRoundSpecWith F RCtx a m Q X →
      Func.wp Γ kissat_backbone_round_body a m Q X := by
  rintro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X ⟨F_cur, h0, vs0, R, hpre0, hctx, hm, hQ⟩
  have hinit := bb_round_loop_init (hp := hp) (R := F hp h0 ⋆ R) hpre0
    (by simpa only [Std.ExtHashMap.sep_assoc] using hm)
  let TailSt := BitVec 64 × BitVec 64 × BitVec 64 × Bool × FullHdr × ArrVals
  let projT : TailSt → Tup Val [i64, i64, i64, Ty.bool] :=
    fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ())
  let InvT : TailSt → Mem 64 → Prop := fun st m1 =>
    BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
      (st.1, st.2.1, st.2.2.1, st.2.2.2.2) m1
  let LoopSt := BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals
  let projL : LoopSt → Tup Val [i64, i64, i64] :=
    fun st => (st.1, st.2.1, st.2.2.1, ())
  unfold Func.wp kissat_backbone_round_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state projT InvT ?_ ?_
      · rintro J ⟨ucnt, keep, ci, incons, h_cur, vs_cur⟩ m1 hinvT
        dsimp only [InvT, projT] at hinvT ⊢
        rcases hinvT with ⟨hrel, hok, _, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le, huc_le,
          hkp_lt, hrem_lt, huc_ok, hm1⟩
        rw [Blocks.get_here]
        have hvals_eq : h_cur.values = h0.values := by
          rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
        have hfl_eq : h_cur.flags = h0.flags := by
          rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
        have hws1_eq : h_cur.work_stk1 = h0.work_stk1 := by
          rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
        rw [← hvals_eq, ← hfl_eq, ← hws1_eq]
        rw [hF hrel.to_hdrFrame, ← Std.ExtHashMap.sep_assoc] at hm1
        exact bb_round_tail_wp (F := F) (R := R) hF hUnwind hUBnd hctx hpre0 hrel hok hbt hmrk
          hwv_eq hws_eq hkp_le hci_le huc_le hkp_lt hrem_lt huc_ok hm1 hQ
      · intro J hJ
        refine wp_while_state projL (fun st => cand_n.toNat - st.2.2.1.toNat)
          (BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)) ?_ ?_
        · intro J_loop hLoop
          sym =>
            fsteps_nogrp
            ftactic => exact hLoop (0#64, 0#64, 0#64, h0, vs0) m hinit
        · rintro J_loop ⟨ucnt, keep, ci, h_cur, vs_cur⟩ m1 hinv hLoop
          rw [Blocks.get_here]
          dsimp only [projL]
          have hinv_copy := hinv
          rcases hinv with ⟨hrel, hok, hcl_le, hbt, hmrk, hwv_eq, hws_eq, hkp_le, hci_le,
            huc_le, hkp_lt, hrem_lt, huc_ok, hm1⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hci_lt : ci.toNat < cand_n.toNat := by assumption
                have hte_lt : h_cur.trail_end.toNat < h_cur.max_vars.toNat := by assumption
                have hws1_eq : h_cur.work_stk1 = h0.work_stk1 := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hvals_eq : h_cur.values = h0.values := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hfl_eq : h_cur.flags = h0.flags := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hlvl_eq : h_cur.level = h0.level := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hrsn_eq : h_cur.reason = h0.reason := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have htrl_eq : h_cur.trail = h0.trail := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hmrk_eq : h_cur.mark = h0.mark := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hws2_eq : h_cur.work_stk2 = h0.work_stk2 := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hcv_eq : h_cur.cur_vars = h0.cur_vars := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hmv_eq : h_cur.max_vars = h0.max_vars := by
                  rcases hrel with ⟨_, _, _, _, _, _, _, heq⟩; rw [heq]; rfl
                have hok_copy := hok
                rcases hok with ⟨hmv_bnd, hwcap_bnd, hcv_le, hte_cv, hwlen_le, hlens⟩
                dsimp only [Ref.dimacsBound] at hmv_bnd
                have hcands_len : vs_cur.work_stk1.length = 2 * h_cur.max_vars.toNat := by
                  have := hlens .work_stk1 (by decide)
                  dsimp only [ArrVals.get, Dense.expectedArrLen] at this
                  exact this
                have hfl_len : vs_cur.flags.length = h_cur.max_vars.toNat := by
                  have := hlens .flags (by decide)
                  dsimp only [ArrVals.get, Dense.expectedArrLen] at this
                  exact this
                have htrl_len : vs_cur.trail.length = h_cur.max_vars.toNat := by
                  have := hlens .trail (by decide)
                  dsimp only [ArrVals.get, Dense.expectedArrLen] at this
                  exact this
                have hte_eq : (h_cur.trail_end * 4#64).toNat / 4 = h_cur.trail_end.toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                have hte_mul : (h_cur.trail_end * 4#64).toNat / 4 < vs_cur.trail.length := by
                  rw [hte_eq, htrl_len]; exact hte_lt
                have hcand_bnd := hpre0.cand_le
                rw [← hcv_eq] at hcand_bnd
                have hci_mul : (ci * 4#64).toNat / 4 = ci.toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                have hci1 : (ci + 1#64).toNat = ci.toNat + 1 :=
                  Lib.BvIndex.bv64_add1_toNat (by pruned_omega)
                have hkp_mul : (keep * 4#64).toNat / 4 = keep.toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                have hci_wlen : (ci * 4#64).toNat / 4 < vs_cur.work_stk1.length := by pruned_omega
                let probe := vs_cur.work_stk1[(ci * 4#64).toNat / 4]'hci_wlen
                have hpr_nat : probe.toNat < 2 * h0.cur_vars.toNat := by
                  have := hrem_lt ci.toNat (Nat.le_refl _) hci_lt
                  simp only [probe, hci_mul]
                  rwa [List.getElem?_eq_getElem (by pruned_omega), Option.getD_some] at this
                have hbnds := bb_round_lit_bnds hok_copy (by rw [hcv_eq]; exact hpr_nat)
                have hprobe_val : (BitVec.setWidth 64 probe).toNat / 1 < vs_cur.values.length := by
                  rw [Nat.div_one, hbnds.1]; exact hbnds.2.2.2.1
                rw [arrSet_bbRound h_cur vs_cur, hws1_eq, hvals_eq, hfl_eq, hlvl_eq, hrsn_eq,
                  htrl_eq, hmrk_eq, hws2_eq] at hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state1 (fun x : BitVec 32 => x) (fun _ m' => m' = m1) ?_ ?_
                      · intro Jp x m' hmeq
                        subst hmeq
                        rw [Blocks.get_here]
                        have hdiv := hbnds.2.2.1
                        have hfl_lt : (BitVec.setWidth 64 (probe >>> 1#32) * 4#64).toNat / 4 <
                            vs_cur.flags.length := by
                          rw [Lib.BvIndex.bv64_mul4_div4
                              (by rw [Lib.BvIndex.bv32_zext64_toNat,
                                    Lib.BvIndex.bv32_lshr1_toNat]; pruned_omega),
                            Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_lshr1_toNat, hfl_len]
                          pruned_omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m_n fl_n hfl_eq_n hfl_len_n hm_n
                            have hm2 : (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs
                                { vs_cur with flags := fl_n } ⋆ (F hp h0 ⋆ R)) m_n := by
                              rw [arrSet_bbRound h_cur _, hws1_eq, hvals_eq, hfl_eq, hlvl_eq,
                                hrsn_eq, htrl_eq, hmrk_eq, hws2_eq]
                              simp only [Std.ExtHashMap.sep_assoc]
                              exact hm_n
                            apply hLoop (ucnt, keep, ci + 1#64, h_cur,
                              { vs_cur with flags := fl_n })
                            · dsimp only; rw [hci1]; pruned_omega
                            · exact bb_round_loop_pv_pos hpre0 hinv_copy hci_lt
                                (hfl_len_n.trans hfl_len) hm2
                      · intro Jp hJp
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact rfl
                          · ftactic => exact rfl
                  · ftactic =>
                      let InvN : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
                        fun (keep', ws1') m' =>
                          BbRoundLoopInv F_cur h0 vs0 hp cand_n.toNat (F hp h0 ⋆ R)
                            (ucnt, keep', ci + 1#64, h_cur, { vs_cur with work_stk1 := ws1' }) m'
                      refine wp_join_state1 (fun st => st.1) InvN ?_ ?_
                      · intro Jn ⟨keep', ws1'⟩ m' hinvN
                        rw [Blocks.get_here]
                        dsimp only [InvN] at hinvN
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply hLoop (ucnt, keep', ci + 1#64, h_cur,
                              { vs_cur with work_stk1 := ws1' }) m'
                            · dsimp only; rw [hci1]; pruned_omega
                            · exact hinvN
                      · intro Jn hJn
                        have hdiv := hbnds.2.2.1
                        have hlvl_lt : (BitVec.setWidth 64 (probe >>> 1#32) * 4#64).toNat / 4 <
                            vs_cur.level.length := by
                          have hlvl_len_c : vs_cur.level.length = h_cur.max_vars.toNat :=
                            hlens .level (by decide)
                          rw [Lib.BvIndex.bv64_mul4_div4
                              (by rw [Lib.BvIndex.bv32_zext64_toNat,
                                    Lib.BvIndex.bv32_lshr1_toNat]; pruned_omega),
                            Lib.BvIndex.bv32_zext64_toNat, Lib.BvIndex.bv32_lshr1_toNat,
                            hlvl_len_c]
                          pruned_omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkp_w : (keep * 4#64).toNat / 4 < vs_cur.work_stk1.length := by
                                rw [hkp_mul, hcands_len]; pruned_omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i m_n ws1_n hws1_n_eq hws1_n_len hm_n
                                  let ws1' := vs_cur.work_stk1.set keep.toNat probe
                                  have hws1_n_eq' : ws1_n = ws1' := by
                                    rw [hws1_n_eq, hkp_mul]
                                  rw [hws1_n_eq'] at hm_n
                                  refine hJn (keep + 1#64, ws1') m_n ?_
                                  dsimp only [InvN]
                                  have hm2 : (Eq (h_cur.At hp) ⋆ ArrSet h_cur bbRoundArrs
                                      { vs_cur with work_stk1 := ws1' } ⋆ (F hp h0 ⋆ R)) m_n := by
                                    rw [arrSet_bbRound h_cur _, hws1_eq, hvals_eq, hfl_eq, hlvl_eq,
                                      hrsn_eq, htrl_eq, hmrk_eq, hws2_eq]
                                    simp only [Std.ExtHashMap.sep_assoc]
                                    exact hm_n
                                  exact bb_round_loop_pv_neg_keep hpre0 hinv_copy hci_lt hpr_nat hm2
                          · ftactic =>
                              refine hJn (keep, vs_cur.work_stk1) m1 ?_
                              dsimp only [InvN]
                              exact bb_round_loop_pv_neg_skip hpre0 hinv_copy hci_lt
                  · ftactic =>
                      rename_i m_n ws1_n hws1_n_eq hws1_n_len hm_n
                      let ws1' := vs_cur.work_stk1.set keep.toNat probe
                      let vs' := { vs_cur with work_stk1 := ws1' }
                      have hmax := bb_round_loop_max_lvl_break hpre0 hinv_copy hci_lt hpr_nat
                      have hws1_n_eq' : ws1_n = ws1' := by
                        rw [hws1_n_eq, hkp_mul]
                      rw [hws1_n_eq'] at hm_n
                      dsimp only [projT] at hJ
                      refine hJ (ucnt, keep + 1#64, ci + 1#64, false, h_cur, vs') m_n ?_
                      refine ⟨hrel, hmax.2.1, hcl_le, hbt, hmrk, hwv_eq, hws_eq,
                        hmax.2.2.1, hmax.2.2.2.1, huc_le, hmax.2.2.2.2.1, hmax.2.2.2.2.2,
                        huc_ok, ?_⟩
                      rw [arrSet_bbRound h_cur vs', hws1_eq, hvals_eq, hfl_eq, hlvl_eq, hrsn_eq,
                        htrl_eq, hmrk_eq, hws2_eq]
                      simp only [vs', Std.ExtHashMap.sep_assoc]
                      exact hm_n
                  · ftactic =>
                      rename_i m_n ws1_n hws1_n_eq hws1_n_len hm_n
                      let ws1' := vs_cur.work_stk1.set keep.toNat probe
                      let vs' := { vs_cur with work_stk1 := ws1' }
                      have hmax := bb_round_loop_max_lvl_break hpre0 hinv_copy hci_lt hpr_nat
                      have hws1_n_eq' : ws1_n = ws1' := by
                        rw [hws1_n_eq, hkp_mul]
                      rw [hws1_n_eq'] at hm_n
                      dsimp only [projT] at hJ
                      refine hJ (ucnt, keep + 1#64, ci + 1#64, false, h_cur, vs') m_n ?_
                      refine ⟨hrel, hmax.2.1, hcl_le, hbt, hmrk, hwv_eq, hws_eq,
                        hmax.2.2.1, hmax.2.2.2.1, huc_le, hmax.2.2.2.2.1, hmax.2.2.2.2.2,
                        huc_ok, ?_⟩
                      rw [arrSet_bbRound h_cur vs', hws1_eq, hvals_eq, hfl_eq, hlvl_eq, hrsn_eq,
                        htrl_eq, hmrk_eq, hws2_eq]
                      simp only [vs', Std.ExtHashMap.sep_assoc]
                      exact hm_n
                  · ftactic =>
                      have hnot_gt : ¬ h_cur.max_vars.toNat <
                          (h_cur.cur_level.toNat + 1) % 2 ^ 64 := by assumption
                      have hnlvl_le : (h_cur.cur_level + 1#64).toNat ≤ h0.max_vars.toNat := by
                        rw [← hmv_eq] at hcl_le ⊢
                        rw [Lib.BvIndex.bv64_add1_toNat (by pruned_omega)]
                        rw [Nat.mod_eq_of_lt (by pruned_omega)] at hnot_gt
                        pruned_omega
                      have hpr_eq : vs_cur.work_stk1[(ci * 4#64).toNat / 4]?.getD 0#32 = probe := by
                        simp only [probe, List.getElem?_eq_getElem hci_wlen, Option.getD_some]
                      have hci_mul' : ci.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ci.toNat :=
                        bb_round_nat_idx4 (by pruned_omega)
                      have hci_lt' : ci.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                          vs_cur.work_stk1.length := by
                        rw [hci_mul']; pruned_omega
                      let pr_raw := vs_cur.work_stk1[ci.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hci_lt'
                      have hpr_idx : pr_raw.toNat = probe.toNat := by
                        simp only [pr_raw, probe, hci_mul, hci_mul']
                      have hpr_val_lt : pr_raw.toNat < vs_cur.values.length := by
                        rw [hpr_idx]; exact hbnds.2.2.2.1
                      have hpr_val : vs_cur.values[probe.toNat]?.getD 0#8 = 0#8 := by
                        have hc1 : (0#32).slt (BitVec.signExtend 32
                            (vs_cur.values[pr_raw.toNat]'hpr_val_lt)) = false := by
                          assumption
                        have hc2 : (BitVec.signExtend 32
                            (vs_cur.values[pr_raw.toNat]'hpr_val_lt)).slt 0#32 = false := by
                          assumption
                        simp only [hpr_idx] at hc1 hc2
                        rw [List.getElem?_eq_getElem hbnds.2.2.2.1, Option.getD_some]
                        exact bb_int8_eq_zero_of_not_pos_neg hc1 hc2
                      have hpr_xor : (probe ^^^ 1#32).toNat = probe.toNat ^^^ 1 := by
                        rw [BitVec.toNat_xor]; rfl
                      have hpr_shr : (probe >>> 1#32).toNat = probe.toNat / 2 :=
                        Lib.BvIndex.bv32_lshr1_toNat probe
                      let nlvl := h_cur.cur_level + 1#64
                      let saved := h_cur.trail_end
                      let h_pre := (h_cur.set_cur_level nlvl).set_trail_end (saved + 1#64)
                      let vs_p : ArrVals :=
                        { vs_cur with
                          values := (vs_cur.values.set probe.toNat 1#8).set
                            (probe.toNat ^^^ 1) 255#8
                          level := vs_cur.level.set (probe.toNat / 2)
                            (BitVec.truncate 32 nlvl)
                          reason := vs_cur.reason.set (probe.toNat / 2) 4294967295#32
                          trail := vs_cur.trail.set saved.toNat probe }
                      refine kissat_backbone_round_probe_step F hF hProp hAnalyze hUnwind
                        hABnd hUBnd
                        hctx hpre0 hinv_copy hci_lt hpr_nat hpr_val hnlvl_le ?_ hLoop ?_
                      · change (Eq (h_pre.toBytes.At hp) ⋆ ArrSet h_pre bbRoundArrs vs_p ⋆
                          (F hp h0 ⋆ R)) _
                        rw [show ArrSet h_pre bbRoundArrs vs_p = ArrSet h_cur bbRoundArrs vs_p
                          from rfl, arrSet_bbRound]
                        simp only [Std.ExtHashMap.sep_assoc]
                        dsimp only [Arg.var, Arg.val, FullHdr.At, h_pre, vs_p, nlvl, saved, probe]
                        rw [hvals_eq, hfl_eq, hmrk_eq, hlvl_eq, hrsn_eq, htrl_eq, hws1_eq,
                          hws2_eq, ← hpr_xor, ← hpr_shr, ← hte_eq]
                        dsimp only [FullHdr.set_cur_level, FullHdr.set_trail_end]
                        subst_vars
                        assumption
                      · intro uip h_a h_u mrk_a vs_u m_u' huip hsav_cv hrel_a hpost_a hrel_u
                          hok_u hcl_u hbt_u hmrk_u hwv_u hws_u hws1_u hws2_u hcl_eq hm_u''
                        exact kissat_backbone_round_uip_step F hF hProp hctx hpre0 hinv_copy
                          hci_lt huip hsav_cv hrel_a hpost_a hrel_u hok_u hcl_u hbt_u hmrk_u hwv_u
                          hws_u hws1_u hws2_u hcl_eq hm_u'' hJ hLoop
            · ftactic =>
                dsimp only [projT] at hJ
                exact hJ (ucnt, keep, ci, false, h_cur, vs_cur) m1 hinv_copy
            · ftactic =>
                dsimp only [projT] at hJ
                exact hJ (ucnt, keep, ci, false, h_cur, vs_cur) m1 hinv_copy

/-- Canonical small-footprint WP soundness proof for `kissat_backbone_round`. -/
public theorem kissat_backbone_round_wp (Γ : Env)
    (hProp : Γ.Has "kissat_backbone_propagate" backbonePropagateSpec)
    (hAnalyze : Γ.Has "kissat_backbone_analyze" backboneAnalyzeSpec)
    (hUnwind : Γ.Has "kissat_backbone_backtrack" backboneBacktrackSpec) :
    ∀ a m Q X, backboneRoundSpec a m Q X →
      Func.wp Γ kissat_backbone_round_body a m Q X := by
  rintro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X ⟨F_cur, h, ext0, vs, R, hm6, hpre, hm, hQ⟩
  refine kissat_backbone_round_wp_framed Γ (bbExtFrame ext0) (fun _ => rfl)
    (hProp.of_le (bbPropRoundSpecWith_le_ext ext0))
    (hAnalyze.of_le (bbAnalyzeRoundSpecWith_le (bbExtFrame ext0)))
    (hUnwind.of_le (bbUnwindRoundSpecWith_le (bbExtFrame ext0) (fun _ => rfl)))
    (fun _ => trivial) (fun _ => trivial)
    (hp, cand_n, stop_early, ()) m Q X
      ⟨F_cur, h, vs, R, hpre, trivial, ?_, fun kp' h' vs' m' hpost hm' => ?_⟩
  · exact sep_bbExtInv_intro hm6 (m6ExtW2aRel_refl ext0) (A := Eq (h.At hp))
      (R := ArrSet h bbRoundArrs vs ⋆ R) (by framecalc using hm)
    |> fun h' => sep_cast h' (by sep_perm)
  · have hm'_e : ((Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs') ⋆
        bbExtInv hp ext0 ⋆ R) m' := sep_cast hm' (by sep_perm)
    obtain ⟨ext', hm6', hrel', hm''⟩ := sep_bbExtInv_elim hm'_e
    exact hQ kp' h' ext' vs' m' hm6' hrel' hpost (by framecalc using hm'')

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
