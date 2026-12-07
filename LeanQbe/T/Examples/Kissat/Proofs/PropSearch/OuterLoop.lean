/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlush
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.OuterHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerState
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Outer Propagation Loop WP Proof (`Proofs.PropSearch.OuterLoop`)

Proves `outerLoopBodyExpr_wp`, covering the shared `J0` outer trail-propagation loop for
`kissat_search_propagate`, `kissat_propagate_ignore_hot`, `kissat_propagate_ignore`, and
`kissat_propagate_beyond_conflicts`.

Zero `Src.*` imports, zero `Proof.*` imports, zero `Proofs.PropSearch` hub imports,
zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.ExtHashMap
open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Step Helpers for `PropOuterInv` & `PropInnerInv` -/

private theorem outer_step_sz0_inv {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)}
    {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m)
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64) :
    let st' : PropOuterState :=
      { st with prop := st.prop + 1#64, fuel := st.fuel - 1#64, ticks := st.ticks + 1#64 }
    PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st' R m ∧ st'.measure < st.measure := by
  intro st'
  have hte_lt32 : st.tend.toNat < 2 ^ 32 := by
    have hte_cv : h.trail_end.toNat ≤ h.cur_vars.toNat := inv.bounds.dense.trail_end_le
    have hcv_mv : h.cur_vars.toNat ≤ h.max_vars.toNat := inv.bounds.dense.cur_vars_le
    have hmv := inv.bounds.dense.max_vars_lt
    unfold dimacsBound at hmv
    rw [inv.hdr_sync.1] at hte_cv; omega
  have hp1 : (st.prop + 1#64).toNat = st.prop.toNat + 1 := bv64_add1_toNat (by omega)
  have hf_pos : 0 < st.fuel.toNat := bv64_toNat_pos_of_ne_zero hfuel_nz
  have hf1 : (st.fuel - 1#64).toNat = st.fuel.toNat - 1 := bv64_sub1_toNat hfuel_nz
  have hmeas : st'.measure < st.measure := by
    dsimp only [PropOuterState.measure, st']; rw [hf1]; omega
  refine ⟨{ inv with
    prop_ge := by dsimp only [st']; rw [hp1]; exact Nat.le_trans inv.prop_ge (Nat.le_succ _)
    prop_le := by dsimp only [st']; rw [hp1]; omega
    fuel_le := by dsimp only [st']; rw [hf1]; exact Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le
    fuel_lt := fun _ => by
      dsimp only [st']; rw [hf1]; have := inv.fuel_le; omega }, hmeas⟩

private theorem outer_init_inner_inv {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)}
    {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m)
    {lit : BitVec 32} {off sz ed tk' : BitVec 64}
    (hprop_lt : st.prop.toNat < st.tend.toNat)
    (hlit_eq : vs.trail[st.prop.toNat]? = some lit)
    (hoff_eq : off.toNat = watchOff vs.watch_vec (lit ^^^ 1#32).toNat)
    (hsz_eq : sz.toNat = watchSize vs.watch_vec (lit ^^^ 1#32).toNat)
    (hsz_nz : sz ≠ 0#64) (hed_eq : ed = off + sz) :
    let notLit32 := lit ^^^ 1#32
    let stIn : PropInnerState :=
      { tend := st.tend, unass := st.unass, unfl := st.unfl, ticks := tk',
        p := off, q := off, di := 0#64 }
    PropInnerInv mode F0 F_cur ctx h vs hMem notLit32 off.toNat ed.toNat h vs stIn ∧
      (notLit32.toNat < 2 * h.cur_vars.toNat ∧
       watchOff vs.watch_vec notLit32.toNat = off.toNat ∧
       watchSize vs.watch_vec notLit32.toNat = ed.toNat - off.toNat ∧
       ed.toNat = off.toNat + sz.toNat) := by
  intro notLit32 stIn
  have hte_eq : st.tend.toNat = h.trail_end.toNat := by rw [inv.hdr_sync.1]
  have hprop_h : st.prop.toNat < h.trail_end.toNat := by omega
  have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
    rw [hlit_eq, Option.getD_some]
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
    have := inv.core.trail_lits_lt st.prop.toNat hprop_h
    rwa [hlit_get] at this
  have hx := bv32_xor1_props hlit_lt
  have hnot_lt : notLit32.toNat < 2 * h.cur_vars.toNat := hx.1
  have hsz_pos : 0 < watchSize vs.watch_vec notLit32.toNat := by
    rw [← hsz_eq]; exact bv64_toNat_pos_of_ne_zero hsz_nz
  have hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk :=
    coreWitnessInv_toWatchesInv inv.core inv.hdr_sync.2.2.2.2.2.2.2.1
  have hsplit := SplitWatchesInv.of_init hwat hnot_lt hsz_pos
  have hed_lt_wlen : off.toNat + sz.toNat ≤ h.wlen.toNat := by
    have := SplitWatchesInv.end_le_wlen hsplit hnot_lt
    rw [hoff_eq, hsz_eq]; exact this
  have hwlen_le := inv.bounds.dense.wlen_le
  have hwcap_lt := inv.bounds.dense.wcap_lt
  have hdm_b : h.wcap.toNat < 2 ^ 31 := propSearchHdrBounds_wcap_lt32 inv.bounds
  have hed_toNat : ed.toNat = off.toNat + sz.toNat := by
    rw [hed_eq, bv64_add_toNat (by omega)]
  have hsw_eq : SplitWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk notLit32.toNat off.toNat off.toNat off.toNat
      ed.toNat := by
    rw [hed_toNat, hoff_eq, hsz_eq]; exact hsplit
  have hnot_false : vs.values[notLit32.toNat]?.getD 0#8 = 0xFF#8 := by
    refine (inv.core.vals_neg_iff notLit32.toNat hnot_lt).mpr ?_
    have ht := inv.core.trail_vals_true st.prop.toNat hprop_h
    rw [hlit_get] at ht
    dsimp only [notLit32]
    rw [hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact ht
  have hnot_lvl : (vs.level[notLit32.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
    have hl := inv.core.vals_lvl_le _ (inv.core.trail_lits_lt st.prop.toNat hprop_h)
      (inv.core.trail_vals_true st.prop.toNat hprop_h)
    rwa [hlit_get, ← hx.2.1] at hl
  have hnot_trail : ∃ k < stIn.tend.toNat,
      (vs.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1 :=
    ⟨st.prop.toNat, hprop_lt, by rw [hlit_get, hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
  obtain ⟨mwl, mwu, moom, mpr, mdm, minc, mcl, mcv, mmv, mal, mst, mct, mcr, mc0, mc1⟩ :=
    inv.mem_sync
  obtain ⟨hte, huf, hua, hcv, hmv, hal, hcl, hdm, hinc, hoom, hpr, hct, hcr, hc0, hc1, hst,
    _, _, _⟩ := inv.hdr_sync
  have hsp : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64
      vs.arena vs.watch_stk notLit32.toNat off.toNat off.toNat off.toNat ed.toNat := by
    apply splitLargePairsOk_init
    have hlo := inv.large_pairs hdm notLit32.toNat hnot_lt
    rw [hoom] at hlo
    rw [← show off.toNat = watchOff vs.watch_vec notLit32.toNat from hoff_eq,
      ← show sz.toNat = watchSize vs.watch_vec notLit32.toNat from hsz_eq] at hlo
    rw [hed_toNat, Nat.add_sub_cancel_left]
    exact hlo
  have hinner : PropInnerInv mode F0 F_cur ctx h vs hMem notLit32 off.toNat ed.toNat h vs stIn :=
    { ctx_valid := inv.ctx_valid
      cfg_mem := inv.cfg_eq.symm.trans inv.cfg_mem
      mem_sync := ⟨mwl, mwu, moom, mct.trans hct.symm, mpr.trans hpr.symm, mdm,
        minc.trans hinc.symm, mcl.trans hcl.symm, mcv.trans hcv.symm, mmv.trans hmv.symm,
        mal.trans hal.symm, mst.trans hst.symm, mcr.trans hcr.symm⟩
      cfg_eq := FullHdr.CfgEq.refl h
      hdr_sync := ⟨hte, rfl, rfl, rfl, rfl, rfl, rfl, hdm, rfl, hoom, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hdr_pres := PropSearchHdrPres.refl h
      mem_pres := propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres
      mem_tp := inv.mem_tp
      bounds := inv.bounds
      lens := inv.lens
      unowned := fun _ _ => rfl
      nw := coreWitnessInv_to_emptyWatches inv.core hdm
      nd := inv.nodup
      srch_ok := inv.core.srch_ok
      perm_eq := arenaPermEq_refl h.arena_len.toNat vs.arena
      trail_ext := propTrailExt_refl h vs
      rsns_pres := propTrailRsnsPres_refl h vs
      vals_lvl_pres := propValsLvlPres_refl h vs
      no_large := fun hnol =>
        innerNoLarge_init hnol hnot_lt hoff_eq.symm
          (by rw [hed_toNat, Nat.add_sub_cancel_left, ← hsz_eq])
      split_w := hsw_eq
      split_pairs := hsp
      other_wlp := fun l hl _ => by
        have hlo := inv.large_pairs hdm l hl
        rwa [hoom] at hlo
      del_ok := fun j hj => by simp [stIn] at hj
      del_pairs := ⟨by simp [stIn], fun j _ hj => by simp [stIn] at hj⟩
      del_zero := fun _ => rfl
      not_lt := hnot_lt
      not_false := hnot_false
      not_lvl_ok := hnot_lvl
      not_on_trail := hnot_trail
      unfl_eq := fun _ => by
        dsimp only [stIn]; rw [hte, huf, BitVec.sub_self, BitVec.add_zero]
      unass_eq := by
        dsimp only [stIn]; rw [hte, hua, BitVec.sub_self, BitVec.sub_zero]
      del_mul3 := rfl
      del_bound := Nat.zero_le _
      del_not_rem := fun j hj => by simp [stIn] at hj }
  refine ⟨hinner, hnot_lt, hoff_eq.symm, ?_, hed_toNat⟩
  rw [hed_toNat, Nat.add_sub_cancel_left, ← hsz_eq]

private theorem outer_step_cont_inv {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)}
    {vs0 : ArrVals} {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState}
    {R : Mem 64 → Prop} {te1 ua1 uf1 tk1 wp' : BitVec 64}
    {hMem' h' : FullHdr} {vs' : ArrVals} {m m' : Mem 64}
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m)
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64)
    (ho : PropOvfFlushExit mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' 0#64 hMem' h' vs'
      (array64 (ctx.hp - 2304#64) ext ⋆ R) m') :
    let st' : PropOuterState :=
      { prop := st.prop + 1#64, tend := te1, wstk := wp', fuel := st.fuel - 1#64,
        unass := ua1, unfl := uf1, ticks := tk1 }
    let hNext := (h'.set_unflushed uf1).set_unassigned ua1
    PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem' hNext vs' st' R m' ∧
      st'.measure < st.measure := by
  intro st' hNext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := inv.mem_sync
  obtain ⟨ih_te, ih_uf, ih_ua, ih_cv, ih_mv, ih_al, ih_cl, ih_dm, ih_inc, ih_oom, ih_pr, ih_ct,
    ih_cr, ih_c0, ih_c1, ih_st, ih_dc, _, _⟩ := inv.hdr_sync
  obtain ⟨om_wl, om_wu, om_oom, om_pr, om_dm, om_inc, om_cl, om_cv, om_mv, om_al, om_st⟩ :=
    ho.mem_sync
  obtain ⟨oh_te, oh_cv, oh_mv, oh_al, oh_cl, oh_dm, oh_inc, oh_oom, oh_pr, oh_ct, oh_cr, oh_c0,
    oh_c1, oh_st⟩ := ho.hdr_sync
  have hte_lt32 : st.tend.toNat < 2 ^ 32 := by
    have hte_cv : h.trail_end.toNat ≤ h.cur_vars.toNat := inv.bounds.dense.trail_end_le
    have hcv_mv : h.cur_vars.toNat ≤ h.max_vars.toNat := inv.bounds.dense.cur_vars_le
    have hmv := inv.bounds.dense.max_vars_lt
    unfold dimacsBound at hmv
    rw [ih_te] at hte_cv; omega
  have hp1 : (st.prop + 1#64).toNat = st.prop.toNat + 1 := bv64_add1_toNat (by omega)
  have hf_pos : 0 < st.fuel.toNat := bv64_toNat_pos_of_ne_zero hfuel_nz
  have hf1 : (st.fuel - 1#64).toNat = st.fuel.toNat - 1 := bv64_sub1_toNat hfuel_nz
  have hmeas : st'.measure < st.measure := by
    dsimp only [PropOuterState.measure, st']; rw [hf1]; omega
  have hte1_ge : st.tend.toNat ≤ te1.toNat := by
    have := ho.trail_ext.trail_end_ge
    rw [ih_te, oh_te] at this; exact this
  have hconfl_0 : h'.confl_type = h.confl_type ∧ h'.confl_ref = h.confl_ref ∧
      h'.confl_lit0 = h.confl_lit0 ∧ h'.confl_lit1 = h.confl_lit1 :=
    ho.confl_pres.2 rfl
  have hmem_pres_0 : PropSearchHdrPres h0 hMem' := inv.hdr_pres.trans ho.mem_pres
  have hnext_pres_0 : PropSearchHdrPres h0 hNext :=
    inv.hdr_pres.trans (ho.hdr_pres.trans (propSearchHdrPres_set_unfl_unass h' uf1 ua1))
  have hsync_next : hNext.trail_end = te1 ∧ hNext.unflushed = uf1 ∧ hNext.unassigned = ua1 ∧
      hNext.cur_vars = h0.cur_vars ∧ hNext.max_vars = h0.max_vars ∧
      hNext.arena_len = h0.arena_len ∧ hNext.cur_level = h0.cur_level ∧
      hNext.dense_mode = 0#64 ∧ hNext.inconsistent = h0.inconsistent ∧ hNext.oom = 0#64 ∧
      hNext.probing = h0.probing ∧ hNext.confl_type = h0.confl_type ∧
      hNext.confl_ref = h0.confl_ref ∧ hNext.confl_lit0 = h0.confl_lit0 ∧
      hNext.confl_lit1 = h0.confl_lit1 ∧ hNext.search_ticks = h0.search_ticks ∧
      hNext.delayed_cap = h0.delayed_cap ∧ hNext.switched = h0.switched ∧
      hNext.stable = h0.stable := by
    refine ⟨oh_te, rfl, rfl, oh_cv.trans ih_cv, oh_mv.trans ih_mv, oh_al.trans ih_al,
      oh_cl.trans ih_cl, oh_dm, oh_inc.trans ih_inc, oh_oom, oh_pr.trans ih_pr,
      hconfl_0.1.trans ih_ct, hconfl_0.2.1.trans ih_cr, hconfl_0.2.2.1.trans ih_c0,
      hconfl_0.2.2.2.trans ih_c1, oh_st.trans ih_st,
      by rw [hnext_pres_0.exact_eq]; cases h0; rfl,
      by rw [hnext_pres_0.exact_eq]; cases h0; rfl,
      by rw [hnext_pres_0.exact_eq]; cases h0; rfl⟩
  have hcore' : CoreWitnessInv F0 F_cur hNext vs' := by
    refine coreWitnessInv_set_unfl_unass ?_ uf1 ua1
    exact coreWitnessInv_restore_watches ho.nw oh_dm ho.watches
  have hbounds' : PropSearchHdrBounds hNext :=
    propSearchHdrBounds_of_eqs ho.bounds rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hlens' : ArrLensOk hNext propSearchArrs vs' := fun a ha => by
    have := ho.lens a ha; cases a <;> exact this
  have hlp' : DenseWatchLargeOk hNext vs' := fun _ l hl => by
    have hlo := ho.large_pairs l hl
    simp only [show (0#64 = 2#64) = False by decide, ↓reduceIte] at hlo
    dsimp only [hNext]
    simp only [FullHdr.set_unassigned, FullHdr.set_unflushed, oh_oom, oh_al, oh_cv]
    rw [← oh_al, ← oh_cv]
    exact hlo
  have hm_pack : (Eq (hMem'.At ctx.hp) ⋆ ArrSet hNext propSearchArrs vs' ⋆
      (array64 (ctx.hp - 2304#64) ext ⋆ R)) m' := by
    have hc := ArrSet.congr_hdr (h := h') (h' := hNext) rfl (as := propSearchArrs) (vs := vs')
    rw [← hc]
    have hm0 := ho.mem
    framecalc
  refine ⟨{
    ctx_valid := PropStaticCtx.valid_congr inv.ctx_valid ho.cfg_eq
      (by exact hsync_next.2.2.2.2.2.2.1.trans ih_cl.symm)
      (by exact hsync_next.2.2.2.2.2.2.2.2.2.2.1.trans ih_pr.symm)
    cfg_mem := inv.cfg_eq.trans ho.cfg_mem
    cfg_eq := inv.cfg_eq.trans ho.cfg_eq
    mem_pres := hmem_pres_0
    mem_tp := ho.mem_tp
    mem_sync := ⟨om_wl, om_wu, om_oom, om_pr.trans ih_pr, om_dm, om_inc.trans ih_inc,
      om_cl.trans ih_cl, om_cv.trans ih_cv, om_mv.trans ih_mv, om_al.trans ih_al,
      om_st.trans ih_st, oh_ct.symm.trans (hconfl_0.1.trans ih_ct),
      oh_cr.symm.trans (hconfl_0.2.1.trans ih_cr),
      oh_c0.symm.trans (hconfl_0.2.2.1.trans ih_c0),
      oh_c1.symm.trans (hconfl_0.2.2.2.trans ih_c1)⟩
    hdr_pres := hnext_pres_0
    hdr_sync := hsync_next
    wstk_eq := ho.wp_eq
    prop_ge := by dsimp only [st']; rw [hp1]; exact Nat.le_trans inv.prop_ge (Nat.le_succ _)
    prop_le := by dsimp only [st']; rw [hp1]; omega
    tend_ge := Nat.le_trans inv.tend_ge hte1_ge
    fuel_le := by dsimp only [st']; rw [hf1]; exact Nat.le_trans (Nat.sub_le _ 1) inv.fuel_le
    fuel_lt := fun _ => by dsimp only [st']; rw [hf1]; have := inv.fuel_le; omega
    bounds := hbounds'
    lens := hlens'
    unowned := fun a ha => (ho.unowned a ha).trans (inv.unowned a ha)
    core := hcore'
    large_pairs := hlp'
    nodup := ho.nodup
    arena_perm := arenaPermEq_trans inv.arena_perm (ih_al ▸ ho.perm_eq)
    trail_ext := propTrailExt_trans ih_cv inv.trail_ext
      ⟨ho.trail_ext.trail_end_ge, ho.trail_ext.trail_pres, ho.trail_ext.values_pres,
        ho.trail_ext.level_pres, ho.trail_ext.trail_pos_pres⟩
    rsns_pres := propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres
    vals_lvl_pres := propValsLvlPres_trans ih_cv inv.vals_lvl_pres ho.vals_lvl_pres
    no_large := fun hnol => ho.no_large (inv.no_large hnol)
    delayed_zero := fun hz => (ho.delayed_zero (ih_dc.symm ▸ hz)).trans (inv.delayed_zero hz)
    mem := hm_pack }, hmeas⟩

/-! ## 2. Post-Overflow Exit Continuation & Main Loop Body WP -/

private theorem outer_carve_twl {hMem h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hMem.At hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.level vs.level ⋆
      (Eq (hMem.At hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.trail, .watch_vec, .level])) vs ⋆
        R)) m := by
  rw [ArrSet.carve [.trail, .watch_vec, .level] (by decide) propSearchArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get] at hm
  framecalc

private theorem outer_onBrk_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState} {R : Mem 64 → Prop}
    {ignoreVal te1 ua1 uf1 tk1 wp' cf' : BitVec 64}
    {hMem' h' : FullHdr} {vs' : ArrVals} {mOld m' mBreak : Mem 64}
    {gu' : List (BitVec 32)}
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hign_val : mode.useIgnore = true → ctx.ignore_ref = ignoreVal)
    (hno_ign : mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld)
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64)
    (ho : PropOvfFlushExit mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' cf' hMem' h' vs'
      (array64 (ctx.hp - 2304#64) ext ⋆ R) m')
    (hcf0 : cf' ≠ 0#64)
    (hlen_gu : gu'.length = 64) (h23_gu : gu'[23]? = vs'.glue_used[23]?)
    (hmBreak : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs (vs'.set .glue_used gu') ⋆
      (array64 (ctx.hp - 2304#64) ext ⋆ R)) mBreak)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0 hFin
        ext ext' vs0 vsFin r →
      (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ =>
          Blocks.cons
            (fun _ =>
              outerSt i64 ctx.hp 168 (Arg.var (st.fuel - 1#64)) <|
              outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
              outerSt i64 ctx.hp 152 (Arg.var p1) <|
              outerSt i64 ctx.hp 144 (Arg.var te1) <|
              outerSt i64 ctx.hp 792 (Arg.var ua1) <|
              outerSt i64 ctx.hp 512 (Arg.var uf1) <|
              ticksWrapExpr mode.dynProb ctx.hp tk1 (Expr.ret (Arg.var cf', ())))
            Blocks.nil)
        (fun j =>
          outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 =>
          Expr.jnz (Arg.var hcf2)
            (outerSt i64 ctx.hp 760 (Arg.imm 1) (Expr.jump j.1 ()))
            (Expr.jump j.1 ()))) mBreak := by
  obtain ⟨ih_te, _, _, ih_cv, ih_mv, ih_al, ih_cl, _, ih_inc, _, ih_pr, ih_ct, ih_cr, ih_c0,
    ih_c1, ih_st, ih_dc, _, _⟩ := inv.hdr_sync
  obtain ⟨om_wl, om_wu, om_oom, om_pr, _, _, _, _, _, _, om_st⟩ := ho.mem_sync
  obtain ⟨oh_te, oh_cv, oh_mv, oh_al, oh_cl, oh_dm, oh_inc, _, oh_pr, oh_ct, oh_cr, oh_c0,
    oh_c1, oh_st⟩ := ho.hdr_sync
  have hcf_cases := ho.cf_cases
  have hte_lt32 : st.tend.toNat < 2 ^ 32 := by
    have hte_cv := inv.bounds.dense.trail_end_le
    have hcv_mv := inv.bounds.dense.cur_vars_le
    have hmv := inv.bounds.dense.max_vars_lt
    unfold dimacsBound at hmv; rw [ih_te] at hte_cv; omega
  have hp1 : (st.prop + 1#64).toNat = st.prop.toNat + 1 := bv64_add1_toNat (by omega)
  have hte1_ge : st.tend.toNat ≤ te1.toNat := by
    have := ho.trail_ext.trail_end_ge
    rw [ih_te, oh_te] at this; exact this
  have hp1_le : (st.prop + 1#64).toNat ≤ te1.toNat := by rw [hp1]; omega
  have hf_pos : 0 < st.fuel.toNat := bv64_toNat_pos_of_ne_zero hfuel_nz
  have hf1_lt : (st.fuel - 1#64).toNat < h0.fuel.toNat := by
    rw [bv64_sub1_toNat hfuel_nz]; have := inv.fuel_le; omega
  let oomOut : BitVec 64 := if cf' = 2#64 then 1#64 else 0#64
  let hMemOom := hMem'.set_oom oomOut
  let vsFin : ArrVals := { vs' with glue_used := gu' }
  have hvsFin_set : vs'.set .glue_used gu' = vsFin := by cases vs'; rfl
  have hmBreak' : (Eq (hMem'.At ctx.hp) ⋆ ArrSet h' propSearchArrs vsFin ⋆
      (array64 (ctx.hp - 2304#64) ext ⋆ R)) mBreak := by
    rw [← hvsFin_set]; exact hmBreak
  clear hmBreak
  have hvlp_out : PropValsLvlPres h0 vs0 vs' :=
    propValsLvlPres_trans ih_cv inv.vals_lvl_pres ho.vals_lvl_pres
  have hnl_out : PropNoLarge h0 vs0 → PropNoLarge h' vs' :=
    fun hnol => ho.no_large (inv.no_large hnol)
  refine wp_join0 (fun m'' =>
    (Eq (hMemOom.At ctx.hp) ⋆ ArrSet h' propSearchArrs vsFin ⋆
      (array64 (ctx.hp - 2304#64) ext ⋆ R)) m'') ?_ ?_
  · intro J m'' hm''
    rw [Blocks.get_here]
    dsimp only [outerSt, outerBin, cLet, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          let hMemFin := ((((hMemOom.set_fuel (st.fuel - 1#64)).set_propagated
            (st.prop + 1#64)).set_trail_end te1).set_unassigned ua1).set_unflushed uf1
          have hpres_oom : PropSearchHdrPres hMem' hMemOom := ⟨by cases hMem'; rfl⟩
          have hpres_mem : PropSearchHdrPres h0 hMemFin :=
            (inv.hdr_pres.trans ho.mem_pres).trans
              (hpres_oom.trans (propSearchHdrPres_set_five hMemOom _ _ _ _ _))
          have hpres_post : PropSearchHdrPres h0 h' := inv.hdr_pres.trans ho.hdr_pres
          have hmem_fields : hMemFin.unassigned = ua1 ∧ hMemFin.unflushed = uf1 ∧
              hMemFin.wlen = h'.wlen ∧ hMemFin.wusable = h'.wusable ∧
              hMemFin.fuel = st.fuel - 1#64 ∧
              hMemFin.confl_type = h'.confl_type ∧ hMemFin.confl_ref = h'.confl_ref ∧
              hMemFin.confl_lit0 = h'.confl_lit0 ∧ hMemFin.confl_lit1 = h'.confl_lit1 ∧
              hMemFin.oom = oomOut ∧ hMemFin.trail_end = te1 ∧
              hMemFin.propagated = st.prop + 1#64 ∧
              hMemFin.search_ticks = h0.search_ticks ∧ hMemFin.probing = h0.probing :=
            ⟨rfl, rfl, om_wl, om_wu, rfl, oh_ct.symm, oh_cr.symm, oh_c0.symm, oh_c1.symm,
              rfl, rfl, rfl, om_st.trans ih_st, om_pr.trans ih_pr⟩
          have hpost_fields : h'.wlen = h'.wlen ∧ h'.wusable = h'.wusable ∧
              h'.trail_end = te1 ∧ h'.dense_mode = 0#64 ∧
              h'.inconsistent = h0.inconsistent ∧ h'.cur_level = h0.cur_level ∧
              h'.cur_vars = h0.cur_vars ∧ h'.max_vars = h0.max_vars ∧
              h'.arena_len = h0.arena_len :=
            ⟨rfl, rfl, oh_te, oh_dm, oh_inc.trans ih_inc, oh_cl.trans ih_cl,
              oh_cv.trans ih_cv, oh_mv.trans ih_mv, oh_al.trans ih_al⟩
          have hnwFin :
              CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vsFin) := by
            rw [← hvsFin_set, show emptyWatchArrs h' (vs'.set .glue_used gu') =
                (emptyWatchArrs h' vs').set .glue_used gu' from by cases vs'; rfl]
            exact coreWitnessInv_set_glue_used ho.nw gu'
          have hlFin : ArrLensOk h' propSearchArrs vsFin := by
            rw [← hvsFin_set]; exact propArrLensOk_set ho.lens hlen_gu
          have hunownFin : ∀ a, a ∉ propSearchArrs → vsFin.get a = vs0.get a := fun a ha => by
            have hne : a ≠ .glue_used := fun heq => by subst heq; exact ha (by decide)
            rw [← hvsFin_set, ArrVals.get_set_ne vs' hne gu']
            exact (ho.unowned a ha).trans (inv.unowned a ha)
          have hgu23Fin : vsFin.glue_used[23]? = vs0.glue_used[23]? :=
            h23_gu.trans (congrArg (·[23]?) hvlp_out.2.2)
          have hteFin : PropTrailExt h h' vs vsFin :=
            ⟨ho.trail_ext.trail_end_ge, ho.trail_ext.trail_pres, ho.trail_ext.values_pres,
              ho.trail_ext.level_pres, ho.trail_ext.trail_pos_pres⟩
          refine outerExitToPost_wp (doFlush := false) hAddTicks hm6 hdyn hmode_cb
            (by simp [hcf0]) hpres_mem hpres_post hmem_fields hpost_fields
            ho.bounds hlFin hunownFin hgu23Fin hnwFin ho.watches ho.large_pairs ho.nodup
            (arenaPermEq_trans inv.arena_perm (ih_al ▸ ho.perm_eq))
            hvlp_out.1 hvlp_out.2.1
            (propTrailExt_trans ih_cv inv.trail_ext hteFin)
            (propTrailRsnsPres_trans inv.trail_ext inv.rsns_pres ho.rsns_pres)
            hnl_out (fun hz => (ho.delayed_zero (ih_dc.symm ▸ hz)).trans (inv.delayed_zero hz))
            hp1_le hprop_lt_entry (Nat.le_of_lt hf1_lt) ?_ ?_ ?_ ?_ ?_ rfl
            (by framecalc) hQ
          · cases hb : mode.stopOnConfl <;> simp only [hb, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hcf_cases ⊢
            · exact hcf_cases
            · exact hcf_cases
          · intro hbd
            have hsf : mode.stopOnConfl = false := by
              cases h : mode.stopOnConfl <;> simp [h] at hbd ⊢
            obtain ⟨c1, c2, c3, c4⟩ := ho.confl_pres.1 hsf
            exact ⟨c1.trans ih_ct, c2.trans ih_cr, c3.trans ih_c0, c4.trans ih_c1⟩
          · intro h0z; exact absurd h0z hcf0
          · intro hb h1
            have hstop : mode.stopOnConfl = true := by
              cases h : mode.stopOnConfl <;> simp [h] at hb ⊢
            obtain ⟨_, hcok, hlg⟩ := ho.on_confl h1
            have hcokFin : PropConflictOkW F_cur h' vsFin :=
              ⟨hcok.type_ok, hcok.bin, hcok.large⟩
            dsimp only [Arg.val] at h1
            refine ⟨hf1_lt, by simp [oomOut, h1], hcokFin, fun ht => ?_⟩
            have h2 := hlg ht
            by_cases hu : mode.useIgnore = true
            · rw [← hign_val hu]; exact h2.2 hu
            · have huf : mode.useIgnore = false := Bool.eq_false_iff.mpr hu
              have hcf2 : h'.confl_ref.toNat < 2147483648 := h2.1
              rw [hno_ign huf]
              intro heq; rw [heq] at hcf2; exact absurd hcf2 (by decide)
          · intro h2; dsimp only [Arg.val] at h2; left; simp [oomOut, h2]
  · intro J hJ
    dsimp only [outerCmp64, outerSt, cLet, cSt]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h2 : cf' = 2#64 := by assumption
          have ho1 : oomOut = 1#64 := by simp [oomOut, h2]
          dsimp only [hMemOom]
          rw [ho1]
          framecalc
      · ftactic =>
          have hn2 : cf' ≠ 2#64 := by assumption
          have ho0 : oomOut = 0#64 := by simp [oomOut, hn2]
          have heq : hMem'.set_oom 0#64 = hMem' := by
            cases hMem'; simp only [FullHdr.set_oom]; congr 1; exact om_oom.symm
          dsimp only [hMemOom]
          rw [ho0, heq]
          framecalc using hmBreak'

private theorem outer_postOvf_exit_cont_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState} {R : Mem 64 → Prop}
    {m : Mem 64} {j0 : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {ignoreVal te1 ua1 uf1 tk1 wp' cf' : BitVec 64}
    {hMem' h' : FullHdr} {vs' : ArrVals} {m' : Mem 64}
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hExtGet : mode.dynProb = false → Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : mode.dynProb = false → Γ.Has "kissat_ext_set64" extSet64Spec)
    (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hign_val : mode.useIgnore = true → ctx.ignore_ref = ignoreVal)
    (hno_ign : mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m)
    (hprop_lt : st.prop.toNat < st.tend.toNat) (hfuel_nz : st.fuel ≠ 0#64)
    (hRec : ∀ stNext hMemNext hNext vsNext mNext,
      PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMemNext hNext vsNext stNext R mNext →
      stNext.measure < st.measure →
      j0 stNext.proj mNext)
    (ho : PropOvfFlushExit mode F0 F_cur ctx h vs te1 ua1 uf1 tk1 wp' cf' hMem' h' vs'
      (array64 (ctx.hp - 2304#64) ext ⋆ R) m')
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0 hFin
        ext ext' vs0 vsFin r →
      (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X
      (outerCmp64 CmpOp.ne (Arg.var cf') (Arg.imm 0) fun hcf =>
       let onBrk :=
         Expr.group (sig := [[]])
           (fun _ =>
             Blocks.cons
               (fun _ =>
                 outerSt i64 ctx.hp 168 (Arg.var (st.fuel - 1#64)) <|
                 outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
                 outerSt i64 ctx.hp 152 (Arg.var p1) <|
                 outerSt i64 ctx.hp 144 (Arg.var te1) <|
                 outerSt i64 ctx.hp 792 (Arg.var ua1) <|
                 outerSt i64 ctx.hp 512 (Arg.var uf1) <|
                 ticksWrapExpr mode.dynProb ctx.hp tk1 (Expr.ret (Arg.var cf', ())))
               Blocks.nil)
           (fun j =>
             outerCmp64 CmpOp.eq (Arg.var cf') (Arg.imm 2) fun hcf2 =>
             Expr.jnz (Arg.var hcf2)
               (outerSt i64 ctx.hp 760 (Arg.imm 1) (Expr.jump j.1 ()))
               (Expr.jump j.1 ()))
       Expr.jnz (Arg.var hcf)
         (if !mode.dynProb then searchBreakExtDecrExpr ctx.hp cf' onBrk else onBrk)
         (outerBin OpCode.add (Arg.var st.prop) (Arg.imm 1) fun p1 =>
          Expr.jump j0 (Arg.var p1, Arg.var te1, Arg.var wp', Arg.var (st.fuel - 1#64),
            Arg.var ua1, Arg.var uf1, Arg.var tk1, ()))) m' := by
  by_cases hcf0 : cf' = 0#64
  · subst hcf0
    obtain ⟨inv', hmeas'⟩ := outer_step_cont_inv inv hprop_lt hfuel_nz ho
    have hm_m' := ho.mem
    dsimp only [outerCmp64, outerBin, cLet]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hRec _ _ _ _ m' inv' hmeas'
  · have hm_m' := ho.mem
    dsimp only [outerCmp64, cLet]
    sym =>
      fsteps_nogrp
      · ftactic =>
          by_cases hdp_f : mode.dynProb = false
          · have hndp : (!mode.dynProb) = true := by simp [hdp_f]
            rw [hndp]; simp only [↓reduceIte]
            have hcfg'_mem : h'.CfgEq hMem' :=
              (inv.hdr_pres.trans ho.hdr_pres).cfg.symm.trans (inv.hdr_pres.trans ho.mem_pres).cfg
            have hgu_len' : vs'.glue_used.length = 64 := ho.lens .glue_used (by decide)
            refine searchBreakExtDecrExpr_wp (hExtGet hdp_f) (hExtSet hdp_f) hcfg'_mem hgu_len'
              (by framecalc using hm_m') ?_
            intro gu' mBreak hlen_gu h23_gu hmBreak
            exact outer_onBrk_wp hAddTicks hm6 hdyn hmode_cb hign_val hno_ign hprop_lt_entry
              inv hprop_lt hfuel_nz ho hcf0 hlen_gu h23_gu hmBreak hQ
          · have hndp : (!mode.dynProb) = false := by revert hdp_f; cases mode.dynProb <;> simp
            rw [hndp]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hself : vs'.set .glue_used vs'.glue_used = vs' := by cases vs'; rfl
            exact outer_onBrk_wp (gu' := vs'.glue_used) hAddTicks hm6 hdyn hmode_cb hign_val
              hno_ign hprop_lt_entry inv hprop_lt hfuel_nz ho hcf0
              (ho.lens .glue_used (by decide)) rfl (by rw [hself]; exact hm_m') hQ

private theorem outer_early_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {mOld mNew : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ctx : PropStaticCtx} {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {hMem h : FullHdr} {vs : ArrVals} {st : PropOuterState} {R : Mem 64 → Prop}
    {ignoreVal retVal : BitVec 64} {fuelOut : BitVec 64} {doFlush : Bool}
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hm6 : M6Geom ctx.hp ext) (hdyn : mode.dynProb = false → h0.probing = 0#64)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hdoFl : doFlush = (!mode.dynProb && decide (retVal = 0#64)))
    (hprop_lt_entry : h0.propagated.toNat < h0.trail_end.toNat)
    (inv : PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R mOld)
    (hf_eq : fuelOut = st.fuel)
    (hret : (retVal = 0#64 ∧ st.prop = st.tend) ∨ (retVal = 2#64 ∧ fuelOut = 0#64))
    (hm'' : (Eq ((((((hMem.set_fuel fuelOut).set_propagated st.prop).set_trail_end
      st.tend).set_unassigned st.unass).set_unflushed st.unfl).At ctx.hp) ⋆
      array64 (ctx.hp - 2304#64) ext ⋆ ArrSet h propSearchArrs vs ⋆ R) mNew)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur ctx.hp h0 hFin
        ext ext' vs0 vsFin r →
      (PropSearchM6Mem ctx.hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X (ticksWrapExpr mode.dynProb ctx.hp st.ticks
      (if doFlush then searchRootFlushExpr false st.unfl ctx.hp
       else Expr.ret (Arg.imm retVal, ()))) mNew := by
  let hMemFin := ((((hMem.set_fuel fuelOut).set_propagated st.prop).set_trail_end
    st.tend).set_unassigned st.unass).set_unflushed st.unfl
  obtain ⟨mwl, mwu, moom, mpr, _, _, _, _, _, _, mst, mct, mcr, mc0, mc1⟩ := inv.mem_sync
  obtain ⟨ih_te, _, _, ih_cv, ih_mv, ih_al, ih_cl, ih_dm, ih_inc, ih_oom, ih_pr, ih_ct,
    ih_cr, ih_c0, ih_c1, ih_st, _, _, _⟩ := inv.hdr_sync
  have hpres_mem : PropSearchHdrPres h0 hMemFin :=
    inv.mem_pres.trans (propSearchHdrPres_set_five hMem _ _ _ _ _)
  have hmem_fields : hMemFin.unassigned = st.unass ∧ hMemFin.unflushed = st.unfl ∧
      hMemFin.wlen = h.wlen ∧ hMemFin.wusable = h.wusable ∧ hMemFin.fuel = fuelOut ∧
      hMemFin.confl_type = h.confl_type ∧ hMemFin.confl_ref = h.confl_ref ∧
      hMemFin.confl_lit0 = h.confl_lit0 ∧ hMemFin.confl_lit1 = h.confl_lit1 ∧
      hMemFin.oom = 0#64 ∧ hMemFin.trail_end = st.tend ∧ hMemFin.propagated = st.prop ∧
      hMemFin.search_ticks = h0.search_ticks ∧ hMemFin.probing = h0.probing :=
    ⟨rfl, rfl, mwl, mwu, rfl, mct.trans ih_ct.symm, mcr.trans ih_cr.symm,
     mc0.trans ih_c0.symm, mc1.trans ih_c1.symm, moom, rfl, rfl, mst, mpr⟩
  have hpost_fields : h.wlen = h.wlen ∧ h.wusable = h.wusable ∧
      h.trail_end = st.tend ∧ h.dense_mode = 0#64 ∧
      h.inconsistent = h0.inconsistent ∧ h.cur_level = h0.cur_level ∧
      h.cur_vars = h0.cur_vars ∧ h.max_vars = h0.max_vars ∧
      h.arena_len = h0.arena_len :=
    ⟨rfl, rfl, ih_te, ih_dm, ih_inc, ih_cl, ih_cv, ih_mv, ih_al⟩
  have hlar : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
        0#64 h.cur_vars.toNat l
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l)) := by
    intro l hl
    have hlo := inv.large_pairs ih_dm l hl
    rwa [ih_oom] at hlo
  refine outerExitToPost_wp hAddTicks hm6 hdyn hmode_cb hdoFl hpres_mem inv.hdr_pres hmem_fields
    hpost_fields inv.bounds inv.lens inv.unowned (congrArg (·[23]?) inv.vals_lvl_pres.2.2)
    (coreWitnessInv_to_emptyWatches inv.core ih_dm)
    (coreWitnessInv_toWatchesInv inv.core ih_dm) hlar inv.nodup inv.arena_perm
    inv.vals_lvl_pres.1 inv.vals_lvl_pres.2.1
    inv.trail_ext inv.rsns_pres inv.no_large inv.delayed_zero inv.prop_le hprop_lt_entry
    (by rw [hf_eq]; exact inv.fuel_le) ?_ ?_ ?_ ?_ ?_ rfl hm'' hQ
  · cases mode.stopOnConfl <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> rcases hret with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · intro _; exact ⟨ih_ct, ih_cr, ih_c0, ih_c1⟩
  · intro hr0
    rcases hret with ⟨rfl, hpeq⟩ | ⟨rfl, _⟩
    · refine ⟨hpeq, fun _ => ih_ct, fun _ => rfl, fun _ => ?_⟩
      rw [hf_eq]
      apply inv.fuel_lt
      rw [hpeq]
      exact Nat.lt_of_lt_of_le hprop_lt_entry inv.tend_ge
    · cases hr0
  · intro _ hr1
    rcases hret with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hr1
  · intro hr2
    rcases hret with ⟨rfl, _⟩ | ⟨rfl, hfz⟩
    · cases hr2
    · exact Or.inr hfz

private theorem outer_afterRec_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals} {hp : BitVec 64}
    {recPh : Bool} {R : Mem 64 → Prop}
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hExtGet : mode.dynProb = false → Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : mode.dynProb = false → Γ.Has "kissat_ext_set64" extSet64Spec)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hm6 : M6Geom hp ext) (hb0 : PropSearchHdrBounds h0)
    (hl0 : ArrLensOk h0 propSearchArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hdm0 : h0.dense_mode = 0#64)
    (hlt0 : h0.propagated.toNat < h0.trail_end.toNat)
    (hdyn0 : mode.dynProb = false → h0.probing = 0#64) (hoom0 : h0.oom = 0#64)
    (hrec : (mode.dynProb = true → recPh = decide (h0.probing = 0#64)) ∧
      (mode.dynProb = false → recPh = true ∧ h0.probing = 0#64))
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true → mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false ∧ ignoreVal = 4294967295#64)
    (hm : (PropSearchM6Mem hp h0 ext vs0 ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur hp h0 hFin
        ext ext' vs0 vsFin r →
      (PropSearchM6Mem hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X
      (outerAfterRecExpr mode hasIgnoreCheck ignoreArg hp h0.propagated h0.trail_end
        h0.watch_stk h0.values h0.watch_vec h0.arena h0.level h0.reason h0.trail h0.trail_pos
        h0.flags h0.phases h0.delayed (h0.delayed_cap * 3#64) h0.cur_level
        (BitVec.truncate 32 h0.cur_level) recPh) m := by
  unfold outerAfterRecExpr
  have hig64 : ignoreArg.val = ignoreVal := by
    cases hign_arg with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
  have hign_mode_in : hasIgnoreCheck = true →
      (mode.useIgnore = true → ignoreVal = ignoreArg.val) ∧
      (mode.useIgnore = false → ignoreVal = 4294967295#64) :=
    fun hc => ⟨fun _ => hig64.symm, hign_mode hc⟩
  have hno_ign_use : mode.useIgnore = false → ignoreVal = 4294967295#64 := by
    cases hc : hasIgnoreCheck
    · exact fun _ => (hno_ign hc).2
    · exact hign_mode hc
  dsimp only [outerBin, outerCmp64, outerLd, outerSt, cLet, cLd, cSt]
  c0_hcall hWm
  let Rwm := Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆ R
  have hm_wm : (array64 (hp - 2304#64) ext ⋆ Rwm) m := by
    dsimp only [PropSearchM6Mem, Rwm] at hm ⊢; framecalc using hm
  clear hm
  refine ⟨ext, Rwm, hm6, hm_wm, fun wm _ hm_wm' => ?_⟩
  have hm_m : (Eq (h0.At hp) ⋆ ArrSet h0 propSearchArrs vs0 ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by
    dsimp only [Rwm] at hm_wm'; framecalc using hm_wm'
  clear hm_wm hm_wm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        let bigbig := wm &&& 2#64 != 0#64
        let ig64 := ignoreArg.val
        let ctx : PropStaticCtx :=
          ⟨hp, h0.values, h0.flags, h0.level, h0.reason, h0.trail, h0.trail_pos,
            h0.watch_vec, h0.arena, h0.phases, h0.delayed, h0.delayed_cap * 3#64,
            h0.cur_level, BitVec.truncate 32 h0.cur_level, recPh, bigbig, ig64⟩
        let Inv0 : PropOuterState → Mem 64 → Prop := fun st m' =>
          ∃ hMem h vs, PropOuterInv mode F0 F_cur ctx h0 ext vs0 hMem h vs st R m'
        refine wp_while_state (ts := [i64, i64, i64, i64, i64, i64, i64])
          PropOuterState.proj PropOuterState.measure Inv0 ?_ ?_
        · intro J0 hJ0
          let st0 : PropOuterState :=
            { prop := h0.propagated, tend := h0.trail_end, wstk := h0.watch_stk,
              fuel := h0.fuel, unass := h0.unassigned, unfl := h0.unflushed, ticks := 0#64 }
          have hctx0 : PropStaticCtx.Valid mode ctx h0 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrec.1, hrec.2⟩
          exact hJ0 st0 m ⟨h0, h0, vs0,
            { ctx_valid := hctx0
              cfg_mem := FullHdr.CfgEq.refl h0
              cfg_eq := FullHdr.CfgEq.refl h0
              mem_pres := PropSearchHdrPres.refl h0
              mem_tp := ⟨hb0.dense.trail_end_le, hb0.dense.propagated_le⟩
              mem_sync := ⟨rfl, rfl, hoom0, rfl, hdm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl⟩
              hdr_pres := PropSearchHdrPres.refl h0
              hdr_sync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdm0, rfl, hoom0, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
              wstk_eq := rfl
              prop_ge := Nat.le_refl _
              prop_le := hb0.dense.propagated_le
              tend_ge := Nat.le_refl _
              fuel_le := Nat.le_refl _
              fuel_lt := fun h => absurd h (Nat.lt_irrefl _)
              bounds := hb0
              lens := hl0
              unowned := fun _ _ => rfl
              core := hcw0
              large_pairs := hwat0
              nodup := hnd0
              arena_perm := arenaPermEq_refl h0.arena_len.toNat vs0.arena
              trail_ext := propTrailExt_refl h0 vs0
              rsns_pres := propTrailRsnsPres_refl h0 vs0
              vals_lvl_pres := propValsLvlPres_refl h0 vs0
              no_large := id
              delayed_zero := fun _ => rfl
              mem := by framecalc }⟩
        · intro J0 st m' ⟨hMem, h, vs, inv⟩ hRec
          rw [Blocks.get_here]
          dsimp only [PropOuterState.proj, Prod.fst, Prod.snd]
          have hmem_m' : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆
              (array64 (ctx.hp - 2304#64) ext ⋆ R)) m' := inv.mem
          obtain ⟨_, _, _, _, _, _, _, _, _, _, om_st, _, _, om_c0, om_c1⟩ := inv.mem_sync
          obtain ⟨ih_te, _, _, ih_cv, _, _, ih_cl, ih_dm, _, _, ih_pr, ih_ct, ih_cr, ih_c0,
            ih_c1, ih_st, _, _, _⟩ := inv.hdr_sync
          obtain ⟨_, _, hlv_c, _, htr_c, _, hwv_c, har_c, _, hdel_c, _, _, _, _, _⟩ :=
            inv.ctx_valid
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hfeq_z : st.fuel = 0#64 := by assumption
                refine outer_early_exit_wp (doFlush := false) hAddTicks hm6 hdyn0 hmode_cb
                  (by simp) (hprop_lt_entry := hlt0) inv rfl (Or.inr ⟨rfl, hfeq_z⟩) ?_ hQ
                framecalc
            · ftactic =>
                have hlt_st : st.prop.toNat < st.tend.toNat := by assumption
                have hfeq_nz : st.fuel ≠ 0#64 := by assumption
                have htrl_len : vs.trail.length = h.max_vars.toNat := inv.lens .trail (by decide)
                have hprop_h : st.prop.toNat < h.trail_end.toNat := by
                  rw [ih_te]; exact hlt_st
                have htrl_idx : st.prop.toNat < vs.trail.length := by
                  have := inv.bounds.dense.trail_end_le
                  have := inv.bounds.dense.cur_vars_le; omega
                have hmv := inv.bounds.dense.max_vars_lt
                unfold dimacsBound at hmv
                have hcv := inv.bounds.dense.cur_vars_le
                have h4 : (4#64).toNat = 4 := rfl
                have htrl_off : (st.prop * 4#64).toNat = st.prop.toNat * 4 := by
                  rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by omega)]
                let lit := vs.trail[st.prop.toNat]
                have hlit_eq : vs.trail[st.prop.toNat]? = some lit :=
                  List.getElem?_eq_getElem htrl_idx
                have hlit_get : (vs.trail[st.prop.toNat]?.getD 0#32).toNat = lit.toNat := by
                  rw [hlit_eq, Option.getD_some]
                have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                  have := inv.core.trail_lits_lt st.prop.toNat hprop_h
                  rwa [hlit_get] at this
                let nlit := lit ^^^ 1#32
                have hx := bv32_xor1_props hlit_lt
                have hnlit_lt : nlit.toNat < 2 * h.cur_vars.toNat := hx.1
                let nl64 := BitVec.zeroExtend 64 nlit <<< BitVec.signExtend 64 1#32
                have hnl64 : nl64.toNat = 2 * nlit.toNat := by
                  dsimp only [nl64]
                  have hs : BitVec.signExtend 64 1#32 = 1#64 := by decide
                  rw [hs]
                  exact bv64_shl1_u32 nlit
                have hwvo_off : (nl64 * 4#64).toNat = nl64.toNat * 4 := by
                  rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by omega)]
                have hnl64p1 : (nl64 + 1#64).toNat = nl64.toNat + 1 := bv64_add1_toNat (by omega)
                have hwvo1_off : ((nl64 + 1#64) * 4#64).toNat = (nl64.toNat + 1) * 4 := by
                  rw [BitVec.toNat_mul, hnl64p1, h4, Nat.mod_eq_of_lt (by omega)]
                have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
                  inv.lens .watch_vec (by decide)
                have hoff_idx : nl64.toNat < vs.watch_vec.length := by omega
                have hsz_idx : nl64.toNat + 1 < vs.watch_vec.length := by omega
                let off32 := vs.watch_vec[nl64.toNat]
                let sz32 := vs.watch_vec[nl64.toNat + 1]
                have hoff32_eq : vs.watch_vec[nl64.toNat]? = some off32 :=
                  List.getElem?_eq_getElem hoff_idx
                have hsz32_eq : vs.watch_vec[nl64.toNat + 1]? = some sz32 :=
                  List.getElem?_eq_getElem hsz_idx
                have hsz32_eq' : vs.watch_vec[(nl64 + 1#64).toNat]? = some sz32 := by
                  rwa [hnl64p1]
                have hsz_val : sz32 = vs.watch_vec[2 * nlit.toNat + 1] := by
                  have h1 := hsz32_eq
                  rw [hnl64, List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
                  exact h1.symm
                have htr_h : h0.trail = h.trail := (congrArg FullHdrCfg.trail inv.cfg_eq).symm
                have hwv_h : h0.watch_vec = h.watch_vec :=
                  (congrArg FullHdrCfg.watch_vec inv.cfg_eq).symm
                have hlv_h : h0.level = h.level := (congrArg FullHdrCfg.level inv.cfg_eq).symm
                have hm_carve := outer_carve_twl hmem_m'
                clear hmem_m'
                rw [← htr_h, ← hwv_h] at hm_carve
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hsz0 : BitVec.zeroExtend 64 sz32 = 0#64 := by
                        rw [hsz_val]; dsimp only [nlit, lit]; assumption
                      obtain ⟨inv', hmeas'⟩ := outer_step_sz0_inv inv hlt_st hfeq_nz
                      exact hRec _ m' hmeas' ⟨_, _, _, inv'⟩
                  · ftactic =>
                      have hsz_nz : BitVec.zeroExtend 64 sz32 ≠ 0#64 := by
                        rw [hsz_val]; dsimp only [nlit, lit]; assumption
                      have hlvl_len : vs.level.length = h.max_vars.toNat :=
                        inv.lens .level (by decide)
                      have hnv_eq :
                          (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat = nlit.toNat / 2 :=
                        bv32_lshr1_zext64_toNat nlit
                      have hnv_idx : (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat <
                          vs.level.length := by
                        rw [hnv_eq]; omega
                      have hlvl_off :
                          (BitVec.zeroExtend 64 (nlit >>> 1#32) * 4#64).toNat =
                            (BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat * 4 := by
                        have h4b : (4#64).toNat = 4 := rfl
                        rw [BitVec.toNat_mul, h4b, Nat.mod_eq_of_lt]
                        rw [hnv_eq]; omega
                      let nl_lvl := vs.level[(BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat]
                      have hnl_lvl_eq :
                          vs.level[(BitVec.zeroExtend 64 (nlit >>> 1#32)).toNat]? = some nl_lvl :=
                        List.getElem?_eq_getElem hnv_idx
                      rw [← hlv_h] at hm_carve
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            clear hm_carve
                            let off32' := vs.watch_vec[2 * nlit.toNat]
                            let sz32' := vs.watch_vec[2 * nlit.toNat + 1]
                            let nl_lvl' := vs.level[nlit.toNat / 2]
                            have hnl_lvl_get : nl_lvl' = vs.level[nlit.toNat / 2]?.getD 0#32 := by
                              rw [List.getElem?_eq_getElem (by omega :
                                nlit.toNat / 2 < vs.level.length), Option.getD_some]
                            have hsz_nz' : BitVec.zeroExtend 64 sz32' ≠ 0#64 := by
                              dsimp only [sz32', nlit, lit]; assumption
                            have hoff_eq : (BitVec.zeroExtend 64 off32').toNat =
                                watchOff vs.watch_vec nlit.toNat := by
                              dsimp only [watchOff, off32']
                              rw [BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (by omega : off32'.toNat < 2 ^ 64)]
                              rw [List.getElem?_eq_getElem (by omega :
                                2 * nlit.toNat < vs.watch_vec.length), Option.getD_some]
                            have hsz_eq : (BitVec.zeroExtend 64 sz32').toNat =
                                watchSize vs.watch_vec nlit.toNat := by
                              dsimp only [watchSize, sz32']
                              rw [BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (by omega : sz32'.toNat < 2 ^ 64)]
                              rw [List.getElem?_eq_getElem (by omega :
                                2 * nlit.toNat + 1 < vs.watch_vec.length), Option.getD_some]
                            let off := BitVec.zeroExtend 64 off32'
                            let sz := BitVec.zeroExtend 64 sz32'
                            let ed := off + sz
                            let tk1 := st.ticks + 1#64
                            let szs := (sz + 31#64) >>> 5#64
                            let tk' := tk1 + szs
                            obtain ⟨hinner, _, _, _, _⟩ := outer_init_inner_inv inv hlt_st
                              hlit_eq hoff_eq hsz_eq hsz_nz' rfl
                            have hnl_on : ∃ k < h.trail_end.toNat,
                                (vs.trail[k]?.getD 0#32).toNat = nlit.toNat ^^^ 1 :=
                              ⟨st.prop.toNat, hprop_h, by
                                rw [hlit_get, hx.2.2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
                            have hm0' : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆
                                (array64 (ctx.hp - 2304#64) ext ⋆ R)) m' := inv.mem
                            refine postOvfFlushExpr_wp hFlushSlow hFlushWatches hPushOvf hDeact
                              hwv_c har_c hdel_c inv.wstk_eq hnl64 hinner
                              (propSearchHdrPres_of_common inv.hdr_pres inv.mem_pres)
                              (om_c0.trans ih_c0.symm) (om_c1.trans ih_c1.symm)
                              (om_st.trans ih_st.symm) hnl_lvl_get hnl_on hign_arg hign_mode_in
                              (fun hfc => (hno_ign hfc).1) hm0' ?_
                            intro te1 ua1 uf1 tk1' wp' cf' hMem' h' vs' m'' ho
                            exact outer_postOvf_exit_cont_wp hAddTicks hExtGet hExtSet hm6 hdyn0
                              hmode_cb (fun _ => hig64) hno_ign_use hlt0 inv hlt_st hfeq_nz
                              (fun st' _ _ _ m'' inv' hm' => hRec st' m'' hm' ⟨_, _, _, inv'⟩)
                              ho hQ
            · ftactic =>
                have hnlt_st : ¬ st.prop.toNat < st.tend.toNat := by assumption
                have hpeq : st.prop = st.tend :=
                  BitVec.eq_of_toNat_eq (Nat.le_antisymm inv.prop_le (Nat.le_of_not_lt hnlt_st))
                refine outer_early_exit_wp (doFlush := !mode.dynProb) hAddTicks hm6 hdyn0
                  hmode_cb (by simp) (hprop_lt_entry := hlt0) inv rfl (Or.inl ⟨rfl, hpeq⟩) ?_ hQ
                framecalc

/-- Complete FrameCalc WP theorem for `outerLoopBodyExpr` across all `4` `PropSearch` modes. -/
public theorem outerLoopBodyExpr_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hasIgnoreCheck : Bool} {ignoreArg : Arg Val i64} {ignoreVal : BitVec 64}
    {h0 : FullHdr} {ext : List (BitVec 64)} {vs0 : ArrVals}
    {hp prop0 tend0 : BitVec 64} {R : Mem 64 → Prop}
    (hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hAddTicks : mode.dynProb = true → Γ.Has "kissat_add_ticks" addTicksSpec)
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec)
    (hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec)
    (hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec)
    (hExtGet : mode.dynProb = false → Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : mode.dynProb = false → Γ.Has "kissat_ext_set64" extSet64Spec)
    (hmode_cb : (!mode.dynProb) = true → (!mode.stopOnConfl) = false)
    (hm6 : M6Geom hp ext) (hb0 : PropSearchHdrBounds h0)
    (hl0 : ArrLensOk h0 propSearchArrs vs0)
    (hcw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena) (hdm0 : h0.dense_mode = 0#64)
    (hlt0 : h0.propagated.toNat < h0.trail_end.toNat)
    (hdyn0 : mode.dynProb = false → h0.probing = 0#64)
    (hprop0 : prop0 = h0.propagated) (htend0 : tend0 = h0.trail_end) (hoom0 : h0.oom = 0#64)
    (hign_arg : ignoreArg = Arg.var ignoreVal ∨ ignoreArg = Arg.imm ignoreVal)
    (hign_mode : hasIgnoreCheck = true → mode.useIgnore = false → ignoreVal = 4294967295#64)
    (hno_ign : hasIgnoreCheck = false → mode.useIgnore = false ∧ ignoreVal = 4294967295#64)
    (hm : (PropSearchM6Mem hp h0 ext vs0 ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (hFin : FullHdr) (ext' : List (BitVec 64)) (vsFin : ArrVals)
      (mFin : Mem 64),
      SearchPropPost (!mode.dynProb) (!mode.stopOnConfl) ignoreVal F0 F_cur hp h0 hFin
        ext ext' vs0 vsFin r →
      (PropSearchM6Mem hp hFin ext' vsFin ⋆ R) mFin → Q (r, ()) mFin) :
    wp Γ Q X (outerLoopBodyExpr mode hasIgnoreCheck ignoreArg hp prop0 tend0) m := by
  subst hprop0 htend0
  unfold outerLoopBodyExpr
  have hm_m : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h0 propSearchArrs vs0 ⋆ R) m := by
    dsimp only [PropSearchM6Mem] at hm; exact hm
  clear hm
  cases hdyn : mode.dynProb
  · simp only [Bool.false_eq_true, ↓reduceIte, outerLd, outerBin, cLet, cLd]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact outer_afterRec_wp hWm hAddTicks hFlushSlow hFlushWatches hPushOvf hDeact
            (fun _ => hExtGet hdyn) (fun _ => hExtSet hdyn) hmode_cb hm6 hb0 hl0
            hcw0 hwat0 hnd0 hdm0 hlt0 hdyn0 hoom0
            ⟨fun ht => absurd (hdyn.symm.trans ht) (by decide), fun _ => ⟨rfl, hdyn0 hdyn⟩⟩
            hign_arg hign_mode hno_ign (by dsimp only [PropSearchM6Mem]; framecalc) hQ
  · simp only [↓reduceIte, outerLd, outerBin, outerCmp64, cLet, cLd]
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact outer_afterRec_wp hWm hAddTicks hFlushSlow hFlushWatches hPushOvf hDeact
            hExtGet hExtSet hmode_cb hm6 hb0 hl0 hcw0 hwat0 hnd0 hdm0 hlt0 hdyn0 hoom0
            ⟨fun _ => by rw [Bool.eq_iff_iff]; simp [beq_iff_eq],
              fun hf => absurd (hdyn.symm.trans hf) (by decide)⟩
            hign_arg hign_mode hno_ign (by dsimp only [PropSearchM6Mem]; framecalc) hQ

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
