/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLargeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerLoop
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfTail
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PostOvfHandle
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# `J1`/`J2` Overflow-Flush Bridges & Flat State Structs (`Proofs.PropSearch.PostOvfFlushBase`)

Helper lemmas and flat loop state structures shared by `Proofs.PropSearch.PostOvfFlush`:
1. `ovf_tail_bridge` (`J1` compaction + delayed-watch flush tail)
2. `ovf_j1_from_inner`, `ovf_j1_from_confl`, `ovf_j1_from_oom`, `ovf_j2_step_ok`
3. Flat loop state structures (`OvfJ2ConflSt`, `OvfJ3ConflSt`, `OvfJ2BeyondSt`,
   `OvfJ3BeyondSt`, `OvfJ4St`, `OvfJ1St`).

Zero `Proof.*` imports (`R3`), zero `Src.*` imports, zero hub imports (`R9`), zero
`public section` (`R2`), `framecalc.check = true` (`R7`).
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
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `J1` Tail Compaction & Delayed-Flush Bridge -/

public theorem ovf_tail_bridge {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode : PropSearchMode} {F0 : CNF Nat} {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hOuter : FullHdr} {vsOuter : ArrVals} {notLit32 : BitVec 32}
    {wstkPtr nl64 te ua uf tk off p q ed di brk : BitVec 64}
    {hMem h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {kExit : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec)
    (hm_ctx : ctx.wvecPtr = hOuter.watch_vec) (hctx_del : ctx.delPtr = hOuter.delayed)
    (hnl64 : nl64.toNat = 2 * notLit32.toNat) (hwstk : wstkPtr = hOuter.watch_stk)
    (hj1 : PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32
      te ua uf tk off p q ed di brk hMem h vs R m)
    (hk : ∀ wp' cf' hMem' h' vs' m',
      PropOvfFlushExit mode F0 F_cur ctx hOuter vsOuter te ua uf tk wp' cf'
        hMem' h' vs' R m' →
      wp Γ Q X (kExit te ua uf tk wp' cf') m') :
    wp Γ Q X (postOvfTailExpr ctx wstkPtr nl64 off p q ed di brk
      (fun wp' cf' => kExit te ua uf tk wp' cf')) m := by
  have hm_wv : ctx.wvecPtr = h.watch_vec :=
    hm_ctx.trans (congrArg FullHdrCfg.watch_vec hj1.cfg_eq).symm
  have hctx_d : ctx.delPtr = h.delayed :=
    hctx_del.trans (congrArg FullHdrCfg.delayed hj1.cfg_eq).symm
  have hws : wstkPtr = h.watch_stk :=
    hwstk.trans (congrArg FullHdrCfg.watch_stk hj1.cfg_eq).symm
  have hc_hM : h.CfgEq hMem := FullHdr.CfgEq.trans hj1.cfg_eq.symm hj1.cfg_mem
  have hmem_cv : hMem.cur_vars = h.cur_vars :=
    hj1.mem_sync.2.2.2.2.2.2.2.1.trans hj1.hdr_sync.2.1.symm
  have hmem_mv : hMem.max_vars = h.max_vars :=
    hj1.mem_sync.2.2.2.2.2.2.2.2.1.trans hj1.hdr_sync.2.2.1.symm
  have hmem_al : hMem.arena_len = h.arena_len :=
    hj1.mem_sync.2.2.2.2.2.2.2.2.2.1.trans hj1.hdr_sync.2.2.2.1.symm
  have hmem_dc : hMem.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hc_hM
  let dlen := di.toNat / 3
  have hdi_eq : di.toNat = 3 * dlen := by have := hj1.del_mul3; omega
  refine postOvfTailExpr_wp (hSlice := hOuter) hFlushSlow hm_wv hctx_d hnl64 hws hj1.cfg_mem
    hj1.cfg_eq hj1.mem_sync.1 hj1.mem_sync.2.1 hmem_cv hmem_mv hmem_al hmem_dc
    hj1.mem_tp.1 hj1.mem_tp.2 hj1.bounds hj1.lens hj1.not_lt hj1.split_w hj1.split_pairs
    hj1.other_wlp hdi_eq hj1.del_bound hj1.del_ok hj1.del_pairs hj1.no_large hj1.mem ?_
  intro wp' cf' hMem' h' vs' m' hpt
  obtain ⟨wl, wu, heqM', heqh'⟩ := hpt.hMem'_eq
  have hp_M' : PropSearchHdrPres hOuter hMem' :=
    hj1.mem_pres.trans (by rw [heqM']; exact propSearchHdrPres_set_wlen_wusable _ _ _)
  have hp_h' : PropSearchHdrPres hOuter h' :=
    hj1.hdr_pres.trans (by rw [heqh']; exact propSearchHdrPres_set_wlen_wusable _ _ _)
  have hc_h' : h.CfgEq h' := by rw [heqh']; cases h; rfl
  have hc_M' : hMem.CfgEq hMem' := by rw [heqM']; cases hMem; rfl
  have hcf_cases :
      if mode.stopOnConfl then cf' = 0#64 ∨ cf' = 1#64 ∨ cf' = 2#64
      else cf' = 0#64 ∨ cf' = 2#64 := by
    have hbc := hj1.brk_cases
    cases hsm : mode.stopOnConfl
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
      rcases hpt.cf_cases with h | h
      · rw [h]; exact hbc
      · exact Or.inr h
    · simp only [hsm, ↓reduceIte] at hbc ⊢
      rcases hpt.cf_cases with h | h
      · rw [h]; exact hbc
      · exact Or.inr (Or.inr h)
  have hconfl_pres :
      (mode.stopOnConfl = false →
        h'.confl_type = hOuter.confl_type ∧ h'.confl_ref = hOuter.confl_ref ∧
        h'.confl_lit0 = hOuter.confl_lit0 ∧ h'.confl_lit1 = hOuter.confl_lit1) ∧
      (cf' = 0#64 →
        h'.confl_type = hOuter.confl_type ∧ h'.confl_ref = hOuter.confl_ref ∧
        h'.confl_lit0 = hOuter.confl_lit0 ∧ h'.confl_lit1 = hOuter.confl_lit1) := by
    have hcfl : h'.confl_type = h.confl_type ∧ h'.confl_ref = h.confl_ref ∧
        h'.confl_lit0 = h.confl_lit0 ∧ h'.confl_lit1 = h.confl_lit1 := by
      rw [heqh']; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨fun hf => ?_, fun h0 => ?_⟩
    · have hp := hj1.confl_pres.1 hf
      exact ⟨hcfl.1.trans hp.1, hcfl.2.1.trans hp.2.1, hcfl.2.2.1.trans hp.2.2.1,
        hcfl.2.2.2.trans hp.2.2.2⟩
    · have hbr0 : brk = 0#64 := by
        rcases hpt.cf_cases with h | h
        · exact h0 ▸ h.symm
        · rw [h0] at h; cases h
      have hp := hj1.confl_pres.2 hbr0
      exact ⟨hcfl.1.trans hp.1, hcfl.2.1.trans hp.2.1, hcfl.2.2.1.trans hp.2.2.1,
        hcfl.2.2.2.trans hp.2.2.2⟩
  have hvs'_val : vs'.values = vs.values := hpt.unowned_del .values (by decide)
  have hvs'_lv : vs'.level = vs.level := hpt.unowned_del .level (by decide)
  have hvs'_rs : vs'.reason = vs.reason := hpt.unowned_del .reason (by decide)
  have hvs'_tr : vs'.trail = vs.trail := hpt.unowned_del .trail (by decide)
  have hvs'_tp : vs'.trail_pos = vs.trail_pos := hpt.unowned_del .trail_pos (by decide)
  have hvs'_ft : vs'.frame_trail = vs.frame_trail := hpt.unowned_del .frame_trail (by decide)
  have hnw_core : CoreWitnessInv F0 F_cur (emptyWatchHdr h') (emptyWatchArrs h' vs') := by
    have heqh_e : (emptyWatchHdr h').cur_vars = (emptyWatchHdr h).cur_vars := by
      rw [heqh']; rfl
    have hal_e : (emptyWatchHdr h').arena_len = (emptyWatchHdr h).arena_len := by
      rw [heqh']; rfl
    have hdm_e : (emptyWatchHdr h').dense_mode = (emptyWatchHdr h).dense_mode := by
      rw [heqh']; rfl
    have hte_e : (emptyWatchHdr h').trail_end = (emptyWatchHdr h).trail_end := by
      rw [heqh']; rfl
    have hcl_e : (emptyWatchHdr h').cur_level = (emptyWatchHdr h).cur_level := by
      rw [heqh']; rfl
    have hnw1 := coreWitnessInv_hdr_congr hj1.nw (h' := emptyWatchHdr h') heqh_e hal_e rfl
      hdm_e hte_e hcl_e (fun hi => by
        change h'.inconsistent ≠ 0#64 at hi
        rw [show h'.inconsistent = h.inconsistent from by rw [heqh']; rfl] at hi; exact hi)
    have hdm' : (emptyWatchHdr h').dense_mode = 0#64 := by
      change h'.dense_mode = 0#64; rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.1
    have heqv : (emptyWatchArrs h' vs').watch_vec =
        List.replicate (4 * h'.max_vars.toNat) 0#32 := by
      unfold emptyWatchArrs; cases vs'; rfl
    have heqs : (emptyWatchArrs h' vs').watch_stk = List.replicate h'.wcap.toNat 0#32 := by
      unfold emptyWatchArrs; cases vs'; rfl
    have heqw : (emptyWatchHdr h').wlen.toNat = 0 := rfl
    exact
      { ext_sound := hnw1.ext_sound
        inconsistent_sound := hnw1.inconsistent_sound
        arena := hpt.arena_eq ▸ hnw1.arena
        watches := by rw [hdm', heqv, heqs, heqw]; exact watchesInv_empty _ _ _ _ _ _
        cur_level_le := hnw1.cur_level_le
        trail_lits_lt := hvs'_tr ▸ hnw1.trail_lits_lt
        trail_vars_nodup := hvs'_tr ▸ hnw1.trail_vars_nodup
        vals_domain := hvs'_val ▸ hnw1.vals_domain
        vals_neg_iff := hvs'_val ▸ hnw1.vals_neg_iff
        trail_vals_true := hvs'_val ▸ hvs'_tr ▸ hnw1.trail_vals_true
        vals_pos_on_trail := hvs'_val ▸ hvs'_lv ▸ hvs'_tr ▸ hnw1.vals_pos_on_trail
        vals_lvl_le := hvs'_val ▸ hvs'_lv ▸ hnw1.vals_lvl_le
        dec_earliest := hvs'_lv ▸ hvs'_tr ▸ hvs'_rs ▸ hnw1.dec_earliest
        levels_inhabited := hvs'_lv ▸ hvs'_tr ▸ hnw1.levels_inhabited
        vals_level0_sound := hvs'_val ▸ hvs'_lv ▸ hnw1.vals_level0_sound
        trail_pos_inv := hvs'_tr ▸ hvs'_tp ▸ hnw1.trail_pos_inv
        vals_level0_rsn_none := hvs'_val ▸ hvs'_lv ▸ hvs'_rs ▸ hnw1.vals_level0_rsn_none
        frame_trail_lt := hvs'_ft ▸ hnw1.frame_trail_lt
        frame_trail_mono := hvs'_ft ▸ hnw1.frame_trail_mono
        frame_trail_before_lt := hvs'_ft ▸ hvs'_lv ▸ hvs'_tr ▸ hnw1.frame_trail_before_lt
        reason_inv := hvs'_val ▸ hvs'_lv ▸ hvs'_rs ▸ hvs'_tr ▸ hpt.arena_eq ▸ hnw1.reason_inv
        reason_lit_mem := hvs'_rs ▸ hvs'_tr ▸ hpt.arena_eq ▸ hnw1.reason_lit_mem
        srch_ok := hpt.arena_eq ▸ hnw1.srch_ok }
  have hon_confl : cf' = 1#64 →
      mode.stopOnConfl = true ∧ PropConflictOkW F_cur h' vs' ∧
      (h'.confl_type = 2#64 →
        h'.confl_ref.toNat < 0x80000000 ∧
        (mode.useIgnore = true → h'.confl_ref ≠ ctx.ignore_ref)) := by
    intro hcf1
    have hbrk1 : brk = 1#64 := by
      rcases hpt.cf_cases with h | h
      · exact hcf1 ▸ h.symm
      · rw [hcf1] at h; cases h
    obtain ⟨hsm, hco, hni⟩ := hj1.on_confl hbrk1
    have hct : h'.confl_type = h.confl_type := by rw [heqh']; rfl
    have hcr : h'.confl_ref = h.confl_ref := by rw [heqh']; rfl
    have hc0 : h'.confl_lit0 = h.confl_lit0 := by rw [heqh']; rfl
    have hc1 : h'.confl_lit1 = h.confl_lit1 := by rw [heqh']; rfl
    have hcv : h'.cur_vars = h.cur_vars := by rw [heqh']; rfl
    have hal : h'.arena_len = h.arena_len := by rw [heqh']; rfl
    refine ⟨hsm, ⟨by rw [hct]; exact hco.type_ok, fun h1 => ?_, fun h2 => ?_⟩, fun h2 => ?_⟩
    · rw [hc0, hc1, hcv, hvs'_val]; exact hco.bin (h1 ▸ hct.symm)
    · rw [hcr, hal, hpt.arena_eq, hvs'_val]; exact hco.large (h2 ▸ hct.symm)
    · rw [hcr]; exact hni (h2 ▸ hct.symm)
  have hal_h' : h'.arena_len = h.arena_len := by rw [heqh']; rfl
  have hte_h' : h'.trail_end = h.trail_end := by rw [heqh']; rfl
  have hcl_h' : h'.cur_level = h.cur_level := by rw [heqh']; rfl
  exact hk wp' cf' hMem' h' vs' m'
    { cfg_mem := FullHdr.CfgEq.trans hj1.cfg_mem hc_M'
      mem_pres := hp_M'
      mem_tp := ⟨by rw [heqM']; exact hj1.mem_tp.1, by rw [heqM']; exact hj1.mem_tp.2⟩
      mem_sync := ⟨by rw [heqM', heqh']; rfl, by rw [heqM', heqh']; rfl,
        by rw [heqM']; exact hj1.mem_sync.2.2.1, by rw [heqM']; exact hj1.mem_sync.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.1, by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.1,
        by rw [heqM']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.2.1⟩
      cfg_eq := FullHdr.CfgEq.trans hj1.cfg_eq hc_h'
      hdr_pres := hp_h'
      hdr_sync := ⟨hte_h'.trans hj1.hdr_sync.1, by rw [heqh']; exact hj1.hdr_sync.2.1,
        by rw [heqh']; exact hj1.hdr_sync.2.2.1, hal_h'.trans hj1.hdr_sync.2.2.2.1,
        hcl_h'.trans hj1.hdr_sync.2.2.2.2.1, by rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.1,
        by rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.2.1,
        by rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.2.2.1,
        by rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.2.2.2.1,
        by rw [heqM', heqh']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        by rw [heqM', heqh']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        by rw [heqM', heqh']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        by rw [heqM', heqh']; exact hj1.mem_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm,
        by rw [heqh']; exact hj1.hdr_sync.2.2.2.2.2.2.2.2.2⟩
      wp_eq := hpt.wp_eq
      cf_cases := hcf_cases
      confl_pres := hconfl_pres
      bounds := hpt.bounds
      lens := hpt.lens
      unowned := fun a ha => (hpt.unowned a ha).trans (hj1.unowned a ha)
      nw := hnw_core
      watches := hpt.watches
      large_pairs := hpt.large_pairs
      nodup := by rw [hal_h', hpt.arena_eq]; exact hj1.nodup
      perm_eq := by rw [hpt.arena_eq]; exact hj1.perm_eq
      trail_ext :=
        { trail_end_ge := by rw [hte_h']; exact hj1.trail_ext.trail_end_ge
          trail_pres i hi := by rw [hvs'_tr]; exact hj1.trail_ext.trail_pres i hi
          values_pres l hl hnz := by rw [hvs'_val]; exact hj1.trail_ext.values_pres l hl hnz
          level_pres i hi := by rw [hvs'_lv]; exact hj1.trail_ext.level_pres i hi
          trail_pos_pres i hi := by rw [hvs'_tp]; exact hj1.trail_ext.trail_pos_pres i hi }
      rsns_pres := fun i hi => by rw [hvs'_rs]; exact hj1.rsns_pres i hi
      vals_lvl_pres :=
        ⟨fun l hl => by rw [hvs'_val]; exact hj1.vals_lvl_pres.1 l hl,
         fun v hv => by rw [hvs'_lv]; exact hj1.vals_lvl_pres.2.1 v hv,
         (hpt.unowned_del .glue_used (by decide)).trans hj1.vals_lvl_pres.2.2⟩
      no_large := hpt.no_large
      delayed_zero := fun hz => hpt.delayed_eq.trans (hj1.delayed_zero hz)
      unfl_eq := fun h0 => hj1.unfl_eq (by rwa [← hcl_h'])
      unass_eq := hj1.unass_eq
      on_confl := hon_confl
      mem := hpt.mem }

/-! ## 2. `J2` -> `J1` Exit & `J2` Step Bridges -/

public theorem ovf_j1_from_inner {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hOuter hSlice hMem h : FullHdr}
    {vsOuter vsInit vs : ArrVals} {notLit32 : BitVec 32}
    {off end_v : Nat} {off64 ed64 : BitVec 64} {st : PropInnerState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff64 : off64.toNat = off) (hed64 : ed64.toNat = end_v)
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vsInit hMem notLit32 off end_v h vs st)
    (hpS : PropSearchHdrPres hOuter hSlice) (hpM : PropSearchHdrPres hOuter hMem)
    (hpH : PropSearchHdrPres hOuter h)
    (hSl_al : hSlice.arena_len = hOuter.arena_len) (hSl_cv : hSlice.cur_vars = hOuter.cur_vars)
    (hSl_cl : hSlice.cur_level = hOuter.cur_level)
    (hSl_uf : hSlice.cur_level = 0#64 →
      hSlice.unflushed = hOuter.unflushed + (hSlice.trail_end - hOuter.trail_end))
    (hSl_ua : hSlice.unassigned = hOuter.unassigned - (hSlice.trail_end - hOuter.trail_end))
    (hM_c0 : hMem.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem.confl_lit1 = hOuter.confl_lit1)
    (hSl_c0 : hSlice.confl_lit0 = hOuter.confl_lit0)
    (hSl_c1 : hSlice.confl_lit1 = hOuter.confl_lit1)
    (hSl_st : hSlice.search_ticks = hOuter.search_ticks)
    (_hM_st : hMem.search_ticks = hOuter.search_ticks)
    (hSl_ct : hSlice.confl_type = hOuter.confl_type)
    (hSl_cr : hSlice.confl_ref = hOuter.confl_ref)
    (hI_dz : hOuter.delayed_cap = 0#64 → vsInit.delayed = vsOuter.delayed)
    (hI_perm : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit.arena)
    (hI_ext : PropTrailExt hOuter hSlice vsOuter vsInit)
    (hI_rsn : PropTrailRsnsPres hOuter vsOuter vsInit)
    (hI_vlp : PropValsLvlPres hOuter vsOuter vsInit)
    (hI_nl : PropNoLarge hOuter vsOuter → PropNoLarge hSlice vsInit)
    (hI_un : ∀ a, a ∉ propSearchArrs → vsInit.get a = vsOuter.get a)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 st.tend st.unass st.unfl st.ticks
      off64 st.p st.q ed64 st.di 0#64 hMem h vs R m := by
  obtain ⟨mwl, mwu, moom, mct, mpr, mdm, minc, mcl, mcv, mmv, mal, mst, mcr⟩ := inv.mem_sync
  obtain ⟨hte, hcv, hmv, hal, hwl, hwu, hcl, hdm, hinc, hoom, hpr, hct, hcr, hc0, hc1, hst⟩ :=
    inv.hdr_sync
  have hS_dc : hSlice.delayed_cap = hOuter.delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpS.cfg
  have hdlen_bd : st.di.toNat / 3 ≤ h.delayed_cap.toNat := by
    have := inv.del_bound
    have hdl := inv.lens .delayed (by decide)
    change vs.delayed.length = 3 * h.delayed_cap.toNat at hdl
    exact Nat.div_le_of_le_mul (by omega)
  refine
    { ctx_valid := inv.ctx_valid
      cfg_mem := hpM.cfg
      mem_pres := hpM
      mem_tp := inv.mem_tp
      mem_sync := ⟨mwl.trans hwl.symm, mwu.trans hwu.symm, moom,
        mpr.trans hpS.probing, mdm, minc.trans hpS.inconsistent, mcl.trans hpS.cur_level,
        mcv.trans hpS.cur_vars,
        mmv.trans (congrArg FullHdrCfg.max_vars hpS.cfg), mal.trans hpS.arena_len,
        mst.trans hSl_st, mct.trans hct.symm, mcr.trans hcr.symm,
        hM_c0.trans (hSl_c0.symm.trans hc0.symm), hM_c1.trans (hSl_c1.symm.trans hc1.symm)⟩
      cfg_eq := hpH.cfg
      hdr_pres := hpH
      hdr_sync := ⟨hte, hpH.cur_vars, congrArg FullHdrCfg.max_vars hpH.cfg,
        hpH.arena_len, hpH.cur_level, hdm, hinc.trans hpS.inconsistent, hoom, hpH.probing,
        hst.trans hSl_st⟩
      brk_cases := by cases mode.stopOnConfl <;> simp
      confl_pres := ⟨fun _ => ⟨hct.trans hSl_ct, hcr.trans hSl_cr, hc0.trans hSl_c0,
          hc1.trans hSl_c1⟩,
        fun _ => ⟨hct.trans hSl_ct, hcr.trans hSl_cr, hc0.trans hSl_c0, hc1.trans hSl_c1⟩⟩
      on_confl := fun h => absurd h (by decide)
      bounds := inv.bounds
      lens := inv.lens
      unowned := fun a ha => (inv.unowned a ha).trans (hI_un a ha)
      nw := inv.nw
      nodup := inv.nd
      perm_eq := arenaPermEq_trans hI_perm (hSl_al ▸ hal ▸ inv.perm_eq)
      trail_ext := propTrailExt_trans hSl_cv hI_ext inv.trail_ext
      rsns_pres := propTrailRsnsPres_trans hI_ext hI_rsn inv.rsns_pres
      vals_lvl_pres := propValsLvlPres_trans hSl_cv hI_vlp inv.vals_lvl_pres
      no_large := fun hnol => hoff64 ▸ hed64 ▸ inv.no_large (hI_nl hnol)
      delayed_zero := fun hz => (inv.del_zero (hS_dc ▸ hz)).trans (hI_dz hz)
      unfl_eq := fun h0 => by
        have hs0 : hSlice.cur_level = 0#64 := hSl_cl.trans (hpH.cur_level.symm.trans h0)
        rw [inv.unfl_eq h0, hSl_uf hs0, bv64_unfl_compose]
      unass_eq := by rw [inv.unass_eq, hSl_ua, bv64_unass_compose]
      not_lt := inv.not_lt
      split_w := hoff64 ▸ hed64 ▸ inv.split_w
      split_pairs := hoff64 ▸ hed64 ▸ inv.split_pairs
      other_wlp := inv.other_wlp
      del_ok := inv.del_ok
      del_pairs := inv.del_pairs
      del_mul3 := inv.del_mul3
      del_bound := hdlen_bd
      mem := hm }

public theorem ovf_j1_from_confl {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hOuter hSlice hMem0 hMem h h0 : FullHdr}
    {vsOuter vsInit vs vs0 : ArrVals} {notLit32 : BitVec 32}
    {off end0 : Nat} {te ua uf tk off64 p q ed64 di : BitVec 64} {st0 : PropInnerState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff64 : off64.toNat = off)
    (hed64 : ed64.toNat = off + watchSize vs.watch_vec notLit32.toNat)
    (inv0 : PropInnerInv mode F0 F_cur ctx hSlice vsInit hMem0 notLit32 off end0 h0 vs0 st0)
    (hce : PropConflictExit mode F0 F_cur ctx hSlice vsInit notLit32 off hMem h vs
      te ua uf tk p q di R m)
    (hstop : mode.stopOnConfl = true)
    (hpS : PropSearchHdrPres hOuter hSlice)
    (hSl_cv : hSlice.cur_vars = hOuter.cur_vars)
    (hSl_al : hSlice.arena_len = hOuter.arena_len)
    (hSl_cl : hSlice.cur_level = hOuter.cur_level)
    (hSl_uf : hSlice.cur_level = 0#64 →
      hSlice.unflushed = hOuter.unflushed + (hSlice.trail_end - hOuter.trail_end))
    (hSl_ua : hSlice.unassigned = hOuter.unassigned - (hSlice.trail_end - hOuter.trail_end))
    (hSl_st : hSlice.search_ticks = hOuter.search_ticks)
    (hI_dz : hOuter.delayed_cap = 0#64 → vsInit.delayed = vsOuter.delayed)
    (hI_perm : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit.arena)
    (hI_ext : PropTrailExt hOuter hSlice vsOuter vsInit)
    (hI_rsn : PropTrailRsnsPres hOuter vsOuter vsInit)
    (hI_vlp : PropValsLvlPres hOuter vsOuter vsInit)
    (hI_nl : PropNoLarge hOuter vsOuter → PropNoLarge hSlice vsInit)
    (hI_un : ∀ a, a ∉ propSearchArrs → vsInit.get a = vsOuter.get a) :
    PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 te ua uf tk
      off64 p q ed64 di 1#64 hMem h vs R m := by
  obtain ⟨mwl, mwu, moom, _, mpr, mdm, minc, mcl, mcv, mmv, mal, mst⟩ := hce.mem_sync
  obtain ⟨hte, hcv, hmv, hal, hwl, hwu, hcl, hdm, hinc, hoom, hpr, hct, hcr, hc0, hc1, hst⟩ :=
    hce.hdr_sync
  have hpM := hpS.trans hce.mem_pres
  have hpH := hpS.trans hce.hdr_pres
  have hS_dc : hSlice.delayed_cap = hOuter.delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpS.cfg
  have hdlen_bd : di.toNat / 3 ≤ h.delayed_cap.toNat := by
    have := hce.del_bound
    have hdl := hce.lens .delayed (by decide)
    change vs.delayed.length = 3 * h.delayed_cap.toNat at hdl
    exact Nat.div_le_of_le_mul (by omega)
  have hctx_v : ctx.Valid mode h :=
    PropStaticCtx.valid_congr inv0.ctx_valid
      (FullHdr.CfgEq.trans inv0.cfg_eq.symm hce.cfg_eq)
      (hcl.trans inv0.hdr_sync.2.2.2.2.2.2.1.symm)
      (hpr.trans inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.1.symm)
  refine
    { ctx_valid := hctx_v
      cfg_mem := hpM.cfg
      mem_pres := hpM
      mem_tp := hce.mem_tp
      mem_sync := ⟨mwl.trans hwl.symm, mwu.trans hwu.symm, moom,
        mpr.trans hpS.probing, mdm, minc.trans hpS.inconsistent, mcl.trans hpS.cur_level,
        mcv.trans hpS.cur_vars,
        mmv.trans (congrArg FullHdrCfg.max_vars hpS.cfg), mal.trans hpS.arena_len,
        mst.trans hSl_st, hct.symm, hcr.symm, hc0.symm, hc1.symm⟩
      cfg_eq := hpH.cfg
      hdr_pres := hpH
      hdr_sync := ⟨hte, hpH.cur_vars, congrArg FullHdrCfg.max_vars hpH.cfg,
        hpH.arena_len, hpH.cur_level, hdm, hinc.trans hpS.inconsistent, hoom, hpH.probing,
        hst.trans hSl_st⟩
      brk_cases := by rw [hstop]; decide
      confl_pres := ⟨fun hf => absurd hstop (by rw [hf]; decide), fun h0 => by cases h0⟩
      on_confl := fun _ => ⟨hstop, hce.confl_ok, hce.not_ignored⟩
      bounds := hce.bounds
      lens := hce.lens
      unowned := fun a ha => (hce.unowned a ha).trans (hI_un a ha)
      nw := hce.nw
      nodup := hce.nd
      perm_eq := arenaPermEq_trans hI_perm (hSl_al ▸ hal ▸ hce.perm_eq)
      trail_ext := propTrailExt_trans hSl_cv hI_ext hce.trail_ext
      rsns_pres := propTrailRsnsPres_trans hI_ext hI_rsn hce.rsns_pres
      vals_lvl_pres := propValsLvlPres_trans hSl_cv hI_vlp hce.vals_lvl_pres
      no_large := fun hnol => hoff64 ▸ hed64 ▸ hce.no_large (hI_nl hnol)
      delayed_zero := fun hz => (hce.del_zero (hS_dc ▸ hz)).trans (hI_dz hz)
      unfl_eq := fun h0 => by
        have hs0 : hSlice.cur_level = 0#64 := hSl_cl.trans (hpH.cur_level.symm.trans h0)
        rw [hce.unfl_eq h0, hSl_uf hs0, bv64_unfl_compose]
      unass_eq := by rw [hce.unass_eq, hSl_ua, bv64_unass_compose]
      not_lt := by rw [hcv, ← inv0.hdr_sync.2.1]; exact inv0.not_lt
      split_w := hoff64 ▸ hed64 ▸ hce.split_w
      split_pairs := hoff64 ▸ hed64 ▸ hce.split_pairs
      other_wlp := hce.other_wlp
      del_ok := hce.del_ok
      del_pairs := hce.del_pairs
      del_mul3 := hce.del_mul3
      del_bound := hdlen_bd
      mem := hce.mem }

public theorem ovf_j1_from_oom {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hOuter hSlice0 hMem0 h0 hMem2 h2 : FullHdr}
    {vsOuter vsInit0 vs0 vs3 : ArrVals} {notLit32 : BitVec 32}
    {off end0 : Nat} {off1 p1 q1 ed1 : BitVec 64} {st : PropInnerState}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit0 hMem0 notLit32 off end0 h0 vs0 st)
    (hpS : PropSearchHdrPres hOuter hSlice0) (hpM : PropSearchHdrPres hOuter hMem0)
    (hpH : PropSearchHdrPres hOuter h0)
    (hSl_al : hSlice0.arena_len = hOuter.arena_len) (hSl_cv : hSlice0.cur_vars = hOuter.cur_vars)
    (hSl_cl : hSlice0.cur_level = hOuter.cur_level)
    (hSl_uf : hSlice0.cur_level = 0#64 →
      hSlice0.unflushed = hOuter.unflushed + (hSlice0.trail_end - hOuter.trail_end))
    (hSl_ua : hSlice0.unassigned = hOuter.unassigned - (hSlice0.trail_end - hOuter.trail_end))
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hSl_c0 : hSlice0.confl_lit0 = hOuter.confl_lit0)
    (hSl_c1 : hSlice0.confl_lit1 = hOuter.confl_lit1)
    (hSl_st : hSlice0.search_ticks = hOuter.search_ticks)
    (_hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hSl_ct : hSlice0.confl_type = hOuter.confl_type)
    (hSl_cr : hSlice0.confl_ref = hOuter.confl_ref)
    (hI_dz : hOuter.delayed_cap = 0#64 → vsInit0.delayed = vsOuter.delayed)
    (hI_perm : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit0.arena)
    (hI_ext : PropTrailExt hOuter hSlice0 vsOuter vsInit0)
    (hI_rsn : PropTrailRsnsPres hOuter vsOuter vsInit0)
    (hI_vlp : PropValsLvlPres hOuter vsOuter vsInit0)
    (hI_nl : PropNoLarge hOuter vsOuter → PropNoLarge hSlice0 vsInit0)
    (hnol_abs : PropNoLarge hSlice0 vsInit0 → False)
    (hI_un : ∀ a, a ∉ propSearchArrs → vsInit0.get a = vsOuter.get a)
    (heqh2 : h2 = flushHdr h0 h2.wlen h2.wusable)
    (heqM2 : hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable)
    (hb2 : PropSearchHdrBounds h2) (hl3 : ArrLensOk h2 propSearchArrs vs3)
    (hsw3 : SplitWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk notLit32.toNat off1.toNat (q1.toNat + 2)
      p1.toNat ed1.toNat)
    (hsp3 : SplitLargePairsOk h2.cur_vars.toNat h2.arena_len.toNat 0#64 vs3.arena vs3.watch_stk
      notLit32.toNat off1.toNat (q1.toNat + 2) p1.toNat ed1.toNat)
    (hwlp3 : ∀ l < 2 * h2.cur_vars.toNat, l ≠ notLit32.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs vs3.arena h2.arena_len.toNat) vs3.arena 0#64
        h2.cur_vars.toNat l
        (arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
          (watchSize vs3.watch_vec l)))
    (hun3 : ∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a)
    (har3 : vs3.arena = vs0.arena) (hdl3 : vs3.delayed = vs0.delayed)
    (htrl3 : vs3.trail = vs0.trail) (hval3 : vs3.values = vs0.values)
    (hlvl3 : vs3.level = vs0.level) (hrsn3 : vs3.reason = vs0.reason)
    (htp3 : vs3.trail_pos = vs0.trail_pos) (hgu3 : vs3.glue_used = vs0.glue_used)
    (hq2 : (q1 + 2#64).toNat = q1.toNat + 2)
    (hm3 : (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3) :
    PropOvfJ1Inv mode F0 F_cur ctx hOuter vsOuter notLit32 st.tend st.unass st.unfl st.ticks
      off1 p1 (q1 + 2#64) ed1 0#64 2#64 hMem2 h2 vs3 R m3 := by
  obtain ⟨mwl, mwu, moom, mct, mpr, mdm, minc, mcl, mcv, mmv, mal, mst, mcr⟩ := inv.mem_sync
  obtain ⟨hte, hcv, hmv, hal, hwl, hwu, hcl, hdm, hinc, hoom, hpr, hct, hcr, hc0, hc1, hst⟩ :=
    inv.hdr_sync
  have hp_02 : PropSearchHdrPres h0 h2 := by
    rw [heqh2]; exact propSearchHdrPres_set_wlen_wusable _ _ _
  have hp_M02 : PropSearchHdrPres hMem0 hMem2 := by
    rw [heqM2]; exact propSearchHdrPres_set_wlen_wusable _ _ _
  have hpM2 := hpM.trans hp_M02
  have hpH2 := hpH.trans hp_02
  have hS_dc : hSlice0.delayed_cap = hOuter.delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpS.cfg
  have h2_cv : h2.cur_vars = h0.cur_vars := by rw [heqh2]; rfl
  have h2_al : h2.arena_len = h0.arena_len := by rw [heqh2]; rfl
  have h2_cl : h2.cur_level = h0.cur_level := by rw [heqh2]; rfl
  have h2_pr : h2.probing = h0.probing := by rw [heqh2]; rfl
  have h2_te : h2.trail_end = h0.trail_end := by rw [heqh2]; rfl
  have h2_dm : h2.dense_mode = 0#64 := by rw [heqh2]; exact hdm
  have h2_inc : h2.inconsistent = h0.inconsistent := by rw [heqh2]; rfl
  have h2_ct : h2.confl_type = h0.confl_type := by rw [heqh2]; rfl
  have h2_cr : h2.confl_ref = h0.confl_ref := by rw [heqh2]; rfl
  have h2_c0 : h2.confl_lit0 = h0.confl_lit0 := by rw [heqh2]; rfl
  have h2_c1 : h2.confl_lit1 = h0.confl_lit1 := by rw [heqh2]; rfl
  have h2_st : h2.search_ticks = h0.search_ticks := by rw [heqh2]; rfl
  have hnw_core : CoreWitnessInv F0 F_cur (emptyWatchHdr h2) (emptyWatchArrs h2 vs3) := by
    have h2_dm_e : (emptyWatchHdr h2).dense_mode = (emptyWatchHdr h0).dense_mode := by
      change h2.dense_mode = h0.dense_mode; rw [h2_dm, hdm]
    have hnw1 := coreWitnessInv_hdr_congr inv.nw (h' := emptyWatchHdr h2) h2_cv h2_al rfl h2_dm_e
      h2_te h2_cl (fun hi => by change h2.inconsistent ≠ 0#64 at hi; rw [h2_inc] at hi; exact hi)
    have hdm' : (emptyWatchHdr h2).dense_mode = 0#64 := by
      change h2.dense_mode = 0#64; exact h2_dm
    have heqv : (emptyWatchArrs h2 vs3).watch_vec =
        List.replicate (4 * h2.max_vars.toNat) 0#32 := by
      unfold emptyWatchArrs; cases vs3; rfl
    have heqs : (emptyWatchArrs h2 vs3).watch_stk = List.replicate h2.wcap.toNat 0#32 := by
      unfold emptyWatchArrs; cases vs3; rfl
    have heqw : (emptyWatchHdr h2).wlen.toNat = 0 := rfl
    have hft3 : vs3.frame_trail = vs0.frame_trail := hun3 .frame_trail (by decide)
    exact
      { ext_sound := hnw1.ext_sound
        inconsistent_sound := hnw1.inconsistent_sound
        arena := har3 ▸ hnw1.arena
        watches := by rw [hdm', heqv, heqs, heqw]; exact watchesInv_empty _ _ _ _ _ _
        cur_level_le := hnw1.cur_level_le
        trail_lits_lt := htrl3 ▸ hnw1.trail_lits_lt
        trail_vars_nodup := htrl3 ▸ hnw1.trail_vars_nodup
        vals_domain := hval3 ▸ hnw1.vals_domain
        vals_neg_iff := hval3 ▸ hnw1.vals_neg_iff
        trail_vals_true := hval3 ▸ htrl3 ▸ hnw1.trail_vals_true
        vals_pos_on_trail := hval3 ▸ hlvl3 ▸ htrl3 ▸ hnw1.vals_pos_on_trail
        vals_lvl_le := hval3 ▸ hlvl3 ▸ hnw1.vals_lvl_le
        dec_earliest := hlvl3 ▸ htrl3 ▸ hrsn3 ▸ hnw1.dec_earliest
        levels_inhabited := hlvl3 ▸ htrl3 ▸ hnw1.levels_inhabited
        vals_level0_sound := hval3 ▸ hlvl3 ▸ hnw1.vals_level0_sound
        trail_pos_inv := htrl3 ▸ htp3 ▸ hnw1.trail_pos_inv
        vals_level0_rsn_none := hval3 ▸ hlvl3 ▸ hrsn3 ▸ hnw1.vals_level0_rsn_none
        frame_trail_lt := hft3 ▸ hnw1.frame_trail_lt
        frame_trail_mono := hft3 ▸ hnw1.frame_trail_mono
        frame_trail_before_lt := hft3 ▸ hlvl3 ▸ htrl3 ▸ hnw1.frame_trail_before_lt
        reason_inv := hval3 ▸ hlvl3 ▸ hrsn3 ▸ htrl3 ▸ har3 ▸ hnw1.reason_inv
        reason_lit_mem := hrsn3 ▸ htrl3 ▸ har3 ▸ hnw1.reason_lit_mem
        srch_ok := har3 ▸ hnw1.srch_ok }
  have hM2_c0 : hMem2.confl_lit0 = hMem0.confl_lit0 := by rw [heqM2]; rfl
  have hM2_c1 : hMem2.confl_lit1 = hMem0.confl_lit1 := by rw [heqM2]; rfl
  have hp_tr : PropTrailExt h0 h2 vs0 vs3 :=
    { trail_end_ge := by rw [h2_te]; exact Nat.le_refl _
      trail_pres _ _ := by rw [htrl3]
      values_pres _ _ _ := by rw [hval3]
      level_pres _ _ := by rw [hlvl3]
      trail_pos_pres _ _ := by rw [htp3] }
  refine
    { ctx_valid := PropStaticCtx.valid_congr inv.ctx_valid hp_02.cfg h2_cl h2_pr
      cfg_mem := hpM2.cfg
      mem_pres := hpM2
      mem_tp := ⟨by rw [heqM2]; exact inv.mem_tp.1, by rw [heqM2]; exact inv.mem_tp.2⟩
      mem_sync := ⟨by rw [heqM2]; rfl, by rw [heqM2]; rfl, by rw [heqM2]; exact moom,
        (by rw [heqM2]; exact mpr.trans hpS.probing), by rw [heqM2]; exact mdm,
        by rw [heqM2]; exact minc.trans hpS.inconsistent,
        (by rw [heqM2]; exact mcl.trans hpS.cur_level),
        (by rw [heqM2]; exact mcv.trans hpS.cur_vars),
        (by rw [heqM2]; exact mmv.trans (congrArg FullHdrCfg.max_vars hpS.cfg)),
        (by rw [heqM2]; exact mal.trans hpS.arena_len),
        (by rw [heqM2]; exact mst.trans hSl_st),
        by rw [heqM2, h2_ct]; exact mct.trans hct.symm,
        by rw [heqM2, h2_cr]; exact mcr.trans hcr.symm,
        hM2_c0.trans (hM_c0.trans (hSl_c0.symm.trans (hc0.symm.trans h2_c0.symm))),
        hM2_c1.trans (hM_c1.trans (hSl_c1.symm.trans (hc1.symm.trans h2_c1.symm)))⟩
      cfg_eq := hpH2.cfg
      hdr_pres := hpH2
      hdr_sync := ⟨h2_te.trans hte, hpH2.cur_vars, congrArg FullHdrCfg.max_vars hpH2.cfg,
        hpH2.arena_len, hpH2.cur_level, h2_dm, h2_inc.trans (hinc.trans hpS.inconsistent),
        by rw [heqh2]; exact hoom, hpH2.probing, h2_st.trans (hst.trans hSl_st)⟩
      brk_cases := by cases mode.stopOnConfl <;> simp
      confl_pres := ⟨fun _ => ⟨h2_ct.trans (hct.trans hSl_ct), h2_cr.trans (hcr.trans hSl_cr),
        h2_c0.trans (hc0.trans hSl_c0), h2_c1.trans (hc1.trans hSl_c1)⟩,
        fun h => by cases h⟩
      on_confl := fun h => by cases h
      bounds := hb2
      lens := hl3
      unowned := fun a ha => (hun3 a ha).trans ((inv.unowned a ha).trans (hI_un a ha))
      nw := hnw_core
      nodup := by rw [h2_al, har3]; exact inv.nd
      perm_eq := by
        rw [har3]
        exact arenaPermEq_trans hI_perm (hSl_al ▸ hal ▸ inv.perm_eq)
      trail_ext := propTrailExt_trans hpH.cur_vars (propTrailExt_trans hSl_cv hI_ext inv.trail_ext)
        hp_tr
      rsns_pres := propTrailRsnsPres_trans (propTrailExt_trans hSl_cv hI_ext inv.trail_ext)
        (propTrailRsnsPres_trans hI_ext hI_rsn inv.rsns_pres) fun i _ => by rw [hrsn3]
      vals_lvl_pres := propValsLvlPres_trans hpH.cur_vars
        (propValsLvlPres_trans hSl_cv hI_vlp inv.vals_lvl_pres)
        ⟨fun l _ _ => by rw [hval3], fun v _ _ => by rw [hlvl3], hgu3⟩
      no_large := fun hnol => False.elim (hnol_abs (hI_nl hnol))
      delayed_zero := fun hz => hdl3.trans ((inv.del_zero (hS_dc ▸ hz)).trans (hI_dz hz))
      unfl_eq := fun h0_2 => by
        have h0_0 : h0.cur_level = 0#64 := h2_cl ▸ h0_2
        have hs0 : hSlice0.cur_level = 0#64 := hSl_cl.trans (hpH.cur_level.symm.trans h0_0)
        rw [inv.unfl_eq h0_0, hSl_uf hs0, bv64_unfl_compose]
      unass_eq := by rw [inv.unass_eq, hSl_ua, bv64_unass_compose]
      not_lt := by rw [h2_cv]; exact inv.not_lt
      split_w := hq2 ▸ hsw3
      split_pairs := hq2 ▸ hsp3
      other_wlp := hwlp3
      del_ok := by
        rw [show (0#64 : BitVec 64).toNat / 3 = 0 from rfl]
        exact delayedWatchesOk_zero _ _ _ _ _
      del_pairs := by
        rw [show (0#64 : BitVec 64).toNat / 3 = 0 from rfl]
        exact delayedWatchesPairsOk_zero _ _ _ _ _ _ _
      del_mul3 := by simp
      del_bound := by simp
      mem := hm3 }

public theorem ovf_j2_step_ok {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx}
    {hOuter hSlice0 hMem0 h0 hMem2 h2 : FullHdr}
    {vsOuter vsInit0 vs0 vs3 : ArrVals} {notLit32 : BitVec 32}
    {off end_v : Nat} {off1 p1 q1 ed1 : BitVec 64} {st : PropInnerState}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hnot_outer : ∃ k < hOuter.trail_end.toNat,
      (vsOuter.trail[k]?.getD 0#32).toNat = notLit32.toNat ^^^ 1)
    (inv0 : PropInnerInv mode F0 F_cur ctx hSlice0 vsInit0 hMem0 notLit32 off end_v h0 vs0 st)
    (hpS : PropSearchHdrPres hOuter hSlice0) (hpM : PropSearchHdrPres hOuter hMem0)
    (hpH : PropSearchHdrPres hOuter h0)
    (hSl_al : hSlice0.arena_len = hOuter.arena_len) (hSl_cv : hSlice0.cur_vars = hOuter.cur_vars)
    (hSl_cl : hSlice0.cur_level = hOuter.cur_level)
    (hSl_uf : hSlice0.cur_level = 0#64 →
      hSlice0.unflushed = hOuter.unflushed + (hSlice0.trail_end - hOuter.trail_end))
    (hSl_ua : hSlice0.unassigned = hOuter.unassigned - (hSlice0.trail_end - hOuter.trail_end))
    (hM_c0 : hMem0.confl_lit0 = hOuter.confl_lit0)
    (hM_c1 : hMem0.confl_lit1 = hOuter.confl_lit1)
    (hSl_c0 : hSlice0.confl_lit0 = hOuter.confl_lit0)
    (hSl_c1 : hSlice0.confl_lit1 = hOuter.confl_lit1)
    (hSl_st : hSlice0.search_ticks = hOuter.search_ticks)
    (hM_st : hMem0.search_ticks = hOuter.search_ticks)
    (hSl_ct : hSlice0.confl_type = hOuter.confl_type)
    (hSl_cr : hSlice0.confl_ref = hOuter.confl_ref)
    (hI_dz : hOuter.delayed_cap = 0#64 → vsInit0.delayed = vsOuter.delayed)
    (hI_perm : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vsInit0.arena)
    (hI_ext : PropTrailExt hOuter hSlice0 vsOuter vsInit0)
    (hI_rsn : PropTrailRsnsPres hOuter vsOuter vsInit0)
    (hI_vlp : PropValsLvlPres hOuter vsOuter vsInit0)
    (hI_nl : PropNoLarge hOuter vsOuter → PropNoLarge hSlice0 vsInit0)
    (hnol_abs : PropNoLarge hSlice0 vsInit0 → False)
    (hI_un : ∀ a, a ∉ propSearchArrs → vsInit0.get a = vsOuter.get a)
    (hi3 : PropInnerInv mode F0 F_cur ctx ((h2.set_unflushed st.unfl).set_unassigned st.unass)
      vs3 hMem2 notLit32 off1.toNat ed1.toNat h2 vs3 { st with p := p1, q := q1, di := 0#64 })
    (hp02 : PropSearchHdrPres h0 h2)
    (hp0s : PropSearchHdrPres h0 ((h2.set_unflushed st.unfl).set_unassigned st.unass))
    (hp0M : PropSearchHdrPres hMem0 hMem2)
    (heqh2 : h2 = flushHdr h0 h2.wlen h2.wusable)
    (heqM2 : hMem2 = (hMem0.set_wlen h2.wlen).set_wusable h2.wusable)
    (hperm3 : ArenaPermEq h0.arena_len.toNat vs0.arena vs3.arena)
    (hte3 : PropTrailExt h0 h2 vs0 vs3) (hrs3 : PropTrailRsnsPres h0 vs0 vs3)
    (hvlp3 : PropValsLvlPres h0 vs0 vs3)
    (hun3 : ∀ a, a ∉ propSearchArrs → vs3.get a = vs0.get a) (hdl3 : vs3.delayed = vs0.delayed)
    (hm3 : (Eq (hMem2.At ctx.hp) ⋆ ArrSet h2 propSearchArrs vs3 ⋆ R) m3) :
    PropOvfJ2Inv mode F0 F_cur ctx hOuter vsOuter notLit32 st.tend st.unass st.unfl st.ticks
      off1 p1 q1 ed1 0#64 0#64 true R m3 := by
  let hSlice3 := (h2.set_unflushed st.unfl).set_unassigned st.unass
  have hal2 : h2.arena_len = h0.arena_len := by rw [heqh2]; rfl
  have hte2 : h2.trail_end = h0.trail_end := by rw [heqh2]; rfl
  have hS3_te : hSlice3.trail_end = st.tend := by
    have : hSlice3.trail_end = h2.trail_end := rfl
    rw [this, hte2, inv0.hdr_sync.1]
  have hp_0S3 : PropSearchHdrPres hOuter hSlice3 := hpH.trans hp0s
  have hp_0M2 : PropSearchHdrPres hOuter hMem2 := hpM.trans hp0M
  have hp_0h2 : PropSearchHdrPres hOuter h2 := hpH.trans hp02
  have hS_dc : hSlice0.delayed_cap = hOuter.delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpS.cfg
  have hte_0 : h0.trail_end = st.tend := inv0.hdr_sync.1
  have hext_0 : PropTrailExt hOuter h0 vsOuter vs0 :=
    propTrailExt_trans hSl_cv hI_ext inv0.trail_ext
  have hrsn_0 : PropTrailRsnsPres hOuter vsOuter vs0 :=
    propTrailRsnsPres_trans hI_ext hI_rsn inv0.rsns_pres
  have hperm_0 : ArenaPermEq hOuter.arena_len.toNat vsOuter.arena vs0.arena :=
    arenaPermEq_trans hI_perm (hSl_al ▸ inv0.hdr_sync.2.2.2.1.symm ▸ inv0.perm_eq)
  have hM2_st : hMem2.search_ticks = hOuter.search_ticks :=
    (by rw [heqM2]; rfl : hMem2.search_ticks = hMem0.search_ticks).trans hM_st
  have hS3_st : hSlice3.search_ticks = hOuter.search_ticks :=
    (by dsimp only [hSlice3]; rw [heqh2]; rfl : hSlice3.search_ticks = h0.search_ticks).trans
      (inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hSl_st)
  have hS3_ct : hSlice3.confl_type = hOuter.confl_type :=
    (by dsimp only [hSlice3]; rw [heqh2]; rfl : hSlice3.confl_type = h0.confl_type).trans
      (inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_ct)
  have hS3_cr : hSlice3.confl_ref = hOuter.confl_ref :=
    (by dsimp only [hSlice3]; rw [heqh2]; rfl : hSlice3.confl_ref = h0.confl_ref).trans
      (inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_cr)
  have hM2_c0 : hMem2.confl_lit0 = hOuter.confl_lit0 :=
    (by rw [heqM2]; rfl : hMem2.confl_lit0 = hMem0.confl_lit0).trans hM_c0
  have hM2_c1 : hMem2.confl_lit1 = hOuter.confl_lit1 :=
    (by rw [heqM2]; rfl : hMem2.confl_lit1 = hMem0.confl_lit1).trans hM_c1
  have hS3_c0 : hSlice3.confl_lit0 = hOuter.confl_lit0 :=
    (by dsimp only [hSlice3]; rw [heqh2]; rfl : hSlice3.confl_lit0 = h0.confl_lit0).trans
      (inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_c0)
  have hS3_c1 : hSlice3.confl_lit1 = hOuter.confl_lit1 :=
    (by dsimp only [hSlice3]; rw [heqh2]; rfl : hSlice3.confl_lit1 = h0.confl_lit1).trans
      (inv0.hdr_sync.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSl_c1)
  refine ⟨hnot_outer, (fun hf => by cases hf), fun _ => ⟨rfl, hSlice3, vs3, hMem2, h2, vs3, hi3,
    hp_0S3, hp_0M2, hp_0h2, hp_0S3.arena_len, hp_0S3.cur_vars, hp_0S3.cur_level, ?_, ?_,
    hM2_c0, hM2_c1, hS3_c0, hS3_c1, hS3_st, hM2_st, hS3_ct, hS3_cr, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hm3⟩⟩
  · intro hcl3
    have hcl0 : h0.cur_level = 0#64 := hp0s.cur_level ▸ hcl3
    have hs0 : hSlice0.cur_level = 0#64 := hSl_cl.trans (hpH.cur_level.symm.trans hcl0)
    change st.unfl = _
    rw [hS3_te, inv0.unfl_eq hcl0, hSl_uf hs0, bv64_unfl_compose]
  · change st.unass = _
    rw [hS3_te, inv0.unass_eq, hSl_ua, bv64_unass_compose]
  · intro hz; exact hdl3.trans ((inv0.del_zero (hS_dc ▸ hz)).trans (hI_dz hz))
  · exact arenaPermEq_trans hperm_0 (hpH.arena_len ▸ hperm3)
  · exact propTrailExt_trans hpH.cur_vars hext_0
      { trail_end_ge := hte3.trail_end_ge
        trail_pres := hte3.trail_pres
        values_pres := hte3.values_pres
        level_pres := hte3.level_pres
        trail_pos_pres := hte3.trail_pos_pres }
  · exact propTrailRsnsPres_trans hext_0 hrsn_0 hrs3
  · exact propValsLvlPres_trans hpH.cur_vars
      (propValsLvlPres_trans hSl_cv hI_vlp inv0.vals_lvl_pres) hvlp3
  · exact fun hnol => False.elim (hnol_abs (hI_nl hnol))
  · exact fun a ha => (hun3 a ha).trans ((inv0.unowned a ha).trans (hI_un a ha))

/-! ## 3. Flat Loop States & `trail_getD_congr` -/

public structure OvfJ2ConflSt where
  te : BitVec 64
  ua : BitVec 64
  uf : BitVec 64
  tk : BitVec 64
  off : BitVec 64
  p : BitVec 64
  q : BitVec 64
  ed : BitVec 64
  di : BitVec 64
  brk : BitVec 64
  ovf : Bool

public abbrev OvfJ2ConflSt.proj (s : OvfJ2ConflSt) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool] :=
  (s.te, s.ua, s.uf, s.tk, s.off, s.p, s.q, s.ed, s.di, s.brk, s.ovf, ())

public structure OvfJ3ConflSt where
  te : BitVec 64
  ua : BitVec 64
  uf : BitVec 64
  tk : BitVec 64
  p : BitVec 64
  q : BitVec 64
  di : BitVec 64
  brk : BitVec 64
  ovf : Bool
  rep : BitVec 32
  oth : BitVec 32
  cr : BitVec 32
  ri : BitVec 64

public abbrev OvfJ3ConflSt.proj (s : OvfJ3ConflSt) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64] :=
  (s.te, s.ua, s.uf, s.tk, s.p, s.q, s.di, s.brk, s.ovf, s.rep, s.oth, s.cr, s.ri, ())

public structure OvfJ2BeyondSt where
  te : BitVec 64
  ua : BitVec 64
  uf : BitVec 64
  tk : BitVec 64
  off : BitVec 64
  p : BitVec 64
  q : BitVec 64
  ed : BitVec 64
  di : BitVec 64
  ovf : Bool

public abbrev OvfJ2BeyondSt.proj (s : OvfJ2BeyondSt) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool] :=
  (s.te, s.ua, s.uf, s.tk, s.off, s.p, s.q, s.ed, s.di, s.ovf, ())

public structure OvfJ3BeyondSt where
  te : BitVec 64
  ua : BitVec 64
  uf : BitVec 64
  tk : BitVec 64
  p : BitVec 64
  q : BitVec 64
  di : BitVec 64
  ovf : Bool
  rep : BitVec 32
  oth : BitVec 32
  cr : BitVec 32
  ri : BitVec 64

public abbrev OvfJ3BeyondSt.proj (s : OvfJ3BeyondSt) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, Ty.bool, i32, i32, i32, i64] :=
  (s.te, s.ua, s.uf, s.tk, s.p, s.q, s.di, s.ovf, s.rep, s.oth, s.cr, s.ri, ())

public structure OvfJ4St where
  off : BitVec 64
  p : BitVec 64
  q : BitVec 64
  ed : BitVec 64
  di : BitVec 64
  brk : BitVec 64

public abbrev OvfJ4St.proj (s : OvfJ4St) : Tup Val [i64, i64, i64, i64, i64, i64] :=
  (s.off, s.p, s.q, s.ed, s.di, s.brk, ())

public structure OvfJ1St where
  te : BitVec 64
  ua : BitVec 64
  uf : BitVec 64
  tk : BitVec 64
  off : BitVec 64
  p : BitVec 64
  q : BitVec 64
  ed : BitVec 64
  di : BitVec 64
  brk : BitVec 64
  ovf : Bool
  hMem : FullHdr
  h : FullHdr
  vs : ArrVals

public abbrev OvfJ1St.proj (s : OvfJ1St) :
    Tup Val [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, Ty.bool] :=
  (s.te, s.ua, s.uf, s.tk, s.off, s.p, s.q, s.ed, s.di, s.brk, s.ovf, ())

public theorem trail_getD_congr {a b : List (BitVec 32)} {k n : Nat}
    (heq : a[k]? = b[k]?) (hb : (b[k]?.getD 0#32).toNat = n) :
    (a[k]?.getD 0#32).toNat = n := by
  rw [heq]; exact hb

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
