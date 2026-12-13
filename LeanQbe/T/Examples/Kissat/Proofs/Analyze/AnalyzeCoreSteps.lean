/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_and_minimize_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.CoreDeps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Factored Post-Deduce Step Lemmas for `kissat_analyze_core` (`Proofs.Analyze.AnalyzeCoreSteps`)

Extracts the pure invariant bridge lemmas and the two large post-`deduce_first_uip_clause` C0
sub-expression WP proofs (`ac_post_deduce1_wp` for `dst == 1` and `ac_post_deduce2_wp` for
`dst == 2`) so every declaration in `AnalyzeCoreSteps.lean` and `kissat_analyze_core.lean`
remains strictly `<= 450` LOC and `<= 100` columns.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Focus Footprint & Pure Invariant Helpers -/

private def AcFocusMem (hp : BitVec 64) (h_ptr h' : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i32) h_ptr.level vs.level ⋆ array (t := i32) h_ptr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_ptr.arena vs.arena ⋆ ArrSet h_ptr analyzeCoreRestTags vs

private theorem acFocusMem_eq_analyzeMem {hp : BitVec 64} {h_ptr h' : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hcfg : h_ptr.CfgEq h') :
    AcFocusMem hp h_ptr h' ext vs = AnalyzeMem hp h' ext vs := by
  rw [analyzeMem_carve_coreFocus]
  have hlv : h'.level = h_ptr.level := congrArg FullHdrCfg.level hcfg
  have htl : h'.tmp_lits = h_ptr.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
  have har : h'.arena = h_ptr.arena := congrArg FullHdrCfg.arena hcfg
  dsimp only [AcFocusMem]
  rw [hlv, htl, har, ArrSet.congr_hdr hcfg.symm]

private theorem acRest_set_tmp (h_ptr : FullHdr) (vs : ArrVals) (tmp' : List (BitVec 32)) :
    ArrSet h_ptr analyzeCoreRestTags { vs with tmp_lits := tmp' } =
      ArrSet h_ptr analyzeCoreRestTags vs :=
  ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

private theorem ac_bv32_zext64_mul4 (v : BitVec 32) :
    BitVec.setWidth 64 v * 4#64 = BitVec.ofNat 64 (4 * v.toNat) := by
  bv_omega

private theorem ac_bv64_mul4_mod4 {x : BitVec 64} (_hx : x.toNat < 2 ^ 62) :
    (x * 4#64).toNat % 4 = 0 := by
  have : (4#64 : BitVec 64).toNat = 4 := rfl; bv_omega

private theorem ac_minSkipShrk_eq (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Minimize.arenaSkipShrk ar alen p fuel =
      Spec.Arena.arenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Minimize.arenaSkipShrk Spec.Arena.arenaSkipShrk
    split
    · split
      · exact ac_minSkipShrk_eq ar alen (p + 1) fuel
      · rfl
    · rfl

private theorem ac_minNextOff_eq (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Minimize.arenaNextOff ar alen cref = Spec.Arena.arenaNextOff ar alen cref := by
  unfold Spec.Minimize.arenaNextOff Spec.Arena.arenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact ac_minSkipShrk_eq ar alen _ _
      · rfl

private theorem ac_minScanRefs_eq (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Spec.Minimize.arenaScanRefs ar alen pos fuel =
      Spec.Reduce.arenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Minimize.arenaScanRefs Spec.Reduce.arenaScanRefs
    split
    · rw [ac_minNextOff_eq, ac_minScanRefs_eq]
    · rfl

private theorem ac_minClauseRefs_eq (h : FullHdr) (ar : List (BitVec 32)) :
    Spec.Minimize.arenaClauseRefs ar h.arena_len.toNat = Spec.Reduce.arenaClauseRefs h ar :=
  ac_minScanRefs_eq ar h.arena_len.toNat 0 h.arena_len.toNat

private theorem ac_minShrinkPre_of_deduce1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (ho : AnalyzeOtfsInvW F0 F_cur hp h ext vs)
    (htl1 : 1 ≤ h.tmp_len.toNat) (htlle : h.tmp_len.toNat ≤ h.cur_vars.toNat)
    (hnd : ((vs.tmp_lits.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup)
    (hfals : ∀ k < h.tmp_len.toNat, let l := (vs.tmp_lits[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vs.values[l]?.getD 0#8 = 0xFF#8)
    (htail : ∀ k, 1 ≤ k → k < h.tmp_len.toNat →
      let lv := (vs.level[(vs.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
      0 < lv ∧ lv < h.cur_level.toNat)
    (huip : (vs.level[(vs.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      h.cur_level.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat))) :
    MinShrinkPre F_cur h vs.values vs.mark vs.tmp_lits vs.min_clr vs.level vs.reason
      vs.shrink_stk vs.work_stk2 vs.wsort vs.arena vs.trail vs.trail_pos vs.work_stk1 := by
  have hl := ho.lengths
  have hmv := hl.max_vars_lt; have hac := hl.arena_cap_lt
  unfold dimacsBound at hmv hac
  have hcv := hl.cur_vars_le; have hal := hl.arena_len_le; have hte := hl.trail_end_le
  have hrefs := ac_minClauseRefs_eq h vs.arena
  have hbounds : MinBaseBounds h vs.mark vs.min_clr vs.level vs.reason vs.work_stk2 vs.wsort
      vs.arena vs.trail vs.values :=
    { mv_lt := by omega, cv_le := hcv, alen_lt := by omega, trl_end_le := hte
      mcl_le := hl.min_clr_len_le, mrk_len := by rw [hl.mark_len]; exact Nat.le_refl _
      mclr_len := by rw [hl.min_clr_len_arr]; exact Nat.le_refl _
      lvl_len := by rw [hl.level_len]; exact Nat.le_refl _
      rsns_len := by rw [hl.reason_len]; exact Nat.le_refl _
      ws2_len := by rw [hl.work_stk2_len]; omega
      wsort_len := by rw [hl.wsort_len]; exact Nat.le_refl _
      ar_len := by rw [hl.arena_len_arr]; exact hal
      trl_len := by rw [hl.trail_len]; omega, vals_len := by rw [hl.values_len]; omega }
  have harena : MinArenaInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena :=
    { refs_wf := fun r hr => by
        rw [hrefs] at hr
        have hwf := ho.core.arena.refs_wf r hr
        rw [ac_minNextOff_eq]
        exact ⟨hwf.1, hwf.2.1, Nat.le_trans hwf.2.2.1 hwf.2.2.2.1, hwf.2.2.2.1⟩
      lits_lt := fun r hr hg l hl' => ho.core.arena.lits_lt r (hrefs ▸ hr) hg l hl'
      entails := fun r hr hg => ho.core.arena.entails r (hrefs ▸ hr) hg }
  have htrail : MinTrailInv F_cur h vs.values vs.level vs.reason vs.trail vs.arena :=
    { arena := harena, cur_level_le := ho.core.cur_level_le
      trail_lits_lt := ho.core.trail_lits_lt, trail_vars_nodup := ho.core.trail_vars_nodup
      vals_neg_iff := ho.core.vals_neg_iff, trail_vals_true := ho.core.trail_vals_true
      vals_pos_on_trail := ho.core.vals_pos_on_trail, vals_lvl_le := ho.core.vals_lvl_le
      vals_level0_sound := ho.core.vals_level0_sound
      reason_inv_below := fun idx hi hlv hne => by
        have hrb := ho.core.reason_inv_below idx hi hlv hne
        dsimp only at hrb ⊢
        by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
            0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hbin] at hrb ⊢; exact hrb
        · rw [ite_eq_right hbin] at hrb ⊢; exact ⟨hrefs.symm ▸ hrb.1, hrb.2.1, hrb.2.2⟩ }
  exact
    { bounds := hbounds, sstk_len := by rw [hl.shrink_stk_len]; exact Nat.le_refl _
      tmp_len := by rw [hl.tmp_lits_len]; exact Nat.le_refl _
      tpos_len := by rw [hl.trail_pos_len]; exact Nat.le_refl _
      ws1_len := by rw [hl.work_stk1_len]; omega
      trail_inv := htrail, trail_pos_inv := ho.core.trail_pos_inv, mrk_zero := ho.mrk_zero
      tmp_len_pos := htl1, tmp_len_le := htlle, vars_nodup := hnd, entails := hent
      lits_falsified := hfals, tail_levels := htail, uip_level := huip }

private theorem ac_analyzeOtfsInvW_of_minShrink {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' mclr' sstk' ws2' wsort' ws1' : List (BitVec 32)}
    {tl' mcl' mcf' conf' llits' mrem' ticks' resSz' : BitVec 64}
    (ho : AnalyzeOtfsInvW F0 F_cur hp h ext vs)
    (hpst : MinShrinkPost F_cur h vs.values vs.mark mrk' vs.tmp_lits tmp' vs.min_clr mclr'
      vs.level vs.shrink_stk sstk' vs.work_stk2 ws2' vs.wsort wsort' vs.work_stk1 ws1' tl' mcl') :
    let h' := minShrinkHdrUpd h tl' mcl' mcf' conf' llits' mrem' ticks' resSz'
    let vs' : ArrVals :=
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                shrink_stk := sstk', work_stk2 := ws2', wsort := wsort', work_stk1 := ws1' }
    AnalyzeOtfsInvW F0 F_cur hp h' ext vs' := by
  intro h' vs'
  have hl := ho.lengths
  have htl'_le : tl'.toNat ≤ h.max_vars.toNat := Nat.le_trans hpst.tl_le hl.tmp_len_le
  have hl' : AnalyzeLengthsOk h' vs' :=
    ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
        hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
        hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len,
        hl.trail_pos_len, hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr,
        hl.watch_stk_len, hl.phases_len, hl.phases_target_len, hl.phases_best_len,
        hl.heap_len_arr, hl.pos_len, hl.q_prev_len, hl.q_next_len, hl.q_stamp_len,
        hpst.wsort_len.trans hl.wsort_len, hl.score_len, hl.glue_used_len, hl.last_learned_len,
        hl.delayed_len_arr, hl.scratch_buf_len⟩,
       hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
       hl.frame_dec_len, hl.walk_best_len, hpst.ws1_len.trans hl.work_stk1_len,
       hpst.ws2_len.trans hl.work_stk2_len, hl.red_refs_len, hl.extend_stk_len⟩,
      htl'_le, hl.lit_mark_len, hpst.tmp_len.trans hl.tmp_lits_len⟩,
     hpst.mcl_le, hpst.mrk_len.trans hl.mark_len, hpst.mclr_len.trans hl.min_clr_len_arr,
     hl.repr_len, hpst.sstk_len.trans hl.shrink_stk_len⟩
  have hcore' : LearnOtfsCoreInvW F0 F_cur h' vs' :=
    ⟨ho.core.ext_sound, ho.core.inconsistent_sound, ho.core.dense_zero,
     arenaClausesInv_congr_hdr (h := h) (h' := h') rfl rfl ho.core.arena,
     arenaVarsNodup_congr_hdr (h := h) (h' := h') rfl ho.core.arena_nodup,
     sparseWatchesInv_congr_hdr (h := h) (h' := h') rfl rfl rfl rfl ho.core.watches,
     ho.core.cur_level_le, ho.core.trail_lits_lt, ho.core.trail_vars_nodup,
     ho.core.vals_domain, ho.core.vals_neg_iff, ho.core.trail_vals_true,
     ho.core.vals_pos_on_trail, ho.core.vals_lvl_le, ho.core.dec_earliest,
     ho.core.levels_inhabited, ho.core.vals_level0_sound, ho.core.trail_pos_inv,
     ho.core.vals_level0_rsn_none, ho.core.frame_trail_lt, ho.core.frame_trail_mono,
     ho.core.frame_trail_before_lt, ho.core.reason_inv_below, ho.core.reason_lit_mem_below⟩
  exact ⟨ho.m6, hl', hcore', ho.last_learned, ho.first_red_ok, ho.frame_dec_ok, hpst.mrk_zero,
    ho.lit_mark_zero⟩

private theorem ac_minShrinkRest_eq (h : FullHdr) (vs : ArrVals)
    (mrk' : List (BitVec 8)) (tmp' mclr' sstk' ws2' wsort' ws1' : List (BitVec 32))
    (tl' mcl' mcf' conf' llits' mrem' ticks' resSz' : BitVec 64) :
    let h' := minShrinkHdrUpd h tl' mcl' mcf' conf' llits' mrem' ticks' resSz'
    let vs' : ArrVals :=
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr', shrink_stk := sstk',
                work_stk2 := ws2', wsort := wsort', work_stk1 := ws1' }
    ArrSet h' analyzeMinShrinkRestTags vs' = ArrSet h analyzeMinShrinkRestTags vs := by
  intro h' vs'
  rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
  exact ArrSet.congr_vals fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)

public theorem ac_set_conflicts_sparse {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hs : AnalyzeSparseInvW F0 F_cur hp h ext vs) (k : BitVec 64) :
    AnalyzeSparseInvW F0 F_cur hp (h.set_conflicts k) ext vs :=
  ⟨hs.m6, analyzeLengthsOk_congr_hdr (h := h) (h' := h.set_conflicts k) ⟨rfl, rfl, rfl⟩
    hs.lengths.min_clr_len_le hs.lengths,
   reduceSparseCoreInvW_congr_hdr (h := h) (h' := h.set_conflicts k) rfl hs.core,
   hs.first_red_ok, hs.frame_dec_ok, hs.mrk_zero, hs.lit_mark_zero⟩

private theorem ac_set_conflicts_cut {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hc : AnalyzeCutInvW F0 F_cur cut hp h ext vs) (k : BitVec 64) :
    AnalyzeCutInvW F0 F_cur cut hp (h.set_conflicts k) ext vs :=
  analyzeCutInvW_congr_hdr (h := h) (h' := h.set_conflicts k) ⟨rfl, rfl, rfl⟩
    hc.lengths.min_clr_len_le hc.m6 hc

private theorem ac_set_tmp0_cut {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hc : AnalyzeCutInvW F0 F_cur cut hp h ext vs)
    (hcv_pos : 0 < h.cur_vars.toNat) (v0 : BitVec 32) :
    let h' := h.set_tmp_len 1#64
    let vs' := { vs with tmp_lits := vs.tmp_lits.set 0 v0 }
    AnalyzeCutInvW F0 F_cur cut hp h' ext vs' := by
  intro h' vs'
  have hl := hc.lengths
  have h1_le : (1#64 : BitVec 64).toNat ≤ h.max_vars.toNat := by
    have := hl.cur_vars_le; change 1 ≤ _; omega
  have hl' : AnalyzeLengthsOk h' vs' :=
    ⟨⟨⟨⟨hl.max_vars_lt, hl.arena_cap_lt, hl.wcap_lt, hl.delayed_cap_lt, hl.scratch_cap_lt,
        hl.cur_vars_le, hl.arena_len_le, hl.wlen_le, hl.trail_end_le, hl.propagated_le,
        hl.values_len, hl.flags_len, hl.level_len, hl.reason_len, hl.trail_len,
        hl.trail_pos_len, hl.frame_trail_len, hl.watch_vec_len, hl.arena_len_arr,
        hl.watch_stk_len, hl.phases_len, hl.phases_target_len, hl.phases_best_len,
        hl.heap_len_arr, hl.pos_len, hl.q_prev_len, hl.q_next_len, hl.q_stamp_len,
        hl.wsort_len, hl.score_len, hl.glue_used_len, hl.last_learned_len, hl.delayed_len_arr,
        hl.scratch_buf_len⟩,
       hl.red_cap_lt, hl.extend_cap_lt, hl.extend_len_le, hl.mv_le_max, hl.bva_cap_eq,
       hl.frame_dec_len, hl.walk_best_len, hl.work_stk1_len, hl.work_stk2_len,
       hl.red_refs_len, hl.extend_stk_len⟩,
      h1_le, hl.lit_mark_len, by dsimp only [vs']; rw [List.length_set]; exact hl.tmp_lits_len⟩,
     hl.min_clr_len_le, hl.mark_len, hl.min_clr_len_arr, hl.repr_len, hl.shrink_stk_len⟩
  have hcore' : LearnCutCoreInvW F0 F_cur cut h' vs' :=
    ⟨⟨hc.core.ext_sound, hc.core.inconsistent_sound, hc.core.dense_zero,
      arenaClausesInv_congr_hdr (h := h) (h' := h') rfl rfl hc.core.arena,
      arenaVarsNodup_congr_hdr (h := h) (h' := h') rfl hc.core.arena_nodup,
      sparseWatchesInv_congr_hdr (h := h) (h' := h') rfl rfl rfl rfl hc.core.watches,
      hc.core.cur_level_le, hc.core.trail_lits_lt, hc.core.trail_vars_nodup,
      hc.core.vals_domain, hc.core.vals_neg_iff, hc.core.trail_vals_true,
      hc.core.vals_pos_on_trail, hc.core.vals_lvl_le, hc.core.dec_earliest,
      hc.core.levels_inhabited, hc.core.vals_level0_sound, hc.core.trail_pos_inv,
      hc.core.vals_level0_rsn_none, hc.core.frame_trail_lt, hc.core.frame_trail_mono,
      hc.core.frame_trail_before_lt, hc.core.reason_inv_below, hc.core.reason_lit_mem_below⟩,
     hc.core.cut_le, hc.core.reason_inv_cut, hc.core.reason_lit_mem_cut⟩
  exact ⟨hc.m6, hl', hcore', hc.last_learned, hc.first_red_ok, hc.frame_dec_ok, hc.mrk_zero,
    hc.lit_mark_zero⟩

/-- Shared invariant after `shrink_and_minimize_impl` and optional `reasons`/`tick`/`smooth`. -/
private structure AcShrinkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h_entry h' : FullHdr) (ext' : List (BitVec 64)) (vs_entry vs' : ArrVals) : Prop where
  cfg : h_entry.CfgEq h'
  otfs : AnalyzeOtfsInvW F0 F_cur hp h' ext' vs'
  cur_level_pos : 0 < h'.cur_level.toNat
  tmp_len_ge : 1 ≤ h'.tmp_len.toNat
  tmp_len_le : h'.tmp_len.toNat ≤ h'.cur_vars.toNat
  vars_nodup : ((vs'.tmp_lits.take h'.tmp_len.toNat).map fun x => x.toNat / 2).Nodup
  lits_falsified : ∀ k < h'.tmp_len.toNat, let l := (vs'.tmp_lits[k]?.getD 0#32).toNat
    l < 2 * h'.cur_vars.toNat ∧ vs'.values[l]?.getD 0#8 = 0xFF#8
  tail_levels : ∀ k, 1 ≤ k → k < h'.tmp_len.toNat →
    let lv := (vs'.level[(vs'.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    0 < lv ∧ lv < h'.cur_level.toNat
  entails : (cnfOfClauses F_cur).EntailsClause
    (cnfClause ((vs'.tmp_lits.take h'.tmp_len.toNat).map BitVec.toNat))
  cur_vars_eq : h'.cur_vars = h_entry.cur_vars
  fuel_eq : h'.fuel = h_entry.fuel
  cur_level_le : h'.cur_level.toNat ≤ h_entry.cur_level.toNat
  glue_used23_eq : vs'.glue_used[23]? = vs_entry.glue_used[23]?
  cov : h'.probing = 0#64 → h'.min_clr_len.toNat ≤ h'.cur_vars.toNat ∧
    ∀ k < h'.min_clr_len.toNat, (vs'.work_stk1[k]?.getD 0#32).toNat < h'.cur_vars.toNat

private theorem acShrinkPost_step_hdr {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h_e h1 h2 : FullHdr} {ext1 : List (BitVec 64)} {vs_e vs1 vs2 : ArrVals}
    (hp1 : AcShrinkPost F0 F_cur hp h_e h1 ext1 vs_e vs1)
    (hf : RestoreBumpHdrFrame h1 h2) (hmcl : h2.min_clr_len = h1.min_clr_len)
    (hva : vs2.values = vs1.values) (hlv : vs2.level = vs1.level)
    (htmp : vs2.tmp_lits = vs1.tmp_lits) (hws1 : vs2.work_stk1 = vs1.work_stk1)
    (hgu2 : vs2.glue_used[23]? = vs1.glue_used[23]?)
    (ho2 : AnalyzeOtfsInvW F0 F_cur hp h2 ext1 vs2) :
    AcShrinkPost F0 F_cur hp h_e h2 ext1 vs_e vs2 := by
  have hcv : h2.cur_vars = h1.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf.core
  have htl : h2.tmp_len = h1.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hf.core
  have hcl : h2.cur_level = h1.cur_level := congrArg CoreHdrExceptMcl.cur_level hf.core
  have hfl : h2.fuel = h1.fuel := congrArg CoreHdrExceptMcl.fuel hf.core
  have hpr : h2.probing = h1.probing := congrArg CoreHdrExceptMcl.probing hf.core
  exact
    { cfg := FullHdr.CfgEq.trans hp1.cfg hf.cfg, otfs := ho2
      cur_level_pos := hcl.symm ▸ hp1.cur_level_pos
      tmp_len_ge := htl.symm ▸ hp1.tmp_len_ge, tmp_len_le := htl.symm ▸ hcv.symm ▸ hp1.tmp_len_le
      vars_nodup := htmp.symm ▸ htl.symm ▸ hp1.vars_nodup
      lits_falsified := fun k hk => by
        rw [htl] at hk; rw [htmp, hcv, hva]; exact hp1.lits_falsified k hk
      tail_levels := fun k h1k hk => by
        rw [htl] at hk; rw [hlv, htmp, hcl]; exact hp1.tail_levels k h1k hk
      entails := htmp.symm ▸ htl.symm ▸ hp1.entails
      cur_vars_eq := hcv.trans hp1.cur_vars_eq, fuel_eq := hfl.trans hp1.fuel_eq
      cur_level_le := hcl.symm ▸ hp1.cur_level_le
      glue_used23_eq := hgu2.trans hp1.glue_used23_eq
      cov := fun h0 => by
        rw [hmcl, hcv, hws1]; exact hp1.cov (hpr.symm.trans h0) }

private theorem ac_learn_final_post {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h6 h7 h9 : FullHdr} {ext9 : List (BitVec 64)} {vs vs6 vs7 vs9 : ArrVals} {r : BitVec 64}
    (hdm0 : h.dense_mode = 0#64)
    (hcfg6 : h.CfgEq h6) (hcv6 : h6.cur_vars = h.cur_vars) (hfl6 : h6.fuel = h.fuel)
    (hcl6 : h6.cur_level.toNat ≤ h.cur_level.toNat)
    (hgu6 : vs6.glue_used[23]? = vs.glue_used[23]?)
    (hcfg7 : h6.CfgEq h7) (hr : r = 0#64 ∨ r = 1#64 ∨ r = 20#64)
    (hcv7 : h7.cur_vars = h6.cur_vars) (hfl7 : h7.fuel.toNat ≤ h6.fuel.toNat)
    (hgu7 : vs7.glue_used[23]? = vs6.glue_used[23]?)
    (h20_7 : r = 20#64 → F0.Unsat ∧ AnalyzeSparseInvW F0 F_cur hp h7 ext9 vs7 ∧
      h7.cur_level.toNat < h6.cur_level.toNat)
    (h1_7 : r = 1#64 → AnalyzeSparseInvW F0 F_cur hp h7 ext9 vs7 ∧
      h7.cur_level.toNat < h6.cur_level.toNat)
    (hcfg9 : h7.CfgEq h9) (hcv9 : h9.cur_vars = h7.cur_vars) (hfl9 : h9.fuel = h7.fuel)
    (hcl9 : h9.cur_level = h7.cur_level) (hdm9 : h9.dense_mode = h7.dense_mode)
    (hgu9 : vs9.glue_used[23]? = vs7.glue_used[23]?)
    (hsp9 : AnalyzeSparseInvW F0 F_cur hp h9 ext9 vs9) :
    AnalyzePost F0 F_cur hp h h9 ext9 vs vs9 r :=
  { cfg_eq := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg6 hcfg7) hcfg9
    ret_cases := hr
    cur_vars_eq := hcv9.trans (hcv7.trans hcv6)
    fuel_le := Nat.le_trans (by rw [hfl9]; exact Nat.le_refl _)
      (Nat.le_trans hfl7 (by rw [hfl6]; exact Nat.le_refl _))
    glue_used23_eq := hgu9.trans (hgu7.trans hgu6)
    on_20 := fun eq20 =>
      let ⟨hu, hsp7, hcl7⟩ := h20_7 eq20
      ⟨hu, hsp9.toOtfs, Nat.le_trans (by rw [hcl9]; exact Nat.le_of_lt hcl7) hcl6,
       hdm9.trans (hsp7.core.dense_zero.trans hdm0.symm)⟩
    on_0 := fun _ => hsp9.toOtfs
    on_1 := fun eq1 => ⟨hsp9, Nat.lt_of_lt_of_le (by rw [hcl9]; exact (h1_7 eq1).2) hcl6⟩ }

public theorem ac_sparse_to_cut {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hs : AnalyzeSparseInvW F0 F_cur hp h ext vs) :
    AnalyzeCutInvW F0 F_cur h.trail_end.toNat hp h ext vs :=
  ⟨hs.m6, hs.lengths,
   ⟨(Spec.Learn.ReduceSparseCoreInvW.toLearnSparse hs.core).toLearnOtfsCoreInvW, Nat.le_refl _,
    hs.core.reason_inv, hs.core.reason_lit_mem⟩,
   hs.core.last_learned, hs.first_red_ok, hs.frame_dec_ok, hs.mrk_zero, hs.lit_mark_zero⟩

public theorem ac_confl_to_cut {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hc : ReduceSparseCoreInvW F0 F_cur h vs)
    (hpos : 0 < h.cur_level.toNat) (hcf : LearnConflictOkW F_cur h vs) :
    LearnConflictOkCut F_cur h.trail_end.toNat h vs :=
  learnConflictOkW_toCut_full hc hpos hcf

/-! ## 2. Factored `dst == 1` Branch (Shrink/Minimize + Glue + Learn + Bump/Reset) -/

@[expose] public noncomputable def acPostDeduce1Expr (hp : BitVec 64) : Expr Val Cont [i64] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk c (a, b, ())
  let cmp64 (c : CmpOp) (a b : Arg Val i64) := Op.mk (.cmp c i64 .bool rfl) (a, b, ())
  .call (as := [i64]) (bs := [i64]) "kissat_shrink_and_minimize_impl" (.var hp, ()) fun p =>
    .group (sig := [[]]) (fun _ => .cons (fun _ =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
         .call (as := [i64, i64]) (bs := [i64]) "kissat_learn_clause"
           (.var hp, .var p.fst, ()) fun pl =>
         .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.var pl.fst, ())) .nil) fun Jr =>
         .let_ (op64 (.add i64) (.var hp) (.imm 520)) fun p4 =>
         .load i64 (.var p4.fst) fun ld =>
         .let_ (cmp64 .eq (.var ld) (.imm 0)) fun p5 =>
         .jnz (.var p5.fst)
           (.let_ (op64 (.add i64) (.var hp) (.imm 272)) fun p6 =>
            .load i64 (.var p6.fst) fun ld =>
            .let_ (cmp64 .ugt (.var ld) (.imm 0)) fun p7 =>
            .jnz (.var p7.fst)
              (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                 .call (as := [i64]) (bs := []) "kissat_reset_analyzed" (.var hp, ()) fun _ =>
                 .jump Jr.fst ()) .nil) fun Jb =>
               .let_ (cmp64 .eq (.var pl.fst) (.imm 1)) fun pe =>
               .jnz (.var pe.fst)
                 (.call (as := [i64, .bool]) (bs := []) "kissat_bump_analyzed"
                    (.var hp, .imm false, ()) fun _ => .jump Jb.fst ())
                 (.jump Jb.fst ()))
              (.jump Jr.fst ()))
           (.jump Jr.fst ())) .nil) fun Js2 =>
       .let_ (op64 (.add i64) (.var hp) (.imm 520)) fun p3 =>
       .load i64 (.var p3.fst) fun ld =>
       .let_ (cmp64 .eq (.var ld) (.imm 0)) fun p4 =>
       .jnz (.var p4.fst)
         (.call (as := [i64, i64]) (bs := []) "kissat_update_smooth"
            (.var hp, .var p.fst, ()) fun _ => .jump Js2.fst ())
         (.jump Js2.fst ())) .nil) fun J0 =>
    .let_ (op64 (.add i64) (.var hp) (.imm 520)) fun p1 =>
    .load i64 (.var p1.fst) fun ld =>
    .let_ (cmp64 .eq (.var ld) (.imm 0)) fun p2 =>
    .jnz (.var p2.fst)
      (.call (as := [i64]) (bs := []) "kissat_analyze_reason_side_literals" (.var hp, ()) fun _ =>
       .call (as := [i64]) (bs := []) "kissat_tick_reluctant" (.var hp, ()) fun _ =>
         .jump J0.fst ())
      (.jump J0.fst ())

public theorem ac_post_deduce1_wp (Γ : Env)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → F hp h1 = F hp h2)
    (hMinShrink : ∀ a m Q X, Spec.Minimize.kissatShrinkAndMinimizeImplSpec a m Q X →
      Γ "kissat_shrink_and_minimize_impl" [i64] [i64] a m Q X)
    (hReasons : ∀ a m Q X, acReasonsSpecWith F a m Q X →
      Γ "kissat_analyze_reason_side_literals" [i64] [] a m Q X)
    (hTick : ∀ a m Q X, acHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, acHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X)
    (hLearn : ∀ a m Q X, acLearnSpecWith F a m Q X →
      Γ "kissat_learn_clause" [i64, i64] [i64] a m Q X)
    (hBump : ∀ a m Q X, acBumpFalseSpecWith F a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hReset : ∀ a m Q X, acResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h h3 : FullHdr} {ext3 : List (BitVec 64)} {vs vs3 : ArrVals}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hdm0 : h.dense_mode = 0#64) (hcfg13 : h.CfgEq h3)
    (hcv13 : h3.cur_vars = h.cur_vars) (hfl13 : h3.fuel = h.fuel)
    (hcl13 : h3.cur_level.toNat ≤ h.cur_level.toNat)
    (hgu13 : vs3.glue_used[23]? = vs.glue_used[23]?)
    (hpos3 : 0 < h3.cur_level.toNat)
    (ho3 : AnalyzeOtfsInvW F0 F_cur hp h3 ext3 vs3)
    (htl1 : 1 ≤ h3.tmp_len.toNat) (htlle : h3.tmp_len.toNat ≤ h3.cur_vars.toNat)
    (hnd3 : ((vs3.tmp_lits.take h3.tmp_len.toNat).map fun x => x.toNat / 2).Nodup)
    (hfals3 : ∀ k < h3.tmp_len.toNat, let l := (vs3.tmp_lits[k]?.getD 0#32).toNat
      l < 2 * h3.cur_vars.toNat ∧ vs3.values[l]?.getD 0#8 = 0xFF#8)
    (htail3 : ∀ k, 1 ≤ k → k < h3.tmp_len.toNat →
      let lv := (vs3.level[(vs3.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
      0 < lv ∧ lv < h3.cur_level.toNat)
    (huip3 : (vs3.level[(vs3.tmp_lits[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      h3.cur_level.toNat)
    (hent3 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs3.tmp_lits.take h3.tmp_len.toNat).map BitVec.toNat)))
    (hm3 : (AnalyzeMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3)
    (hQ : ∀ r h' ext' vs' m', AnalyzePost F0 F_cur hp h h' ext' vs vs' r →
      (AnalyzeMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (acPostDeduce1Expr hp) m3 := by
  unfold acPostDeduce1Expr
  rw [analyzeMem_carve_minShrink] at hm3
  refine wp_call_of_spec _ _ (hMinShrink (hp, PUnit.unit) m3 _ _
    ⟨F_cur, h3, vs3.values, vs3.mark, vs3.tmp_lits, vs3.min_clr, vs3.level, vs3.reason,
     vs3.shrink_stk, vs3.work_stk2, vs3.wsort, vs3.arena, vs3.trail, vs3.trail_pos,
     vs3.work_stk1,
     (array64 (hp - 2304#64) ext3 ⋆ ArrSet h3 analyzeMinShrinkRestTags vs3) ⋆ F hp h3 ⋆ R,
     ac_minShrinkPre_of_deduce1 ho3 htl1 htlle hnd3 hfals3 htail3 huip3 hent3,
     by framecalc, ?_⟩)
  intro glue mrk4 tmp4 mclr4 sstk4 ws2_4 wsort4 ws1_4 tl4 mcl4 mcf4 conf4 ll4 mrem4 tk4 rsz4 m4
  dsimp only; intro hp4 hm4
  let h4 := minShrinkHdrUpd h3 tl4 mcl4 mcf4 conf4 ll4 mrem4 tk4 rsz4
  let vs4 : ArrVals :=
    { vs3 with mark := mrk4, tmp_lits := tmp4, min_clr := mclr4,
               shrink_stk := sstk4, work_stk2 := ws2_4, wsort := wsort4, work_stk1 := ws1_4 }
  have ho4 := ac_analyzeOtfsInvW_of_minShrink (ws2' := ws2_4) (mcf' := mcf4) (conf' := conf4)
    (llits' := ll4) (mrem' := mrem4) (ticks' := tk4) (resSz' := rsz4) ho3 hp4
  have hfals4 : ∀ k < tl4.toNat,
      let l := (tmp4[k]?.getD 0#32).toNat
      l < 2 * h3.cur_vars.toNat ∧ vs3.values[l]?.getD 0#8 = 0xFF#8 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp only [hp4.head_eq]
      exact hfals3 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one htl1)
    · exact ⟨(hp4.tail_ok k (Nat.pos_of_ne_zero hk0) hk).1,
        (hp4.tail_ok k (Nat.pos_of_ne_zero hk0) hk).2.1⟩
  have hm4' : (AnalyzeMem hp h4 ext3 vs4 ⋆ F hp h4 ⋆ R) m4 := by
    rw [analyzeMem_carve_minShrink, ac_minShrinkRest_eq, ← hF hp h3 h4 rfl rfl]
    dsimp only [h4, vs4]; framecalc
  clear hm3 hm4
  refine wp_join_group (ts := [])
    (fun () m6 => ∃ h6 ext6 vs6, AcShrinkPost F0 F_cur hp h h6 ext6 vs vs6 ∧
      (AnalyzeMem hp h6 ext6 vs6 ⋆ F hp h6 ⋆ R) m6)
    (fun _ ⟨⟩ m6 ⟨h6, ext6, vs6, hsp6, hm6⟩ => by
      rw [Blocks.get_here]
      refine wp_join_group (ts := [])
        (fun () m6b => ∃ h6b vs6b, AcShrinkPost F0 F_cur hp h h6b ext6 vs vs6b ∧
          (AnalyzeMem hp h6b ext6 vs6b ⋆ F hp h6b ⋆ R) m6b)
        (fun _ ⟨⟩ m6b ⟨h6b, vs6b, hsp6b, hm6b⟩ => by
          rw [Blocks.get_here]
          refine wp_call_of_spec _ _ (hLearn (hp, glue, PUnit.unit) m6b _ _
            ⟨F0, F_cur, h6b, ext6, vs6b, R, hsp6b.otfs, hsp6b.cur_level_pos,
             hsp6b.tmp_len_ge, hsp6b.tmp_len_le, hsp6b.vars_nodup,
             hsp6b.lits_falsified, hsp6b.tail_levels, hsp6b.entails, hm6b, ?_⟩)
          intro lret h7 ext7 vs7 m7 hcfg7 hlr hcv7 hfl7 hpr7 hmcl7 hws1_7 hgu7 h20_7 h0_7 h1_7 hm7
          have hsp7 : AnalyzeSparseInvW F0 F_cur hp h7 ext7 vs7 := by
            rcases hlr with rfl | rfl | rfl
            · exact h0_7 rfl
            · exact (h1_7 rfl).1
            · exact (h20_7 rfl).2.1
          have hfin : ∀ h9 vs9 m9, h7.CfgEq h9 → h9.cur_vars = h7.cur_vars →
              h9.fuel = h7.fuel → h9.cur_level = h7.cur_level →
              h9.dense_mode = h7.dense_mode → vs9.glue_used[23]? = vs7.glue_used[23]? →
              AnalyzeSparseInvW F0 F_cur hp h9 ext7 vs9 →
              (AnalyzeMem hp h9 ext7 vs9 ⋆ F hp h9 ⋆ R) m9 → Q (lret, ()) m9 :=
            fun h9 vs9 m9 hc9 hv9 hf9 hl9 hd9 hgu9 hs9 hm9 =>
              hQ lret h9 ext7 vs9 m9
                (ac_learn_final_post hdm0 hsp6b.cfg hsp6b.cur_vars_eq hsp6b.fuel_eq
                  hsp6b.cur_level_le hsp6b.glue_used23_eq hcfg7 hlr hcv7 hfl7 hgu7
                  h20_7 h1_7 hc9 hv9 hf9 hl9 hd9 hgu9 hs9) hm9
          refine wp_join_group (ts := []) (fun () m9 => Q (lret, ()) m9)
            (fun _ ⟨⟩ m9 hq9 => by
              rw [Blocks.get_here]; sym => fsteps_nogrp; ftactic => exact hq9)
            (fun _ _ => by
              dsimp only [AnalyzeMem] at hm7
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hpr7_0 : h7.probing = 0#64 := by assumption
                    have hcov7 : h7.min_clr_len.toNat ≤ h7.cur_vars.toNat ∧
                        ∀ k < h7.min_clr_len.toNat,
                          (vs7.work_stk1[k]?.getD 0#32).toNat < h7.cur_vars.toNat := by
                      rw [hmcl7, hcv7, hws1_7]
                      exact hsp6b.cov (hpr7.symm.trans hpr7_0)
                    change (AnalyzeMem hp h7 ext7 vs7 ⋆ F hp h7 ⋆ R) m7 at hm7
                    refine wp_join_group (ts := [])
                      (fun () m8 => ∃ h8 vs8, h7.CfgEq h8 ∧
                        h8.cur_vars = h7.cur_vars ∧ h8.fuel = h7.fuel ∧
                        h8.cur_level = h7.cur_level ∧ h8.dense_mode = h7.dense_mode ∧
                        vs8.glue_used[23]? = vs7.glue_used[23]? ∧
                        AnalyzeSparseInvW F0 F_cur hp h8 ext7 vs8 ∧
                        (AnalyzeMem hp h8 ext7 vs8 ⋆ F hp h8 ⋆ R) m8)
                      (fun _ ⟨⟩ m8 ⟨h8, vs8, hc8, hv8, hf8, hl8, hd8, hgu8, hs8, hm8⟩ => by
                        rw [Blocks.get_here]
                        refine wp_call_of_spec _ _ (hReset (hp, PUnit.unit) m8 _ _
                          ⟨F0, F_cur, h8, ext7, vs8, R, hs8, hm8, ?_⟩)
                        intro mrk9 m9; dsimp only; intro hsp9 hm9
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hfin (h8.set_min_clr_len 0#64) { vs8 with mark := mrk9 } m9
                              hc8 hv8 hf8 hl8 hd8 hgu8 hsp9 hm9)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_call_of_spec _ _
                                (hBump (hp, false, PUnit.unit) m7 _ _
                                  ⟨F0, F_cur, h7, ext7, vs7, R, rfl, hsp7, hcov7.1,
                                   hcov7.2, hm7, ?_⟩)
                              intro h8 vs8 m8 hf8 _ hgu8 hsp8 hm8
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨h8, vs8, hf8.cfg,
                                    congrArg CoreHdrExceptMcl.cur_vars hf8.core,
                                    congrArg CoreHdrExceptMcl.fuel hf8.core,
                                    congrArg CoreHdrExceptMcl.cur_level hf8.core,
                                    congrArg CoreHdrExceptMcl.dense_mode hf8.core,
                                    hgu8, hsp8, hm8⟩
                          · ftactic => exact ⟨h7, vs7, rfl, rfl, rfl, rfl, rfl, rfl, hsp7, hm7⟩)
                · ftactic => exact hfin h7 vs7 m7 rfl rfl rfl rfl rfl rfl hsp7 hm7
                · ftactic => exact hfin h7 vs7 m7 rfl rfl rfl rfl rfl rfl hsp7 hm7))
        (fun _ _ => by
          dsimp only [AnalyzeMem] at hm6
          sym =>
            fsteps_nogrp
            · ftactic =>
                change (AnalyzeMem hp h6 ext6 vs6 ⋆ F hp h6 ⋆ R) m6 at hm6
                refine wp_call_of_spec _ _ (hEma (hp, glue, PUnit.unit) m6 _ _
                  ⟨F0, F_cur, h6, ext6, vs6, R, hsp6.otfs, hm6, ?_⟩)
                intro h6b vs6b m6b hf6b hmcl6b hva6b hlv6b htmp6b hws1_6b hgu6b ho6b hm6b
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h6b, vs6b, acShrinkPost_step_hdr hsp6 hf6b hmcl6b hva6b
                      hlv6b htmp6b hws1_6b hgu6b ho6b, hm6b⟩
            · ftactic => exact ⟨h6, vs6, hsp6, hm6⟩))
    (fun _ _ => by
      dsimp only [AnalyzeMem] at hm4'
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpr4_0 : h4.probing = 0#64 := by assumption
            change (AnalyzeMem hp h4 ext3 vs4 ⋆ F hp h4 ⋆ R) m4 at hm4'
            refine wp_call_of_spec _ _ (hReasons (hp, PUnit.unit) m4 _ _
              ⟨F0, F_cur, h4, ext3, vs4, R, ho4, hm4', ?_⟩)
            intro h5 ext5 vs5 m5 hf5 hva5 hlv5 htmp5 hgu5 ho5 hcov5 hm5
            refine wp_call_of_spec _ _ (hTick (hp, PUnit.unit) m5 _ _
              ⟨F0, F_cur, h5, ext5, vs5, R, ho5, hm5, ?_⟩)
            intro h6 vs6 m6 hf6 hmcl6 hva6 hlv6 htmp6 hws1_6 hgu6 ho6 hm6
            have hcv5 : h5.cur_vars = h4.cur_vars := congrArg CoreHdrExceptMcl.cur_vars hf5.core
            have htl5 : h5.tmp_len = h4.tmp_len := congrArg CoreHdrExceptMcl.tmp_len hf5.core
            have hcl5 : h5.cur_level = h4.cur_level := congrArg CoreHdrExceptMcl.cur_level hf5.core
            have hfl5 : h5.fuel = h4.fuel := congrArg CoreHdrExceptMcl.fuel hf5.core
            have hsp5 : AcShrinkPost F0 F_cur hp h h5 ext5 vs vs5 :=
              { cfg := FullHdr.CfgEq.trans hcfg13 hf5.cfg, otfs := ho5
                cur_level_pos := hcl5.symm ▸ hpos3, tmp_len_ge := htl5.symm ▸ hp4.tl_pos
                tmp_len_le := htl5.symm ▸ hcv5.symm ▸ Nat.le_trans hp4.tl_le htlle
                vars_nodup := htmp5.symm ▸ htl5.symm ▸ hp4.vars_nodup
                lits_falsified := fun k hk => by
                  rw [htl5] at hk; rw [htmp5, hcv5, hva5]; exact hfals4 k hk
                tail_levels := fun k h1k hk => by
                  rw [htl5] at hk; rw [hlv5, htmp5, hcl5]
                  exact ⟨(hp4.tail_ok k h1k hk).2.2.1, (hp4.tail_ok k h1k hk).2.2.2⟩
                entails := htmp5.symm ▸ htl5.symm ▸ hp4.entails
                cur_vars_eq := hcv5.trans hcv13, fuel_eq := hfl5.trans hfl13
                cur_level_le := hcl5.symm ▸ hcl13, glue_used23_eq := hgu5.trans hgu13
                cov := fun _ => hcv5.symm ▸ hcov5 hpr4_0 }
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨h6, ext5, vs6, acShrinkPost_step_hdr hsp5 hf6 hmcl6 hva6 hlv6 htmp6 hws1_6
                  hgu6 ho6, hm6⟩
        · ftactic =>
            have hpr4_ne : h4.probing ≠ 0#64 := by assumption
            exact ⟨h4, ext3, vs4,
              { cfg := hcfg13, otfs := ho4, cur_level_pos := hpos3, tmp_len_ge := hp4.tl_pos
                tmp_len_le := Nat.le_trans hp4.tl_le htlle, vars_nodup := hp4.vars_nodup
                lits_falsified := hfals4
                tail_levels := fun k h1k hk =>
                  ⟨(hp4.tail_ok k h1k hk).2.2.1, (hp4.tail_ok k h1k hk).2.2.2⟩
                entails := hp4.entails, cur_vars_eq := hcv13, fuel_eq := hfl13
                cur_level_le := hcl13, glue_used23_eq := hgu13
                cov := fun h0 => absurd h0 hpr4_ne }, hm4'⟩)

/-! ## 3. Factored `dst == 2` Branch (OTFS Retry Probing Setup) -/

@[expose] public noncomputable def acPostDeduce2Expr (hp pTmp pAr : BitVec 64) (J : Cont []) :
    Expr Val Cont [i64] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk c (a, b, ())
  let cmp64 (c : CmpOp) (a b : Arg Val i64) := Op.mk (.cmp c i64 .bool rfl) (a, b, ())
  .let_ (op64 (.add i64) (.var hp) (.imm 520)) fun p1 =>
  .load i64 (.var p1.fst) fun ld =>
  .let_ (cmp64 .eq (.var ld) (.imm 0)) fun p2 =>
  .jnz (.var p2.fst)
    (.let_ (op64 (.add i64) (.var hp) (.imm 336)) fun p3 =>
     .load i64 (.var p3.fst) fun ld =>
     .let_ (op64 (.add i64) (.var ld) (.imm 1)) fun p4 =>
     .let_ (op64 (.add i64) (.var hp) (.imm 336)) fun p5 =>
     .store (t := i64) (.var p4.fst) (.var p5.fst)
       (.call (as := [i64]) (bs := []) "kissat_update_tier_limits" (.var hp, ()) fun _ =>
        .group (sig := [[]]) (fun _ => .cons (fun _ =>
          .call (as := [i64, .bool]) (bs := []) "kissat_restore_bump_analyzed_mode"
            (.var hp, .imm false, ()) fun _ => .jump J ()) .nil) fun Jt =>
        .let_ (op64 (.add i64) (.var hp) (.imm 776)) fun p6 =>
        .load i64 (.var p6.fst) fun ld =>
        .let_ (cmp64 .ugt (.var ld) (.imm 0)) fun p7 =>
        .jnz (.var p7.fst)
          (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jt.fst ()) .nil) fun Jc1 =>
           .let_ (op64 (.add i64) (.var hp) (.imm 528)) fun p8 =>
           .load i64 (.var p8.fst) fun ld =>
           .let_ (cmp64 .eq (.var ld) (.imm 1)) fun p9 =>
           .jnz (.var p9.fst)
             (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun s0 =>
              .let_ (op64 (.mul i64) (.var s0.fst) (.imm 4)) fun o0 =>
              .let_ (op64 (.add i64) (.var pTmp) (.var o0.fst)) fun pt =>
              .let_ (op64 (.add i64) (.var hp) (.imm 536)) fun pc =>
              .load i64 (.var pc.fst) fun ld =>
              .let_ (Op.mk (.trunc 64 32) (.var ld, ())) fun tr =>
              .store (t := i32) (.var tr.fst) (.var pt.fst)
                (.let_ (op64 (.add i64) (.var hp) (.imm 192)) fun pl =>
                 .store (t := i64) (.imm 1) (.var pl.fst) (.jump Jc1.fst ())))
             (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Jc1.fst ()) .nil) fun Jc2 =>
              .let_ (op64 (.add i64) (.var hp) (.imm 528)) fun p8 =>
              .load i64 (.var p8.fst) fun ld =>
              .let_ (cmp64 .eq (.var ld) (.imm 2)) fun p9 =>
              .jnz (.var p9.fst)
                (.let_ (op64 (.add i64) (.var hp) (.imm 176)) fun pa =>
                 .load i64 (.var pa.fst) fun cr =>
                 .let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pb =>
                 .load i64 (.var pb.fst) fun al =>
                 .let_ (cmp64 .ult (.var cr) (.var al)) fun pc =>
                 .jnz (.var pc.fst)
                   (.let_ (op64 (.add i64) (.var hp) (.imm 48)) fun pd =>
                    .load i64 (.var pd.fst) fun al2 =>
                    .let_ (op64 (.add i64) (.var hp) (.imm 176)) fun pe =>
                    .load i64 (.var pe.fst) fun cr2 =>
                    .let_ (op64 (.sub i64) (.var al2) (.var cr2)) fun df =>
                    .let_ (cmp64 .ult (.imm 3) (.var df.fst)) fun pf =>
                    .jnz (.var pf.fst)
                      (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun s0 =>
                       .let_ (op64 (.mul i64) (.var s0.fst) (.imm 4)) fun o0 =>
                       .let_ (op64 (.add i64) (.var pTmp) (.var o0.fst)) fun pt =>
                       .let_ (op64 (.add i64) (.var hp) (.imm 176)) fun pg =>
                       .load i64 (.var pg.fst) fun cr3 =>
                       .let_ (op64 (.add i64) (.var cr3) (.imm 3)) fun idx =>
                       .let_ (op64 (.mul i64) (.var idx.fst) (.imm 4)) fun ao =>
                       .let_ (op64 (.add i64) (.var pAr) (.var ao.fst)) fun par =>
                       .load i32 (.var par.fst) fun lv =>
                       .store (t := i32) (.var lv) (.var pt.fst)
                         (.let_ (op64 (.add i64) (.var hp) (.imm 192)) fun pl =>
                          .store (t := i64) (.imm 1) (.var pl.fst) (.jump Jc2.fst ())))
                      (.jump Jc2.fst ()))
                   (.jump Jc2.fst ()))
                (.jump Jc2.fst ())))
          (.jump Jt.fst ())))
    (.jump J ())

public theorem ac_post_deduce2_wp (Γ : Env)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → F hp h1 = F hp h2)
    (hUpdTier : ∀ a m Q X, acTierLimitsSpecWith F a m Q X →
      Γ "kissat_update_tier_limits" [i64] [] a m Q X)
    (hRestore : ∀ a m Q X, acRestoreBumpSpecWith F a m Q X →
      Γ "kissat_restore_bump_analyzed_mode" [i64, .bool] [] a m Q X)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut3 : Nat} {hp : BitVec 64}
    {h h3 : FullHdr} {ext3 : List (BitVec 64)} {vs vs3 : ArrVals}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {J : Cont []}
    (hac_lt : h.arena_cap.toNat < 2 ^ 29)
    (hcut3_le : cut3 ≤ h3.trail_end.toNat) (hcfg13 : h.CfgEq h3)
    (hcut3 : AnalyzeCutInvW F0 F_cur cut3 hp h3 ext3 vs3)
    (hcf3 : LearnConflictOkCut F_cur cut3 h3 vs3)
    (hcv13 : h3.cur_vars = h.cur_vars) (hfl13 : h3.fuel = h.fuel)
    (hcl13 : h3.cur_level.toNat ≤ h.cur_level.toNat)
    (hgu13 : vs3.glue_used[23]? = vs.glue_used[23]?)
    (hm3 : (AnalyzeMem hp h3 ext3 vs3 ⋆ F hp h3 ⋆ R) m3)
    (hJ : ∀ mc, (∃ h3c ext3c vs3c, cut3 ≤ h3c.trail_end.toNat ∧ h.CfgEq h3c ∧
      AnalyzeCutInvW F0 F_cur cut3 hp h3c ext3c vs3c ∧
      LearnConflictOkCut F_cur cut3 h3c vs3c ∧ h3c.cur_vars = h.cur_vars ∧
      h3c.arena_len = h3.arena_len ∧ h3c.dense_mode = h3.dense_mode ∧
      vs3c.arena = vs3.arena ∧ vs3c.watch_vec = vs3.watch_vec ∧ vs3c.watch_stk = vs3.watch_stk ∧
      h3c.fuel = h.fuel ∧ h3c.cur_level.toNat ≤ h.cur_level.toNat ∧
      vs3c.glue_used[23]? = vs.glue_used[23]? ∧
      (AnalyzeMem hp h3c ext3c vs3c ⋆ F hp h3c ⋆ R) mc) →
      J () mc) :
    wp Γ Q X (acPostDeduce2Expr hp h.tmp_lits h.arena J) m3 := by
  unfold acPostDeduce2Expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m3k hm3k
        let h3k := h3.set_conflicts (h3.conflicts + 1#64)
        have hcut3k := ac_set_conflicts_cut hcut3 (h3.conflicts + 1#64)
        have hcf3k : LearnConflictOkCut F_cur cut3 h3k vs3 :=
          learnConflictOkCut_congr_hdr (h := h3) (h' := h3k) rfl hcf3
        have hm3k' : (AnalyzeMem hp h3k ext3 vs3 ⋆ F hp h3k ⋆ R) m3k := by
          rw [← hF hp h3 h3k rfl rfl]
          dsimp only [AnalyzeMem]
          rw [ArrSet.congr_hdr (h := h3k) (h' := h3) rfl]
          framecalc
        clear hm3 hm3k
        refine wp_call_of_spec _ _ (hUpdTier (hp, PUnit.unit) m3k _ _
          ⟨F0, F_cur, cut3, h3k, ext3, vs3, R, hcut3k, hcf3k, hm3k', ?_⟩)
        intro h3t ext3t vs3t m3t hf3t _ hgu3t har_t' hwv_t' hws_t' hcut3t hcf3t hm3t
        have hcfg_t : h.CfgEq h3t := FullHdr.CfgEq.trans hcfg13 hf3t.cfg
        have hmv_t : h3t.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg_t
        have hac_t : h3t.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg_t
        have htl_t : vs3t.tmp_lits.length = h.max_vars.toNat :=
          hmv_t ▸ hcut3t.lengths.tmp_lits_len
        have har_t : vs3t.arena.length = h.arena_cap.toNat := hac_t ▸ hcut3t.lengths.arena_len_arr
        have hcv_t : h3t.cur_vars = h.cur_vars :=
          (congrArg CoreHdrExceptMcl.cur_vars hf3t.core).trans hcv13
        have hal_t' : h3t.arena_len = h3.arena_len := congrArg CoreHdrExceptMcl.arena_len hf3t.core
        have hdm_t' : h3t.dense_mode = h3.dense_mode :=
          congrArg CoreHdrExceptMcl.dense_mode hf3t.core
        have hfl_t : h3t.fuel = h.fuel := (congrArg CoreHdrExceptMcl.fuel hf3t.core).trans hfl13
        have hcl_t : h3t.cur_level.toNat ≤ h.cur_level.toNat := by
          have heq : h3t.cur_level = h3k.cur_level :=
            congrArg CoreHdrExceptMcl.cur_level hf3t.core
          rw [heq]; exact hcl13
        have hte_t : cut3 ≤ h3t.trail_end.toNat := by
          have heq : h3t.trail_end = h3k.trail_end := congrArg CoreHdrExceptMcl.trail_end hf3t.core
          rw [heq]; exact hcut3_le
        have hgu_t : vs3t.glue_used[23]? = vs.glue_used[23]? := hgu3t.trans hgu13
        let P3b : PUnit → Mem 64 → Prop := fun () m3b =>
          ∃ h3b vs3b, cut3 ≤ h3b.trail_end.toNat ∧ h.CfgEq h3b ∧
            AnalyzeCutInvW F0 F_cur cut3 hp h3b ext3t vs3b ∧
            LearnConflictOkCut F_cur cut3 h3b vs3b ∧ h3b.cur_vars = h.cur_vars ∧
            h3b.arena_len = h3.arena_len ∧ h3b.dense_mode = h3.dense_mode ∧
            vs3b.arena = vs3.arena ∧ vs3b.watch_vec = vs3.watch_vec ∧
            vs3b.watch_stk = vs3.watch_stk ∧
            h3b.fuel = h.fuel ∧ h3b.cur_level.toNat ≤ h.cur_level.toNat ∧
            vs3b.glue_used[23]? = vs.glue_used[23]? ∧
            (AnalyzeMem hp h3b ext3t vs3b ⋆ F hp h3b ⋆ R) m3b
        refine wp_join_group (ts := []) P3b
          (fun _ ⟨⟩ m3b ⟨h3b, vs3b, hcut3b_le, hcfg3b, hcut3b, hcf3b, hcv3b, hal3b, hdm3b,
              har3b, hwv3b, hws_b, hfl3b, hcl3b, hgu3b, hm3b⟩ => by
            rw [Blocks.get_here]
            refine wp_call_of_spec _ _ (hRestore (hp, false, PUnit.unit) m3b _ _
              ⟨F0, F_cur, cut3, h3b, ext3t, vs3b, R, hcut3b, hcf3b, hm3b, ?_⟩)
            intro h3r ext3r vs3r m3r hf3r hgu3r har3r hwv3r hws_r hcut3r hcf3r hm3r
            sym =>
              fsteps_nogrp
              ftactic =>
                have hte_r : h3r.trail_end = h3b.trail_end :=
                  congrArg CoreHdrExceptMcl.trail_end hf3r.core
                have hcl_r : h3r.cur_level = h3b.cur_level :=
                  congrArg CoreHdrExceptMcl.cur_level hf3r.core
                exact ⟨h3r, ext3r, vs3r, by rw [hte_r]; exact hcut3b_le,
                  FullHdr.CfgEq.trans hcfg3b hf3r.cfg, hcut3r, hcf3r,
                  (congrArg CoreHdrExceptMcl.cur_vars hf3r.core).trans hcv3b,
                  (congrArg CoreHdrExceptMcl.arena_len hf3r.core).trans hal3b,
                  (congrArg CoreHdrExceptMcl.dense_mode hf3r.core).trans hdm3b,
                  har3r.trans har3b, hwv3r.trans hwv3b, hws_r.trans hws_b,
                  (congrArg CoreHdrExceptMcl.fuel hf3r.core).trans hfl3b,
                  by rw [hcl_r]; exact hcl3b, hgu3r.trans hgu3b, hm3r⟩)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcv_pos : 0 < h3t.cur_vars.toNat := by assumption
                  have h0_tmp : 0 < vs3t.tmp_lits.length := by
                    have := hmv_t ▸ hcut3t.lengths.cur_vars_le; omega
                  have hm3t_f : (AcFocusMem hp h h3t ext3t vs3t ⋆ F hp h3t ⋆ R) m3t := by
                    rwa [acFocusMem_eq_analyzeMem hcfg_t]
                  dsimp only [AcFocusMem] at hm3t_f
                  clear hm3t
                  refine wp_join_group (ts := []) P3b
                    (fun _ ⟨⟩ m3b _ => by rw [Blocks.get_here]; sym => fsteps_nogrp)
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i pk_t hpt _ _ m3b hm3b
                            let h3b := h3t.set_tmp_len 1#64
                            let vs3b := { vs3t with
                              tmp_lits := vs3t.tmp_lits.set 0 (h3t.confl_lit0.setWidth 32) }
                            have hm3b' : (AnalyzeMem hp h3b ext3t vs3b ⋆ F hp h3b ⋆ R) m3b := by
                              have hcfg_3b : h.CfgEq h3b := hcfg_t
                              rw [← acFocusMem_eq_analyzeMem hcfg_3b, ← hF hp h3t h3b rfl rfl]
                              dsimp only [AcFocusMem, h3b, vs3b]
                              rw [acRest_set_tmp, ← hpt]; framecalc
                            exact ⟨h3b, vs3b, hte_t, hcfg_t, ac_set_tmp0_cut hcut3t hcv_pos _,
                              hcf3t, hcv_t, hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t, hcl_t,
                              hgu_t, hm3b'⟩
                        · ftactic =>
                            refine wp_join_group (ts := []) P3b
                              (fun _ ⟨⟩ m3b _ => by rw [Blocks.get_here]; sym => fsteps_nogrp)
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hcr_lt : h3t.confl_ref.toNat < h3t.arena_len.toNat :=
                                        by assumption
                                      have hsub_gt : 3 < (h3t.arena_len - h3t.confl_ref).toNat :=
                                        by assumption
                                      have hal_t : h3t.arena_len.toNat ≤ h.arena_cap.toNat :=
                                        hac_t ▸ hcut3t.lengths.arena_len_le
                                      have hcr3_to : (h3t.confl_ref + 3#64).toNat =
                                          h3t.confl_ref.toNat + 3 := by
                                        have : (3#64 : BitVec 64).toNat = 3 := rfl; bv_omega
                                      have hcr3_lt : (h3t.confl_ref + 3#64).toNat <
                                          vs3t.arena.length := by
                                        have : (h3t.arena_len - h3t.confl_ref).toNat =
                                            h3t.arena_len.toNat - h3t.confl_ref.toNat := by
                                          bv_omega
                                        omega
                                      have hcr3_m4 : ((h3t.confl_ref + 3#64) * 4#64).toNat % 4 =
                                          0 := ac_bv64_mul4_mod4 (by omega)
                                      have hcr3_d4 : ((h3t.confl_ref + 3#64) * 4#64).toNat / 4 =
                                          (h3t.confl_ref + 3#64).toNat :=
                                        bv64_mul4_div4_mul (by omega)
                                      dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i pk_t hpt _ _ m3b hm3b
                                          let h3b := h3t.set_tmp_len 1#64
                                          let v0 := vs3t.arena[((h3t.confl_ref + 3#64) *
                                            4#64).toNat / 4]'(by rw [hcr3_d4]; exact hcr3_lt)
                                          let vs3b := { vs3t with
                                            tmp_lits := vs3t.tmp_lits.set 0 v0 }
                                          have hm3b' :
                                              (AnalyzeMem hp h3b ext3t vs3b ⋆ F hp h3b ⋆ R) m3b :=
                                            by
                                              have hcfg_3b : h.CfgEq h3b := hcfg_t
                                              rw [← acFocusMem_eq_analyzeMem hcfg_3b,
                                                ← hF hp h3t h3b rfl rfl]
                                              dsimp only [AcFocusMem, h3b, vs3b]
                                              rw [acRest_set_tmp, ← hpt]; framecalc
                                          exact ⟨h3b, vs3b, hte_t, hcfg_t,
                                            ac_set_tmp0_cut hcut3t hcv_pos v0, hcf3t, hcv_t,
                                            hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t,
                                            hcl_t, hgu_t, hm3b'⟩
                                  · ftactic =>
                                      have hm3t' :
                                          (AnalyzeMem hp h3t ext3t vs3t ⋆ F hp h3t ⋆ R) m3t := by
                                        rw [← acFocusMem_eq_analyzeMem hcfg_t]
                                        dsimp only [AcFocusMem]; framecalc
                                      exact ⟨h3t, vs3t, hte_t, hcfg_t, hcut3t, hcf3t, hcv_t,
                                        hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t,
                                        hcl_t, hgu_t, hm3t'⟩
                                  · ftactic =>
                                      have hm3t' :
                                          (AnalyzeMem hp h3t ext3t vs3t ⋆ F hp h3t ⋆ R) m3t := by
                                        rw [← acFocusMem_eq_analyzeMem hcfg_t]
                                        dsimp only [AcFocusMem]; framecalc
                                      exact ⟨h3t, vs3t, hte_t, hcfg_t, hcut3t, hcf3t, hcv_t,
                                        hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t,
                                        hcl_t, hgu_t, hm3t'⟩
                                  · ftactic =>
                                      have hm3t' :
                                          (AnalyzeMem hp h3t ext3t vs3t ⋆ F hp h3t ⋆ R) m3t := by
                                        rw [← acFocusMem_eq_analyzeMem hcfg_t]
                                        dsimp only [AcFocusMem]; framecalc
                                      exact ⟨h3t, vs3t, hte_t, hcfg_t, hcut3t, hcf3t, hcv_t,
                                        hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t,
                                        hcl_t, hgu_t, hm3t'⟩))
              · ftactic =>
                  exact ⟨h3t, vs3t, hte_t, hcfg_t, hcut3t, hcf3t, hcv_t,
                    hal_t', hdm_t', har_t', hwv_t', hws_t', hfl_t, hcl_t, hgu_t,
                    hm3t⟩)
    · ftactic =>
        exact ⟨h3, ext3, vs3, hcut3_le, hcfg13, hcut3, hcf3, hcv13, rfl, rfl, rfl, rfl, rfl,
          hfl13, hcl13, hgu13, hm3⟩

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
