/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_mark_garbage`
(`Proofs.Vivify.kissat_vivify_mark_garbage`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem mg_arrSet_carve (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivMarkGarbArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.flags vs.flags ⋆
       ArrSet h (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs) := by
  rw [ArrSet.carve (h := h) (as := vivMarkGarbArrs) (vs := vs) [.arena, .flags]
    (by decide) vivMarkGarbArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem mg_empty_watchesInv (F_cur : List (List Nat)) (cv al wlen : Nat)
    (dm : BitVec 64) (ar : List (BitVec 32)) :
    ModeWatchesInv F_cur cv al wlen dm ar [] [] := by
  have hlay : WatchStackLayout cv wlen [] [] :=
    ⟨fun _ _ => by simp [watchOff, watchSize],
     fun _ _ h => by simp [watchSize] at h,
     fun _ _ _ _ _ h => by simp [watchSize] at h,
     fun _ _ _ h => by simp [watchSize] at h⟩
  unfold ModeWatchesInv
  split
  · exact ⟨hlay, fun _ _ => by simp [watchSize]; exact WatchSliceOk.empty⟩
  · exact ⟨hlay, fun _ _ => by simp [watchSize]; exact DenseWatchSliceOk.empty⟩

private theorem mg_deduce_toCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : VivDeduceCoreOk F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h { vs with watch_vec := [], watch_stk := [] } :=
  coreWitnessInv_of_vivDeduceCoreOk
    { hw with }
    (mg_empty_watchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena)

private theorem mg_deduce_toBacktrackTrailInv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : VivDeduceCoreOk F0 F_cur h vs)
    (hte : h.trail_end.toNat ≤ vs.trail.length) :
    BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail :=
  coreWitnessInv_toBacktrackTrailInv (vs := { vs with watch_vec := [], watch_stk := [] })
    (mg_deduce_toCore hw) hte

private theorem mg_deduce_toLevel0RsnNone {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : VivDeduceCoreOk F0 F_cur h vs) :
    Level0RsnNone h vs := fun idx hidx hlv =>
  coreWitnessInv_toLevel0RsnNone (mg_deduce_toCore hw) idx hidx hlv

private theorem mg_denseBounds_of_metaPres {h h' : FullHdr}
    (hbd : DenseHdrBounds h) (hmpr : VivMetaPres h h')
    (hte' : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hprop' : h'.propagated.toNat ≤ h'.trail_end.toNat) : DenseHdrBounds h' :=
  let hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hmpr.cfg
  let hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hmpr.cfg
  let hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hmpr.cfg
  { max_vars_lt := by rw [hmv]; exact hbd.max_vars_lt
    arena_cap_lt := by rw [hac]; exact hbd.arena_cap_lt
    wcap_lt := by rw [hwc]; exact hbd.wcap_lt
    cur_vars_le := by rw [hmpr.cur_vars, hmv]; exact hbd.cur_vars_le
    arena_len_le := by rw [hmpr.arena_len, hac]; exact hbd.arena_len_le
    wlen_le := by rw [hmpr.wlen, hwc]; exact hbd.wlen_le
    trail_end_le := hte'
    propagated_le := hprop' }

private theorem mg_unreason_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {cref : Nat}
    (hbd0 : DenseHdrBounds h0) (hlen0 : ArrLensOk h0 vivMarkGarbArrs vs0)
    (hw0 : VivDeduceCoreOk F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (href0 : cref ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hmpr1 : VivMetaPres h0 h1) (hlen1_u : ArrLensOk h1 vivUnreasonArrs vs1)
    (hftr1 : vs1.frame_trail = vs0.frame_trail)
    (hun1 : ∀ a, a ∉ vivUnreasonArrs → vs1 a = vs0 a)
    (hbt1 : (h1 = h0 ∧ vs1 = vs0) ∨
      (h1.cur_level = 0#64 ∧ 0 < h0.cur_level.toNat ∧
        BacktrackPost h0 vs0.values vs0.phases_target vs0.phases_best vs0.level vs0.reason
          vs0.trail vs0.trail_pos vs0.frame_trail vs0.heap vs0.pos 0#64 h1.heap_len
          h1.unassigned h1.q_search_idx h1.q_search_stamp h1.trail_end h1.propagated
          vs1.values vs1.phases_target vs1.phases_best vs1.level vs1.reason vs1.trail
          vs1.trail_pos vs1.heap vs1.pos ∧
        h1 = backtrackHdrSet h0 h1.target_assigned h1.best_assigned h1.heap_len
          h1.unassigned h1.q_search_idx h1.q_search_stamp h1.trail_end
          h1.propagated 0#64)) :
    DenseHdrBounds h1 ∧ ArrLensOk h1 vivMarkGarbArrs vs1 ∧
    VivDeduceCoreOk F0 F_cur h1 vs1 ∧ ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧
    cref ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat ∧
    arenaClauseRefs vs1.arena h1.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
  have hlen1 : ArrLensOk h1 vivMarkGarbArrs vs1 := fun a ha => by
    by_cases hu : a ∈ vivUnreasonArrs
    · exact hlen1_u a hu
    · rw [hun1 a hu, expectedArrLen_congr_hdr hmpr1.cfg]; exact hlen0 a ha
  have har1 : vs1.arena = vs0.arena := hun1 .arena (by decide)
  have hrefs1 : arenaClauseRefs vs1.arena h1.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    rw [har1, hmpr1.arena_len]
  have hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena := by
    rw [har1, hmpr1.arena_len]; exact hnd0
  have href1 : cref ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat := hrefs1 ▸ href0
  rcases hbt1 with ⟨rfl, rfl⟩ | ⟨hcl1, hcl0_pos, hpost1, _⟩
  · exact ⟨hbd0, hlen0, hw0, hnd0, href0, rfl⟩
  · have hraw := hpost1.2.2
    have hte_le : h1.trail_end.toNat ≤ h0.trail_end.toNat := hraw.2.2.2.2.2.2.2.1
    have hprop_le : h1.propagated.toNat ≤ h1.trail_end.toNat := hraw.2.2.2.2.2.2.2.2.1
    have hbd1 := mg_denseBounds_of_metaPres hbd0 hmpr1
      (by rw [hmpr1.cur_vars]; exact Nat.le_trans hte_le hbd0.trail_end_le) hprop_le
    have hte0_len : h0.trail_end.toNat ≤ vs0.trail.length := by
      change h0.trail_end.toNat ≤ (vs0 .trail).length
      rw [hlen0 .trail (by decide)]; exact Nat.le_trans hbd0.trail_end_le hbd0.cur_vars_le
    have h0_lt : (0#64).toNat < h0.cur_level.toNat := by
      rw [show (0#64).toNat = 0 from rfl]; exact hcl0_pos
    have hcore1 := coreWitnessInv_of_backtrack (mg_deduce_toCore hw0)
      (vs' := { vs1 with watch_vec := [], watch_stk := [] }) hte0_len h0_lt
      hmpr1.cur_vars hmpr1.arena_len hmpr1.wlen hmpr1.dense_mode hmpr1.inconsistent
      hcl1 har1 rfl rfl hftr1 hpost1
    have hw1 : VivDeduceCoreOk F0 F_cur h1 vs1 :=
      { vivDeduceCoreOk_of_core hcore1 with }
    exact ⟨hbd1, hlen1, hw1, hnd1, href1, hrefs1⟩

private theorem mg_mark_arena_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivMarkGarbArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hna : NonActiveReason h vs cref.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr0_lt : cref.toNat < vs.arena.length) (ag' : BitVec 64)
    (ar' : List (BitVec 32)) (h' : FullHdr) (vs' : ArrVals)
    (har' : ar' = vs.arena.set cref.toNat ((vs.arena[cref.toNat]'hcr0_lt) ||| 0x00080000#32))
    (hh' : h' = h.set_arena_garbage ag') (hvs' : vs' = { vs with arena := ar' }) :
    VivMetaPres h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivMarkGarbArrs vs' ∧
    VivDeduceCoreOk F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat ∧
    arenaClauseGarb vs'.arena cref.toNat = true ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize vs'.arena r = arenaClauseSize vs.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r) := by
  subst hh' hvs' har'
  let hdr := vs.arena[cref.toNat]'hcr0_lt
  let ar' := vs.arena.set cref.toNat (hdr ||| 0x00080000#32)
  let h' := h.set_arena_garbage ag'
  let vs' := { vs with arena := ar' }
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hmg := arenaClausesInv_markGarb (by rw [har_len]; exact hbd.arena_len_le) hw.arena href
  have hhdr_eq : arenaHdr vs.arena cref.toNat = hdr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some]
  have har_eq : vs.arena.set cref.toNat (arenaHdr vs.arena cref.toNat ||| 0x00080000#32) = ar' := by
    dsimp only [ar']; rw [hhdr_eq]
  rw [har_eq] at hmg
  have hrefs : arenaClauseRefs ar' h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := hmg.1
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' := hmg.2.1
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := hmg.2.2.1 hnd
  have hdisj : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
      arenaClauseLits ar' r = arenaClauseLits vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r := hmg.2.2.2.2
  have hgarb_cref : arenaClauseGarb ar' cref.toNat = true := by
    unfold arenaClauseGarb arenaHdr
    rw [show ar'[cref.toNat]? = some (hdr ||| 0x00080000#32) from
      List.getElem?_set_self hcr0_lt, Option.getD_some]
    have hbits := (Common.bv32_or_garb_bits hdr).1
    simp [hbits]
  have hdisj_full : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r := by
    intro r hr hne
    have hd := hdisj r hr hne
    refine ⟨hd.2, ?_, hd.1⟩
    unfold arenaClauseSize
    have hne2 : r + 2 ≠ cref.toNat := by
      have hwf_r := hw.arena.refs_wf r hr
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hdj := Dense.arenaScanRefs_disjoint hr href hlt
        have hnb := (Dense.arenaNextOff_bounds (ar := vs.arena) hwf_r.1).1
        omega
      · omega
    rw [show ar'[r + 2]? = vs.arena[r + 2]? from List.getElem?_set_ne hne2.symm]
  have hmpr : VivMetaPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  have hbd' := mg_denseBounds_of_metaPres hbd hmpr hbd.trail_end_le hbd.propagated_le
  have hlen' : ArrLensOk h' vivMarkGarbArrs vs' := fun a ha => by
    cases a with
    | arena =>
      change ar'.length = expectedArrLen h' .arena
      simp only [ar', List.length_set]
      exact hlen .arena (by decide)
    | _ => exact hlen _ ha
  have hrs_inv' : ∀ idx < h'.trail_end.toNat,
      let p := (vs'.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
        if (rsn &&& 0x80000000#32) ≠ 0#32 then
          let ot := (rsn &&& 0x7FFFFFFF#32).toNat
          ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
          (((vs'.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[ot]?.getD 0#8 = 0xFF#8) ∨
            ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
              (vs'.level[ot / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat)
        else
          rsn.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
          arenaClauseGarb vs'.arena rsn.toNat = false ∧
          ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
            q = p ∨
            ((vs'.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[q]?.getD 0#8 = 0xFF#8) ∨
            ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
              (vs'.level[q / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat := by
    intro idx hidx p rsn hne
    have hrs := hw.reason_inv idx hidx hne
    dsimp only [p, rsn, vs', h'] at hrs ⊢
    by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32
    · rw [ite_eq_left hbin] at hrs ⊢; exact hrs
    · have hlg' : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) = 0#32 := Classical.byContradiction fun hn => hbin hn
      rw [ite_eq_right hbin] at hrs ⊢
      let r := (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
      have hne_c : r ≠ cref.toNat := hna idx hidx hne hlg'
      have hd := hdisj r hrs.1 hne_c
      exact ⟨hrefs ▸ hrs.1, hd.2 ▸ hrs.2.1, fun q hq => hrs.2.2 q (hd.1 ▸ hq)⟩
  have hrs_mem' : ∀ idx < h'.trail_end.toNat,
      let p := (vs'.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
        p ∈ arenaClauseLits vs'.arena rsn.toNat := by
    intro idx hidx p rsn hne hlg
    have hrs := hw.reason_inv idx hidx hne
    have hbf : ¬ (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
        0x80000000#32) ≠ 0#32 := fun hm => absurd hlg hm
    rw [ite_eq_right hbf] at hrs
    have hne_c := hna idx hidx hne hlg
    exact (hdisj _ hrs.1 hne_c).1 ▸ hw.reason_lit_mem idx hidx hne hlg
  have hw' : VivDeduceCoreOk F0 F_cur h' vs' :=
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := ha'
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := hw.vals_pos_on_trail
      vals_lvl_le := hw.vals_lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt
      frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt
      reason_inv := hrs_inv'
      reason_lit_mem := hrs_mem'
      srch_ok := by
        dsimp only [vs']
        rw [← har_eq]
        exact Dense.arenaLargeSrchOk_markGarb (by rw [har_len]; exact hbd.arena_len_le)
          hw.arena href hw.srch_ok }
  exact ⟨hmpr, hbd', hlen', hw', hnd', hrefs, hgarb_cref, hdisj_full⟩

private theorem mg_tail_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivMarkGarbArrs vs)
    (hw : VivDeduceCoreOk F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (ni nr : BitVec 64) (fl' : List (BitVec 32))
    (hfl' : fl'.length = h.max_vars.toNat)
    (h' : FullHdr) (vs' : ArrVals)
    (hh' : h' = (h.set_num_irred ni).set_num_redundant nr)
    (hvs' : vs' = { vs with flags := fl' }) :
    VivMetaPres h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivMarkGarbArrs vs' ∧
    VivDeduceCoreOk F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
  subst hh' hvs'
  let h' := (h.set_num_irred ni).set_num_redundant nr
  let vs' := { vs with flags := fl' }
  have hmpr : VivMetaPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  have hbd' := mg_denseBounds_of_metaPres hbd hmpr hbd.trail_end_le hbd.propagated_le
  have hlen' : ArrLensOk h' vivMarkGarbArrs vs' := fun a ha => by
    cases a with
    | flags => exact hfl'
    | _ => exact hlen _ ha
  have hw' : VivDeduceCoreOk F0 F_cur h' vs' := by
    dsimp only [h', vs', FullHdr.set_num_irred, FullHdr.set_num_redundant]
    exact
      { ext_sound := hw.ext_sound
        inconsistent_sound := hw.inconsistent_sound
        arena := hw.arena
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt
        trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain
        vals_neg_iff := hw.vals_neg_iff
        trail_vals_true := hw.trail_vals_true
        vals_pos_on_trail := hw.vals_pos_on_trail
        vals_lvl_le := hw.vals_lvl_le
        dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited
        vals_level0_sound := hw.vals_level0_sound
        trail_pos_inv := hw.trail_pos_inv
        vals_level0_rsn_none := hw.vals_level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt
        frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt
        reason_inv := hw.reason_inv
        reason_lit_mem := hw.reason_lit_mem
        srch_ok := hw.srch_ok }
  exact ⟨hmpr, hbd', hlen', hw', hnd, rfl⟩

public theorem kissat_vivify_mark_garbage_wp (Γ : Env)
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec) :
    ∀ a m Q X, vivMarkGarbSpec a m Q X → Func.wp Γ kissat_vivify_mark_garbage_body a m Q X := by
  have hUnrArr := vivUnreasonArrSetSpec_of_spec vivMarkGarbArrs_nodup (by decide) hUnreason
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hbd0, hlen0, hw0, hnd0, href0, hm0, hQ⟩
  unfold Func.wp kissat_vivify_mark_garbage_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hUnrArr _ m0 _ X ?_)
      dsimp only [vivUnreasonArrSetSpec, vals, Arg.val]
      refine ⟨h0, vs0, R, hbd0.max_vars_lt, hbd0.cur_vars_le, hbd0.trail_end_le,
        hw0.cur_level_le, viv_arrLensOk_subset (by decide) hlen0,
        mg_deduce_toBacktrackTrailInv hw0 (by
          change h0.trail_end.toNat ≤ (vs0 .trail).length
          rw [hlen0 .trail (by decide)]
          exact Nat.le_trans hbd0.trail_end_le hbd0.cur_vars_le),
        mg_deduce_toLevel0RsnNone hw0, hm0, ?_⟩
      intro h1 vs1 m1 hmpr1 hlen1_u hna1 hcl_le1 _ hftr1 hun1 hbt1 hm1
      obtain ⟨hbd1, hlen1, hw1, hnd1, href1, hrefs1⟩ :=
        mg_unreason_lift hbd0 hlen0 hw0 hnd0 href0 hmpr1 hlen1_u hftr1 hun1 hbt1
      have har1_eq : vs1.arena = vs0.arena := hun1 .arena (by decide)
      have har1_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
      have hwf1 := hw1.arena.refs_wf cref.toNat href1
      have hmx1 := hbd1.max_vars_lt; have harc1 := hbd1.arena_cap_lt
      unfold dimacsBound at hmx1 harc1
      have hcr0_lt : cref.toNat < vs1.arena.length := by have := hbd1.arena_len_le; omega
      have hcr2_lt : cref.toNat + 2 < vs1.arena.length := by have := hbd1.arena_len_le; omega
      rw [mg_arrSet_carve] at hm1; simp only [sep_assoc] at hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hgarb_nz : (vs1.arena[cref.toNat]'hcr0_lt &&& 0x00080000#32) ≠ 0#32 := by
              assumption
            have hgarb1 : arenaClauseGarb vs1.arena cref.toNat = true := by
              unfold arenaClauseGarb arenaHdr
              rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some]
              exact bne_iff_ne.mpr hgarb_nz
            have hfd1 : VivFrameDecOk h0 vs0 → VivFrameDecOk h1 vs1 := fun hfd => by
              rcases hbt1 with ⟨rfl, rfl⟩ | ⟨hcl0, _⟩
              · exact hfd
              · exact viv_frameDecOk_of_curLevel_zero hcl0
            exact hQ h1 vs1 m1 hmpr1 hbd1 hlen1 hw1 hfd1 hnd1 hcl_le1 hrefs1 hgarb1
              (fun _ _ _ => by rw [har1_eq]; exact ⟨rfl, rfl, rfl⟩)
              (fun _ ha => hun1 _ fun hu => ha (by simp [vivMarkGarbArrs, hu]))
              (by rw [mg_arrSet_carve]; framecalc)
        · ftactic =>
            have hgarb0 : (vs1.arena[cref.toNat]'hcr0_lt &&& 0x00080000#32) = 0#32 := by
              assumption
            have hng1 : arenaClauseGarb vs1.arena cref.toNat = false := by
              unfold arenaClauseGarb arenaHdr
              rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some, hgarb0]; rfl
            let hdr := vs1.arena[cref.toNat]'hcr0_lt
            let sz := vs1.arena[cref.toNat + 2]'hcr2_lt
            let ag4 := h1.arena_garbage + 3#64 + BitVec.setWidth 64 sz
            obtain ⟨ar4, har4⟩ :
                ∃ ar4 : List (BitVec 32),
                  ar4 = vs1.arena.set cref.toNat (hdr ||| 0x00080000#32) := ⟨_, rfl⟩
            obtain ⟨h4, vs4, hh4, hvs4⟩ :
                ∃ (h4 : FullHdr) (vs4 : ArrVals), h4 = h1.set_arena_garbage ag4 ∧
                  vs4 = { vs1 with arena := ar4 } := ⟨_, _, rfl, rfl⟩
            obtain ⟨hmpr14, hbd4, hlen4, hw4, hnd4, hrefs14, hgarb4, hdisj4⟩ :=
              mg_mark_arena_lift hbd1 hlen1 hw1 hnd1 hna1 href1 hcr0_lt ag4
                ar4 h4 vs4 har4 hh4 hvs4
            have hmpr04 := hmpr1.trans hmpr14
            have har4_vs4 : vs4.arena = ar4 := by rw [hvs4]
            have hfl4_vs4 : vs4.flags = vs1.flags := by rw [hvs4]
            have har4_f : h4.arena = h1.arena := by rw [hh4]; rfl
            have hfl4_f : h4.flags = h1.flags := by rw [hh4]; rfl
            have hfl4_len : vs1.flags.length = h4.max_vars.toNat := by
              rw [← hfl4_vs4]; exact hlen4 .flags (by decide)
            have har4_len : ar4.length = h4.arena_cap.toNat := by
              rw [← har4_vs4]; exact hlen4 .arena (by decide)
            have hsz_eq : sz.toNat = arenaClauseSize vs1.arena cref.toNat := by
              unfold arenaClauseSize; dsimp only [sz]
              rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
            have hsz_bd1 : cref.toNat + 3 + sz.toNat ≤ vs1.arena.length := by
              have := hwf1.2.2.1; have := hbd1.arena_len_le
              rw [hsz_eq]; omega
            have hsz_bd4 : cref.toNat + 3 + sz.toNat ≤ ar4.length := by
              rw [har4, List.length_set]; exact hsz_bd1
            have hlit4 : ∀ k < sz.toNat, ∀ hk : cref.toNat + 3 + k < ar4.length,
                (ar4[cref.toNat + 3 + k]'hk).toNat < 2 * h4.cur_vars.toNat := by
              intro k hk_l hk_ar
              have hne : cref.toNat ≠ cref.toNat + 3 + k := by omega
              have har_eq : ar4[cref.toNat + 3 + k]'hk_ar =
                  vs1.arena[cref.toNat + 3 + k]'(by omega) := by
                simp only [har4]
                exact List.getElem_set_ne (l := vs1.arena)
                  (a := hdr ||| 0x00080000#32) hne _
              rw [har_eq]
              have hmem : (vs1.arena[cref.toNat + 3 + k]'(by omega)).toNat ∈
                  arenaClauseLits vs1.arena cref.toNat := by
                unfold arenaClauseLits
                refine List.mem_map.mpr ⟨_, ?_, rfl⟩
                have hl : k < (List.take (arenaClauseSize vs1.arena cref.toNat)
                    (vs1.arena.drop (cref.toNat + 3))).length := by
                  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
                  rwa [← hsz_eq]
                have hget := List.getElem_mem hl
                rw [List.getElem_take, List.getElem_drop] at hget
                exact hget
              rw [hmpr14.cur_vars]
              exact hw1.arena.lits_lt cref.toNat href1 hng1 _ hmem
            have hni_id : ∀ x : FullHdr, x.set_num_irred x.num_irred = x :=
              fun x => by cases x; rfl
            have hnr_id : ∀ x : FullHdr, x.set_num_redundant x.num_redundant = x :=
              fun x => by cases x; rfl
            have hnr_nir : ∀ (x : FullHdr) (n : BitVec 64),
                (x.set_num_irred n).num_redundant = x.num_redundant :=
              fun x _ => by cases x; rfl
            refine wp_join0 (fun m5 => ∃ (ni nr : BitVec 64) (fl' : List (BitVec 32)),
                fl'.length = h4.max_vars.toNat ∧
                (Eq (((h4.set_num_irred ni).set_num_redundant nr).At hp) ⋆
                  array (t := i32) h1.arena ar4 ⋆
                  array (t := i32) h1.flags fl' ⋆
                  ArrSet h1 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs1 ⋆ R) m5)
              ?_ ?_
            · rintro _ m5 ⟨ni, nr, fl', hfl', hm5⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  obtain ⟨h6, vs6, hh6, hvs6⟩ :
                      ∃ (h6 : FullHdr) (vs6 : ArrVals),
                        h6 = (h4.set_num_irred ni).set_num_redundant nr ∧
                        vs6 = { vs4 with flags := fl' } := ⟨_, _, rfl, rfl⟩
                  obtain ⟨hmpr46, hbd6, hlen6, hw6, hnd6, hrefs46⟩ :=
                    mg_tail_lift hbd4 hlen4 hw4 hnd4 ni nr fl' hfl' h6 vs6 hh6 hvs6
                  have hmpr06 := hmpr04.trans hmpr46
                  have hcl6 : h6.cur_level.toNat ≤ h0.cur_level.toNat := by
                    have hcl46 : h6.cur_level = h4.cur_level := by rw [hh6]; rfl
                    have hcl14 : h4.cur_level = h1.cur_level := by rw [hh4]; rfl
                    rw [hcl46, hcl14]; exact hcl_le1
                  have hrefs06 : arenaClauseRefs vs6.arena h6.arena_len.toNat =
                      arenaClauseRefs vs0.arena h0.arena_len.toNat :=
                    hrefs46.trans (hrefs14.trans hrefs1)
                  have har6 : h6.arena = h1.arena := by rw [hh6]; exact har4_f
                  have hfl6 : h6.flags = h1.flags := by rw [hh6]; exact hfl4_f
                  have hvsa6 : vs6.arena = ar4 := by rw [hvs6]; exact har4_vs4
                  have hvsfl6 : vs6.flags = fl' := by rw [hvs6]
                  have hrest16 :
                      ArrSet h6 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs6 =
                      ArrSet h1 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs1 := by
                    rw [hh6, hvs6, hh4, hvs4]; rfl
                  have hget6 : ∀ a, a ∉ vivMarkGarbArrs → vs6 a = vs1 a := fun a ha => by
                    rw [hvs6, hvs4]
                    cases a <;> first | exact absurd (by decide) ha | rfl
                  have hfd6 : VivFrameDecOk h0 vs0 → VivFrameDecOk h6 vs6 := fun hfd => by
                    have hfd1 : VivFrameDecOk h1 vs1 := by
                      rcases hbt1 with ⟨rfl, rfl⟩ | ⟨hcl0, _⟩
                      · exact hfd
                      · exact viv_frameDecOk_of_curLevel_zero hcl0
                    exact viv_frameDecOk_congr hfd1
                      (by rw [hh6, hh4]; exact Nat.le_refl _)
                      (by rw [hh6, hh4]; rfl) (by rw [hvs6, hvs4])
                      (by rw [hvs6, hvs4]) (by rw [hvs6, hvs4]) (by rw [hvs6, hvs4])
                  exact hQ h6 vs6 m5 hmpr06 hbd6 hlen6 hw6 hfd6 hnd6 hcl6 hrefs06
                    (by rw [hvsa6, ← har4_vs4]; exact hgarb4)
                    (fun r hr hne => by
                      have hr1 : r ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat := by
                        rw [hrefs1]; exact hr
                      have hd := hdisj4 r hr1 hne
                      rw [hvsa6, ← har4_vs4, ← har1_eq]; exact hd)
                    (fun a ha => (hget6 a ha).trans
                      (hun1 a fun hu => ha (by simp [vivMarkGarbArrs, hu])))
                    (by
                      rw [mg_arrSet_carve, har6, hfl6, hvsa6, hvsfl6, hrest16, hh6]
                      framecalc)
            · intro _ hJ5
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join0 (fun mr => ∃ nr : BitVec 64,
                        (Eq ((h4.set_num_redundant nr).At hp) ⋆
                          array (t := i32) h1.arena ar4 ⋆
                          array (t := i32) h1.flags vs1.flags ⋆
                          ArrSet h1 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                            vs1 ⋆ R) mr) ?_ ?_
                    · rintro _ mr ⟨nr, hmr⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨h4.num_irred, nr, vs1.flags, hfl4_len, ?_⟩
                          rw [hni_id]; exact hmr
                    · intro _ hJr
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hnr14 : h4.num_redundant = h1.num_redundant := by
                              rw [hh4]; rfl
                            refine ⟨h4.num_redundant - 1#64, ?_⟩
                            rw [hnr14, hh4, har4]; framecalc
                        · ftactic =>
                            refine ⟨h4.num_redundant, ?_⟩
                            rw [hnr_id, hh4, har4]; framecalc
                · ftactic =>
                    refine wp_join0 (fun mj => ∃ ni : BitVec 64,
                        (Eq ((h4.set_num_irred ni).At hp) ⋆
                          array (t := i32) h1.arena ar4 ⋆
                          array (t := i32) h1.flags vs1.flags ⋆
                          ArrSet h1 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                            vs1 ⋆ R) mj) ?_ ?_
                    · rintro _ mj ⟨ni, hmj⟩
                      rw [← hfl4_f] at hmj
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_while_state1 (t := i32)
                            (α := BitVec 32 × List (BitVec 32))
                            (fun s => s.1) (fun s => sz.toNat - s.1.toNat)
                            (fun s ms => s.1.toNat ≤ sz.toNat ∧
                              s.2.length = h4.max_vars.toNat ∧
                              (Eq ((h4.set_num_irred ni).At hp) ⋆
                                array (t := i32) h1.arena ar4 ⋆
                                array (t := i32) h4.flags s.2 ⋆
                                ArrSet h1 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                                  vs1 ⋆ R) ms)
                            ?_ ?_
                          · intro Jk hJk
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hJk (0#32, vs1.flags) mj
                                  ⟨Nat.zero_le _, hfl4_len, hmj⟩
                          · intro Jk ⟨kg, fl_g⟩ ms ⟨hkg_le, hfl_g, hms⟩ hih
                            dsimp only at hkg_le hfl_g hms
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk_lt : kg.toNat < sz.toNat := by assumption
                                  have hidx_lt :
                                      cref.toNat + 3 + kg.toNat < ar4.length := by omega
                                  have hmx4 := hbd4.max_vars_lt
                                  have hcv4 := hbd4.cur_vars_le
                                  have harc4 := hbd4.arena_cap_lt
                                  unfold dimacsBound at hmx4 harc4
                                  have hidx_ca :
                                      cref.toNat + kg.toNat + 3 < ar4.length := by omega
                                  have hlit_ca :
                                      (ar4[cref.toNat + kg.toNat + 3]'hidx_ca).toNat <
                                      2 * h4.cur_vars.toNat := by
                                    simpa only [Nat.add_right_comm] using
                                      hlit4 kg.toNat hk_lt (by omega)
                                  have hflg_lt :
                                      (ar4[cref.toNat + kg.toNat + 3]'hidx_ca >>>
                                        (1 : BitVec 32)).toNat < fl_g.length := by
                                    rw [hfl_g]
                                    have :
                                        (ar4[cref.toNat + kg.toNat + 3]'hidx_ca).toNat <
                                        2 * h4.max_vars.toNat := by omega
                                    grind (instances := 0)
                                  have hk1_nat : (kg + 1#32).toNat = kg.toNat + 1 := by
                                    have : kg.toNat + 1 < 2 ^ 32 := by omega
                                    grind (instances := 0)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      let w_idx :=
                                        (ar4[cref.toNat + kg.toNat + 3]'hidx_ca >>> 1#32).toNat
                                      let fl_n :=
                                        fl_g.set w_idx (fl_g[w_idx]'hflg_lt ||| 16#32)
                                      exact hih (kg + 1#32, fl_n) _
                                        (by dsimp only; rw [hk1_nat]; omega)
                                        ⟨by dsimp only; rw [hk1_nat]; omega,
                                          by simp [fl_n, hfl_g], by framecalc⟩
                              · ftactic =>
                                  rw [hfl4_f] at hms
                                  refine ⟨ni, h4.num_redundant, fl_g, hfl_g, ?_⟩
                                  rw [← hnr_nir h4 ni, hnr_id]; exact hms
                    · intro _ hJni
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hni14 : h4.num_irred = h1.num_irred := by rw [hh4]; rfl
                            refine ⟨h4.num_irred - 1#64, ?_⟩
                            rw [hni14, hh4, har4]; framecalc
                        · ftactic =>
                            refine ⟨h4.num_irred, ?_⟩
                            rw [hni_id, hh4, har4]; framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
