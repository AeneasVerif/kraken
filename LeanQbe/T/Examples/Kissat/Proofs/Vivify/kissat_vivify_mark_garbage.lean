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
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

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
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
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
    CoreWitnessInv F0 F_cur h1 vs1 ∧ ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧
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
    have hw1 := coreWitnessInv_of_backtrack hw0 hte0_len h0_lt hmpr1.cur_vars hmpr1.arena_len
      hmpr1.wlen hmpr1.dense_mode hmpr1.inconsistent hcl1 har1
      (hun1 .watch_vec (by decide)) (hun1 .watch_stk (by decide)) hftr1 hpost1
    exact ⟨hbd1, hlen1, hw1, hnd1, href1, hrefs1⟩

private theorem mg_unwatch_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : Nat}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivMarkGarbArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hna : NonActiveReason h vs cref)
    {wu' : BitVec 64} {wvec' wstk' : List (BitVec 32)}
    (hwv' : wvec'.length = 4 * h.max_vars.toNat) (hws' : wstk'.length = h.wcap.toNat)
    (hmode : ∀ (F_c : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_c h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar vs.watch_vec
        vs.watch_stk →
      ModeWatchesInv F_c h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk')
    (h' : FullHdr) (vs' : ArrVals)
    (hh' : h' = h.set_wusable wu')
    (hvs' : vs' = { vs with watch_vec := wvec', watch_stk := wstk' }) :
    VivMetaPres h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivMarkGarbArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ NonActiveReason h' vs' cref := by
  subst hh' hvs'
  let h' := h.set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hmpr : VivMetaPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  have hbd' := mg_denseBounds_of_metaPres hbd hmpr hbd.trail_end_le hbd.propagated_le
  have hlen' : ArrLensOk h' vivMarkGarbArrs vs' := fun a ha => by
    cases a with
    | watch_vec => exact hwv'
    | watch_stk => exact hws'
    | _ => exact hlen _ ha
  have hwt0 := hmode F_cur h.arena_len.toNat vs.arena hw.watches
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    dsimp only [h', vs', FullHdr.set_wusable]
    exact
      { ext_sound := hw.ext_sound
        inconsistent_sound := hw.inconsistent_sound
        arena := hw.arena
        watches := hwt0
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt
        trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain
        vals_true_iff := hw.vals_true_iff
        vals_false_iff := hw.vals_false_iff
        lvl_le := hw.lvl_le
        dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited
        level0_sound := hw.level0_sound
        trail_pos_inv := hw.trail_pos_inv
        level0_rsn_none := hw.level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt
        frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt
        reason_inv := hw.reason_inv
        reason_lit_mem := hw.reason_lit_mem
        srch_ok := hw.srch_ok }
  exact ⟨hmpr, hbd', hlen', hw', hna⟩

private theorem mg_mark_arena_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivMarkGarbArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hna : NonActiveReason h vs cref.toNat)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr0_lt : cref.toNat < vs.arena.length) (ag' : BitVec 64)
    (ar' : List (BitVec 32)) (h' : FullHdr) (vs' : ArrVals)
    (har' : ar' = vs.arena.set cref.toNat ((vs.arena[cref.toNat]'hcr0_lt) ||| 0x00080000#32))
    (hh' : h' = h.set_arena_garbage ag') (hvs' : vs' = { vs with arena := ar' }) :
    VivMetaPres h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivMarkGarbArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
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
  have hmpr : VivMetaPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  have hbd' := mg_denseBounds_of_metaPres hbd hmpr hbd.trail_end_le hbd.propagated_le
  have hlen' : ArrLensOk h' vivMarkGarbArrs vs' := fun a ha => by
    cases a with
    | arena =>
      change ar'.length = expectedArrLen h' .arena
      simp only [ar', List.length_set]
      exact hlen .arena (by decide)
    | _ => exact hlen _ ha
  have hwt' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simpa only [h', vs', FullHdr.set_arena_garbage] using
      modeWatchesInv_with_refs hw.watches (fun r hr => hrefs ▸ hr)
  have hrs_inv' : ∀ idx < h'.trail_end.toNat,
      let p := (vs'.trail[idx]?.getD 0#32).toNat
      let rsn := vs'.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
        if (rsn &&& 0x80000000#32) ≠ 0#32 then
          let ot := (rsn &&& 0x7FFFFFFF#32).toNat
          ot < 2 * h'.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
          ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs'.level[ot / 2]?.getD 0#32).toNat ≤ (vs'.level[p / 2]?.getD 0#32).toNat
        else
          rsn.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
          arenaClauseGarb vs'.arena rsn.toNat = false ∧
          ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
            q = p ∨ ∃ k < idx, (vs'.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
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
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := ha'
      watches := hwt'
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_true_iff := hw.vals_true_iff
      vals_false_iff := hw.vals_false_iff
      lvl_le := hw.lvl_le
      dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited
      level0_sound := hw.level0_sound
      trail_pos_inv := hw.trail_pos_inv
      level0_rsn_none := hw.level0_rsn_none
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
  exact ⟨hmpr, hbd', hlen', hw', hnd', hrefs⟩

private theorem mg_tail_lift {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hbd : DenseHdrBounds h) (hlen : ArrLensOk h vivMarkGarbArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (ni nr vc : BitVec 64) (fl' : List (BitVec 32))
    (hfl' : fl'.length = h.max_vars.toNat)
    (h' : FullHdr) (vs' : ArrVals)
    (hh' : h' = ((h.set_num_irred ni).set_num_redundant nr).set_viv_cnt vc)
    (hvs' : vs' = { vs with flags := fl' }) :
    VivMetaPres h h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' vivMarkGarbArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat := by
  subst hh' hvs'
  let h' := ((h.set_num_irred ni).set_num_redundant nr).set_viv_cnt vc
  let vs' := { vs with flags := fl' }
  have hmpr : VivMetaPres h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  have hbd' := mg_denseBounds_of_metaPres hbd hmpr hbd.trail_end_le hbd.propagated_le
  have hlen' : ArrLensOk h' vivMarkGarbArrs vs' := fun a ha => by
    cases a with
    | flags => exact hfl'
    | _ => exact hlen _ ha
  have hw' : CoreWitnessInv F0 F_cur h' vs' := by
    dsimp only [h', vs', FullHdr.set_num_irred, FullHdr.set_num_redundant, FullHdr.set_viv_cnt]
    exact
      { ext_sound := hw.ext_sound
        inconsistent_sound := hw.inconsistent_sound
        arena := hw.arena
        watches := hw.watches
        cur_level_le := hw.cur_level_le
        trail_lits_lt := hw.trail_lits_lt
        trail_vars_nodup := hw.trail_vars_nodup
        vals_domain := hw.vals_domain
        vals_true_iff := hw.vals_true_iff
        vals_false_iff := hw.vals_false_iff
        lvl_le := hw.lvl_le
        dec_earliest := hw.dec_earliest
        levels_inhabited := hw.levels_inhabited
        level0_sound := hw.level0_sound
        trail_pos_inv := hw.trail_pos_inv
        level0_rsn_none := hw.level0_rsn_none
        frame_trail_lt := hw.frame_trail_lt
        frame_trail_mono := hw.frame_trail_mono
        frame_trail_before_lt := hw.frame_trail_before_lt
        reason_inv := hw.reason_inv
        reason_lit_mem := hw.reason_lit_mem
        srch_ok := hw.srch_ok }
  exact ⟨hmpr, hbd', hlen', hw', hnd, rfl⟩

private theorem mg_denseWatchLargeOk {F_cur : List (List Nat)} {h1 h6 : FullHdr}
    {vs1 vs6 : ArrVals} {cref : BitVec 32}
    (hwat1 : DenseWatchLargeOk h1 vs1)
    (ha1 : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat vs1.arena)
    (hal_le1 : h1.arena_len.toNat ≤ vs1.arena.length)
    (hdm6 : h6.dense_mode = h1.dense_mode) (hcv6 : h6.cur_vars = h1.cur_vars)
    (hal6 : h6.arena_len = h1.arena_len) (hoom6 : h6.oom = h1.oom)
    (hsub : h1.dense_mode = 0#64 → ∀ l < 2 * h1.cur_vars.toNat,
      (arenaWatchLargePairs vs6.watch_stk (watchOff vs6.watch_vec l)
        (watchSize vs6.watch_vec l)).Sublist
        (arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec l)
          (watchSize vs1.watch_vec l)))
    (href : cref.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat)
    (hcr0_lt : cref.toNat < vs1.arena.length)
    (har6 : vs6.arena = vs1.arena.set cref.toNat
      ((vs1.arena[cref.toNat]'hcr0_lt) ||| 0x00080000#32)) :
    DenseWatchLargeOk h6 vs6 := by
  intro hdm l hl
  have hdm1 : h1.dense_mode = 0#64 := hdm6 ▸ hdm
  have hl1 : l < 2 * h1.cur_vars.toNat := hcv6 ▸ hl
  have hw1 := hwat1 hdm1 l hl1
  have hsub_l := hsub hdm1 l hl1
  have hmg := arenaClausesInv_markGarb hal_le1 ha1 href
  have hhdr_eq : arenaHdr vs1.arena cref.toNat = vs1.arena[cref.toNat]'hcr0_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some]
  rw [hhdr_eq, ← har6] at hmg
  have hrefs := hmg.1
  have hdisj := hmg.2.2.2.2
  refine ⟨(hsub_l.map _).nodup hw1.1, fun pr hmem => ?_⟩
  have h0 := hw1.2 pr (hsub_l.mem hmem)
  refine ⟨hcv6 ▸ h0.1, by rw [hal6, hrefs]; exact h0.2.1, fun hoom hng => ?_⟩
  have hne : pr.2.toNat ≠ cref.toNat := by
    intro heq
    have hg : ((vs6.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
      rw [heq, har6, List.getElem?_set_self hcr0_lt, Option.getD_some]
      have hbits := (Dense.bv32_or_garb_bits (vs1.arena[cref.toNat]'hcr0_lt)).1
      simp [hbits]
    rw [hg] at hng; contradiction
  have hd := hdisj pr.2.toNat h0.2.1 hne
  have hng1 : ((vs1.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    have hg := hd.2
    unfold arenaClauseGarb arenaHdr at hg
    simpa [hg] using hng
  have hwf := ha1.refs_wf pr.2.toNat h0.2.1
  have h0_32 := h0.2.2 (hoom6 ▸ hoom) hng1
  have hidx_eq : ∀ k < 3, vs6.arena[pr.2.toNat + 3 + k]? = vs1.arena[pr.2.toNat + 3 + k]? := by
    intro k hk
    have hne_c : pr.2.toNat + 3 + k ≠ cref.toNat := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Dense.arenaScanRefs_disjoint h0.2.1 href hlt
        have := (Dense.arenaNextOff_bounds (ar := vs1.arena) hwf.1).1
        have := hwf.2.2.1; omega
      · have := Dense.arenaScanRefs_disjoint href h0.2.1 hgt
        have := (Dense.arenaNextOff_bounds (ar := vs1.arena)
          (ha1.refs_wf cref.toNat href).1).1; omega
    rw [har6, List.getElem?_set_ne hne_c.symm]
  have he3 := hidx_eq 0 (by omega)
  have he4 := hidx_eq 1 (by omega)
  simp only [Nat.add_zero] at he3
  simp only [show pr.2.toNat + 3 + 1 = pr.2.toNat + 4 by omega] at he4
  simpa only [he3, he4] using h0_32

public theorem kissat_vivify_mark_garbage_wp (Γ : Env)
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec) :
    ∀ a m Q X, vivMarkGarbSpec a m Q X → Func.wp Γ kissat_vivify_mark_garbage_body a m Q X := by
  have hUnrArr := vivUnreasonArrSetSpec_of_spec vivMarkGarbArrs_nodup (by decide) hUnreason
  have hUnwArr := unwatchLargeArrSetSpec_of_spec vivMarkGarbArrs_nodup (by decide) hUnwatch
  rintro ⟨hp, cref, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h0, vs0, R, hbd0, hlen0, hw0, hnd0, href0, hm0, hQ⟩
  unfold Func.wp kissat_vivify_mark_garbage_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hUnrArr _ m0 _ X ?_)
      dsimp only [vivUnreasonArrSetSpec, vals, Arg.val]
      refine ⟨h0, vs0, R, hbd0.max_vars_lt, hbd0.cur_vars_le, hbd0.trail_end_le,
        hw0.cur_level_le, viv_arrLensOk_subset (by decide) hlen0,
        coreWitnessInv_toBacktrackTrailInv hw0 (by
          change h0.trail_end.toNat ≤ (vs0 .trail).length
          rw [hlen0 .trail (by decide)]
          exact Nat.le_trans hbd0.trail_end_le hbd0.cur_vars_le),
        coreWitnessInv_toLevel0RsnNone hw0, hm0, ?_⟩
      intro h1 vs1 m1 hmpr1 hlen1_u hna1 hcl_le1 _ hftr1 hun1 hbt1 hm1
      obtain ⟨hbd1, hlen1, hw1, hnd1, href1, hrefs1⟩ :=
        mg_unreason_lift hbd0 hlen0 hw0 hnd0 href0 hmpr1 hlen1_u hftr1 hun1 hbt1
      have har1_len : vs1.arena.length = h1.arena_cap.toNat := hlen1 .arena (by decide)
      have hwf1 := hw1.arena.refs_wf cref.toNat href1
      have hmx1 := hbd1.max_vars_lt; have harc1 := hbd1.arena_cap_lt
      unfold dimacsBound at hmx1 harc1
      have hcr0_lt : cref.toNat < vs1.arena.length := by have := hbd1.arena_len_le; omega
      have hcr2_lt : cref.toNat + 2 < vs1.arena.length := by have := hbd1.arena_len_le; omega
      have hcr3_lt : cref.toNat + 3 < vs1.arena.length := by have := hbd1.arena_len_le; omega
      have hcr4_lt : cref.toNat + 4 < vs1.arena.length := by have := hbd1.arena_len_le; omega
      rw [mg_arrSet_carve] at hm1; simp only [sep_assoc] at hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ h1 vs1 m1 hmpr1 hbd1 hlen1 hw1 hnd1 hcl_le1 hrefs1
              (fun hwat0 => Dense.denseWatchLargeOk_congr hwat0 hmpr1.dense_mode hmpr1.cur_vars
                hmpr1.arena_len hmpr1.oom (hun1 .arena (by decide)) (hun1 .watch_vec (by decide))
                (hun1 .watch_stk (by decide)))
              (fun _ ha => hun1 _ fun hu => ha (by simp [vivMarkGarbArrs, hu]))
              (by rw [mg_arrSet_carve]; framecalc)
        · ftactic =>
            have hgarb0 : (vs1.arena[cref.toNat]'hcr0_lt &&& 0x00080000#32) = 0#32 := by
              assumption
            have hng1 : arenaClauseGarb vs1.arena cref.toNat = false := by
              unfold arenaClauseGarb arenaHdr
              rw [List.getElem?_eq_getElem hcr0_lt, Option.getD_some, hgarb0]; rfl
            refine wp_call_of_spec _ _ (hUnwArr _ m1 _ X ?_)
            dsimp only [unwatchLargeArrSetSpec, vals, Arg.val]
            refine ⟨h1, vs1, R, hbd1.max_vars_lt, hbd1.wcap_lt, hbd1.cur_vars_le, hbd1.wlen_le,
              hlen1, modeWatchesInv_layout hw1.watches, (by rw [mg_arrSet_carve]; framecalc), ?_⟩
            intro wu2 wvec2 wstk2 m2 hwv2 hws2 _ hmode2 hsub2 _ hm2
            obtain ⟨h2, vs2, hh2, hvs2⟩ :
                ∃ (h2 : FullHdr) (vs2 : ArrVals), h2 = h1.set_wusable wu2 ∧
                  vs2 = { vs1 with watch_vec := wvec2, watch_stk := wstk2 } := ⟨_, _, rfl, rfl⟩
            obtain ⟨hmpr12, hbd2, hlen2, hw2, hna2⟩ :=
              mg_unwatch_lift hbd1 hlen1 hw1 hna1 hwv2 hws2 hmode2 h2 vs2 hh2 hvs2
            have hmpr02 := hmpr1.trans hmpr12
            have har2 : h2.arena = h1.arena := by rw [hh2]; rfl
            have hfl2 : h2.flags = h1.flags := by rw [hh2]; rfl
            have hvsa2 : vs2.arena = vs1.arena := by rw [hvs2]
            have hvsfl2 : vs2.flags = vs1.flags := by rw [hvs2]
            rw [← hh2, ← hvs2, mg_arrSet_carve] at hm2; simp only [sep_assoc] at hm2
            rw [har2, hfl2, hvsa2, hvsfl2] at hm2
            have hcr4_lt2 : cref.toNat + 4 < vs2.arena.length := hvsa2 ▸ hcr4_lt
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ (hUnwArr _ m2 _ X ?_)
                dsimp only [unwatchLargeArrSetSpec, vals, Arg.val]
                refine ⟨h2, vs2, R, hbd2.max_vars_lt, hbd2.wcap_lt, hbd2.cur_vars_le,
                  hbd2.wlen_le, hlen2, modeWatchesInv_layout hw2.watches,
                  (by rw [mg_arrSet_carve, har2, hfl2, hvsa2, hvsfl2]; framecalc), ?_⟩
                intro wu3 wvec3 wstk3 m3 hwv3 hws3 _ hmode3 hsub3 _ hm3
                obtain ⟨h3, vs3, hh3, hvs3⟩ :
                    ∃ (h3 : FullHdr) (vs3 : ArrVals), h3 = h2.set_wusable wu3 ∧
                      vs3 = { vs2 with watch_vec := wvec3, watch_stk := wstk3 } :=
                  ⟨_, _, rfl, rfl⟩
                obtain ⟨hmpr23, hbd3, hlen3, hw3, hna3⟩ :=
                  mg_unwatch_lift hbd2 hlen2 hw2 hna2 hwv3 hws3 hmode3 h3 vs3 hh3 hvs3
                have hmpr03 := hmpr02.trans hmpr23
                have har3 : h3.arena = h1.arena := by rw [hh3]; exact har2
                have hfl3 : h3.flags = h1.flags := by rw [hh3]; exact hfl2
                have hvsa3 : vs3.arena = vs1.arena := by rw [hvs3]; exact hvsa2
                have hvsfl3 : vs3.flags = vs1.flags := by rw [hvs3]; exact hvsfl2
                have hcr0_lt3 : cref.toNat < vs3.arena.length := hvsa3 ▸ hcr0_lt
                have href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat := by
                  rw [hvsa3, hmpr23.arena_len, hmpr12.arena_len]; exact href1
                rw [← hh3, ← hvs3, mg_arrSet_carve] at hm3; simp only [sep_assoc] at hm3
                rw [har3, hfl3, hvsa3, hvsfl3] at hm3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let hdr := vs1.arena[cref.toNat]'hcr0_lt
                    let sz := vs1.arena[cref.toNat + 2]'hcr2_lt
                    let ag4 := h3.arena_garbage + 3#64 + BitVec.setWidth 64 sz
                    obtain ⟨ar4, har4⟩ :
                        ∃ ar4 : List (BitVec 32),
                          ar4 = vs1.arena.set cref.toNat (hdr ||| 0x00080000#32) := ⟨_, rfl⟩
                    obtain ⟨h4, vs4, hh4, hvs4⟩ :
                        ∃ (h4 : FullHdr) (vs4 : ArrVals), h4 = h3.set_arena_garbage ag4 ∧
                          vs4 = { vs3 with arena := ar4 } := ⟨_, _, rfl, rfl⟩
                    have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
                      rw [hvsa3, hmpr23.arena_len, hmpr12.arena_len]; exact hnd1
                    obtain ⟨hmpr34, hbd4, hlen4, hw4, hnd4, hrefs34⟩ :=
                      mg_mark_arena_lift hbd3 hlen3 hw3 hnd3 hna3 href3 hcr0_lt3 ag4
                        ar4 h4 vs4 (by revert hcr0_lt3; rw [har4, hvsa3]; intro; rfl) hh4 hvs4
                    have hmpr04 := hmpr03.trans hmpr34
                    have har4_vs4 : vs4.arena = ar4 := by rw [hvs4]
                    have hfl4_vs4 : vs4.flags = vs1.flags := by rw [hvs4]; exact hvsfl3
                    have har4_f : h4.arena = h1.arena := by rw [hh4]; exact har3
                    have hfl4_f : h4.flags = h1.flags := by rw [hh4]; exact hfl3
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
                      rw [hmpr34.cur_vars, hmpr23.cur_vars, hmpr12.cur_vars]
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
                          ArrSet h3 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs3 ⋆ R) m5)
                      ?_ ?_
                    · rintro _ m5 ⟨ni, nr, fl', hfl', hm5⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          obtain ⟨h6, vs6, hh6, hvs6⟩ :
                              ∃ (h6 : FullHdr) (vs6 : ArrVals),
                                h6 = ((h4.set_num_irred ni).set_num_redundant nr).set_viv_cnt
                                  (h4.viv_cnt + 1#64) ∧
                                vs6 = { vs4 with flags := fl' } := ⟨_, _, rfl, rfl⟩
                          obtain ⟨hmpr46, hbd6, hlen6, hw6, hnd6, hrefs46⟩ :=
                            mg_tail_lift hbd4 hlen4 hw4 hnd4 ni nr (h4.viv_cnt + 1#64)
                              fl' hfl' h6 vs6 hh6 hvs6
                          have hmpr06 := hmpr04.trans hmpr46
                          have hcl6 : h6.cur_level.toNat ≤ h0.cur_level.toNat := by
                            have hcl46 : h6.cur_level = h4.cur_level := by rw [hh6]; rfl
                            have hcl34 : h4.cur_level = h3.cur_level := by rw [hh4]; rfl
                            have hcl23 : h3.cur_level = h2.cur_level := by rw [hh3]; rfl
                            have hcl12 : h2.cur_level = h1.cur_level := by rw [hh2]; rfl
                            rw [hcl46, hcl34, hcl23, hcl12]; exact hcl_le1
                          have hrefs13 : arenaClauseRefs vs3.arena h3.arena_len.toNat =
                              arenaClauseRefs vs1.arena h1.arena_len.toNat := by
                            rw [hvsa3, hmpr23.arena_len, hmpr12.arena_len]
                          have hrefs06 : arenaClauseRefs vs6.arena h6.arena_len.toNat =
                              arenaClauseRefs vs0.arena h0.arena_len.toNat :=
                            hrefs46.trans (hrefs34.trans (hrefs13.trans hrefs1))
                          have har6 : h6.arena = h1.arena := by rw [hh6]; exact har4_f
                          have hfl6 : h6.flags = h1.flags := by rw [hh6]; exact hfl4_f
                          have hvsa6 : vs6.arena = ar4 := by rw [hvs6]; exact har4_vs4
                          have hvsfl6 : vs6.flags = fl' := by rw [hvs6]
                          have hrest36 :
                              ArrSet h6 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs6 =
                              ArrSet h3 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags])) vs3 := by
                            rw [hh6, hvs6, hh4, hvs4]; rfl
                          have hget6 : ∀ a, a ∉ vivMarkGarbArrs → vs6 a = vs1 a := fun a ha => by
                            rw [hvs6, hvs4, hvs3, hvs2]
                            cases a <;> first | exact absurd (by decide) ha | rfl
                          exact hQ h6 vs6 _ hmpr06 hbd6 hlen6 hw6 hnd6 hcl6 hrefs06
                            (fun hwat0 => by
                              have hwat1 := Dense.denseWatchLargeOk_congr hwat0 hmpr1.dense_mode
                                hmpr1.cur_vars hmpr1.arena_len hmpr1.oom
                                (hun1 .arena (by decide)) (hun1 .watch_vec (by decide))
                                (hun1 .watch_stk (by decide))
                              refine mg_denseWatchLargeOk hwat1 hw1.arena
                                (by rw [har1_len]; exact hbd1.arena_len_le)
                                (hmpr46.dense_mode.trans (hmpr34.dense_mode.trans
                                  (hmpr23.dense_mode.trans hmpr12.dense_mode)))
                                (hmpr46.cur_vars.trans (hmpr34.cur_vars.trans
                                  (hmpr23.cur_vars.trans hmpr12.cur_vars)))
                                (hmpr46.arena_len.trans (hmpr34.arena_len.trans
                                  (hmpr23.arena_len.trans hmpr12.arena_len)))
                                (hmpr46.oom.trans (hmpr34.oom.trans
                                  (hmpr23.oom.trans hmpr12.oom)))
                                (fun hdm1 l hl => by
                                  have hdm2 : h2.dense_mode = 0#64 := hmpr12.dense_mode.trans hdm1
                                  have hw1_w : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat
                                      h1.wlen.toNat vs1.arena vs1.watch_vec vs1.watch_stk := by
                                    simpa only [ModeWatchesInv, hdm1, ↓reduceIte] using hw1.watches
                                  have hw2_w : WatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat
                                      h2.wlen.toNat vs2.arena vs2.watch_vec vs2.watch_stk := by
                                    simpa only [ModeWatchesInv, hdm2, ↓reduceIte] using hw2.watches
                                  have harc2 := hbd2.arena_cap_lt; unfold dimacsBound at harc2
                                  have hsub_a := hsub2 hdm1 F_cur h1.arena_len.toNat vs1.arena
                                    (by have := hbd1.arena_len_le; omega) hw1_w l hl
                                  have hsub_b := hsub3 hdm2 F_cur h2.arena_len.toNat vs2.arena
                                    (by have := hbd2.arena_len_le; omega) hw2_w l
                                    (hmpr12.cur_vars ▸ hl)
                                  have hsub_b' :
                                      (arenaWatchLargePairs wstk3 (watchOff wvec3 l)
                                        (watchSize wvec3 l)).Sublist
                                        (arenaWatchLargePairs wstk2 (watchOff wvec2 l)
                                          (watchSize wvec2 l)) := by
                                    simpa only [hvs2] using hsub_b
                                  simpa only [hvs6, hvs4, hvs3] using hsub_b'.trans hsub_a)
                                href1 hcr0_lt (hvsa6.trans har4))
                            (fun a ha => (hget6 a ha).trans
                              (hun1 a fun hu => ha (by simp [vivMarkGarbArrs, hu])))
                            (by
                              rw [mg_arrSet_carve, har6, hfl6, hvsa6, hvsfl6, hrest36, hh6]
                              framecalc)
                    · intro _ hJ5
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_join0 (fun mr => ∃ nr : BitVec 64,
                                (Eq ((h4.set_num_redundant nr).At hp) ⋆
                                  array (t := i32) h1.arena ar4 ⋆
                                  array (t := i32) h1.flags vs1.flags ⋆
                                  ArrSet h3 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                                    vs3 ⋆ R) mr) ?_ ?_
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
                                    have hnr34 : h4.num_redundant = h3.num_redundant := by
                                      rw [hh4]; rfl
                                    refine ⟨h4.num_redundant - 1#64, ?_⟩
                                    rw [hnr34, hh4, har4]; framecalc
                                · ftactic =>
                                    refine ⟨h4.num_redundant, ?_⟩
                                    rw [hnr_id, hh4, har4]; framecalc
                        · ftactic =>
                            refine wp_join0 (fun mj => ∃ ni : BitVec 64,
                                (Eq ((h4.set_num_irred ni).At hp) ⋆
                                  array (t := i32) h1.arena ar4 ⋆
                                  array (t := i32) h1.flags vs1.flags ⋆
                                  ArrSet h3 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                                    vs3 ⋆ R) mj) ?_ ?_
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
                                        ArrSet h3 (vivMarkGarbArrs.filter (· ∉ [.arena, .flags]))
                                          vs3 ⋆ R) ms)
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
                                          refine wp_join_state1 (t := i32) (α := BitVec 32) id
                                            (fun _ mk' => mk' = ms) ?_ ?_
                                          · intro Jf fbit mk' hmk'
                                            subst hmk'
                                            rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                let w_idx :=
                                                  (ar4[cref.toNat + kg.toNat + 3]'hidx_ca >>>
                                                    1#32).toNat
                                                let fl_n :=
                                                  fl_g.set w_idx
                                                    (fl_g[w_idx]'hflg_lt ||| 16#32 ||| id fbit)
                                                exact hih (kg + 1#32, fl_n) _
                                                  (by dsimp only; rw [hk1_nat]; omega)
                                                  ⟨by dsimp only; rw [hk1_nat]; omega,
                                                    by simp [fl_n, hfl_g], by framecalc⟩
                                          · intro Jf hJf
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact rfl
                                              · ftactic => exact rfl
                                      · ftactic =>
                                          rw [hfl4_f] at hms
                                          refine ⟨ni, h4.num_redundant, fl_g, hfl_g, ?_⟩
                                          rw [← hnr_nir h4 ni, hnr_id]; exact hms
                            · intro _ hJni
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hni34 : h4.num_irred = h3.num_irred := by rw [hh4]; rfl
                                    refine ⟨h4.num_irred - 1#64, ?_⟩
                                    rw [hni34, hh4, har4]; framecalc
                                · ftactic =>
                                    refine ⟨h4.num_irred, ?_⟩
                                    rw [hni_id, hh4, har4]; framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
