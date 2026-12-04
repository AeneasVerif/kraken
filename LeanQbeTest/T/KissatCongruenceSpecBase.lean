/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
public import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Helpers for `KissatCongruenceSpecTest` (`KissatCongruenceSpecBase`)

Pure arena, witness, header, array-overlay, and Congruence invariant bridge lemmas shared by
`LeanQbeTest.T.KissatCongruenceSpecTest`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.KissatCongruenceSpecTest

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 2. Pure Arena, Witness & Congruence Invariant Bridges -/

theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
    Spec.Arena.arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold Spec.Arena.arenaNextOff fullArenaNextOff
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · exact arenaSkipShrk_eq_legacy ar alen _ _
      · rfl

theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧ h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧ h.red_cap.toNat = c.red_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧ h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧ h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧ h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hr := c.hred; have hs := c.hscr; unfold dimacsBound at hm ha hw hr hs
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

theorem watchHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le }

theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : DenseHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }

theorem congCapBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : CongCapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact { scratch_cap_lt := hsc ▸ c.hscr, red_cap_lt := hrc ▸ c.hred }

theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (as : List ArrayFieldTag) : ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle : c.minDepth ≤ 1000 := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hdc : (toFullHdr c s).delayed_cap.toNat = c.delayed_cap := by
    have := c.hdel; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hec : (toFullHdr c s).extend_cap.toNat = c.extend_cap := by
    have := c.hext; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  intro a _
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen] <;>
    (try rw [hmv]) <;> (try rw [hac]) <;> (try rw [hwc]) <;> (try rw [hrc]) <;>
    (try rw [hsc]) <;> (try rw [hmd]) <;> (try rw [hdc]) <;> (try rw [hec]) <;> first
      | exact hlen.core_ok.vals_len | exact hlen.core_ok.lit_mark_len
      | exact hlen.core_ok.mrk_len | exact hlen.core_ok.flags_len
      | exact hlen.core_ok.lvl_len | exact hlen.core_ok.rsns_len
      | exact hlen.core_ok.trl_len | exact hlen.core_ok.trail_pos_len
      | exact hlen.core_ok.tmp_len_arr | exact hlen.core_ok.min_clr_len_arr
      | exact hlen.core_ok.frame_trail_len | exact hlen.core_ok.frame_dec_len
      | exact hlen.core_ok.wvec_len | exact hlen.core_ok.repr_len
      | exact hlen.core_ok.min_stk_len | exact hlen.core_ok.arena_len_arr
      | exact hlen.core_ok.wstk_len_arr | exact hlen.scratch_ok.walk_vals_len
      | exact hlen.scratch_ok.phases_len | exact hlen.scratch_ok.phases_target_len
      | exact hlen.scratch_ok.phases_best_len | exact hlen.scratch_ok.walk_best_len
      | exact hlen.scratch_ok.heap_len_arr | exact hlen.scratch_ok.pos_len
      | exact hlen.scratch_ok.shrink_stk_len | exact hlen.scratch_ok.q_prev_len
      | exact hlen.scratch_ok.q_next_len | exact hlen.scratch_ok.q_stamp_len
      | exact hlen.scratch_ok.wsort_len | exact hlen.scratch_ok.work_stk1_len
      | exact hlen.scratch_ok.work_stk2_len | exact hlen.scratch_ok.tarjan_mark_len
      | exact hlen.scratch_ok.tarjan_reach_len | exact hlen.scratch_ok.score_len
      | exact hlen.scratch_ok.sim_sig_len | exact hlen.scratch_ok.glue_used_len
      | exact hlen.scratch_ok.last_learned_len | exact hlen.scratch_ok.delayed_len_arr
      | exact hlen.scratch_ok.red_refs_len | exact hlen.scratch_ok.extend_stk_len
      | exact hlen.scratch_ok.scratch_buf_len

theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [arenaClauseRefs_eq_legacy] at hr; have hwf := h.refs_wf r hr
    simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena) :
    FullArenaClausesInv c F_cur k := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← arenaClauseRefs_eq_legacy] at hr; have hwf := h.refs_wf r hr
    simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := by
  intro r hr hng; rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : ArenaVarsNodup s.core.arena_len s.core.arena) : FullArenaVarsNodup s := by
  intro r hr hng
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k).symm ▸ h5) ih

theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k) ▸ h5) ih

theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k).symm ▸ h6) ih

theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k) ▸ h6) ih

theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hle : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hte := hlen.core_ok.trail_end_le
  have hcv := hlen.core_ok.cur_vars_le
  dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)

theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena
      watches := by rw [hcv, hal, hwl]; exact modeWatchesInv_of_legacy hw.watches
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := by rw [hte, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.vals_false_iff
      lvl_le := by rw [hte, hcl]; exact hw.lvl_le
      dec_earliest := by rw [hte]; exact hw.dec_earliest
      levels_inhabited := by rw [hcl, hte]; exact hw.levels_inhabited
      level0_sound := by rw [hte]; exact hw.level0_sound
      trail_pos_inv := by rw [hte]; exact hw.trail_pos_inv
      level0_rsn_none := by rw [hte]; exact hw.level0_rsn_none
      frame_trail_lt := by rw [hcl, hte]; exact hw.frame_trail_lt
      frame_trail_mono := by rw [hcl]; exact hw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl]; exact hw.frame_trail_before_lt
      reason_inv := fun idx hidx => by
        rw [hte] at hidx
        have hrs := hw.reason_inv idx hidx
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hal, arenaClauseRefs_eq_legacy]
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte ▸ hidx)
      srch_ok := by
        dsimp only [toArrVals]
        rw [hal, arenaClauseRefs_eq_legacy]
        exact hw.bcp_ok.srch_ok }

theorem fullWitnessInv_of_core_level0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hl0 : s'.core.cur_level = 0)
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s'))
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  have hcl : (toFullHdr c s').cur_level.toNat = 0 := by
    dsimp only [toFullHdr]; rw [hl0]; rfl
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
      bcp_ok := Proof.Dense.Shim.fullBcpInv_of_dense hlen' hw.srch_ok hwat
      cur_level_le := by rw [hl0]; exact Nat.zero_le _
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rw [hte, hcl] at h; rwa [hl0]
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := fun _ _ _ => by omega
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rw [hcl, hte] at h; rwa [hl0]
      frame_trail_mono := by have h := hw.frame_trail_mono; rw [hcl] at h; rwa [hl0]
      frame_trail_before_lt := fun _ _ _ => by omega
      frame_dec_lt := fun _ _ _ => by omega
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx) }

theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs₁) : CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hw.vals_domain
    vals_true_iff := hva.symm ▸ htr.symm ▸ hw.vals_true_iff
    vals_false_iff := hva.symm ▸ htr.symm ▸ hw.vals_false_iff
    lvl_le := hlv.symm ▸ htr.symm ▸ hw.lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hw.levels_inhabited
    level0_sound := hlv.symm ▸ htr.symm ▸ hw.level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    level0_rsn_none := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.level0_rsn_none
    frame_trail_lt := hft.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hw.frame_trail_before_lt
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : toFullHdr c s' = h') (hcfg : (toFullHdr c s).CfgEq h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullMem c s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hhdr]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h1, h2]
  simpa only [sep_assoc] using hm'

theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (v : BitVec 64) :
    (if BitVec.ofNat 64 n = v then n else v.toNat) = v.toNat := by
  by_cases h : BitVec.ofNat 64 n = v
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

theorem lengthsOk_of_arrSet {c : FullCfg} {s : FullState} (s0 : FullState) {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h') (hb' : DenseHdrBounds h')
    (hlens' : ArrLensOk h' as vs')
    (hcur : s0.core.cur_vars = s.core.cur_vars)
    (hcv' : h'.cur_vars = (toFullHdr c s).cur_vars)
    (hal0 : s0.core.arena_len = s.core.arena_len) (hwl0 : s0.core.wlen = s.core.wlen)
    (hte0 : s0.core.trail_end = s.core.trail_end) (hpr0 : s0.core.propagated = s.core.propagated)
    (htl0 : s0.core.tmp_len = s.core.tmp_len) (htl' : h'.tmp_len = (toFullHdr c s).tmp_len)
    (hmc0 : s0.core.min_clr_len = s.core.min_clr_len)
    (hmc' : h'.min_clr_len = (toFullHdr c s).min_clr_len)
    (hin : ∀ a ∈ as, (toArrVals (s0.withHdr h')) a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals (s0.withHdr h')) a = (toArrVals s) a) :
    (s0.withHdr h').LengthsOk c ∧
    (s0.withHdr h').core.cur_vars = s.core.cur_vars ∧
    (s0.withHdr h').core.arena_len = h'.arena_len.toNat ∧
    (s0.withHdr h').core.wlen = h'.wlen.toNat ∧
    (s0.withHdr h').core.trail_end = h'.trail_end.toNat ∧
    (s0.withHdr h').core.propagated = h'.propagated.toNat ∧
    (s0.withHdr h').core.tmp_len = s.core.tmp_len ∧
    (s0.withHdr h').core.min_clr_len = s.core.min_clr_len := by
  let s' := s0.withHdr h'
  obtain ⟨_, hac, hwc, _, _, hcv_eq, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap
  unfold dimacsBound at hmx har hwc_lt
  have hal_s : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_s : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_s : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_s : s.core.propagated < 2 ^ 64 := by
    have := hlen.core_ok.propagated_le; omega
  have hcvs' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', withHdr_core_cur_vars, hcur, hcv']; dsimp only [toFullHdr]; simp
  have htls' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', withHdr_core_tmp_len, htl0, htl']; dsimp only [toFullHdr]; simp
  have hmcs' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', withHdr_core_min_clr_len, hmc0, hmc']; dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', withHdr_core_arena_len, hal0]; exact keep_nat_eq hal_s h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', withHdr_core_wlen, hwl0]; exact keep_nat_eq hwl_s h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', withHdr_core_trail_end, hte0]; exact keep_nat_eq hte_s h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', withHdr_core_propagated, hpr0]; exact keep_nat_eq hpr_s h'.propagated
  have hcv_nat : h'.cur_vars.toNat = s.core.cur_vars := by rw [hcv', hcv_eq]
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hcfg
  have hac_nat : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq, hac]
  have hwc_nat : h'.wcap.toNat = c.wcap := by rw [hwc_eq, hwc]
  have hlens_orig := arrLensOk_of_legacy hlen as
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := by
    intro a
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ as
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hcfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hok : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr
      (by rw [hcvs']; exact Nat.le_refl _)
      (by rw [hcvs']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac_nat]; exact hb'.arena_len_le)
      (by rw [hwl', ← hwc_nat]; exact hb'.wlen_le)
      (by rw [hte', hcvs', ← hcv_nat]; exact hb'.trail_end_le)
      (by rw [hpr', hte']; exact hb'.propagated_le)
      (by rw [htls']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmcs']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hok, hcvs', hal', hwl', hte', hpr', htls', hmcs'⟩

theorem withHdr_cur_level_zero {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hlen : s.LengthsOk c) (hcl0_s : s0.core.cur_level = s.core.cur_level)
    (hcl_le : s.core.cur_level ≤ s.core.trail_end) (hz : h'.cur_level = 0#64) :
    (s0.withHdr h').core.cur_level = 0 := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  simp only [withHdr_core_cur_level, hcl0_s]
  rw [keep_nat_eq hcl_lt h'.cur_level, hz]; rfl

theorem withHdr_extend_len_eq {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hext' : h'.extend_len = (toFullHdr c s).extend_len)
    (hext_le : s.scratch.extend_len ≤ c.extend_cap)
    (he0 : s0.scratch.extend_len = s.scratch.extend_len) :
    (s0.withHdr h').scratch.extend_len = s.scratch.extend_len := by
  have hec := c.hext; unfold dimacsBound at hec
  have he_lt : s.scratch.extend_len < 2 ^ 64 := by omega
  simp only [withHdr_scratch_extend_len, he0, hext']
  rw [keep_nat_eq he_lt (toFullHdr c s).extend_len]; dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt he_lt

theorem fullCongReprInv_iff {F_cur : List (List Nat)} {nlits : Nat}
    {repr : List (BitVec 32)} :
    FullCongReprInv F_cur nlits repr ↔ CongReprInv F_cur nlits repr := Iff.rfl

theorem congDenseCore_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) :
    CongDenseCore F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hlen, hw, _, hnd, _, hcl0, hdm⟩ := hd
  obtain ⟨_, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  exact
    { bounds := denseHdrBounds_of_legacy hlen
      caps := congCapBounds_of_legacy hlen
      witness := coreWitnessInv_of_legacy hlen hw
      nodup := hal.symm ▸ arenaVarsNodup_of_legacy hnd
      cur_level_zero := hcl
      dense_nonzero := hdm }

theorem congGateSeqOk_of_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr : List (BitVec 32)} {g_len g : Nat}
    (h : Proof.Congruence.Spec.CongGateSeqOk maxA F_cur cur_vars scr g_len g) :
    Spec.Congruence.CongGateSeqOk maxA F_cur cur_vars scr g_len g := by
  induction h with
  | done => exact .done
  | step hg _ ih => exact .step hg ih

theorem congGateSeqOk_to_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr : List (BitVec 32)} {g_len g : Nat}
    (h : Spec.Congruence.CongGateSeqOk maxA F_cur cur_vars scr g_len g) :
    Proof.Congruence.Spec.CongGateSeqOk maxA F_cur cur_vars scr g_len g := by
  induction h with
  | done => exact .done
  | step hg _ ih => exact .step hg ih

theorem congGateInSeq_of_legacy {scr : List (BitVec 32)} {g_len target cur : Nat}
    (h : Proof.Congruence.Spec.CongGateInSeq scr g_len target cur) :
    Spec.Congruence.CongGateInSeq scr g_len target cur := by
  induction h with
  | here hlt => exact .here hlt
  | step hlt _ ih => exact .step hlt ih

theorem congGateInSeq_to_legacy {scr : List (BitVec 32)} {g_len target cur : Nat}
    (h : Spec.Congruence.CongGateInSeq scr g_len target cur) :
    Proof.Congruence.Spec.CongGateInSeq scr g_len target cur := by
  induction h with
  | here hlt => exact .here hlt
  | step hlt _ ih => exact .step hlt ih

theorem congHtInv_of_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr0 scr : List (BitVec 32)} {g_len ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz) :
    Spec.Congruence.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz := by
  intro k hk
  rcases h k hk with heq | ⟨ha, hs⟩
  · exact Or.inl heq
  · exact Or.inr ⟨ha, congGateInSeq_of_legacy hs⟩

theorem congHtInv_to_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr0 scr : List (BitVec 32)} {g_len ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz) :
    Proof.Congruence.Spec.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz := by
  intro k hk
  rcases h k hk with heq | ⟨ha, hs⟩
  · exact Or.inl heq
  · exact Or.inr ⟨ha, congGateInSeq_to_legacy hs⟩

theorem congClHtInv_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {ht_off ht_sz : Nat} (h : Proof.Congruence.Spec.CongClHtInv c s ht_off ht_sz) :
    Spec.Congruence.CongClHtInv (toFullHdr c s) (toArrVals s) ht_off ht_sz := by
  intro hge
  obtain ⟨_, _, _, _, hsc, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  obtain ⟨h1, h2, h3, h4⟩ := h hge
  refine ⟨hsc ▸ h1, h2, h3, fun idx hi => ?_⟩
  dsimp only [toArrVals]
  rw [hal, arenaClauseRefs_eq_legacy]; exact h4 idx hi

theorem congCtrlLayout_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongCtrlLayout c scr g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz) :
    Spec.Congruence.CongCtrlLayout (toFullHdr c s) scr g_len ctrl_off occ_bkt bkt_off inq_off
      q_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  simp only [Proof.Congruence.Spec.CongCtrlLayout, Proof.Congruence.Spec.congOccBktMax,
    Spec.Congruence.CongCtrlLayout, Spec.Congruence.congOccBktMax, hsc] at h ⊢
  exact h

theorem congCtrlLayout_to_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongCtrlLayout (toFullHdr c s) scr g_len ctrl_off occ_bkt bkt_off inq_off
      q_off ht_off ht_sz) :
    Proof.Congruence.Spec.CongCtrlLayout c scr g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  simp only [Proof.Congruence.Spec.CongCtrlLayout, Proof.Congruence.Spec.congOccBktMax,
    Spec.Congruence.CongCtrlLayout, Spec.Congruence.congOccBktMax, hsc] at h ⊢
  exact h

theorem congQueueCtx_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongQueueCtx c scr g_len ctrl_off ht_off ht_sz) :
    Spec.Congruence.CongQueueCtx (toFullHdr c s) scr g_len ctrl_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rcases h with heq | ⟨ob, bo, io, qo, hl⟩
  · exact Or.inl (hsc ▸ heq)
  · exact Or.inr ⟨ob, bo, io, qo, congCtrlLayout_of_legacy hlen hl⟩

theorem congQueueCtx_to_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongQueueCtx (toFullHdr c s) scr g_len ctrl_off ht_off ht_sz) :
    Proof.Congruence.Spec.CongQueueCtx c scr g_len ctrl_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rcases h with heq | ⟨ob, bo, io, qo, hl⟩
  · exact Or.inl (hsc ▸ heq)
  · exact Or.inr ⟨ob, bo, io, qo, congCtrlLayout_to_legacy hlen hl⟩

@[expose] def patchAll (s : FullState) (vs : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs.values, lit_mark := vs.lit_mark, mrk := vs.mark, flags := vs.flags
        lvl := vs.level, rsns := vs.reason, trl := vs.trail, trail_pos := vs.trail_pos
        tmp := vs.tmp_lits, min_clr := vs.min_clr, frame_trail := vs.frame_trail
        frame_dec := vs.frame_dec, wvec := vs.watch_vec, repr := vs.repr
        min_stk := vs.min_stk, arena := vs.arena, wstk := vs.watch_stk }
    scratch :=
      { s.scratch with
        walk_vals := vs.walk_vals, phases := vs.phases, phases_target := vs.phases_target
        phases_best := vs.phases_best, walk_best := vs.walk_best, heap := vs.heap
        pos := vs.pos, shrink_stk := vs.shrink_stk, q_prev := vs.q_prev, q_next := vs.q_next
        q_stamp := vs.q_stamp, wsort := vs.wsort, work_stk1 := vs.work_stk1
        work_stk2 := vs.work_stk2, tarjan_mark := vs.tarjan_mark
        tarjan_reach := vs.tarjan_reach, score := vs.score, sim_sig := vs.sim_sig
        glue_used := vs.glue_used, last_learned := vs.last_learned, delayed := vs.delayed
        red_refs := vs.red_refs, extend_stk := vs.extend_stk
        scratch_buf := vs.scratch_buf } }

theorem toArrVals_patchAll (s : FullState) (vs : ArrVals) :
    toArrVals (patchAll s vs) = vs := by
  cases vs; rfl

theorem patchAll_scalar_cur_vars (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.cur_vars = s.core.cur_vars := rfl

theorem patchAll_scalar_arena_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.arena_len = s.core.arena_len := rfl

theorem patchAll_scalar_wlen (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.wlen = s.core.wlen := rfl

theorem patchAll_scalar_trail_end (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.trail_end = s.core.trail_end := rfl

theorem patchAll_scalar_propagated (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.propagated = s.core.propagated := rfl

theorem patchAll_scalar_tmp_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.tmp_len = s.core.tmp_len := rfl

theorem patchAll_scalar_min_clr_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.min_clr_len = s.core.min_clr_len := rfl

theorem patchAll_scalar_cur_level (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.cur_level = s.core.cur_level := rfl

theorem patchAll_scalar_extend_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).scratch.extend_len = s.scratch.extend_len := rfl

theorem fullLastLearnedWf_of_refs {c : FullCfg} {s s' : FullState}
    (hlen : s.LengthsOk c) (hlen' : s'.LengthsOk c)
    (hext_ok : FullExtScratchOk c s)
    (hll_eq : s'.scratch.last_learned = s.scratch.last_learned)
    (hrefs : arenaClauseRefs (toArrVals s').arena (toFullHdr c s').arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat) :
    FullLastLearnedWf s' := by
  obtain ⟨_, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  obtain ⟨_, _, _, _, _, _, hal', _, _, _⟩ := hdr_toNat_eqs c s' hlen'
  have hrefs' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, ← hal, ← hal']
    exact hrefs
  intro i hi
  have h0 := hext_ok.1 i hi
  dsimp only [FullLastLearnedWf] at h0 ⊢
  rw [hll_eq, hrefs']; exact h0

@[expose] def arrOverlay (as : List ArrayFieldTag) (vs1 vs2 : ArrVals) : ArrVals where
  values := if .values ∈ as then vs1.values else vs2.values
  lit_mark := if .lit_mark ∈ as then vs1.lit_mark else vs2.lit_mark
  mark := if .mark ∈ as then vs1.mark else vs2.mark
  flags := if .flags ∈ as then vs1.flags else vs2.flags
  level := if .level ∈ as then vs1.level else vs2.level
  reason := if .reason ∈ as then vs1.reason else vs2.reason
  trail := if .trail ∈ as then vs1.trail else vs2.trail
  trail_pos := if .trail_pos ∈ as then vs1.trail_pos else vs2.trail_pos
  tmp_lits := if .tmp_lits ∈ as then vs1.tmp_lits else vs2.tmp_lits
  min_clr := if .min_clr ∈ as then vs1.min_clr else vs2.min_clr
  frame_trail := if .frame_trail ∈ as then vs1.frame_trail else vs2.frame_trail
  frame_dec := if .frame_dec ∈ as then vs1.frame_dec else vs2.frame_dec
  watch_vec := if .watch_vec ∈ as then vs1.watch_vec else vs2.watch_vec
  repr := if .repr ∈ as then vs1.repr else vs2.repr
  min_stk := if .min_stk ∈ as then vs1.min_stk else vs2.min_stk
  arena := if .arena ∈ as then vs1.arena else vs2.arena
  watch_stk := if .watch_stk ∈ as then vs1.watch_stk else vs2.watch_stk
  walk_vals := if .walk_vals ∈ as then vs1.walk_vals else vs2.walk_vals
  phases := if .phases ∈ as then vs1.phases else vs2.phases
  phases_target := if .phases_target ∈ as then vs1.phases_target else vs2.phases_target
  phases_best := if .phases_best ∈ as then vs1.phases_best else vs2.phases_best
  walk_best := if .walk_best ∈ as then vs1.walk_best else vs2.walk_best
  heap := if .heap ∈ as then vs1.heap else vs2.heap
  pos := if .pos ∈ as then vs1.pos else vs2.pos
  shrink_stk := if .shrink_stk ∈ as then vs1.shrink_stk else vs2.shrink_stk
  q_prev := if .q_prev ∈ as then vs1.q_prev else vs2.q_prev
  q_next := if .q_next ∈ as then vs1.q_next else vs2.q_next
  q_stamp := if .q_stamp ∈ as then vs1.q_stamp else vs2.q_stamp
  wsort := if .wsort ∈ as then vs1.wsort else vs2.wsort
  work_stk1 := if .work_stk1 ∈ as then vs1.work_stk1 else vs2.work_stk1
  work_stk2 := if .work_stk2 ∈ as then vs1.work_stk2 else vs2.work_stk2
  tarjan_mark := if .tarjan_mark ∈ as then vs1.tarjan_mark else vs2.tarjan_mark
  tarjan_reach := if .tarjan_reach ∈ as then vs1.tarjan_reach else vs2.tarjan_reach
  score := if .score ∈ as then vs1.score else vs2.score
  sim_sig := if .sim_sig ∈ as then vs1.sim_sig else vs2.sim_sig
  glue_used := if .glue_used ∈ as then vs1.glue_used else vs2.glue_used
  last_learned := if .last_learned ∈ as then vs1.last_learned else vs2.last_learned
  delayed := if .delayed ∈ as then vs1.delayed else vs2.delayed
  red_refs := if .red_refs ∈ as then vs1.red_refs else vs2.red_refs
  extend_stk := if .extend_stk ∈ as then vs1.extend_stk else vs2.extend_stk
  scratch_buf := if .scratch_buf ∈ as then vs1.scratch_buf else vs2.scratch_buf

theorem arrOverlay_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) : (arrOverlay as vs1 vs2) a = vs1 a := by
  cases a <;> simp [arrOverlay, ArrVals.get, ha] <;> rfl

theorem arrOverlay_not_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ as) : (arrOverlay as vs1 vs2) a = vs2 a := by
  cases a <;> simp [arrOverlay, ArrVals.get, ha] <;> rfl

theorem arrOverlay_lit_mark_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    (ha : .lit_mark ∈ as) : (arrOverlay as vs1 vs2).lit_mark = vs1.lit_mark := by
  simp [arrOverlay, ha]

theorem arrOverlay_lit_mark_not_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    (ha : .lit_mark ∉ as) : (arrOverlay as vs1 vs2).lit_mark = vs2.lit_mark := by
  simp [arrOverlay, ha]

theorem fullDenseInvW_of_arrSet {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hlm0 : FullLitMarksClear c s) (hcl0 : s.core.cur_level = 0)
    (hext_ok : FullExtScratchOk c s) (hcfg : (toFullHdr c s).CfgEq h')
    (hlens' : ArrLensOk h' as vs') (hc' : CongDenseCore F0 F_cur h' vs')
    (hlm' : CongLitMarksClear h'.max_vars.toNat ((arrOverlay as vs' (toArrVals s)).lit_mark))
    (hcv' : h'.cur_vars = (toFullHdr c s).cur_vars)
    (htl' : h'.tmp_len = (toFullHdr c s).tmp_len)
    (hmc' : h'.min_clr_len = (toFullHdr c s).min_clr_len)
    (hext' : h'.extend_len = (toFullHdr c s).extend_len)
    (hlast_nin : .last_learned ∉ as) (hmrk_nin : .mark ∉ as)
    (h9 : ∀ a ∈ [.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
        .arena, .watch_stk], a ∈ as ∨ vs' a = (toArrVals s) a)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat) :
    let vs_m := arrOverlay as vs' (toArrVals s)
    let s' := (patchAll s vs_m).withHdr h'
    FullDenseInvW c F0 F_cur s' ∧
    s'.core.cur_vars = s.core.cur_vars ∧ s'.core.arena_len = h'.arena_len.toNat ∧
    (∀ a ∈ as, (toArrVals s') a = vs' a) ∧
    (∀ a ∉ as, (toArrVals s') a = (toArrVals s) a) ∧
    toFullHdr c s' = h' := by
  intro vs_m s'
  have hin : ∀ a ∈ as, (toArrVals s') a = vs' a := fun a ha => by
    change (toArrVals (patchAll s vs_m)) a = vs' a
    rw [toArrVals_patchAll]; exact arrOverlay_mem ha
  have hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    change (toArrVals (patchAll s vs_m)) a = (toArrVals s) a
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem ha
  have hw9 : ∀ a ∈ [.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk], (toArrVals s') a = vs' a := by
    intro a ha
    rcases h9 a ha with hin_a | heq_a
    · exact hin a hin_a
    · by_cases hmem : a ∈ as
      · exact hin a hmem
      · exact (hout a hmem).trans heq_a.symm
  obtain ⟨hlen', hcvs', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg hc'.bounds hlens' rfl hcv' rfl rfl rfl rfl
      rfl htl' rfl hmc' hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl (by rw [hcl0]; exact Nat.zero_le _)
      hc'.cur_level_zero
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl'
      (Proofs.Dense.denseWatchLargeOk_of_dense_nz (by rw [hhdr]; exact hc'.dense_nonzero)) ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hw9 .values (by decide)) (hw9 .level (by decide))
      (hw9 .reason (by decide)) (hw9 .trail (by decide)) (hw9 .trail_pos (by decide))
      (hw9 .frame_trail (by decide)) (hw9 .watch_vec (by decide)) (hw9 .arena (by decide))
      (hw9 .watch_stk (by decide)) hc'.witness
  have hlm_eq : (toArrVals s').lit_mark = vs_m.lit_mark := rfl
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark hmrk_nin]; exact hlm0.1 v hv
    · obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s' hlen'
      have h1 := hlm' l (by rw [← hhdr, hmv]; exact hl)
      change (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8
      rw [hlm_eq]; exact h1
  have hnd_leg : FullArenaVarsNodup s' := by
    refine arenaVarsNodup_to_legacy ?_
    rw [hal']; change ArenaVarsNodup h'.arena_len.toNat ((toArrVals s') .arena)
    rw [hw9 .arena (by decide)]; exact hc'.nodup
  have hll_leg : FullLastLearnedWf s' := by
    refine fullLastLearnedWf_of_refs hlen hlen' hext_ok (hout .last_learned hlast_nin) ?_
    rw [hhdr]; change arenaClauseRefs ((toArrVals s') .arena) h'.arena_len.toNat = _
    rw [hw9 .arena (by decide)]; exact hrefs
  have hext_leg : FullExtScratchOk c s' :=
    ⟨hll_leg, (withHdr_extend_len_eq (patchAll s vs_m) hext' hext_ok.2 rfl).symm ▸ hext_ok.2⟩
  have hdm_leg : s'.core.dense_mode ≠ 0#64 := hc'.dense_nonzero
  exact ⟨⟨hlen', hw_leg, hlm_leg, hnd_leg, hext_leg, hcl', hdm_leg⟩,
    hcvs', hal', hin, hout, hhdr⟩

@[expose] def noWks3Tags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ [.wsort, .work_stk1, .work_stk2])

theorem noWks3Tags_nodup : noWks3Tags.Nodup :=
  ArrayFieldTag.all_nodup.filter _

theorem fullMemNoWks3_eq_arrSet (c : FullCfg) (s : FullState) :
    FullMemNoWks3 c s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆
        ArrSet (toFullHdr c s) noWks3Tags (toArrVals s) ⋆ c.pad) := by
  unfold FullMemNoWks3
  rw [fullHdr_bytes_sep]
  simp only [sep_assoc]
  have hcore : FullCoreArrays c s.core =
      ArrSet (toFullHdr c s)
        [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
         .min_clr, .frame_trail, .frame_dec, .watch_vec, .repr, .min_stk, .arena, .watch_stk]
        (toArrVals s) := by
    simp only [FullCoreArrays, FullCoreByteArrs, FullCoreU32A, FullCoreU32B, FullCoreDynArrs,
      ArrSet, ArrSet.sepL, List.map, arrAtom, toArrVals, sep_emp]
    simp only [sep_assoc]; rfl
  have hscr : FullScratchArraysNo3 c s.scratch =
      ArrSet (toFullHdr c s)
        [.walk_vals, .phases, .phases_target, .phases_best, .walk_best, .heap, .pos, .shrink_stk,
         .q_prev, .q_next, .q_stamp, .tarjan_mark, .tarjan_reach, .score, .sim_sig, .glue_used,
         .last_learned, .delayed, .red_refs, .extend_stk, .scratch_buf]
        (toArrVals s) := by
    simp only [FullScratchArraysNo3, FullScrByteArrs, FullScrU32A, FullScrWksArrsNo3,
      FullScrMetaArrs, FullScrDynArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, toArrVals,
      sep_emp, array64_eq_array]
    simp only [sep_assoc]; rfl
  have htags :
      ([ArrayFieldTag.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos,
        .tmp_lits, .min_clr, .frame_trail, .frame_dec, .watch_vec, .repr, .min_stk, .arena,
        .watch_stk] ++
       [.walk_vals, .phases, .phases_target, .phases_best, .walk_best, .heap, .pos, .shrink_stk,
        .q_prev, .q_next, .q_stamp, .tarjan_mark, .tarjan_reach, .score, .sim_sig, .glue_used,
        .last_learned, .delayed, .red_refs, .extend_stk, .scratch_buf]) = noWks3Tags := by
    decide
  rw [← sep_assoc (FullCoreArrays c s.core), hcore, hscr, ← ArrSet.append, htags]

theorem arrSet_copyCondbin (h : FullHdr) (vs : ArrVals) :
    ArrSet h congCopyCondbinArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values) := by
  simp only [congCopyCondbinArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

theorem arrSet_scratch_buf (h : FullHdr) (vs : ArrVals) :
    ArrSet h [.scratch_buf] vs = array (t := i32) h.scratch_buf vs.scratch_buf := by
  simp only [ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]


end LeanQbeTest.T.KissatCongruenceSpecTest
